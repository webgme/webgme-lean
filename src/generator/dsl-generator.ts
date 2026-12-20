/**
 * DSL Generator - Creates domain-specific constraint language from metamodel
 * 
 * This generator takes a WebGME metamodel and produces:
 * 1. Domain-specific keywords (type names as identifiers)
 * 2. Type definitions for the constraint language
 * 3. Validation rules based on metamodel constraints
 */

import { Metamodel, MetaNode, MetaAttribute, MetaPointer, MetaSet, MetaSetMember } from '../common/types';
import { assertUserName, ctorIdent, derivedIdent, leanAtom, parentProjection } from './lean-names';

export interface DomainDSL {
  name?: string;
  /** The concept constraints are about, such as StateChart. Not the WebGME project root. */
  mainType?: string;
  keywords: string[];
  typeDefinitions: TypeDefinition[];
}

export interface TypeDefinition {
  name: string;
  attributes: AttributeDef[];
  pointers: PointerDef[];
  sets: SetDef[];
  containments: ContainmentDef[];
  baseType: string | null;
  mixins: string[];
  childMin: number | null;
  childMax: number | null;
}

export interface AttributeDef {
  name: string;
  type: 'string' | 'int' | 'float' | 'bool';
  leanType: string;
}

export interface PointerDef {
  name: string;
  targetTypes: string[];
  optional: boolean;
}

export interface SetDef {
  name: string;
  memberTypes: string[];
  min: number;
  max: number | null;
  members: MetaSetMember[];
}

export interface ContainmentDef {
  childType: string;
  min: number;
  max: number | null;
}

/**
 * Generate a domain-specific DSL from a metamodel
 */
export function generateDomainDSL(metamodel: Metamodel): DomainDSL {
  const keywords: string[] = [];
  const typeDefinitions: TypeDefinition[] = [];

  for (const node of metamodel.nodes) {
    keywords.push(node.name);
    
    const typeDef = generateTypeDefinition(node);
    typeDefinitions.push(typeDef);
  }

  return {
    name: metamodel.name,
    mainType: metamodel.rootType,
    keywords,
    typeDefinitions
  };
}

function mapAttributeType(attrType: string): { type: AttributeDef['type']; leanType: string } {
  switch (attrType) {
    case 'string':
    case 'asset':
      return { type: 'string', leanType: 'String' };
    case 'integer':
      return { type: 'int', leanType: 'Int' };
    case 'float':
      return { type: 'float', leanType: 'Float' };
    case 'boolean':
      return { type: 'bool', leanType: 'Bool' };
    default:
      return { type: 'string', leanType: 'String' };
  }
}

function generateTypeDefinition(node: MetaNode): TypeDefinition {
  return {
    name: node.name,
    baseType: node.baseType,
    mixins: node.mixins || [],
    childMin: node.childMin ?? null,
    childMax: node.childMax ?? null,
    attributes: node.attributes.map(attr => {
      const { type, leanType } = mapAttributeType(attr.type);
      return {
        name: attr.name,
        type,
        leanType
      };
    }),
    pointers: node.pointers.map(ptr => ({
      name: ptr.name,
      targetTypes: ptr.targetTypes,
      optional: ptr.min === 0
    })),
    sets: node.sets.map(set => ({
      name: set.name,
      memberTypes: set.memberTypes,
      min: set.min,
      max: set.max,
      members: set.members || []
    })),
    containments: node.containments.map(cont => ({
      childType: cont.childType,
      min: cont.min,
      max: cont.max
    }))
  };
}

// Names follow docs/naming.md; lean-names.ts is the implementation.
const leanIdent = leanAtom;

function memberIdent(owner: string, member: string): string {
  assertUserName(member, `Member of ${owner}`);
  return leanAtom(member);
}

function techType(name: string): string {
  return `_${name}`;
}

function reaches(start: string, goal: string, adjacent: Map<string, string[]>): boolean {
  if (start === goal) {
    return true;
  }
  const seen = new Set<string>([start]);
  const stack = [...(adjacent.get(start) || [])];
  while (stack.length > 0) {
    const next = stack.pop() as string;
    if (next === goal) {
      return true;
    }
    if (seen.has(next)) {
      continue;
    }
    seen.add(next);
    for (const further of adjacent.get(next) || []) {
      stack.push(further);
    }
  }
  return false;
}

interface LeanField {
  /** Lean identifier of the member. */
  name: string;
  /** The WebGME name, used to build derived names such as rule definitions. */
  raw: string;
  type: string;
  min?: number;
  max?: number | null;
  members?: MetaSetMember[];
  /** A pointer the META requires (min 1). Checked as a META rule, not by the field's type. */
  required?: boolean;
  /** The types a pointer may point to. A target of another type is a META rule over `_pointers`. */
  targets?: string[];
}

interface LeanConcept {
  name: string;
  base: string | null;
  mixins: string[];
  childMin: number | null;
  childMax: number | null;
  attributes: LeanField[];
  pointers: LeanField[];
  sets: LeanField[];
  containments: ContainmentDef[];
}

/**
 * Generate Lean structures for the domain.
 *
 * The text is the program only. Each concept is a section opened by `-- Name definitions`.
 * The encoding rules live in docs/lean-encoding.md.
 * Containment is one `_containment : List _NodeId` on FCO. Every concept inherits that
 * list through `extends`. `_parent` is the id of the instance's parent, or `none`.
 * `_pointers` lists every pointer the instance has set, by name and target id. Pointer fields
 * are `Option`s that hold the target when it is inside the checked model.
 * `isA` is the base chain plus mixins. A meta rule is a def named for the concept and
 * the rule, such as `_Compound_Port_child_cardinality`. The model section proves each
 * one. `resolve` is defined there.
 * The editor places user constraints after this text.
 */
export function generateLeanTypes(dsl: DomainDSL): string {
  const types = dsl.typeDefinitions;
  const adjacent = new Map<string, string[]>();
  for (const type of types) {
    const targets = [
      ...type.pointers.flatMap(pointer => pointer.targetTypes),
      ...type.sets.flatMap(set => set.memberTypes)
    ];
    adjacent.set(type.name, targets);
  }

  const refSums = new Map<string, string[]>();
  const targetTypeOf = (owner: string, targets: string[]): string => {
    if (targets.length === 0 || targets.some(target => reaches(target, owner, adjacent))) {
      return techType('NodeId');
    }
    if (targets.length === 1) {
      return leanIdent(targets[0]);
    }
    const refName = derivedIdent('_', ...targets, 'Ref');
    refSums.set(refName, targets);
    return refName;
  };

  const toConcept = (type: TypeDefinition, base: string | null): LeanConcept => ({
    name: type.name,
    base,
    mixins: type.mixins || [],
    childMin: type.childMin ?? null,
    childMax: type.childMax ?? null,
    attributes: type.attributes
      .filter(attribute => attribute.name !== 'name')
      .map(attribute => ({
        name: memberIdent(type.name, attribute.name),
        raw: attribute.name,
        type: attribute.leanType
      })),
    // Every pointer is an Option: WebGME does not enforce a required pointer, and a target outside
    // the checked model has no value to embed. "Required" is a META rule over `_pointers`.
    pointers: type.pointers.map(pointer => ({
      name: memberIdent(type.name, pointer.name),
      raw: pointer.name,
      type: `Option ${targetTypeOf(type.name, pointer.targetTypes)}`,
      required: !pointer.optional,
      targets: pointer.targetTypes
    })),
    sets: type.sets.map(set => ({
      name: memberIdent(type.name, set.name),
      raw: set.name,
      type: `List ${targetTypeOf(type.name, set.memberTypes)}`,
      min: set.min,
      max: set.max,
      members: set.members || []
    })),
    containments: type.containments
  });

  const fcoNode = types.find(type => type.name === 'FCO');
  const fco = fcoNode ? toConcept(fcoNode, null) : {
    name: 'FCO',
    base: null,
    mixins: [],
    childMin: null,
    childMax: null,
    attributes: [],
    pointers: [],
    sets: [],
    containments: []
  };
  const concepts: LeanConcept[] = types
    .filter(type => type.name !== 'FCO')
    .map(type => toConcept(type, type.baseType || 'FCO'));

  // A Lean structure cannot declare a field its parent already has. WebGME lets a subtype
  // redefine an inherited attribute, pointer or set (for example to narrow its targets); the
  // field keeps the type of the nearest ancestor that declares it (docs/lean-encoding.md).
  const conceptByName = new Map<string, LeanConcept>([fco, ...concepts].map(concept => [concept.name, concept]));
  const ancestorFields = (concept: LeanConcept): Set<string> => {
    const names = new Set<string>(['name']);
    const seen = new Set<string>([concept.name]);
    let current = concept.base ? conceptByName.get(concept.base) : undefined;
    while (current && !seen.has(current.name)) {
      seen.add(current.name);
      for (const field of [...current.attributes, ...current.pointers, ...current.sets]) {
        names.add(field.raw);
      }
      current = current.base ? conceptByName.get(current.base) : undefined;
    }
    return names;
  };
  for (const concept of concepts) {
    const inherited = ancestorFields(concept);
    const own = (field: LeanField) => !inherited.has(field.raw);
    concept.attributes = concept.attributes.filter(own);
    concept.pointers = concept.pointers.filter(own);
    concept.sets = concept.sets.filter(own);
  }

  const lines: string[] = [];
  const namespace = leanIdent(dsl.name || 'Domain');
  lines.push(`namespace ${namespace}`);
  lines.push('');
  lines.push(`structure ${techType('NodeId')} where`);
  // A number, not text: Lean's kernel compares numbers at once but text character by character. With text,
  // looking up the elements took most of the time of a check.
  lines.push('  key : Nat');
  lines.push('  deriving DecidableEq, Repr');
  lines.push('');
  lines.push('-- The WebGME path: the bytes of the number are its characters. Used in messages, not in proofs.');
  lines.push('def _NodeId.path (id : _NodeId) : String :=');
  lines.push('  String.ofList (((List.range (id.key.log2 / 8 + 1)).reverse).map fun i => Char.ofNat (id.key / 256 ^ i % 256))');
  lines.push('');
  lines.push(`class ${techType('Contained')} (parent child : Type) where`);
  lines.push('  children : parent → List child');
  lines.push('');

  const emitted = new Set<string>(['FCO']);

  const pending = new Set(concepts.map(concept => concept.name));
  const ordered: LeanConcept[] = [];
  while (pending.size > 0) {
    let progressed = false;
    for (const concept of concepts) {
      if (!pending.has(concept.name)) {
        continue;
      }
      const needed = [...concept.pointers, ...concept.sets]
        .map(field => field.type.replace(/^(Option |List )/, ''))
        .filter(typeName => concepts.some(other => leanIdent(other.name) === typeName));
      if (concept.base) {
        needed.push(leanIdent(concept.base));
      }
      if (needed.every(typeName => emitted.has(typeName))) {
        ordered.push(concept);
        pending.delete(concept.name);
        emitted.add(leanIdent(concept.name));
        progressed = true;
      }
    }
    if (!progressed) {
      ordered.push(...concepts.filter(concept => pending.has(concept.name)));
      break;
    }
  }

  const emitStructure = (concept: LeanConcept) => {
    const owner = leanIdent(concept.name);
    const parent = concept.base ? leanIdent(concept.base) : null;
    const fields: string[] = [];
    if (!parent) {
      fields.push(`  _id : ${techType('NodeId')}`);
      fields.push(`  _type : ${techType('Type')}`);
      fields.push('  name : String');
      fields.push(`  _containment : List ${techType('NodeId')}`);
      fields.push(`  _parent : Option ${techType('NodeId')}`);
      fields.push(`  _pointers : List (String × ${techType('NodeId')})`);
    }
    for (const attribute of concept.attributes) {
      fields.push(`  ${attribute.name} : ${attribute.type}`);
    }
    for (const pointer of concept.pointers) {
      fields.push(`  ${pointer.name} : ${pointer.type}`);
    }
    for (const set of concept.sets) {
      fields.push(`  ${set.name} : ${set.type}`);
    }
    if (parent && fields.length === 0) {
      lines.push(`structure ${owner} extends ${parent} deriving Repr`);
    } else if (parent) {
      lines.push(`structure ${owner} extends ${parent} where`);
      lines.push(...fields);
      lines.push('  deriving Repr');
    } else {
      lines.push(`structure ${owner} where`);
      lines.push(...fields);
      lines.push('  deriving Repr');
    }
    lines.push('');
    lines.push(`instance : BEq ${owner} where`);
    lines.push('  beq a b := a._id == b._id');
    lines.push('');
    if (parent) {
      lines.push(`instance : Coe ${owner} ${parent} where`);
      lines.push(`  coe := ${owner}.${parentProjection(concept.base as string)}`);
      lines.push('');
    }
  };

  const byName = new Map<string, LeanConcept>();
  for (const concept of [fco, ...concepts]) {
    byName.set(concept.name, concept);
  }
  const related = (concept: LeanConcept, mixins: boolean): LeanConcept[] => {
    const found: LeanConcept[] = [];
    const queue: LeanConcept[] = [concept];
    const guard = new Set<string>();
    while (queue.length > 0) {
      const current = queue.shift() as LeanConcept;
      if (guard.has(current.name)) {
        continue;
      }
      guard.add(current.name);
      found.push(current);
      if (current.base) {
        const base = byName.get(current.base);
        if (base) {
          queue.push(base);
        }
      }
      if (mixins) {
        for (const mixinName of current.mixins) {
          const mixin = byName.get(mixinName);
          if (mixin) {
            queue.push(mixin);
          }
        }
      }
    }
    return found;
  };
  const effectiveContainments = (concept: LeanConcept): ContainmentDef[] => {
    const seen = new Set<string>();
    const rules: ContainmentDef[] = [];
    for (const current of related(concept, true)) {
      for (const rule of current.containments) {
        if (!rule.childType || seen.has(rule.childType)) {
          continue;
        }
        seen.add(rule.childType);
        rules.push(rule);
      }
    }
    return rules;
  };
  const typeClosure = (name: string): string[] => {
    const start = byName.get(name);
    return start ? related(start, true).map(concept => concept.name) : [name];
  };
  const effectivePointers = (concept: LeanConcept): LeanField[] => {
    const seen = new Set<string>();
    const pointers: LeanField[] = [];
    for (const current of related(concept, false)) {
      for (const pointer of current.pointers) {
        if (seen.has(pointer.name)) {
          continue;
        }
        seen.add(pointer.name);
        pointers.push(pointer);
      }
    }
    return pointers;
  };
  const effectiveSets = (concept: LeanConcept): LeanField[] => {
    const seen = new Set<string>();
    const sets: LeanField[] = [];
    for (const current of related(concept, false)) {
      for (const set of current.sets) {
        if (seen.has(set.name)) {
          continue;
        }
        seen.add(set.name);
        sets.push(set);
      }
    }
    return sets;
  };
  const childBounds = (concept: LeanConcept): { min: number | null; max: number | null } => {
    let min: number | null = null;
    let max: number | null = null;
    for (const current of related(concept, true)) {
      if (min === null && current.childMin != null) {
        min = current.childMin;
      }
      if (max === null && current.childMax != null) {
        max = current.childMax;
      }
    }
    return { min, max };
  };

  const span = (min: number | null, max: number | null): string => {
    const low = min != null && min > 0 ? String(min) : '*';
    const high = max != null ? String(max) : '*';
    return `${low}..${high}`;
  };
  const comparison = (countExpr: string, min: number | null, max: number | null): string | null => {
    const low = min != null && min > 0;
    const high = max != null;
    if (low && high) {
      return `(let n := ${countExpr}; n ≥ ${min} && n ≤ ${max})`;
    }
    if (low) {
      return `${countExpr} ≥ ${min}`;
    }
    if (high) {
      return `${countExpr} ≤ ${max}`;
    }
    return null;
  };
  const emitRule = (name: string, owner: string, needsResolve: boolean, comment: string, body: string) => {
    const resolveArg = needsResolve
      ? ` (resolve : ${techType('NodeId')} → Option ${techType('Type')})`
      : '';
    lines.push(`-- ${comment}`);
    lines.push(`def ${name} (m : ${owner})${resolveArg} : Bool :=`);
    lines.push(`  ${body}`);
    lines.push('');
  };
  const memberCount = (set: LeanField, memberType: string): { expr: string; needsResolve: boolean } => {
    const element = set.type.replace(/^List /, '');
    const want = `.${ctorIdent(memberType)}`;
    if (element === techType('NodeId')) {
      return {
        expr: `countOfType m.${set.name} ${want} resolve`,
        needsResolve: true
      };
    }
    if (refSums.has(element)) {
      return {
        expr: `countWhere m.${set.name} ${element}.typeOf ${want}`,
        needsResolve: false
      };
    }
    return {
      expr: `countWhere m.${set.name} (fun item => item._type) ${want}`,
      needsResolve: false
    };
  };

  const emitBounds = (concept: LeanConcept) => {
    const owner = leanIdent(concept.name);
    const fcoView = owner === 'FCO' ? 'm' : 'm.toFCO';
    emitRule(
      derivedIdent('_', concept.name, '_child_type'),
      owner,
      true,
      `Every child of ${owner} has a type ${owner} may contain.`,
      `childrenAllowed ${fcoView} resolve`
    );
    for (const child of effectiveContainments(concept)) {
      const childName = leanIdent(child.childType);
      const body = comparison(
        `countOfType m._containment .${ctorIdent(child.childType)} resolve`,
        child.min,
        child.max
      );
      if (!body) {
        continue;
      }
      emitRule(
        derivedIdent('_', concept.name, '_', child.childType, '_child_cardinality'),
        owner,
        true,
        `${owner} contains ${span(child.min, child.max)} ${childName}.`,
        body
      );
    }
    const totals = childBounds(concept);
    const totalBody = comparison('m._containment.length', totals.min, totals.max);
    if (totalBody) {
      emitRule(
        derivedIdent('_', concept.name, '_child_cardinality'),
        owner,
        false,
        `${owner} contains ${span(totals.min, totals.max)} children.`,
        totalBody
      );
    }
    for (const pointer of effectivePointers(concept)) {
      if (!pointer.required) {
        continue;
      }
      emitRule(
        derivedIdent('_', concept.name, '_', pointer.raw, '_required'),
        owner,
        false,
        `${pointer.name} of ${owner} is set (the META requires it).`,
        `m._pointers.any fun p => p.1 == ${JSON.stringify(pointer.raw)}`
      );
    }
    // The target of a pointer has a type the META allows. A target outside the checked model is not known, and passes.
    for (const pointer of effectivePointers(concept)) {
      if (!pointer.targets || pointer.targets.length === 0) {
        continue;
      }
      const kinds = pointer.targets.map(target => `isA t .${ctorIdent(target)}`).join(' || ');
      emitRule(
        derivedIdent('_', concept.name, '_', pointer.raw, '_target'),
        owner,
        true,
        `${pointer.name} of ${owner} points to a type the META allows.`,
        `(m._pointers.filter fun p => p.1 == ${JSON.stringify(pointer.raw)}).all fun p => ` +
          `match resolve p.2 with | some t => ${kinds} | none => true`
      );
    }
    for (const set of effectiveSets(concept)) {
      const total = comparison(`(m.${set.name}).length`, set.min ?? null, set.max ?? null);
      if (total) {
        emitRule(
          derivedIdent('_', concept.name, '_', set.raw, '_member_cardinality'),
          owner,
          false,
          `${set.name} of ${owner} has ${span(set.min ?? null, set.max ?? null)} members.`,
          total
        );
      }
      for (const member of set.members || []) {
        const counted = memberCount(set, member.memberType);
        const body = comparison(counted.expr, member.min, member.max);
        if (!body) {
          continue;
        }
        const memberName = leanIdent(member.memberType);
        emitRule(
          derivedIdent('_', concept.name, '_', set.raw, '_', member.memberType, '_member_cardinality'),
          owner,
          counted.needsResolve,
          `${set.name} of ${owner} has ${span(member.min, member.max)} ${memberName} members.`,
          body
        );
      }
    }
  };

  const emitConcept = (concept: LeanConcept) => {
    const typeName = leanIdent(concept.name);
    lines.push(`-- ${typeName} definitions`);
    emitStructure(concept);
    emitted.add(typeName);
  };

  const emitMetaRules = () => {
    const allConcepts = [fco, ...concepts];
    // One arm per concept: its type, bases and mixins. A two-argument match over every
    // (concept, ancestor) pair does not compile for metamodels with hundreds of concepts.
    lines.push('def ancestors : _Type → List _Type');
    for (const concept of allConcepts) {
      const closure = typeClosure(concept.name).map(name => `.${ctorIdent(name)}`);
      lines.push(`  | .${ctorIdent(concept.name)} => [${closure.join(', ')}]`);
    }
    lines.push('');
    lines.push('def isA (child parent : _Type) : Bool :=');
    lines.push('  (ancestors child).contains parent');
    lines.push('');
    lines.push('def allowed (parent child : _Type) : Bool :=');
    lines.push('  match parent with');
    let holdsNothing = false;
    for (const concept of allConcepts) {
      const rules = effectiveContainments(concept);
      if (rules.length === 0) {
        holdsNothing = true;
        continue;
      }
      const checks = rules.map(rule => `isA child .${ctorIdent(rule.childType)}`);
      lines.push(`  | .${ctorIdent(concept.name)} => ${checks.join(' || ')}`);
    }
    // Lean refuses a last case that no concept is left for.
    if (holdsNothing) {
      lines.push('  | _ => false');
    }
    lines.push('');
    lines.push('def countOfType (ids : List _NodeId) (want : _Type) (resolve : _NodeId → Option _Type) : Nat :=');
    lines.push('  ids.foldl (fun acc id =>');
    lines.push('    match resolve id with');
    lines.push('    | some t => if isA t want then acc + 1 else acc');
    lines.push('    | none => acc) 0');
    lines.push('');
    lines.push('def countWhere {α : Type} (items : List α) (typeOf : α → _Type) (want : _Type) : Nat :=');
    lines.push('  items.foldl (fun acc item => if isA (typeOf item) want then acc + 1 else acc) 0');
    lines.push('');
    lines.push('def childrenAllowed (n : FCO) (resolve : _NodeId → Option _Type) : Bool :=');
    lines.push('  n._containment.all fun id =>');
    lines.push('    match resolve id with');
    lines.push('    | some t => allowed n._type t');
    lines.push('    | none => false');
    lines.push('');
    lines.push('def parentOf (n : FCO) : Option _NodeId :=');
    lines.push('  n._parent');
    lines.push('');
    for (const concept of allConcepts) {
      emitBounds(concept);
    }
  };

  lines.push(`inductive ${techType('Type')} where`);
  for (const conceptName of ['FCO', ...ordered.map(concept => concept.name)]) {
    lines.push(`  | ${ctorIdent(conceptName)}`);
  }
  lines.push('  deriving DecidableEq, Repr');
  lines.push('');

  emitted.clear();
  emitConcept(fco);
  const waiting = new Map(ordered.map(concept => [leanIdent(concept.name), concept]));
  const structReady = (typeName: string) => !waiting.has(typeName);
  while (waiting.size > 0) {
    let progressed = false;
    for (const [typeName, concept] of waiting) {
      if (concept.base && !structReady(leanIdent(concept.base))) {
        continue;
      }
      const fieldTypes = [...concept.pointers, ...concept.sets]
        .map(field => field.type.replace(/^(?:Option |List )/, ''))
        .filter(name => waiting.has(name) || refSums.has(name));
      const blocked = fieldTypes.some(name => {
        if (refSums.has(name)) {
          return !emitted.has(name);
        }
        return !structReady(name) && waiting.has(name);
      });
      const needsRef = fieldTypes.some(name => refSums.has(name) && !emitted.has(name));
      if (blocked || needsRef) {
        continue;
      }
      emitConcept(concept);
      waiting.delete(typeName);
      progressed = true;
    }
    if (!progressed) {
      for (const [refType, members] of refSums) {
        if (emitted.has(refType)) {
          continue;
        }
        if (members.some(member => waiting.has(leanIdent(member)))) {
          continue;
        }
        lines.push(`inductive ${refType} where`);
        for (const member of members) {
          lines.push(`  | ${ctorIdent(member)} : ${leanIdent(member)} → ${refType}`);
        }
        lines.push('  deriving Repr');
        lines.push('');
        lines.push(`def ${refType}._id : ${refType} → ${techType('NodeId')}`);
        for (const member of members) {
          lines.push(`  | .${ctorIdent(member)} node => node._id`);
        }
        lines.push('');
        lines.push(`def ${refType}.typeOf : ${refType} → ${techType('Type')}`);
        for (const member of members) {
          lines.push(`  | .${ctorIdent(member)} node => node._type`);
        }
        lines.push('');
        lines.push(`instance : BEq ${refType} where`);
        lines.push('  beq a b := a._id == b._id');
        lines.push('');
        emitted.add(refType);
        progressed = true;
      }
    }
    if (!progressed) {
      for (const concept of waiting.values()) {
        emitConcept(concept);
      }
      break;
    }
  }

  emitMetaRules();
  return lines.join('\n');
}
