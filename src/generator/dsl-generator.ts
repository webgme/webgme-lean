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
    // Every pointer is an Option: a target outside the checked model has no value to embed. WebGME has no
    // required pointer: a pointer's min/max come from the code it shares with sets and are never checked, so
    // no META rule is made from them. A user who needs a pointer set writes that as a constraint.
    pointers: type.pointers.map(pointer => ({
      name: memberIdent(type.name, pointer.name),
      raw: pointer.name,
      type: `Option ${targetTypeOf(type.name, pointer.targetTypes)}`,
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
  // The node's GUID as a number: it stays with the node from one version of the project to the next. A number,
  // not text: Lean's kernel compares numbers at once but text character by character.
  lines.push('  key : Nat');
  lines.push('  deriving DecidableEq, Repr');
  lines.push('');
  lines.push('-- The node\'s GUID as WebGME writes it, 8-4-4-4-12 hex digits. Used in messages, not in proofs.');
  lines.push('def _NodeId.guid (id : _NodeId) : String :=');
  lines.push('  String.ofList ((List.range 32).foldr (fun i rest => (if i = 8 ∨ i = 12 ∨ i = 16 ∨ i = 20 then [\'-\'] else []) ++');
  lines.push('    Nat.digitChar (id.key / 16 ^ (31 - i) % 16) :: rest) [])');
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
      // Pointers set to null: set, but with no target. An unset pointer is in neither list.
      fields.push('  _nullPointers : List String := []');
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

  const emitConcept = (concept: LeanConcept) => {
    const typeName = leanIdent(concept.name);
    lines.push(`-- ${typeName} definitions`);
    emitStructure(concept);
    emitted.add(typeName);
  };

  const byName = new Map<string, LeanConcept>();
  for (const concept of [fco, ...concepts]) {
    byName.set(concept.name, concept);
  }
  // The concepts `name` is: itself, then breadth first its bases and mixins.
  const typeClosure = (name: string): string[] => {
    const start = byName.get(name);
    if (!start) {
      return [name];
    }
    const found: string[] = [];
    const queue: LeanConcept[] = [start];
    while (queue.length > 0) {
      const current = queue.shift() as LeanConcept;
      if (found.includes(current.name)) {
        continue;
      }
      found.push(current.name);
      for (const next of [current.base, ...current.mixins]) {
        const concept = next ? byName.get(next) : undefined;
        if (concept) {
          queue.push(concept);
        }
      }
    }
    return found;
  };
  // Which concepts each concept is (bases and mixins), for user rules and the generator's self-checks. The META
  // rules themselves are not generated: lean/WebGMELean/Metamodel.lean says what the META requires of a node.
  const emitTypeHelpers = () => {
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
    lines.push('def parentOf (n : FCO) : Option _NodeId :=');
    lines.push('  n._parent');
    lines.push('');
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

  emitTypeHelpers();
  return lines.join('\n');
}
