(function (root, factory) {
    if (typeof module === 'object' && module && module.exports) {
        module.exports = factory();
    } else if (typeof define === 'function' && define.amd) {
        define([], factory);
    }
}(this, function () {
"use strict";
var WebGMELeanFix = (() => {
  var __defProp = Object.defineProperty;
  var __getOwnPropDesc = Object.getOwnPropertyDescriptor;
  var __getOwnPropNames = Object.getOwnPropertyNames;
  var __hasOwnProp = Object.prototype.hasOwnProperty;
  var __export = (target, all) => {
    for (var name in all)
      __defProp(target, name, { get: all[name], enumerable: true });
  };
  var __copyProps = (to, from, except, desc) => {
    if (from && typeof from === "object" || typeof from === "function") {
      for (let key of __getOwnPropNames(from))
        if (!__hasOwnProp.call(to, key) && key !== except)
          __defProp(to, key, { get: () => from[key], enumerable: !(desc = __getOwnPropDesc(from, key)) || desc.enumerable });
    }
    return to;
  };
  var __toCommonJS = (mod) => __copyProps(__defProp({}, "__esModule", { value: true }), mod);

  // src/generator/leanFix.ts
  var leanFix_exports = {};
  __export(leanFix_exports, {
    LEAN_RESERVED: () => LEAN_RESERVED,
    LeanNameError: () => LeanNameError,
    assertUserName: () => assertUserName,
    conceptKeys: () => conceptKeys,
    ctorIdent: () => ctorIdent,
    derivedIdent: () => derivedIdent,
    generateDomainDSL: () => generateDomainDSL,
    generateLeanTypes: () => generateLeanTypes,
    isLeanNameable: () => isLeanNameable,
    leanAtom: () => leanAtom,
    parentProjection: () => parentProjection
  });

  // src/generator/lean-names.ts
  var LEAN_RESERVED = /* @__PURE__ */ new Set([
    "abbrev",
    "at",
    "attribute",
    "axiom",
    "break",
    "by",
    "calc",
    "catch",
    "class",
    "continue",
    "decreasing_by",
    "def",
    "deriving",
    "do",
    "elab",
    "else",
    "end",
    "example",
    "exists",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "have",
    "hiding",
    "if",
    "import",
    "in",
    "include",
    "inductive",
    "infix",
    "infixl",
    "infixr",
    "instance",
    "let",
    "local",
    "macro",
    "macro_rules",
    "match",
    "mut",
    "mutual",
    "namespace",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "notation",
    "omit",
    "opaque",
    "open",
    "partial",
    "postfix",
    "prefix",
    "private",
    "protected",
    "Prop",
    "public",
    "renaming",
    "return",
    "scoped",
    "section",
    "set_option",
    "show",
    "Sort",
    "structure",
    "suffices",
    "syntax",
    "termination_by",
    "then",
    "theorem",
    "true",
    "try",
    "Type",
    "universe",
    "unless",
    "unsafe",
    "variable",
    "where",
    "with"
  ]);
  var PLAIN = /^[A-Za-z_][A-Za-z0-9_']*$/;
  var UNQUOTABLE = /[«»\u0000-\u001f\u007f]/;
  var LeanNameError = class extends Error {
    constructor(message) {
      super(message);
      this.name = "LeanNameError";
    }
  };
  function isLeanNameable(raw) {
    return typeof raw === "string" && raw.length > 0 && !UNQUOTABLE.test(raw);
  }
  function leanAtom(raw) {
    if (!isLeanNameable(raw)) {
      throw new LeanNameError(
        `Lean cannot name ${JSON.stringify(raw)}: a name must be non-empty and contain no \xAB, \xBB or control characters.`
      );
    }
    if (PLAIN.test(raw) && !LEAN_RESERVED.has(raw)) {
      return raw;
    }
    return `\xAB${raw}\xBB`;
  }
  function ctorIdent(conceptKey) {
    return leanAtom(`c${conceptKey}`);
  }
  function parentProjection(baseKey) {
    return leanAtom(`to${baseKey}`);
  }
  function derivedIdent(...parts) {
    return leanAtom(parts.join(""));
  }
  function assertUserName(raw, what) {
    if (!isLeanNameable(raw)) {
      leanAtom(raw);
    }
    if (raw.startsWith("_")) {
      throw new LeanNameError(
        `${what} ${JSON.stringify(raw)} starts with "_", which is reserved for generated Lean names.`
      );
    }
  }
  function guidHex(guid) {
    return String(guid || "").replace(/-/g, "").toLowerCase();
  }
  function conceptKeys(entries) {
    const keys = /* @__PURE__ */ new Map();
    const byName = /* @__PURE__ */ new Map();
    for (const entry of entries) {
      assertUserName(entry.name, "Concept name");
      const group = byName.get(entry.name) || [];
      group.push(entry);
      byName.set(entry.name, group);
    }
    for (const [name, group] of byName) {
      if (group.length === 1) {
        keys.set(group[0].path, name);
        continue;
      }
      const byFqn = /* @__PURE__ */ new Map();
      for (const entry of group) {
        const fqn = entry.fullyQualifiedName || name;
        const same = byFqn.get(fqn) || [];
        same.push(entry);
        byFqn.set(fqn, same);
      }
      for (const [fqn, same] of byFqn) {
        if (same.length === 1) {
          keys.set(same[0].path, fqn);
          continue;
        }
        const short = same.map((entry) => guidHex(entry.guid).slice(0, 8));
        const width = new Set(short).size === same.length && short.every(Boolean) ? 8 : 32;
        for (const entry of same) {
          const hex = guidHex(entry.guid).slice(0, width);
          if (!hex) {
            throw new LeanNameError(`Concept ${fqn} at ${entry.path} shares its name and has no GUID to tell it apart.`);
          }
          keys.set(entry.path, `${fqn}#${hex}`);
        }
      }
    }
    const owners = /* @__PURE__ */ new Map();
    for (const [path, key] of keys) {
      leanAtom(key);
      const other = owners.get(key);
      if (other !== void 0) {
        throw new LeanNameError(`Concepts at ${other} and ${path} both get the key ${JSON.stringify(key)}.`);
      }
      owners.set(key, path);
    }
    return keys;
  }

  // src/generator/dsl-generator.ts
  function generateDomainDSL(metamodel) {
    const keywords = [];
    const typeDefinitions = [];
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
  function mapAttributeType(attrType) {
    switch (attrType) {
      case "string":
      case "asset":
        return { type: "string", leanType: "String" };
      case "integer":
        return { type: "int", leanType: "Int" };
      case "float":
        return { type: "float", leanType: "Float" };
      case "boolean":
        return { type: "bool", leanType: "Bool" };
      default:
        return { type: "string", leanType: "String" };
    }
  }
  function generateTypeDefinition(node) {
    return {
      name: node.name,
      baseType: node.baseType,
      mixins: node.mixins || [],
      childMin: node.childMin ?? null,
      childMax: node.childMax ?? null,
      attributes: node.attributes.map((attr) => {
        const { type, leanType } = mapAttributeType(attr.type);
        return {
          name: attr.name,
          type,
          leanType
        };
      }),
      pointers: node.pointers.map((ptr) => ({
        name: ptr.name,
        targetTypes: ptr.targetTypes,
        optional: ptr.min === 0
      })),
      sets: node.sets.map((set) => ({
        name: set.name,
        memberTypes: set.memberTypes,
        min: set.min,
        max: set.max,
        members: set.members || []
      })),
      containments: node.containments.map((cont) => ({
        childType: cont.childType,
        min: cont.min,
        max: cont.max
      }))
    };
  }
  var leanIdent = leanAtom;
  function memberIdent(owner, member) {
    assertUserName(member, `Member of ${owner}`);
    return leanAtom(member);
  }
  function techType(name) {
    return `_${name}`;
  }
  function reaches(start, goal, adjacent) {
    if (start === goal) {
      return true;
    }
    const seen = /* @__PURE__ */ new Set([start]);
    const stack = [...adjacent.get(start) || []];
    while (stack.length > 0) {
      const next = stack.pop();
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
  function generateLeanTypes(dsl) {
    const types = dsl.typeDefinitions;
    const adjacent = /* @__PURE__ */ new Map();
    for (const type of types) {
      const targets = [
        ...type.pointers.flatMap((pointer) => pointer.targetTypes),
        ...type.sets.flatMap((set) => set.memberTypes)
      ];
      adjacent.set(type.name, targets);
    }
    const refSums = /* @__PURE__ */ new Map();
    const targetTypeOf = (owner, targets) => {
      if (targets.length === 0 || targets.some((target) => reaches(target, owner, adjacent))) {
        return techType("NodeId");
      }
      if (targets.length === 1) {
        return leanIdent(targets[0]);
      }
      const refName = derivedIdent("_", ...targets, "Ref");
      refSums.set(refName, targets);
      return refName;
    };
    const toConcept = (type, base) => ({
      name: type.name,
      base,
      mixins: type.mixins || [],
      childMin: type.childMin ?? null,
      childMax: type.childMax ?? null,
      attributes: type.attributes.filter((attribute) => attribute.name !== "name").map((attribute) => ({
        name: memberIdent(type.name, attribute.name),
        raw: attribute.name,
        type: attribute.leanType
      })),
      // Every pointer is an Option: WebGME does not enforce a required pointer, and a target outside
      // the checked model has no value to embed. "Required" is a META rule over `_pointers`.
      pointers: type.pointers.map((pointer) => ({
        name: memberIdent(type.name, pointer.name),
        raw: pointer.name,
        type: `Option ${targetTypeOf(type.name, pointer.targetTypes)}`,
        required: !pointer.optional,
        targets: pointer.targetTypes
      })),
      sets: type.sets.map((set) => ({
        name: memberIdent(type.name, set.name),
        raw: set.name,
        type: `List ${targetTypeOf(type.name, set.memberTypes)}`,
        min: set.min,
        max: set.max,
        members: set.members || []
      })),
      containments: type.containments
    });
    const fcoNode = types.find((type) => type.name === "FCO");
    const fco = fcoNode ? toConcept(fcoNode, null) : {
      name: "FCO",
      base: null,
      mixins: [],
      childMin: null,
      childMax: null,
      attributes: [],
      pointers: [],
      sets: [],
      containments: []
    };
    const concepts = types.filter((type) => type.name !== "FCO").map((type) => toConcept(type, type.baseType || "FCO"));
    const conceptByName = new Map([fco, ...concepts].map((concept) => [concept.name, concept]));
    const ancestorFields = (concept) => {
      const names = /* @__PURE__ */ new Set(["name"]);
      const seen = /* @__PURE__ */ new Set([concept.name]);
      let current = concept.base ? conceptByName.get(concept.base) : void 0;
      while (current && !seen.has(current.name)) {
        seen.add(current.name);
        for (const field of [...current.attributes, ...current.pointers, ...current.sets]) {
          names.add(field.raw);
        }
        current = current.base ? conceptByName.get(current.base) : void 0;
      }
      return names;
    };
    for (const concept of concepts) {
      const inherited = ancestorFields(concept);
      const own = (field) => !inherited.has(field.raw);
      concept.attributes = concept.attributes.filter(own);
      concept.pointers = concept.pointers.filter(own);
      concept.sets = concept.sets.filter(own);
    }
    const lines = [];
    const namespace = leanIdent(dsl.name || "Domain");
    lines.push(`namespace ${namespace}`);
    lines.push("");
    lines.push(`structure ${techType("NodeId")} where`);
    lines.push("  key : Nat");
    lines.push("  deriving DecidableEq, Repr");
    lines.push("");
    lines.push("-- The WebGME path: the bytes of the number are its characters. Used in messages, not in proofs.");
    lines.push("def _NodeId.path (id : _NodeId) : String :=");
    lines.push("  String.ofList (((List.range (id.key.log2 / 8 + 1)).reverse).map fun i => Char.ofNat (id.key / 256 ^ i % 256))");
    lines.push("");
    lines.push(`class ${techType("Contained")} (parent child : Type) where`);
    lines.push("  children : parent \u2192 List child");
    lines.push("");
    const emitted = /* @__PURE__ */ new Set(["FCO"]);
    const pending = new Set(concepts.map((concept) => concept.name));
    const ordered = [];
    while (pending.size > 0) {
      let progressed = false;
      for (const concept of concepts) {
        if (!pending.has(concept.name)) {
          continue;
        }
        const needed = [...concept.pointers, ...concept.sets].map((field) => field.type.replace(/^(Option |List )/, "")).filter((typeName) => concepts.some((other) => leanIdent(other.name) === typeName));
        if (concept.base) {
          needed.push(leanIdent(concept.base));
        }
        if (needed.every((typeName) => emitted.has(typeName))) {
          ordered.push(concept);
          pending.delete(concept.name);
          emitted.add(leanIdent(concept.name));
          progressed = true;
        }
      }
      if (!progressed) {
        ordered.push(...concepts.filter((concept) => pending.has(concept.name)));
        break;
      }
    }
    const emitStructure = (concept) => {
      const owner = leanIdent(concept.name);
      const parent = concept.base ? leanIdent(concept.base) : null;
      const fields = [];
      if (!parent) {
        fields.push(`  _id : ${techType("NodeId")}`);
        fields.push(`  _type : ${techType("Type")}`);
        fields.push("  name : String");
        fields.push(`  _containment : List ${techType("NodeId")}`);
        fields.push(`  _parent : Option ${techType("NodeId")}`);
        fields.push(`  _pointers : List (String \xD7 ${techType("NodeId")})`);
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
        lines.push("  deriving Repr");
      } else {
        lines.push(`structure ${owner} where`);
        lines.push(...fields);
        lines.push("  deriving Repr");
      }
      lines.push("");
      lines.push(`instance : BEq ${owner} where`);
      lines.push("  beq a b := a._id == b._id");
      lines.push("");
      if (parent) {
        lines.push(`instance : Coe ${owner} ${parent} where`);
        lines.push(`  coe := ${owner}.${parentProjection(concept.base)}`);
        lines.push("");
      }
    };
    const byName = /* @__PURE__ */ new Map();
    for (const concept of [fco, ...concepts]) {
      byName.set(concept.name, concept);
    }
    const related = (concept, mixins) => {
      const found = [];
      const queue = [concept];
      const guard = /* @__PURE__ */ new Set();
      while (queue.length > 0) {
        const current = queue.shift();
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
    const effectiveContainments = (concept) => {
      const seen = /* @__PURE__ */ new Set();
      const rules = [];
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
    const typeClosure = (name) => {
      const start = byName.get(name);
      return start ? related(start, true).map((concept) => concept.name) : [name];
    };
    const effectivePointers = (concept) => {
      const seen = /* @__PURE__ */ new Set();
      const pointers = [];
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
    const effectiveSets = (concept) => {
      const seen = /* @__PURE__ */ new Set();
      const sets = [];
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
    const childBounds = (concept) => {
      let min = null;
      let max = null;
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
    const span = (min, max) => {
      const low = min != null && min > 0 ? String(min) : "*";
      const high = max != null ? String(max) : "*";
      return `${low}..${high}`;
    };
    const comparison = (countExpr, min, max) => {
      const low = min != null && min > 0;
      const high = max != null;
      if (low && high) {
        return `(let n := ${countExpr}; n \u2265 ${min} && n \u2264 ${max})`;
      }
      if (low) {
        return `${countExpr} \u2265 ${min}`;
      }
      if (high) {
        return `${countExpr} \u2264 ${max}`;
      }
      return null;
    };
    const emitRule = (name, owner, needsResolve, comment, body) => {
      const resolveArg = needsResolve ? ` (resolve : ${techType("NodeId")} \u2192 Option ${techType("Type")})` : "";
      lines.push(`-- ${comment}`);
      lines.push(`def ${name} (m : ${owner})${resolveArg} : Bool :=`);
      lines.push(`  ${body}`);
      lines.push("");
    };
    const memberCount = (set, memberType) => {
      const element = set.type.replace(/^List /, "");
      const want = `.${ctorIdent(memberType)}`;
      if (element === techType("NodeId")) {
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
    const emitBounds = (concept) => {
      const owner = leanIdent(concept.name);
      const fcoView = owner === "FCO" ? "m" : "m.toFCO";
      emitRule(
        derivedIdent("_", concept.name, "_child_type"),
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
          derivedIdent("_", concept.name, "_", child.childType, "_child_cardinality"),
          owner,
          true,
          `${owner} contains ${span(child.min, child.max)} ${childName}.`,
          body
        );
      }
      const totals = childBounds(concept);
      const totalBody = comparison("m._containment.length", totals.min, totals.max);
      if (totalBody) {
        emitRule(
          derivedIdent("_", concept.name, "_child_cardinality"),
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
          derivedIdent("_", concept.name, "_", pointer.raw, "_required"),
          owner,
          false,
          `${pointer.name} of ${owner} is set (the META requires it).`,
          `m._pointers.any fun p => p.1 == ${JSON.stringify(pointer.raw)}`
        );
      }
      for (const pointer of effectivePointers(concept)) {
        if (!pointer.targets || pointer.targets.length === 0) {
          continue;
        }
        const kinds = pointer.targets.map((target) => `isA t .${ctorIdent(target)}`).join(" || ");
        emitRule(
          derivedIdent("_", concept.name, "_", pointer.raw, "_target"),
          owner,
          true,
          `${pointer.name} of ${owner} points to a type the META allows.`,
          `(m._pointers.filter fun p => p.1 == ${JSON.stringify(pointer.raw)}).all fun p => match resolve p.2 with | some t => ${kinds} | none => true`
        );
      }
      for (const set of effectiveSets(concept)) {
        const total = comparison(`(m.${set.name}).length`, set.min ?? null, set.max ?? null);
        if (total) {
          emitRule(
            derivedIdent("_", concept.name, "_", set.raw, "_member_cardinality"),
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
            derivedIdent("_", concept.name, "_", set.raw, "_", member.memberType, "_member_cardinality"),
            owner,
            counted.needsResolve,
            `${set.name} of ${owner} has ${span(member.min, member.max)} ${memberName} members.`,
            body
          );
        }
      }
    };
    const emitConcept = (concept) => {
      const typeName = leanIdent(concept.name);
      lines.push(`-- ${typeName} definitions`);
      emitStructure(concept);
      emitted.add(typeName);
    };
    const emitMetaRules = () => {
      const allConcepts = [fco, ...concepts];
      lines.push("def ancestors : _Type \u2192 List _Type");
      for (const concept of allConcepts) {
        const closure = typeClosure(concept.name).map((name) => `.${ctorIdent(name)}`);
        lines.push(`  | .${ctorIdent(concept.name)} => [${closure.join(", ")}]`);
      }
      lines.push("");
      lines.push("def isA (child parent : _Type) : Bool :=");
      lines.push("  (ancestors child).contains parent");
      lines.push("");
      lines.push("def allowed (parent child : _Type) : Bool :=");
      lines.push("  match parent with");
      let holdsNothing = false;
      for (const concept of allConcepts) {
        const rules = effectiveContainments(concept);
        if (rules.length === 0) {
          holdsNothing = true;
          continue;
        }
        const checks = rules.map((rule) => `isA child .${ctorIdent(rule.childType)}`);
        lines.push(`  | .${ctorIdent(concept.name)} => ${checks.join(" || ")}`);
      }
      if (holdsNothing) {
        lines.push("  | _ => false");
      }
      lines.push("");
      lines.push("def countOfType (ids : List _NodeId) (want : _Type) (resolve : _NodeId \u2192 Option _Type) : Nat :=");
      lines.push("  ids.foldl (fun acc id =>");
      lines.push("    match resolve id with");
      lines.push("    | some t => if isA t want then acc + 1 else acc");
      lines.push("    | none => acc) 0");
      lines.push("");
      lines.push("def countWhere {\u03B1 : Type} (items : List \u03B1) (typeOf : \u03B1 \u2192 _Type) (want : _Type) : Nat :=");
      lines.push("  items.foldl (fun acc item => if isA (typeOf item) want then acc + 1 else acc) 0");
      lines.push("");
      lines.push("def childrenAllowed (n : FCO) (resolve : _NodeId \u2192 Option _Type) : Bool :=");
      lines.push("  n._containment.all fun id =>");
      lines.push("    match resolve id with");
      lines.push("    | some t => allowed n._type t");
      lines.push("    | none => false");
      lines.push("");
      lines.push("def parentOf (n : FCO) : Option _NodeId :=");
      lines.push("  n._parent");
      lines.push("");
      for (const concept of allConcepts) {
        emitBounds(concept);
      }
    };
    lines.push(`inductive ${techType("Type")} where`);
    for (const conceptName of ["FCO", ...ordered.map((concept) => concept.name)]) {
      lines.push(`  | ${ctorIdent(conceptName)}`);
    }
    lines.push("  deriving DecidableEq, Repr");
    lines.push("");
    emitted.clear();
    emitConcept(fco);
    const waiting = new Map(ordered.map((concept) => [leanIdent(concept.name), concept]));
    const structReady = (typeName) => !waiting.has(typeName);
    while (waiting.size > 0) {
      let progressed = false;
      for (const [typeName, concept] of waiting) {
        if (concept.base && !structReady(leanIdent(concept.base))) {
          continue;
        }
        const fieldTypes = [...concept.pointers, ...concept.sets].map((field) => field.type.replace(/^(?:Option |List )/, "")).filter((name) => waiting.has(name) || refSums.has(name));
        const blocked = fieldTypes.some((name) => {
          if (refSums.has(name)) {
            return !emitted.has(name);
          }
          return !structReady(name) && waiting.has(name);
        });
        const needsRef = fieldTypes.some((name) => refSums.has(name) && !emitted.has(name));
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
          if (members.some((member) => waiting.has(leanIdent(member)))) {
            continue;
          }
          lines.push(`inductive ${refType} where`);
          for (const member of members) {
            lines.push(`  | ${ctorIdent(member)} : ${leanIdent(member)} \u2192 ${refType}`);
          }
          lines.push("  deriving Repr");
          lines.push("");
          lines.push(`def ${refType}._id : ${refType} \u2192 ${techType("NodeId")}`);
          for (const member of members) {
            lines.push(`  | .${ctorIdent(member)} node => node._id`);
          }
          lines.push("");
          lines.push(`def ${refType}.typeOf : ${refType} \u2192 ${techType("Type")}`);
          for (const member of members) {
            lines.push(`  | .${ctorIdent(member)} node => node._type`);
          }
          lines.push("");
          lines.push(`instance : BEq ${refType} where`);
          lines.push("  beq a b := a._id == b._id");
          lines.push("");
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
    return lines.join("\n");
  }
  return __toCommonJS(leanFix_exports);
})();

return WebGMELeanFix;
}));
