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
      // Every pointer is an Option: a target outside the checked model has no value to embed. WebGME has no
      // required pointer: a pointer's min/max come from the code it shares with sets and are never checked, so
      // no META rule is made from them. A user who needs a pointer set writes that as a constraint.
      pointers: type.pointers.map((pointer) => ({
        name: memberIdent(type.name, pointer.name),
        raw: pointer.name,
        type: `Option ${targetTypeOf(type.name, pointer.targetTypes)}`,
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
    lines.push("-- The node's GUID as WebGME writes it, 8-4-4-4-12 hex digits. Used in messages, not in proofs.");
    lines.push("def _NodeId.guid (id : _NodeId) : String :=");
    lines.push("  String.ofList ((List.range 32).foldr (fun i rest => (if i = 8 \u2228 i = 12 \u2228 i = 16 \u2228 i = 20 then ['-'] else []) ++");
    lines.push("    Nat.digitChar (id.key / 16 ^ (31 - i) % 16) :: rest) [])");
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
        fields.push("  _nullPointers : List String := []");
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
    const emitConcept = (concept) => {
      const typeName = leanIdent(concept.name);
      lines.push(`-- ${typeName} definitions`);
      emitStructure(concept);
      emitted.add(typeName);
    };
    const byName = /* @__PURE__ */ new Map();
    for (const concept of [fco, ...concepts]) {
      byName.set(concept.name, concept);
    }
    const typeClosure = (name) => {
      const start = byName.get(name);
      if (!start) {
        return [name];
      }
      const found = [];
      const queue = [start];
      while (queue.length > 0) {
        const current = queue.shift();
        if (found.includes(current.name)) {
          continue;
        }
        found.push(current.name);
        for (const next of [current.base, ...current.mixins]) {
          const concept = next ? byName.get(next) : void 0;
          if (concept) {
            queue.push(concept);
          }
        }
      }
      return found;
    };
    const emitTypeHelpers = () => {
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
      lines.push("def parentOf (n : FCO) : Option _NodeId :=");
      lines.push("  n._parent");
      lines.push("");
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
    emitTypeHelpers();
    return lines.join("\n");
  }
  return __toCommonJS(leanFix_exports);
})();

return WebGMELeanFix;
}));
