"use strict";
var __create = Object.create;
var __defProp = Object.defineProperty;
var __getOwnPropDesc = Object.getOwnPropertyDescriptor;
var __getOwnPropNames = Object.getOwnPropertyNames;
var __getProtoOf = Object.getPrototypeOf;
var __hasOwnProp = Object.prototype.hasOwnProperty;
var __esm = (fn, res) => function __init() {
  return fn && (res = (0, fn[__getOwnPropNames(fn)[0]])(fn = 0)), res;
};
var __commonJS = (cb, mod) => function __require() {
  return mod || (0, cb[__getOwnPropNames(cb)[0]])((mod = { exports: {} }).exports, mod), mod.exports;
};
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
var __toESM = (mod, isNodeMode, target) => (target = mod != null ? __create(__getProtoOf(mod)) : {}, __copyProps(
  // If the importer is in node compatibility mode or this is not an ESM
  // file that has been converted to a CommonJS file using a Babel-
  // compatible transform (i.e. "__esModule" has not been set), then set
  // "default" to the CommonJS "module.exports" for node compatibility.
  isNodeMode || !mod || !mod.__esModule ? __defProp(target, "default", { value: mod, enumerable: true }) : target,
  mod
));
var __toCommonJS = (mod) => __copyProps(__defProp({}, "__esModule", { value: true }), mod);

// src/nl/domain-context.ts
var domain_context_exports = {};
__export(domain_context_exports, {
  createDomainContext: () => createDomainContext,
  generateCompactContext: () => generateCompactContext
});
function createDomainContext(domainDSL) {
  return {
    systemPrompt: generateSystemPrompt(domainDSL),
    syntaxReference: generateSyntaxReference(),
    typeDescriptions: generateTypeDescriptions(domainDSL),
    examples: generateExamples(domainDSL)
  };
}
function generateSystemPrompt(dsl) {
  const typeNames = dsl.keywords.join(", ");
  return `You are an expert in formal constraint specification for WebGME domain models.
Your task is to translate between natural language descriptions and a domain-specific constraint language.

This domain has the following types: ${typeNames}

The constraint language uses first-order logic with quantifiers (forall, exists, one) and supports:
- Navigation through attributes (node.attrName)
- Navigation through pointers (node->ptrName) - use arrow notation to avoid ambiguity with attributes
- Navigation through sets (node[setName])
- Logical operators (and, or, not, implies)
- Comparison operators (==, !=, <, <=, >, >=)
- Built-in functions (count, isEmpty, unique, descendants, supported)

When translating natural language to constraints:
1. Identify the types and relationships mentioned
2. Determine if it's a universal (forall) or existential (exists) statement
3. Introduce every quantifier body with a colon. where is only a filter before that colon
4. Put parentheses around a quantifier that is used as an expression, including after not
5. Use descriptive constraint names

When explaining constraints in natural language:
1. Describe what the constraint enforces in plain English
2. Explain the severity level (error, warning, info)
3. Give examples of valid and invalid model configurations`;
}
function generateSyntaxReference() {
  return `## Constraint Language Syntax Reference

### Constraint Structure
\`\`\`
constraintset <Name> for <RootType>

constraint <ConstraintName> [severity]
// Comment describing the constraint
<expression>
\`\`\`

### Quantifiers
\`descendants(<Type>)\` is every \`<Type>\` at any depth below the checked node. Use it unless the description
says "directly". A bare \`<Type>\` is only the direct children of the checked node, and misses the rest.
\`descendants(<Type>, m)\` is every \`<Type>\` below one particular node \`m\`.
The colon starts the body. where is a filter and always comes before the colon. Do not write where in place of the colon.

\`\`\`
forall <var> in descendants(<Type>): <body>
exists <var> in descendants(<Type>): <body>
one <var> in descendants(<Type>): <body>
forall <var> in descendants(<Type>) where <filter>: <body>
\`\`\`

\`one\` says that the body holds for exactly one of them. A quantifier ranges over one type: for "an A or a B",
join two quantifiers with \`or\`.

not, and, or, and implies apply to expressions. A quantifier used as an expression is written in parentheses,
on both sides of and, or and implies.

\`\`\`
forall init in descendants(InitState):
  not (exists trans in descendants(Transition): trans->dst == init)

forall x in descendants(Item):
  (exists a in descendants(First): a->target == x) or (exists b in descendants(Second): b->target == x)
\`\`\`

Do not write \`not exists\` or \`forall init in InitState where\` when the next part is the body.

### Operators
- Logical: \`and\`, \`or\`, \`not\`, \`implies\`
- Comparison: \`==\`, \`!=\`, \`<\`, \`<=\`, \`>\`, \`>=\`
- Membership: \`in\`

### Navigation
- Attribute: \`node.attributeName\` (e.g., \`state.name\`)
- Pointer: \`node->pointerName\` (e.g., \`transition->source\`) - always use arrow notation
- Set: \`node[setName]\` (e.g., \`container[members]\`)
- Children: \`node.children\`
- Parent: \`node.parent\`

Note: Dot notation (.) is reserved for attributes only. Use arrow notation (->) for pointers
to avoid ambiguity when attribute and pointer names might clash.

### Built-in Functions
- \`count(collection)\` - Number of elements
- \`isEmpty(collection)\` - Check if empty
- \`unique(collection, attr)\` - Attribute values are unique, as in \`unique(descendants(Item), code)\`
- \`supported(node, Connection, End)\` - Every chain of Connection objects (which have \`src\` and \`dst\`
  pointers) that starts at node leads on until it reaches an End, and none runs in a circle. Use it for
  "is backed by", "ends in", "leads to in the end". When a reference object stands for the node its
  pointer names, add it: \`supported(node, Connection, End, Reference->pointer)\`

### Severity Levels
- \`[error]\` - Model is invalid if constraint fails
- \`[warning]\` - Model may have issues
- \`[info]\` - Informational check`;
}
function generateTypeDescriptions(dsl) {
  const lines = ["## Domain Types"];
  for (const typeDef of dsl.typeDefinitions) {
    lines.push("");
    lines.push(`### ${typeDef.name}`);
    if (typeDef.baseType) {
      lines.push(`Extends: ${typeDef.baseType}`);
    }
    if (typeDef.attributes.length > 0) {
      lines.push("");
      lines.push("**Attributes:**");
      for (const attr of typeDef.attributes) {
        lines.push(`- \`${attr.name}\` (${attr.type})`);
      }
    }
    if (typeDef.pointers.length > 0) {
      lines.push("");
      lines.push("**Pointers (\u2192):**");
      for (const ptr of typeDef.pointers) {
        lines.push(`- \`${ptr.name}\` \u2192 ${ptr.targetTypes.join(" | ")}`);
      }
    }
    if (typeDef.sets.length > 0) {
      lines.push("");
      lines.push("**Sets:**");
      for (const set of typeDef.sets) {
        lines.push(`- \`${set.name}\`: collection of ${set.memberTypes.join(" | ")}`);
      }
    }
    if (typeDef.containments.length > 0) {
      lines.push("");
      lines.push("**Can contain:**");
      for (const cont of typeDef.containments) {
        const cardStr = cont.max === null ? `${cont.min}..*` : `${cont.min}..${cont.max}`;
        lines.push(`- ${cont.childType} [${cardStr}]`);
      }
    }
  }
  return lines.join("\n");
}
function generateExamples(dsl) {
  const examples = ["## Example Constraints"];
  if (dsl.typeDefinitions.length > 0) {
    const firstType = dsl.typeDefinitions[0];
    const typeName = firstType.name;
    examples.push("");
    examples.push("### Uniqueness Constraint");
    examples.push('**Natural Language:** "Every ' + typeName.toLowerCase() + ' must have a unique name"');
    examples.push("**Constraint:**");
    examples.push("```");
    examples.push(`constraint Unique${typeName}Names [error]`);
    examples.push(`forall e1 in descendants(${typeName}):`);
    examples.push(`  forall e2 in descendants(${typeName}) where e1.name == e2.name:`);
    examples.push("    e1 == e2");
    examples.push("```");
    if (firstType.attributes.length > 0) {
      const attr = firstType.attributes[0];
      examples.push("");
      examples.push("### Attribute Constraint");
      examples.push(`**Natural Language:** "Every ${typeName.toLowerCase()} must have a non-empty ${attr.name}"`);
      examples.push("**Constraint:**");
      examples.push("```");
      examples.push(`constraint ${typeName}Has${capitalize(attr.name)} [error]`);
      examples.push(`forall e in descendants(${typeName}): e.${attr.name} != ""`);
      examples.push("```");
    }
    if (firstType.pointers.length > 0) {
      const ptr = firstType.pointers[0];
      examples.push("");
      examples.push("### Pointer Constraint");
      examples.push(`**Natural Language:** "Every ${typeName.toLowerCase()} must have its ${ptr.name} pointer set"`);
      examples.push("**Constraint:**");
      examples.push("```");
      examples.push(`constraint ${typeName}Has${capitalize(ptr.name)} [error]`);
      examples.push(`forall e in descendants(${typeName}): e->${ptr.name} != null`);
      examples.push("```");
    }
    examples.push("");
    examples.push("### Existence Constraint");
    examples.push(`**Natural Language:** "There must be at least one ${typeName.toLowerCase()}"`);
    examples.push("**Constraint:**");
    examples.push("```");
    examples.push(`constraint ${typeName}Exists [error]`);
    examples.push(`exists e in descendants(${typeName}): true`);
    examples.push("```");
  }
  return examples.join("\n");
}
function capitalize(s) {
  return s.charAt(0).toUpperCase() + s.slice(1);
}
function generateCompactContext(dsl) {
  const ctx = createDomainContext(dsl);
  return [
    ctx.systemPrompt,
    "",
    ctx.typeDescriptions,
    "",
    ctx.syntaxReference,
    "",
    ctx.examples
  ].join("\n");
}
var init_domain_context = __esm({
  "src/nl/domain-context.ts"() {
    "use strict";
  }
});

// src/common/leanFix.js
var require_leanFix = __commonJS({
  "src/common/leanFix.js"(exports2, module2) {
    "use strict";
    (function(root, factory) {
      if (typeof module2 === "object" && module2 && module2.exports) {
        module2.exports = factory();
      } else if (typeof define === "function" && define.amd) {
        define([], factory);
      }
    })(exports2, function() {
      "use strict";
      var WebGMELeanFix = (() => {
        var __defProp2 = Object.defineProperty;
        var __getOwnPropDesc2 = Object.getOwnPropertyDescriptor;
        var __getOwnPropNames2 = Object.getOwnPropertyNames;
        var __hasOwnProp2 = Object.prototype.hasOwnProperty;
        var __export2 = (target, all) => {
          for (var name in all)
            __defProp2(target, name, { get: all[name], enumerable: true });
        };
        var __copyProps2 = (to, from, except, desc) => {
          if (from && typeof from === "object" || typeof from === "function") {
            for (let key of __getOwnPropNames2(from))
              if (!__hasOwnProp2.call(to, key) && key !== except)
                __defProp2(to, key, { get: () => from[key], enumerable: !(desc = __getOwnPropDesc2(from, key)) || desc.enumerable });
          }
          return to;
        };
        var __toCommonJS2 = (mod) => __copyProps2(__defProp2({}, "__esModule", { value: true }), mod);
        var leanFix_exports = {};
        __export2(leanFix_exports, {
          LEAN_RESERVED: () => LEAN_RESERVED,
          LeanNameError: () => LeanNameError,
          assertUserName: () => assertUserName2,
          conceptKeys: () => conceptKeys,
          ctorIdent: () => ctorIdent2,
          derivedIdent: () => derivedIdent2,
          generateDomainDSL: () => generateDomainDSL2,
          generateLeanTypes: () => generateLeanTypes,
          isLeanNameable: () => isLeanNameable,
          leanAtom: () => leanAtom2,
          parentProjection: () => parentProjection2
        });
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
        function leanAtom2(raw) {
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
        function ctorIdent2(conceptKey) {
          return leanAtom2(`c${conceptKey}`);
        }
        function parentProjection2(baseKey) {
          return leanAtom2(`to${baseKey}`);
        }
        function derivedIdent2(...parts) {
          return leanAtom2(parts.join(""));
        }
        function assertUserName2(raw, what) {
          if (!isLeanNameable(raw)) {
            leanAtom2(raw);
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
            assertUserName2(entry.name, "Concept name");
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
            leanAtom2(key);
            const other = owners.get(key);
            if (other !== void 0) {
              throw new LeanNameError(`Concepts at ${other} and ${path} both get the key ${JSON.stringify(key)}.`);
            }
            owners.set(key, path);
          }
          return keys;
        }
        function generateDomainDSL2(metamodel) {
          const keywords = [];
          const typeDefinitions = [];
          for (const node of metamodel.nodes) {
            keywords.push(node.name);
            const typeDef = generateTypeDefinition2(node);
            typeDefinitions.push(typeDef);
          }
          return {
            name: metamodel.name,
            mainType: metamodel.rootType,
            keywords,
            typeDefinitions
          };
        }
        function mapAttributeType2(attrType2) {
          switch (attrType2) {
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
        function generateTypeDefinition2(node) {
          return {
            name: node.name,
            baseType: node.baseType,
            mixins: node.mixins || [],
            childMin: node.childMin ?? null,
            childMax: node.childMax ?? null,
            attributes: node.attributes.map((attr) => {
              const { type, leanType } = mapAttributeType2(attr.type);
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
        var leanIdent = leanAtom2;
        function memberIdent(owner, member) {
          assertUserName2(member, `Member of ${owner}`);
          return leanAtom2(member);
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
            const refName = derivedIdent2("_", ...targets, "Ref");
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
              lines.push(`  coe := ${owner}.${parentProjection2(concept.base)}`);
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
            const want = `.${ctorIdent2(memberType)}`;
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
              derivedIdent2("_", concept.name, "_child_type"),
              owner,
              true,
              `Every child of ${owner} has a type ${owner} may contain.`,
              `childrenAllowed ${fcoView} resolve`
            );
            for (const child of effectiveContainments(concept)) {
              const childName = leanIdent(child.childType);
              const body = comparison(
                `countOfType m._containment .${ctorIdent2(child.childType)} resolve`,
                child.min,
                child.max
              );
              if (!body) {
                continue;
              }
              emitRule(
                derivedIdent2("_", concept.name, "_", child.childType, "_child_cardinality"),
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
                derivedIdent2("_", concept.name, "_child_cardinality"),
                owner,
                false,
                `${owner} contains ${span(totals.min, totals.max)} children.`,
                totalBody
              );
            }
            for (const pointer of effectivePointers(concept)) {
              if (!pointer.targets || pointer.targets.length === 0) {
                continue;
              }
              const kinds = pointer.targets.map((target) => `isA t .${ctorIdent2(target)}`).join(" || ");
              emitRule(
                derivedIdent2("_", concept.name, "_", pointer.raw, "_target"),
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
                  derivedIdent2("_", concept.name, "_", set.raw, "_member_cardinality"),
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
                  derivedIdent2("_", concept.name, "_", set.raw, "_", member.memberType, "_member_cardinality"),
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
              const closure = typeClosure(concept.name).map((name) => `.${ctorIdent2(name)}`);
              lines.push(`  | .${ctorIdent2(concept.name)} => [${closure.join(", ")}]`);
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
              const checks = rules.map((rule) => `isA child .${ctorIdent2(rule.childType)}`);
              lines.push(`  | .${ctorIdent2(concept.name)} => ${checks.join(" || ")}`);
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
            lines.push(`  | ${ctorIdent2(conceptName)}`);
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
                  lines.push(`  | ${ctorIdent2(member)} : ${leanIdent(member)} \u2192 ${refType}`);
                }
                lines.push("  deriving Repr");
                lines.push("");
                lines.push(`def ${refType}._id : ${refType} \u2192 ${techType("NodeId")}`);
                for (const member of members) {
                  lines.push(`  | .${ctorIdent2(member)} node => node._id`);
                }
                lines.push("");
                lines.push(`def ${refType}.typeOf : ${refType} \u2192 ${techType("Type")}`);
                for (const member of members) {
                  lines.push(`  | .${ctorIdent2(member)} node => node._type`);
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
        return __toCommonJS2(leanFix_exports);
      })();
      return WebGMELeanFix;
    });
  }
});

// src/common/constraintCheck.js
var require_constraintCheck = __commonJS({
  "src/common/constraintCheck.js"(exports2, module2) {
    "use strict";
    var KEYWORDS = {
      constraintset: true,
      constraint: true,
      for: true,
      define: true,
      forall: true,
      exists: true,
      in: true,
      where: true,
      and: true,
      or: true,
      not: true,
      implies: true,
      true: true,
      false: true,
      null: true
    };
    var TWO = {
      "->": true,
      "==": true,
      "!=": true,
      "<=": true,
      ">=": true,
      "&&": true,
      "||": true,
      "=>": true
    };
    var leanFix;
    var DEFAULT_SCOPE = "ROOT";
    var DEFAULT_SET_NAME = "Constraints";
    var SCOPE = "(?:[A-Za-z_]\\w*|\xAB[^\xBB\\n]*\xBB)";
    var HEADER_NAMED = new RegExp("constraintset\\s+([A-Za-z_]\\w*)\\s+for\\s+" + SCOPE);
    var HEADER_AT_START = new RegExp("^[ \\t]*constraintset\\s+[A-Za-z_]\\w*\\s+for\\s+" + SCOPE + "[ \\t]*\\r?\\n?");
    var HEADER_ANYWHERE = new RegExp("[ \\t]*constraintset\\s+[A-Za-z_]\\w*\\s+for\\s+" + SCOPE + "[ \\t]*\\r?\\n?");
    function unquote(word) {
      var text = String(word || "");
      return text.charAt(0) === "\xAB" && text.charAt(text.length - 1) === "\xBB" ? text.slice(1, -1) : text;
    }
    function scopeInText(text) {
      var match = String(text || "").match(new RegExp("^\\s*constraintset\\s+[A-Za-z_]\\w*\\s+for\\s+(" + SCOPE + ")", "m"));
      return match ? unquote(match[1]) : "";
    }
    function ensureHeader(text, scope) {
      var source = String(text || "").replace(/^\uFEFF/, "");
      var found = source.match(HEADER_NAMED);
      var useScope = scope || scopeInText(source) || DEFAULT_SCOPE;
      var name = found ? found[1] : DEFAULT_SET_NAME;
      var line = "constraintset " + name + " for " + leanFix.leanAtom(useScope);
      var body = source;
      if (HEADER_AT_START.test(source)) {
        body = source.replace(HEADER_AT_START, "");
      } else if (HEADER_ANYWHERE.test(source)) {
        body = source.replace(HEADER_ANYWHERE, "");
      }
      if (body === "") {
        return line + "\n";
      }
      if (body.charAt(0) === "\n" || body.charAt(0) === "\r") {
        return line + body;
      }
      return line + "\n" + body;
    }
    function applyScope(text, scope) {
      return ensureHeader(text, scope || scopeInText(text) || DEFAULT_SCOPE);
    }
    function readStored(raw) {
      if (typeof raw !== "string" || raw === "") {
        return { text: "", scope: "" };
      }
      var trimmed = raw.trim();
      if (trimmed.charAt(0) === "{") {
        try {
          var parsed = JSON.parse(trimmed);
          if (parsed && typeof parsed === "object") {
            if (typeof parsed.text === "string" || typeof parsed.scope === "string") {
              var text = typeof parsed.text === "string" ? parsed.text : "";
              var scope = typeof parsed.scope === "string" && parsed.scope ? parsed.scope : scopeInText(text);
              return { text, scope };
            }
            if (Object.prototype.hasOwnProperty.call(parsed, "fix") || Object.prototype.hasOwnProperty.call(parsed, "user")) {
              return { text: "", scope: "" };
            }
          }
        } catch (err) {
          return { text: raw, scope: scopeInText(raw) };
        }
      }
      return { text: raw, scope: scopeInText(raw) };
    }
    function writeStored(text, scope) {
      return JSON.stringify({
        text: text || "",
        scope: scope || ""
      });
    }
    function fail(at, message) {
      var error = new Error(message);
      error.at = at;
      return error;
    }
    function tokenize(text) {
      var tokens = [];
      var i = 0;
      var n = text.length;
      while (i < n) {
        var c = text.charAt(i);
        if (c === " " || c === "	" || c === "\n" || c === "\r") {
          i += 1;
          continue;
        }
        if (c === "/" && text.charAt(i + 1) === "/") {
          while (i < n && text.charAt(i) !== "\n") {
            i += 1;
          }
          continue;
        }
        if (c === '"') {
          var j = i + 1;
          var str = "";
          while (j < n && text.charAt(j) !== '"') {
            if (text.charAt(j) === "\\" && j + 1 < n) {
              j += 1;
              str += text.charAt(j);
            } else {
              str += text.charAt(j);
            }
            j += 1;
          }
          if (j >= n) {
            throw fail(i, "A string is missing its closing quote.");
          }
          tokens.push({ k: "str", v: str, at: i });
          i = j + 1;
          continue;
        }
        if (/[0-9]/.test(c)) {
          j = i + 1;
          while (j < n && /[0-9.]/.test(text.charAt(j))) {
            j += 1;
          }
          tokens.push({ k: "num", v: Number(text.slice(i, j)), at: i });
          i = j;
          continue;
        }
        if (c === "\xAB") {
          j = text.indexOf("\xBB", i + 1);
          if (j === -1 || text.slice(i + 1, j).indexOf("\n") !== -1) {
            throw fail(i, "A name opened with \xAB is not closed with \xBB on the same line.");
          }
          tokens.push({ k: "ident", v: text.slice(i + 1, j), at: i });
          i = j + 1;
          continue;
        }
        if (/[A-Za-z_]/.test(c)) {
          j = i + 1;
          while (j < n && /[A-Za-z0-9_]/.test(text.charAt(j))) {
            j += 1;
          }
          var word = text.slice(i, j);
          tokens.push({ k: KEYWORDS[word] ? word : "ident", v: word, at: i });
          i = j;
          continue;
        }
        var two = text.slice(i, i + 2);
        if (TWO[two]) {
          tokens.push({ k: two, v: two, at: i });
          i += 2;
          continue;
        }
        if ("()[],.:!=<>".indexOf(c) !== -1) {
          tokens.push({ k: c, v: c, at: i });
          i += 1;
          continue;
        }
        throw fail(i, 'Unexpected character "' + c + '".');
      }
      tokens.push({ k: "eof", v: "", at: n });
      return tokens;
    }
    function Parser2(tokens) {
      this.tokens = tokens;
      this.pos = 0;
    }
    Parser2.prototype.peek = function() {
      return this.tokens[this.pos];
    };
    Parser2.prototype.at = function(kind) {
      return this.peek().k === kind;
    };
    Parser2.prototype.next = function() {
      return this.tokens[this.pos++];
    };
    Parser2.prototype.expect = function(kind) {
      if (!this.at(kind)) {
        var found = this.peek();
        throw fail(found.at, "Expected " + kind + ' but found "' + (found.v || found.k) + '".');
      }
      return this.next();
    };
    Parser2.prototype.parseDocument = function() {
      var defines = [];
      var constraints = [];
      var scope = "";
      var uses = [];
      while (!this.at("eof")) {
        if (this.at("constraintset")) {
          this.next();
          this.expect("ident");
          this.expect("for");
          scope = this.expect("ident").v;
        } else if (this.at("ident") && this.peek().v === "uses") {
          this.next();
          uses.push(this.expect("ident").v);
        } else if (this.at("define")) {
          defines.push(this.parseDefine());
        } else if (this.at("constraint")) {
          constraints.push(this.parseConstraint());
        } else {
          var found = this.peek();
          throw fail(found.at, 'Expected a constraint, definition, or constraint set, found "' + (found.v || found.k) + '".');
        }
      }
      return { scope, uses, defines, constraints };
    };
    Parser2.prototype.parseDefine = function() {
      this.expect("define");
      var name = this.expect("ident").v;
      var params = [];
      this.expect("(");
      if (!this.at(")")) {
        params.push(this.expect("ident").v);
        while (this.at(",")) {
          this.next();
          params.push(this.expect("ident").v);
        }
      }
      this.expect(")");
      this.expect("=");
      return { name, params, body: this.parseExpr() };
    };
    Parser2.prototype.parseConstraint = function() {
      this.expect("constraint");
      var name = this.expect("ident").v;
      var severity = "error";
      if (this.at("[")) {
        this.next();
        severity = this.expect("ident").v;
        this.expect("]");
        if (severity !== "error" && severity !== "warning" && severity !== "info") {
          severity = "error";
        }
      }
      return { name, severity, body: this.parseExpr() };
    };
    var TEMPORAL = { always: true, never: true, eventually: true };
    Parser2.prototype.parseExpr = function() {
      if (this.at("forall") || this.at("exists") || this.atOne()) {
        return this.parseQuantifier();
      }
      if (this.at("ident") && TEMPORAL[this.peek().v] && ["ident", "(", "num", "not", "!", "str", "true", "false"].indexOf(this.tokens[this.pos + 1].k) !== -1) {
        var word = this.next().v;
        return { k: "always", word, body: this.parseImplies() };
      }
      return this.parseImplies();
    };
    Parser2.prototype.atOne = function() {
      var name = this.tokens[this.pos + 1];
      var within = this.tokens[this.pos + 2];
      return this.at("ident") && this.peek().v === "one" && !!name && name.k === "ident" && !!within && within.k === "in";
    };
    Parser2.prototype.parseQuantifier = function() {
      var quantifier = this.atOne() ? this.next().v : this.next().k;
      var variable = this.expect("ident").v;
      this.expect("in");
      var domain = this.expect("ident").v;
      var within = "children";
      var below = null;
      if (domain === "descendants" && this.at("(")) {
        this.next();
        domain = this.expect("ident").v;
        if (this.at(",")) {
          this.next();
          below = this.expect("ident").v;
        }
        this.expect(")");
        within = "descendants";
      }
      var condition = null;
      if (this.at("where")) {
        this.next();
        condition = this.parseImplies();
      }
      this.expect(":");
      return {
        k: "quant",
        q: quantifier,
        variable,
        domain,
        within,
        below,
        condition,
        body: this.parseExpr()
      };
    };
    Parser2.prototype.parseImplies = function() {
      var left = this.parseOr();
      if (this.at("implies") || this.at("=>")) {
        this.next();
        return { k: "bin", op: "implies", left, right: this.parseImplies() };
      }
      return left;
    };
    Parser2.prototype.parseOr = function() {
      var left = this.parseAnd();
      while (this.at("or") || this.at("||")) {
        this.next();
        left = { k: "bin", op: "or", left, right: this.parseAnd() };
      }
      return left;
    };
    Parser2.prototype.parseAnd = function() {
      var left = this.parseNot();
      while (this.at("and") || this.at("&&")) {
        this.next();
        left = { k: "bin", op: "and", left, right: this.parseNot() };
      }
      return left;
    };
    Parser2.prototype.parseNot = function() {
      if (this.at("not") || this.at("!")) {
        this.next();
        return { k: "not", expr: this.parseNot() };
      }
      return this.parseComparison();
    };
    Parser2.prototype.parseComparison = function() {
      var left = this.parsePrimary();
      var ops = { "==": true, "!=": true, "<": true, ">": true, "<=": true, ">=": true, in: true };
      while (ops[this.peek().k]) {
        var op = this.next().k;
        left = { k: "bin", op, left, right: this.parsePrimary() };
      }
      return left;
    };
    Parser2.prototype.parsePrimary = function() {
      if (this.at("true") || this.at("false")) {
        return { k: "bool", v: this.next().k === "true" };
      }
      if (this.at("null")) {
        this.next();
        return { k: "null" };
      }
      if (this.at("num")) {
        return { k: "num", v: this.next().v };
      }
      if (this.at("str")) {
        return { k: "str", v: this.next().v };
      }
      if (this.at("(")) {
        this.next();
        var inner = this.parseExpr();
        this.expect(")");
        return this.parsePostfix(inner);
      }
      if (this.at("ident")) {
        var name = this.next().v;
        if (this.at("(")) {
          return this.parsePostfix(this.parseCall(name));
        }
        return this.parsePostfix({ k: "name", name });
      }
      var found = this.peek();
      throw fail(found.at, 'Expected an expression but found "' + (found.v || found.k) + '".');
    };
    Parser2.prototype.parseCall = function(name) {
      var args = [];
      this.expect("(");
      if (!this.at(")")) {
        args.push(this.parseExpr());
        while (this.at(",")) {
          this.next();
          args.push(this.parseExpr());
        }
      }
      this.expect(")");
      if (name === "all" || name === "any") {
        return quantOver(name, args);
      }
      return { k: "call", name, args };
    };
    function quantOver(name, args) {
      var binder = args[0];
      if (args.length !== 2 || !binder || binder.k !== "bin" || binder.op !== "in" || binder.left.k !== "name") {
        throw fail(0, name + " takes an element of a collection and a condition, as in " + name + '(c in s.children, c.name != "").');
      }
      return {
        k: "quant",
        q: name === "all" ? "forall" : "exists",
        variable: binder.left.name,
        domain: null,
        within: "collection",
        collection: binder.right,
        below: null,
        condition: null,
        body: args[1]
      };
    }
    Parser2.prototype.parsePostfix = function(expr) {
      while (this.at(".") || this.at("->") || this.at("[")) {
        if (this.at(".")) {
          this.next();
          expr = { k: "attr", expr, name: this.expect("ident").v };
        } else if (this.at("->")) {
          this.next();
          expr = { k: "ptr", expr, name: this.expect("ident").v };
        } else {
          this.next();
          var index;
          if (this.at("ident") && this.tokens[this.pos + 1] && this.tokens[this.pos + 1].k === "]") {
            index = { k: "str", v: this.next().v };
          } else {
            index = this.parseExpr();
          }
          this.expect("]");
          expr = { k: "set", expr, index };
        }
      }
      return expr;
    };
    function parseText(text) {
      return new Parser2(tokenize(String(text || ""))).parseDocument();
    }
    var BUILT_IN = {
      count: true,
      sum: true,
      isEmpty: true,
      unique: true,
      descendants: true,
      supported: true,
      pointingTo: true,
      reachableStd: true,
      reachableBy: true,
      connectedStd: true,
      all: true,
      any: true,
      children: true,
      parent: true,
      siblings: true,
      always: true,
      never: true,
      eventually: true,
      one: true,
      isSet: true,
      csvToStrings: true,
      isInt: true,
      stringToInt: true
    };
    function copyExpr(expr, rename) {
      var out;
      var inner;
      if (Array.isArray(expr)) {
        return expr.map(function(item) {
          return copyExpr(item, rename);
        });
      }
      if (!expr || typeof expr !== "object") {
        return expr;
      }
      if (expr.k === "name" && Object.prototype.hasOwnProperty.call(rename, expr.name)) {
        return copyExpr(rename[expr.name], {});
      }
      out = {};
      inner = rename;
      if (expr.k === "quant") {
        inner = /* @__PURE__ */ Object.create(null);
        Object.keys(rename).forEach(function(key) {
          inner[key] = rename[key];
        });
        delete inner[expr.variable];
      }
      Object.keys(expr).forEach(function(key) {
        var scope = expr.k === "quant" && key === "collection" ? rename : inner;
        out[key] = copyExpr(expr[key], scope);
      });
      if (expr.k === "quant" && expr.below && Object.prototype.hasOwnProperty.call(rename, expr.below)) {
        var to = rename[expr.below];
        if (!to || to.k !== "name") {
          throw fail(0, "descendants(" + expr.domain + ", " + expr.below + ") needs a variable in place of " + expr.below + ".");
        }
        out.below = to.name;
      }
      return out;
    }
    function namesIn(expr, found) {
      found = found || {};
      if (Array.isArray(expr)) {
        expr.forEach(function(item) {
          namesIn(item, found);
        });
      } else if (expr && typeof expr === "object") {
        if (expr.k === "name") {
          found[expr.name] = true;
        }
        if (expr.k === "quant") {
          found[expr.variable] = true;
        }
        Object.keys(expr).forEach(function(key) {
          namesIn(expr[key], found);
        });
      }
      return found;
    }
    function expandDefines(parsed) {
      var defined = {};
      (parsed.defines || []).forEach(function(item) {
        if (BUILT_IN[item.name] || KEYWORDS[item.name]) {
          throw fail(0, "define cannot give a new meaning to " + item.name + ", which the language has.");
        }
        if (defined[item.name]) {
          throw fail(0, item.name + " is defined twice.");
        }
        item.params.forEach(function(param, i) {
          if (item.params.indexOf(param) !== i) {
            throw fail(0, "The definition of " + item.name + " names the parameter " + param + " twice.");
          }
        });
        defined[item.name] = item;
      });
      function expand(expr, using) {
        var item;
        var args;
        var taken;
        var rename;
        var body;
        if (Array.isArray(expr)) {
          return expr.map(function(part) {
            return expand(part, using);
          });
        }
        if (!expr || typeof expr !== "object") {
          return expr;
        }
        if (expr.k === "name" && defined[expr.name] && !defined[expr.name].params.length) {
          expr = { k: "call", name: expr.name, args: [] };
        }
        if (expr.k === "call" && defined[expr.name]) {
          item = defined[expr.name];
          if (using.indexOf(item.name) !== -1) {
            throw fail(0, "The definition of " + item.name + " uses itself" + (using.length > 1 ? ", by way of " + using.slice(using.indexOf(item.name) + 1).join(", ") : "") + ".");
          }
          if (expr.args.length !== item.params.length) {
            throw fail(0, item.name + " takes " + item.params.length + " argument" + (item.params.length === 1 ? "" : "s") + " (" + item.params.join(", ") + "), not " + expr.args.length + ".");
          }
          args = expand(expr.args, using);
          taken = namesIn(args);
          rename = /* @__PURE__ */ Object.create(null);
          body = renameBound(item.body, taken, Object.assign(namesIn(item.body), taken));
          item.params.forEach(function(param, i) {
            rename[param] = args[i];
          });
          return expand(copyExpr(body, rename), using.concat(item.name));
        }
        var out = {};
        Object.keys(expr).forEach(function(key) {
          out[key] = expand(expr[key], using);
        });
        return out;
      }
      return (parsed.constraints || []).map(function(constraint) {
        return Object.assign({}, constraint, { body: expand(constraint.body, []) });
      });
    }
    function renameBound(expr, taken, avoid) {
      var counter = 0;
      function fresh(name) {
        var candidate;
        do {
          counter += 1;
          candidate = name + "_" + counter;
        } while (avoid[candidate]);
        avoid[candidate] = true;
        return candidate;
      }
      function walk(part, rename) {
        var out;
        if (Array.isArray(part)) {
          return part.map(function(item) {
            return walk(item, rename);
          });
        }
        if (!part || typeof part !== "object") {
          return part;
        }
        if (part.k === "name") {
          return Object.prototype.hasOwnProperty.call(rename, part.name) ? { k: "name", name: rename[part.name] } : part;
        }
        out = {};
        if (part.k === "quant") {
          var inner = Object.assign(/* @__PURE__ */ Object.create(null), rename);
          var variable = part.variable;
          if (taken[variable]) {
            variable = fresh(variable);
            inner[part.variable] = variable;
          } else {
            delete inner[part.variable];
          }
          Object.keys(part).forEach(function(key) {
            out[key] = walk(part[key], key === "collection" ? rename : inner);
          });
          out.variable = variable;
          if (part.below && Object.prototype.hasOwnProperty.call(rename, part.below)) {
            out.below = rename[part.below];
          }
          return out;
        }
        Object.keys(part).forEach(function(key) {
          out[key] = walk(part[key], rename);
        });
        return out;
      }
      return walk(expr, /* @__PURE__ */ Object.create(null));
    }
    var REPLACED = {
      reachableVia: "reachableVia is now reachableStd(a, b, Connection, directed) or reachableStd(a, b, Connection, undirected): it follows the src and dst pointers of the connections, in one direction or in both.",
      connected: "connected is now connectedStd(a, b, Connection, directed) or connectedStd(a, b, Connection, undirected): it reads the src and dst pointers of the connections, in one direction or in both."
    };
    function notInLean(name) {
      return REPLACED[name] || "The Lean check does not accept " + name + " yet.";
    }
    function checkText2(text) {
      var parsed;
      var found = {};
      function walk(part) {
        if (!part || typeof part !== "object") {
          return;
        }
        if (part.k === "call" && REPLACED[part.name]) {
          found[part.name] = true;
        }
        Object.keys(part).forEach(function(key) {
          walk(part[key]);
        });
      }
      try {
        parsed = parseText(text);
      } catch (err) {
        return {
          ok: false,
          messages: [{ severity: "error", message: err.message || String(err) }]
        };
      }
      try {
        walk(expandDefines(parsed));
      } catch (err) {
        return { ok: false, messages: [{ severity: "error", message: err.message || String(err) }] };
      }
      return {
        ok: !Object.keys(found).length,
        messages: Object.keys(found).map(function(name) {
          return { severity: "error", message: notInLean(name) };
        })
      };
    }
    var api = {
      DEFAULT_SCOPE,
      scopeInText,
      ensureHeader,
      applyScope,
      readStored,
      writeStored,
      parseText,
      tokenize,
      checkText: checkText2,
      expandDefines,
      REPLACED,
      BUILT_IN,
      notInLean
    };
    if (typeof module2 === "object" && module2 && module2.exports) {
      leanFix = require_leanFix();
      module2.exports = api;
    } else if (typeof define === "function" && define.amd) {
      define(["webgme-lean/leanFix"], function(loaded) {
        leanFix = loaded;
        return api;
      });
    }
  }
});

// src/routers/leanllm/nl-entry.ts
var nl_entry_exports = {};
__export(nl_entry_exports, {
  createMCPHandler: () => createMCPHandler,
  crossCheckText: () => crossCheckText,
  domainNotes: () => domainNotes,
  explainText: () => explainText,
  translateText: () => translateText,
  vocabularyToDSL: () => vocabularyToDSL
});
module.exports = __toCommonJS(nl_entry_exports);

// src/nl/constraint-explainer.ts
init_domain_context();

// node_modules/@chevrotain/utils/lib/src/print.js
function PRINT_ERROR(msg) {
  if (console && console.error) {
    console.error(`Error: ${msg}`);
  }
}
function PRINT_WARNING(msg) {
  if (console && console.warn) {
    console.warn(`Warning: ${msg}`);
  }
}

// node_modules/@chevrotain/utils/lib/src/timer.js
function timer(func) {
  const start = (/* @__PURE__ */ new Date()).getTime();
  const val = func();
  const end = (/* @__PURE__ */ new Date()).getTime();
  const total = end - start;
  return { time: total, value: val };
}

// node_modules/@chevrotain/utils/lib/src/to-fast-properties.js
function toFastProperties(toBecomeFast) {
  function FakeConstructor() {
  }
  FakeConstructor.prototype = toBecomeFast;
  const fakeInstance = new FakeConstructor();
  function fakeAccess() {
    return typeof fakeInstance.bar;
  }
  fakeAccess();
  fakeAccess();
  if (1)
    return toBecomeFast;
  (0, eval)(toBecomeFast);
}

// node_modules/@chevrotain/gast/lib/src/model.js
function tokenLabel(tokType) {
  if (hasTokenLabel(tokType)) {
    return tokType.LABEL;
  } else {
    return tokType.name;
  }
}
function hasTokenLabel(obj) {
  return typeof obj.LABEL === "string" && obj.LABEL !== "";
}
var AbstractProduction = class {
  get definition() {
    return this._definition;
  }
  set definition(value) {
    this._definition = value;
  }
  constructor(_definition) {
    this._definition = _definition;
  }
  accept(visitor) {
    visitor.visit(this);
    this.definition.forEach((prod) => {
      prod.accept(visitor);
    });
  }
};
var NonTerminal = class extends AbstractProduction {
  constructor(options) {
    super([]);
    this.idx = 1;
    Object.assign(this, pickOnlyDefined(options));
  }
  set definition(definition) {
  }
  get definition() {
    if (this.referencedRule !== void 0) {
      return this.referencedRule.definition;
    }
    return [];
  }
  accept(visitor) {
    visitor.visit(this);
  }
};
var Rule = class extends AbstractProduction {
  constructor(options) {
    super(options.definition);
    this.orgText = "";
    Object.assign(this, pickOnlyDefined(options));
  }
};
var Alternative = class extends AbstractProduction {
  constructor(options) {
    super(options.definition);
    this.ignoreAmbiguities = false;
    Object.assign(this, pickOnlyDefined(options));
  }
};
var Option = class extends AbstractProduction {
  constructor(options) {
    super(options.definition);
    this.idx = 1;
    Object.assign(this, pickOnlyDefined(options));
  }
};
var RepetitionMandatory = class extends AbstractProduction {
  constructor(options) {
    super(options.definition);
    this.idx = 1;
    Object.assign(this, pickOnlyDefined(options));
  }
};
var RepetitionMandatoryWithSeparator = class extends AbstractProduction {
  constructor(options) {
    super(options.definition);
    this.idx = 1;
    Object.assign(this, pickOnlyDefined(options));
  }
};
var Repetition = class extends AbstractProduction {
  constructor(options) {
    super(options.definition);
    this.idx = 1;
    Object.assign(this, pickOnlyDefined(options));
  }
};
var RepetitionWithSeparator = class extends AbstractProduction {
  constructor(options) {
    super(options.definition);
    this.idx = 1;
    Object.assign(this, pickOnlyDefined(options));
  }
};
var Alternation = class extends AbstractProduction {
  get definition() {
    return this._definition;
  }
  set definition(value) {
    this._definition = value;
  }
  constructor(options) {
    super(options.definition);
    this.idx = 1;
    this.ignoreAmbiguities = false;
    this.hasPredicates = false;
    Object.assign(this, pickOnlyDefined(options));
  }
};
var Terminal = class {
  constructor(options) {
    this.idx = 1;
    Object.assign(this, pickOnlyDefined(options));
  }
  accept(visitor) {
    visitor.visit(this);
  }
};
function serializeGrammar(topRules) {
  return topRules.map(serializeProduction);
}
function serializeProduction(node) {
  function convertDefinition(definition) {
    return definition.map(serializeProduction);
  }
  if (node instanceof NonTerminal) {
    const serializedNonTerminal = {
      type: "NonTerminal",
      name: node.nonTerminalName,
      idx: node.idx
    };
    if (typeof node.label === "string") {
      serializedNonTerminal.label = node.label;
    }
    return serializedNonTerminal;
  } else if (node instanceof Alternative) {
    return {
      type: "Alternative",
      definition: convertDefinition(node.definition)
    };
  } else if (node instanceof Option) {
    return {
      type: "Option",
      idx: node.idx,
      definition: convertDefinition(node.definition)
    };
  } else if (node instanceof RepetitionMandatory) {
    return {
      type: "RepetitionMandatory",
      idx: node.idx,
      definition: convertDefinition(node.definition)
    };
  } else if (node instanceof RepetitionMandatoryWithSeparator) {
    return {
      type: "RepetitionMandatoryWithSeparator",
      idx: node.idx,
      separator: serializeProduction(new Terminal({ terminalType: node.separator })),
      definition: convertDefinition(node.definition)
    };
  } else if (node instanceof RepetitionWithSeparator) {
    return {
      type: "RepetitionWithSeparator",
      idx: node.idx,
      separator: serializeProduction(new Terminal({ terminalType: node.separator })),
      definition: convertDefinition(node.definition)
    };
  } else if (node instanceof Repetition) {
    return {
      type: "Repetition",
      idx: node.idx,
      definition: convertDefinition(node.definition)
    };
  } else if (node instanceof Alternation) {
    return {
      type: "Alternation",
      idx: node.idx,
      definition: convertDefinition(node.definition)
    };
  } else if (node instanceof Terminal) {
    const serializedTerminal = {
      type: "Terminal",
      name: node.terminalType.name,
      label: tokenLabel(node.terminalType),
      idx: node.idx
    };
    if (typeof node.label === "string") {
      serializedTerminal.terminalLabel = node.label;
    }
    const pattern = node.terminalType.PATTERN;
    if (node.terminalType.PATTERN) {
      serializedTerminal.pattern = pattern instanceof RegExp ? pattern.source : pattern;
    }
    return serializedTerminal;
  } else if (node instanceof Rule) {
    return {
      type: "Rule",
      name: node.name,
      orgText: node.orgText,
      definition: convertDefinition(node.definition)
    };
  } else {
    throw Error("non exhaustive match");
  }
}
function pickOnlyDefined(obj) {
  return Object.fromEntries(Object.entries(obj).filter(([, v]) => v !== void 0));
}

// node_modules/@chevrotain/gast/lib/src/visitor.js
var GAstVisitor = class {
  visit(node) {
    const nodeAny = node;
    switch (nodeAny.constructor) {
      case NonTerminal:
        return this.visitNonTerminal(nodeAny);
      case Alternative:
        return this.visitAlternative(nodeAny);
      case Option:
        return this.visitOption(nodeAny);
      case RepetitionMandatory:
        return this.visitRepetitionMandatory(nodeAny);
      case RepetitionMandatoryWithSeparator:
        return this.visitRepetitionMandatoryWithSeparator(nodeAny);
      case RepetitionWithSeparator:
        return this.visitRepetitionWithSeparator(nodeAny);
      case Repetition:
        return this.visitRepetition(nodeAny);
      case Alternation:
        return this.visitAlternation(nodeAny);
      case Terminal:
        return this.visitTerminal(nodeAny);
      case Rule:
        return this.visitRule(nodeAny);
      default:
        throw Error("non exhaustive match");
    }
  }
  /* c8 ignore next */
  visitNonTerminal(node) {
  }
  /* c8 ignore next */
  visitAlternative(node) {
  }
  /* c8 ignore next */
  visitOption(node) {
  }
  /* c8 ignore next */
  visitRepetition(node) {
  }
  /* c8 ignore next */
  visitRepetitionMandatory(node) {
  }
  /* c8 ignore next 3 */
  visitRepetitionMandatoryWithSeparator(node) {
  }
  /* c8 ignore next */
  visitRepetitionWithSeparator(node) {
  }
  /* c8 ignore next */
  visitAlternation(node) {
  }
  /* c8 ignore next */
  visitTerminal(node) {
  }
  /* c8 ignore next */
  visitRule(node) {
  }
};

// node_modules/@chevrotain/gast/lib/src/helpers.js
function isSequenceProd(prod) {
  return prod instanceof Alternative || prod instanceof Option || prod instanceof Repetition || prod instanceof RepetitionMandatory || prod instanceof RepetitionMandatoryWithSeparator || prod instanceof RepetitionWithSeparator || prod instanceof Terminal || prod instanceof Rule;
}
function isOptionalProd(prod, alreadyVisited = []) {
  const isDirectlyOptional = prod instanceof Option || prod instanceof Repetition || prod instanceof RepetitionWithSeparator;
  if (isDirectlyOptional) {
    return true;
  }
  if (prod instanceof Alternation) {
    return prod.definition.some((subProd) => {
      return isOptionalProd(subProd, alreadyVisited);
    });
  } else if (prod instanceof NonTerminal && alreadyVisited.includes(prod)) {
    return false;
  } else if (prod instanceof AbstractProduction) {
    if (prod instanceof NonTerminal) {
      alreadyVisited.push(prod);
    }
    return prod.definition.every((subProd) => {
      return isOptionalProd(subProd, alreadyVisited);
    });
  } else {
    return false;
  }
}
function isBranchingProd(prod) {
  return prod instanceof Alternation;
}
function getProductionDslName(prod) {
  if (prod instanceof NonTerminal) {
    return "SUBRULE";
  } else if (prod instanceof Option) {
    return "OPTION";
  } else if (prod instanceof Alternation) {
    return "OR";
  } else if (prod instanceof RepetitionMandatory) {
    return "AT_LEAST_ONE";
  } else if (prod instanceof RepetitionMandatoryWithSeparator) {
    return "AT_LEAST_ONE_SEP";
  } else if (prod instanceof RepetitionWithSeparator) {
    return "MANY_SEP";
  } else if (prod instanceof Repetition) {
    return "MANY";
  } else if (prod instanceof Terminal) {
    return "CONSUME";
  } else {
    throw Error("non exhaustive match");
  }
}

// node_modules/chevrotain/lib/src/parse/grammar/rest.js
var RestWalker = class {
  walk(prod, prevRest = []) {
    prod.definition.forEach((subProd, index) => {
      const currRest = prod.definition.slice(index + 1);
      if (subProd instanceof NonTerminal) {
        this.walkProdRef(subProd, currRest, prevRest);
      } else if (subProd instanceof Terminal) {
        this.walkTerminal(subProd, currRest, prevRest);
      } else if (subProd instanceof Alternative) {
        this.walkFlat(subProd, currRest, prevRest);
      } else if (subProd instanceof Option) {
        this.walkOption(subProd, currRest, prevRest);
      } else if (subProd instanceof RepetitionMandatory) {
        this.walkAtLeastOne(subProd, currRest, prevRest);
      } else if (subProd instanceof RepetitionMandatoryWithSeparator) {
        this.walkAtLeastOneSep(subProd, currRest, prevRest);
      } else if (subProd instanceof RepetitionWithSeparator) {
        this.walkManySep(subProd, currRest, prevRest);
      } else if (subProd instanceof Repetition) {
        this.walkMany(subProd, currRest, prevRest);
      } else if (subProd instanceof Alternation) {
        this.walkOr(subProd, currRest, prevRest);
      } else {
        throw Error("non exhaustive match");
      }
    });
  }
  walkTerminal(terminal, currRest, prevRest) {
  }
  walkProdRef(refProd, currRest, prevRest) {
  }
  walkFlat(flatProd, currRest, prevRest) {
    const fullOrRest = currRest.concat(prevRest);
    this.walk(flatProd, fullOrRest);
  }
  walkOption(optionProd, currRest, prevRest) {
    const fullOrRest = currRest.concat(prevRest);
    this.walk(optionProd, fullOrRest);
  }
  walkAtLeastOne(atLeastOneProd, currRest, prevRest) {
    const fullAtLeastOneRest = [
      new Option({ definition: atLeastOneProd.definition })
    ].concat(currRest, prevRest);
    this.walk(atLeastOneProd, fullAtLeastOneRest);
  }
  walkAtLeastOneSep(atLeastOneSepProd, currRest, prevRest) {
    const fullAtLeastOneSepRest = restForRepetitionWithSeparator(atLeastOneSepProd, currRest, prevRest);
    this.walk(atLeastOneSepProd, fullAtLeastOneSepRest);
  }
  walkMany(manyProd, currRest, prevRest) {
    const fullManyRest = [
      new Option({ definition: manyProd.definition })
    ].concat(currRest, prevRest);
    this.walk(manyProd, fullManyRest);
  }
  walkManySep(manySepProd, currRest, prevRest) {
    const fullManySepRest = restForRepetitionWithSeparator(manySepProd, currRest, prevRest);
    this.walk(manySepProd, fullManySepRest);
  }
  walkOr(orProd, currRest, prevRest) {
    const fullOrRest = currRest.concat(prevRest);
    orProd.definition.forEach((alt) => {
      const prodWrapper = new Alternative({ definition: [alt] });
      this.walk(prodWrapper, fullOrRest);
    });
  }
};
function restForRepetitionWithSeparator(repSepProd, currRest, prevRest) {
  const repSepRest = [
    new Option({
      definition: [
        new Terminal({ terminalType: repSepProd.separator })
      ].concat(repSepProd.definition)
    })
  ];
  const fullRepSepRest = repSepRest.concat(currRest, prevRest);
  return fullRepSepRest;
}

// node_modules/chevrotain/lib/src/parse/grammar/first.js
function first(prod) {
  if (prod instanceof NonTerminal) {
    return first(prod.referencedRule);
  } else if (prod instanceof Terminal) {
    return firstForTerminal(prod);
  } else if (isSequenceProd(prod)) {
    return firstForSequence(prod);
  } else if (isBranchingProd(prod)) {
    return firstForBranching(prod);
  } else {
    throw Error("non exhaustive match");
  }
}
function firstForSequence(prod) {
  let firstSet = [];
  const seq = prod.definition;
  let nextSubProdIdx = 0;
  let hasInnerProdsRemaining = seq.length > nextSubProdIdx;
  let currSubProd;
  let isLastInnerProdOptional = true;
  while (hasInnerProdsRemaining && isLastInnerProdOptional) {
    currSubProd = seq[nextSubProdIdx];
    isLastInnerProdOptional = isOptionalProd(currSubProd);
    firstSet = firstSet.concat(first(currSubProd));
    nextSubProdIdx = nextSubProdIdx + 1;
    hasInnerProdsRemaining = seq.length > nextSubProdIdx;
  }
  return [...new Set(firstSet)];
}
function firstForBranching(prod) {
  const allAlternativesFirsts = prod.definition.map((innerProd) => {
    return first(innerProd);
  });
  return [...new Set(allAlternativesFirsts.flat())];
}
function firstForTerminal(terminal) {
  return [terminal.terminalType];
}

// node_modules/chevrotain/lib/src/parse/constants.js
var IN = "_~IN~_";

// node_modules/chevrotain/lib/src/parse/grammar/follow.js
var ResyncFollowsWalker = class extends RestWalker {
  constructor(topProd) {
    super();
    this.topProd = topProd;
    this.follows = {};
  }
  startWalking() {
    this.walk(this.topProd);
    return this.follows;
  }
  walkTerminal(terminal, currRest, prevRest) {
  }
  walkProdRef(refProd, currRest, prevRest) {
    const followName = buildBetweenProdsFollowPrefix(refProd.referencedRule, refProd.idx) + this.topProd.name;
    const fullRest = currRest.concat(prevRest);
    const restProd = new Alternative({ definition: fullRest });
    const t_in_topProd_follows = first(restProd);
    this.follows[followName] = t_in_topProd_follows;
  }
};
function computeAllProdsFollows(topProductions) {
  const reSyncFollows = {};
  topProductions.forEach((topProd) => {
    const currRefsFollow = new ResyncFollowsWalker(topProd).startWalking();
    Object.assign(reSyncFollows, currRefsFollow);
  });
  return reSyncFollows;
}
function buildBetweenProdsFollowPrefix(inner, occurenceInParent) {
  return inner.name + occurenceInParent + IN;
}

// node_modules/@chevrotain/regexp-to-ast/lib/src/utils.js
function cc(char) {
  return char.charCodeAt(0);
}
function insertToSet(item, set) {
  if (Array.isArray(item)) {
    item.forEach(function(subItem) {
      set.push(subItem);
    });
  } else {
    set.push(item);
  }
}
function addFlag(flagObj, flagKey) {
  if (flagObj[flagKey] === true) {
    throw "duplicate flag " + flagKey;
  }
  const x = flagObj[flagKey];
  flagObj[flagKey] = true;
}
function ASSERT_EXISTS(obj) {
  if (obj === void 0) {
    throw Error("Internal Error - Should never get here!");
  }
  return true;
}
function ASSERT_NEVER_REACH_HERE() {
  throw Error("Internal Error - Should never get here!");
}
function isCharacter(obj) {
  return obj["type"] === "Character";
}

// node_modules/@chevrotain/regexp-to-ast/lib/src/character-classes.js
var digitsCharCodes = [];
for (let i = cc("0"); i <= cc("9"); i++) {
  digitsCharCodes.push(i);
}
var wordCharCodes = [cc("_")].concat(digitsCharCodes);
for (let i = cc("a"); i <= cc("z"); i++) {
  wordCharCodes.push(i);
}
for (let i = cc("A"); i <= cc("Z"); i++) {
  wordCharCodes.push(i);
}
var whitespaceCodes = [
  cc(" "),
  cc("\f"),
  cc("\n"),
  cc("\r"),
  cc("	"),
  cc("\v"),
  cc("	"),
  cc("\xA0"),
  cc("\u1680"),
  cc("\u2000"),
  cc("\u2001"),
  cc("\u2002"),
  cc("\u2003"),
  cc("\u2004"),
  cc("\u2005"),
  cc("\u2006"),
  cc("\u2007"),
  cc("\u2008"),
  cc("\u2009"),
  cc("\u200A"),
  cc("\u2028"),
  cc("\u2029"),
  cc("\u202F"),
  cc("\u205F"),
  cc("\u3000"),
  cc("\uFEFF")
];

// node_modules/@chevrotain/regexp-to-ast/lib/src/regexp-parser.js
var hexDigitPattern = /[0-9a-fA-F]/;
var decimalPattern = /[0-9]/;
var decimalPatternNoZero = /[1-9]/;
var RegExpParser = class {
  constructor() {
    this.idx = 0;
    this.input = "";
    this.groupIdx = 0;
  }
  saveState() {
    return {
      idx: this.idx,
      input: this.input,
      groupIdx: this.groupIdx
    };
  }
  restoreState(newState) {
    this.idx = newState.idx;
    this.input = newState.input;
    this.groupIdx = newState.groupIdx;
  }
  pattern(input) {
    this.idx = 0;
    this.input = input;
    this.groupIdx = 0;
    this.consumeChar("/");
    const value = this.disjunction();
    this.consumeChar("/");
    const flags = {
      type: "Flags",
      loc: { begin: this.idx, end: input.length },
      global: false,
      ignoreCase: false,
      multiLine: false,
      unicode: false,
      sticky: false
    };
    while (this.isRegExpFlag()) {
      switch (this.popChar()) {
        case "g":
          addFlag(flags, "global");
          break;
        case "i":
          addFlag(flags, "ignoreCase");
          break;
        case "m":
          addFlag(flags, "multiLine");
          break;
        case "u":
          addFlag(flags, "unicode");
          break;
        case "y":
          addFlag(flags, "sticky");
          break;
      }
    }
    if (this.idx !== this.input.length) {
      throw Error("Redundant input: " + this.input.substring(this.idx));
    }
    return {
      type: "Pattern",
      flags,
      value,
      loc: this.loc(0)
    };
  }
  disjunction() {
    const alts = [];
    const begin = this.idx;
    alts.push(this.alternative());
    while (this.peekChar() === "|") {
      this.consumeChar("|");
      alts.push(this.alternative());
    }
    return { type: "Disjunction", value: alts, loc: this.loc(begin) };
  }
  alternative() {
    const terms = [];
    const begin = this.idx;
    while (this.isTerm()) {
      terms.push(this.term());
    }
    return { type: "Alternative", value: terms, loc: this.loc(begin) };
  }
  term() {
    if (this.isAssertion()) {
      return this.assertion();
    } else {
      return this.atom();
    }
  }
  assertion() {
    const begin = this.idx;
    switch (this.popChar()) {
      case "^":
        return {
          type: "StartAnchor",
          loc: this.loc(begin)
        };
      case "$":
        return { type: "EndAnchor", loc: this.loc(begin) };
      case "\\":
        switch (this.popChar()) {
          case "b":
            return {
              type: "WordBoundary",
              loc: this.loc(begin)
            };
          case "B":
            return {
              type: "NonWordBoundary",
              loc: this.loc(begin)
            };
        }
        throw Error("Invalid Assertion Escape");
      case "(":
        this.consumeChar("?");
        let type;
        switch (this.popChar()) {
          case "=":
            type = "Lookahead";
            break;
          case "!":
            type = "NegativeLookahead";
            break;
          case "<": {
            switch (this.popChar()) {
              case "=":
                type = "Lookbehind";
                break;
              case "!":
                type = "NegativeLookbehind";
            }
            break;
          }
        }
        ASSERT_EXISTS(type);
        const disjunction = this.disjunction();
        this.consumeChar(")");
        return {
          type,
          value: disjunction,
          loc: this.loc(begin)
        };
    }
    return ASSERT_NEVER_REACH_HERE();
  }
  quantifier(isBacktracking = false) {
    let range = void 0;
    const begin = this.idx;
    switch (this.popChar()) {
      case "*":
        range = {
          atLeast: 0,
          atMost: Infinity
        };
        break;
      case "+":
        range = {
          atLeast: 1,
          atMost: Infinity
        };
        break;
      case "?":
        range = {
          atLeast: 0,
          atMost: 1
        };
        break;
      case "{":
        const atLeast = this.integerIncludingZero();
        switch (this.popChar()) {
          case "}":
            range = {
              atLeast,
              atMost: atLeast
            };
            break;
          case ",":
            let atMost;
            if (this.isDigit()) {
              atMost = this.integerIncludingZero();
              range = {
                atLeast,
                atMost
              };
            } else {
              range = {
                atLeast,
                atMost: Infinity
              };
            }
            this.consumeChar("}");
            break;
        }
        if (isBacktracking === true && range === void 0) {
          return void 0;
        }
        ASSERT_EXISTS(range);
        break;
    }
    if (isBacktracking === true && range === void 0) {
      return void 0;
    }
    if (ASSERT_EXISTS(range)) {
      if (this.peekChar(0) === "?") {
        this.consumeChar("?");
        range.greedy = false;
      } else {
        range.greedy = true;
      }
      range.type = "Quantifier";
      range.loc = this.loc(begin);
      return range;
    }
  }
  atom() {
    let atom;
    const begin = this.idx;
    switch (this.peekChar()) {
      case ".":
        atom = this.dotAll();
        break;
      case "\\":
        atom = this.atomEscape();
        break;
      case "[":
        atom = this.characterClass();
        break;
      case "(":
        atom = this.group();
        break;
    }
    if (atom === void 0 && this.isPatternCharacter()) {
      atom = this.patternCharacter();
    }
    if (ASSERT_EXISTS(atom)) {
      atom.loc = this.loc(begin);
      if (this.isQuantifier()) {
        atom.quantifier = this.quantifier();
      }
      return atom;
    }
    return ASSERT_NEVER_REACH_HERE();
  }
  dotAll() {
    this.consumeChar(".");
    return {
      type: "Set",
      complement: true,
      value: [cc("\n"), cc("\r"), cc("\u2028"), cc("\u2029")]
    };
  }
  atomEscape() {
    this.consumeChar("\\");
    switch (this.peekChar()) {
      case "1":
      case "2":
      case "3":
      case "4":
      case "5":
      case "6":
      case "7":
      case "8":
      case "9":
        return this.decimalEscapeAtom();
      case "d":
      case "D":
      case "s":
      case "S":
      case "w":
      case "W":
        return this.characterClassEscape();
      case "f":
      case "n":
      case "r":
      case "t":
      case "v":
        return this.controlEscapeAtom();
      case "c":
        return this.controlLetterEscapeAtom();
      case "0":
        return this.nulCharacterAtom();
      case "x":
        return this.hexEscapeSequenceAtom();
      case "u":
        return this.regExpUnicodeEscapeSequenceAtom();
      default:
        return this.identityEscapeAtom();
    }
  }
  decimalEscapeAtom() {
    const value = this.positiveInteger();
    return { type: "GroupBackReference", value };
  }
  characterClassEscape() {
    let set;
    let complement = false;
    switch (this.popChar()) {
      case "d":
        set = digitsCharCodes;
        break;
      case "D":
        set = digitsCharCodes;
        complement = true;
        break;
      case "s":
        set = whitespaceCodes;
        break;
      case "S":
        set = whitespaceCodes;
        complement = true;
        break;
      case "w":
        set = wordCharCodes;
        break;
      case "W":
        set = wordCharCodes;
        complement = true;
        break;
    }
    if (ASSERT_EXISTS(set)) {
      return { type: "Set", value: set, complement };
    }
    return ASSERT_NEVER_REACH_HERE();
  }
  controlEscapeAtom() {
    let escapeCode;
    switch (this.popChar()) {
      case "f":
        escapeCode = cc("\f");
        break;
      case "n":
        escapeCode = cc("\n");
        break;
      case "r":
        escapeCode = cc("\r");
        break;
      case "t":
        escapeCode = cc("	");
        break;
      case "v":
        escapeCode = cc("\v");
        break;
    }
    if (ASSERT_EXISTS(escapeCode)) {
      return { type: "Character", value: escapeCode };
    }
    return ASSERT_NEVER_REACH_HERE();
  }
  controlLetterEscapeAtom() {
    this.consumeChar("c");
    const letter = this.popChar();
    if (/[a-zA-Z]/.test(letter) === false) {
      throw Error("Invalid ");
    }
    const letterCode = letter.toUpperCase().charCodeAt(0) - 64;
    return { type: "Character", value: letterCode };
  }
  nulCharacterAtom() {
    this.consumeChar("0");
    return { type: "Character", value: cc("\0") };
  }
  hexEscapeSequenceAtom() {
    this.consumeChar("x");
    return this.parseHexDigits(2);
  }
  regExpUnicodeEscapeSequenceAtom() {
    this.consumeChar("u");
    return this.parseHexDigits(4);
  }
  identityEscapeAtom() {
    const escapedChar = this.popChar();
    return { type: "Character", value: cc(escapedChar) };
  }
  classPatternCharacterAtom() {
    switch (this.peekChar()) {
      case "\n":
      case "\r":
      case "\u2028":
      case "\u2029":
      case "\\":
      case "]":
        throw Error("TBD");
      default:
        const nextChar = this.popChar();
        return { type: "Character", value: cc(nextChar) };
    }
  }
  characterClass() {
    const set = [];
    let complement = false;
    this.consumeChar("[");
    if (this.peekChar(0) === "^") {
      this.consumeChar("^");
      complement = true;
    }
    while (this.isClassAtom()) {
      const from = this.classAtom();
      const isFromSingleChar = from.type === "Character";
      if (isCharacter(from) && this.isRangeDash()) {
        this.consumeChar("-");
        const to = this.classAtom();
        const isToSingleChar = to.type === "Character";
        if (isCharacter(to)) {
          if (to.value < from.value) {
            throw Error("Range out of order in character class");
          }
          set.push({ from: from.value, to: to.value });
        } else {
          insertToSet(from.value, set);
          set.push(cc("-"));
          insertToSet(to.value, set);
        }
      } else {
        insertToSet(from.value, set);
      }
    }
    this.consumeChar("]");
    return { type: "Set", complement, value: set };
  }
  classAtom() {
    switch (this.peekChar()) {
      case "]":
      case "\n":
      case "\r":
      case "\u2028":
      case "\u2029":
        throw Error("TBD");
      case "\\":
        return this.classEscape();
      default:
        return this.classPatternCharacterAtom();
    }
  }
  classEscape() {
    this.consumeChar("\\");
    switch (this.peekChar()) {
      case "b":
        this.consumeChar("b");
        return { type: "Character", value: cc("\b") };
      case "d":
      case "D":
      case "s":
      case "S":
      case "w":
      case "W":
        return this.characterClassEscape();
      case "f":
      case "n":
      case "r":
      case "t":
      case "v":
        return this.controlEscapeAtom();
      case "c":
        return this.controlLetterEscapeAtom();
      case "0":
        return this.nulCharacterAtom();
      case "x":
        return this.hexEscapeSequenceAtom();
      case "u":
        return this.regExpUnicodeEscapeSequenceAtom();
      default:
        return this.identityEscapeAtom();
    }
  }
  group() {
    let capturing = true;
    this.consumeChar("(");
    switch (this.peekChar(0)) {
      case "?":
        this.consumeChar("?");
        this.consumeChar(":");
        capturing = false;
        break;
      default:
        this.groupIdx++;
        break;
    }
    const value = this.disjunction();
    this.consumeChar(")");
    const groupAst = {
      type: "Group",
      capturing,
      value
    };
    if (capturing) {
      groupAst["idx"] = this.groupIdx;
    }
    return groupAst;
  }
  positiveInteger() {
    let number = this.popChar();
    if (decimalPatternNoZero.test(number) === false) {
      throw Error("Expecting a positive integer");
    }
    while (decimalPattern.test(this.peekChar(0))) {
      number += this.popChar();
    }
    return parseInt(number, 10);
  }
  integerIncludingZero() {
    let number = this.popChar();
    if (decimalPattern.test(number) === false) {
      throw Error("Expecting an integer");
    }
    while (decimalPattern.test(this.peekChar(0))) {
      number += this.popChar();
    }
    return parseInt(number, 10);
  }
  patternCharacter() {
    const nextChar = this.popChar();
    switch (nextChar) {
      case "\n":
      case "\r":
      case "\u2028":
      case "\u2029":
      case "^":
      case "$":
      case "\\":
      case ".":
      case "*":
      case "+":
      case "?":
      case "(":
      case ")":
      case "[":
      case "|":
        throw Error("TBD");
      default:
        return { type: "Character", value: cc(nextChar) };
    }
  }
  isRegExpFlag() {
    switch (this.peekChar(0)) {
      case "g":
      case "i":
      case "m":
      case "u":
      case "y":
        return true;
      default:
        return false;
    }
  }
  isRangeDash() {
    return this.peekChar() === "-" && this.isClassAtom(1);
  }
  isDigit() {
    return decimalPattern.test(this.peekChar(0));
  }
  isClassAtom(howMuch = 0) {
    switch (this.peekChar(howMuch)) {
      case "]":
      case "\n":
      case "\r":
      case "\u2028":
      case "\u2029":
        return false;
      default:
        return true;
    }
  }
  isTerm() {
    return this.isAtom() || this.isAssertion();
  }
  isAtom() {
    if (this.isPatternCharacter()) {
      return true;
    }
    switch (this.peekChar(0)) {
      case ".":
      case "\\":
      case "[":
      case "(":
        return true;
      default:
        return false;
    }
  }
  isAssertion() {
    switch (this.peekChar(0)) {
      case "^":
      case "$":
        return true;
      case "\\":
        switch (this.peekChar(1)) {
          case "b":
          case "B":
            return true;
          default:
            return false;
        }
      case "(":
        return this.peekChar(1) === "?" && (this.peekChar(2) === "=" || this.peekChar(2) === "!" || this.peekChar(2) === "<" && (this.peekChar(3) === "=" || this.peekChar(3) === "!"));
      default:
        return false;
    }
  }
  isQuantifier() {
    const prevState = this.saveState();
    try {
      return this.quantifier(true) !== void 0;
    } catch (e) {
      return false;
    } finally {
      this.restoreState(prevState);
    }
  }
  isPatternCharacter() {
    switch (this.peekChar()) {
      case "^":
      case "$":
      case "\\":
      case ".":
      case "*":
      case "+":
      case "?":
      case "(":
      case ")":
      case "[":
      case "|":
      case "/":
      case "\n":
      case "\r":
      case "\u2028":
      case "\u2029":
        return false;
      default:
        return true;
    }
  }
  parseHexDigits(howMany) {
    let hexString = "";
    for (let i = 0; i < howMany; i++) {
      const hexChar = this.popChar();
      if (hexDigitPattern.test(hexChar) === false) {
        throw Error("Expecting a HexDecimal digits");
      }
      hexString += hexChar;
    }
    const charCode = parseInt(hexString, 16);
    return { type: "Character", value: charCode };
  }
  peekChar(howMuch = 0) {
    return this.input[this.idx + howMuch];
  }
  popChar() {
    const nextChar = this.peekChar(0);
    this.consumeChar(void 0);
    return nextChar;
  }
  consumeChar(char) {
    if (char !== void 0 && this.input[this.idx] !== char) {
      throw Error("Expected: '" + char + "' but found: '" + this.input[this.idx] + "' at offset: " + this.idx);
    }
    if (this.idx >= this.input.length) {
      throw Error("Unexpected end of input");
    }
    this.idx++;
  }
  loc(begin) {
    return { begin, end: this.idx };
  }
};

// node_modules/@chevrotain/regexp-to-ast/lib/src/base-regexp-visitor.js
var BaseRegExpVisitor = class {
  visitChildren(node) {
    for (const key in node) {
      const child = node[key];
      if (node.hasOwnProperty(key)) {
        if (child.type !== void 0) {
          this.visit(child);
        } else if (Array.isArray(child)) {
          child.forEach((subChild) => {
            this.visit(subChild);
          }, this);
        }
      }
    }
  }
  visit(node) {
    switch (node.type) {
      case "Pattern":
        this.visitPattern(node);
        break;
      case "Flags":
        this.visitFlags(node);
        break;
      case "Disjunction":
        this.visitDisjunction(node);
        break;
      case "Alternative":
        this.visitAlternative(node);
        break;
      case "StartAnchor":
        this.visitStartAnchor(node);
        break;
      case "EndAnchor":
        this.visitEndAnchor(node);
        break;
      case "WordBoundary":
        this.visitWordBoundary(node);
        break;
      case "NonWordBoundary":
        this.visitNonWordBoundary(node);
        break;
      case "Lookahead":
        this.visitLookahead(node);
        break;
      case "NegativeLookahead":
        this.visitNegativeLookahead(node);
        break;
      case "Lookbehind":
        this.visitLookbehind(node);
        break;
      case "NegativeLookbehind":
        this.visitNegativeLookbehind(node);
        break;
      case "Character":
        this.visitCharacter(node);
        break;
      case "Set":
        this.visitSet(node);
        break;
      case "Group":
        this.visitGroup(node);
        break;
      case "GroupBackReference":
        this.visitGroupBackReference(node);
        break;
      case "Quantifier":
        this.visitQuantifier(node);
        break;
    }
    this.visitChildren(node);
  }
  visitPattern(node) {
  }
  visitFlags(node) {
  }
  visitDisjunction(node) {
  }
  visitAlternative(node) {
  }
  // Assertion
  visitStartAnchor(node) {
  }
  visitEndAnchor(node) {
  }
  visitWordBoundary(node) {
  }
  visitNonWordBoundary(node) {
  }
  visitLookahead(node) {
  }
  visitNegativeLookahead(node) {
  }
  visitLookbehind(node) {
  }
  visitNegativeLookbehind(node) {
  }
  // atoms
  visitCharacter(node) {
  }
  visitSet(node) {
  }
  visitGroup(node) {
  }
  visitGroupBackReference(node) {
  }
  visitQuantifier(node) {
  }
};

// node_modules/chevrotain/lib/src/scan/reg_exp_parser.js
var regExpAstCache = {};
var regExpParser = new RegExpParser();
function getRegExpAst(regExp) {
  const regExpStr = regExp.toString();
  if (regExpAstCache.hasOwnProperty(regExpStr)) {
    return regExpAstCache[regExpStr];
  } else {
    const regExpAst = regExpParser.pattern(regExpStr);
    regExpAstCache[regExpStr] = regExpAst;
    return regExpAst;
  }
}
function clearRegExpParserCache() {
  regExpAstCache = {};
}

// node_modules/chevrotain/lib/src/scan/reg_exp.js
var complementErrorMessage = "Complement Sets are not supported for first char optimization";
var failedOptimizationPrefixMsg = 'Unable to use "first char" lexer optimizations:\n';
function getOptimizedStartCodesIndices(regExp, ensureOptimizations = false) {
  try {
    const ast = getRegExpAst(regExp);
    const firstChars = firstCharOptimizedIndices(ast.value, {}, ast.flags.ignoreCase);
    return firstChars;
  } catch (e) {
    if (e.message === complementErrorMessage) {
      if (ensureOptimizations) {
        PRINT_WARNING(`${failedOptimizationPrefixMsg}	Unable to optimize: < ${regExp.toString()} >
	Complement Sets cannot be automatically optimized.
	This will disable the lexer's first char optimizations.
	See: https://chevrotain.io/docs/guide/resolving_lexer_errors.html#COMPLEMENT for details.`);
      }
    } else {
      let msgSuffix = "";
      if (ensureOptimizations) {
        msgSuffix = "\n	This will disable the lexer's first char optimizations.\n	See: https://chevrotain.io/docs/guide/resolving_lexer_errors.html#REGEXP_PARSING for details.";
      }
      PRINT_ERROR(`${failedOptimizationPrefixMsg}
	Failed parsing: < ${regExp.toString()} >
	Using the @chevrotain/regexp-to-ast library
	Please open an issue at: https://github.com/chevrotain/chevrotain/issues` + msgSuffix);
    }
  }
  return [];
}
function firstCharOptimizedIndices(ast, result, ignoreCase) {
  switch (ast.type) {
    case "Disjunction":
      for (let i = 0; i < ast.value.length; i++) {
        firstCharOptimizedIndices(ast.value[i], result, ignoreCase);
      }
      break;
    case "Alternative":
      const terms = ast.value;
      for (let i = 0; i < terms.length; i++) {
        const term = terms[i];
        switch (term.type) {
          case "EndAnchor":
          case "GroupBackReference":
          case "Lookahead":
          case "NegativeLookahead":
          case "Lookbehind":
          case "NegativeLookbehind":
          case "StartAnchor":
          case "WordBoundary":
          case "NonWordBoundary":
            continue;
        }
        const atom = term;
        switch (atom.type) {
          case "Character":
            addOptimizedIdxToResult(atom.value, result, ignoreCase);
            break;
          case "Set":
            if (atom.complement === true) {
              throw Error(complementErrorMessage);
            }
            atom.value.forEach((code) => {
              if (typeof code === "number") {
                addOptimizedIdxToResult(code, result, ignoreCase);
              } else {
                const range = code;
                if (ignoreCase === true) {
                  for (let rangeCode = range.from; rangeCode <= range.to; rangeCode++) {
                    addOptimizedIdxToResult(rangeCode, result, ignoreCase);
                  }
                } else {
                  for (let rangeCode = range.from; rangeCode <= range.to && rangeCode < minOptimizationVal; rangeCode++) {
                    addOptimizedIdxToResult(rangeCode, result, ignoreCase);
                  }
                  if (range.to >= minOptimizationVal) {
                    const minUnOptVal = range.from >= minOptimizationVal ? range.from : minOptimizationVal;
                    const maxUnOptVal = range.to;
                    const minOptIdx = charCodeToOptimizedIndex(minUnOptVal);
                    const maxOptIdx = charCodeToOptimizedIndex(maxUnOptVal);
                    for (let currOptIdx = minOptIdx; currOptIdx <= maxOptIdx; currOptIdx++) {
                      result[currOptIdx] = currOptIdx;
                    }
                  }
                }
              }
            });
            break;
          case "Group":
            firstCharOptimizedIndices(atom.value, result, ignoreCase);
            break;
          default:
            throw Error("Non Exhaustive Match");
        }
        const isOptionalQuantifier = atom.quantifier !== void 0 && atom.quantifier.atLeast === 0;
        if (
          // A group may be optional due to empty contents /(?:)/
          // or if everything inside it is optional /((a)?)/
          atom.type === "Group" && isWholeOptional(atom) === false || // If this term is not a group it may only be optional if it has an optional quantifier
          atom.type !== "Group" && isOptionalQuantifier === false
        ) {
          break;
        }
      }
      break;
    default:
      throw Error("non exhaustive match!");
  }
  return Object.values(result);
}
function addOptimizedIdxToResult(code, result, ignoreCase) {
  const optimizedCharIdx = charCodeToOptimizedIndex(code);
  result[optimizedCharIdx] = optimizedCharIdx;
  if (ignoreCase === true) {
    handleIgnoreCase(code, result);
  }
}
function handleIgnoreCase(code, result) {
  const char = String.fromCharCode(code);
  const upperChar = char.toUpperCase();
  if (upperChar !== char) {
    const optimizedCharIdx = charCodeToOptimizedIndex(upperChar.charCodeAt(0));
    result[optimizedCharIdx] = optimizedCharIdx;
  } else {
    const lowerChar = char.toLowerCase();
    if (lowerChar !== char) {
      const optimizedCharIdx = charCodeToOptimizedIndex(lowerChar.charCodeAt(0));
      result[optimizedCharIdx] = optimizedCharIdx;
    }
  }
}
function findCode(setNode, targetCharCodes) {
  return setNode.value.find((codeOrRange) => {
    if (typeof codeOrRange === "number") {
      return targetCharCodes.includes(codeOrRange);
    } else {
      const range = codeOrRange;
      return targetCharCodes.find((targetCode) => range.from <= targetCode && targetCode <= range.to) !== void 0;
    }
  });
}
function isWholeOptional(ast) {
  const quantifier = ast.quantifier;
  if (quantifier && quantifier.atLeast === 0) {
    return true;
  }
  if (!ast.value) {
    return false;
  }
  if (Array.isArray(ast.value)) {
    return ast.type === "Disjunction" ? ast.value.some(isWholeOptional) : ast.value.every(isWholeOptional);
  }
  return isWholeOptional(ast.value);
}
var CharCodeFinder = class extends BaseRegExpVisitor {
  constructor(targetCharCodes) {
    super();
    this.targetCharCodes = targetCharCodes;
    this.found = false;
  }
  visitChildren(node) {
    if (this.found === true) {
      return;
    }
    switch (node.type) {
      case "Lookahead":
        this.visitLookahead(node);
        return;
      case "NegativeLookahead":
        this.visitNegativeLookahead(node);
        return;
      case "Lookbehind":
        this.visitLookbehind(node);
        return;
      case "NegativeLookbehind":
        this.visitNegativeLookbehind(node);
        return;
    }
    super.visitChildren(node);
  }
  visitCharacter(node) {
    if (this.targetCharCodes.includes(node.value)) {
      this.found = true;
    }
  }
  visitSet(node) {
    if (node.complement) {
      if (findCode(node, this.targetCharCodes) === void 0) {
        this.found = true;
      }
    } else {
      if (findCode(node, this.targetCharCodes) !== void 0) {
        this.found = true;
      }
    }
  }
};
function canMatchCharCode(charCodes, pattern) {
  if (pattern instanceof RegExp) {
    const ast = getRegExpAst(pattern);
    const charCodeFinder = new CharCodeFinder(charCodes);
    charCodeFinder.visit(ast);
    return charCodeFinder.found;
  } else {
    for (const char of pattern) {
      const charCode = char.charCodeAt(0);
      if (charCodes.includes(charCode)) {
        return true;
      }
    }
    return false;
  }
}

// node_modules/chevrotain/lib/src/scan/lexer.js
var PATTERN = "PATTERN";
var DEFAULT_MODE = "defaultMode";
var MODES = "modes";
var SINGLE_CHAR_MATCH = 0;
var CUSTOM_MATCH = 1;
var REG_EXP_MATCH = 2;
var ASCII_CLASS_MATCH = 3;
function analyzeTokenTypes(tokenTypes, options) {
  options = Object.assign({ safeMode: false, positionTracking: "full", lineTerminatorCharacters: ["\r", "\n"], tracer: (msg, action) => action() }, options);
  const tracer = options.tracer;
  tracer("initCharCodeToOptimizedIndexMap", () => {
    initCharCodeToOptimizedIndexMap();
  });
  let onlyRelevantTypes;
  tracer("Reject Lexer.NA", () => {
    onlyRelevantTypes = tokenTypes.filter((currType) => {
      return currType[PATTERN] !== Lexer.NA;
    });
  });
  let hasCustom = false;
  let allTransformedPatterns;
  tracer("Transform Patterns", () => {
    hasCustom = false;
    allTransformedPatterns = onlyRelevantTypes.map((currType) => {
      const currPattern = currType[PATTERN];
      if (currPattern instanceof RegExp) {
        const regExpSource = currPattern.source;
        if (regExpSource.length === 1 && // only these regExp meta characters which can appear in a length one regExp
        regExpSource !== "^" && regExpSource !== "$" && regExpSource !== "." && !currPattern.ignoreCase) {
          return regExpSource;
        } else if (regExpSource.length === 2 && regExpSource[0] === "\\" && // not a meta character
        ![
          "d",
          "D",
          "s",
          "S",
          "t",
          "r",
          "n",
          "t",
          "0",
          "c",
          "b",
          "B",
          "f",
          "v",
          "w",
          "W"
        ].includes(regExpSource[1])) {
          return regExpSource[1];
        } else {
          return addStickyFlag(currPattern);
        }
      } else if (typeof currPattern === "function") {
        hasCustom = true;
        return { exec: currPattern };
      } else if (typeof currPattern === "object") {
        hasCustom = true;
        return currPattern;
      } else if (typeof currPattern === "string") {
        if (currPattern.length === 1) {
          return currPattern;
        } else {
          const escapedRegExpString = currPattern.replace(/[\\^$.*+?()[\]{}|]/g, "\\$&");
          const wrappedRegExp = new RegExp(escapedRegExpString);
          return addStickyFlag(wrappedRegExp);
        }
      } else {
        throw Error("non exhaustive match");
      }
    });
  });
  let patternIdxToType;
  let patternIdxToGroup;
  let patternIdxToLongerAltIdxArr;
  let patternIdxToPushMode;
  let patternIdxToPopMode;
  tracer("misc mapping", () => {
    patternIdxToType = onlyRelevantTypes.map((currType) => currType.tokenTypeIdx);
    patternIdxToGroup = onlyRelevantTypes.map((clazz) => {
      const groupName = clazz.GROUP;
      if (groupName === Lexer.SKIPPED) {
        return void 0;
      } else if (typeof groupName === "string") {
        return groupName;
      } else if (groupName === void 0) {
        return false;
      } else {
        throw Error("non exhaustive match");
      }
    });
    patternIdxToLongerAltIdxArr = onlyRelevantTypes.map((clazz) => {
      const longerAltType = clazz.LONGER_ALT;
      if (longerAltType) {
        const longerAltIdxArr = Array.isArray(longerAltType) ? longerAltType.map((type) => onlyRelevantTypes.indexOf(type)) : [onlyRelevantTypes.indexOf(longerAltType)];
        return longerAltIdxArr;
      }
    });
    patternIdxToPushMode = onlyRelevantTypes.map((clazz) => clazz.PUSH_MODE);
    patternIdxToPopMode = onlyRelevantTypes.map((clazz) => Object.hasOwn(clazz, "POP_MODE"));
  });
  let patternIdxToCanLineTerminator;
  tracer("Line Terminator Handling", () => {
    const lineTerminatorCharCodes = getCharCodes(options.lineTerminatorCharacters);
    patternIdxToCanLineTerminator = onlyRelevantTypes.map((tokType) => false);
    if (options.positionTracking !== "onlyOffset") {
      patternIdxToCanLineTerminator = onlyRelevantTypes.map((tokType) => {
        if (Object.hasOwn(tokType, "LINE_BREAKS")) {
          return !!tokType.LINE_BREAKS;
        } else {
          return checkLineBreaksIssues(tokType, lineTerminatorCharCodes) === false && canMatchCharCode(lineTerminatorCharCodes, tokType.PATTERN);
        }
      });
    }
  });
  let patternIdxToIsCustom;
  let patternIdxToShort;
  let emptyGroups;
  let patternIdxToConfig;
  tracer("Misc Mapping #2", () => {
    patternIdxToIsCustom = onlyRelevantTypes.map(isCustomPattern);
    patternIdxToShort = allTransformedPatterns.map(isShortPattern);
    emptyGroups = onlyRelevantTypes.reduce((acc, clazz) => {
      const groupName = clazz.GROUP;
      if (typeof groupName === "string" && !(groupName === Lexer.SKIPPED)) {
        acc[groupName] = [];
      }
      return acc;
    }, {});
    patternIdxToConfig = allTransformedPatterns.map((x, idx) => {
      const asciiClass = patternIdxToGroup[idx] === void 0 && patternIdxToLongerAltIdxArr[idx] === void 0 ? getAsciiClass(onlyRelevantTypes[idx].PATTERN) : void 0;
      return {
        pattern: allTransformedPatterns[idx],
        asciiClass,
        longerAlt: patternIdxToLongerAltIdxArr[idx],
        canLineTerminator: patternIdxToCanLineTerminator[idx],
        matchType: asciiClass !== void 0 ? ASCII_CLASS_MATCH : patternIdxToShort[idx] !== false ? SINGLE_CHAR_MATCH : patternIdxToIsCustom[idx] ? CUSTOM_MATCH : REG_EXP_MATCH,
        short: patternIdxToShort[idx],
        group: patternIdxToGroup[idx],
        push: patternIdxToPushMode[idx],
        pop: patternIdxToPopMode[idx],
        tokenTypeIdx: patternIdxToType[idx],
        tokenType: onlyRelevantTypes[idx]
      };
    });
  });
  let canBeOptimized = true;
  let charCodeToPatternIdxToConfig = [];
  if (!options.safeMode) {
    tracer("First Char Optimization", () => {
      charCodeToPatternIdxToConfig = onlyRelevantTypes.reduce((result, currTokType, idx) => {
        if (typeof currTokType.PATTERN === "string") {
          const charCode = currTokType.PATTERN.charCodeAt(0);
          const optimizedIdx = charCodeToOptimizedIndex(charCode);
          addToMapOfArrays(result, optimizedIdx, patternIdxToConfig[idx]);
        } else if (Array.isArray(currTokType.START_CHARS_HINT)) {
          let lastOptimizedIdx;
          currTokType.START_CHARS_HINT.forEach((charOrInt) => {
            const charCode = typeof charOrInt === "string" ? charOrInt.charCodeAt(0) : charOrInt;
            const currOptimizedIdx = charCodeToOptimizedIndex(charCode);
            if (lastOptimizedIdx !== currOptimizedIdx) {
              lastOptimizedIdx = currOptimizedIdx;
              addToMapOfArrays(result, currOptimizedIdx, patternIdxToConfig[idx]);
            }
          });
        } else if (currTokType.PATTERN instanceof RegExp) {
          if (currTokType.PATTERN.unicode) {
            canBeOptimized = false;
            if (options.ensureOptimizations) {
              PRINT_ERROR(`${failedOptimizationPrefixMsg}	Unable to analyze < ${currTokType.PATTERN.toString()} > pattern.
	The regexp unicode flag is not currently supported by the regexp-to-ast library.
	This will disable the lexer's first char optimizations.
	For details See: https://chevrotain.io/docs/guide/resolving_lexer_errors.html#UNICODE_OPTIMIZE`);
            }
          } else {
            const optimizedCodes = getOptimizedStartCodesIndices(currTokType.PATTERN, options.ensureOptimizations);
            if (optimizedCodes.length === 0) {
              canBeOptimized = false;
            }
            optimizedCodes.forEach((code) => {
              addToMapOfArrays(result, code, patternIdxToConfig[idx]);
            });
          }
        } else {
          if (options.ensureOptimizations) {
            PRINT_ERROR(`${failedOptimizationPrefixMsg}	TokenType: <${currTokType.name}> is using a custom token pattern without providing <start_chars_hint> parameter.
	This will disable the lexer's first char optimizations.
	For details See: https://chevrotain.io/docs/guide/resolving_lexer_errors.html#CUSTOM_OPTIMIZE`);
          }
          canBeOptimized = false;
        }
        return result;
      }, []);
    });
  }
  return {
    emptyGroups,
    patternIdxToConfig,
    charCodeToPatternIdxToConfig,
    hasCustom,
    canBeOptimized
  };
}
function getAsciiClass(pattern) {
  var _a, _b;
  if (!(pattern instanceof RegExp) || pattern.flags !== "") {
    return void 0;
  }
  let ast;
  try {
    ast = getRegExpAst(pattern);
  } catch (_c) {
    return void 0;
  }
  if (ast.value.value.length !== 1 || ast.value.value[0].value.length !== 1) {
    return void 0;
  }
  let atom = ast.value.value[0].value[0];
  let quantifier;
  while (atom.type === "Group") {
    if (atom.capturing || atom.quantifier !== void 0 && quantifier !== void 0 || atom.value.value.length !== 1 || atom.value.value[0].value.length !== 1) {
      return void 0;
    }
    quantifier = (_a = atom.quantifier) !== null && _a !== void 0 ? _a : quantifier;
    atom = atom.value.value[0].value[0];
  }
  if (atom.type !== "Set" || atom.complement || atom.quantifier !== void 0 && quantifier !== void 0) {
    return void 0;
  }
  quantifier = (_b = atom.quantifier) !== null && _b !== void 0 ? _b : quantifier;
  if ((quantifier === null || quantifier === void 0 ? void 0 : quantifier.atLeast) !== 1 || quantifier.atMost !== Infinity || !quantifier.greedy) {
    return void 0;
  }
  const result = new Uint8Array(128);
  for (const item of atom.value) {
    const from = typeof item === "number" ? item : item.from;
    const to = typeof item === "number" ? item : item.to;
    if (from < 0 || to >= result.length) {
      return void 0;
    }
    result.fill(1, from, to + 1);
  }
  return result;
}
function validatePatterns(tokenTypes, validModesNames) {
  let errors = [];
  const missingResult = findMissingPatterns(tokenTypes);
  errors = errors.concat(missingResult.errors);
  const invalidResult = findInvalidPatterns(missingResult.valid);
  const validTokenTypes = invalidResult.valid;
  errors = errors.concat(invalidResult.errors);
  errors = errors.concat(validateRegExpPattern(validTokenTypes));
  errors = errors.concat(findInvalidGroupType(validTokenTypes));
  errors = errors.concat(findModesThatDoNotExist(validTokenTypes, validModesNames));
  errors = errors.concat(findUnreachablePatterns(validTokenTypes));
  return errors;
}
function validateRegExpPattern(tokenTypes) {
  let errors = [];
  const withRegExpPatterns = tokenTypes.filter((currTokType) => currTokType[PATTERN] instanceof RegExp);
  errors = errors.concat(findEndOfInputAnchor(withRegExpPatterns));
  errors = errors.concat(findStartOfInputAnchor(withRegExpPatterns));
  errors = errors.concat(findUnsupportedFlags(withRegExpPatterns));
  errors = errors.concat(findDuplicatePatterns(withRegExpPatterns));
  errors = errors.concat(findEmptyMatchRegExps(withRegExpPatterns));
  return errors;
}
function findMissingPatterns(tokenTypes) {
  const tokenTypesWithMissingPattern = tokenTypes.filter((currType) => {
    return !Object.hasOwn(currType, PATTERN);
  });
  const errors = tokenTypesWithMissingPattern.map((currType) => {
    return {
      message: "Token Type: ->" + currType.name + "<- missing static 'PATTERN' property",
      type: LexerDefinitionErrorType.MISSING_PATTERN,
      tokenTypes: [currType]
    };
  });
  const valid = tokenTypes.filter((x) => !tokenTypesWithMissingPattern.includes(x));
  return { errors, valid };
}
function findInvalidPatterns(tokenTypes) {
  const tokenTypesWithInvalidPattern = tokenTypes.filter((currType) => {
    const pattern = currType[PATTERN];
    return !(pattern instanceof RegExp) && !(typeof pattern === "function") && !Object.hasOwn(pattern, "exec") && !(typeof pattern === "string");
  });
  const errors = tokenTypesWithInvalidPattern.map((currType) => {
    return {
      message: "Token Type: ->" + currType.name + "<- static 'PATTERN' can only be a RegExp, a Function matching the {CustomPatternMatcherFunc} type or an Object matching the {ICustomPattern} interface.",
      type: LexerDefinitionErrorType.INVALID_PATTERN,
      tokenTypes: [currType]
    };
  });
  const valid = tokenTypes.filter((x) => !tokenTypesWithInvalidPattern.includes(x));
  return { errors, valid };
}
var end_of_input = /[^\\][$]/;
function findEndOfInputAnchor(tokenTypes) {
  class EndAnchorFinder extends BaseRegExpVisitor {
    constructor() {
      super(...arguments);
      this.found = false;
    }
    visitEndAnchor(node) {
      this.found = true;
    }
  }
  const invalidRegex = tokenTypes.filter((currType) => {
    const pattern = currType.PATTERN;
    try {
      const regexpAst = getRegExpAst(pattern);
      const endAnchorVisitor = new EndAnchorFinder();
      endAnchorVisitor.visit(regexpAst);
      return endAnchorVisitor.found;
    } catch (e) {
      return end_of_input.test(pattern.source);
    }
  });
  const errors = invalidRegex.map((currType) => {
    return {
      message: "Unexpected RegExp Anchor Error:\n	Token Type: ->" + currType.name + "<- static 'PATTERN' cannot contain end of input anchor '$'\n	See chevrotain.io/docs/guide/resolving_lexer_errors.html#ANCHORS	for details.",
      type: LexerDefinitionErrorType.EOI_ANCHOR_FOUND,
      tokenTypes: [currType]
    };
  });
  return errors;
}
function findEmptyMatchRegExps(tokenTypes) {
  const matchesEmptyString = tokenTypes.filter((currType) => {
    const pattern = currType.PATTERN;
    return pattern.test("");
  });
  const errors = matchesEmptyString.map((currType) => {
    return {
      message: "Token Type: ->" + currType.name + "<- static 'PATTERN' must not match an empty string",
      type: LexerDefinitionErrorType.EMPTY_MATCH_PATTERN,
      tokenTypes: [currType]
    };
  });
  return errors;
}
var start_of_input = /[^\\[][\^]|^\^/;
function findStartOfInputAnchor(tokenTypes) {
  class StartAnchorFinder extends BaseRegExpVisitor {
    constructor() {
      super(...arguments);
      this.found = false;
    }
    visitStartAnchor(node) {
      this.found = true;
    }
  }
  const invalidRegex = tokenTypes.filter((currType) => {
    const pattern = currType.PATTERN;
    try {
      const regexpAst = getRegExpAst(pattern);
      const startAnchorVisitor = new StartAnchorFinder();
      startAnchorVisitor.visit(regexpAst);
      return startAnchorVisitor.found;
    } catch (e) {
      return start_of_input.test(pattern.source);
    }
  });
  const errors = invalidRegex.map((currType) => {
    return {
      message: "Unexpected RegExp Anchor Error:\n	Token Type: ->" + currType.name + "<- static 'PATTERN' cannot contain start of input anchor '^'\n	See https://chevrotain.io/docs/guide/resolving_lexer_errors.html#ANCHORS	for details.",
      type: LexerDefinitionErrorType.SOI_ANCHOR_FOUND,
      tokenTypes: [currType]
    };
  });
  return errors;
}
function findUnsupportedFlags(tokenTypes) {
  const invalidFlags = tokenTypes.filter((currType) => {
    const pattern = currType[PATTERN];
    return pattern instanceof RegExp && (pattern.multiline || pattern.global);
  });
  const errors = invalidFlags.map((currType) => {
    return {
      message: "Token Type: ->" + currType.name + "<- static 'PATTERN' may NOT contain global('g') or multiline('m')",
      type: LexerDefinitionErrorType.UNSUPPORTED_FLAGS_FOUND,
      tokenTypes: [currType]
    };
  });
  return errors;
}
function findDuplicatePatterns(tokenTypes) {
  const found = [];
  let identicalPatterns = tokenTypes.map((outerType) => {
    return tokenTypes.reduce((result, innerType) => {
      if (outerType.PATTERN.source === innerType.PATTERN.source && !found.includes(innerType) && innerType.PATTERN !== Lexer.NA) {
        found.push(innerType);
        result.push(innerType);
        return result;
      }
      return result;
    }, []);
  });
  identicalPatterns = identicalPatterns.filter(Boolean);
  const duplicatePatterns = identicalPatterns.filter((currIdenticalSet) => {
    return currIdenticalSet.length > 1;
  });
  const errors = duplicatePatterns.map((setOfIdentical) => {
    const tokenTypeNames = setOfIdentical.map((currType) => {
      return currType.name;
    });
    const dupPatternSrc = setOfIdentical[0].PATTERN;
    return {
      message: `The same RegExp pattern ->${dupPatternSrc}<-has been used in all of the following Token Types: ${tokenTypeNames.join(", ")} <-`,
      type: LexerDefinitionErrorType.DUPLICATE_PATTERNS_FOUND,
      tokenTypes: setOfIdentical
    };
  });
  return errors;
}
function findInvalidGroupType(tokenTypes) {
  const invalidTypes = tokenTypes.filter((clazz) => {
    if (!Object.hasOwn(clazz, "GROUP")) {
      return false;
    }
    const group = clazz.GROUP;
    return group !== Lexer.SKIPPED && group !== Lexer.NA && !(typeof group === "string");
  });
  const errors = invalidTypes.map((currType) => {
    return {
      message: "Token Type: ->" + currType.name + "<- static 'GROUP' can only be Lexer.SKIPPED/Lexer.NA/A String",
      type: LexerDefinitionErrorType.INVALID_GROUP_TYPE_FOUND,
      tokenTypes: [currType]
    };
  });
  return errors;
}
function findModesThatDoNotExist(tokenTypes, validModes) {
  const invalidModes = tokenTypes.filter((clazz) => {
    return clazz.PUSH_MODE !== void 0 && !validModes.includes(clazz.PUSH_MODE);
  });
  const errors = invalidModes.map((tokType) => {
    const msg = `Token Type: ->${tokType.name}<- static 'PUSH_MODE' value cannot refer to a Lexer Mode ->${tokType.PUSH_MODE}<-which does not exist`;
    return {
      message: msg,
      type: LexerDefinitionErrorType.PUSH_MODE_DOES_NOT_EXIST,
      tokenTypes: [tokType]
    };
  });
  return errors;
}
function findUnreachablePatterns(tokenTypes) {
  const errors = [];
  const canBeTested = tokenTypes.reduce((result, tokType, idx) => {
    const pattern = tokType.PATTERN;
    if (pattern === Lexer.NA) {
      return result;
    }
    if (typeof pattern === "string") {
      result.push({ str: pattern, idx, tokenType: tokType });
    } else if (pattern instanceof RegExp && noMetaChar(pattern)) {
      result.push({ str: pattern.source, idx, tokenType: tokType });
    }
    return result;
  }, []);
  tokenTypes.forEach((aTokType, aIdx) => {
    canBeTested.forEach(({ str: bStr, idx: bIdx, tokenType: bTokType }) => {
      if (aIdx < bIdx && tryToMatchStrToPattern(bStr, aTokType.PATTERN)) {
        const msg = `Token: ->${bTokType.name}<- can never be matched.
Because it appears AFTER the Token Type ->${aTokType.name}<-in the lexer's definition.
See https://chevrotain.io/docs/guide/resolving_lexer_errors.html#UNREACHABLE`;
        errors.push({
          message: msg,
          type: LexerDefinitionErrorType.UNREACHABLE_PATTERN,
          tokenTypes: [aTokType, bTokType]
        });
      }
    });
  });
  return errors;
}
function tryToMatchStrToPattern(str, pattern) {
  if (pattern instanceof RegExp) {
    if (usesLookAheadOrBehind(pattern)) {
      return false;
    }
    const regExpArray = pattern.exec(str);
    return regExpArray !== null && regExpArray.index === 0;
  } else if (typeof pattern === "function") {
    return pattern(str, 0, [], {});
  } else if (Object.hasOwn(pattern, "exec")) {
    return pattern.exec(str, 0, [], {});
  } else if (typeof pattern === "string") {
    return pattern === str;
  } else {
    throw Error("non exhaustive match");
  }
}
function noMetaChar(regExp) {
  const metaChars = [
    ".",
    "\\",
    "[",
    "]",
    "|",
    "^",
    "$",
    "(",
    ")",
    "?",
    "*",
    "+",
    "{"
  ];
  return metaChars.find((char) => regExp.source.indexOf(char) !== -1) === void 0;
}
function usesLookAheadOrBehind(regExp) {
  return /(\(\?=)|(\(\?!)|(\(\?<=)|(\(\?<!)/.test(regExp.source);
}
function addStickyFlag(pattern) {
  const flags = pattern.ignoreCase ? "iy" : "y";
  return new RegExp(`${pattern.source}`, flags);
}
function performRuntimeChecks(lexerDefinition, trackLines, lineTerminatorCharacters) {
  const errors = [];
  if (!Object.hasOwn(lexerDefinition, DEFAULT_MODE)) {
    errors.push({
      message: "A MultiMode Lexer cannot be initialized without a <" + DEFAULT_MODE + "> property in its definition\n",
      type: LexerDefinitionErrorType.MULTI_MODE_LEXER_WITHOUT_DEFAULT_MODE
    });
  }
  if (!Object.hasOwn(lexerDefinition, MODES)) {
    errors.push({
      message: "A MultiMode Lexer cannot be initialized without a <" + MODES + "> property in its definition\n",
      type: LexerDefinitionErrorType.MULTI_MODE_LEXER_WITHOUT_MODES_PROPERTY
    });
  }
  if (Object.hasOwn(lexerDefinition, MODES) && Object.hasOwn(lexerDefinition, DEFAULT_MODE) && !Object.hasOwn(lexerDefinition.modes, lexerDefinition.defaultMode)) {
    errors.push({
      message: `A MultiMode Lexer cannot be initialized with a ${DEFAULT_MODE}: <${lexerDefinition.defaultMode}>which does not exist
`,
      type: LexerDefinitionErrorType.MULTI_MODE_LEXER_DEFAULT_MODE_VALUE_DOES_NOT_EXIST
    });
  }
  if (Object.hasOwn(lexerDefinition, MODES)) {
    Object.keys(lexerDefinition.modes).forEach((currModeName) => {
      const currModeValue = lexerDefinition.modes[currModeName];
      currModeValue.forEach((currTokType, currIdx) => {
        if (currTokType === void 0) {
          errors.push({
            message: `A Lexer cannot be initialized using an undefined Token Type. Mode:<${currModeName}> at index: <${currIdx}>
`,
            type: LexerDefinitionErrorType.LEXER_DEFINITION_CANNOT_CONTAIN_UNDEFINED
          });
        } else if (Object.hasOwn(currTokType, "LONGER_ALT")) {
          const longerAlt = Array.isArray(currTokType.LONGER_ALT) ? currTokType.LONGER_ALT : [currTokType.LONGER_ALT];
          longerAlt.forEach((currLongerAlt) => {
            if (currLongerAlt !== void 0 && !currModeValue.includes(currLongerAlt)) {
              errors.push({
                message: `A MultiMode Lexer cannot be initialized with a longer_alt <${currLongerAlt.name}> on token <${currTokType.name}> outside of mode <${currModeName}>
`,
                type: LexerDefinitionErrorType.MULTI_MODE_LEXER_LONGER_ALT_NOT_IN_CURRENT_MODE
              });
            }
          });
        }
      });
    });
  }
  return errors;
}
function performWarningRuntimeChecks(lexerDefinition, trackLines, lineTerminatorCharacters) {
  const warnings = [];
  let hasAnyLineBreak = false;
  const allTokenTypes = Object.values(lexerDefinition.modes || {}).flat().filter(Boolean);
  const concreteTokenTypes = allTokenTypes.filter((currType) => currType[PATTERN] !== Lexer.NA);
  const terminatorCharCodes = getCharCodes(lineTerminatorCharacters);
  if (trackLines) {
    concreteTokenTypes.forEach((tokType) => {
      const currIssue = checkLineBreaksIssues(tokType, terminatorCharCodes);
      if (currIssue !== false) {
        const message = buildLineBreakIssueMessage(tokType, currIssue);
        const warningDescriptor = {
          message,
          type: currIssue.issue,
          tokenType: tokType
        };
        warnings.push(warningDescriptor);
      } else {
        if (Object.hasOwn(tokType, "LINE_BREAKS")) {
          if (tokType.LINE_BREAKS === true) {
            hasAnyLineBreak = true;
          }
        } else {
          if (canMatchCharCode(terminatorCharCodes, tokType.PATTERN)) {
            hasAnyLineBreak = true;
          }
        }
      }
    });
  }
  if (trackLines && !hasAnyLineBreak) {
    warnings.push({
      message: "Warning: No LINE_BREAKS Found.\n	This Lexer has been defined to track line and column information,\n	But none of the Token Types can be identified as matching a line terminator.\n	See https://chevrotain.io/docs/guide/resolving_lexer_errors.html#LINE_BREAKS \n	for details.",
      type: LexerDefinitionErrorType.NO_LINE_BREAKS_FLAGS
    });
  }
  return warnings;
}
function isCustomPattern(tokenType) {
  const pattern = tokenType.PATTERN;
  if (pattern instanceof RegExp) {
    return false;
  } else if (typeof pattern === "function") {
    return true;
  } else if (Object.hasOwn(pattern, "exec")) {
    return true;
  } else if (typeof pattern === "string") {
    return false;
  } else {
    throw Error("non exhaustive match");
  }
}
function isShortPattern(pattern) {
  if (typeof pattern === "string" && pattern.length === 1) {
    return pattern.charCodeAt(0);
  } else {
    return false;
  }
}
var LineTerminatorOptimizedTester = {
  // implements /\n|\r\n?/g.test
  test: function(text) {
    const len = text.length;
    for (let i = this.lastIndex; i < len; i++) {
      const c = text.charCodeAt(i);
      if (c === 10) {
        this.lastIndex = i + 1;
        return true;
      } else if (c === 13) {
        if (text.charCodeAt(i + 1) === 10) {
          this.lastIndex = i + 2;
        } else {
          this.lastIndex = i + 1;
        }
        return true;
      }
    }
    return false;
  },
  lastIndex: 0
};
function checkLineBreaksIssues(tokType, lineTerminatorCharCodes) {
  if (Object.hasOwn(tokType, "LINE_BREAKS")) {
    return false;
  } else {
    if (tokType.PATTERN instanceof RegExp) {
      try {
        canMatchCharCode(lineTerminatorCharCodes, tokType.PATTERN);
      } catch (e) {
        return {
          issue: LexerDefinitionErrorType.IDENTIFY_TERMINATOR,
          errMsg: e.message
        };
      }
      return false;
    } else if (typeof tokType.PATTERN === "string") {
      return false;
    } else if (isCustomPattern(tokType)) {
      return { issue: LexerDefinitionErrorType.CUSTOM_LINE_BREAK };
    } else {
      throw Error("non exhaustive match");
    }
  }
}
function buildLineBreakIssueMessage(tokType, details) {
  if (details.issue === LexerDefinitionErrorType.IDENTIFY_TERMINATOR) {
    return `Warning: unable to identify line terminator usage in pattern.
	The problem is in the <${tokType.name}> Token Type
	 Root cause: ${details.errMsg}.
	For details See: https://chevrotain.io/docs/guide/resolving_lexer_errors.html#IDENTIFY_TERMINATOR`;
  } else if (details.issue === LexerDefinitionErrorType.CUSTOM_LINE_BREAK) {
    return `Warning: A Custom Token Pattern should specify the <line_breaks> option.
	The problem is in the <${tokType.name}> Token Type
	For details See: https://chevrotain.io/docs/guide/resolving_lexer_errors.html#CUSTOM_LINE_BREAK`;
  } else {
    throw Error("non exhaustive match");
  }
}
function getCharCodes(charsOrCodes) {
  const charCodes = charsOrCodes.map((numOrString) => {
    if (typeof numOrString === "string") {
      return numOrString.charCodeAt(0);
    } else {
      return numOrString;
    }
  });
  return charCodes;
}
function addToMapOfArrays(map, key, value) {
  if (map[key] === void 0) {
    map[key] = [value];
  } else {
    map[key].push(value);
  }
}
var minOptimizationVal = 256;
var charCodeToOptimizedIdxMap = [];
function charCodeToOptimizedIndex(charCode) {
  return charCode < minOptimizationVal ? charCode : charCodeToOptimizedIdxMap[charCode];
}
function initCharCodeToOptimizedIndexMap() {
  if (charCodeToOptimizedIdxMap.length === 0) {
    charCodeToOptimizedIdxMap = new Array(65536);
    for (let i = 0; i < 65536; i++) {
      charCodeToOptimizedIdxMap[i] = i > 255 ? 255 + ~~(i / 255) : i;
    }
  }
}

// node_modules/chevrotain/lib/src/scan/tokens.js
function tokenStructuredMatcher(tokInstance, tokConstructor) {
  const instanceType = tokInstance.tokenTypeIdx;
  if (instanceType === tokConstructor.tokenTypeIdx) {
    return true;
  } else {
    return tokConstructor.isParent === true && tokConstructor.categoryMatchesMap[instanceType] === true;
  }
}
function tokenStructuredMatcherNoCategories(token, tokType) {
  return token.tokenTypeIdx === tokType.tokenTypeIdx;
}
var tokenShortNameIdx = 1;
var tokenIdxToClass = {};
function augmentTokenTypes(tokenTypes) {
  const tokenTypesAndParents = expandCategories(tokenTypes);
  assignTokenDefaultProps(tokenTypesAndParents);
  assignCategoriesMapProp(tokenTypesAndParents);
  assignCategoriesTokensProp(tokenTypesAndParents);
  tokenTypesAndParents.forEach((tokType) => {
    tokType.isParent = tokType.categoryMatches.length > 0;
  });
}
function expandCategories(tokenTypes) {
  let result = [...tokenTypes];
  let categories = tokenTypes;
  let searching = true;
  while (searching) {
    categories = categories.map((currTokType) => currTokType.CATEGORIES).flat().filter(Boolean);
    const newCategories = categories.filter((x) => !result.includes(x));
    result = result.concat(newCategories);
    if (newCategories.length === 0) {
      searching = false;
    } else {
      categories = newCategories;
    }
  }
  return result;
}
function assignTokenDefaultProps(tokenTypes) {
  tokenTypes.forEach((currTokType) => {
    if (!hasShortKeyProperty(currTokType)) {
      tokenIdxToClass[tokenShortNameIdx] = currTokType;
      currTokType.tokenTypeIdx = tokenShortNameIdx++;
    }
    if (hasCategoriesProperty(currTokType) && !Array.isArray(currTokType.CATEGORIES)) {
      currTokType.CATEGORIES = [currTokType.CATEGORIES];
    }
    if (!hasCategoriesProperty(currTokType)) {
      currTokType.CATEGORIES = [];
    }
    if (!hasExtendingTokensTypesProperty(currTokType)) {
      currTokType.categoryMatches = [];
    }
    if (!hasExtendingTokensTypesMapProperty(currTokType)) {
      currTokType.categoryMatchesMap = {};
    }
  });
}
function assignCategoriesTokensProp(tokenTypes) {
  tokenTypes.forEach((currTokType) => {
    currTokType.categoryMatches = [];
    Object.keys(currTokType.categoryMatchesMap).forEach((key) => {
      currTokType.categoryMatches.push(tokenIdxToClass[key].tokenTypeIdx);
    });
  });
}
function assignCategoriesMapProp(tokenTypes) {
  tokenTypes.forEach((currTokType) => {
    singleAssignCategoriesToksMap([], currTokType);
  });
}
function singleAssignCategoriesToksMap(path, nextNode) {
  path.forEach((pathNode) => {
    nextNode.categoryMatchesMap[pathNode.tokenTypeIdx] = true;
  });
  nextNode.CATEGORIES.forEach((nextCategory) => {
    const newPath = path.concat(nextNode);
    if (!newPath.includes(nextCategory)) {
      singleAssignCategoriesToksMap(newPath, nextCategory);
    }
  });
}
function hasShortKeyProperty(tokType) {
  return Object.hasOwn(tokType !== null && tokType !== void 0 ? tokType : {}, "tokenTypeIdx");
}
function hasCategoriesProperty(tokType) {
  return Object.hasOwn(tokType !== null && tokType !== void 0 ? tokType : {}, "CATEGORIES");
}
function hasExtendingTokensTypesProperty(tokType) {
  return Object.hasOwn(tokType !== null && tokType !== void 0 ? tokType : {}, "categoryMatches");
}
function hasExtendingTokensTypesMapProperty(tokType) {
  return Object.hasOwn(tokType !== null && tokType !== void 0 ? tokType : {}, "categoryMatchesMap");
}
function isTokenType(tokType) {
  return Object.hasOwn(tokType !== null && tokType !== void 0 ? tokType : {}, "tokenTypeIdx");
}

// node_modules/chevrotain/lib/src/scan/lexer_errors_public.js
var defaultLexerErrorProvider = {
  buildUnableToPopLexerModeMessage(token) {
    return `Unable to pop Lexer Mode after encountering Token ->${token.image}<- The Mode Stack is empty`;
  },
  buildUnexpectedCharactersMessage(fullText, startOffset, length, line, column, mode) {
    return `unexpected character: ->${fullText.charAt(startOffset)}<- at offset: ${startOffset}, skipped ${length} characters.`;
  }
};

// node_modules/chevrotain/lib/src/scan/lexer_public.js
var LexerDefinitionErrorType;
(function(LexerDefinitionErrorType2) {
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["MISSING_PATTERN"] = 0] = "MISSING_PATTERN";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["INVALID_PATTERN"] = 1] = "INVALID_PATTERN";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["EOI_ANCHOR_FOUND"] = 2] = "EOI_ANCHOR_FOUND";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["UNSUPPORTED_FLAGS_FOUND"] = 3] = "UNSUPPORTED_FLAGS_FOUND";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["DUPLICATE_PATTERNS_FOUND"] = 4] = "DUPLICATE_PATTERNS_FOUND";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["INVALID_GROUP_TYPE_FOUND"] = 5] = "INVALID_GROUP_TYPE_FOUND";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["PUSH_MODE_DOES_NOT_EXIST"] = 6] = "PUSH_MODE_DOES_NOT_EXIST";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["MULTI_MODE_LEXER_WITHOUT_DEFAULT_MODE"] = 7] = "MULTI_MODE_LEXER_WITHOUT_DEFAULT_MODE";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["MULTI_MODE_LEXER_WITHOUT_MODES_PROPERTY"] = 8] = "MULTI_MODE_LEXER_WITHOUT_MODES_PROPERTY";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["MULTI_MODE_LEXER_DEFAULT_MODE_VALUE_DOES_NOT_EXIST"] = 9] = "MULTI_MODE_LEXER_DEFAULT_MODE_VALUE_DOES_NOT_EXIST";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["LEXER_DEFINITION_CANNOT_CONTAIN_UNDEFINED"] = 10] = "LEXER_DEFINITION_CANNOT_CONTAIN_UNDEFINED";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["SOI_ANCHOR_FOUND"] = 11] = "SOI_ANCHOR_FOUND";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["EMPTY_MATCH_PATTERN"] = 12] = "EMPTY_MATCH_PATTERN";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["NO_LINE_BREAKS_FLAGS"] = 13] = "NO_LINE_BREAKS_FLAGS";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["UNREACHABLE_PATTERN"] = 14] = "UNREACHABLE_PATTERN";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["IDENTIFY_TERMINATOR"] = 15] = "IDENTIFY_TERMINATOR";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["CUSTOM_LINE_BREAK"] = 16] = "CUSTOM_LINE_BREAK";
  LexerDefinitionErrorType2[LexerDefinitionErrorType2["MULTI_MODE_LEXER_LONGER_ALT_NOT_IN_CURRENT_MODE"] = 17] = "MULTI_MODE_LEXER_LONGER_ALT_NOT_IN_CURRENT_MODE";
})(LexerDefinitionErrorType || (LexerDefinitionErrorType = {}));
var DEFAULT_LEXER_CONFIG = {
  deferDefinitionErrorsHandling: false,
  positionTracking: "full",
  lineTerminatorsPattern: /\n|\r\n?/g,
  lineTerminatorCharacters: ["\n", "\r"],
  ensureOptimizations: false,
  safeMode: false,
  errorMessageProvider: defaultLexerErrorProvider,
  traceInitPerf: false,
  skipValidations: false,
  recoveryEnabled: true
};
Object.freeze(DEFAULT_LEXER_CONFIG);
var Lexer = class {
  constructor(lexerDefinition, config = DEFAULT_LEXER_CONFIG) {
    this.lexerDefinition = lexerDefinition;
    this.lexerDefinitionErrors = [];
    this.lexerDefinitionWarning = [];
    this.patternIdxToConfig = {};
    this.charCodeToPatternIdxToConfig = {};
    this.modes = [];
    this.emptyGroups = {};
    this.cachedGroupKeys = [];
    this.trackStartLines = true;
    this.trackEndLines = true;
    this.hasCustom = false;
    this.canModeBeOptimized = {};
    this.TRACE_INIT = (phaseDesc, phaseImpl) => {
      if (this.traceInitPerf === true) {
        this.traceInitIndent++;
        const indent = new Array(this.traceInitIndent + 1).join("	");
        if (this.traceInitIndent < this.traceInitMaxIdent) {
          console.log(`${indent}--> <${phaseDesc}>`);
        }
        const { time, value } = timer(phaseImpl);
        const traceMethod = time > 10 ? console.warn : console.log;
        if (this.traceInitIndent < this.traceInitMaxIdent) {
          traceMethod(`${indent}<-- <${phaseDesc}> time: ${time}ms`);
        }
        this.traceInitIndent--;
        return value;
      } else {
        return phaseImpl();
      }
    };
    if (typeof config === "boolean") {
      throw Error("The second argument to the Lexer constructor is now an ILexerConfig Object.\na boolean 2nd argument is no longer supported");
    }
    this.config = Object.assign({}, DEFAULT_LEXER_CONFIG, config);
    const traceInitVal = this.config.traceInitPerf;
    if (traceInitVal === true) {
      this.traceInitMaxIdent = Infinity;
      this.traceInitPerf = true;
    } else if (typeof traceInitVal === "number") {
      this.traceInitMaxIdent = traceInitVal;
      this.traceInitPerf = true;
    }
    this.traceInitIndent = -1;
    this.TRACE_INIT("Lexer Constructor", () => {
      let actualDefinition;
      let hasOnlySingleMode = true;
      this.TRACE_INIT("Lexer Config handling", () => {
        if (this.config.lineTerminatorsPattern === DEFAULT_LEXER_CONFIG.lineTerminatorsPattern) {
          this.config.lineTerminatorsPattern = LineTerminatorOptimizedTester;
        } else {
          if (this.config.lineTerminatorCharacters === DEFAULT_LEXER_CONFIG.lineTerminatorCharacters) {
            throw Error("Error: Missing <lineTerminatorCharacters> property on the Lexer config.\n	For details See: https://chevrotain.io/docs/guide/resolving_lexer_errors.html#MISSING_LINE_TERM_CHARS");
          }
        }
        if (config.safeMode && config.ensureOptimizations) {
          throw Error('"safeMode" and "ensureOptimizations" flags are mutually exclusive.');
        }
        this.trackStartLines = /full|onlyStart/i.test(this.config.positionTracking);
        this.trackEndLines = /full/i.test(this.config.positionTracking);
        if (Array.isArray(lexerDefinition)) {
          actualDefinition = {
            modes: { defaultMode: [...lexerDefinition] },
            defaultMode: DEFAULT_MODE
          };
        } else {
          hasOnlySingleMode = false;
          actualDefinition = Object.assign({}, lexerDefinition);
        }
      });
      if (this.config.skipValidations === false) {
        this.TRACE_INIT("performRuntimeChecks", () => {
          this.lexerDefinitionErrors = this.lexerDefinitionErrors.concat(performRuntimeChecks(actualDefinition, this.trackStartLines, this.config.lineTerminatorCharacters));
        });
        this.TRACE_INIT("performWarningRuntimeChecks", () => {
          this.lexerDefinitionWarning = this.lexerDefinitionWarning.concat(performWarningRuntimeChecks(actualDefinition, this.trackStartLines, this.config.lineTerminatorCharacters));
        });
      }
      actualDefinition.modes = actualDefinition.modes ? actualDefinition.modes : {};
      Object.entries(actualDefinition.modes).forEach(([currModeName, currModeValue]) => {
        actualDefinition.modes[currModeName] = currModeValue.filter((currTokType) => currTokType !== void 0);
      });
      const allModeNames = Object.keys(actualDefinition.modes);
      Object.entries(actualDefinition.modes).forEach(([currModName, currModDef]) => {
        this.TRACE_INIT(`Mode: <${currModName}> processing`, () => {
          this.modes.push(currModName);
          if (this.config.skipValidations === false) {
            this.TRACE_INIT(`validatePatterns`, () => {
              this.lexerDefinitionErrors = this.lexerDefinitionErrors.concat(validatePatterns(currModDef, allModeNames));
            });
          }
          if (this.lexerDefinitionErrors.length === 0) {
            augmentTokenTypes(currModDef);
            let currAnalyzeResult;
            this.TRACE_INIT(`analyzeTokenTypes`, () => {
              currAnalyzeResult = analyzeTokenTypes(currModDef, {
                lineTerminatorCharacters: this.config.lineTerminatorCharacters,
                positionTracking: config.positionTracking,
                ensureOptimizations: config.ensureOptimizations,
                safeMode: config.safeMode,
                tracer: this.TRACE_INIT
              });
            });
            this.patternIdxToConfig[currModName] = currAnalyzeResult.patternIdxToConfig;
            this.charCodeToPatternIdxToConfig[currModName] = currAnalyzeResult.charCodeToPatternIdxToConfig;
            this.emptyGroups = Object.assign({}, this.emptyGroups, currAnalyzeResult.emptyGroups);
            this.hasCustom = currAnalyzeResult.hasCustom || this.hasCustom;
            this.canModeBeOptimized[currModName] = currAnalyzeResult.canBeOptimized;
          }
        });
      });
      this.defaultMode = actualDefinition.defaultMode;
      this.cachedGroupKeys = Object.keys(this.emptyGroups);
      if (this.lexerDefinitionErrors.length > 0 && !this.config.deferDefinitionErrorsHandling) {
        const allErrMessages = this.lexerDefinitionErrors.map((error) => {
          return error.message;
        });
        const allErrMessagesString = allErrMessages.join("-----------------------\n");
        throw new Error("Errors detected in definition of Lexer:\n" + allErrMessagesString);
      }
      this.lexerDefinitionWarning.forEach((warningDescriptor) => {
        PRINT_WARNING(warningDescriptor.message);
      });
      this.TRACE_INIT("Choosing sub-methods implementations", () => {
        if (hasOnlySingleMode) {
          this.handleModes = () => {
          };
        }
        if (this.trackStartLines === false) {
          this.computeNewColumn = (x) => x;
        }
        if (this.trackEndLines === false) {
          this.updateTokenEndLineColumnLocation = () => {
          };
        }
        if (/full/i.test(this.config.positionTracking)) {
          this.createTokenInstance = this.createFullToken;
        } else if (/onlyStart/i.test(this.config.positionTracking)) {
          this.createTokenInstance = this.createStartOnlyToken;
        } else if (/onlyOffset/i.test(this.config.positionTracking)) {
          this.createTokenInstance = this.createOffsetOnlyToken;
        } else {
          throw Error(`Invalid <positionTracking> config option: "${this.config.positionTracking}"`);
        }
        if (this.hasCustom) {
          this.addToken = this.addTokenUsingPush;
          this.handlePayload = this.handlePayloadWithCustom;
        } else {
          this.addToken = this.addTokenUsingMemberAccess;
          this.handlePayload = this.handlePayloadNoCustom;
        }
      });
      this.TRACE_INIT("Failed Optimization Warnings", () => {
        const unOptimizedModes = Object.entries(this.canModeBeOptimized).reduce((cannotBeOptimized, [modeName, canBeOptimized]) => {
          if (canBeOptimized === false) {
            cannotBeOptimized.push(modeName);
          }
          return cannotBeOptimized;
        }, []);
        if (config.ensureOptimizations && unOptimizedModes.length > 0) {
          throw Error(`Lexer Modes: < ${unOptimizedModes.join(", ")} > cannot be optimized.
	 Disable the "ensureOptimizations" lexer config flag to silently ignore this and run the lexer in an un-optimized mode.
	 Or inspect the console log for details on how to resolve these issues.`);
        }
      });
      this.TRACE_INIT("clearRegExpParserCache", () => {
        clearRegExpParserCache();
      });
      this.TRACE_INIT("toFastProperties", () => {
        toFastProperties(this);
      });
    });
  }
  tokenize(text, initialMode = this.defaultMode) {
    if (this.lexerDefinitionErrors.length > 0) {
      const allErrMessages = this.lexerDefinitionErrors.map((error) => {
        return error.message;
      });
      const allErrMessagesString = allErrMessages.join("-----------------------\n");
      throw new Error("Unable to Tokenize because Errors detected in definition of Lexer:\n" + allErrMessagesString);
    }
    return this.tokenizeInternal(text, initialMode);
  }
  // There is quite a bit of duplication between this and "tokenizeInternalLazy"
  // This is intentional due to performance considerations.
  // this method also used quite a bit of `!` none null assertions because it is too optimized
  // for `tsc` to always understand it is "safe"
  tokenizeInternal(text, initialMode) {
    let i, j, k, matchAltImage, longerAlt, matchedImage, payload, altPayload, imageLength, group, tokType, newToken, errLength, msg, match;
    const orgText = text;
    const orgLength = orgText.length;
    let offset = 0;
    let matchedTokensIndex = 0;
    const guessedNumberOfTokens = this.hasCustom ? 0 : Math.floor(text.length / 10);
    const matchedTokens = new Array(guessedNumberOfTokens);
    const errors = [];
    let line = this.trackStartLines ? 1 : void 0;
    let column = this.trackStartLines ? 1 : void 0;
    const groups = {};
    for (let gi = 0; gi < this.cachedGroupKeys.length; gi++) {
      groups[this.cachedGroupKeys[gi]] = [];
    }
    const trackLines = this.trackStartLines;
    const lineTerminatorPattern = this.config.lineTerminatorsPattern;
    let currModePatternsLength = 0;
    let patternIdxToConfig = [];
    let currCharCodeToPatternIdxToConfig = [];
    const modeStack = [];
    const emptyArray = [];
    Object.freeze(emptyArray);
    let isOptimizedMode = false;
    const pop_mode = (popToken) => {
      if (modeStack.length === 1 && // if we have both a POP_MODE and a PUSH_MODE this is in-fact a "transition"
      // So no error should occur.
      popToken.tokenType.PUSH_MODE === void 0) {
        const msg2 = this.config.errorMessageProvider.buildUnableToPopLexerModeMessage(popToken);
        errors.push({
          offset: popToken.startOffset,
          line: popToken.startLine,
          column: popToken.startColumn,
          length: popToken.image.length,
          message: msg2
        });
      } else {
        modeStack.pop();
        const newMode = modeStack.at(-1);
        patternIdxToConfig = this.patternIdxToConfig[newMode];
        currCharCodeToPatternIdxToConfig = this.charCodeToPatternIdxToConfig[newMode];
        currModePatternsLength = patternIdxToConfig.length;
        const modeCanBeOptimized = this.canModeBeOptimized[newMode] && this.config.safeMode === false;
        if (currCharCodeToPatternIdxToConfig && modeCanBeOptimized) {
          isOptimizedMode = true;
        } else {
          isOptimizedMode = false;
        }
      }
    };
    function push_mode(newMode) {
      modeStack.push(newMode);
      currCharCodeToPatternIdxToConfig = this.charCodeToPatternIdxToConfig[newMode];
      patternIdxToConfig = this.patternIdxToConfig[newMode];
      currModePatternsLength = patternIdxToConfig.length;
      const modeCanBeOptimized = this.canModeBeOptimized[newMode] && this.config.safeMode === false;
      if (currCharCodeToPatternIdxToConfig && modeCanBeOptimized) {
        isOptimizedMode = true;
      } else {
        isOptimizedMode = false;
      }
    }
    push_mode.call(this, initialMode);
    let currConfig;
    const recoveryEnabled = this.config.recoveryEnabled;
    while (offset < orgLength) {
      matchedImage = null;
      imageLength = -1;
      const nextCharCode = orgText.charCodeAt(offset);
      let chosenPatternIdxToConfig;
      if (isOptimizedMode) {
        const optimizedCharIdx = charCodeToOptimizedIndex(nextCharCode);
        const possiblePatterns = currCharCodeToPatternIdxToConfig[optimizedCharIdx];
        chosenPatternIdxToConfig = possiblePatterns !== void 0 ? possiblePatterns : emptyArray;
      } else {
        chosenPatternIdxToConfig = patternIdxToConfig;
      }
      const chosenPatternsLength = chosenPatternIdxToConfig.length;
      for (i = 0; i < chosenPatternsLength; i++) {
        currConfig = chosenPatternIdxToConfig[i];
        const currPattern = currConfig.pattern;
        payload = null;
        switch (currConfig.matchType) {
          case SINGLE_CHAR_MATCH:
            if (nextCharCode === currConfig.short) {
              imageLength = 1;
              matchedImage = currPattern;
            }
            break;
          case CUSTOM_MATCH:
            match = currPattern.exec(orgText, offset, matchedTokens, groups);
            if (match !== null) {
              matchedImage = match[0];
              imageLength = matchedImage.length;
              if (match.payload !== void 0) {
                payload = match.payload;
              }
            } else {
              matchedImage = null;
            }
            break;
          case ASCII_CLASS_MATCH: {
            const asciiClass = currConfig.asciiClass;
            if (asciiClass[nextCharCode] !== 1) {
              currPattern.lastIndex = 0;
              break;
            }
            let endOffset = offset + 1;
            while (asciiClass[orgText.charCodeAt(endOffset)] === 1) {
              endOffset++;
            }
            imageLength = endOffset - offset;
            currPattern.lastIndex = endOffset;
            break;
          }
          case REG_EXP_MATCH:
            currPattern.lastIndex = offset;
            imageLength = this.matchLength(currPattern, text, offset);
            break;
        }
        if (imageLength !== -1) {
          longerAlt = currConfig.longerAlt;
          if (longerAlt !== void 0) {
            matchedImage = text.substring(offset, offset + imageLength);
            const longerAltLength = longerAlt.length;
            for (k = 0; k < longerAltLength; k++) {
              const longerAltConfig = patternIdxToConfig[longerAlt[k]];
              const longerAltPattern = longerAltConfig.pattern;
              altPayload = null;
              if (longerAltConfig.matchType === CUSTOM_MATCH) {
                match = longerAltPattern.exec(orgText, offset, matchedTokens, groups);
                if (match !== null) {
                  matchAltImage = match[0];
                  if (match.payload !== void 0) {
                    altPayload = match.payload;
                  }
                } else {
                  matchAltImage = null;
                }
              } else {
                longerAltPattern.lastIndex = offset;
                matchAltImage = this.match(longerAltPattern, text, offset);
              }
              if (matchAltImage && matchAltImage.length > matchedImage.length) {
                matchedImage = matchAltImage;
                imageLength = matchAltImage.length;
                payload = altPayload;
                currConfig = longerAltConfig;
                break;
              }
            }
          }
          break;
        }
      }
      if (imageLength !== -1) {
        group = currConfig.group;
        if (group !== void 0) {
          matchedImage = matchedImage !== null ? matchedImage : text.substring(offset, offset + imageLength);
          tokType = currConfig.tokenTypeIdx;
          newToken = this.createTokenInstance(matchedImage, offset, tokType, currConfig.tokenType, line, column, imageLength);
          this.handlePayload(newToken, payload);
          if (group === false) {
            matchedTokensIndex = this.addToken(matchedTokens, matchedTokensIndex, newToken);
          } else {
            groups[group].push(newToken);
          }
        }
        if (trackLines === true && currConfig.canLineTerminator === true) {
          let numOfLTsInMatch = 0;
          let foundTerminator;
          let lastLTEndOffset;
          lineTerminatorPattern.lastIndex = 0;
          do {
            matchedImage = matchedImage !== null ? matchedImage : text.substring(offset, offset + imageLength);
            foundTerminator = lineTerminatorPattern.test(matchedImage);
            if (foundTerminator === true) {
              lastLTEndOffset = lineTerminatorPattern.lastIndex - 1;
              numOfLTsInMatch++;
            }
          } while (foundTerminator === true);
          if (numOfLTsInMatch !== 0) {
            line = line + numOfLTsInMatch;
            column = imageLength - lastLTEndOffset;
            this.updateTokenEndLineColumnLocation(newToken, group, lastLTEndOffset, numOfLTsInMatch, line, column, imageLength);
          } else {
            column = this.computeNewColumn(column, imageLength);
          }
        } else {
          column = this.computeNewColumn(column, imageLength);
        }
        offset = offset + imageLength;
        this.handleModes(currConfig, pop_mode, push_mode, newToken);
      } else {
        const errorStartOffset = offset;
        const errorLine = line;
        const errorColumn = column;
        let foundResyncPoint = recoveryEnabled === false;
        while (foundResyncPoint === false && offset < orgLength) {
          offset++;
          for (j = 0; j < currModePatternsLength; j++) {
            const currConfig2 = patternIdxToConfig[j];
            const currPattern = currConfig2.pattern;
            switch (currConfig2.matchType) {
              case SINGLE_CHAR_MATCH:
                if (orgText.charCodeAt(offset) === currConfig2.short) {
                  foundResyncPoint = true;
                }
                break;
              case CUSTOM_MATCH:
                foundResyncPoint = currPattern.exec(orgText, offset, matchedTokens, groups) !== null;
                break;
              case ASCII_CLASS_MATCH:
              case REG_EXP_MATCH:
                currPattern.lastIndex = offset;
                foundResyncPoint = currPattern.exec(text) !== null;
                break;
            }
            if (foundResyncPoint === true) {
              break;
            }
          }
        }
        errLength = offset - errorStartOffset;
        column = this.computeNewColumn(column, errLength);
        msg = this.config.errorMessageProvider.buildUnexpectedCharactersMessage(orgText, errorStartOffset, errLength, errorLine, errorColumn, modeStack.at(-1));
        errors.push({
          offset: errorStartOffset,
          line: errorLine,
          column: errorColumn,
          length: errLength,
          message: msg
        });
        if (recoveryEnabled === false) {
          break;
        }
      }
    }
    if (!this.hasCustom) {
      matchedTokens.length = matchedTokensIndex;
    }
    return {
      tokens: matchedTokens,
      groups,
      errors
    };
  }
  handleModes(config, pop_mode, push_mode, newToken) {
    if (config.pop === true) {
      const pushMode = config.push;
      pop_mode(newToken);
      if (pushMode !== void 0) {
        push_mode.call(this, pushMode);
      }
    } else if (config.push !== void 0) {
      push_mode.call(this, config.push);
    }
  }
  // TODO: decrease this under 600 characters? inspect stripping comments option in TSC compiler
  updateTokenEndLineColumnLocation(newToken, group, lastLTIdx, numOfLTsInMatch, line, column, imageLength) {
    let lastCharIsLT, fixForEndingInLT;
    if (group !== void 0) {
      lastCharIsLT = lastLTIdx === imageLength - 1;
      fixForEndingInLT = lastCharIsLT ? -1 : 0;
      if (!(numOfLTsInMatch === 1 && lastCharIsLT === true)) {
        newToken.endLine = line + fixForEndingInLT;
        newToken.endColumn = column - 1 + -fixForEndingInLT;
      }
    }
  }
  computeNewColumn(oldColumn, imageLength) {
    return oldColumn + imageLength;
  }
  createOffsetOnlyToken(image, startOffset, tokenTypeIdx, tokenType) {
    return {
      image,
      startOffset,
      tokenTypeIdx,
      tokenType
    };
  }
  createStartOnlyToken(image, startOffset, tokenTypeIdx, tokenType, startLine, startColumn) {
    return {
      image,
      startOffset,
      startLine,
      startColumn,
      tokenTypeIdx,
      tokenType
    };
  }
  createFullToken(image, startOffset, tokenTypeIdx, tokenType, startLine, startColumn, imageLength) {
    return {
      image,
      startOffset,
      endOffset: startOffset + imageLength - 1,
      startLine,
      endLine: startLine,
      startColumn,
      endColumn: startColumn + imageLength - 1,
      tokenTypeIdx,
      tokenType
    };
  }
  addTokenUsingPush(tokenVector, index, tokenToAdd) {
    tokenVector.push(tokenToAdd);
    return index;
  }
  addTokenUsingMemberAccess(tokenVector, index, tokenToAdd) {
    tokenVector[index] = tokenToAdd;
    index++;
    return index;
  }
  handlePayloadNoCustom(token, payload) {
  }
  handlePayloadWithCustom(token, payload) {
    if (payload !== null) {
      token.payload = payload;
    }
  }
  match(pattern, text, offset) {
    const found = pattern.test(text);
    if (found === true) {
      return text.substring(offset, pattern.lastIndex);
    }
    return null;
  }
  matchLength(pattern, text, offset) {
    const found = pattern.test(text);
    if (found === true) {
      return pattern.lastIndex - offset;
    }
    return -1;
  }
};
Lexer.SKIPPED = "This marks a skipped Token pattern, this means each token identified by it will be consumed and then thrown into oblivion, this can be used to for example to completely ignore whitespace.";
Lexer.NA = /NOT_APPLICABLE/;

// node_modules/chevrotain/lib/src/scan/tokens_public.js
function tokenLabel2(tokType) {
  if (hasTokenLabel2(tokType)) {
    return tokType.LABEL;
  } else {
    return tokType.name;
  }
}
function hasTokenLabel2(obj) {
  return typeof obj.LABEL === "string" && obj.LABEL !== "";
}
var PARENT = "parent";
var CATEGORIES = "categories";
var LABEL = "label";
var GROUP = "group";
var PUSH_MODE = "push_mode";
var POP_MODE = "pop_mode";
var LONGER_ALT = "longer_alt";
var LINE_BREAKS = "line_breaks";
var START_CHARS_HINT = "start_chars_hint";
function createToken(config) {
  return createTokenInternal(config);
}
function createTokenInternal(config) {
  const pattern = config.pattern;
  const tokenType = {};
  tokenType.name = config.name;
  if (pattern !== void 0) {
    tokenType.PATTERN = pattern;
  }
  if (Object.hasOwn(config, PARENT)) {
    throw "The parent property is no longer supported.\nSee: https://github.com/chevrotain/chevrotain/issues/564#issuecomment-349062346 for details.";
  }
  if (Object.hasOwn(config, CATEGORIES)) {
    tokenType.CATEGORIES = config[CATEGORIES];
  }
  augmentTokenTypes([tokenType]);
  if (Object.hasOwn(config, LABEL)) {
    tokenType.LABEL = config[LABEL];
  }
  if (Object.hasOwn(config, GROUP)) {
    tokenType.GROUP = config[GROUP];
  }
  if (Object.hasOwn(config, POP_MODE)) {
    tokenType.POP_MODE = config[POP_MODE];
  }
  if (Object.hasOwn(config, PUSH_MODE)) {
    tokenType.PUSH_MODE = config[PUSH_MODE];
  }
  if (Object.hasOwn(config, LONGER_ALT)) {
    tokenType.LONGER_ALT = config[LONGER_ALT];
  }
  if (Object.hasOwn(config, LINE_BREAKS)) {
    tokenType.LINE_BREAKS = config[LINE_BREAKS];
  }
  if (Object.hasOwn(config, START_CHARS_HINT)) {
    tokenType.START_CHARS_HINT = config[START_CHARS_HINT];
  }
  return tokenType;
}
var EOF = createToken({ name: "EOF", pattern: Lexer.NA });
augmentTokenTypes([EOF]);
function createTokenInstance(tokType, image, startOffset, endOffset, startLine, endLine, startColumn, endColumn) {
  return {
    image,
    startOffset,
    endOffset,
    startLine,
    endLine,
    startColumn,
    endColumn,
    tokenTypeIdx: tokType.tokenTypeIdx,
    tokenType: tokType
  };
}
function tokenMatcher(token, tokType) {
  return tokenStructuredMatcher(token, tokType);
}

// node_modules/chevrotain/lib/src/parse/errors_public.js
var defaultParserErrorProvider = {
  buildMismatchTokenMessage({ expected, actual, previous, ruleName }) {
    const hasLabel = hasTokenLabel2(expected);
    const expectedMsg = hasLabel ? `--> ${tokenLabel2(expected)} <--` : `token of type --> ${expected.name} <--`;
    const msg = `Expecting ${expectedMsg} but found --> '${actual.image}' <--`;
    return msg;
  },
  buildNotAllInputParsedMessage({ firstRedundant, ruleName }) {
    return "Redundant input, expecting EOF but found: " + firstRedundant.image;
  },
  buildNoViableAltMessage({ expectedPathsPerAlt, actual, previous, customUserDescription, ruleName }) {
    const errPrefix = "Expecting: ";
    const actualText = actual[0].image;
    const errSuffix = "\nbut found: '" + actualText + "'";
    if (customUserDescription) {
      return errPrefix + customUserDescription + errSuffix;
    } else {
      const allLookAheadPaths = expectedPathsPerAlt.reduce((result, currAltPaths) => result.concat(currAltPaths), []);
      const nextValidTokenSequences = allLookAheadPaths.map((currPath) => `[${currPath.map((currTokenType) => tokenLabel2(currTokenType)).join(", ")}]`);
      const nextValidSequenceItems = nextValidTokenSequences.map((itemMsg, idx) => `  ${idx + 1}. ${itemMsg}`);
      const calculatedDescription = `one of these possible Token sequences:
${nextValidSequenceItems.join("\n")}`;
      return errPrefix + calculatedDescription + errSuffix;
    }
  },
  buildEarlyExitMessage({ expectedIterationPaths, actual, customUserDescription, ruleName }) {
    const errPrefix = "Expecting: ";
    const actualText = actual[0].image;
    const errSuffix = "\nbut found: '" + actualText + "'";
    if (customUserDescription) {
      return errPrefix + customUserDescription + errSuffix;
    } else {
      const nextValidTokenSequences = expectedIterationPaths.map((currPath) => `[${currPath.map((currTokenType) => tokenLabel2(currTokenType)).join(",")}]`);
      const calculatedDescription = `expecting at least one iteration which starts with one of these possible Token sequences::
  <${nextValidTokenSequences.join(" ,")}>`;
      return errPrefix + calculatedDescription + errSuffix;
    }
  }
};
Object.freeze(defaultParserErrorProvider);
var defaultGrammarResolverErrorProvider = {
  buildRuleNotFoundError(topLevelRule, undefinedRule) {
    const msg = "Invalid grammar, reference to a rule which is not defined: ->" + undefinedRule.nonTerminalName + "<-\ninside top level rule: ->" + topLevelRule.name + "<-";
    return msg;
  }
};
var defaultGrammarValidatorErrorProvider = {
  buildDuplicateFoundError(topLevelRule, duplicateProds) {
    function getExtraProductionArgument2(prod) {
      if (prod instanceof Terminal) {
        return prod.terminalType.name;
      } else if (prod instanceof NonTerminal) {
        return prod.nonTerminalName;
      } else {
        return "";
      }
    }
    const topLevelName = topLevelRule.name;
    const duplicateProd = duplicateProds[0];
    const index = duplicateProd.idx;
    const dslName = getProductionDslName(duplicateProd);
    const extraArgument = getExtraProductionArgument2(duplicateProd);
    const hasExplicitIndex = index > 0;
    let msg = `->${dslName}${hasExplicitIndex ? index : ""}<- ${extraArgument ? `with argument: ->${extraArgument}<-` : ""}
                  appears more than once (${duplicateProds.length} times) in the top level rule: ->${topLevelName}<-.                  
                  For further details see: https://chevrotain.io/docs/FAQ.html#NUMERICAL_SUFFIXES 
                  `;
    msg = msg.replace(/[ \t]+/g, " ");
    msg = msg.replace(/\s\s+/g, "\n");
    return msg;
  },
  buildNamespaceConflictError(rule) {
    const errMsg = `Namespace conflict found in grammar.
The grammar has both a Terminal(Token) and a Non-Terminal(Rule) named: <${rule.name}>.
To resolve this make sure each Terminal and Non-Terminal names are unique
This is easy to accomplish by using the convention that Terminal names start with an uppercase letter
and Non-Terminal names start with a lower case letter.`;
    return errMsg;
  },
  buildAlternationPrefixAmbiguityError(options) {
    const pathMsg = options.prefixPath.map((currTok) => tokenLabel2(currTok)).join(", ");
    const occurrence = options.alternation.idx === 0 ? "" : options.alternation.idx;
    const errMsg = `Ambiguous alternatives: <${options.ambiguityIndices.join(" ,")}> due to common lookahead prefix
in <OR${occurrence}> inside <${options.topLevelRule.name}> Rule,
<${pathMsg}> may appears as a prefix path in all these alternatives.
See: https://chevrotain.io/docs/guide/resolving_grammar_errors.html#COMMON_PREFIX
For Further details.`;
    return errMsg;
  },
  buildAlternationAmbiguityError(options) {
    const occurrence = options.alternation.idx === 0 ? "" : options.alternation.idx;
    const isEmptyPath = options.prefixPath.length === 0;
    let currMessage = `Ambiguous Alternatives Detected: <${options.ambiguityIndices.join(" ,")}> in <OR${occurrence}> inside <${options.topLevelRule.name}> Rule,
`;
    if (isEmptyPath) {
      currMessage += `These alternatives are all empty (match no tokens), making them indistinguishable.
Only the last alternative may be empty.
`;
    } else {
      const pathMsg = options.prefixPath.map((currtok) => tokenLabel2(currtok)).join(", ");
      currMessage += `<${pathMsg}> may appears as a prefix path in all these alternatives.
`;
    }
    currMessage += `See: https://chevrotain.io/docs/guide/resolving_grammar_errors.html#AMBIGUOUS_ALTERNATIVES
For Further details.`;
    return currMessage;
  },
  buildEmptyRepetitionError(options) {
    let dslName = getProductionDslName(options.repetition);
    if (options.repetition.idx !== 0) {
      dslName += options.repetition.idx;
    }
    const errMsg = `The repetition <${dslName}> within Rule <${options.topLevelRule.name}> can never consume any tokens.
This could lead to an infinite loop.`;
    return errMsg;
  },
  // TODO: remove - `errors_public` from nyc.config.js exclude
  //       once this method is fully removed from this file
  buildTokenNameError(options) {
    return "deprecated";
  },
  buildEmptyAlternationError(options) {
    const errMsg = `Ambiguous empty alternative: <${options.emptyChoiceIdx + 1}> in <OR${options.alternation.idx}> inside <${options.topLevelRule.name}> Rule.
Only the last alternative may be an empty alternative.`;
    return errMsg;
  },
  buildTooManyAlternativesError(options) {
    const errMsg = `An Alternation cannot have more than 256 alternatives:
<OR${options.alternation.idx}> inside <${options.topLevelRule.name}> Rule.
 has ${options.alternation.definition.length + 1} alternatives.`;
    return errMsg;
  },
  buildLeftRecursionError(options) {
    const ruleName = options.topLevelRule.name;
    const pathNames = options.leftRecursionPath.map((currRule) => currRule.name);
    const leftRecursivePath = `${ruleName} --> ${pathNames.concat([ruleName]).join(" --> ")}`;
    const errMsg = `Left Recursion found in grammar.
rule: <${ruleName}> can be invoked from itself (directly or indirectly)
without consuming any Tokens. The grammar path that causes this is: 
 ${leftRecursivePath}
 To fix this refactor your grammar to remove the left recursion.
see: https://en.wikipedia.org/wiki/LL_parser#Left_factoring.`;
    return errMsg;
  },
  // TODO: remove - `errors_public` from nyc.config.js exclude
  //       once this method is fully removed from this file
  buildInvalidRuleNameError(options) {
    return "deprecated";
  },
  buildDuplicateRuleNameError(options) {
    let ruleName;
    if (options.topLevelRule instanceof Rule) {
      ruleName = options.topLevelRule.name;
    } else {
      ruleName = options.topLevelRule;
    }
    const errMsg = `Duplicate definition, rule: ->${ruleName}<- is already defined in the grammar: ->${options.grammarName}<-`;
    return errMsg;
  }
};

// node_modules/chevrotain/lib/src/parse/grammar/resolver.js
function resolveGrammar(topLevels, errMsgProvider) {
  const refResolver = new GastRefResolverVisitor(topLevels, errMsgProvider);
  refResolver.resolveRefs();
  return refResolver.errors;
}
var GastRefResolverVisitor = class extends GAstVisitor {
  constructor(nameToTopRule, errMsgProvider) {
    super();
    this.nameToTopRule = nameToTopRule;
    this.errMsgProvider = errMsgProvider;
    this.errors = [];
  }
  resolveRefs() {
    Object.values(this.nameToTopRule).forEach((prod) => {
      this.currTopLevel = prod;
      prod.accept(this);
    });
  }
  visitNonTerminal(node) {
    const ref = this.nameToTopRule[node.nonTerminalName];
    if (!ref) {
      const msg = this.errMsgProvider.buildRuleNotFoundError(this.currTopLevel, node);
      this.errors.push({
        message: msg,
        type: ParserDefinitionErrorType.UNRESOLVED_SUBRULE_REF,
        ruleName: this.currTopLevel.name,
        unresolvedRefName: node.nonTerminalName
      });
    } else {
      node.referencedRule = ref;
    }
  }
};

// node_modules/chevrotain/lib/src/parse/grammar/interpreter.js
var AbstractNextPossibleTokensWalker = class extends RestWalker {
  constructor(topProd, path) {
    super();
    this.topProd = topProd;
    this.path = path;
    this.possibleTokTypes = [];
    this.nextProductionName = "";
    this.nextProductionOccurrence = 0;
    this.found = false;
    this.isAtEndOfPath = false;
  }
  startWalking() {
    this.found = false;
    if (this.path.ruleStack[0] !== this.topProd.name) {
      throw Error("The path does not start with the walker's top Rule!");
    }
    this.ruleStack = [...this.path.ruleStack].reverse();
    this.occurrenceStack = [...this.path.occurrenceStack].reverse();
    this.ruleStack.pop();
    this.occurrenceStack.pop();
    this.updateExpectedNext();
    this.walk(this.topProd);
    return this.possibleTokTypes;
  }
  walk(prod, prevRest = []) {
    if (!this.found) {
      super.walk(prod, prevRest);
    }
  }
  walkProdRef(refProd, currRest, prevRest) {
    if (refProd.referencedRule.name === this.nextProductionName && refProd.idx === this.nextProductionOccurrence) {
      const fullRest = currRest.concat(prevRest);
      this.updateExpectedNext();
      this.walk(refProd.referencedRule, fullRest);
    }
  }
  updateExpectedNext() {
    if (this.ruleStack.length === 0) {
      this.nextProductionName = "";
      this.nextProductionOccurrence = 0;
      this.isAtEndOfPath = true;
    } else {
      this.nextProductionName = this.ruleStack.pop();
      this.nextProductionOccurrence = this.occurrenceStack.pop();
    }
  }
};
var NextAfterTokenWalker = class extends AbstractNextPossibleTokensWalker {
  constructor(topProd, path) {
    super(topProd, path);
    this.path = path;
    this.nextTerminalName = "";
    this.nextTerminalOccurrence = 0;
    this.nextTerminalName = this.path.lastTok.name;
    this.nextTerminalOccurrence = this.path.lastTokOccurrence;
  }
  walkTerminal(terminal, currRest, prevRest) {
    if (this.isAtEndOfPath && terminal.terminalType.name === this.nextTerminalName && terminal.idx === this.nextTerminalOccurrence && !this.found) {
      const fullRest = currRest.concat(prevRest);
      const restProd = new Alternative({ definition: fullRest });
      this.possibleTokTypes = first(restProd);
      this.found = true;
    }
  }
};
var AbstractNextTerminalAfterProductionWalker = class extends RestWalker {
  constructor(topRule, occurrence) {
    super();
    this.topRule = topRule;
    this.occurrence = occurrence;
    this.result = {
      token: void 0,
      occurrence: void 0,
      isEndOfRule: void 0
    };
  }
  startWalking() {
    this.walk(this.topRule);
    return this.result;
  }
};
var NextTerminalAfterManyWalker = class extends AbstractNextTerminalAfterProductionWalker {
  walkMany(manyProd, currRest, prevRest) {
    if (manyProd.idx === this.occurrence) {
      const firstAfterMany = currRest.concat(prevRest)[0];
      this.result.isEndOfRule = firstAfterMany === void 0;
      if (firstAfterMany instanceof Terminal) {
        this.result.token = firstAfterMany.terminalType;
        this.result.occurrence = firstAfterMany.idx;
      }
    } else {
      super.walkMany(manyProd, currRest, prevRest);
    }
  }
};
var NextTerminalAfterManySepWalker = class extends AbstractNextTerminalAfterProductionWalker {
  walkManySep(manySepProd, currRest, prevRest) {
    if (manySepProd.idx === this.occurrence) {
      const firstAfterManySep = currRest.concat(prevRest)[0];
      this.result.isEndOfRule = firstAfterManySep === void 0;
      if (firstAfterManySep instanceof Terminal) {
        this.result.token = firstAfterManySep.terminalType;
        this.result.occurrence = firstAfterManySep.idx;
      }
    } else {
      super.walkManySep(manySepProd, currRest, prevRest);
    }
  }
};
var NextTerminalAfterAtLeastOneWalker = class extends AbstractNextTerminalAfterProductionWalker {
  walkAtLeastOne(atLeastOneProd, currRest, prevRest) {
    if (atLeastOneProd.idx === this.occurrence) {
      const firstAfterAtLeastOne = currRest.concat(prevRest)[0];
      this.result.isEndOfRule = firstAfterAtLeastOne === void 0;
      if (firstAfterAtLeastOne instanceof Terminal) {
        this.result.token = firstAfterAtLeastOne.terminalType;
        this.result.occurrence = firstAfterAtLeastOne.idx;
      }
    } else {
      super.walkAtLeastOne(atLeastOneProd, currRest, prevRest);
    }
  }
};
var NextTerminalAfterAtLeastOneSepWalker = class extends AbstractNextTerminalAfterProductionWalker {
  walkAtLeastOneSep(atleastOneSepProd, currRest, prevRest) {
    if (atleastOneSepProd.idx === this.occurrence) {
      const firstAfterfirstAfterAtLeastOneSep = currRest.concat(prevRest)[0];
      this.result.isEndOfRule = firstAfterfirstAfterAtLeastOneSep === void 0;
      if (firstAfterfirstAfterAtLeastOneSep instanceof Terminal) {
        this.result.token = firstAfterfirstAfterAtLeastOneSep.terminalType;
        this.result.occurrence = firstAfterfirstAfterAtLeastOneSep.idx;
      }
    } else {
      super.walkAtLeastOneSep(atleastOneSepProd, currRest, prevRest);
    }
  }
};
function possiblePathsFrom(targetDef, maxLength, currPath = []) {
  currPath = [...currPath];
  let result = [];
  let i = 0;
  function remainingPathWith(nextDef) {
    return nextDef.concat(targetDef.slice(i + 1));
  }
  function getAlternativesForProd(definition) {
    const alternatives = possiblePathsFrom(remainingPathWith(definition), maxLength, currPath);
    return result.concat(alternatives);
  }
  while (currPath.length < maxLength && i < targetDef.length) {
    const prod = targetDef[i];
    if (prod instanceof Alternative) {
      return getAlternativesForProd(prod.definition);
    } else if (prod instanceof NonTerminal) {
      return getAlternativesForProd(prod.definition);
    } else if (prod instanceof Option) {
      result = getAlternativesForProd(prod.definition);
    } else if (prod instanceof RepetitionMandatory) {
      const newDef = prod.definition.concat([
        new Repetition({
          definition: prod.definition
        })
      ]);
      return getAlternativesForProd(newDef);
    } else if (prod instanceof RepetitionMandatoryWithSeparator) {
      const newDef = [
        new Alternative({ definition: prod.definition }),
        new Repetition({
          definition: [new Terminal({ terminalType: prod.separator })].concat(prod.definition)
        })
      ];
      return getAlternativesForProd(newDef);
    } else if (prod instanceof RepetitionWithSeparator) {
      const newDef = prod.definition.concat([
        new Repetition({
          definition: [new Terminal({ terminalType: prod.separator })].concat(prod.definition)
        })
      ]);
      result = getAlternativesForProd(newDef);
    } else if (prod instanceof Repetition) {
      const newDef = prod.definition.concat([
        new Repetition({
          definition: prod.definition
        })
      ]);
      result = getAlternativesForProd(newDef);
    } else if (prod instanceof Alternation) {
      prod.definition.forEach((currAlt) => {
        if (currAlt.definition.length !== 0) {
          result = getAlternativesForProd(currAlt.definition);
        }
      });
      return result;
    } else if (prod instanceof Terminal) {
      currPath.push(prod.terminalType);
    } else {
      throw Error("non exhaustive match");
    }
    i++;
  }
  result.push({
    partialPath: currPath,
    suffixDef: targetDef.slice(i)
  });
  return result;
}
function nextPossibleTokensAfter(initialDef, tokenVector, tokMatcher, maxLookAhead) {
  const EXIT_NON_TERMINAL = "EXIT_NONE_TERMINAL";
  const EXIT_NON_TERMINAL_ARR = [EXIT_NON_TERMINAL];
  const EXIT_ALTERNATIVE = "EXIT_ALTERNATIVE";
  let foundCompletePath = false;
  const tokenVectorLength = tokenVector.length;
  const minimalAlternativesIndex = tokenVectorLength - maxLookAhead - 1;
  const result = [];
  const possiblePaths = [];
  possiblePaths.push({
    idx: -1,
    def: initialDef,
    ruleStack: [],
    occurrenceStack: []
  });
  while (possiblePaths.length !== 0) {
    const currPath = possiblePaths.pop();
    if (currPath === EXIT_ALTERNATIVE) {
      if (foundCompletePath && possiblePaths.at(-1).idx <= minimalAlternativesIndex) {
        possiblePaths.pop();
      }
      continue;
    }
    const currDef = currPath.def;
    const currIdx = currPath.idx;
    const currRuleStack = currPath.ruleStack;
    const currOccurrenceStack = currPath.occurrenceStack;
    if (currDef.length === 0) {
      continue;
    }
    const prod = currDef[0];
    if (prod === EXIT_NON_TERMINAL) {
      const nextPath = {
        idx: currIdx,
        def: currDef.slice(1),
        ruleStack: currRuleStack.slice(0, -1),
        occurrenceStack: currOccurrenceStack.slice(0, -1)
      };
      possiblePaths.push(nextPath);
    } else if (prod instanceof Terminal) {
      if (currIdx < tokenVectorLength - 1) {
        const nextIdx = currIdx + 1;
        const actualToken = tokenVector[nextIdx];
        if (tokMatcher(actualToken, prod.terminalType)) {
          const nextPath = {
            idx: nextIdx,
            def: currDef.slice(1),
            ruleStack: currRuleStack,
            occurrenceStack: currOccurrenceStack
          };
          possiblePaths.push(nextPath);
        }
      } else if (currIdx === tokenVectorLength - 1) {
        result.push({
          nextTokenType: prod.terminalType,
          nextTokenOccurrence: prod.idx,
          ruleStack: currRuleStack,
          occurrenceStack: currOccurrenceStack
        });
        foundCompletePath = true;
      } else {
        throw Error("non exhaustive match");
      }
    } else if (prod instanceof NonTerminal) {
      const newRuleStack = [...currRuleStack];
      newRuleStack.push(prod.nonTerminalName);
      const newOccurrenceStack = [...currOccurrenceStack];
      newOccurrenceStack.push(prod.idx);
      const nextPath = {
        idx: currIdx,
        def: prod.definition.concat(EXIT_NON_TERMINAL_ARR, currDef.slice(1)),
        ruleStack: newRuleStack,
        occurrenceStack: newOccurrenceStack
      };
      possiblePaths.push(nextPath);
    } else if (prod instanceof Option) {
      const nextPathWithout = {
        idx: currIdx,
        def: currDef.slice(1),
        ruleStack: currRuleStack,
        occurrenceStack: currOccurrenceStack
      };
      possiblePaths.push(nextPathWithout);
      possiblePaths.push(EXIT_ALTERNATIVE);
      const nextPathWith = {
        idx: currIdx,
        def: prod.definition.concat(currDef.slice(1)),
        ruleStack: currRuleStack,
        occurrenceStack: currOccurrenceStack
      };
      possiblePaths.push(nextPathWith);
    } else if (prod instanceof RepetitionMandatory) {
      const secondIteration = new Repetition({
        definition: prod.definition,
        idx: prod.idx
      });
      const nextDef = prod.definition.concat([secondIteration], currDef.slice(1));
      const nextPath = {
        idx: currIdx,
        def: nextDef,
        ruleStack: currRuleStack,
        occurrenceStack: currOccurrenceStack
      };
      possiblePaths.push(nextPath);
    } else if (prod instanceof RepetitionMandatoryWithSeparator) {
      const separatorGast = new Terminal({
        terminalType: prod.separator
      });
      const secondIteration = new Repetition({
        definition: [separatorGast].concat(prod.definition),
        idx: prod.idx
      });
      const nextDef = prod.definition.concat([secondIteration], currDef.slice(1));
      const nextPath = {
        idx: currIdx,
        def: nextDef,
        ruleStack: currRuleStack,
        occurrenceStack: currOccurrenceStack
      };
      possiblePaths.push(nextPath);
    } else if (prod instanceof RepetitionWithSeparator) {
      const nextPathWithout = {
        idx: currIdx,
        def: currDef.slice(1),
        ruleStack: currRuleStack,
        occurrenceStack: currOccurrenceStack
      };
      possiblePaths.push(nextPathWithout);
      possiblePaths.push(EXIT_ALTERNATIVE);
      const separatorGast = new Terminal({
        terminalType: prod.separator
      });
      const nthRepetition = new Repetition({
        definition: [separatorGast].concat(prod.definition),
        idx: prod.idx
      });
      const nextDef = prod.definition.concat([nthRepetition], currDef.slice(1));
      const nextPathWith = {
        idx: currIdx,
        def: nextDef,
        ruleStack: currRuleStack,
        occurrenceStack: currOccurrenceStack
      };
      possiblePaths.push(nextPathWith);
    } else if (prod instanceof Repetition) {
      const nextPathWithout = {
        idx: currIdx,
        def: currDef.slice(1),
        ruleStack: currRuleStack,
        occurrenceStack: currOccurrenceStack
      };
      possiblePaths.push(nextPathWithout);
      possiblePaths.push(EXIT_ALTERNATIVE);
      const nthRepetition = new Repetition({
        definition: prod.definition,
        idx: prod.idx
      });
      const nextDef = prod.definition.concat([nthRepetition], currDef.slice(1));
      const nextPathWith = {
        idx: currIdx,
        def: nextDef,
        ruleStack: currRuleStack,
        occurrenceStack: currOccurrenceStack
      };
      possiblePaths.push(nextPathWith);
    } else if (prod instanceof Alternation) {
      for (let i = prod.definition.length - 1; i >= 0; i--) {
        const currAlt = prod.definition[i];
        const currAltPath = {
          idx: currIdx,
          def: currAlt.definition.concat(currDef.slice(1)),
          ruleStack: currRuleStack,
          occurrenceStack: currOccurrenceStack
        };
        possiblePaths.push(currAltPath);
        possiblePaths.push(EXIT_ALTERNATIVE);
      }
    } else if (prod instanceof Alternative) {
      possiblePaths.push({
        idx: currIdx,
        def: prod.definition.concat(currDef.slice(1)),
        ruleStack: currRuleStack,
        occurrenceStack: currOccurrenceStack
      });
    } else if (prod instanceof Rule) {
      possiblePaths.push(expandTopLevelRule(prod, currIdx, currRuleStack, currOccurrenceStack));
    } else {
      throw Error("non exhaustive match");
    }
  }
  return result;
}
function expandTopLevelRule(topRule, currIdx, currRuleStack, currOccurrenceStack) {
  const newRuleStack = [...currRuleStack];
  newRuleStack.push(topRule.name);
  const newCurrOccurrenceStack = [...currOccurrenceStack];
  newCurrOccurrenceStack.push(1);
  return {
    idx: currIdx,
    def: topRule.definition,
    ruleStack: newRuleStack,
    occurrenceStack: newCurrOccurrenceStack
  };
}

// node_modules/chevrotain/lib/src/parse/grammar/lookahead.js
var PROD_TYPE;
(function(PROD_TYPE2) {
  PROD_TYPE2[PROD_TYPE2["OPTION"] = 0] = "OPTION";
  PROD_TYPE2[PROD_TYPE2["REPETITION"] = 1] = "REPETITION";
  PROD_TYPE2[PROD_TYPE2["REPETITION_MANDATORY"] = 2] = "REPETITION_MANDATORY";
  PROD_TYPE2[PROD_TYPE2["REPETITION_MANDATORY_WITH_SEPARATOR"] = 3] = "REPETITION_MANDATORY_WITH_SEPARATOR";
  PROD_TYPE2[PROD_TYPE2["REPETITION_WITH_SEPARATOR"] = 4] = "REPETITION_WITH_SEPARATOR";
  PROD_TYPE2[PROD_TYPE2["ALTERNATION"] = 5] = "ALTERNATION";
})(PROD_TYPE || (PROD_TYPE = {}));
function getProdType(prod) {
  if (prod instanceof Option || prod === "Option") {
    return PROD_TYPE.OPTION;
  } else if (prod instanceof Repetition || prod === "Repetition") {
    return PROD_TYPE.REPETITION;
  } else if (prod instanceof RepetitionMandatory || prod === "RepetitionMandatory") {
    return PROD_TYPE.REPETITION_MANDATORY;
  } else if (prod instanceof RepetitionMandatoryWithSeparator || prod === "RepetitionMandatoryWithSeparator") {
    return PROD_TYPE.REPETITION_MANDATORY_WITH_SEPARATOR;
  } else if (prod instanceof RepetitionWithSeparator || prod === "RepetitionWithSeparator") {
    return PROD_TYPE.REPETITION_WITH_SEPARATOR;
  } else if (prod instanceof Alternation || prod === "Alternation") {
    return PROD_TYPE.ALTERNATION;
  } else {
    throw Error("non exhaustive match");
  }
}
function buildLookaheadFuncForOr(occurrence, ruleGrammar, maxLookahead, hasPredicates, dynamicTokensEnabled, laFuncBuilder) {
  const lookAheadPaths = getLookaheadPathsForOr(occurrence, ruleGrammar, maxLookahead);
  const tokenMatcher2 = areTokenCategoriesNotUsed(lookAheadPaths) ? tokenStructuredMatcherNoCategories : tokenStructuredMatcher;
  return laFuncBuilder(lookAheadPaths, hasPredicates, tokenMatcher2, dynamicTokensEnabled);
}
function buildLookaheadFuncForOptionalProd(occurrence, ruleGrammar, k, dynamicTokensEnabled, prodType, lookaheadBuilder) {
  const lookAheadPaths = getLookaheadPathsForOptionalProd(occurrence, ruleGrammar, prodType, k);
  const tokenMatcher2 = areTokenCategoriesNotUsed(lookAheadPaths) ? tokenStructuredMatcherNoCategories : tokenStructuredMatcher;
  return lookaheadBuilder(lookAheadPaths[0], tokenMatcher2, dynamicTokensEnabled);
}
function buildAlternativesLookAheadFunc(alts, hasPredicates, tokenMatcher2, dynamicTokensEnabled) {
  const numOfAlts = alts.length;
  const areAllOneTokenLookahead = alts.every((currAlt) => {
    return currAlt.every((currPath) => {
      return currPath.length === 1;
    });
  });
  if (hasPredicates) {
    return function(orAlts) {
      const predicates = orAlts.map((currAlt) => currAlt.GATE);
      for (let t = 0; t < numOfAlts; t++) {
        const currAlt = alts[t];
        const currNumOfPaths = currAlt.length;
        const currPredicate = predicates[t];
        if (currPredicate !== void 0 && currPredicate.call(this) === false) {
          continue;
        }
        nextPath: for (let j = 0; j < currNumOfPaths; j++) {
          const currPath = currAlt[j];
          const currPathLength = currPath.length;
          for (let i = 0; i < currPathLength; i++) {
            const nextToken = this.LA_FAST(i + 1);
            if (tokenMatcher2(nextToken, currPath[i]) === false) {
              continue nextPath;
            }
          }
          return t;
        }
      }
      return void 0;
    };
  } else if (areAllOneTokenLookahead && !dynamicTokensEnabled) {
    const singleTokenAlts = alts.map((currAlt) => {
      return currAlt.flat();
    });
    const choiceToAlt = singleTokenAlts.reduce((result, currAlt, idx) => {
      currAlt.forEach((currTokType) => {
        if (!(currTokType.tokenTypeIdx in result)) {
          result[currTokType.tokenTypeIdx] = idx;
        }
        currTokType.categoryMatches.forEach((currExtendingType) => {
          if (!Object.hasOwn(result, currExtendingType)) {
            result[currExtendingType] = idx;
          }
        });
      });
      return result;
    }, {});
    return function() {
      const nextToken = this.LA_FAST(1);
      return choiceToAlt[nextToken.tokenTypeIdx];
    };
  } else {
    return function() {
      for (let t = 0; t < numOfAlts; t++) {
        const currAlt = alts[t];
        const currNumOfPaths = currAlt.length;
        nextPath: for (let j = 0; j < currNumOfPaths; j++) {
          const currPath = currAlt[j];
          const currPathLength = currPath.length;
          for (let i = 0; i < currPathLength; i++) {
            const nextToken = this.LA_FAST(i + 1);
            if (tokenMatcher2(nextToken, currPath[i]) === false) {
              continue nextPath;
            }
          }
          return t;
        }
      }
      return void 0;
    };
  }
}
function buildSingleAlternativeLookaheadFunction(alt, tokenMatcher2, dynamicTokensEnabled) {
  const areAllOneTokenLookahead = alt.every((currPath) => {
    return currPath.length === 1;
  });
  const numOfPaths = alt.length;
  if (areAllOneTokenLookahead && !dynamicTokensEnabled) {
    const singleTokensTypes = alt.flat();
    if (singleTokensTypes.length === 1 && singleTokensTypes[0].categoryMatches.length === 0) {
      const expectedTokenType = singleTokensTypes[0];
      const expectedTokenUniqueKey = expectedTokenType.tokenTypeIdx;
      return function() {
        return this.LA_FAST(1).tokenTypeIdx === expectedTokenUniqueKey;
      };
    } else {
      const choiceToAlt = singleTokensTypes.reduce((result, currTokType, idx) => {
        result[currTokType.tokenTypeIdx] = true;
        currTokType.categoryMatches.forEach((currExtendingType) => {
          result[currExtendingType] = true;
        });
        return result;
      }, []);
      return function() {
        const nextToken = this.LA_FAST(1);
        return choiceToAlt[nextToken.tokenTypeIdx] === true;
      };
    }
  } else {
    return function() {
      nextPath: for (let j = 0; j < numOfPaths; j++) {
        const currPath = alt[j];
        const currPathLength = currPath.length;
        for (let i = 0; i < currPathLength; i++) {
          const nextToken = this.LA_FAST(i + 1);
          if (tokenMatcher2(nextToken, currPath[i]) === false) {
            continue nextPath;
          }
        }
        return true;
      }
      return false;
    };
  }
}
var RestDefinitionFinderWalker = class extends RestWalker {
  constructor(topProd, targetOccurrence, targetProdType) {
    super();
    this.topProd = topProd;
    this.targetOccurrence = targetOccurrence;
    this.targetProdType = targetProdType;
  }
  startWalking() {
    this.walk(this.topProd);
    return this.restDef;
  }
  checkIsTarget(node, expectedProdType, currRest, prevRest) {
    if (node.idx === this.targetOccurrence && this.targetProdType === expectedProdType) {
      this.restDef = currRest.concat(prevRest);
      return true;
    }
    return false;
  }
  walkOption(optionProd, currRest, prevRest) {
    if (!this.checkIsTarget(optionProd, PROD_TYPE.OPTION, currRest, prevRest)) {
      super.walkOption(optionProd, currRest, prevRest);
    }
  }
  walkAtLeastOne(atLeastOneProd, currRest, prevRest) {
    if (!this.checkIsTarget(atLeastOneProd, PROD_TYPE.REPETITION_MANDATORY, currRest, prevRest)) {
      super.walkOption(atLeastOneProd, currRest, prevRest);
    }
  }
  walkAtLeastOneSep(atLeastOneSepProd, currRest, prevRest) {
    if (!this.checkIsTarget(atLeastOneSepProd, PROD_TYPE.REPETITION_MANDATORY_WITH_SEPARATOR, currRest, prevRest)) {
      super.walkOption(atLeastOneSepProd, currRest, prevRest);
    }
  }
  walkMany(manyProd, currRest, prevRest) {
    if (!this.checkIsTarget(manyProd, PROD_TYPE.REPETITION, currRest, prevRest)) {
      super.walkOption(manyProd, currRest, prevRest);
    }
  }
  walkManySep(manySepProd, currRest, prevRest) {
    if (!this.checkIsTarget(manySepProd, PROD_TYPE.REPETITION_WITH_SEPARATOR, currRest, prevRest)) {
      super.walkOption(manySepProd, currRest, prevRest);
    }
  }
};
var InsideDefinitionFinderVisitor = class extends GAstVisitor {
  constructor(targetOccurrence, targetProdType, targetRef) {
    super();
    this.targetOccurrence = targetOccurrence;
    this.targetProdType = targetProdType;
    this.targetRef = targetRef;
    this.result = [];
  }
  checkIsTarget(node, expectedProdName) {
    if (node.idx === this.targetOccurrence && this.targetProdType === expectedProdName && (this.targetRef === void 0 || node === this.targetRef)) {
      this.result = node.definition;
    }
  }
  visitOption(node) {
    this.checkIsTarget(node, PROD_TYPE.OPTION);
  }
  visitRepetition(node) {
    this.checkIsTarget(node, PROD_TYPE.REPETITION);
  }
  visitRepetitionMandatory(node) {
    this.checkIsTarget(node, PROD_TYPE.REPETITION_MANDATORY);
  }
  visitRepetitionMandatoryWithSeparator(node) {
    this.checkIsTarget(node, PROD_TYPE.REPETITION_MANDATORY_WITH_SEPARATOR);
  }
  visitRepetitionWithSeparator(node) {
    this.checkIsTarget(node, PROD_TYPE.REPETITION_WITH_SEPARATOR);
  }
  visitAlternation(node) {
    this.checkIsTarget(node, PROD_TYPE.ALTERNATION);
  }
};
function initializeArrayOfArrays(size) {
  const result = new Array(size);
  for (let i = 0; i < size; i++) {
    result[i] = [];
  }
  return result;
}
function pathToHashKeys(path) {
  let keys = [""];
  for (let i = 0; i < path.length; i++) {
    const tokType = path[i];
    const longerKeys = [];
    for (let j = 0; j < keys.length; j++) {
      const currShorterKey = keys[j];
      longerKeys.push(currShorterKey + "_" + tokType.tokenTypeIdx);
      for (let t = 0; t < tokType.categoryMatches.length; t++) {
        const categoriesKeySuffix = "_" + tokType.categoryMatches[t];
        longerKeys.push(currShorterKey + categoriesKeySuffix);
      }
    }
    keys = longerKeys;
  }
  return keys;
}
function isUniquePrefixHash(altKnownPathsKeys, searchPathKeys, idx) {
  for (let currAltIdx = 0; currAltIdx < altKnownPathsKeys.length; currAltIdx++) {
    if (currAltIdx === idx) {
      continue;
    }
    const otherAltKnownPathsKeys = altKnownPathsKeys[currAltIdx];
    for (let searchIdx = 0; searchIdx < searchPathKeys.length; searchIdx++) {
      const searchKey = searchPathKeys[searchIdx];
      if (otherAltKnownPathsKeys[searchKey] === true) {
        return false;
      }
    }
  }
  return true;
}
function lookAheadSequenceFromAlternatives(altsDefs, k) {
  const partialAlts = altsDefs.map((currAlt) => possiblePathsFrom([currAlt], 1));
  const finalResult = initializeArrayOfArrays(partialAlts.length);
  const altsHashes = partialAlts.map((currAltPaths) => {
    const dict = {};
    currAltPaths.forEach((item) => {
      const keys = pathToHashKeys(item.partialPath);
      keys.forEach((currKey) => {
        dict[currKey] = true;
      });
    });
    return dict;
  });
  let newData = partialAlts;
  for (let pathLength = 1; pathLength <= k; pathLength++) {
    const currDataset = newData;
    newData = initializeArrayOfArrays(currDataset.length);
    for (let altIdx = 0; altIdx < currDataset.length; altIdx++) {
      const currAltPathsAndSuffixes = currDataset[altIdx];
      for (let currPathIdx = 0; currPathIdx < currAltPathsAndSuffixes.length; currPathIdx++) {
        const currPathPrefix = currAltPathsAndSuffixes[currPathIdx].partialPath;
        const suffixDef = currAltPathsAndSuffixes[currPathIdx].suffixDef;
        const prefixKeys = pathToHashKeys(currPathPrefix);
        const isUnique = isUniquePrefixHash(altsHashes, prefixKeys, altIdx);
        if (isUnique || suffixDef.length === 0 || currPathPrefix.length === k) {
          const currAltResult = finalResult[altIdx];
          if (containsPath(currAltResult, currPathPrefix) === false) {
            currAltResult.push(currPathPrefix);
            for (let j = 0; j < prefixKeys.length; j++) {
              const currKey = prefixKeys[j];
              altsHashes[altIdx][currKey] = true;
            }
          }
        } else {
          const newPartialPathsAndSuffixes = possiblePathsFrom(suffixDef, pathLength + 1, currPathPrefix);
          newData[altIdx] = newData[altIdx].concat(newPartialPathsAndSuffixes);
          newPartialPathsAndSuffixes.forEach((item) => {
            const prefixKeys2 = pathToHashKeys(item.partialPath);
            prefixKeys2.forEach((key) => {
              altsHashes[altIdx][key] = true;
            });
          });
        }
      }
    }
  }
  return finalResult;
}
function getLookaheadPathsForOr(occurrence, ruleGrammar, k, orProd) {
  const visitor = new InsideDefinitionFinderVisitor(occurrence, PROD_TYPE.ALTERNATION, orProd);
  ruleGrammar.accept(visitor);
  return lookAheadSequenceFromAlternatives(visitor.result, k);
}
function getLookaheadPathsForOptionalProd(occurrence, ruleGrammar, prodType, k) {
  const insideDefVisitor = new InsideDefinitionFinderVisitor(occurrence, prodType);
  ruleGrammar.accept(insideDefVisitor);
  const insideDef = insideDefVisitor.result;
  const afterDefWalker = new RestDefinitionFinderWalker(ruleGrammar, occurrence, prodType);
  const afterDef = afterDefWalker.startWalking();
  const insideFlat = new Alternative({ definition: insideDef });
  const afterFlat = new Alternative({ definition: afterDef });
  return lookAheadSequenceFromAlternatives([insideFlat, afterFlat], k);
}
function containsPath(alternative, searchPath) {
  compareOtherPath: for (let i = 0; i < alternative.length; i++) {
    const otherPath = alternative[i];
    if (otherPath.length !== searchPath.length) {
      continue;
    }
    for (let j = 0; j < otherPath.length; j++) {
      const searchTok = searchPath[j];
      const otherTok = otherPath[j];
      const matchingTokens = searchTok === otherTok || otherTok.categoryMatchesMap[searchTok.tokenTypeIdx] !== void 0;
      if (matchingTokens === false) {
        continue compareOtherPath;
      }
    }
    return true;
  }
  return false;
}
function isStrictPrefixOfPath(prefix, other) {
  return prefix.length < other.length && prefix.every((tokType, idx) => {
    const otherTokType = other[idx];
    return tokType === otherTokType || otherTokType.categoryMatchesMap[tokType.tokenTypeIdx];
  });
}
function areTokenCategoriesNotUsed(lookAheadPaths) {
  return lookAheadPaths.every((singleAltPaths) => singleAltPaths.every((singlePath) => singlePath.every((token) => token.categoryMatches.length === 0)));
}

// node_modules/chevrotain/lib/src/parse/grammar/checks.js
function validateLookahead(options) {
  const lookaheadValidationErrorMessages = options.lookaheadStrategy.validate({
    rules: options.rules,
    tokenTypes: options.tokenTypes,
    grammarName: options.grammarName
  });
  return lookaheadValidationErrorMessages.map((errorMessage) => Object.assign({ type: ParserDefinitionErrorType.CUSTOM_LOOKAHEAD_VALIDATION }, errorMessage));
}
function validateGrammar(topLevels, tokenTypes, errMsgProvider, grammarName) {
  const duplicateErrors = topLevels.flatMap((currTopLevel) => validateDuplicateProductions(currTopLevel, errMsgProvider));
  const termsNamespaceConflictErrors = checkTerminalAndNoneTerminalsNameSpace(topLevels, tokenTypes, errMsgProvider);
  const tooManyAltsErrors = topLevels.flatMap((curRule) => validateTooManyAlts(curRule, errMsgProvider));
  const duplicateRulesError = topLevels.flatMap((curRule) => validateRuleDoesNotAlreadyExist(curRule, topLevels, grammarName, errMsgProvider));
  return duplicateErrors.concat(termsNamespaceConflictErrors, tooManyAltsErrors, duplicateRulesError);
}
function validateDuplicateProductions(topLevelRule, errMsgProvider) {
  const collectorVisitor2 = new OccurrenceValidationCollector();
  topLevelRule.accept(collectorVisitor2);
  const allRuleProductions = collectorVisitor2.allProductions;
  const productionGroups = Object.groupBy(allRuleProductions, identifyProductionForDuplicates);
  const duplicates = Object.fromEntries(Object.entries(productionGroups).filter(([_k, currGroup]) => currGroup.length > 1));
  const errors = Object.values(duplicates).map((currDuplicates) => {
    const firstProd = currDuplicates[0];
    const msg = errMsgProvider.buildDuplicateFoundError(topLevelRule, currDuplicates);
    const dslName = getProductionDslName(firstProd);
    const defError = {
      message: msg,
      type: ParserDefinitionErrorType.DUPLICATE_PRODUCTIONS,
      ruleName: topLevelRule.name,
      dslName,
      occurrence: firstProd.idx
    };
    const param = getExtraProductionArgument(firstProd);
    if (param) {
      defError.parameter = param;
    }
    return defError;
  });
  return errors;
}
function identifyProductionForDuplicates(prod) {
  return `${getProductionDslName(prod)}_#_${prod.idx}_#_${getExtraProductionArgument(prod)}`;
}
function getExtraProductionArgument(prod) {
  if (prod instanceof Terminal) {
    return prod.terminalType.name;
  } else if (prod instanceof NonTerminal) {
    return prod.nonTerminalName;
  } else {
    return "";
  }
}
var OccurrenceValidationCollector = class extends GAstVisitor {
  constructor() {
    super(...arguments);
    this.allProductions = [];
  }
  visitNonTerminal(subrule) {
    this.allProductions.push(subrule);
  }
  visitOption(option) {
    this.allProductions.push(option);
  }
  visitRepetitionWithSeparator(manySep) {
    this.allProductions.push(manySep);
  }
  visitRepetitionMandatory(atLeastOne) {
    this.allProductions.push(atLeastOne);
  }
  visitRepetitionMandatoryWithSeparator(atLeastOneSep) {
    this.allProductions.push(atLeastOneSep);
  }
  visitRepetition(many) {
    this.allProductions.push(many);
  }
  visitAlternation(or) {
    this.allProductions.push(or);
  }
  visitTerminal(terminal) {
    this.allProductions.push(terminal);
  }
};
function validateRuleDoesNotAlreadyExist(rule, allRules, className, errMsgProvider) {
  const errors = [];
  const occurrences = allRules.reduce((result, curRule) => {
    if (curRule.name === rule.name) {
      return result + 1;
    }
    return result;
  }, 0);
  if (occurrences > 1) {
    const errMsg = errMsgProvider.buildDuplicateRuleNameError({
      topLevelRule: rule,
      grammarName: className
    });
    errors.push({
      message: errMsg,
      type: ParserDefinitionErrorType.DUPLICATE_RULE_NAME,
      ruleName: rule.name
    });
  }
  return errors;
}
function validateRuleIsOverridden(ruleName, definedRulesNames, className) {
  const errors = [];
  let errMsg;
  if (!definedRulesNames.includes(ruleName)) {
    errMsg = `Invalid rule override, rule: ->${ruleName}<- cannot be overridden in the grammar: ->${className}<-as it is not defined in any of the super grammars `;
    errors.push({
      message: errMsg,
      type: ParserDefinitionErrorType.INVALID_RULE_OVERRIDE,
      ruleName
    });
  }
  return errors;
}
function validateNoLeftRecursion(topRule, currRule, errMsgProvider, path = []) {
  const errors = [];
  const nextNonTerminals = getFirstNoneTerminal(currRule.definition);
  if (nextNonTerminals.length === 0) {
    return [];
  } else {
    const ruleName = topRule.name;
    const foundLeftRecursion = nextNonTerminals.includes(topRule);
    if (foundLeftRecursion) {
      errors.push({
        message: errMsgProvider.buildLeftRecursionError({
          topLevelRule: topRule,
          leftRecursionPath: path
        }),
        type: ParserDefinitionErrorType.LEFT_RECURSION,
        ruleName
      });
    }
    const excluded = path.concat([topRule]);
    const validNextSteps = nextNonTerminals.filter((x) => !excluded.includes(x));
    const errorsFromNextSteps = validNextSteps.flatMap((currRefRule) => {
      const newPath = [...path];
      newPath.push(currRefRule);
      return validateNoLeftRecursion(topRule, currRefRule, errMsgProvider, newPath);
    });
    return errors.concat(errorsFromNextSteps);
  }
}
function getFirstNoneTerminal(definition) {
  let result = [];
  if (definition.length === 0) {
    return result;
  }
  const firstProd = definition[0];
  if (firstProd instanceof NonTerminal) {
    result.push(firstProd.referencedRule);
  } else if (firstProd instanceof Alternative || firstProd instanceof Option || firstProd instanceof RepetitionMandatory || firstProd instanceof RepetitionMandatoryWithSeparator || firstProd instanceof RepetitionWithSeparator || firstProd instanceof Repetition) {
    result = result.concat(getFirstNoneTerminal(firstProd.definition));
  } else if (firstProd instanceof Alternation) {
    result = firstProd.definition.map((currSubDef) => getFirstNoneTerminal(currSubDef.definition)).flat();
  } else if (firstProd instanceof Terminal) {
  } else {
    throw Error("non exhaustive match");
  }
  const isFirstOptional = isOptionalProd(firstProd);
  const hasMore = definition.length > 1;
  if (isFirstOptional && hasMore) {
    const rest = definition.slice(1);
    return result.concat(getFirstNoneTerminal(rest));
  } else {
    return result;
  }
}
var OrCollector = class extends GAstVisitor {
  constructor() {
    super(...arguments);
    this.alternations = [];
  }
  visitAlternation(node) {
    this.alternations.push(node);
  }
};
function validateEmptyOrAlternative(topLevelRule, errMsgProvider) {
  const orCollector = new OrCollector();
  topLevelRule.accept(orCollector);
  const ors = orCollector.alternations;
  const errors = ors.flatMap((currOr) => {
    const exceptLast = currOr.definition.slice(0, -1);
    return exceptLast.flatMap((currAlternative, currAltIdx) => {
      const possibleFirstInAlt = nextPossibleTokensAfter([currAlternative], [], tokenStructuredMatcher, 1);
      if (possibleFirstInAlt.length === 0) {
        return [
          {
            message: errMsgProvider.buildEmptyAlternationError({
              topLevelRule,
              alternation: currOr,
              emptyChoiceIdx: currAltIdx
            }),
            type: ParserDefinitionErrorType.NONE_LAST_EMPTY_ALT,
            ruleName: topLevelRule.name,
            occurrence: currOr.idx,
            alternative: currAltIdx + 1
          }
        ];
      } else {
        return [];
      }
    });
  });
  return errors;
}
function validateAmbiguousAlternationAlternatives(topLevelRule, globalMaxLookahead, errMsgProvider) {
  const orCollector = new OrCollector();
  topLevelRule.accept(orCollector);
  let ors = orCollector.alternations;
  ors = ors.filter((currOr) => currOr.ignoreAmbiguities !== true);
  const errors = ors.flatMap((currOr) => {
    const currOccurrence = currOr.idx;
    const actualMaxLookahead = currOr.maxLookahead || globalMaxLookahead;
    const alternatives = getLookaheadPathsForOr(currOccurrence, topLevelRule, actualMaxLookahead, currOr);
    const altsAmbiguityErrors = checkAlternativesAmbiguities(alternatives, currOr, topLevelRule, errMsgProvider);
    const altsPrefixAmbiguityErrors = checkPrefixAlternativesAmbiguities(alternatives, currOr, topLevelRule, errMsgProvider);
    return altsAmbiguityErrors.concat(altsPrefixAmbiguityErrors);
  });
  return errors;
}
var RepetitionCollector = class extends GAstVisitor {
  constructor() {
    super(...arguments);
    this.allProductions = [];
  }
  visitRepetitionWithSeparator(manySep) {
    this.allProductions.push(manySep);
  }
  visitRepetitionMandatory(atLeastOne) {
    this.allProductions.push(atLeastOne);
  }
  visitRepetitionMandatoryWithSeparator(atLeastOneSep) {
    this.allProductions.push(atLeastOneSep);
  }
  visitRepetition(many) {
    this.allProductions.push(many);
  }
};
function validateTooManyAlts(topLevelRule, errMsgProvider) {
  const orCollector = new OrCollector();
  topLevelRule.accept(orCollector);
  const ors = orCollector.alternations;
  const errors = ors.flatMap((currOr) => {
    if (currOr.definition.length > 255) {
      return [
        {
          message: errMsgProvider.buildTooManyAlternativesError({
            topLevelRule,
            alternation: currOr
          }),
          type: ParserDefinitionErrorType.TOO_MANY_ALTS,
          ruleName: topLevelRule.name,
          occurrence: currOr.idx
        }
      ];
    } else {
      return [];
    }
  });
  return errors;
}
function validateSomeNonEmptyLookaheadPath(topLevelRules, maxLookahead, errMsgProvider) {
  const errors = [];
  topLevelRules.forEach((currTopRule) => {
    const collectorVisitor2 = new RepetitionCollector();
    currTopRule.accept(collectorVisitor2);
    const allRuleProductions = collectorVisitor2.allProductions;
    allRuleProductions.forEach((currProd) => {
      const prodType = getProdType(currProd);
      const actualMaxLookahead = currProd.maxLookahead || maxLookahead;
      const currOccurrence = currProd.idx;
      const paths = getLookaheadPathsForOptionalProd(currOccurrence, currTopRule, prodType, actualMaxLookahead);
      const pathsInsideProduction = paths[0];
      if (pathsInsideProduction.flat().length === 0) {
        const errMsg = errMsgProvider.buildEmptyRepetitionError({
          topLevelRule: currTopRule,
          repetition: currProd
        });
        errors.push({
          message: errMsg,
          type: ParserDefinitionErrorType.NO_NON_EMPTY_LOOKAHEAD,
          ruleName: currTopRule.name
        });
      }
    });
  });
  return errors;
}
function checkAlternativesAmbiguities(alternatives, alternation, rule, errMsgProvider) {
  const foundAmbiguousPaths = [];
  const identicalAmbiguities = alternatives.reduce((result, currAlt, currAltIdx) => {
    if (alternation.definition[currAltIdx].ignoreAmbiguities === true) {
      return result;
    }
    currAlt.forEach((currPath) => {
      const altsCurrPathAppearsIn = [currAltIdx];
      alternatives.forEach((currOtherAlt, currOtherAltIdx) => {
        if (currAltIdx !== currOtherAltIdx && containsPath(currOtherAlt, currPath) && // ignore (skip) ambiguities with this "other" alternative
        alternation.definition[currOtherAltIdx].ignoreAmbiguities !== true) {
          altsCurrPathAppearsIn.push(currOtherAltIdx);
        }
      });
      if (altsCurrPathAppearsIn.length > 1 && !containsPath(foundAmbiguousPaths, currPath)) {
        foundAmbiguousPaths.push(currPath);
        result.push({
          alts: altsCurrPathAppearsIn,
          path: currPath
        });
      }
    });
    return result;
  }, []);
  const currErrors = identicalAmbiguities.map((currAmbDescriptor) => {
    const ambgIndices = currAmbDescriptor.alts.map((currAltIdx) => currAltIdx + 1);
    const currMessage = errMsgProvider.buildAlternationAmbiguityError({
      topLevelRule: rule,
      alternation,
      ambiguityIndices: ambgIndices,
      prefixPath: currAmbDescriptor.path
    });
    return {
      message: currMessage,
      type: ParserDefinitionErrorType.AMBIGUOUS_ALTS,
      ruleName: rule.name,
      occurrence: alternation.idx,
      alternatives: currAmbDescriptor.alts
    };
  });
  return currErrors;
}
function checkPrefixAlternativesAmbiguities(alternatives, alternation, rule, errMsgProvider) {
  const pathsAndIndices = alternatives.reduce((result, currAlt, idx) => {
    const currPathsAndIdx = currAlt.map((currPath) => {
      return { idx, path: currPath };
    });
    return result.concat(currPathsAndIdx);
  }, []);
  const errors = pathsAndIndices.flatMap((currPathAndIdx) => {
    const alternativeGast = alternation.definition[currPathAndIdx.idx];
    if (alternativeGast.ignoreAmbiguities === true) {
      return [];
    }
    const targetIdx = currPathAndIdx.idx;
    const targetPath = currPathAndIdx.path;
    const prefixAmbiguitiesPathsAndIndices = pathsAndIndices.filter((searchPathAndIdx) => {
      return (
        // ignore (skip) ambiguities with this "other" alternative
        alternation.definition[searchPathAndIdx.idx].ignoreAmbiguities !== true && searchPathAndIdx.idx < targetIdx && // checking for strict prefix because identical lookaheads
        // will be be detected using a different validation.
        isStrictPrefixOfPath(searchPathAndIdx.path, targetPath)
      );
    });
    const currPathPrefixErrors = prefixAmbiguitiesPathsAndIndices.map((currAmbPathAndIdx) => {
      const ambgIndices = [currAmbPathAndIdx.idx + 1, targetIdx + 1];
      const occurrence = alternation.idx === 0 ? "" : alternation.idx;
      const message = errMsgProvider.buildAlternationPrefixAmbiguityError({
        topLevelRule: rule,
        alternation,
        ambiguityIndices: ambgIndices,
        prefixPath: currAmbPathAndIdx.path
      });
      return {
        message,
        type: ParserDefinitionErrorType.AMBIGUOUS_PREFIX_ALTS,
        ruleName: rule.name,
        occurrence,
        alternatives: ambgIndices
      };
    });
    return currPathPrefixErrors;
  });
  return errors;
}
function checkTerminalAndNoneTerminalsNameSpace(topLevels, tokenTypes, errMsgProvider) {
  const errors = [];
  const tokenNames = tokenTypes.map((currToken) => currToken.name);
  topLevels.forEach((currRule) => {
    const currRuleName = currRule.name;
    if (tokenNames.includes(currRuleName)) {
      const errMsg = errMsgProvider.buildNamespaceConflictError(currRule);
      errors.push({
        message: errMsg,
        type: ParserDefinitionErrorType.CONFLICT_TOKENS_RULES_NAMESPACE,
        ruleName: currRuleName
      });
    }
  });
  return errors;
}

// node_modules/chevrotain/lib/src/parse/grammar/gast/gast_resolver_public.js
function resolveGrammar2(options) {
  const actualOptions = Object.assign({ errMsgProvider: defaultGrammarResolverErrorProvider }, options);
  const topRulesTable = {};
  options.rules.forEach((rule) => {
    topRulesTable[rule.name] = rule;
  });
  return resolveGrammar(topRulesTable, actualOptions.errMsgProvider);
}
function validateGrammar2(options) {
  var _a;
  const errMsgProvider = (_a = options.errMsgProvider) !== null && _a !== void 0 ? _a : defaultGrammarValidatorErrorProvider;
  return validateGrammar(options.rules, options.tokenTypes, errMsgProvider, options.grammarName);
}

// node_modules/chevrotain/lib/src/parse/exceptions_public.js
var MISMATCHED_TOKEN_EXCEPTION = "MismatchedTokenException";
var NO_VIABLE_ALT_EXCEPTION = "NoViableAltException";
var EARLY_EXIT_EXCEPTION = "EarlyExitException";
var NOT_ALL_INPUT_PARSED_EXCEPTION = "NotAllInputParsedException";
var RECOGNITION_EXCEPTION_NAMES = [
  MISMATCHED_TOKEN_EXCEPTION,
  NO_VIABLE_ALT_EXCEPTION,
  EARLY_EXIT_EXCEPTION,
  NOT_ALL_INPUT_PARSED_EXCEPTION
];
Object.freeze(RECOGNITION_EXCEPTION_NAMES);
function isRecognitionException(error) {
  return RECOGNITION_EXCEPTION_NAMES.includes(error.name);
}
var RecognitionException = class extends Error {
  constructor(message, token) {
    super(message);
    this.token = token;
    this.resyncedTokens = [];
    Object.setPrototypeOf(this, new.target.prototype);
    if (Error.captureStackTrace) {
      Error.captureStackTrace(this, this.constructor);
    }
  }
};
var MismatchedTokenException = class extends RecognitionException {
  constructor(message, token, previousToken) {
    super(message, token);
    this.previousToken = previousToken;
    this.name = MISMATCHED_TOKEN_EXCEPTION;
  }
};
var NoViableAltException = class extends RecognitionException {
  constructor(message, token, previousToken) {
    super(message, token);
    this.previousToken = previousToken;
    this.name = NO_VIABLE_ALT_EXCEPTION;
  }
};
var NotAllInputParsedException = class extends RecognitionException {
  constructor(message, token) {
    super(message, token);
    this.name = NOT_ALL_INPUT_PARSED_EXCEPTION;
  }
};
var EarlyExitException = class extends RecognitionException {
  constructor(message, token, previousToken) {
    super(message, token);
    this.previousToken = previousToken;
    this.name = EARLY_EXIT_EXCEPTION;
  }
};

// node_modules/chevrotain/lib/src/parse/parser/traits/recoverable.js
var EOF_FOLLOW_KEY = {};
var IN_RULE_RECOVERY_EXCEPTION = "InRuleRecoveryException";
var InRuleRecoveryException = class extends Error {
  constructor(message) {
    super(message);
    this.name = IN_RULE_RECOVERY_EXCEPTION;
  }
};
var Recoverable = class {
  initRecoverable(config) {
    this.firstAfterRepMap = [];
    this.resyncFollows = {};
    this.recoveryEnabled = Object.hasOwn(config, "recoveryEnabled") ? config.recoveryEnabled : DEFAULT_PARSER_CONFIG.recoveryEnabled;
    if (this.recoveryEnabled) {
      this.attemptInRepetitionRecovery = attemptInRepetitionRecovery;
    }
  }
  getTokenToInsert(tokType) {
    const tokToInsert = createTokenInstance(tokType, "", -1, -1, -1, -1, -1, -1);
    tokToInsert.isInsertedInRecovery = true;
    return tokToInsert;
  }
  canTokenTypeBeInsertedInRecovery(tokType) {
    return true;
  }
  canTokenTypeBeDeletedInRecovery(tokType) {
    return true;
  }
  tryInRepetitionRecovery(grammarRule, grammarRuleArgs, lookAheadFunc, expectedTokType) {
    const reSyncTokType = this.findReSyncTokenType();
    const savedLexerState = this.exportLexerState();
    const resyncedTokens = [];
    let passedResyncPoint = false;
    const nextTokenWithoutResync = this.LA_FAST(1);
    let currToken = this.LA_FAST(1);
    const generateErrorMessage = () => {
      const previousToken = this.LA(0);
      const msg = this.errorMessageProvider.buildMismatchTokenMessage({
        expected: expectedTokType,
        actual: nextTokenWithoutResync,
        previous: previousToken,
        ruleName: this.getCurrRuleFullName()
      });
      const error = new MismatchedTokenException(msg, nextTokenWithoutResync, this.LA(0));
      error.resyncedTokens = resyncedTokens.slice(0, -1);
      this.SAVE_ERROR(error);
    };
    while (!passedResyncPoint) {
      if (this.tokenMatcher(currToken, expectedTokType)) {
        generateErrorMessage();
        return;
      } else if (lookAheadFunc.call(this)) {
        generateErrorMessage();
        grammarRule.apply(this, grammarRuleArgs);
        return;
      } else if (this.tokenMatcher(currToken, reSyncTokType)) {
        passedResyncPoint = true;
      } else {
        currToken = this.SKIP_TOKEN();
        this.addToResyncTokens(currToken, resyncedTokens);
      }
    }
    this.importLexerState(savedLexerState);
  }
  shouldInRepetitionRecoveryBeTried(expectTokAfterLastMatch, nextTokIdx, notStuck) {
    if (notStuck === false) {
      return false;
    }
    if (this.tokenMatcher(this.LA_FAST(1), expectTokAfterLastMatch)) {
      return false;
    }
    if (this.isBackTracking()) {
      return false;
    }
    if (this.canPerformInRuleRecovery(expectTokAfterLastMatch, this.getFollowsForInRuleRecovery(expectTokAfterLastMatch, nextTokIdx))) {
      return false;
    }
    return true;
  }
  // TODO: should this be a member method or a utility? it does not have any state or usage of 'this'...
  // TODO: should this be more explicitly part of the public API?
  getNextPossibleTokenTypes(grammarPath) {
    const topRuleName = grammarPath.ruleStack[0];
    const gastProductions = this.getGAstProductions();
    const topProduction = gastProductions[topRuleName];
    const nextPossibleTokenTypes = new NextAfterTokenWalker(topProduction, grammarPath).startWalking();
    return nextPossibleTokenTypes;
  }
  // Error Recovery functionality
  getFollowsForInRuleRecovery(tokType, tokIdxInRule) {
    const grammarPath = this.getCurrentGrammarPath(tokType, tokIdxInRule);
    const follows = this.getNextPossibleTokenTypes(grammarPath);
    return follows;
  }
  tryInRuleRecovery(expectedTokType, follows) {
    if (this.canRecoverWithSingleTokenInsertion(expectedTokType, follows)) {
      const tokToInsert = this.getTokenToInsert(expectedTokType);
      return tokToInsert;
    }
    if (this.canRecoverWithSingleTokenDeletion(expectedTokType)) {
      const nextTok = this.SKIP_TOKEN();
      this.consumeToken();
      return nextTok;
    }
    throw new InRuleRecoveryException("sad sad panda");
  }
  canPerformInRuleRecovery(expectedToken, follows) {
    return this.canRecoverWithSingleTokenInsertion(expectedToken, follows) || this.canRecoverWithSingleTokenDeletion(expectedToken);
  }
  canRecoverWithSingleTokenInsertion(expectedTokType, follows) {
    if (!this.canTokenTypeBeInsertedInRecovery(expectedTokType)) {
      return false;
    }
    if (follows.length === 0) {
      return false;
    }
    const mismatchedTok = this.LA_FAST(1);
    const isMisMatchedTokInFollows = follows.find((possibleFollowsTokType) => {
      return this.tokenMatcher(mismatchedTok, possibleFollowsTokType);
    }) !== void 0;
    return isMisMatchedTokInFollows;
  }
  canRecoverWithSingleTokenDeletion(expectedTokType) {
    if (!this.canTokenTypeBeDeletedInRecovery(expectedTokType)) {
      return false;
    }
    const isNextTokenWhatIsExpected = this.tokenMatcher(
      // not using LA_FAST because LA(2) might be un-safe with maxLookahead=1
      // in some edge cases (?)
      this.LA(2),
      expectedTokType
    );
    return isNextTokenWhatIsExpected;
  }
  isInCurrentRuleReSyncSet(tokenTypeIdx) {
    const followKey = this.getCurrFollowKey();
    const currentRuleReSyncSet = this.getFollowSetFromFollowKey(followKey);
    return currentRuleReSyncSet.includes(tokenTypeIdx);
  }
  findReSyncTokenType() {
    const allPossibleReSyncTokTypes = this.flattenFollowSet();
    let nextToken = this.LA_FAST(1);
    let k = 2;
    while (true) {
      const foundMatch = allPossibleReSyncTokTypes.find((resyncTokType) => {
        const canMatch = tokenMatcher(nextToken, resyncTokType);
        return canMatch;
      });
      if (foundMatch !== void 0) {
        return foundMatch;
      }
      nextToken = this.LA(k);
      k++;
    }
  }
  getCurrFollowKey() {
    if (this.RULE_STACK_IDX === 0) {
      return EOF_FOLLOW_KEY;
    }
    const currRuleShortName = this.currRuleShortName;
    const currRuleIdx = this.getLastExplicitRuleOccurrenceIndex();
    const prevRuleShortName = this.getPreviousExplicitRuleShortName();
    return {
      ruleName: this.shortRuleNameToFullName(currRuleShortName),
      idxInCallingRule: currRuleIdx,
      inRule: this.shortRuleNameToFullName(prevRuleShortName)
    };
  }
  buildFullFollowKeyStack() {
    const explicitRuleStack = this.RULE_STACK;
    const explicitOccurrenceStack = this.RULE_OCCURRENCE_STACK;
    const len = this.RULE_STACK_IDX + 1;
    const result = new Array(len);
    for (let idx = 0; idx < len; idx++) {
      if (idx === 0) {
        result[idx] = EOF_FOLLOW_KEY;
      } else {
        result[idx] = {
          ruleName: this.shortRuleNameToFullName(explicitRuleStack[idx]),
          idxInCallingRule: explicitOccurrenceStack[idx],
          inRule: this.shortRuleNameToFullName(explicitRuleStack[idx - 1])
        };
      }
    }
    return result;
  }
  flattenFollowSet() {
    const followStack = this.buildFullFollowKeyStack().map((currKey) => {
      return this.getFollowSetFromFollowKey(currKey);
    });
    return followStack.flat();
  }
  getFollowSetFromFollowKey(followKey) {
    if (followKey === EOF_FOLLOW_KEY) {
      return [EOF];
    }
    const followName = followKey.ruleName + followKey.idxInCallingRule + IN + followKey.inRule;
    return this.resyncFollows[followName];
  }
  // It does not make any sense to include a virtual EOF token in the list of resynced tokens
  // as EOF does not really exist and thus does not contain any useful information (line/column numbers)
  addToResyncTokens(token, resyncTokens) {
    if (!this.tokenMatcher(token, EOF)) {
      resyncTokens.push(token);
    }
    return resyncTokens;
  }
  reSyncTo(tokType) {
    const resyncedTokens = [];
    let nextTok = this.LA_FAST(1);
    while (this.tokenMatcher(nextTok, tokType) === false) {
      nextTok = this.SKIP_TOKEN();
      this.addToResyncTokens(nextTok, resyncedTokens);
    }
    return resyncedTokens.slice(0, -1);
  }
  attemptInRepetitionRecovery(prodFunc, args, lookaheadFunc, dslMethodIdx, prodOccurrence, nextToksWalker, notStuck) {
  }
  getCurrentGrammarPath(tokType, tokIdxInRule) {
    const pathRuleStack = this.getHumanReadableRuleStack();
    const pathOccurrenceStack = this.RULE_OCCURRENCE_STACK.slice(0, this.RULE_OCCURRENCE_STACK_IDX + 1);
    const grammarPath = {
      ruleStack: pathRuleStack,
      occurrenceStack: pathOccurrenceStack,
      lastTok: tokType,
      lastTokOccurrence: tokIdxInRule
    };
    return grammarPath;
  }
  getHumanReadableRuleStack() {
    const len = this.RULE_STACK_IDX + 1;
    const result = new Array(len);
    for (let i = 0; i < len; i++) {
      result[i] = this.shortRuleNameToFullName(this.RULE_STACK[i]);
    }
    return result;
  }
};
function attemptInRepetitionRecovery(prodFunc, args, lookaheadFunc, dslMethodIdx, prodOccurrence, nextToksWalker, notStuck) {
  var _a;
  var _b, _c;
  const key = dslMethodIdx | prodOccurrence;
  const ruleCache = (_a = (_b = this.firstAfterRepMap)[_c = this.currRuleShortName]) !== null && _a !== void 0 ? _a : _b[_c] = [];
  let firstAfterRepInfo = ruleCache[key];
  if (firstAfterRepInfo === void 0) {
    const currRuleName = this.getCurrRuleFullName();
    const ruleGrammar = this.getGAstProductions()[currRuleName];
    const walker = new nextToksWalker(ruleGrammar, prodOccurrence);
    firstAfterRepInfo = walker.startWalking();
    ruleCache[key] = firstAfterRepInfo;
  }
  let expectTokAfterLastMatch = firstAfterRepInfo.token;
  let nextTokIdx = firstAfterRepInfo.occurrence;
  const isEndOfRule = firstAfterRepInfo.isEndOfRule;
  if (this.RULE_STACK_IDX === 0 && isEndOfRule && expectTokAfterLastMatch === void 0) {
    expectTokAfterLastMatch = EOF;
    nextTokIdx = 1;
  }
  if (expectTokAfterLastMatch === void 0 || nextTokIdx === void 0) {
    return;
  }
  if (this.shouldInRepetitionRecoveryBeTried(expectTokAfterLastMatch, nextTokIdx, notStuck)) {
    this.tryInRepetitionRecovery(prodFunc, args, lookaheadFunc, expectTokAfterLastMatch);
  }
}

// node_modules/chevrotain/lib/src/parse/grammar/keys.js
var BITS_FOR_OCCURRENCE_IDX = 8;
var OR_IDX = 1 << BITS_FOR_OCCURRENCE_IDX;
var OPTION_IDX = 2 << BITS_FOR_OCCURRENCE_IDX;
var MANY_IDX = 3 << BITS_FOR_OCCURRENCE_IDX;
var AT_LEAST_ONE_IDX = 4 << BITS_FOR_OCCURRENCE_IDX;
var MANY_SEP_IDX = 5 << BITS_FOR_OCCURRENCE_IDX;
var AT_LEAST_ONE_SEP_IDX = 6 << BITS_FOR_OCCURRENCE_IDX;

// node_modules/chevrotain/lib/src/parse/grammar/llk_lookahead.js
var LLkLookaheadStrategy = class {
  constructor(options) {
    var _a;
    this.maxLookahead = (_a = options === null || options === void 0 ? void 0 : options.maxLookahead) !== null && _a !== void 0 ? _a : DEFAULT_PARSER_CONFIG.maxLookahead;
  }
  validate(options) {
    const leftRecursionErrors = this.validateNoLeftRecursion(options.rules);
    if (leftRecursionErrors.length === 0) {
      const emptyAltErrors = this.validateEmptyOrAlternatives(options.rules);
      const ambiguousAltsErrors = this.validateAmbiguousAlternationAlternatives(options.rules, this.maxLookahead);
      const emptyRepetitionErrors = this.validateSomeNonEmptyLookaheadPath(options.rules, this.maxLookahead);
      const allErrors = [
        ...leftRecursionErrors,
        ...emptyAltErrors,
        ...ambiguousAltsErrors,
        ...emptyRepetitionErrors
      ];
      return allErrors;
    }
    return leftRecursionErrors;
  }
  validateNoLeftRecursion(rules) {
    return rules.flatMap((currTopRule) => validateNoLeftRecursion(currTopRule, currTopRule, defaultGrammarValidatorErrorProvider));
  }
  validateEmptyOrAlternatives(rules) {
    return rules.flatMap((currTopRule) => validateEmptyOrAlternative(currTopRule, defaultGrammarValidatorErrorProvider));
  }
  validateAmbiguousAlternationAlternatives(rules, maxLookahead) {
    return rules.flatMap((currTopRule) => validateAmbiguousAlternationAlternatives(currTopRule, maxLookahead, defaultGrammarValidatorErrorProvider));
  }
  validateSomeNonEmptyLookaheadPath(rules, maxLookahead) {
    return validateSomeNonEmptyLookaheadPath(rules, maxLookahead, defaultGrammarValidatorErrorProvider);
  }
  buildLookaheadForAlternation(options) {
    return buildLookaheadFuncForOr(options.prodOccurrence, options.rule, options.maxLookahead, options.hasPredicates, options.dynamicTokensEnabled, buildAlternativesLookAheadFunc);
  }
  buildLookaheadForOptional(options) {
    return buildLookaheadFuncForOptionalProd(options.prodOccurrence, options.rule, options.maxLookahead, options.dynamicTokensEnabled, getProdType(options.prodType), buildSingleAlternativeLookaheadFunction);
  }
};

// node_modules/chevrotain/lib/src/parse/parser/traits/looksahead.js
var LooksAhead = class {
  initLooksAhead(config) {
    this.dynamicTokensEnabled = Object.hasOwn(config, "dynamicTokensEnabled") ? config.dynamicTokensEnabled : DEFAULT_PARSER_CONFIG.dynamicTokensEnabled;
    this.maxLookahead = Object.hasOwn(config, "maxLookahead") ? config.maxLookahead : DEFAULT_PARSER_CONFIG.maxLookahead;
    this.lookaheadStrategy = Object.hasOwn(config, "lookaheadStrategy") ? config.lookaheadStrategy : new LLkLookaheadStrategy({ maxLookahead: this.maxLookahead });
    this.lookAheadFuncsCache = [];
    this.currRuleLookaheadFuncs = [];
  }
  preComputeLookaheadFunctions(rules) {
    rules.forEach((currRule) => {
      this.TRACE_INIT(`${currRule.name} Rule Lookahead`, () => {
        const { alternation, repetition, option, repetitionMandatory, repetitionMandatoryWithSeparator, repetitionWithSeparator } = collectMethods(currRule);
        alternation.forEach((currProd) => {
          const prodIdx = currProd.idx === 0 ? "" : currProd.idx;
          this.TRACE_INIT(`${getProductionDslName(currProd)}${prodIdx}`, () => {
            const laFunc = this.lookaheadStrategy.buildLookaheadForAlternation({
              prodOccurrence: currProd.idx,
              rule: currRule,
              maxLookahead: currProd.maxLookahead || this.maxLookahead,
              hasPredicates: currProd.hasPredicates,
              dynamicTokensEnabled: this.dynamicTokensEnabled
            });
            this.setLaFuncCache(this.fullRuleNameToShort[currRule.name], OR_IDX | currProd.idx, laFunc);
          });
        });
        repetition.forEach((currProd) => {
          this.computeLookaheadFunc(currRule, currProd.idx, MANY_IDX, "Repetition", currProd.maxLookahead, getProductionDslName(currProd));
        });
        option.forEach((currProd) => {
          this.computeLookaheadFunc(currRule, currProd.idx, OPTION_IDX, "Option", currProd.maxLookahead, getProductionDslName(currProd));
        });
        repetitionMandatory.forEach((currProd) => {
          this.computeLookaheadFunc(currRule, currProd.idx, AT_LEAST_ONE_IDX, "RepetitionMandatory", currProd.maxLookahead, getProductionDslName(currProd));
        });
        repetitionMandatoryWithSeparator.forEach((currProd) => {
          this.computeLookaheadFunc(currRule, currProd.idx, AT_LEAST_ONE_SEP_IDX, "RepetitionMandatoryWithSeparator", currProd.maxLookahead, getProductionDslName(currProd));
        });
        repetitionWithSeparator.forEach((currProd) => {
          this.computeLookaheadFunc(currRule, currProd.idx, MANY_SEP_IDX, "RepetitionWithSeparator", currProd.maxLookahead, getProductionDslName(currProd));
        });
      });
    });
  }
  computeLookaheadFunc(rule, prodOccurrence, prodKey, prodType, prodMaxLookahead, dslMethodName) {
    this.TRACE_INIT(`${dslMethodName}${prodOccurrence === 0 ? "" : prodOccurrence}`, () => {
      const laFunc = this.lookaheadStrategy.buildLookaheadForOptional({
        prodOccurrence,
        rule,
        maxLookahead: prodMaxLookahead || this.maxLookahead,
        dynamicTokensEnabled: this.dynamicTokensEnabled,
        prodType
      });
      this.setLaFuncCache(this.fullRuleNameToShort[rule.name], prodKey | prodOccurrence, laFunc);
    });
  }
  setLaFuncCache(ruleIdx, key, value) {
    let ruleLookaheadFuncs = this.lookAheadFuncsCache[ruleIdx];
    if (ruleLookaheadFuncs === void 0) {
      ruleLookaheadFuncs = [];
      this.lookAheadFuncsCache[ruleIdx] = ruleLookaheadFuncs;
    }
    ruleLookaheadFuncs[key] = value;
  }
};
var DslMethodsCollectorVisitor = class extends GAstVisitor {
  constructor() {
    super(...arguments);
    this.dslMethods = {
      option: [],
      alternation: [],
      repetition: [],
      repetitionWithSeparator: [],
      repetitionMandatory: [],
      repetitionMandatoryWithSeparator: []
    };
  }
  reset() {
    this.dslMethods = {
      option: [],
      alternation: [],
      repetition: [],
      repetitionWithSeparator: [],
      repetitionMandatory: [],
      repetitionMandatoryWithSeparator: []
    };
  }
  visitOption(option) {
    this.dslMethods.option.push(option);
  }
  visitRepetitionWithSeparator(manySep) {
    this.dslMethods.repetitionWithSeparator.push(manySep);
  }
  visitRepetitionMandatory(atLeastOne) {
    this.dslMethods.repetitionMandatory.push(atLeastOne);
  }
  visitRepetitionMandatoryWithSeparator(atLeastOneSep) {
    this.dslMethods.repetitionMandatoryWithSeparator.push(atLeastOneSep);
  }
  visitRepetition(many) {
    this.dslMethods.repetition.push(many);
  }
  visitAlternation(or) {
    this.dslMethods.alternation.push(or);
  }
};
var collectorVisitor = new DslMethodsCollectorVisitor();
function collectMethods(rule) {
  collectorVisitor.reset();
  rule.accept(collectorVisitor);
  const dslMethods = collectorVisitor.dslMethods;
  collectorVisitor.reset();
  return dslMethods;
}

// node_modules/chevrotain/lib/src/parse/cst/cst.js
function setNodeLocationOnlyOffset(currNodeLocation, newLocationInfo) {
  if (currNodeLocation.startOffset === -1) {
    currNodeLocation.startOffset = newLocationInfo.startOffset;
    currNodeLocation.endOffset = newLocationInfo.endOffset;
  } else if (currNodeLocation.endOffset < newLocationInfo.endOffset === true) {
    currNodeLocation.endOffset = newLocationInfo.endOffset;
  }
}
function setNodeLocationFull(currNodeLocation, newLocationInfo) {
  if (currNodeLocation.startOffset === -1) {
    currNodeLocation.startOffset = newLocationInfo.startOffset;
    currNodeLocation.startColumn = newLocationInfo.startColumn;
    currNodeLocation.startLine = newLocationInfo.startLine;
    currNodeLocation.endOffset = newLocationInfo.endOffset;
    currNodeLocation.endColumn = newLocationInfo.endColumn;
    currNodeLocation.endLine = newLocationInfo.endLine;
  } else if (currNodeLocation.endOffset < newLocationInfo.endOffset === true) {
    currNodeLocation.endOffset = newLocationInfo.endOffset;
    currNodeLocation.endColumn = newLocationInfo.endColumn;
    currNodeLocation.endLine = newLocationInfo.endLine;
  }
}
function addTerminalToCst(node, token, tokenTypeName) {
  if (node.children[tokenTypeName] === void 0) {
    node.children[tokenTypeName] = [token];
  } else {
    node.children[tokenTypeName].push(token);
  }
}
function addNoneTerminalToCst(node, ruleName, ruleResult) {
  if (node.children[ruleName] === void 0) {
    node.children[ruleName] = [ruleResult];
  } else {
    node.children[ruleName].push(ruleResult);
  }
}

// node_modules/chevrotain/lib/src/lang/lang_extensions.js
var NAME = "name";
function defineNameProp(obj, nameValue) {
  Object.defineProperty(obj, NAME, {
    enumerable: false,
    configurable: true,
    writable: false,
    value: nameValue
  });
}

// node_modules/chevrotain/lib/src/parse/cst/cst_visitor.js
function defaultVisit(ctx, param) {
  const childrenNames = Object.keys(ctx);
  const childrenNamesLength = childrenNames.length;
  for (let i = 0; i < childrenNamesLength; i++) {
    const currChildName = childrenNames[i];
    const currChildArray = ctx[currChildName];
    const currChildArrayLength = currChildArray.length;
    for (let j = 0; j < currChildArrayLength; j++) {
      const currChild = currChildArray[j];
      if (currChild.tokenTypeIdx === void 0) {
        this[currChild.name](currChild.children, param);
      }
    }
  }
}
function createBaseSemanticVisitorConstructor(grammarName, ruleNames) {
  const derivedConstructor = function() {
  };
  defineNameProp(derivedConstructor, grammarName + "BaseSemantics");
  const semanticProto = {
    visit: function(cstNode, param) {
      if (Array.isArray(cstNode)) {
        cstNode = cstNode[0];
      }
      if (cstNode === void 0) {
        return void 0;
      }
      return this[cstNode.name](cstNode.children, param);
    },
    validateVisitor: function() {
      const semanticDefinitionErrors = validateVisitor(this, ruleNames);
      if (semanticDefinitionErrors.length !== 0) {
        const errorMessages = semanticDefinitionErrors.map((currDefError) => currDefError.msg);
        throw Error(`Errors Detected in CST Visitor <${this.constructor.name}>:
	${errorMessages.join("\n\n").replace(/\n/g, "\n	")}`);
      }
    }
  };
  derivedConstructor.prototype = semanticProto;
  derivedConstructor.prototype.constructor = derivedConstructor;
  derivedConstructor._RULE_NAMES = ruleNames;
  return derivedConstructor;
}
function createBaseVisitorConstructorWithDefaults(grammarName, ruleNames, baseConstructor) {
  const derivedConstructor = function() {
  };
  defineNameProp(derivedConstructor, grammarName + "BaseSemanticsWithDefaults");
  const withDefaultsProto = Object.create(baseConstructor.prototype);
  ruleNames.forEach((ruleName) => {
    withDefaultsProto[ruleName] = defaultVisit;
  });
  derivedConstructor.prototype = withDefaultsProto;
  derivedConstructor.prototype.constructor = derivedConstructor;
  return derivedConstructor;
}
var CstVisitorDefinitionError;
(function(CstVisitorDefinitionError2) {
  CstVisitorDefinitionError2[CstVisitorDefinitionError2["REDUNDANT_METHOD"] = 0] = "REDUNDANT_METHOD";
  CstVisitorDefinitionError2[CstVisitorDefinitionError2["MISSING_METHOD"] = 1] = "MISSING_METHOD";
})(CstVisitorDefinitionError || (CstVisitorDefinitionError = {}));
function validateVisitor(visitorInstance, ruleNames) {
  const missingErrors = validateMissingCstMethods(visitorInstance, ruleNames);
  return missingErrors;
}
function validateMissingCstMethods(visitorInstance, ruleNames) {
  const missingRuleNames = ruleNames.filter((currRuleName) => {
    return typeof visitorInstance[currRuleName] === "function" === false;
  });
  const errors = missingRuleNames.map((currRuleName) => {
    return {
      msg: `Missing visitor method: <${currRuleName}> on ${visitorInstance.constructor.name} CST Visitor.`,
      type: CstVisitorDefinitionError.MISSING_METHOD,
      methodName: currRuleName
    };
  });
  return errors.filter(Boolean);
}

// node_modules/chevrotain/lib/src/parse/parser/traits/tree_builder.js
var TreeBuilder = class {
  initTreeBuilder(config) {
    this.CST_STACK = [];
    this.outputCst = config.outputCst;
    this.nodeLocationTracking = Object.hasOwn(config, "nodeLocationTracking") ? config.nodeLocationTracking : DEFAULT_PARSER_CONFIG.nodeLocationTracking;
    if (!this.outputCst) {
      this.cstInvocationStateUpdate = () => {
      };
      this.cstFinallyStateUpdate = () => {
      };
      this.cstPostTerminal = () => {
      };
      this.cstPostNonTerminal = () => {
      };
      this.cstPostRule = () => {
      };
    } else {
      if (/full/i.test(this.nodeLocationTracking)) {
        if (this.recoveryEnabled) {
          this.setNodeLocationFromToken = setNodeLocationFull;
          this.setNodeLocationFromNode = setNodeLocationFull;
          this.cstPostRule = () => {
          };
          this.setInitialNodeLocation = this.setInitialNodeLocationFullRecovery;
        } else {
          this.setNodeLocationFromToken = () => {
          };
          this.setNodeLocationFromNode = () => {
          };
          this.cstPostRule = this.cstPostRuleFull;
          this.setInitialNodeLocation = this.setInitialNodeLocationFullRegular;
        }
      } else if (/onlyOffset/i.test(this.nodeLocationTracking)) {
        if (this.recoveryEnabled) {
          this.setNodeLocationFromToken = setNodeLocationOnlyOffset;
          this.setNodeLocationFromNode = setNodeLocationOnlyOffset;
          this.cstPostRule = () => {
          };
          this.setInitialNodeLocation = this.setInitialNodeLocationOnlyOffsetRecovery;
        } else {
          this.setNodeLocationFromToken = () => {
          };
          this.setNodeLocationFromNode = () => {
          };
          this.cstPostRule = this.cstPostRuleOnlyOffset;
          this.setInitialNodeLocation = this.setInitialNodeLocationOnlyOffsetRegular;
        }
      } else if (/none/i.test(this.nodeLocationTracking)) {
        this.setNodeLocationFromToken = () => {
        };
        this.setNodeLocationFromNode = () => {
        };
        this.cstPostRule = () => {
        };
        this.setInitialNodeLocation = () => {
        };
      } else {
        throw Error(`Invalid <nodeLocationTracking> config option: "${config.nodeLocationTracking}"`);
      }
    }
  }
  setInitialNodeLocationOnlyOffsetRecovery(cstNode) {
    cstNode.location = {
      startOffset: -1,
      endOffset: -1
    };
  }
  setInitialNodeLocationOnlyOffsetRegular(cstNode) {
    cstNode.location = {
      // without error recovery the starting Location of a new CstNode is guaranteed
      // To be the next Token's startOffset (for valid inputs).
      // For invalid inputs there won't be any CSTOutput so this potential
      // inaccuracy does not matter
      startOffset: this.LA_FAST(1).startOffset,
      endOffset: -1
    };
  }
  setInitialNodeLocationFullRecovery(cstNode) {
    cstNode.location = {
      startOffset: -1,
      startLine: -1,
      startColumn: -1,
      endOffset: -1,
      endLine: -1,
      endColumn: -1
    };
  }
  /**
       *  @see setInitialNodeLocationOnlyOffsetRegular for explanation why this work
  
       * @param cstNode
       */
  setInitialNodeLocationFullRegular(cstNode) {
    const nextToken = this.LA_FAST(1);
    cstNode.location = {
      startOffset: nextToken.startOffset,
      startLine: nextToken.startLine,
      startColumn: nextToken.startColumn,
      endOffset: -1,
      endLine: -1,
      endColumn: -1
    };
  }
  cstInvocationStateUpdate(fullRuleName) {
    const cstNode = {
      name: fullRuleName,
      children: /* @__PURE__ */ Object.create(null)
    };
    this.setInitialNodeLocation(cstNode);
    this.CST_STACK.push(cstNode);
  }
  cstFinallyStateUpdate() {
    this.CST_STACK.pop();
  }
  cstPostRuleFull(ruleCstNode) {
    const prevToken = this.LA(0);
    const loc = ruleCstNode.location;
    if (loc.startOffset !== -1 && loc.startOffset <= prevToken.startOffset === true) {
      loc.endOffset = prevToken.endOffset;
      loc.endLine = prevToken.endLine;
      loc.endColumn = prevToken.endColumn;
    } else {
      loc.startOffset = -1;
      loc.startLine = -1;
      loc.startColumn = -1;
    }
  }
  cstPostRuleOnlyOffset(ruleCstNode) {
    const prevToken = this.LA(0);
    const loc = ruleCstNode.location;
    if (loc.startOffset !== -1 && loc.startOffset <= prevToken.startOffset === true) {
      loc.endOffset = prevToken.endOffset;
    } else {
      loc.startOffset = -1;
    }
  }
  cstPostTerminal(key, consumedToken) {
    const rootCst = this.CST_STACK[this.CST_STACK.length - 1];
    addTerminalToCst(rootCst, consumedToken, key);
    this.setNodeLocationFromToken(rootCst.location, consumedToken);
  }
  cstPostNonTerminal(ruleCstResult, ruleName) {
    const preCstNode = this.CST_STACK[this.CST_STACK.length - 1];
    addNoneTerminalToCst(preCstNode, ruleName, ruleCstResult);
    this.setNodeLocationFromNode(preCstNode.location, ruleCstResult.location);
  }
  get currCSTNode() {
    const mixedIn = this;
    return mixedIn.CST_STACK[mixedIn.CST_STACK.length - 1];
  }
  getBaseCstVisitorConstructor() {
    if (this.baseCstVisitorConstructor === void 0) {
      const newBaseCstVisitorConstructor = createBaseSemanticVisitorConstructor(this.className, Object.keys(this.gastProductionsCache));
      this.baseCstVisitorConstructor = newBaseCstVisitorConstructor;
      return newBaseCstVisitorConstructor;
    }
    return this.baseCstVisitorConstructor;
  }
  getBaseCstVisitorConstructorWithDefaults() {
    if (this.baseCstVisitorWithDefaultsConstructor === void 0) {
      const newConstructor = createBaseVisitorConstructorWithDefaults(this.className, Object.keys(this.gastProductionsCache), this.getBaseCstVisitorConstructor());
      this.baseCstVisitorWithDefaultsConstructor = newConstructor;
      return newConstructor;
    }
    return this.baseCstVisitorWithDefaultsConstructor;
  }
  getPreviousExplicitRuleShortName() {
    return this.RULE_STACK[this.RULE_STACK_IDX - 1];
  }
  getLastExplicitRuleOccurrenceIndex() {
    return this.RULE_OCCURRENCE_STACK[this.RULE_OCCURRENCE_STACK_IDX];
  }
};

// node_modules/chevrotain/lib/src/parse/parser/traits/lexer_adapter.js
var LexerAdapter = class {
  initLexerAdapter() {
    this.tokVector = [];
    this.tokVectorLength = 0;
    this.currIdx = -1;
  }
  set input(newInput) {
    if (this.selfAnalysisDone !== true) {
      throw Error(`Missing <performSelfAnalysis> invocation at the end of the Parser's constructor.`);
    }
    this.reset();
    this.tokVector = newInput;
    this.tokVectorLength = newInput.length;
  }
  get input() {
    return this.tokVector;
  }
  // skips a token and returns the next token
  SKIP_TOKEN() {
    if (this.currIdx <= this.tokVectorLength - 2) {
      this.consumeToken();
      return this.LA_FAST(1);
    } else {
      return END_OF_FILE;
    }
  }
  // Lexer (accessing Token vector) related methods which can be overridden to implement lazy lexers
  // or lexers dependent on parser context.
  // Performance Optimized version of LA without bound checks
  // note that token beyond the end of the token vector EOF Token will still be returned
  // due to using sentinels at the end of the token vector. (for K=max lookahead)
  LA_FAST(howMuch) {
    const soughtIdx = this.currIdx + howMuch;
    return this.tokVector[soughtIdx];
  }
  LA(howMuch) {
    const soughtIdx = this.currIdx + howMuch;
    if (soughtIdx < 0 || this.tokVectorLength <= soughtIdx) {
      return END_OF_FILE;
    } else {
      return this.tokVector[soughtIdx];
    }
  }
  consumeToken() {
    this.currIdx++;
  }
  exportLexerState() {
    return this.currIdx;
  }
  importLexerState(newState) {
    this.currIdx = newState;
  }
  resetLexerState() {
    this.currIdx = -1;
  }
  moveToTerminatedState() {
    this.currIdx = this.tokVectorLength - 1;
  }
  getLexerPosition() {
    return this.exportLexerState();
  }
};

// node_modules/chevrotain/lib/src/parse/parser/traits/recognizer_api.js
var RecognizerApi = class {
  ACTION(impl) {
    return impl.call(this);
  }
  consume(idx, tokType, options) {
    return this.consumeInternal(tokType, idx, options);
  }
  subrule(idx, ruleToCall, options) {
    return this.subruleInternal(ruleToCall, idx, options);
  }
  option(idx, actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, idx);
  }
  or(idx, altsOrOpts) {
    return this.orInternal(altsOrOpts, idx);
  }
  many(idx, actionORMethodDef) {
    return this.manyInternal(idx, actionORMethodDef);
  }
  atLeastOne(idx, actionORMethodDef) {
    return this.atLeastOneInternal(idx, actionORMethodDef);
  }
  CONSUME(tokType, options) {
    return this.consumeInternal(tokType, 0, options);
  }
  CONSUME1(tokType, options) {
    return this.consumeInternal(tokType, 1, options);
  }
  CONSUME2(tokType, options) {
    return this.consumeInternal(tokType, 2, options);
  }
  CONSUME3(tokType, options) {
    return this.consumeInternal(tokType, 3, options);
  }
  CONSUME4(tokType, options) {
    return this.consumeInternal(tokType, 4, options);
  }
  CONSUME5(tokType, options) {
    return this.consumeInternal(tokType, 5, options);
  }
  CONSUME6(tokType, options) {
    return this.consumeInternal(tokType, 6, options);
  }
  CONSUME7(tokType, options) {
    return this.consumeInternal(tokType, 7, options);
  }
  CONSUME8(tokType, options) {
    return this.consumeInternal(tokType, 8, options);
  }
  CONSUME9(tokType, options) {
    return this.consumeInternal(tokType, 9, options);
  }
  SUBRULE(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 0, options);
  }
  SUBRULE1(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 1, options);
  }
  SUBRULE2(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 2, options);
  }
  SUBRULE3(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 3, options);
  }
  SUBRULE4(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 4, options);
  }
  SUBRULE5(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 5, options);
  }
  SUBRULE6(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 6, options);
  }
  SUBRULE7(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 7, options);
  }
  SUBRULE8(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 8, options);
  }
  SUBRULE9(ruleToCall, options) {
    return this.subruleInternal(ruleToCall, 9, options);
  }
  OPTION(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 0);
  }
  OPTION1(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 1);
  }
  OPTION2(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 2);
  }
  OPTION3(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 3);
  }
  OPTION4(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 4);
  }
  OPTION5(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 5);
  }
  OPTION6(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 6);
  }
  OPTION7(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 7);
  }
  OPTION8(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 8);
  }
  OPTION9(actionORMethodDef) {
    return this.optionInternal(actionORMethodDef, 9);
  }
  OR(altsOrOpts) {
    return this.orInternal(altsOrOpts, 0);
  }
  OR1(altsOrOpts) {
    return this.orInternal(altsOrOpts, 1);
  }
  OR2(altsOrOpts) {
    return this.orInternal(altsOrOpts, 2);
  }
  OR3(altsOrOpts) {
    return this.orInternal(altsOrOpts, 3);
  }
  OR4(altsOrOpts) {
    return this.orInternal(altsOrOpts, 4);
  }
  OR5(altsOrOpts) {
    return this.orInternal(altsOrOpts, 5);
  }
  OR6(altsOrOpts) {
    return this.orInternal(altsOrOpts, 6);
  }
  OR7(altsOrOpts) {
    return this.orInternal(altsOrOpts, 7);
  }
  OR8(altsOrOpts) {
    return this.orInternal(altsOrOpts, 8);
  }
  OR9(altsOrOpts) {
    return this.orInternal(altsOrOpts, 9);
  }
  MANY(actionORMethodDef) {
    this.manyInternal(0, actionORMethodDef);
  }
  MANY1(actionORMethodDef) {
    this.manyInternal(1, actionORMethodDef);
  }
  MANY2(actionORMethodDef) {
    this.manyInternal(2, actionORMethodDef);
  }
  MANY3(actionORMethodDef) {
    this.manyInternal(3, actionORMethodDef);
  }
  MANY4(actionORMethodDef) {
    this.manyInternal(4, actionORMethodDef);
  }
  MANY5(actionORMethodDef) {
    this.manyInternal(5, actionORMethodDef);
  }
  MANY6(actionORMethodDef) {
    this.manyInternal(6, actionORMethodDef);
  }
  MANY7(actionORMethodDef) {
    this.manyInternal(7, actionORMethodDef);
  }
  MANY8(actionORMethodDef) {
    this.manyInternal(8, actionORMethodDef);
  }
  MANY9(actionORMethodDef) {
    this.manyInternal(9, actionORMethodDef);
  }
  MANY_SEP(options) {
    this.manySepFirstInternal(0, options);
  }
  MANY_SEP1(options) {
    this.manySepFirstInternal(1, options);
  }
  MANY_SEP2(options) {
    this.manySepFirstInternal(2, options);
  }
  MANY_SEP3(options) {
    this.manySepFirstInternal(3, options);
  }
  MANY_SEP4(options) {
    this.manySepFirstInternal(4, options);
  }
  MANY_SEP5(options) {
    this.manySepFirstInternal(5, options);
  }
  MANY_SEP6(options) {
    this.manySepFirstInternal(6, options);
  }
  MANY_SEP7(options) {
    this.manySepFirstInternal(7, options);
  }
  MANY_SEP8(options) {
    this.manySepFirstInternal(8, options);
  }
  MANY_SEP9(options) {
    this.manySepFirstInternal(9, options);
  }
  AT_LEAST_ONE(actionORMethodDef) {
    this.atLeastOneInternal(0, actionORMethodDef);
  }
  AT_LEAST_ONE1(actionORMethodDef) {
    return this.atLeastOneInternal(1, actionORMethodDef);
  }
  AT_LEAST_ONE2(actionORMethodDef) {
    this.atLeastOneInternal(2, actionORMethodDef);
  }
  AT_LEAST_ONE3(actionORMethodDef) {
    this.atLeastOneInternal(3, actionORMethodDef);
  }
  AT_LEAST_ONE4(actionORMethodDef) {
    this.atLeastOneInternal(4, actionORMethodDef);
  }
  AT_LEAST_ONE5(actionORMethodDef) {
    this.atLeastOneInternal(5, actionORMethodDef);
  }
  AT_LEAST_ONE6(actionORMethodDef) {
    this.atLeastOneInternal(6, actionORMethodDef);
  }
  AT_LEAST_ONE7(actionORMethodDef) {
    this.atLeastOneInternal(7, actionORMethodDef);
  }
  AT_LEAST_ONE8(actionORMethodDef) {
    this.atLeastOneInternal(8, actionORMethodDef);
  }
  AT_LEAST_ONE9(actionORMethodDef) {
    this.atLeastOneInternal(9, actionORMethodDef);
  }
  AT_LEAST_ONE_SEP(options) {
    this.atLeastOneSepFirstInternal(0, options);
  }
  AT_LEAST_ONE_SEP1(options) {
    this.atLeastOneSepFirstInternal(1, options);
  }
  AT_LEAST_ONE_SEP2(options) {
    this.atLeastOneSepFirstInternal(2, options);
  }
  AT_LEAST_ONE_SEP3(options) {
    this.atLeastOneSepFirstInternal(3, options);
  }
  AT_LEAST_ONE_SEP4(options) {
    this.atLeastOneSepFirstInternal(4, options);
  }
  AT_LEAST_ONE_SEP5(options) {
    this.atLeastOneSepFirstInternal(5, options);
  }
  AT_LEAST_ONE_SEP6(options) {
    this.atLeastOneSepFirstInternal(6, options);
  }
  AT_LEAST_ONE_SEP7(options) {
    this.atLeastOneSepFirstInternal(7, options);
  }
  AT_LEAST_ONE_SEP8(options) {
    this.atLeastOneSepFirstInternal(8, options);
  }
  AT_LEAST_ONE_SEP9(options) {
    this.atLeastOneSepFirstInternal(9, options);
  }
  RULE(name, implementation, config = DEFAULT_RULE_CONFIG) {
    if (this.definedRulesNames.includes(name)) {
      const errMsg = defaultGrammarValidatorErrorProvider.buildDuplicateRuleNameError({
        topLevelRule: name,
        grammarName: this.className
      });
      const error = {
        message: errMsg,
        type: ParserDefinitionErrorType.DUPLICATE_RULE_NAME,
        ruleName: name
      };
      this.definitionErrors.push(error);
    }
    this.definedRulesNames.push(name);
    const ruleImplementation = this.defineRule(name, implementation, config);
    this[name] = ruleImplementation;
    return ruleImplementation;
  }
  OVERRIDE_RULE(name, impl, config = DEFAULT_RULE_CONFIG) {
    const ruleErrors = validateRuleIsOverridden(name, this.definedRulesNames, this.className);
    this.definitionErrors = this.definitionErrors.concat(ruleErrors);
    const ruleImplementation = this.defineRule(name, impl, config);
    this[name] = ruleImplementation;
    return ruleImplementation;
  }
  BACKTRACK(grammarRule, args) {
    var _a;
    const ruleToCall = (_a = grammarRule.coreRule) !== null && _a !== void 0 ? _a : grammarRule;
    return function() {
      this.isBackTrackingStack.push(1);
      const orgState = this.saveRecogState();
      try {
        ruleToCall.apply(this, args);
        return true;
      } catch (e) {
        if (isRecognitionException(e)) {
          return false;
        } else {
          throw e;
        }
      } finally {
        this.reloadRecogState(orgState);
        this.isBackTrackingStack.pop();
      }
    };
  }
  // GAST export APIs
  getGAstProductions() {
    return this.gastProductionsCache;
  }
  getSerializedGastProductions() {
    return serializeGrammar(Object.values(this.gastProductionsCache));
  }
};

// node_modules/chevrotain/lib/src/parse/parser/traits/recognizer_engine.js
var RecognizerEngine = class {
  initRecognizerEngine(tokenVocabulary, config) {
    this.className = this.constructor.name;
    this.shortRuleNameToFull = [];
    this.fullRuleNameToShort = {};
    this.ruleShortNameIdx = 0;
    this.tokenMatcher = tokenStructuredMatcherNoCategories;
    this.subruleIdx = 0;
    this.currRuleShortName = -1;
    this.definedRulesNames = [];
    this.tokensMap = {};
    this.isBackTrackingStack = [];
    this.RULE_STACK = [];
    this.RULE_STACK_IDX = -1;
    this.RULE_OCCURRENCE_STACK = [];
    this.RULE_OCCURRENCE_STACK_IDX = -1;
    this.gastProductionsCache = {};
    if (Object.hasOwn(config, "serializedGrammar")) {
      throw Error("The Parser's configuration can no longer contain a <serializedGrammar> property.\n	See: https://chevrotain.io/docs/changes/BREAKING_CHANGES.html#_6-0-0\n	For Further details.");
    }
    if (Array.isArray(tokenVocabulary)) {
      if (tokenVocabulary.length === 0) {
        throw Error("A Token Vocabulary cannot be empty.\n	Note that the first argument for the parser constructor\n	is no longer a Token vector (since v4.0).");
      }
      if (typeof tokenVocabulary[0].startOffset === "number") {
        throw Error("The Parser constructor no longer accepts a token vector as the first argument.\n	See: https://chevrotain.io/docs/changes/BREAKING_CHANGES.html#_4-0-0\n	For Further details.");
      }
    }
    if (Array.isArray(tokenVocabulary)) {
      this.tokensMap = tokenVocabulary.reduce((acc, tokType) => {
        acc[tokType.name] = tokType;
        return acc;
      }, {});
    } else if (Object.hasOwn(tokenVocabulary, "modes") && Object.values(tokenVocabulary.modes).flat().every(isTokenType)) {
      const allTokenTypes2 = Object.values(tokenVocabulary.modes).flat();
      const uniqueTokens = [...new Set(allTokenTypes2)];
      this.tokensMap = uniqueTokens.reduce((acc, tokType) => {
        acc[tokType.name] = tokType;
        return acc;
      }, {});
    } else if (typeof tokenVocabulary === "object" && tokenVocabulary !== null) {
      this.tokensMap = Object.assign({}, tokenVocabulary);
    } else {
      throw new Error("<tokensDictionary> argument must be An Array of Token constructors, A dictionary of Token constructors or an IMultiModeLexerDefinition");
    }
    this.tokensMap["EOF"] = EOF;
    const allTokenTypes = Object.hasOwn(tokenVocabulary, "modes") ? Object.values(tokenVocabulary.modes).flat() : Object.values(tokenVocabulary);
    const noTokenCategoriesUsed = allTokenTypes.every(
      // intentional "==" to also cover "undefined"
      (tokenConstructor) => {
        var _a;
        return ((_a = tokenConstructor.categoryMatches) === null || _a === void 0 ? void 0 : _a.length) == 0;
      }
    );
    this.tokenMatcher = noTokenCategoriesUsed ? tokenStructuredMatcherNoCategories : tokenStructuredMatcher;
    augmentTokenTypes(Object.values(this.tokensMap));
  }
  defineRule(ruleName, impl, config) {
    if (this.selfAnalysisDone) {
      throw Error(`Grammar rule <${ruleName}> may not be defined after the 'performSelfAnalysis' method has been called'
Make sure that all grammar rule definitions are done before 'performSelfAnalysis' is called.`);
    }
    const resyncEnabled = Object.hasOwn(config, "resyncEnabled") ? config.resyncEnabled : DEFAULT_RULE_CONFIG.resyncEnabled;
    const recoveryValueFunc = Object.hasOwn(config, "recoveryValueFunc") ? config.recoveryValueFunc : DEFAULT_RULE_CONFIG.recoveryValueFunc;
    const shortName = this.ruleShortNameIdx++;
    this.shortRuleNameToFull[shortName] = ruleName;
    this.fullRuleNameToShort[ruleName] = shortName;
    let coreRuleFunction;
    if (this.outputCst === true) {
      coreRuleFunction = function invokeRuleWithTry(...args) {
        try {
          this.ruleInvocationStateUpdate(shortName, ruleName, this.subruleIdx);
          impl.apply(this, args);
          const cst = this.CST_STACK[this.CST_STACK.length - 1];
          this.cstPostRule(cst);
          return cst;
        } catch (e) {
          return this.invokeRuleCatch(e, resyncEnabled, recoveryValueFunc);
        } finally {
          this.ruleFinallyStateUpdate();
        }
      };
    } else {
      coreRuleFunction = function invokeRuleWithTryCst(...args) {
        try {
          this.ruleInvocationStateUpdate(shortName, ruleName, this.subruleIdx);
          return impl.apply(this, args);
        } catch (e) {
          return this.invokeRuleCatch(e, resyncEnabled, recoveryValueFunc);
        } finally {
          this.ruleFinallyStateUpdate();
        }
      };
    }
    const rootRuleFunction = function rootRule(...args) {
      this.onBeforeParse(ruleName);
      try {
        return coreRuleFunction.apply(this, args);
      } finally {
        this.onAfterParse(ruleName);
      }
    };
    const wrappedGrammarRule = Object.assign(rootRuleFunction, { ruleName, originalGrammarAction: impl, coreRule: coreRuleFunction });
    return wrappedGrammarRule;
  }
  invokeRuleCatch(e, resyncEnabledConfig, recoveryValueFunc) {
    const isFirstInvokedRule = this.RULE_STACK_IDX === 0;
    const reSyncEnabled = resyncEnabledConfig && !this.isBackTracking() && this.recoveryEnabled;
    if (isRecognitionException(e)) {
      const recogError = e;
      if (reSyncEnabled) {
        const reSyncTokType = this.findReSyncTokenType();
        if (this.isInCurrentRuleReSyncSet(reSyncTokType)) {
          recogError.resyncedTokens = this.reSyncTo(reSyncTokType);
          if (this.outputCst) {
            const partialCstResult = this.CST_STACK[this.CST_STACK.length - 1];
            partialCstResult.recoveredNode = true;
            return partialCstResult;
          } else {
            return recoveryValueFunc(e);
          }
        } else {
          if (this.outputCst) {
            const partialCstResult = this.CST_STACK[this.CST_STACK.length - 1];
            partialCstResult.recoveredNode = true;
            recogError.partialCstResult = partialCstResult;
          }
          throw recogError;
        }
      } else if (isFirstInvokedRule) {
        this.moveToTerminatedState();
        return recoveryValueFunc(e);
      } else {
        throw recogError;
      }
    } else {
      throw e;
    }
  }
  // Implementation of parsing DSL
  optionInternal(actionORMethodDef, occurrence) {
    const key = OPTION_IDX | occurrence;
    return this.optionInternalLogic(actionORMethodDef, occurrence, key);
  }
  optionInternalLogic(actionORMethodDef, occurrence, key) {
    let lookAheadFunc = this.currRuleLookaheadFuncs[key];
    let action;
    if (typeof actionORMethodDef !== "function") {
      action = actionORMethodDef.DEF;
      const predicate = actionORMethodDef.GATE;
      if (predicate !== void 0) {
        const orgLookaheadFunction = lookAheadFunc;
        lookAheadFunc = () => {
          return predicate.call(this) && orgLookaheadFunction.call(this);
        };
      }
    } else {
      action = actionORMethodDef;
    }
    if (lookAheadFunc.call(this) === true) {
      return action.call(this);
    }
    return void 0;
  }
  atLeastOneInternal(prodOccurrence, actionORMethodDef) {
    const key = AT_LEAST_ONE_IDX | prodOccurrence;
    return this.atLeastOneInternalLogic(prodOccurrence, actionORMethodDef, key);
  }
  atLeastOneInternalLogic(prodOccurrence, actionORMethodDef, key) {
    let lookAheadFunc = this.currRuleLookaheadFuncs[key];
    let action;
    if (typeof actionORMethodDef !== "function") {
      action = actionORMethodDef.DEF;
      const predicate = actionORMethodDef.GATE;
      if (predicate !== void 0) {
        const orgLookaheadFunction = lookAheadFunc;
        lookAheadFunc = () => {
          return predicate.call(this) && orgLookaheadFunction.call(this);
        };
      }
    } else {
      action = actionORMethodDef;
    }
    if (lookAheadFunc.call(this) === true) {
      let notStuck = this.doSingleRepetition(action);
      while (lookAheadFunc.call(this) === true && notStuck === true) {
        notStuck = this.doSingleRepetition(action);
      }
    } else {
      throw this.raiseEarlyExitException(prodOccurrence, PROD_TYPE.REPETITION_MANDATORY, actionORMethodDef.ERR_MSG);
    }
    this.attemptInRepetitionRecovery(this.atLeastOneInternal, [prodOccurrence, actionORMethodDef], lookAheadFunc, AT_LEAST_ONE_IDX, prodOccurrence, NextTerminalAfterAtLeastOneWalker);
  }
  atLeastOneSepFirstInternal(prodOccurrence, options) {
    const key = AT_LEAST_ONE_SEP_IDX | prodOccurrence;
    this.atLeastOneSepFirstInternalLogic(prodOccurrence, options, key);
  }
  atLeastOneSepFirstInternalLogic(prodOccurrence, options, key) {
    const action = options.DEF;
    const separator = options.SEP;
    const firstIterationLookaheadFunc = this.currRuleLookaheadFuncs[key];
    if (firstIterationLookaheadFunc.call(this) === true) {
      action.call(this);
      const separatorLookAheadFunc = () => {
        return this.tokenMatcher(this.LA_FAST(1), separator);
      };
      while (this.tokenMatcher(this.LA_FAST(1), separator) === true) {
        this.CONSUME(separator);
        action.call(this);
      }
      this.attemptInRepetitionRecovery(this.repetitionSepSecondInternal, [
        prodOccurrence,
        separator,
        separatorLookAheadFunc,
        action,
        NextTerminalAfterAtLeastOneSepWalker
      ], separatorLookAheadFunc, AT_LEAST_ONE_SEP_IDX, prodOccurrence, NextTerminalAfterAtLeastOneSepWalker);
    } else {
      throw this.raiseEarlyExitException(prodOccurrence, PROD_TYPE.REPETITION_MANDATORY_WITH_SEPARATOR, options.ERR_MSG);
    }
  }
  manyInternal(prodOccurrence, actionORMethodDef) {
    const key = MANY_IDX | prodOccurrence;
    return this.manyInternalLogic(prodOccurrence, actionORMethodDef, key);
  }
  manyInternalLogic(prodOccurrence, actionORMethodDef, key) {
    let lookaheadFunction = this.currRuleLookaheadFuncs[key];
    let action;
    if (typeof actionORMethodDef !== "function") {
      action = actionORMethodDef.DEF;
      const predicate = actionORMethodDef.GATE;
      if (predicate !== void 0) {
        const orgLookaheadFunction = lookaheadFunction;
        lookaheadFunction = () => {
          return predicate.call(this) && orgLookaheadFunction.call(this);
        };
      }
    } else {
      action = actionORMethodDef;
    }
    let notStuck = true;
    while (lookaheadFunction.call(this) === true && notStuck === true) {
      notStuck = this.doSingleRepetition(action);
    }
    this.attemptInRepetitionRecovery(
      this.manyInternal,
      [prodOccurrence, actionORMethodDef],
      lookaheadFunction,
      MANY_IDX,
      prodOccurrence,
      NextTerminalAfterManyWalker,
      // The notStuck parameter is only relevant when "attemptInRepetitionRecovery"
      // is invoked from manyInternal, in the MANY_SEP case and AT_LEAST_ONE[_SEP]
      // An infinite loop cannot occur as:
      // - Either the lookahead is guaranteed to consume something (Single Token Separator)
      // - AT_LEAST_ONE by definition is guaranteed to consume something (or error out).
      notStuck
    );
  }
  manySepFirstInternal(prodOccurrence, options) {
    const key = MANY_SEP_IDX | prodOccurrence;
    this.manySepFirstInternalLogic(prodOccurrence, options, key);
  }
  manySepFirstInternalLogic(prodOccurrence, options, key) {
    const action = options.DEF;
    const separator = options.SEP;
    const firstIterationLaFunc = this.currRuleLookaheadFuncs[key];
    if (firstIterationLaFunc.call(this) === true) {
      action.call(this);
      const separatorLookAheadFunc = () => {
        return this.tokenMatcher(this.LA_FAST(1), separator);
      };
      while (this.tokenMatcher(this.LA_FAST(1), separator) === true) {
        this.CONSUME(separator);
        action.call(this);
      }
      this.attemptInRepetitionRecovery(this.repetitionSepSecondInternal, [
        prodOccurrence,
        separator,
        separatorLookAheadFunc,
        action,
        NextTerminalAfterManySepWalker
      ], separatorLookAheadFunc, MANY_SEP_IDX, prodOccurrence, NextTerminalAfterManySepWalker);
    }
  }
  repetitionSepSecondInternal(prodOccurrence, separator, separatorLookAheadFunc, action, nextTerminalAfterWalker) {
    while (separatorLookAheadFunc()) {
      this.CONSUME(separator);
      action.call(this);
    }
    this.attemptInRepetitionRecovery(this.repetitionSepSecondInternal, [
      prodOccurrence,
      separator,
      separatorLookAheadFunc,
      action,
      nextTerminalAfterWalker
    ], separatorLookAheadFunc, AT_LEAST_ONE_SEP_IDX, prodOccurrence, nextTerminalAfterWalker);
  }
  doSingleRepetition(action) {
    const beforeIteration = this.getLexerPosition();
    action.call(this);
    const afterIteration = this.getLexerPosition();
    return afterIteration > beforeIteration;
  }
  orInternal(altsOrOpts, occurrence) {
    const key = OR_IDX | occurrence;
    const alts = Array.isArray(altsOrOpts) ? altsOrOpts : altsOrOpts.DEF;
    const laFunc = this.currRuleLookaheadFuncs[key];
    const altIdxToTake = laFunc.call(this, alts);
    if (altIdxToTake !== void 0) {
      const chosenAlternative = alts[altIdxToTake];
      return chosenAlternative.ALT.call(this);
    }
    this.raiseNoAltException(occurrence, altsOrOpts.ERR_MSG);
  }
  ruleFinallyStateUpdate() {
    this.RULE_STACK_IDX--;
    this.RULE_OCCURRENCE_STACK_IDX--;
    if (this.RULE_STACK_IDX >= 0) {
      this.currRuleShortName = this.RULE_STACK[this.RULE_STACK_IDX];
      this.currRuleLookaheadFuncs = this.lookAheadFuncsCache[this.currRuleShortName];
    }
    this.cstFinallyStateUpdate();
  }
  subruleInternal(ruleToCall, idx, options) {
    let ruleResult;
    try {
      const args = options !== void 0 ? options.ARGS : void 0;
      this.subruleIdx = idx;
      ruleResult = ruleToCall.coreRule.apply(this, args);
      this.cstPostNonTerminal(ruleResult, options !== void 0 && options.LABEL !== void 0 ? options.LABEL : ruleToCall.ruleName);
      return ruleResult;
    } catch (e) {
      throw this.subruleInternalError(e, options, ruleToCall.ruleName);
    }
  }
  subruleInternalError(e, options, ruleName) {
    if (isRecognitionException(e) && e.partialCstResult !== void 0) {
      this.cstPostNonTerminal(e.partialCstResult, options !== void 0 && options.LABEL !== void 0 ? options.LABEL : ruleName);
      delete e.partialCstResult;
    }
    throw e;
  }
  consumeInternal(tokType, idx, options) {
    let consumedToken;
    try {
      const nextToken = this.LA_FAST(1);
      if (this.tokenMatcher(nextToken, tokType) === true) {
        this.consumeToken();
        consumedToken = nextToken;
      } else {
        this.consumeInternalError(tokType, nextToken, options);
      }
    } catch (eFromConsumption) {
      consumedToken = this.consumeInternalRecovery(tokType, idx, eFromConsumption);
    }
    this.cstPostTerminal(options !== void 0 && options.LABEL !== void 0 ? options.LABEL : tokType.name, consumedToken);
    return consumedToken;
  }
  consumeInternalError(tokType, nextToken, options) {
    let msg;
    const previousToken = this.LA(0);
    if (options !== void 0 && options.ERR_MSG) {
      msg = options.ERR_MSG;
    } else {
      msg = this.errorMessageProvider.buildMismatchTokenMessage({
        expected: tokType,
        actual: nextToken,
        previous: previousToken,
        ruleName: this.getCurrRuleFullName()
      });
    }
    throw this.SAVE_ERROR(new MismatchedTokenException(msg, nextToken, previousToken));
  }
  consumeInternalRecovery(tokType, idx, eFromConsumption) {
    if (this.recoveryEnabled && // TODO: more robust checking of the exception type. Perhaps Typescript extending expressions?
    eFromConsumption.name === "MismatchedTokenException" && !this.isBackTracking()) {
      const follows = this.getFollowsForInRuleRecovery(tokType, idx);
      try {
        return this.tryInRuleRecovery(tokType, follows);
      } catch (eFromInRuleRecovery) {
        if (eFromInRuleRecovery.name === IN_RULE_RECOVERY_EXCEPTION) {
          throw eFromConsumption;
        } else {
          throw eFromInRuleRecovery;
        }
      }
    } else {
      throw eFromConsumption;
    }
  }
  saveRecogState() {
    const savedErrors = this.errors;
    const savedRuleStack = this.RULE_STACK.slice(0, this.RULE_STACK_IDX + 1);
    return {
      errors: savedErrors,
      lexerState: this.exportLexerState(),
      RULE_STACK: savedRuleStack,
      CST_STACK: this.CST_STACK
    };
  }
  reloadRecogState(newState) {
    this.errors = newState.errors;
    this.importLexerState(newState.lexerState);
    const saved = newState.RULE_STACK;
    for (let i = 0; i < saved.length; i++) {
      this.RULE_STACK[i] = saved[i];
    }
    this.RULE_STACK_IDX = saved.length - 1;
    if (this.RULE_STACK_IDX >= 0) {
      this.currRuleShortName = this.RULE_STACK[this.RULE_STACK_IDX];
      this.currRuleLookaheadFuncs = this.lookAheadFuncsCache[this.currRuleShortName];
    }
  }
  ruleInvocationStateUpdate(shortName, fullName, idxInCallingRule) {
    this.RULE_OCCURRENCE_STACK[++this.RULE_OCCURRENCE_STACK_IDX] = idxInCallingRule;
    this.RULE_STACK[++this.RULE_STACK_IDX] = shortName;
    this.currRuleShortName = shortName;
    this.currRuleLookaheadFuncs = this.lookAheadFuncsCache[shortName];
    this.cstInvocationStateUpdate(fullName);
  }
  isBackTracking() {
    return this.isBackTrackingStack.length !== 0;
  }
  getCurrRuleFullName() {
    const shortName = this.currRuleShortName;
    return this.shortRuleNameToFull[shortName];
  }
  shortRuleNameToFullName(shortName) {
    return this.shortRuleNameToFull[shortName];
  }
  isAtEndOfInput() {
    return this.tokenMatcher(this.LA(1), EOF);
  }
  reset() {
    this.resetLexerState();
    this.subruleIdx = 0;
    this.currRuleShortName = -1;
    this.currRuleLookaheadFuncs = [];
    this.isBackTrackingStack = [];
    this.errors = [];
    this.RULE_STACK_IDX = -1;
    this.RULE_OCCURRENCE_STACK_IDX = -1;
    this.CST_STACK = [];
  }
  /**
   * Hook called before the root-level parsing rule is invoked.
   * This is only called when a rule is invoked directly by the consumer
   * (e.g., `parser.json()`), not when invoked as a sub-rule via SUBRULE.
   *
   * Override this method to perform actions before parsing begins.
   * The default implementation is a no-op.
   *
   * @param ruleName - The name of the root rule being invoked.
   */
  onBeforeParse(ruleName) {
    for (let i = 0; i < this.maxLookahead + 1; i++) {
      this.tokVector.push(END_OF_FILE);
    }
  }
  /**
   * Hook called after the root-level parsing rule has completed (or thrown).
   * This is only called when a rule is invoked directly by the consumer
   * (e.g., `parser.json()`), not when invoked as a sub-rule via SUBRULE.
   *
   * This hook is called in a `finally` block, so it executes regardless of
   * whether parsing succeeded or threw an error.
   *
   * Override this method to perform actions after parsing completes.
   * The default implementation is a no-op.
   *
   * @param ruleName - The name of the root rule that was invoked.
   */
  onAfterParse(ruleName) {
    if (this.isAtEndOfInput() === false) {
      const firstRedundantTok = this.LA(1);
      const errMsg = this.errorMessageProvider.buildNotAllInputParsedMessage({
        firstRedundant: firstRedundantTok,
        ruleName: this.getCurrRuleFullName()
      });
      this.SAVE_ERROR(new NotAllInputParsedException(errMsg, firstRedundantTok));
    }
    while (this.tokVector.at(-1) === END_OF_FILE) {
      this.tokVector.pop();
    }
  }
};

// node_modules/chevrotain/lib/src/parse/parser/traits/error_handler.js
var ErrorHandler = class {
  initErrorHandler(config) {
    this._errors = [];
    this.lookaheadPathsForErrorsCache = /* @__PURE__ */ new Map();
    this.errorMessageProvider = Object.hasOwn(config, "errorMessageProvider") ? config.errorMessageProvider : DEFAULT_PARSER_CONFIG.errorMessageProvider;
  }
  SAVE_ERROR(error) {
    if (isRecognitionException(error)) {
      error.context = {
        ruleStack: this.getHumanReadableRuleStack(),
        ruleOccurrenceStack: this.RULE_OCCURRENCE_STACK.slice(0, this.RULE_OCCURRENCE_STACK_IDX + 1)
      };
      this._errors.push(error);
      return error;
    } else {
      throw Error("Trying to save an Error which is not a RecognitionException");
    }
  }
  get errors() {
    return [...this._errors];
  }
  set errors(newErrors) {
    this._errors = newErrors;
  }
  getLookaheadPathsForError(ruleName, occurrence, prodType) {
    const cacheKey = `${prodType}_${occurrence}_${ruleName}`;
    let paths = this.lookaheadPathsForErrorsCache.get(cacheKey);
    if (paths === void 0) {
      const ruleGrammar = this.getGAstProductions()[ruleName];
      paths = prodType === PROD_TYPE.ALTERNATION ? getLookaheadPathsForOr(occurrence, ruleGrammar, this.maxLookahead) : getLookaheadPathsForOptionalProd(occurrence, ruleGrammar, prodType, this.maxLookahead);
      this.lookaheadPathsForErrorsCache.set(cacheKey, paths);
    }
    return paths;
  }
  raiseEarlyExitException(occurrence, prodType, userDefinedErrMsg) {
    const ruleName = this.getCurrRuleFullName();
    const lookAheadPathsPerAlternative = this.getLookaheadPathsForError(ruleName, occurrence, prodType);
    const insideProdPaths = lookAheadPathsPerAlternative[0];
    const actualTokens = [];
    for (let i = 1; i <= this.maxLookahead; i++) {
      actualTokens.push(this.LA(i));
    }
    const msg = this.errorMessageProvider.buildEarlyExitMessage({
      expectedIterationPaths: insideProdPaths,
      actual: actualTokens,
      previous: this.LA(0),
      customUserDescription: userDefinedErrMsg,
      ruleName
    });
    throw this.SAVE_ERROR(new EarlyExitException(msg, this.LA(1), this.LA(0)));
  }
  raiseNoAltException(occurrence, errMsgTypes) {
    const ruleName = this.getCurrRuleFullName();
    const lookAheadPathsPerAlternative = this.getLookaheadPathsForError(ruleName, occurrence, PROD_TYPE.ALTERNATION);
    const actualTokens = [];
    for (let i = 1; i <= this.maxLookahead; i++) {
      actualTokens.push(this.LA(i));
    }
    const previousToken = this.LA(0);
    const errMsg = this.errorMessageProvider.buildNoViableAltMessage({
      expectedPathsPerAlt: lookAheadPathsPerAlternative,
      actual: actualTokens,
      previous: previousToken,
      customUserDescription: errMsgTypes,
      ruleName
    });
    throw this.SAVE_ERROR(new NoViableAltException(errMsg, this.LA(1), previousToken));
  }
};

// node_modules/chevrotain/lib/src/parse/parser/traits/gast_recorder.js
var RECORDING_NULL_OBJECT = {
  description: "This Object indicates the Parser is during Recording Phase"
};
Object.freeze(RECORDING_NULL_OBJECT);
var HANDLE_SEPARATOR = true;
var MAX_METHOD_IDX = 255;
var RFT = createToken({ name: "RECORDING_PHASE_TOKEN", pattern: Lexer.NA });
augmentTokenTypes([RFT]);
var RECORDING_PHASE_TOKEN = createTokenInstance(
  RFT,
  "This IToken indicates the Parser is in Recording Phase\n	See: https://chevrotain.io/docs/guide/internals.html#grammar-recording for details",
  // Negative positions are less likely to cause errors if the output of LA or CONSUME
  // is incorrectly used during the recording phase.
  -1,
  -1,
  -1,
  -1,
  -1,
  -1
);
Object.freeze(RECORDING_PHASE_TOKEN);
var RECORDING_PHASE_CSTNODE = {
  name: "This CSTNode indicates the Parser is in Recording Phase\n	See: https://chevrotain.io/docs/guide/internals.html#grammar-recording for details",
  children: {}
};
var GastRecorder = class {
  initGastRecorder(config) {
    this.recordingProdStack = [];
    this.RECORDING_PHASE = false;
  }
  enableRecording() {
    this.RECORDING_PHASE = true;
    this.TRACE_INIT("Enable Recording", () => {
      for (let i = 0; i < 10; i++) {
        const idx = i > 0 ? i : "";
        this[`CONSUME${idx}`] = function(arg1, arg2) {
          return this.consumeInternalRecord(arg1, i, arg2);
        };
        this[`SUBRULE${idx}`] = function(arg1, arg2) {
          return this.subruleInternalRecord(arg1, i, arg2);
        };
        this[`OPTION${idx}`] = function(arg1) {
          return this.optionInternalRecord(arg1, i);
        };
        this[`OR${idx}`] = function(arg1) {
          return this.orInternalRecord(arg1, i);
        };
        this[`MANY${idx}`] = function(arg1) {
          this.manyInternalRecord(i, arg1);
        };
        this[`MANY_SEP${idx}`] = function(arg1) {
          this.manySepFirstInternalRecord(i, arg1);
        };
        this[`AT_LEAST_ONE${idx}`] = function(arg1) {
          this.atLeastOneInternalRecord(i, arg1);
        };
        this[`AT_LEAST_ONE_SEP${idx}`] = function(arg1) {
          this.atLeastOneSepFirstInternalRecord(i, arg1);
        };
      }
      this[`consume`] = function(idx, arg1, arg2) {
        return this.consumeInternalRecord(arg1, idx, arg2);
      };
      this[`subrule`] = function(idx, arg1, arg2) {
        return this.subruleInternalRecord(arg1, idx, arg2);
      };
      this[`option`] = function(idx, arg1) {
        return this.optionInternalRecord(arg1, idx);
      };
      this[`or`] = function(idx, arg1) {
        return this.orInternalRecord(arg1, idx);
      };
      this[`many`] = function(idx, arg1) {
        this.manyInternalRecord(idx, arg1);
      };
      this[`atLeastOne`] = function(idx, arg1) {
        this.atLeastOneInternalRecord(idx, arg1);
      };
      this.ACTION = this.ACTION_RECORD;
      this.BACKTRACK = this.BACKTRACK_RECORD;
      this.LA = this.LA_RECORD;
    });
  }
  disableRecording() {
    this.RECORDING_PHASE = false;
    this.TRACE_INIT("Deleting Recording methods", () => {
      const that = this;
      for (let i = 0; i < 10; i++) {
        const idx = i > 0 ? i : "";
        delete that[`CONSUME${idx}`];
        delete that[`SUBRULE${idx}`];
        delete that[`OPTION${idx}`];
        delete that[`OR${idx}`];
        delete that[`MANY${idx}`];
        delete that[`MANY_SEP${idx}`];
        delete that[`AT_LEAST_ONE${idx}`];
        delete that[`AT_LEAST_ONE_SEP${idx}`];
      }
      delete that[`consume`];
      delete that[`subrule`];
      delete that[`option`];
      delete that[`or`];
      delete that[`many`];
      delete that[`atLeastOne`];
      delete that.ACTION;
      delete that.BACKTRACK;
      delete that.LA;
    });
  }
  //   Parser methods are called inside an ACTION?
  //   Maybe try/catch/finally on ACTIONS while disabling the recorders state changes?
  // @ts-expect-error -- noop place holder
  ACTION_RECORD(impl) {
  }
  // Executing backtracking logic will break our recording logic assumptions
  BACKTRACK_RECORD(grammarRule, args) {
    return () => true;
  }
  // LA is part of the official API and may be used for custom lookahead logic
  // by end users who may forget to wrap it in ACTION or inside a GATE
  LA_RECORD(howMuch) {
    return END_OF_FILE;
  }
  topLevelRuleRecord(name, def) {
    try {
      const newTopLevelRule = new Rule({ definition: [], name });
      newTopLevelRule.name = name;
      this.recordingProdStack.push(newTopLevelRule);
      def.call(this);
      this.recordingProdStack.pop();
      return newTopLevelRule;
    } catch (originalError) {
      if (originalError.KNOWN_RECORDER_ERROR !== true) {
        try {
          originalError.message = originalError.message + '\n	 This error was thrown during the "grammar recording phase" For more info see:\n	https://chevrotain.io/docs/guide/internals.html#grammar-recording';
        } catch (mutabilityError) {
          throw originalError;
        }
      }
      throw originalError;
    }
  }
  // Implementation of parsing DSL
  optionInternalRecord(actionORMethodDef, occurrence) {
    return recordProd.call(this, Option, actionORMethodDef, occurrence);
  }
  atLeastOneInternalRecord(occurrence, actionORMethodDef) {
    recordProd.call(this, RepetitionMandatory, actionORMethodDef, occurrence);
  }
  atLeastOneSepFirstInternalRecord(occurrence, options) {
    recordProd.call(this, RepetitionMandatoryWithSeparator, options, occurrence, HANDLE_SEPARATOR);
  }
  manyInternalRecord(occurrence, actionORMethodDef) {
    recordProd.call(this, Repetition, actionORMethodDef, occurrence);
  }
  manySepFirstInternalRecord(occurrence, options) {
    recordProd.call(this, RepetitionWithSeparator, options, occurrence, HANDLE_SEPARATOR);
  }
  orInternalRecord(altsOrOpts, occurrence) {
    return recordOrProd.call(this, altsOrOpts, occurrence);
  }
  subruleInternalRecord(ruleToCall, occurrence, options) {
    assertMethodIdxIsValid(occurrence);
    if (!ruleToCall || !Object.hasOwn(ruleToCall, "ruleName")) {
      const error = new Error(`<SUBRULE${getIdxSuffix(occurrence)}> argument is invalid expecting a Parser method reference but got: <${JSON.stringify(ruleToCall)}>
 inside top level rule: <${this.recordingProdStack[0].name}>`);
      error.KNOWN_RECORDER_ERROR = true;
      throw error;
    }
    const prevProd = this.recordingProdStack.at(-1);
    const ruleName = ruleToCall.ruleName;
    const newNoneTerminal = new NonTerminal({
      idx: occurrence,
      nonTerminalName: ruleName,
      label: options === null || options === void 0 ? void 0 : options.LABEL,
      // The resolving of the `referencedRule` property will be done once all the Rule's GASTs have been created
      referencedRule: void 0
    });
    prevProd.definition.push(newNoneTerminal);
    return this.outputCst ? RECORDING_PHASE_CSTNODE : RECORDING_NULL_OBJECT;
  }
  consumeInternalRecord(tokType, occurrence, options) {
    assertMethodIdxIsValid(occurrence);
    if (!hasShortKeyProperty(tokType)) {
      const error = new Error(`<CONSUME${getIdxSuffix(occurrence)}> argument is invalid expecting a TokenType reference but got: <${JSON.stringify(tokType)}>
 inside top level rule: <${this.recordingProdStack[0].name}>`);
      error.KNOWN_RECORDER_ERROR = true;
      throw error;
    }
    const prevProd = this.recordingProdStack.at(-1);
    const newNoneTerminal = new Terminal({
      idx: occurrence,
      terminalType: tokType,
      label: options === null || options === void 0 ? void 0 : options.LABEL
    });
    prevProd.definition.push(newNoneTerminal);
    return RECORDING_PHASE_TOKEN;
  }
};
function recordProd(prodConstructor, mainProdArg, occurrence, handleSep = false) {
  assertMethodIdxIsValid(occurrence);
  const prevProd = this.recordingProdStack.at(-1);
  const grammarAction = typeof mainProdArg === "function" ? mainProdArg : mainProdArg.DEF;
  const newProd = new prodConstructor({ definition: [], idx: occurrence });
  if (handleSep) {
    newProd.separator = mainProdArg.SEP;
  }
  if (Object.hasOwn(mainProdArg, "MAX_LOOKAHEAD")) {
    newProd.maxLookahead = mainProdArg.MAX_LOOKAHEAD;
  }
  this.recordingProdStack.push(newProd);
  grammarAction.call(this);
  prevProd.definition.push(newProd);
  this.recordingProdStack.pop();
  return RECORDING_NULL_OBJECT;
}
function recordOrProd(mainProdArg, occurrence) {
  assertMethodIdxIsValid(occurrence);
  const prevProd = this.recordingProdStack.at(-1);
  const hasOptions = Array.isArray(mainProdArg) === false;
  const alts = hasOptions === false ? mainProdArg : mainProdArg.DEF;
  const newOrProd = new Alternation({
    definition: [],
    idx: occurrence,
    ignoreAmbiguities: hasOptions && mainProdArg.IGNORE_AMBIGUITIES === true
  });
  if (Object.hasOwn(mainProdArg, "MAX_LOOKAHEAD")) {
    newOrProd.maxLookahead = mainProdArg.MAX_LOOKAHEAD;
  }
  const hasPredicates = alts.some((currAlt) => typeof currAlt.GATE === "function");
  newOrProd.hasPredicates = hasPredicates;
  prevProd.definition.push(newOrProd);
  alts.forEach((currAlt) => {
    const currAltFlat = new Alternative({ definition: [] });
    newOrProd.definition.push(currAltFlat);
    if (Object.hasOwn(currAlt, "IGNORE_AMBIGUITIES")) {
      currAltFlat.ignoreAmbiguities = currAlt.IGNORE_AMBIGUITIES;
    } else if (Object.hasOwn(currAlt, "GATE")) {
      currAltFlat.ignoreAmbiguities = true;
    }
    this.recordingProdStack.push(currAltFlat);
    currAlt.ALT.call(this);
    this.recordingProdStack.pop();
  });
  return RECORDING_NULL_OBJECT;
}
function getIdxSuffix(idx) {
  return idx === 0 ? "" : `${idx}`;
}
function assertMethodIdxIsValid(idx) {
  if (idx < 0 || idx > MAX_METHOD_IDX) {
    const error = new Error(
      // The stack trace will contain all the needed details
      `Invalid DSL Method idx value: <${idx}>
	Idx value must be a none negative value smaller than ${MAX_METHOD_IDX + 1}`
    );
    error.KNOWN_RECORDER_ERROR = true;
    throw error;
  }
}

// node_modules/chevrotain/lib/src/parse/parser/traits/perf_tracer.js
var PerformanceTracer = class {
  initPerformanceTracer(config) {
    if (Object.hasOwn(config, "traceInitPerf")) {
      const userTraceInitPerf = config.traceInitPerf;
      const traceIsNumber = typeof userTraceInitPerf === "number";
      this.traceInitMaxIdent = traceIsNumber ? userTraceInitPerf : Infinity;
      this.traceInitPerf = traceIsNumber ? userTraceInitPerf > 0 : userTraceInitPerf;
    } else {
      this.traceInitMaxIdent = 0;
      this.traceInitPerf = DEFAULT_PARSER_CONFIG.traceInitPerf;
    }
    this.traceInitIndent = -1;
  }
  TRACE_INIT(phaseDesc, phaseImpl) {
    if (this.traceInitPerf === true) {
      this.traceInitIndent++;
      const indent = new Array(this.traceInitIndent + 1).join("	");
      if (this.traceInitIndent < this.traceInitMaxIdent) {
        console.log(`${indent}--> <${phaseDesc}>`);
      }
      const { time, value } = timer(phaseImpl);
      const traceMethod = time > 10 ? console.warn : console.log;
      if (this.traceInitIndent < this.traceInitMaxIdent) {
        traceMethod(`${indent}<-- <${phaseDesc}> time: ${time}ms`);
      }
      this.traceInitIndent--;
      return value;
    } else {
      return phaseImpl();
    }
  }
};

// node_modules/chevrotain/lib/src/parse/parser/utils/apply_mixins.js
function applyMixins(derivedCtor, baseCtors) {
  baseCtors.forEach((baseCtor) => {
    const baseProto = baseCtor.prototype;
    Object.getOwnPropertyNames(baseProto).forEach((propName) => {
      if (propName === "constructor") {
        return;
      }
      const basePropDescriptor = Object.getOwnPropertyDescriptor(baseProto, propName);
      if (basePropDescriptor && (basePropDescriptor.get || basePropDescriptor.set)) {
        Object.defineProperty(derivedCtor.prototype, propName, basePropDescriptor);
      } else {
        derivedCtor.prototype[propName] = baseCtor.prototype[propName];
      }
    });
  });
}

// node_modules/chevrotain/lib/src/parse/parser/parser.js
var END_OF_FILE = createTokenInstance(EOF, "", -1, -1, -1, -1, -1, -1);
Object.freeze(END_OF_FILE);
var DEFAULT_PARSER_CONFIG = Object.freeze({
  recoveryEnabled: false,
  maxLookahead: 3,
  dynamicTokensEnabled: false,
  outputCst: true,
  errorMessageProvider: defaultParserErrorProvider,
  nodeLocationTracking: "none",
  traceInitPerf: false,
  skipValidations: false
});
var DEFAULT_RULE_CONFIG = Object.freeze({
  recoveryValueFunc: () => void 0,
  resyncEnabled: true
});
var ParserDefinitionErrorType;
(function(ParserDefinitionErrorType2) {
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["INVALID_RULE_NAME"] = 0] = "INVALID_RULE_NAME";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["DUPLICATE_RULE_NAME"] = 1] = "DUPLICATE_RULE_NAME";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["INVALID_RULE_OVERRIDE"] = 2] = "INVALID_RULE_OVERRIDE";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["DUPLICATE_PRODUCTIONS"] = 3] = "DUPLICATE_PRODUCTIONS";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["UNRESOLVED_SUBRULE_REF"] = 4] = "UNRESOLVED_SUBRULE_REF";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["LEFT_RECURSION"] = 5] = "LEFT_RECURSION";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["NONE_LAST_EMPTY_ALT"] = 6] = "NONE_LAST_EMPTY_ALT";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["AMBIGUOUS_ALTS"] = 7] = "AMBIGUOUS_ALTS";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["CONFLICT_TOKENS_RULES_NAMESPACE"] = 8] = "CONFLICT_TOKENS_RULES_NAMESPACE";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["INVALID_TOKEN_NAME"] = 9] = "INVALID_TOKEN_NAME";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["NO_NON_EMPTY_LOOKAHEAD"] = 10] = "NO_NON_EMPTY_LOOKAHEAD";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["AMBIGUOUS_PREFIX_ALTS"] = 11] = "AMBIGUOUS_PREFIX_ALTS";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["TOO_MANY_ALTS"] = 12] = "TOO_MANY_ALTS";
  ParserDefinitionErrorType2[ParserDefinitionErrorType2["CUSTOM_LOOKAHEAD_VALIDATION"] = 13] = "CUSTOM_LOOKAHEAD_VALIDATION";
})(ParserDefinitionErrorType || (ParserDefinitionErrorType = {}));
var Parser = class _Parser {
  /**
   *  @deprecated use the **instance** method with the same name instead
   */
  static performSelfAnalysis(parserInstance) {
    throw Error("The **static** `performSelfAnalysis` method has been deprecated.	\nUse the **instance** method with the same name instead.");
  }
  performSelfAnalysis() {
    this.TRACE_INIT("performSelfAnalysis", () => {
      let defErrorsMsgs;
      this.selfAnalysisDone = true;
      const className = this.className;
      this.TRACE_INIT("toFastProps", () => {
        toFastProperties(this);
      });
      this.TRACE_INIT("Grammar Recording", () => {
        try {
          this.enableRecording();
          this.definedRulesNames.forEach((currRuleName) => {
            const wrappedRule = this[currRuleName];
            const originalGrammarAction = wrappedRule["originalGrammarAction"];
            let recordedRuleGast;
            this.TRACE_INIT(`${currRuleName} Rule`, () => {
              recordedRuleGast = this.topLevelRuleRecord(currRuleName, originalGrammarAction);
            });
            this.gastProductionsCache[currRuleName] = recordedRuleGast;
          });
        } finally {
          this.disableRecording();
        }
      });
      let resolverErrors = [];
      this.TRACE_INIT("Grammar Resolving", () => {
        resolverErrors = resolveGrammar2({
          rules: Object.values(this.gastProductionsCache)
        });
        this.definitionErrors = this.definitionErrors.concat(resolverErrors);
      });
      this.TRACE_INIT("Grammar Validations", () => {
        if (resolverErrors.length === 0 && this.skipValidations === false) {
          const validationErrors = validateGrammar2({
            rules: Object.values(this.gastProductionsCache),
            tokenTypes: Object.values(this.tokensMap),
            errMsgProvider: defaultGrammarValidatorErrorProvider,
            grammarName: className
          });
          const lookaheadValidationErrors = validateLookahead({
            lookaheadStrategy: this.lookaheadStrategy,
            rules: Object.values(this.gastProductionsCache),
            tokenTypes: Object.values(this.tokensMap),
            grammarName: className
          });
          this.definitionErrors = this.definitionErrors.concat(validationErrors, lookaheadValidationErrors);
        }
      });
      if (this.definitionErrors.length === 0) {
        if (this.recoveryEnabled) {
          this.TRACE_INIT("computeAllProdsFollows", () => {
            const allFollows = computeAllProdsFollows(Object.values(this.gastProductionsCache));
            this.resyncFollows = allFollows;
          });
        }
        this.TRACE_INIT("ComputeLookaheadFunctions", () => {
          var _a, _b;
          (_b = (_a = this.lookaheadStrategy).initialize) === null || _b === void 0 ? void 0 : _b.call(_a, {
            rules: Object.values(this.gastProductionsCache)
          });
          this.preComputeLookaheadFunctions(Object.values(this.gastProductionsCache));
        });
      }
      if (!_Parser.DEFER_DEFINITION_ERRORS_HANDLING && this.definitionErrors.length !== 0) {
        defErrorsMsgs = this.definitionErrors.map((defError) => defError.message);
        throw new Error(`Parser Definition Errors detected:
 ${defErrorsMsgs.join("\n-------------------------------\n")}`);
      }
    });
  }
  constructor(tokenVocabulary, config) {
    this.definitionErrors = [];
    this.selfAnalysisDone = false;
    const that = this;
    that.initErrorHandler(config);
    that.initLexerAdapter();
    that.initLooksAhead(config);
    that.initRecognizerEngine(tokenVocabulary, config);
    that.initRecoverable(config);
    that.initTreeBuilder(config);
    that.initGastRecorder(config);
    that.initPerformanceTracer(config);
    if (Object.hasOwn(config, "ignoredIssues")) {
      throw new Error("The <ignoredIssues> IParserConfig property has been deprecated.\n	Please use the <IGNORE_AMBIGUITIES> flag on the relevant DSL method instead.\n	See: https://chevrotain.io/docs/guide/resolving_grammar_errors.html#IGNORING_AMBIGUITIES\n	For further details.");
    }
    this.skipValidations = Object.hasOwn(config, "skipValidations") ? config.skipValidations : DEFAULT_PARSER_CONFIG.skipValidations;
  }
};
Parser.DEFER_DEFINITION_ERRORS_HANDLING = false;
applyMixins(Parser, [
  Recoverable,
  LooksAhead,
  TreeBuilder,
  LexerAdapter,
  RecognizerEngine,
  RecognizerApi,
  ErrorHandler,
  GastRecorder,
  PerformanceTracer
]);
var CstParser = class extends Parser {
  constructor(tokenVocabulary, config = DEFAULT_PARSER_CONFIG) {
    const configClone = Object.assign({}, config);
    configClone.outputCst = true;
    super(tokenVocabulary, configClone);
  }
};

// src/dsl/lexer.ts
var Identifier = createToken({ name: "Identifier", pattern: /[a-zA-Z_][a-zA-Z0-9_]*/ });
function keyword(name, pattern) {
  return createToken({ name, pattern, longer_alt: Identifier });
}
var Forall = keyword("Forall", /forall/);
var Exists = keyword("Exists", /exists/);
var In = keyword("In", /in/);
var Where = keyword("Where", /where/);
var Implies = keyword("Implies", /implies/);
var And = keyword("And", /and/);
var Or = keyword("Or", /or/);
var Not = keyword("Not", /not|!/);
var True = keyword("True", /true/);
var False = keyword("False", /false/);
var Null = keyword("Null", /null/);
var IsEmpty = keyword("IsEmpty", /isEmpty/);
var Define = keyword("Define", /define/);
var Count = keyword("Count", /count/);
var Sum = keyword("Sum", /sum/);
var All = keyword("All", /all/);
var Any = keyword("Any", /any/);
var Children = keyword("Children", /children/);
var Parent = keyword("Parent", /parent/);
var Siblings = keyword("Siblings", /siblings/);
var ReachableBy = keyword("ReachableBy", /reachableBy/);
var PointingTo = keyword("PointingTo", /pointingTo/);
var Unique = keyword("Unique", /unique/);
var Equals = createToken({ name: "Equals", pattern: /==/ });
var NotEquals = createToken({ name: "NotEquals", pattern: /!=/ });
var LessOrEqual = createToken({ name: "LessOrEqual", pattern: /<=/ });
var GreaterOrEqual = createToken({ name: "GreaterOrEqual", pattern: />=/ });
var LessThan = createToken({ name: "LessThan", pattern: /</ });
var GreaterThan = createToken({ name: "GreaterThan", pattern: />/ });
var Arrow = createToken({ name: "Arrow", pattern: /->/ });
var DoubleArrow = createToken({ name: "DoubleArrow", pattern: /=>/ });
var Assign = createToken({ name: "Assign", pattern: /=(?!=)/ });
var Dot = createToken({ name: "Dot", pattern: /\./ });
var Comma = createToken({ name: "Comma", pattern: /,/ });
var Colon = createToken({ name: "Colon", pattern: /:/ });
var Semicolon = createToken({ name: "Semicolon", pattern: /;/ });
var LParen = createToken({ name: "LParen", pattern: /\(/ });
var RParen = createToken({ name: "RParen", pattern: /\)/ });
var LBracket = createToken({ name: "LBracket", pattern: /\[/ });
var RBracket = createToken({ name: "RBracket", pattern: /\]/ });
var LBrace = createToken({ name: "LBrace", pattern: /\{/ });
var RBrace = createToken({ name: "RBrace", pattern: /\}/ });
var At = createToken({ name: "At", pattern: /@/ });
var Hash = createToken({ name: "Hash", pattern: /#/ });
var Integer = createToken({ name: "Integer", pattern: /-?[0-9]+/ });
var Float = createToken({ name: "Float", pattern: /-?[0-9]+\.[0-9]+/ });
var StringLiteral = createToken({
  name: "StringLiteral",
  pattern: /"[^"]*"|'[^']*'/
});
var WhiteSpace = createToken({
  name: "WhiteSpace",
  pattern: /\s+/,
  group: Lexer.SKIPPED
});
var Comment = createToken({
  name: "Comment",
  pattern: /\/\/[^\n]*/,
  group: Lexer.SKIPPED
});
var BlockComment = createToken({
  name: "BlockComment",
  pattern: /\/\*[\s\S]*?\*\//,
  group: Lexer.SKIPPED
});
var baseTokens = [
  WhiteSpace,
  Comment,
  BlockComment,
  // Multi-char operators first
  Equals,
  NotEquals,
  LessOrEqual,
  GreaterOrEqual,
  DoubleArrow,
  Arrow,
  Assign,
  // Single-char operators
  LessThan,
  GreaterThan,
  Dot,
  Comma,
  Colon,
  Semicolon,
  LParen,
  RParen,
  LBracket,
  RBracket,
  LBrace,
  RBrace,
  At,
  Hash,
  // Literals (float before integer for proper matching)
  Float,
  Integer,
  StringLiteral,
  // Keywords (before Identifier)
  Forall,
  Exists,
  In,
  Where,
  Implies,
  And,
  Or,
  Not,
  True,
  False,
  Null,
  IsEmpty,
  Define,
  Count,
  Sum,
  All,
  Any,
  Children,
  Parent,
  Siblings,
  ReachableBy,
  PointingTo,
  Unique,
  // Identifier last
  Identifier
];
var defaultLexer = new Lexer(baseTokens);
var allTokens = baseTokens;

// src/dsl/parser.ts
var ConstraintParser = class extends CstParser {
  constructor() {
    super(allTokens);
    this.performSelfAnalysis();
  }
  constraint = this.RULE("constraint", () => {
    this.SUBRULE(this.impliesExpr);
  });
  impliesExpr = this.RULE("impliesExpr", () => {
    this.SUBRULE(this.orExpr, { LABEL: "lhs" });
    this.MANY(() => {
      this.CONSUME(Implies);
      this.SUBRULE2(this.orExpr, { LABEL: "rhs" });
    });
  });
  orExpr = this.RULE("orExpr", () => {
    this.SUBRULE(this.andExpr, { LABEL: "lhs" });
    this.MANY(() => {
      this.CONSUME(Or);
      this.SUBRULE2(this.andExpr, { LABEL: "rhs" });
    });
  });
  andExpr = this.RULE("andExpr", () => {
    this.SUBRULE(this.notExpr, { LABEL: "lhs" });
    this.MANY(() => {
      this.CONSUME(And);
      this.SUBRULE2(this.notExpr, { LABEL: "rhs" });
    });
  });
  notExpr = this.RULE("notExpr", () => {
    this.OPTION(() => {
      this.CONSUME(Not);
    });
    this.SUBRULE(this.comparisonExpr);
  });
  comparisonExpr = this.RULE("comparisonExpr", () => {
    this.SUBRULE(this.primaryExpr, { LABEL: "lhs" });
    this.OPTION(() => {
      this.OR([
        { ALT: () => this.CONSUME(Equals) },
        { ALT: () => this.CONSUME(NotEquals) },
        { ALT: () => this.CONSUME(LessThan) },
        { ALT: () => this.CONSUME(LessOrEqual) },
        { ALT: () => this.CONSUME(GreaterThan) },
        { ALT: () => this.CONSUME(GreaterOrEqual) },
        { ALT: () => this.CONSUME(In) }
      ]);
      this.SUBRULE2(this.primaryExpr, { LABEL: "rhs" });
    });
  });
  primaryExpr = this.RULE("primaryExpr", () => {
    this.OR([
      { ALT: () => this.SUBRULE(this.quantifierExpr) },
      { ALT: () => this.SUBRULE(this.functionCallExpr) },
      { ALT: () => this.SUBRULE(this.memberAccessExpr) },
      { ALT: () => this.SUBRULE(this.literalExpr) },
      { ALT: () => this.SUBRULE(this.parenExpr) }
    ]);
  });
  quantifierExpr = this.RULE("quantifierExpr", () => {
    this.OR([
      { ALT: () => this.CONSUME(Forall) },
      { ALT: () => this.CONSUME(Exists) }
    ]);
    this.CONSUME(Identifier, { LABEL: "variable" });
    this.CONSUME(In);
    this.CONSUME2(Identifier, { LABEL: "domain" });
    this.OPTION(() => {
      this.CONSUME(Where);
      this.SUBRULE(this.constraint, { LABEL: "condition" });
    });
    this.CONSUME(Colon);
    this.SUBRULE2(this.constraint, { LABEL: "body" });
  });
  functionCallExpr = this.RULE("functionCallExpr", () => {
    this.OR([
      { ALT: () => this.CONSUME(Count) },
      { ALT: () => this.CONSUME(Sum) },
      { ALT: () => this.CONSUME(All) },
      { ALT: () => this.CONSUME(Any) },
      { ALT: () => this.CONSUME(IsEmpty) },
      { ALT: () => this.CONSUME(Unique) },
      { ALT: () => this.CONSUME(ReachableBy) },
      { ALT: () => this.CONSUME(PointingTo) },
      { ALT: () => this.CONSUME(Identifier) }
    ]);
    this.CONSUME(LParen);
    this.SUBRULE(this.argumentList);
    this.CONSUME(RParen);
  });
  argumentList = this.RULE("argumentList", () => {
    this.OPTION(() => {
      this.SUBRULE(this.constraint, { LABEL: "arg" });
      this.MANY(() => {
        this.CONSUME(Comma);
        this.SUBRULE2(this.constraint, { LABEL: "arg" });
      });
    });
  });
  memberAccessExpr = this.RULE("memberAccessExpr", () => {
    this.CONSUME(Identifier, { LABEL: "base" });
    this.MANY(() => {
      this.OR([
        {
          ALT: () => {
            this.CONSUME(Dot);
            this.OR2([
              { ALT: () => this.CONSUME(Children) },
              { ALT: () => this.CONSUME(Parent) },
              { ALT: () => this.CONSUME(Siblings) },
              { ALT: () => this.CONSUME2(Identifier, { LABEL: "attrMember" }) }
            ]);
          }
        },
        {
          ALT: () => {
            this.CONSUME(Arrow);
            this.CONSUME3(Identifier, { LABEL: "ptrMember" });
          }
        },
        {
          ALT: () => {
            this.CONSUME(LBracket);
            this.CONSUME4(Identifier, { LABEL: "setMember" });
            this.CONSUME(RBracket);
          }
        }
      ]);
    });
  });
  literalExpr = this.RULE("literalExpr", () => {
    this.OR([
      { ALT: () => this.CONSUME(Integer) },
      { ALT: () => this.CONSUME(Float) },
      { ALT: () => this.CONSUME(StringLiteral) },
      { ALT: () => this.CONSUME(True) },
      { ALT: () => this.CONSUME(False) },
      { ALT: () => this.CONSUME(Null) }
    ]);
  });
  parenExpr = this.RULE("parenExpr", () => {
    this.CONSUME(LParen);
    this.SUBRULE(this.constraint);
    this.CONSUME(RParen);
  });
};
var parser = new ConstraintParser();
var ConstraintVisitor = class {
  visit(cst) {
    return this.visitConstraint(cst);
  }
  visitConstraint(cst) {
    const children = cst.children;
    if (children.impliesExpr) {
      return this.visitImpliesExpr(children.impliesExpr[0]);
    }
    throw new Error("Invalid constraint CST");
  }
  visitImpliesExpr(cst) {
    const children = cst.children;
    let result = this.visitOrExpr(children.lhs[0]);
    if (children.rhs) {
      for (const rhs of children.rhs) {
        const right = this.visitOrExpr(rhs);
        result = {
          type: "binary",
          operator: "implies",
          left: result,
          right
        };
      }
    }
    return result;
  }
  visitOrExpr(cst) {
    const children = cst.children;
    let result = this.visitAndExpr(children.lhs[0]);
    if (children.rhs) {
      for (const rhs of children.rhs) {
        const right = this.visitAndExpr(rhs);
        result = {
          type: "binary",
          operator: "or",
          left: result,
          right
        };
      }
    }
    return result;
  }
  visitAndExpr(cst) {
    const children = cst.children;
    let result = this.visitNotExpr(children.lhs[0]);
    if (children.rhs) {
      for (const rhs of children.rhs) {
        const right = this.visitNotExpr(rhs);
        result = {
          type: "binary",
          operator: "and",
          left: result,
          right
        };
      }
    }
    return result;
  }
  visitNotExpr(cst) {
    const children = cst.children;
    const hasNot = children.Not !== void 0;
    const inner = this.visitComparisonExpr(children.comparisonExpr[0]);
    if (hasNot) {
      return {
        type: "unary",
        operator: "not",
        operand: inner
      };
    }
    return inner;
  }
  visitComparisonExpr(cst) {
    const children = cst.children;
    const left = this.visitPrimaryExpr(children.lhs[0]);
    if (children.rhs) {
      let operator;
      if (children.Equals) operator = "equals";
      else if (children.NotEquals) operator = "notEquals";
      else if (children.LessThan) operator = "lessThan";
      else if (children.LessOrEqual) operator = "lessOrEqual";
      else if (children.GreaterThan) operator = "greaterThan";
      else if (children.GreaterOrEqual) operator = "greaterOrEqual";
      else if (children.In) operator = "in";
      else throw new Error("Unknown comparison operator");
      const right = this.visitPrimaryExpr(children.rhs[0]);
      return {
        type: "binary",
        operator,
        left,
        right
      };
    }
    return left;
  }
  visitPrimaryExpr(cst) {
    const children = cst.children;
    if (children.quantifierExpr) {
      return this.visitQuantifierExpr(children.quantifierExpr[0]);
    }
    if (children.functionCallExpr) {
      return this.visitFunctionCallExpr(children.functionCallExpr[0]);
    }
    if (children.memberAccessExpr) {
      return this.visitMemberAccessExpr(children.memberAccessExpr[0]);
    }
    if (children.literalExpr) {
      return this.visitLiteralExpr(children.literalExpr[0]);
    }
    if (children.parenExpr) {
      return this.visitParenExpr(children.parenExpr[0]);
    }
    throw new Error("Invalid primary expression");
  }
  visitQuantifierExpr(cst) {
    const children = cst.children;
    const quantifier = children.Forall ? "forall" : "exists";
    const variable = children.variable[0].image;
    const domain = children.domain[0].image;
    const body = this.visitConstraint(children.body[0]);
    let condition;
    if (children.condition) {
      condition = this.visitConstraint(children.condition[0]);
    }
    return {
      type: "quantifier",
      quantifier,
      variable,
      domain,
      condition,
      body
    };
  }
  visitFunctionCallExpr(cst) {
    const children = cst.children;
    let functionName;
    if (children.Count) functionName = "count";
    else if (children.Sum) functionName = "sum";
    else if (children.All) functionName = "all";
    else if (children.Any) functionName = "any";
    else if (children.IsEmpty) functionName = "isEmpty";
    else if (children.Unique) functionName = "unique";
    else if (children.ReachableBy) functionName = "reachableBy";
    else if (children.PointingTo) functionName = "pointingTo";
    else if (children.Identifier) functionName = children.Identifier[0].image;
    else throw new Error("Unknown function");
    const args = [];
    const argList = children.argumentList[0];
    if (argList.children.arg) {
      for (const arg of argList.children.arg) {
        args.push(this.visitConstraint(arg));
      }
    }
    return {
      type: "call",
      function: functionName,
      arguments: args
    };
  }
  visitMemberAccessExpr(cst) {
    const children = cst.children;
    const base = children.base[0].image;
    let result = {
      type: "variable",
      name: base
    };
    if (children.attrMember) {
      for (const member of children.attrMember) {
        result = {
          type: "attribute",
          target: result,
          attribute: member.image
        };
      }
    }
    if (children.ptrMember) {
      for (const member of children.ptrMember) {
        result = {
          type: "pointer",
          target: result,
          pointer: member.image
        };
      }
    }
    if (children.setMember) {
      for (const member of children.setMember) {
        result = {
          type: "set",
          target: result,
          setName: member.image
        };
      }
    }
    if (children.Children) {
      result = {
        type: "call",
        function: "children",
        arguments: [result]
      };
    }
    if (children.Parent) {
      result = {
        type: "call",
        function: "parent",
        arguments: [result]
      };
    }
    if (children.Siblings) {
      result = {
        type: "call",
        function: "siblings",
        arguments: [result]
      };
    }
    return result;
  }
  visitLiteralExpr(cst) {
    const children = cst.children;
    if (children.Integer) {
      return { type: "literal", value: parseInt(children.Integer[0].image) };
    }
    if (children.Float) {
      return { type: "literal", value: parseFloat(children.Float[0].image) };
    }
    if (children.StringLiteral) {
      const str = children.StringLiteral[0].image;
      return { type: "literal", value: str.slice(1, -1) };
    }
    if (children.True) {
      return { type: "literal", value: true };
    }
    if (children.False) {
      return { type: "literal", value: false };
    }
    if (children.Null) {
      return { type: "literal", value: null };
    }
    throw new Error("Invalid literal");
  }
  visitParenExpr(cst) {
    return this.visitConstraint(cst.children.constraint[0]);
  }
};
function parseConstraint(input) {
  const lexResult = defaultLexer.tokenize(input);
  if (lexResult.errors.length > 0) {
    throw new Error(`Lexer errors: ${lexResult.errors.map((e) => e.message).join(", ")}`);
  }
  parser.input = lexResult.tokens;
  const cst = parser.constraint();
  if (parser.errors.length > 0) {
    throw new Error(`Parser errors: ${parser.errors.map((e) => e.message).join(", ")}`);
  }
  const visitor = new ConstraintVisitor();
  return visitor.visit(cst);
}

// src/nl/constraint-explainer.ts
var ConstraintExplainer = class {
  domainDSL;
  llmProvider;
  includeExamples;
  verbosity;
  typeMap;
  constructor(config) {
    this.domainDSL = config.domainDSL;
    this.llmProvider = config.llmProvider || null;
    this.includeExamples = config.includeExamples ?? true;
    this.verbosity = config.verbosity ?? "normal";
    this.typeMap = /* @__PURE__ */ new Map();
    for (const typeDef of config.domainDSL.typeDefinitions) {
      this.typeMap.set(typeDef.name, typeDef);
    }
  }
  /**
   * Explain a constraint block (with name, severity, and expression)
   */
  async explainConstraintBlock(constraintBlock) {
    const nameMatch = constraintBlock.match(/constraint\s+(\w+)\s*\[(error|warning|info)\]/);
    const commentMatch = constraintBlock.match(/\/\/\s*(.+)$/m);
    const constraintName = nameMatch?.[1] || "Unknown";
    const severity = nameMatch?.[2] || "error";
    const comment = commentMatch?.[1] || "";
    const lines = constraintBlock.split("\n");
    const expressionLines = [];
    let foundHeader = false;
    for (const line of lines) {
      const trimmed = line.trim();
      if (trimmed.startsWith("constraint ")) {
        foundHeader = true;
        continue;
      }
      if (foundHeader && trimmed && !trimmed.startsWith("//")) {
        expressionLines.push(trimmed);
      }
    }
    const expression = expressionLines.join(" ").trim();
    if (!expression) {
      return {
        success: false,
        error: "No constraint expression found"
      };
    }
    const ruleBasedResult = this.explainExpressionRuleBased(expression);
    let explanation = ruleBasedResult.explanation || "";
    let summary = ruleBasedResult.summary;
    let examples = ruleBasedResult.examples;
    if (this.llmProvider && this.verbosity === "detailed") {
      try {
        const llmResult = await this.explainWithLLM(constraintBlock);
        if (llmResult.explanation) {
          explanation = llmResult.explanation;
          if (llmResult.examples) examples = llmResult.examples;
        }
      } catch {
      }
    }
    if (comment && !summary) {
      summary = comment;
    }
    const severityText = {
      error: "This is a required constraint. If violated, the model is invalid.",
      warning: "This is a recommended constraint. Violations indicate potential issues.",
      info: "This is an informational constraint. Violations are noted but not problematic."
    };
    return {
      success: true,
      explanation,
      summary: summary || explanation.split(".")[0] + ".",
      examples,
      severity,
      technicalDetails: this.verbosity === "detailed" ? `Severity: ${severity}
${severityText[severity]}

Expression: ${expression}` : void 0
    };
  }
  /**
   * Explain a single constraint expression
   */
  explainExpression(expression) {
    return this.explainExpressionRuleBased(expression);
  }
  /**
   * Rule-based explanation of a constraint expression
   */
  explainExpressionRuleBased(expression) {
    try {
      const lexResult = defaultLexer.tokenize(expression);
      if (lexResult.errors.length > 0) {
        return {
          success: false,
          error: `Lexer error: ${lexResult.errors[0].message}`
        };
      }
      parser.input = lexResult.tokens;
      const cst = parser.constraint();
      if (parser.errors.length > 0) {
        return {
          success: false,
          error: `Parse error: ${parser.errors[0].message}`
        };
      }
      const visitor = new ConstraintVisitor();
      const ast = visitor.visit(cst);
      const explanation = this.explainAST(ast);
      return {
        success: true,
        explanation: explanation.text,
        summary: explanation.summary,
        examples: this.includeExamples ? this.generateExamples(ast) : void 0
      };
    } catch (e) {
      return {
        success: false,
        error: `Failed to parse expression: ${e.message}`
      };
    }
  }
  /**
   * Explain an AST node recursively
   */
  explainAST(expr, context = {}) {
    switch (expr.type) {
      case "quantifier":
        return this.explainQuantifier(expr, context);
      case "binary":
        return this.explainBinary(expr, context);
      case "unary":
        return this.explainUnary(expr, context);
      case "attribute":
        return this.explainAttribute(expr, context);
      case "pointer":
        return this.explainPointer(expr, context);
      case "set":
        return this.explainSet(expr, context);
      case "literal":
        return this.explainLiteral(expr);
      case "variable":
        return this.explainVariable(expr, context);
      case "call":
        return this.explainCall(expr, context);
      default:
        return { text: "Unknown expression" };
    }
  }
  explainQuantifier(expr, context) {
    const varName = expr.variable;
    const domain = expr.domain;
    const domainLower = domain.toLowerCase();
    const newContext = { ...context, [varName]: { type: domain, name: varName } };
    const bodyExplanation = this.explainAST(expr.body, newContext);
    if (expr.quantifier === "forall") {
      if (expr.condition) {
        const condExplanation = this.explainAST(expr.condition, newContext);
        if (this.isUniquenessPattern(expr)) {
          const attr = this.extractUniquenessAttribute(expr);
          return {
            text: `Every ${domainLower} must have a unique ${attr}. No two ${domainLower}s can share the same ${attr}.`,
            summary: `Unique ${attr} for ${domainLower}s`
          };
        }
        return {
          text: `For every ${domainLower} where ${condExplanation.text}, it must be that ${bodyExplanation.text}.`,
          summary: `${domain} condition check`
        };
      } else {
        return {
          text: `Every ${domainLower} must satisfy: ${bodyExplanation.text}.`,
          summary: `Constraint on all ${domainLower}s`
        };
      }
    } else {
      if (expr.condition) {
        const condExplanation = this.explainAST(expr.condition, newContext);
        return {
          text: `There must exist at least one ${domainLower} where ${condExplanation.text} and ${bodyExplanation.text}.`,
          summary: `Required ${domainLower} with condition`
        };
      } else {
        return {
          text: `There must exist at least one ${domainLower} such that ${bodyExplanation.text}.`,
          summary: `Required ${domainLower}`
        };
      }
    }
  }
  explainBinary(expr, context) {
    const left = this.explainAST(expr.left, context);
    const right = this.explainAST(expr.right, context);
    const operators = {
      "and": "and",
      "or": "or",
      "implies": "implies that",
      "equals": "equals",
      "notEquals": "is not equal to",
      "lessThan": "is less than",
      "lessOrEqual": "is at most",
      "greaterThan": "is greater than",
      "greaterOrEqual": "is at least",
      "in": "is in"
    };
    const op = operators[expr.operator] || expr.operator;
    if (expr.operator === "equals" && expr.left.type === "variable" && expr.right.type === "variable") {
      const leftVar = expr.left.name;
      const rightVar = expr.right.name;
      return {
        text: `${leftVar} and ${rightVar} are the same element`,
        summary: "Identity check"
      };
    }
    if (expr.operator === "notEquals" && expr.right.type === "literal") {
      const rightLit = expr.right;
      if (rightLit.value === "" || rightLit.value === null) {
        return {
          text: `${left.text} is set (not empty or null)`,
          summary: "Non-empty check"
        };
      }
    }
    return {
      text: `${left.text} ${op} ${right.text}`
    };
  }
  explainUnary(expr, context) {
    const operand = this.explainAST(expr.operand, context);
    if (expr.operator === "not") {
      return {
        text: `it is NOT the case that ${operand.text}`
      };
    }
    return { text: `${expr.operator} ${operand.text}` };
  }
  explainAttribute(expr, context) {
    const target = this.explainAST(expr.target, context);
    return {
      text: `the ${expr.attribute} of ${target.text}`
    };
  }
  explainPointer(expr, context) {
    const target = this.explainAST(expr.target, context);
    return {
      text: `the ${expr.pointer} target of ${target.text}`
    };
  }
  explainSet(expr, context) {
    const target = this.explainAST(expr.target, context);
    return {
      text: `the ${expr.setName} members of ${target.text}`
    };
  }
  explainLiteral(expr) {
    if (expr.value === null) return { text: "null" };
    if (expr.value === true) return { text: "true" };
    if (expr.value === false) return { text: "false" };
    if (typeof expr.value === "string") {
      return { text: expr.value === "" ? "empty string" : `"${expr.value}"` };
    }
    return { text: String(expr.value) };
  }
  explainVariable(expr, context) {
    const info = context[expr.name];
    if (info) {
      return { text: `the ${info.type.toLowerCase()} (${expr.name})` };
    }
    return { text: expr.name };
  }
  explainCall(expr, context) {
    const args = expr.arguments.map((a) => this.explainAST(a, context).text);
    switch (expr.function) {
      case "count":
        return { text: `the count of ${args[0]}` };
      case "isEmpty":
        return { text: `${args[0]} is empty` };
      case "all":
        return { text: `for every ${args[0]}: ${args[1] || "the condition holds"}` };
      case "any":
        return { text: `for some ${args[0]}: ${args[1] || "the condition holds"}` };
      case "unique":
        return { text: `all ${args[1] || "values"} in ${args[0]} are unique` };
      case "reachableStd":
        return { text: `a chain of one or more ${args[2] || "connections"} leads from ${args[0]} to ${args[1]}` + (args[3] === "undirected" ? ", each read in either direction" : ", each followed from src to dst") };
      case "connectedStd":
        return { text: args[3] === "undirected" ? `a ${args[2] || "connection"} runs between ${args[0]} and ${args[1]}, in either direction` : `a ${args[2] || "connection"} runs from ${args[0]} to ${args[1]}` };
      case "reachableBy":
        return { text: `following ${args[2] || "a pointer"} one or more times leads from ${args[0]} to ${args[1]}` };
      case "pointingTo":
        return { text: `all ${args[1] || "elements"} whose ${args[2] || "pointer"} points to ${args[0]}` };
      case "children":
        return { text: `the children of ${args[0]}` };
      case "parent":
        return { text: `the parent of ${args[0]}` };
      case "siblings":
        return { text: `the siblings of ${args[0]}` };
      default:
        return { text: `${expr.function}(${args.join(", ")})` };
    }
  }
  /**
   * Check if this is a uniqueness pattern (nested forall with equality check)
   */
  isUniquenessPattern(expr) {
    if (expr.quantifier !== "forall") return false;
    if (expr.body.type !== "quantifier") return false;
    const inner = expr.body;
    if (inner.quantifier !== "forall") return false;
    if (!inner.condition) return false;
    if (inner.body.type !== "binary") return false;
    const bodyBinary = inner.body;
    if (bodyBinary.operator !== "equals") return false;
    if (bodyBinary.left.type !== "variable" || bodyBinary.right.type !== "variable") return false;
    const leftVar = bodyBinary.left.name;
    const rightVar = bodyBinary.right.name;
    return leftVar === expr.variable && rightVar === inner.variable;
  }
  extractUniquenessAttribute(expr) {
    const inner = expr.body;
    if (!inner.condition || inner.condition.type !== "binary") return "attribute";
    const cond = inner.condition;
    if (cond.left.type === "attribute") {
      return cond.left.attribute;
    }
    return "attribute";
  }
  /**
   * Generate valid/invalid examples based on the constraint
   */
  generateExamples(ast) {
    const valid = [];
    const invalid = [];
    if (ast.type === "quantifier") {
      const q = ast;
      const domain = q.domain;
      if (q.quantifier === "forall") {
        if (this.isUniquenessPattern(q)) {
          const attr = this.extractUniquenessAttribute(q);
          valid.push(`${domain} A (${attr}="foo"), ${domain} B (${attr}="bar") - unique ${attr}s`);
          invalid.push(`${domain} A (${attr}="foo"), ${domain} B (${attr}="foo") - duplicate ${attr}`);
        } else {
          valid.push(`All ${domain}s satisfying the required condition`);
          invalid.push(`A ${domain} that violates the condition`);
        }
      } else {
        valid.push(`Model containing at least one qualifying ${domain}`);
        invalid.push(`Model with no ${domain} that satisfies the condition`);
      }
    }
    return { valid, invalid };
  }
  /**
   * Use LLM for detailed explanation
   */
  async explainWithLLM(constraintBlock) {
    if (!this.llmProvider) {
      return { success: false, error: "No LLM provider configured" };
    }
    const context = generateCompactContext(this.domainDSL);
    const prompt = `${context}

Please explain the following constraint in natural language. Provide:
1. A plain English explanation of what this constraint enforces
2. Examples of valid and invalid model configurations
3. When this constraint would be useful

Constraint:
\`\`\`
${constraintBlock}
\`\`\``;
    const systemPrompt = `You are an expert in formal methods and model verification. 
Explain constraints clearly for users who may not be familiar with formal logic.
Use simple, direct language and concrete examples.`;
    try {
      const response = await this.llmProvider.complete(prompt, systemPrompt);
      return {
        success: true,
        explanation: response
      };
    } catch (error) {
      return {
        success: false,
        error: error.message
      };
    }
  }
  /**
   * Update configuration
   */
  updateConfig(config) {
    if (config.domainDSL) {
      this.domainDSL = config.domainDSL;
      this.typeMap.clear();
      for (const typeDef of config.domainDSL.typeDefinitions) {
        this.typeMap.set(typeDef.name, typeDef);
      }
    }
    if (config.llmProvider) this.llmProvider = config.llmProvider;
    if (config.includeExamples !== void 0) this.includeExamples = config.includeExamples;
    if (config.verbosity) this.verbosity = config.verbosity;
  }
};

// src/nl/nl-translator.ts
init_domain_context();
var import_constraintCheck = __toESM(require_constraintCheck());
var REPAIR_ATTEMPTS = 2;
function normalizeGeneratedConstraint(source) {
  const lines = String(source || "").split("\n").map((line) => line.replace(
    /^(\s*constraint\s+[A-Za-z_]\w*)\s+(error|warning|info)\s*$/,
    "$1 [$2]"
  ).replace(
    /^(\s*(?:not\s+)?(?:forall|exists)\s+[A-Za-z_]\w*\s+in\s+[A-Za-z_]\w*)\s+where\s*$/,
    "$1:"
  ).replace(
    /\b((?:forall|exists)\s+[A-Za-z_]\w*\s+in\s+[A-Za-z_]\w*)\s+where\s+(?=not\b|forall\b|exists\b)/,
    "$1: "
  ));
  return wrapNegatedQuantifiers(lines);
}
function wrapNegatedQuantifiers(lines) {
  const next = lines.slice();
  for (let i = 0; i < next.length; i += 1) {
    const match = /^(.*\bnot\s+)(exists|forall)\b(.*)$/.exec(next[i]);
    if (!match) {
      continue;
    }
    next[i] = match[1] + "(" + match[2] + match[3];
    const base = leadingIndent(next[i]);
    let end = i;
    for (let j = i + 1; j < next.length; j += 1) {
      if (next[j].trim() === "") {
        end = j;
        continue;
      }
      if (leadingIndent(next[j]) <= base) {
        break;
      }
      end = j;
    }
    next[end] = next[end] + ")";
  }
  return next.join("\n");
}
function leadingIndent(line) {
  const match = /^[ \t]*/.exec(line);
  return match ? match[0].replace(/\t/g, "  ").length : 0;
}
function expressionOf(constraintCode) {
  const lines = String(constraintCode || "").split("\n");
  const expr = [];
  let started = false;
  for (const line of lines) {
    const trimmed = line.trim();
    if (/^constraint\s+[A-Za-z_]\w*/.test(trimmed)) {
      started = true;
      continue;
    }
    if (!trimmed || trimmed.startsWith("//")) {
      continue;
    }
    if (started && /^(constraint|define|constraintset)\b/.test(trimmed)) {
      break;
    }
    if (!started && /^(define|constraintset)\b/.test(trimmed)) {
      continue;
    }
    expr.push(trimmed);
  }
  return expr.join(" ").trim();
}
var NLConstraintTranslator = class {
  domainDSL;
  llmProvider;
  existingConstraints;
  constraintSetName;
  rootType;
  check;
  constructor(config) {
    this.domainDSL = config.domainDSL;
    this.llmProvider = config.llmProvider || null;
    this.existingConstraints = config.existingConstraints || "";
    this.constraintSetName = config.constraintSetName || "Constraints";
    this.rootType = config.rootType || config.domainDSL.keywords[0] || "Root";
    this.check = config.check || (() => []);
  }
  /**
   * Translate a natural language description to a constraint
   */
  async translate(naturalLanguage) {
    if (!this.llmProvider) {
      return {
        success: false,
        validationErrors: ["No LLM provider configured"]
      };
    }
    const context = generateCompactContext(this.domainDSL);
    const systemPrompt = this.buildSystemPrompt();
    try {
      let prompt = this.buildTranslationPrompt(naturalLanguage, context);
      let attempt = 0;
      let problem = "";
      while (attempt <= REPAIR_ATTEMPTS) {
        const rawOutput = await this.llmProvider.complete(prompt, systemPrompt);
        const parsed = this.parseTranslationResponse(rawOutput);
        if (parsed.constraint) {
          parsed.constraint = normalizeGeneratedConstraint(parsed.constraint);
        }
        if (!parsed.constraint) {
          attempt += 1;
          prompt = this.buildRepairPrompt(naturalLanguage, rawOutput, [
            "No constraint block was found. Return one constraint inside a constraint code block."
          ]);
          continue;
        }
        const validation = this.validateConstraint(parsed.constraint);
        if (validation.valid) {
          validation.errors = await this.check(parsed.constraint);
          validation.valid = validation.errors.length === 0;
        }
        if (validation.valid) {
          return {
            success: true,
            constraint: parsed.constraint,
            constraintName: parsed.constraintName,
            severity: parsed.severity,
            explanation: parsed.explanation,
            rawLLMOutput: rawOutput
          };
        }
        attempt += 1;
        problem = validation.errors[0] || "";
        prompt = this.buildRepairPrompt(naturalLanguage, parsed.constraint, validation.errors);
      }
      return {
        success: false,
        validationErrors: ["That could not be written as a constraint. Try describing it another way." + (problem ? " The last draft was refused: " + problem : "")]
      };
    } catch (error) {
      return {
        success: false,
        validationErrors: [`Translation error: ${error.message}`]
      };
    }
  }
  /**
   * Generate a constraint template without LLM
   * Uses pattern matching on common constraint patterns
   */
  generateTemplate(naturalLanguage) {
    const lower = naturalLanguage.toLowerCase();
    const patterns = [
      {
        match: /every\s+(\w+)\s+must\s+have\s+(?:a\s+)?unique\s+(\w+)/i,
        generate: (m) => {
          const type = this.findMatchingType(m[1]);
          const attr = m[2];
          return {
            constraint: `constraint Unique${type}${this.capitalize(attr)} [error]
// Every ${type.toLowerCase()} must have a unique ${attr}
forall e1 in ${type}:
  forall e2 in ${type} where e1.${attr} == e2.${attr}:
    e1 == e2`,
            constraintName: `Unique${type}${this.capitalize(attr)}`
          };
        }
      },
      {
        match: /every\s+(\w+)\s+must\s+have\s+(?:a\s+)?(?:non-empty\s+)?(\w+)/i,
        generate: (m) => {
          const type = this.findMatchingType(m[1]);
          const attr = m[2];
          return {
            constraint: `constraint ${type}Has${this.capitalize(attr)} [error]
// Every ${type.toLowerCase()} must have a ${attr}
forall e in ${type}: e.${attr} != ""`,
            constraintName: `${type}Has${this.capitalize(attr)}`
          };
        }
      },
      {
        match: /there\s+must\s+be\s+(?:at\s+least\s+)?(?:one|an?)\s+(\w+)/i,
        generate: (m) => {
          const type = this.findMatchingType(m[1]);
          return {
            constraint: `constraint ${type}Exists [error]
// There must be at least one ${type.toLowerCase()}
exists e in ${type}: true`,
            constraintName: `${type}Exists`
          };
        }
      },
      {
        match: /no\s+(\w+)\s+(?:can|should)\s+(?:have\s+)?(?:a\s+)?self[- ]?loop/i,
        generate: (m) => {
          const type = this.findMatchingType(m[1]);
          return {
            constraint: `constraint No${type}SelfLoop [error]
// No ${type.toLowerCase()} should have a self-loop
forall e in ${type}: e->source != e->target`,
            constraintName: `No${type}SelfLoop`
          };
        }
      },
      {
        match: /(\w+)\s+(?:cannot|must\s+not|should\s+not)\s+be\s+both\s+(\w+)\s+and\s+(\w+)/i,
        generate: (m) => {
          const type = this.findMatchingType(m[1]);
          const attr1 = m[2];
          const attr2 = m[3];
          return {
            constraint: `constraint ${type}Not${this.capitalize(attr1)}And${this.capitalize(attr2)} [error]
// A ${type.toLowerCase()} cannot be both ${attr1} and ${attr2}
forall e in ${type}: not (e.${attr1} == true and e.${attr2} == true)`,
            constraintName: `${type}Not${this.capitalize(attr1)}And${this.capitalize(attr2)}`
          };
        }
      },
      {
        match: /only\s+one\s+(\w+)\s+(?:can|should)\s+be\s+(\w+)/i,
        generate: (m) => {
          const type = this.findMatchingType(m[1]);
          const attr = m[2];
          return {
            constraint: `constraint Single${this.capitalize(attr)}${type} [error]
// Only one ${type.toLowerCase()} can be ${attr}
forall e1 in ${type} where e1.${attr} == true:
  forall e2 in ${type} where e2.${attr} == true:
    e1 == e2`,
            constraintName: `Single${this.capitalize(attr)}${type}`
          };
        }
      }
    ];
    for (const pattern of patterns) {
      const match = lower.match(pattern.match);
      if (match) {
        const result = pattern.generate(match);
        const validation = this.validateConstraint(result.constraint);
        return {
          success: validation.valid,
          constraint: result.constraint,
          constraintName: result.constraintName,
          severity: "error",
          validationErrors: validation.errors.length > 0 ? validation.errors : void 0
        };
      }
    }
    return {
      success: false,
      validationErrors: ["Could not match natural language to a known pattern. Please use LLM-based translation or write the constraint manually."]
    };
  }
  /**
   * Validate a constraint expression
   */
  validateConstraint(constraintCode) {
    const errors = [];
    const warnings = [];
    const expression = expressionOf(constraintCode);
    if (!expression) {
      errors.push("No constraint expression found");
      return { valid: false, errors, warnings };
    }
    const lexResult = defaultLexer.tokenize(expression);
    if (lexResult.errors.length > 0) {
      for (const error of lexResult.errors) {
        errors.push(`Lexer error: ${error.message}`);
      }
      return { valid: false, errors, warnings };
    }
    for (const [i, token] of lexResult.tokens.entries()) {
      const member = i > 0 && [".", "->", "["].includes(lexResult.tokens[i - 1].image);
      if (token.tokenType.name === "Identifier" && !member) {
        const name = token.image;
        if (name[0] === name[0].toUpperCase() && !this.domainDSL.keywords.includes(name)) {
          const suggestion = this.findSimilarType(name);
          if (suggestion) {
            errors.push(`Unknown type '${name}'. Did you mean '${suggestion}'?`);
          } else {
            errors.push(`Unknown type '${name}'. Available types: ${this.domainDSL.keywords.join(", ")}`);
          }
        }
      }
    }
    if (/^\s*constraint\s+/m.test(constraintCode)) {
      const dialect = (0, import_constraintCheck.checkText)(constraintCode);
      if (!dialect.ok) {
        dialect.messages.forEach((message) => errors.push(message.message));
      }
    } else {
      try {
        parseConstraint(expression);
      } catch (e) {
        errors.push(`Parse error: ${e.message}`);
      }
    }
    return {
      valid: errors.length === 0,
      errors,
      warnings
    };
  }
  /**
   * Update configuration
   */
  updateConfig(config) {
    if (config.domainDSL) this.domainDSL = config.domainDSL;
    if (config.llmProvider) this.llmProvider = config.llmProvider;
    if (config.existingConstraints !== void 0) this.existingConstraints = config.existingConstraints;
    if (config.constraintSetName) this.constraintSetName = config.constraintSetName;
    if (config.rootType) this.rootType = config.rootType;
  }
  buildSystemPrompt() {
    return `You are an expert in formal constraint specification. You translate natural language descriptions into domain-specific constraint language syntax.

Your output MUST be valid constraint syntax that can be parsed. Always respond with:
1. A constraint block with name and severity
2. A comment describing what it does
3. The constraint expression using forall/exists quantifiers

A quantifier body always starts with a colon:
  forall init in descendants(InitState):
    true
where is only a filter, and it comes before the colon:
  forall e2 in descendants(State) where e1.name == e2.name:
    e1 == e2
Never write where where the colon belongs.

not, and, or, and implies take expressions. Put a quantifier in parentheses when it is an expression:
  forall init in descendants(InitState):
    not (exists trans in descendants(Transition):
      trans->dst == init)

Format your response as:
\`\`\`constraint
constraint <Name> [severity]
// <Description>
<expression>
\`\`\`

Followed by a brief explanation in natural language.`;
  }
  buildRepairPrompt(description, attempt, errors) {
    const problems = errors.length ? errors.map((error) => `- ${error}`).join("\n") : "- The constraint does not parse.";
    return `${generateCompactContext(this.domainDSL)}

The constraint for this description is not accepted yet:

"${description}"

Attempt:
${attempt}

Problems:
${problems}

Return one corrected constraint block and nothing else. The header is \`constraint Name [error]\`, \`[warning]\`, or \`[info]\`. A quantifier body starts with a colon. Put parentheses around a quantifier used as an expression. Use only types from the domain.`;
  }
  buildTranslationPrompt(nl, context) {
    let prompt = `${context}

`;
    if (this.existingConstraints) {
      prompt += `## Existing Constraints in this project:
\`\`\`
${this.existingConstraints}
\`\`\`

`;
    }
    prompt += `The checked node is a ${this.rootType}. The constraint is about what it contains.

## Task
Translate the following natural language description into a constraint:

"${nl}"

Remember:
- Use the types and attributes defined in this domain
- Choose an appropriate severity level (error for must-have, warning for should-have, info for nice-to-have)
- Use descriptive constraint names in PascalCase
- Add a comment explaining the constraint
- Start each quantifier body with a colon. Use where only to filter, before the colon
- Wrap a quantifier in parentheses when it is an expression, as in not (exists t in descendants(Transition): t->dst == init)

Respond with the constraint code block followed by a brief explanation.`;
    return prompt;
  }
  parseTranslationResponse(response) {
    const codeBlockMatch = response.match(/```(?:constraint)?\s*\n?([\s\S]*?)```/);
    if (!codeBlockMatch) {
      const constraintMatch = response.match(/constraint\s+(\w+)\s*\[(error|warning|info)\][^]*?(?=\n\n|$)/m);
      if (constraintMatch) {
        return {
          constraint: constraintMatch[0].trim(),
          constraintName: constraintMatch[1],
          severity: constraintMatch[2]
        };
      }
      return {};
    }
    const constraint = codeBlockMatch[1].trim();
    const nameMatch = constraint.match(/constraint\s+(\w+)\s*\[(error|warning|info)\]/);
    const afterCode = response.slice(response.indexOf("```", response.indexOf("```") + 3) + 3).trim();
    return {
      constraint,
      constraintName: nameMatch?.[1],
      severity: nameMatch?.[2],
      explanation: afterCode || void 0
    };
  }
  findMatchingType(input) {
    const lower = input.toLowerCase();
    for (const type of this.domainDSL.keywords) {
      if (type.toLowerCase() === lower || type.toLowerCase() === lower + "s" || type.toLowerCase() + "s" === lower) {
        return type;
      }
    }
    return this.capitalize(input);
  }
  findSimilarType(input) {
    const lower = input.toLowerCase();
    for (const type of this.domainDSL.keywords) {
      if (this.levenshteinDistance(type.toLowerCase(), lower) <= 2) {
        return type;
      }
    }
    return null;
  }
  levenshteinDistance(a, b) {
    const matrix = [];
    for (let i = 0; i <= b.length; i++) {
      matrix[i] = [i];
    }
    for (let j = 0; j <= a.length; j++) {
      matrix[0][j] = j;
    }
    for (let i = 1; i <= b.length; i++) {
      for (let j = 1; j <= a.length; j++) {
        if (b.charAt(i - 1) === a.charAt(j - 1)) {
          matrix[i][j] = matrix[i - 1][j - 1];
        } else {
          matrix[i][j] = Math.min(
            matrix[i - 1][j - 1] + 1,
            matrix[i][j - 1] + 1,
            matrix[i - 1][j] + 1
          );
        }
      }
    }
    return matrix[b.length][a.length];
  }
  capitalize(s) {
    return s.charAt(0).toUpperCase() + s.slice(1);
  }
};

// src/nl/cross-check.ts
function domainNotes(constraintSet) {
  return [...String(constraintSet || "").matchAll(/^[ \t]*\/\/[ \t]*note:[ \t]*(.+?)[ \t]*$/gim)].map((match) => match[1]);
}
function bareRule(constraint) {
  return String(constraint || "").split("\n").filter((line) => !/^\s*(\/\/|constraintset\b)/.test(line)).map((line) => line.replace(/(^|\s)\/\/.*$/, "").replace(/constraint\s+\w+/, "constraint Rule")).join("\n").trim();
}
function typesOf(domain, rule) {
  const byName = new Map(domain.typeDefinitions.map((type) => [type.name, type]));
  const found = /* @__PURE__ */ new Set();
  const add = (name) => {
    const type = name ? byName.get(name) : void 0;
    if (type && !found.has(type)) {
      found.add(type);
      add(type.baseType);
      (type.mixins || []).forEach(add);
    }
  };
  const words = rule.match(/[A-Za-z_]\w*/g) || [];
  domain.keywords.filter((name) => rule.includes("\xAB" + name + "\xBB") || words.includes(name)).forEach(add);
  return [...found];
}
function describeType(type) {
  const list = (items) => items.join(", ") || "none";
  return type.name + (type.baseType ? ` (a kind of ${type.baseType})` : "") + ": attributes " + list(type.attributes.map((item) => item.name)) + "; pointers " + list(type.pointers.map((item) => item.name + " to " + item.targetTypes.join("/"))) + "; sets " + list(type.sets.map((item) => item.name));
}
var SYNTAX = `In this language descendants(T) is the list of every T in the model itself (not of what is inside a T), and descendants(T, x) every T inside x. x.a is an attribute of x, and x.a != "" says that it has a value. x.parent is the element that contains x. x->p is a pointer, x[s] a set. "one" means exactly one that fits the condition, unique(list, a) means no two share a. supported(x, Rel, End) means: x has at least one Rel starting at it, all chains of Rel from it end in an End, and none is circular; a further Type->p says that a Type on the way stands for what its p points to. A connection points from src to dst.`;
function crossCheckPrompt(description, constraint, domain, notes) {
  const rule = bareRule(constraint);
  return [
    "Types:\n" + typesOf(domain, rule).map(describeType).join("\n"),
    SYNTAX + (notes.length ? "\n\nAbout this domain:\n" + notes.map((note) => "- " + note).join("\n") : ""),
    "Rule:\n" + rule,
    `Request: "${description}"`,
    'Does the rule accept and refuse exactly the models the request asks for? Think about which element each side is about, the direction of each connection, and the cases at the edge. Be brief. End with two lines: "REASON: " and one plain sentence about the difference or its absence, then "ANSWER: SAME" or "ANSWER: DIFFERENT".'
  ].join("\n\n");
}
function readCrossCheck(answer) {
  const verdict = [...String(answer || "").matchAll(/ANSWER:\W*(SAME|DIFFERENT)/gi)].pop();
  const reason = [...String(answer || "").matchAll(/REASON:\W*(.+)/gi)].pop();
  return {
    doubt: verdict ? verdict[1].toUpperCase() === "DIFFERENT" : null,
    reason: reason ? reason[1].replace(/\W*ANSWER:.*$/i, "").replace(/[*_\s]+$/, "").slice(0, 400) : ""
  };
}
async function crossCheck(input) {
  return readCrossCheck(await input.complete(
    crossCheckPrompt(input.description, input.constraint, input.domain, input.notes || [])
  ));
}

// src/mcp/constraint-mcp-server.ts
init_domain_context();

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
function mapAttributeType(attrType2) {
  switch (attrType2) {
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

// src/mcp/constraint-mcp-server.ts
var NOT_COMPILED = {
  status: "unavailable",
  errors: [],
  note: "This server does not run Lean: only the grammar was checked.",
  meanings: []
};
var ConstraintMCPServer = class {
  domainDSL = null;
  translator = null;
  explainer = null;
  llmProvider = null;
  serverName;
  version;
  compile;
  crossCheck;
  existingConstraints;
  rootType;
  constructor(config = {}) {
    this.serverName = config.serverName || "webgme-lean-constraints";
    this.version = config.version || "1.0.0";
    this.llmProvider = config.llmProvider || null;
    this.compile = config.compile || null;
    this.crossCheck = config.crossCheck || null;
    this.existingConstraints = config.existingConstraints || "";
    this.rootType = config.rootType;
    if (config.domainDSL) {
      this.setDomainDSL(config.domainDSL);
    } else if (config.metamodel) {
      this.setMetamodel(config.metamodel);
    }
  }
  /**
   * Set the domain DSL directly
   */
  setDomainDSL(dsl) {
    this.domainDSL = dsl;
    this.initializeServices();
  }
  /**
   * Set domain from metamodel
   */
  setMetamodel(metamodel) {
    this.domainDSL = generateDomainDSL(metamodel);
    this.initializeServices();
  }
  /**
   * Set the LLM provider
   */
  setLLMProvider(provider) {
    this.llmProvider = provider;
    this.initializeServices();
  }
  initializeServices() {
    if (this.domainDSL) {
      this.translator = new NLConstraintTranslator({
        domainDSL: this.domainDSL,
        llmProvider: this.llmProvider || void 0,
        existingConstraints: this.existingConstraints,
        rootType: this.rootType,
        check: async (constraint) => (await this.compileDraft(constraint)).errors
      });
      this.explainer = new ConstraintExplainer({
        domainDSL: this.domainDSL,
        llmProvider: this.llmProvider || void 0
      });
    }
  }
  // The draft was just compiled by the translator when it is asked for again, so the last answer is kept.
  last = null;
  compileDraft(constraint) {
    if (!this.compile) {
      return Promise.resolve(NOT_COMPILED);
    }
    if (!this.last || this.last.constraint !== constraint) {
      this.last = { constraint, report: this.compile(constraint) };
    }
    return this.last.report;
  }
  // Other models' doubts that the rule says what was asked for. Warnings, so a failure here changes nothing else.
  async doubts(description, constraint) {
    if (!this.crossCheck || typeof description !== "string" || !description.trim()) {
      return {};
    }
    const answers = await this.crossCheck(description, constraint);
    const doubts = answers.filter((item) => item.doubt).map((item) => `${item.model}: ${item.reason || "no reason given"}`);
    return {
      crossCheck: doubts.length ? "DOUBTED" : answers.some((item) => item.doubt === false) ? "no doubts" : "no answer",
      doubts: doubts.length ? doubts : void 0,
      crossCheckNote: doubts.length ? "The rule may say something else than was asked. Show these doubts to the user and let them decide." : void 0
    };
  }
  // What the client is told about a draft: whether Lean compiled it is always part of the answer.
  async withReport(result, description, note) {
    const report = result.success && result.constraint ? await this.compileDraft(result.constraint) : null;
    const success = result.success && !(report && report.errors.length);
    return {
      content: [{
        type: "text",
        text: JSON.stringify({
          success,
          constraint: result.constraint,
          name: result.constraintName,
          severity: result.severity,
          compiledByLean: !!report && report.status === "compiled",
          meaningForEveryModel: report && report.meanings.length ? report.meanings : void 0,
          ...success && result.constraint ? await this.doubts(description, result.constraint) : {},
          explanation: result.explanation,
          errors: report && report.errors.length ? report.errors : result.validationErrors,
          note: [note, report && report.note].filter(Boolean).join(" ") || void 0
        }, null, 2)
      }],
      isError: !success
    };
  }
  /**
   * Get server info (for MCP initialize)
   */
  getServerInfo() {
    return {
      name: this.serverName,
      version: this.version
    };
  }
  /**
   * List available tools
   */
  listTools() {
    return [
      {
        name: "translate_constraint",
        description: "Translate a natural language description into a formal constraint in the domain-specific constraint language. Use this when you want to create a new constraint from a plain English description.",
        inputSchema: {
          type: "object",
          properties: {
            description: {
              type: "string",
              description: 'Natural language description of the constraint (e.g., "Every state must have a unique name")'
            },
            severity: {
              type: "string",
              description: "Constraint severity level",
              enum: ["error", "warning", "info"]
            },
            existingConstraints: {
              type: "string",
              description: "Optional: existing constraints in the project for context"
            }
          },
          required: ["description"]
        }
      },
      {
        name: "explain_constraint",
        description: "Explain a formal constraint in natural language. Use this to understand what a constraint does or to generate documentation.",
        inputSchema: {
          type: "object",
          properties: {
            constraint: {
              type: "string",
              description: "The constraint code to explain (including name, severity, and expression)"
            },
            verbosity: {
              type: "string",
              description: "Level of detail in the explanation",
              enum: ["brief", "normal", "detailed"]
            }
          },
          required: ["constraint"]
        }
      },
      {
        name: "validate_constraint",
        description: `Compile a constraint with Lean against this project's metamodel. Always call this on a constraint before you offer it or save it, and after every change to it. Only "compiledByLean": true means that the constraint is valid; never claim it otherwise.`,
        inputSchema: {
          type: "object",
          properties: {
            constraint: {
              type: "string",
              description: "The constraint code to validate"
            },
            description: {
              type: "string",
              description: "What the user asked for, in their own words. With it, other models check that the constraint says that. Always give it when you know it."
            }
          },
          required: ["constraint"]
        }
      },
      {
        name: "get_domain_info",
        description: "Get information about the domain types, attributes, and pointers available for writing constraints.",
        inputSchema: {
          type: "object",
          properties: {
            typeName: {
              type: "string",
              description: "Optional: specific type to get detailed info about"
            }
          }
        }
      },
      {
        name: "get_constraint_syntax",
        description: "Get the syntax reference for the constraint language, including examples.",
        inputSchema: {
          type: "object",
          properties: {}
        }
      },
      {
        name: "generate_constraint_template",
        description: "Generate a constraint template without using LLM, based on pattern matching. Useful for common constraint patterns.",
        inputSchema: {
          type: "object",
          properties: {
            description: {
              type: "string",
              description: 'Natural language description matching a common pattern (e.g., "every X must have unique Y")'
            }
          },
          required: ["description"]
        }
      }
    ];
  }
  /**
   * Call a tool
   */
  async callTool(call) {
    try {
      switch (call.name) {
        case "translate_constraint":
          return await this.handleTranslateConstraint(call.arguments);
        case "explain_constraint":
          return await this.handleExplainConstraint(call.arguments);
        case "validate_constraint":
          return await this.handleValidateConstraint(call.arguments);
        case "get_domain_info":
          return this.handleGetDomainInfo(call.arguments);
        case "get_constraint_syntax":
          return this.handleGetConstraintSyntax();
        case "generate_constraint_template":
          return await this.handleGenerateTemplate(call.arguments);
        default:
          return {
            content: [{ type: "text", text: `Unknown tool: ${call.name}` }],
            isError: true
          };
      }
    } catch (error) {
      return {
        content: [{ type: "text", text: `Error: ${error.message}` }],
        isError: true
      };
    }
  }
  async handleTranslateConstraint(args) {
    if (!this.translator) {
      return {
        content: [{ type: "text", text: "Domain not configured. Please set a metamodel or domain DSL first." }],
        isError: true
      };
    }
    const description = args.description;
    if (args.existingConstraints) {
      this.translator.updateConfig({
        existingConstraints: args.existingConstraints
      });
    }
    if (!this.llmProvider) {
      const template2 = this.translator.generateTemplate(description);
      return this.withReport(template2, description, template2.success ? "Generated using pattern matching." : "No pattern matched. Consider using LLM-based translation.");
    }
    const result = await this.translator.translate(description);
    if (result.success) {
      return this.withReport(result, description);
    }
    const template = this.translator.generateTemplate(description);
    return template.success ? this.withReport(template, description, "Generated using pattern matching (LLM translation failed).") : this.withReport(result, description);
  }
  async handleExplainConstraint(args) {
    if (!this.explainer) {
      return {
        content: [{ type: "text", text: "Domain not configured. Please set a metamodel or domain DSL first." }],
        isError: true
      };
    }
    const constraint = args.constraint;
    const verbosity = args.verbosity || "normal";
    this.explainer.updateConfig({ verbosity });
    const result = await this.explainer.explainConstraintBlock(constraint);
    if (result.success) {
      return {
        content: [{
          type: "text",
          text: JSON.stringify({
            success: true,
            summary: result.summary,
            explanation: result.explanation,
            severity: result.severity,
            examples: result.examples,
            technicalDetails: result.technicalDetails
          }, null, 2)
        }]
      };
    } else {
      return {
        content: [{
          type: "text",
          text: JSON.stringify({
            success: false,
            error: result.error
          }, null, 2)
        }],
        isError: true
      };
    }
  }
  async handleValidateConstraint(args) {
    if (!this.translator) {
      return {
        content: [{ type: "text", text: "Domain not configured." }],
        isError: true
      };
    }
    const constraint = args.constraint;
    const result = this.translator.validateConstraint(constraint);
    const report = result.valid ? await this.compileDraft(constraint) : null;
    const valid = result.valid && (!this.compile || report?.status === "compiled");
    return {
      content: [{
        type: "text",
        text: JSON.stringify({
          valid,
          compiledByLean: report?.status === "compiled",
          errors: result.errors.concat(report?.errors || []),
          warnings: result.warnings,
          meaningForEveryModel: report?.meanings.length ? report.meanings : void 0,
          ...valid ? await this.doubts(args.description, constraint) : {},
          note: report?.note || void 0
        }, null, 2)
      }],
      isError: !valid
    };
  }
  handleGetDomainInfo(args) {
    if (!this.domainDSL) {
      return {
        content: [{ type: "text", text: "Domain not configured." }],
        isError: true
      };
    }
    const typeName = args.typeName;
    if (typeName) {
      const typeDef = this.domainDSL.typeDefinitions.find((t) => t.name === typeName);
      if (!typeDef) {
        return {
          content: [{
            type: "text",
            text: `Type '${typeName}' not found. Available types: ${this.domainDSL.keywords.join(", ")}`
          }],
          isError: true
        };
      }
      return {
        content: [{
          type: "text",
          text: JSON.stringify({
            name: typeDef.name,
            baseType: typeDef.baseType,
            attributes: typeDef.attributes,
            pointers: typeDef.pointers,
            sets: typeDef.sets,
            containments: typeDef.containments
          }, null, 2)
        }]
      };
    }
    const context = createDomainContext(this.domainDSL);
    return {
      content: [{
        type: "text",
        text: context.typeDescriptions
      }]
    };
  }
  handleGetConstraintSyntax() {
    if (!this.domainDSL) {
      const ctx = {
        systemPrompt: "",
        syntaxReference: "",
        typeDescriptions: "",
        examples: ""
      };
      return {
        content: [{
          type: "text",
          text: "No domain configured yet.\n\n" + (init_domain_context(), __toCommonJS(domain_context_exports)).generateCompactContext({ keywords: [], typeDefinitions: [] })
        }]
      };
    }
    const context = createDomainContext(this.domainDSL);
    return {
      content: [{
        type: "text",
        text: context.syntaxReference + "\n\n" + context.examples
      }]
    };
  }
  async handleGenerateTemplate(args) {
    if (!this.translator) {
      return {
        content: [{ type: "text", text: "Domain not configured." }],
        isError: true
      };
    }
    const description = args.description;
    return this.withReport(this.translator.generateTemplate(description), description);
  }
};

// src/mcp/mcp-handler.ts
function createMCPHandler(config = {}) {
  const server = new ConstraintMCPServer(config);
  return {
    server,
    /**
     * Handle an MCP JSON-RPC request
     */
    async handleRequest(request) {
      try {
        switch (request.method) {
          case "initialize":
            return {
              jsonrpc: "2.0",
              id: request.id,
              result: {
                protocolVersion: "2024-11-05",
                serverInfo: server.getServerInfo(),
                capabilities: {
                  tools: {}
                }
              }
            };
          case "tools/list":
            return {
              jsonrpc: "2.0",
              id: request.id,
              result: {
                tools: server.listTools()
              }
            };
          case "tools/call":
            const params = request.params;
            const result = await server.callTool({
              name: params.name,
              arguments: params.arguments || {}
            });
            return {
              jsonrpc: "2.0",
              id: request.id,
              result
            };
          case "shutdown":
            return {
              jsonrpc: "2.0",
              id: request.id,
              result: null
            };
          default:
            return {
              jsonrpc: "2.0",
              id: request.id,
              error: {
                code: -32601,
                message: `Method not found: ${request.method}`
              }
            };
        }
      } catch (error) {
        return {
          jsonrpc: "2.0",
          id: request.id,
          error: {
            code: -32603,
            message: error.message
          }
        };
      }
    },
    /**
     * Update server configuration
     */
    setDomainDSL(dsl) {
      server.setDomainDSL(dsl);
    },
    setMetamodel(metamodel) {
      server.setMetamodel(metamodel);
    },
    setLLMProvider(provider) {
      server.setLLMProvider(provider);
    },
    /**
     * Create Express middleware for WebGME router integration
     */
    expressMiddleware() {
      return async (req, res, next) => {
        if (req.method !== "POST") {
          return next();
        }
        try {
          const request = req.body;
          if (!request.jsonrpc || request.jsonrpc !== "2.0") {
            return res.status(400).json({
              jsonrpc: "2.0",
              id: null,
              error: {
                code: -32600,
                message: "Invalid Request: not a valid JSON-RPC 2.0 request"
              }
            });
          }
          if (request.id === void 0 || request.id === null) {
            return res.status(202).end();
          }
          const response = await this.handleRequest(request);
          res.json(response);
        } catch (error) {
          res.status(500).json({
            jsonrpc: "2.0",
            id: null,
            error: {
              code: -32603,
              message: error.message
            }
          });
        }
      };
    },
    /**
     * Create a simple HTTP handler
     */
    httpHandler() {
      return async (body) => {
        const request = JSON.parse(body);
        const response = await this.handleRequest(request);
        return JSON.stringify(response);
      };
    }
  };
}

// src/routers/leanllm/nl-entry.ts
function attrType(type) {
  if (type === "integer" || type === "int") return "int";
  if (type === "float") return "float";
  if (type === "boolean" || type === "bool") return "bool";
  return "string";
}
function vocabularyToDSL(rootType, types) {
  const list = (types || []).filter(function(type) {
    return type && type.name;
  });
  const typeDefinitions = list.map(function(type) {
    return {
      name: type.name,
      baseType: type.baseType || null,
      mixins: type.mixins || [],
      childMin: type.childMin ?? null,
      childMax: type.childMax ?? null,
      attributes: (type.attributes || []).map(function(attr) {
        return { name: attr.name, type: attrType(attr.type), leanType: "String" };
      }),
      pointers: (type.pointers || []).map(function(pointer) {
        return {
          name: pointer.name,
          targetTypes: pointer.targetTypes || [],
          optional: pointer.min === 0
        };
      }),
      sets: (type.sets || []).map(function(set) {
        return {
          name: set.name,
          memberTypes: set.memberTypes || [],
          min: 0,
          max: null,
          members: []
        };
      }),
      containments: (type.containments || []).map(function(child) {
        return {
          childType: child.childType,
          min: child.min || 0,
          max: child.max === void 0 ? null : child.max
        };
      })
    };
  });
  return {
    mainType: rootType,
    keywords: typeDefinitions.map(function(type) {
      return type.name;
    }),
    typeDefinitions
  };
}
var bareDSL = {
  keywords: [],
  typeDefinitions: []
};
function explainText(constraint) {
  const explainer = new ConstraintExplainer({
    domainDSL: bareDSL,
    includeExamples: false,
    verbosity: "brief"
  });
  const trimmed = String(constraint || "").trim();
  if (/^constraint\s+/m.test(trimmed)) {
    return explainer.explainConstraintBlock(trimmed);
  }
  return explainer.explainExpression(trimmed);
}
function translateText(input) {
  const provider = { complete: input.complete };
  const translator = new NLConstraintTranslator({
    domainDSL: vocabularyToDSL(input.rootType, input.types),
    llmProvider: provider,
    existingConstraints: input.existing || "",
    rootType: input.rootType,
    check: input.check
  });
  return translator.translate(input.description);
}
function crossCheckText(input) {
  return crossCheck({
    description: input.description,
    constraint: input.constraint,
    notes: input.notes,
    domain: vocabularyToDSL(void 0, input.types),
    complete: input.complete
  });
}
// Annotate the CommonJS export names for ESM import in node:
0 && (module.exports = {
  createMCPHandler,
  crossCheckText,
  domainNotes,
  explainText,
  translateText,
  vocabularyToDSL
});
