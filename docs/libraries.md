# Rules that travel with libraries

A WebGME library is a project imported into another project. When a library is imported or updated, its root comes with
the registry of its own project's root. So a rule set kept there, in the registry `constraints` as a project keeps its
own, travels with the library. CheckWithLean checks those rules together with the project's own. A project that
integrates several languages then gets each language's rules, with their proofs, without writing them again, and adds
only the rules that link the languages.

## What the plugin does

For the model being checked, an instance of some concept `S`:

1. It reads the project's own rule set, and the rule set of every library, including libraries inside libraries
   (`ALC_EP_Meta.SEAM`).
2. A library's text may hold several rule sets, each starting with its own `constraintset … for …` line. A set is
   included when it is for `S`. The others are left out, and so is a project's own set for another concept.
3. A library's rules name concepts as the library's own project names them. In the integrating project, a name that is
   no longer unique has a longer key ([naming](naming.md)): SEAM's `Context` becomes `ALC_EP_Meta.SEAM.Context`.
   The plugin gives each name the project's key, using the same naming function, so the rules mean what they meant in
   the library. Attribute, pointer and set names (after `.`, `->`, `[`) are left as they are.
4. Each rule and definition of a library gets the library's name in front: `SEAM__GoalsSupported`. The full name is
   used when two libraries have the same short name.
5. The sets are joined into one rule set for `S`, and that is checked like any other. The verdicts, proofs, translation
   checks and theorems for every model are exactly those of the same rules written as the project's own. Nothing in
   what a rule means changes.

The evidence records the library sets in the check, and the name each rule has (`librarySets`). The option *Include the
rules of libraries* (`libraryRules`, on by default) turns this off.

A library's rule that uses a variable named like one of its concepts whose key changed is refused, with a message, rather
than renamed by guesswork.

## Theories of a library

A rule with `always`, `never` or `eventually`, or one that uses a function of a theory, names the theory with
`uses <Name>` ([always](always.md)). A theory is Lean code. It is never taken from a project, a library included: Lean
code can do anything the server can. A library's rules name their theory; the server provides it.

**Installing a library's theory on a server.** Put the theory's two files, `<Name>.json` and `<Name>.lean`, in the folder
named after the library, under one of the theory folders:

```
<app>/theories/<Library>/<Name>.json
<app>/theories/<Library>/<Name>.lean
```

`<Library>` is the library's own name (`SEAM`, not `ALC_EP_Meta.SEAM`). The theory folders are, in this order:
`$WEBGME_LEAN_THEORIES`, `<app>/theories`, and `node_modules/webgme-lean/theories`. A theory that is not in the library's
folder is looked for at the top of the same folders, as for a project's own rules. Restart the server after adding one.

**Compatibility check.** A theory names the concepts it is about, as the library names them: its `scope`, the concepts
it `reads`, and the start, step and state concepts of its runs. Before Lean runs, the plugin looks up each of these
in the library. If one is missing, for example because the library was updated and a concept was renamed or removed,
the check stops with an error that names the theory, the library and the concept. Otherwise the theory gets the
project's keys for those concepts, as the rules do.

The check is about names. It does not say that the theory still describes the library correctly. That is up to the
person who installs it.

## Limits

- A library keeps one text, which may hold several rule sets. The project's own text is one rule set, for one concept,
  as before.
- A library's rules can name only concepts of that library, including its own libraries. Rules that link two
  libraries belong to the library or project that holds them both.

## Example

`experiments/integration` in nfm2027-bluerov gives the rules for ALC models to the libraries they belong to:
- SEAM gets the safety argument of one GSN model and the requirements;
- ALC_EP_Meta, which integrates SEAM, gets the safety argument across GSN models, the GSN ids, and the coverage between
  hazards, barriers, functions and requirements.

It checks BlueROV2 with the rules from the libraries and with the same rules as the project's own, and finds the same
verdicts, proofs and translation checks.
