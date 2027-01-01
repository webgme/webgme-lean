# Evidence store

Keeps, for every commit, which theorems Lean proved about the model in that commit. It is a router inside the
WebGME server (`src/routers/evidence`): no second process and no webhook. It has its own database and its own page at
`/evidence`, and nothing in the model changes.

```text
WebGME storage ── commit ──▶ evidence router ── looks up the input hash ──▶ MongoDB
       ▲                            │
       └─ CheckWithLean on that commit, as the user who made it ─┘   only when the input is new
```

## What happens on a commit

1. WebGME's storage announces the commit inside the server, with its project and the user who made it. Nothing
   outside the server can announce a commit. Everything that is recorded is read back from WebGME, with that
   user's rights.
2. CheckWithLean runs with `listTargets` and names the **elements to check**: every element of the
   project, outside its libraries, whose concept a rule set is written for. The sets are the project's own
   (in the root's registry) and those its libraries carry ([libraries.md](libraries.md)); a set for ROOT
   applies wherever a check runs but names no element by itself. Nothing about what to check is configured
   in the store.
3. For each element, CheckWithLean runs with `generateOnly` and returns the **input hash**: SHA-256 over
   the three generated Lean modules, the library files they rest on and the Lean version. If a result for
   that hash is stored, the element points to it. Otherwise CheckWithLean runs Lean on the element, with
   every rule set written for it, and the new result is stored.
4. Each element's result is split by where its rules came from: the project, each library, and the
   metamodel (the META check). The commit's summary says, per source, whether its rules hold on every element
   it was checked on, or on how many they are broken.

Every commit is checked. Commits wait in a queue and are handled one at a time, in order.

## What is stored

| Collection | One document per | Holds |
| --- | --- | --- |
| `proofs` | input hash | Every theorem with its result, the Lean version, the time taken, and the first commit |
| `records` (GridFS) | input hash | The run record: the Lean project as it ran, the claimed theorems and the script that rechecks them ([rechecking.md](rechecking.md)), gzipped |
| `evidence` | commit and checked element | Status, the input hash, whether an earlier result was reused, and the result per source |
| `evidence` | commit (`checkId` `*`) | The commit's status, how many elements were checked and reused, and per source: status, on how many elements broken, of how many |

The run record contains the same data as `evidence.json`, so it can be read without the database. It is kept here,
next to its proof, and not in WebGME's blob storage: the store holds all of a result, and removing a proof's documents
removes all of it. With `mongoUri: 'memory'` the records are kept in memory too.

A check hands its run record to the store through a folder on the server (`lean/Generated/records/`), which the store
empties as it reads it; so the store must run in the WebGME server that runs the checks (it does, as a router).

For a failed constraint the record also lists the elements that break it (`brokenBy`): the elements
of a `forall` for which the condition is false, or the elements of a `unique` that share a value. Lean
computes the list from the same collection and condition as the theorem, and the list is then proved as well
([the proof of a broken rule](lean-encoding.md#the-proof-of-a-broken-rule)). Constraints of other shapes, such as `exists`, have an empty list.

The page has one column per source: *Project*, *Library &lt;name&gt;* for each library, and *Metamodel*. A cell
says whether that source's rules hold on all the elements it was checked on, or on how many they are broken;
clicking it lists the elements, broken ones first, each with its rules. The page shows each rule with the labels from [lean-encoding.md](lean-encoding.md#what-a-result-says), and under it,
folded, what the rule means for every model: the sentences of the theorems that the generator writes for each rule form
(such as `supported`) and Lean proves with the rule, for any model, not only this one. Elements are named by where they
sit in the project, by names (`ALC / Assurance / BlueROV AC`; the places of broken elements are counted from the checked
element). Each has a *show in WebGME* link that opens the editor at that commit on its parent with it selected; node
paths appear only in these links. A theorem is `proved` only if Lean finished and no generated definition is broken. A run that was
stopped, or whose record is about another commit or input, is shown as an error and is not stored.

## Telling the user

When the last check of a commit is done and nothing else of the project is waiting, the store posts
one message to WebGME's `POST /api/projects/<owner>/<name>/notification`, as the user who made the commit. Every editor
that has the project open shows it among its notifications, with that user's id; clicking it opens the page
at that commit:

```text
ann: Commit aaf186a: evidence is ready
```

Catching up on many commits therefore ends in one message, about the newest. `notify: false` in the
options turns this off. The endpoint is new in webgme-engine 2.35.0, and the clickable link in webgme 2.53.0's
notification list; with an older engine the store logs `no notification` and goes on.

## Users and rights

- **Checks run as the user who made the commit.** The router asks WebGME's login system for a token for that user and
  calls WebGME with it, so a check reads exactly what that user may read. No password or service account is stored.
- **Commits found at start-up** (made while the server was down) are listed as the project's `checkAs` user (default: the
  project's owner; set it when an organization owns the project) and checked as their author.
- **The page shows a project only to users who may read it in WebGME.** Its list, commits, elements and proofs answer
  "not followed" otherwise, and only such a user can ask for a check (as themselves).
- With login off, WebGME takes every call as its guest user, as for the rest of WebGME.

## Using it

One entry in the server's configuration:

```js
config.rest.components.evidence = {
    src: path.join(lean, 'src/routers/evidence/evidence.js'),
    mount: 'evidence',
    options: {
        projects: [{projectId: 'guest+BlueROVRules', constraintsOnly: ['Modeling']}],
        // mongoUri: 'mongodb://127.0.0.1:27017/my_evidence',   // or 'memory'
        // notify: false
    }
};
```

- `projects`: the projects to follow, `{projectId, branch?, constraintsOnly?, checkAs?}`. `constraintsOnly` lists
  concepts whose elements are checked without META rules (for very large ones).
- `mongoUri`: where results are kept. Default: WebGME's own MongoDB server (`config.mongo.uri`), in a database named
  after WebGME's with `_evidence` added. `'memory'` keeps them only until the server stops, for trying it out.

Restart the server and open `/evidence`. If the store cannot start, for example because MongoDB is not reachable, WebGME
runs on without it and the page says so. nfm2027-bluerov's `config/config.evidence.js` is an example.

## Limits

- Commits are heard only while the server runs. When it starts, the store looks through the last 100 commits of each
  followed project and queues those without evidence. Older ones can be checked from the API.
- With several WebGME servers behind one address, each hears only the commits made through it; run the store on one
  of them only if all commits go through it.
- A run record is given only to users who may read a followed project that has its result, as the proof is
  (`GET /api/proofs/<input hash>/record`).
- Results are only as trustworthy as the database: nothing is signed. Anyone can recheck one with Lean alone:
  *Download for rechecking* on the page gives its run record, whose `recheck/` folder rebuilds the Lean project
  and checks every claimed theorem ([rechecking.md](rechecking.md)).
- The path from the model to the Lean files is trusted, as for every check here.
