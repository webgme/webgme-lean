# Evidence store

Keeps, for every commit, which theorems Lean proved about the model in that commit. It is a separate
service that WebGME notifies through a webhook. It is not an add-on, so it has its own process, its
own database and its own page, and nothing in the model changes.

```text
WebGME ── COMMIT webhook ──▶ evidence service ── looks up the input hash ──▶ MongoDB
   ▲                               │
   └── CheckWithLean on that commit ┘   only when the input is new
```

## What happens on a commit

1. WebGME posts the commit's hash to `/webhook`. Only the hash is used; everything that is recorded is
   read back from WebGME.
2. CheckWithLean runs with `listTargets` and names the **elements to check**: every element of the
   project, outside its libraries, whose concept a rule set is written for. The sets are the project's own
   (in the root's registry) and those its libraries carry ([libraries.md](libraries.md)); a set for ROOT
   applies wherever a check runs but names no element by itself. Nothing about what to check is configured
   in the service.
3. For each element, CheckWithLean runs with `generateOnly` and returns the **input hash**: SHA-256 over
   the three generated Lean modules, the library files they rest on and the Lean version. If a result for
   that hash is stored, the element points to it. Otherwise CheckWithLean runs Lean on the element, with
   every rule set written for it, and the new result is stored.
4. Each element's result is split by where its rules came from: the project, each library, and the
   metamodel (META rules). The commit's summary says, per source, whether its rules hold on every element
   it was checked on, or on how many they are broken.

Every commit is checked. Commits wait in a queue and are handled one at a time, in order.

## What is stored

| Collection | One document per | Holds |
| --- | --- | --- |
| `proofs` | input hash | Every theorem with its result, the Lean version, the time taken, the first commit, and the id of the run record (all Lean files) in WebGME's blob storage |
| `evidence` | commit and checked element | Status, the input hash, whether an earlier result was reused, and the result per source |
| `evidence` | commit (`checkId` `*`) | The commit's status, how many elements were checked and reused, and per source: status, on how many elements broken, of how many |

The run record contains the same data as `evidence.json`, so it can be read without the database.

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

When the last check of a commit is done and nothing else of the project is waiting, the service posts
one message to WebGME's `POST /api/projects/<owner>/<name>/notification`. Every editor that has the
project open shows it among its notifications, with the sender's user id; clicking it opens the page
at that commit:

```text
guest: Commit aaf186a: evidence is ready
```

Catching up on many commits therefore ends in one message, about the newest. `"notify": false` in the
settings turns this off; `"pageUrl"` changes the address of the link (default `/evidence/`). The
endpoint is new in webgme-engine 2.35.0, and the clickable link in webgme 2.53.0's notification list; with an
older engine the service logs `no notification` and goes on.

## Using it

An app needs MongoDB for WebGME's projects **and** users (`gmeauth.js`, not `memorygmeauth.js`), because
WebGME looks up webhook addresses there. nfm2027-bluerov is the example:

- `config/config.evidence.js`: the webhook and the page at `/evidence`;
- `config/evidence.json`: addresses, and the projects to follow, `[{"projectId", "branch"?, "constraintsOnly"?}]`.
  `constraintsOnly` lists concepts whose elements are checked without META rules (for very large ones);
- `evidence.js`: starts the service.

New projects get the webhook when they are created. For an existing project, add it with
`PUT /api/projects/<owner>/<name>/hooks/evidence`.

## Limits

- The service has no login and listens on 127.0.0.1 only. Others reach it through WebGME's
  `/evidence`, which uses WebGME's login and does not pass the webhook on.
- It calls WebGME without a token, so it works only when authentication is off.
- WebGME sends each webhook once. When it starts, the service therefore looks through the last 100
  commits and queues those without evidence. Older ones can be checked from the API.
- Results are only as trustworthy as the database: nothing is signed. Anyone can recheck one with Lean alone:
  *Download for rechecking* on the page gives its run record, whose `recheck/` folder rebuilds the Lean project
  and checks every claimed theorem ([rechecking.md](rechecking.md)).
- The path from the model to the Lean files is trusted, as for every check here.
