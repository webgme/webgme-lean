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
2. CheckWithLean runs with `generateOnly` and returns the **input hash**: SHA-256 over the three
   generated Lean modules, the library files they rest on and the Lean version.
3. If a result for that hash is stored, the commit points to it. Otherwise CheckWithLean runs Lean,
   and the new result is stored.

Every commit is checked. Commits wait in a queue and are handled one at a time, in order.

## What is stored

| Collection | One document per | Holds |
| --- | --- | --- |
| `proofs` | input hash | Every theorem with its result, the Lean version, the time taken, the first commit, and the id of the run record (all Lean files) in WebGME's blob storage |
| `evidence` | commit and check | Status, the model's root hash, the input hash, and whether an earlier result was reused |

The run record contains the same data as `evidence.json`, so it can be read without the database.

For a failed constraint the record also lists the elements that break it (`brokenBy`): the elements
of a `forall` for which the condition is false, or the elements of a `unique` that share a value. Lean
computes the list from the same collection and condition as the theorem, and the list is then proved as well
([the proof of a broken rule](lean-encoding.md#the-proof-of-a-broken-rule)). Constraints of other shapes, such as `exists`, have an empty list.

The page shows each rule with the labels from [lean-encoding.md](lean-encoding.md#what-a-result-says), and under it
what the rule means for every model. A theorem is `proved` only if Lean finished and no generated definition is broken. A run that was
stopped, or whose record is about another commit or input, is shown as an error and is not stored.

## Telling the user

When the last check of a commit is done and nothing else of the project is waiting, the service posts
one message to WebGME's `POST /api/projects/<owner>/<name>/notification`. Every editor that has the
project open shows it among its notifications, with the sender's user id:

```text
guest: Lean checked commit aaf186a: 1 of 4 rule sets hold (Requirements holds, ...). Details: /evidence/?project=guest%2BBlueROV
```

Catching up on many commits therefore ends in one message, about the newest. `"notify": false` in the
settings turns this off; `"pageUrl"` changes the address in the message (default `/evidence/`). The
endpoint is new in webgme-engine (branch `feature/notification`); with an engine that does not have it
the service logs `no notification` and goes on.

## Using it

An app needs MongoDB for WebGME's projects **and** users (`gmeauth.js`, not `memorygmeauth.js`), because
WebGME looks up webhook addresses there. nfm2027-bluerov is the example:

- `config/config.evidence.js`: the webhook and the page at `/evidence`;
- `config/evidence.json`: addresses, and which constraint file is checked on which node;
- `evidence.js`: starts the service.

New projects get the webhook when they are created. For an existing project, add it with
`PUT /api/projects/<owner>/<name>/hooks/evidence`.

## Limits

- The service has no login and listens on 127.0.0.1 only. Others reach it through WebGME's
  `/evidence`, which uses WebGME's login and does not pass the webhook on.
- It calls WebGME without a token, so it works only when authentication is off.
- WebGME sends each webhook once. When it starts, the service therefore looks through the last 100
  commits and queues those without evidence. Older ones can be checked from the API.
- Results are only as trustworthy as the database: nothing is signed. To recheck one, run Lean on the
  files in its run record.
- The path from the model to the Lean files is trusted, as for every check here.
