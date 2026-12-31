# Releasing webgme-lean

In short: the [version number](#version-numbers) says whether verdicts, rules or the setup can differ; the
[changelog](#the-changelog) says what changed, entry by entry, as the work is done; the [release notes](#release-notes) say
it once more for somebody who decides whether to upgrade; and a release is [a checklist](#before-a-release) and then
[six steps](#a-release).

## Version numbers

`MAJOR.MINOR.PATCH`, after [Semantic Versioning](https://semver.org). webgme-lean reports verdicts, so one rule comes before
the others: **the same rule on the same model must not get another verdict from a patch.**

What the version number makes promises about:

1. Verdicts: the result of a rule on a model, the elements it names, and what each label means.
2. The rule language, and the format of theories.
3. How an app is set up: the paths and settings in [packaging.md](packaging.md), the plugin's id and its options, the
   names in `webgme-setup.json`, the folders it reads (`theories`, `lean`), and the environment variables for the
   language model.
4. What is stored: rules in a project, `results.json`, `evidence.json` and the evidence database.
5. What it needs: the versions of Node, WebGME and Lean.

Everything else can change at any time: the text of generated Lean files, the looks of the editor, the functions exported by
`dist/`, and anything from a language model.

### Before 1.0

| Change | Raises | Example |
| --- | --- | --- |
| Any verdict can differ, also from *No verdict* to a real one | Minor | A fix in how a rule is put into Lean |
| The rule language or theories, also additions | Minor | A new keyword |
| An app must change its setup, or stored data is read differently | Minor | A renamed path |
| A new version of Lean, or a higher minimum of Node or WebGME | Minor | Lean 4.37 to 4.38 |
| A new feature | Minor | Another panel |
| Anything else | Patch | A crash, a message, speed, a dependency, documentation |

`npm install webgme-lean` writes `^0.1.0`, which accepts 0.1.1 but not 0.2.0. So nobody gets different verdicts without
choosing to. A paper or a safety case should name one exact version, such as `0.1.0`.

### From 1.0

1.0 comes when the rule language and the stored formats have stayed the same for two minor releases, and somebody outside
the project uses it. Then:

- **Major:** the documented meaning of a rule changes, a rule that was valid no longer is, or an app or stored data must change.
- **Minor:** additions, a new version of Lean, and corrected verdicts (the documented meaning stays, we had it wrong).
- **Patch:** anything else.

### A wrong verdict

If a released version could say *Holds* for a rule that does not hold, or *Broken* for one that does:

1. Release the fix as a new minor version, with an entry under **Verdicts** that says which rules were affected and since when.
2. Mark the affected versions: `npm deprecate webgme-lean@"<0.2.0" "Wrong verdict for ..., use 0.2.0"`.
3. Add the case to `test/common`, so that it cannot return.

### Older versions

Only the newest version gets fixes. Before 1.0 there are no patches to an older minor: the fix is in the next release.

### Trial versions

`0.2.0-rc.1`, published under the tag `next`. Nobody gets it without asking for it. Its changes stay under Unreleased.

## The changelog

`CHANGELOG.md` is for people who use the package. It follows [Keep a Changelog](https://keepachangelog.com), with two headings of
our own.

1. A pull request that users can notice adds its entry under **Unreleased** itself. Internal changes get none.
2. Headings, in this order, only those that are needed: **Verdicts**, **Requirements**, **Added**, **Changed**, **Removed**, **Fixed**,
   **Security**.
3. A change that can alter a verdict is always under **Verdicts**, even if it is also a fix. It says which rules, from what to what.
4. One entry is one change, in one or two plain sentences: what a user sees, not how it was done. If the user has to do
   something, the entry says what.
5. At a release, Unreleased becomes `## [0.1.0] - 2027-01-04` (year, month, day), and a new empty Unreleased goes above it.
6. The section of a released version is not rewritten. Corrections go into the next one.

Example:

```markdown
### Verdicts

- `unique` now compares numbers by value: 1 and 1.0 were different before. A rule that held can now be broken.
```

## Release notes

The changelog is written entry by entry while the work is done. The release notes are the text of the GitHub release,
written once, for somebody who decides whether to upgrade. In this order:

1. **Verdicts**, in one line: `Verdicts: unchanged.` or `Verdicts: can differ for ..., see below.`
2. **The section of the changelog**, as it is.
3. **To upgrade**, only if a user has to do something: the steps in order.
4. **Checked with**: Node, the oldest and the newest WebGME of the install test, and Lean (`lean/lean-toolchain`).
5. **Reference models**: which commit of nfm2027-bluerov was run (step 2 of a release) and what came out, as
   `same verdicts as 0.1.0`, or the differences, each with the changelog entry that explains it.

```markdown
Verdicts: unchanged.

### Added
- ...

**Checked with** Node 22 and 24, WebGME 2.50.0 and 2.53.0, Lean 4.37.0.
**Reference models** nfm2027-bluerov at 064d621: same verdicts as 0.1.0.
```

### What is kept from one release to the next

| What | Where | For |
| --- | --- | --- |
| The tag `v0.2.0` | git | The source of the version |
| The release notes | The GitHub release | Deciding on an upgrade |
| `webgme-lean-0.2.0.tgz` | npm, and attached to the GitHub release | The file that passed the checks |
| `results.md` of the reference models | Attached to the GitHub release | The next release compares its verdicts with this file |

The last one is the baseline: "verdicts unchanged" in the next notes means unchanged from that file.

## Before a release

No machine makes these checks, so somebody goes through them, on the release branch.

| Check | How |
| --- | --- |
| `main` is green, and so was last night | `gh run list --branch main --limit 6` |
| Every change a user can notice is in the changelog | Read `git log v0.1.0..main --oneline` beside Unreleased. A change that can alter a verdict is under **Verdicts** |
| The README says what the package does now | Read it against the changelog section: the results table, *What you have to trust*, the table of forms |
| The picture in the README is of this version | `node scripts/readme-screenshot.js`, if the dialog or its words changed. It does what *Try it* says and takes the picture |
| A changed requirement (Node, WebGME, Lean) is in the changelog, under **Requirements** | `check-release.js` compares the documents with `package.json` and `lean-toolchain`, but cannot know that one changed |
| `THIRD-PARTY-NOTICES.txt` lists what the package holds | Only if a dependency or a bundle (`npm run bundle`) changed |
| The package holds what it should, and nothing else | `npm pack --dry-run` |
| A new environment variable does not start with `WEBGME_` | A webgme-cli studio reads every such variable as a setting and refuses to start on one it does not know. `test/common/env.spec.js` checks the ones the code reads |

## What is checked automatically

| When | What | File |
| --- | --- | --- |
| Every push and pull request | All tests on Node 22 and 24. The package is installed as a plain server, a server with login and a webgme-cli studio; in each, rules are checked against expected results and the tab is opened | `checks.yml` |
| Every night | Known vulnerabilities in what users install; the install test with the newest WebGME | `nightly.yml` |
| A GitHub release | Tag, `package.json`, changelog and the versions named in the documents agree (`scripts/check-release.js`); then all the checks above; then the tested file goes to npm | `release.yml` |

The install test runs here too: `npm run test:install`, after `npx playwright install chromium-headless-shell` once. It takes its setup
from the code in `packaging.md`, so the guide is tested with it.

## A release

1. On a branch `release/0.2.0`: go through [Before a release](#before-a-release). Then `npm version 0.2.0 --no-git-tag-version`,
   and give the changelog section its number and date. Check with `node scripts/check-release.js v0.2.0`.
2. Run the reference models against this branch: `node scripts/results.js` in nfm2027-bluerov, and compare
   `out_results/results.md` with the file attached to the release before. Verdicts may differ only where the changelog says so.
   By hand, as long as that repository is private.
3. Merge into `main` when the checks are green.
4. Publish a GitHub release with the tag `v0.2.0` and the [release notes](#release-notes) as its text, and attach
   `results.md`. Mark trial versions as pre-release.
5. When the workflow is done, a maintainer approves the package on npmjs.com under *Staged Packages*, or with
   `npm stage approve <id>`.
6. `node test/install/run.js webgme-lean@0.2.0` tries what npm now serves. Attach the `.tgz` to the GitHub release, and
   move the projects that use webgme-lean (nfm2027-bluerov) to the new version.

A published version is never replaced or removed. If it is bad, deprecate it and release a fix.

## The first release, by hand

npm lets a workflow publish only after the package exists. So once, as an npm user with two-factor login:

1. Steps 1 to 3 above, for 0.1.0. In step 1, also take the line **Not on npm yet** out of `packaging.md`;
   `check-release.js` asks for it.
2. In a clean checkout of `main`:

   ```bash
   npm ci && npm pack
   MONGO_URL=mongodb://127.0.0.1:27017 node test/install/run.js webgme-lean-0.1.0.tgz
   npm login
   npm publish webgme-lean-0.1.0.tgz
   git tag v0.1.0 && git push origin v0.1.0
   ```

3. Let npm trust the release workflow, only for packages that a maintainer approves:

   ```bash
   npm install -g npm@^11.15.0
   npm trust github webgme-lean --file release.yml --repo webgme/webgme-lean --env npm --allow-stage-publish
   ```

   On npmjs.com, under the package's *Publishing access*, choose *Require two-factor authentication and disallow tokens*.
   npm drops the trust if the workflow does not publish within two days. So release `0.1.1-rc.1` right away, which also tries the workflow.
4. Add the other maintainers: `npm owner add <npm user> webgme-lean`.
5. Publish the GitHub release for `v0.1.0`. The workflow runs the checks and sends nothing, since npm has this version already.
