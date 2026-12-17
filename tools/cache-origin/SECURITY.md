# Security contract and cache recovery

The CI publisher, its upload credential and the origin operator are trusted to supply correct
compiled outputs. HTTPS authenticates the origin and protects transport; the SHA-256 publication
inventory detects corruption and inconsistent uploads. Neither proves that an output came from
the claimed source. Lake's native artifact identifiers and download checks use a nonsecure
64-bit hash. This service preserves that protocol; it adds no cryptographic producer attestation.

The service rejects changes to keys that still exist. After GC removes a key it retains no
permanent commitment or retirement record, so an authorized writer can publish that key again.
This is intentional under the trusted-writer contract. The normal publisher uploads only new
validated `main` builds. GC retention is a storage policy, not a reader authorization deadline:
already downloaded artifacts remain usable. The nginx example sends `Cache-Control: no-store`
instead of promising that a collected URL is immutable for a year.

A stolen publisher credential violates the contract. It can publish malicious mappings and
artifacts under unused keys even if old keys are protected forever. An origin operator can also
change the bytes served. A permanent ledger would constrain replacement after GC, but would not
establish a trustworthy cache in either case; it is not part of this design. If that stronger
threat model becomes required, revisit authenticated provenance and reader verification together,
rather than treating a server-side ledger as protection against a compromised writer.

Incremental publication preserves this contract: the probe is an authenticated hint, and the
commit checks the complete mapping/inventory and verifies every omitted retained object while
holding the publication/GC lock. A missing object fails the commit before mapping installation.
The probe creates no reservation, durable digest commitment or authorization to skip validation.
Its response is not proof that an archive will remain available. To avoid re-hashing unchanged
immutable public files on every probe and commit, the server keeps a volatile in-memory SHA-256
cache keyed by each object's full `syscall.Stat_t` metadata `(Dev, Ino, Size, Mtim, Ctim, Mode,
Uid, Gid)` after `Lstat` and `safeFile` checks, bounded by the live public store and evicted on
GC or deletion. This catches file removal, replacement (new inode), truncation, `chmod`/`chown`,
symlink substitution and normal writes because those metadata fields change; silent underlying
storage bitrot that alters file bytes without changing filesystem metadata is detected only on a
cache miss (for example, on cold start after a server restart).

## If a publisher, origin or restored output is compromised

Treat this as a cache incident across every propagation path. MIT outputs can enter a local
Lake cache, `.lake`, the shared Actions `.lake` cache, merge-queue handoffs and staged publication
artifacts, and can subsequently be republished to **both MIT and GCS**. Disabling one URL or
changing only the HTTP password is insufficient.

The **bump bucket** is a third origin and a second publisher, and belongs to the same incident
([`scripts/cache/README.md`](../../scripts/cache/README.md#the-bumpnext-bucket)). Manual Lean CI
runs on `bump/next` publish to it under the `bump-cache-writer` identity, and pin-changing
same-repo PRs into `main`, their merge-group builds, and the first builds of `main` on new pins
read it. An output that a `main` build reused is then saved in `main`'s
`.lake/build` snapshot, handed to later merge groups and published to **both MIT and the main
GCS bucket** as an output of `main`. So a compromise of anything that feeds the bump bucket is
a compromise of the main origins from the first `main` run that read it: the `bump/next` branch
(its sources and its workflow files, which a manual run uses), an account or token that can
update it (including the secret `BUMP_NEXT_TOKEN`), a run on it, the bump writer identity or the
bucket itself. `DISABLE_BUMP_CACHE_ON_MAIN` and removing `BUMP_CACHE_BUCKET` stop further
lookups only; they recall nothing already reused. Conversely, runs on `bump/next` restore from
the main origins, so a compromise of those reaches the bump bucket. Compiled Lean outputs can execute code, so
also assess affected build machines and credentials; use fresh trusted runners or reimage a
machine when its integrity cannot be established.

The repository maintainer and both origin operators must coordinate the following sequence.
These are incident actions, not normal deployment steps. Preserve evidence privately before
deleting suspect objects; do not copy the suspect outputs into a replacement cache.

1. **Stop propagation.** Disable cache-consuming/build/publishing workflows and cancel their
   running and queued runs before cleanup. Stop MIT nginx, publisher and GC services; quarantine
   GCS public reads and its writer identity too. Record the existing nonsecret configuration,
   set `CACHE_SERVER_PUBLISH_ENABLED=false`, remove `LAKE_CACHE_BUCKET`, and set
   `DISABLE_BUILD_HANDOFF=1` and `DISABLE_CACHE_RESTORE=true`. For the bump bucket, disable
   the `bump/next` workflow (`bump-next.yml`), cancel every run on `bump/next` and every
   `main`, merge-group, or bump-PR run that may have read the bucket, set
   `DISABLE_BUMP_CACHE_ON_MAIN=1` and remove
   `BUMP_CACHE_BUCKET`. `DISABLE_CACHE_RESTORE` prevents restoration
   and shared-cache saving in updated workflows and causes the local restoration helpers and
   handoff tool to skip their work. Older workflow revisions do not implement this switch;
   disabling/canceling them is essential. On the dedicated MIT VM, stopping nginx also stops
   anonymous reads. For the GCS policy installed by `setup-gcs.sh`, revoke
   `allUsers`/`roles/storage.legacyObjectReader` and the cache writer's object permissions;
   inspect the live policy for additional access rather than assuming these are the only grants.
   Do the same on the bump bucket (`gs://complexitylib-bump-cache`) for `allUsers` and
   `bump-cache-writer`, and remove that writer's `roles/iam.workloadIdentityUser` binding or
   disable the provider `bump-next` of the pool `github-bump`, so that no run on `bump/next`
   can publish. Its kill switches remove public read only; they do not stop the writer.
2. **Invalidate secondary copies.** Delete the repository's Actions caches after every old run
   is stopped. In an authenticated maintainer shell:

   ```bash
   gh cache delete --repo cslib-community/cslib-frontier --all --succeed-on-no-caches
   gh api --paginate repos/cslib-community/cslib-frontier/actions/artifacts \
     --jq '.artifacts[] | [.id, .name] | @tsv'
   ```

   Inspect that artifact list and delete all compiled build handoffs and staged publication
   artifacts (`lake-publication-…` and, from runs on `bump/next`, `bump-publication-…`) from the
   incident window, using `gh api --method DELETE
   repos/cslib-community/cslib-frontier/actions/artifacts/<id>` for each selected ID. Include
   merge-group and `main` runs, not just the run that first downloaded MIT bytes, and when the
   bump bucket is involved every `main` run since the first one whose step *Restore build
   outputs published by bump/next* ran: their snapshots and publications carry what it reused.
   Establish the window from the workflow logs, where that step prints the `bump/next` revision
   it restored. Do not rerun
   an old producer attempt to manufacture a replacement. Keep the original origins quarantined;
   a lifecycle policy is not an immediate purge, and GC will not purge its newest mapping.
3. **Rotate recovery identity and credentials.** Set `CACHE_RECOVERY_GENERATION` to a new,
   never-used value of 1–64 letters, digits, dots, underscores or hyphens, such as
   `incident-20261106-1`. Updated Lean CI and Guide include this value in both the
   exact Actions cache key and its restore prefix; merge-group handoffs include it in their
   checked metadata. Pre-incident or unmarked handoffs are rejected. This is an emergency
   invalidation token, not a change to Lake's URLs or an ordinary GC epoch. Rotate the HTTP
   password, revoke compromised GCP access and rotate any other credentials exposed to code
   running on affected builders. When `bump/next` is involved, rotate `BUMP_NEXT_TOKEN`, review
   who holds the admin and maintain roles and the `bump branches` ruleset, and do not reuse the
   branch: delete it once the evidence is preserved and let the scheduled job recreate it from
   `main` after recovery, so that neither its sources nor its workflow files are carried over.
   Create a new bump bucket as well as new main namespaces (`PROFILE=bump BUMP_BUCKET=<new name>
   scripts/cache/setup-gcs.sh`), since a bucket's writer cannot delete or replace what was
   published. Create fresh origin namespaces (for example a new GCS bucket
   and a replacement HTTPS origin) and update every consumer's origin list so external copies
   of old URLs cannot be mistaken for the replacement. Do not restore private credentials from
   an affected build cache.
4. **Discard local copies.** Every affected operator must discard suspect `.lake` outputs in
   all worktrees/clones and any shared `LAKE_CACHE_DIR` or toolchain artifact cache. Removing
   only `.lake/build` leaves shared artifacts and dependency build outputs available. Use a
   fresh source checkout and verified toolchain; quarantine the old checkout/cache rather than
   running its potentially cached Lake configuration to clean itself. Notify consumers that
   server-side deletion cannot revoke copies they already downloaded.
5. **Rebuild without restoration.** On a fresh trusted builder, keep all publishers and remote
   readers disabled. Set:

   ```bash
   export DISABLE_CACHE_RESTORE=true
   export DISABLE_BUILD_HANDOFF=1
   export COMPLEXITYLIB_CACHE_AUTO=0
   export LAKE_NO_CACHE=true
   export LAKE_ARTIFACT_CACHE=false
   export MATHLIB_NO_CACHE_ON_UPDATE=1
   ```

   Obtain dependencies from their pinned source repositories and run the full validation
   sequence from `CONTRIBUTING.md`. `lake --no-cache` also disables Lake cache use for a direct
   command. Do not download Mathlib/cslib-frontier compiled outputs, restore Actions caches or
   consume handoffs for this rebuild. Check that logs show compilation rather than restoration.
   The cache VM does not run Lean; use a separate builder with sufficient RAM.
6. **Resume deliberately.** Review the clean build and new infrastructure, publish only those
   clean outputs to the replacement origins, and perform a real cold restore from them. Keep
   old origins inaccessible, the old bump bucket included; set `BUMP_CACHE_BUCKET` to the
   replacement and clear `DISABLE_BUMP_CACHE_ON_MAIN` last, after `bump/next` has been
   recreated and has published from a clean run. Restore the desired publisher configuration
   and mirror list only after that review, clear `DISABLE_CACHE_RESTORE` for normal builds, and re-enable handoffs
   last. The new recovery generation remains in place. Confirm that publication artifacts
   belong to the clean run and that Actions cache keys and handoff metadata carry the new
   generation.

Exercise recovery with isolated fixture caches before making MIT the preferred reader: a pre-incident handoff
must be rejected after a generation change, all restoration paths must be disabled by the
recovery switch, and source builds must still run. An actual incident additionally requires
the coordinated quarantine/purge and trusted rebuild above; unit tests do not prove those
operator actions occurred.

## Scope of #2506 and remaining #2503 work

This PR is a bounded milestone: HTTP origin source, operator configuration examples, validated
publication, bounded ordered restoration, retention and recovery. The MIT host was installed
and commissioned manually; the repository does not yet reproduce that installation or perform
automated upgrades. Repository-managed, repeatable provisioning and upgrade/rollback validation
remain open under [#2503](https://github.com/cslib-community/cslib-frontier/issues/2503). Neither
source approval nor the host checks close that broader issue. MIT is enabled as the fallback
reader. Making it the preferred reader, a real-build cold restore and a recovery exercise
remain separate work; fallback activation does not certify those operator checks.
