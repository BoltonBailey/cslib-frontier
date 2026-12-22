# Build caches

cslib-frontier's build has two caches. Both are optional: `lake build` without them compiles
everything it needs.

**Local artifact cache.** `lakefile.toml` enables Lake's content-addressed artifact cache, so a
module built in one checkout (a worktree, an agent sandbox, a second clone) is reused by every
other checkout on the same machine with the same inputs. Outputs are hard-linked back into
`.lake/build`. `lake cache clean` empties it; it lives in the Lean toolchain's directory under
`~/.elan` unless `LAKE_CACHE_DIR` says otherwise. Individual-artifact restores can lose diagnostic
logs, so `--wfail` can pass locally where CI fails. Full `scripts/check.sh` re-elaborates built
root-package sources restored this way; quick mode checks affected sources, including unchanged
clients, built import aggregates and executable helpers
([troubleshooting](../../manual/workflows/troubleshooting.md#diagnose-warnings-that-only-ci-reports)).

This audit recovers warning/info diagnostics; it is not an ordinary build or a proof-trust check.
Both check modes show its source count, current file and elapsed time while retaining failure
logs. A clean audit does not currently update the restored traces, so repeating it can repeat
the work. During ordinary edits, use MCP diagnostics or
`scripts/build.sh <affected modules and representative clients> --wfail --iofail`. At a local
checkpoint, use `scripts/check.sh --quick --no-full-fallback`; status 3 calls for focused checks
and hosted full validation. Run a full local check only when explicitly requested or hosted
coverage is unavailable, and do not repeat successful CI covering the final revision.

**Remote cache.** CI uploads the build outputs of every commit on `main`; `scripts/cache/get.sh`
downloads them for the nearest cached ancestor of your `HEAD`:

```bash
scripts/build.sh --wfail --iofail   # restore caches, then build changed or missing modules
```

A complete set of library and test outputs is about 200 MB compressed (November 2026). Outputs
are platform independent (`platformIndependent = true`), so Linux CI builds serve macOS checkouts.
The default reader tries GCS first, then MIT if GCS misses, fails or times out.
`COMPLEXITYLIB_CACHE_URL` overrides the entire list with one origin; set it to an empty string
to skip the cslib-frontier download. `COMPLEXITYLIB_CACHE_URLS` replaces the default ordered list
when the single-URL override is unset. To test MIT first with GCS fallback, use:

```bash
COMPLEXITYLIB_CACHE_URLS='https://complexitycache.csail.mit.edu https://storage.googleapis.com/complexitylib-lake-cache' \
  scripts/cache/get.sh
```

The ordered list applies only when the single-URL override is unset. Each origin gets a finite
attempt, including revision lookup and artifact downloads; partial downloads remain available
for the next origin. A GitHub-hosted PR into `main` or a same-repository stack with no
`.lake/build/lib/lean/CslibFrontier` directory gets one extra attempt after all origins fail.
It retries the first transport failure, HTTP 429 or 5xx mapping lookup, or origin timeout,
after a random 10–30 seconds. It skips the retry if time runs short and bounds it by the first
nine minutes of the ten-minute restore step. An unpublished revision alone gets no retry.
The normal build compiles missing outputs. For same-repository hosted PRs see the
[total-miss guard](#pull-requests-targeting-main) and `ALLOW_COLD_PR_BUILD` override.
This wrapper uses the native Lake reader and mapping/archive format. CI can override the same
ordered list through the repository variable `COMPLEXITYLIB_CACHE_URLS`; this setting does not
enable publication. GCS remains the preferred origin. MIT fallback is enabled so a GCS budget
shutdown does not force an otherwise cacheable build to compile from source.

`COMPLEXITYLIB_CACHE_ORIGIN_TIMEOUT` bounds each Complexitylib origin attempt (default 180
seconds; accepted range 0.1–600). Both `scripts/cache/get.sh` and `scripts/cache/get-missing.sh`
resolve candidate ancestors through `scripts/cache/restore.py`, deepening shallow clones up to
100 commits when possible and searching up to 100 commits in topological breadth-first order
across all parents of `HEAD` (with a small fallback for stalled merge bases). After a branch
merges `main`, newer published ancestors on the merged parent are tried strictly before the
branch's older base regardless of commit timestamps or side-branch length. Pull request builds
into `main` and same-repository stacks set `COMPLEXITYLIB_CACHE_BASE_FIRST=true` in CI.
They try the first-parent chain of the merge commit's base parent first. Only pushes to
`main` publish, and a branch more than 100 commits behind its base can be cut off from it in
the deepened clone (#13693). Forks targeting a non-main branch and PRs into `bump/next`
keep the ordinary order. Mapping lookups have
five-second connection and twenty-second request limits within that origin's overall budget,
advancing to the next candidate on HTTP 404 or HTTP 403 and failing fast to the next configured
origin on transport errors, timeouts or 5xx responses. (On November 17, 2026 the public GCS
bucket answered 404 for a missing mapping; it answers 403 for every object while the kill switch
has removed public read.) The wrapper checks the published mapping's version and module rows,
including uniqueness of input hashes, before passing it to `lake cache get` for ingestion and
artifact downloads. An unusable HTTP 200 response, such as a maintenance page, sends restoration
to the next origin even when Lake would exit successfully after a warning. Missing-only
restoration checks the original mapping before omitting current outputs, which can leave a valid
header with no rows to download.

Candidates whose `lake-manifest.json` pins a different Mathlib commit than the checkout's are
skipped before any lookup. A module's input hash covers the outputs of its imports, so outputs
built against another Mathlib match nothing: across the three Mathlib bumps on `main` up to
November 17, 2026, at most one of the 3,880 to 10,469 published modules was reusable afterwards.
Before this rule, each restore after such a bump downloaded a complete set and then compiled
everything; on November 17 those downloads sent 25 GB from GCS in an hour, which fired the kill
switch, and drew HTTP 429 from MIT. Only Mathlib's pin is compared: bumps of cslib alone kept
52% to 99.8% of outputs reusable and other `lakefile.toml` changes 96% to 100%, and the toolchain
is already part of the mapping's path. A candidate whose manifest cannot be read is kept. When
no candidate remains, the first origin attempt reports `skipped`, no other origin is tried and
the build compiles from source, as it would have after the download.

Each origin reports its elapsed time and whether the request completed, failed or timed out.
Completion means that request succeeded, not that the checkout is fully built or that all
artifacts were downloaded anew. Both helpers print the matched revision and module counts
(plus uncached module count for `get-missing.sh`) and report the final HTTP/curl status when no
usable mapping was found; a denied lookup is not evidence that no uploaded artifacts exist.

CI reads the cache too. After restoring `.lake` from the GitHub Actions cache, Lean CI runs
`scripts/cache/get-missing.sh`, which downloads the same outputs except those of modules whose
input hash already matches a build trace in `.lake`. A fresh runner would otherwise download a
complete set on every run, although `.lake` usually has most of it.

Mathlib downloads are retried in the same checkout by `scripts/cache/get_mathlib.py`: at most
three ordinary `lake exe cache get` attempts, each limited to three minutes, with two-second
pauses. Completed archives remain in place, so the pinned Mathlib client retries only missing
downloads. Exhausted attempts warn and leave the strict build/check commands to compile what is
missing. On UNIX, shutdown sends SIGTERM to the attempt's own process group, allowing Git's
signal handlers to remove their locks, then waits up to five seconds before escalating to
SIGKILL and waiting up to five more seconds. Linux supervisors reap orphaned descendants too.
Windows and Cygwin use an owned Windows Job Object; the wrapper enrolls before launching a
downloader, and all descendants, including native Windows children, must stop before fallback.
The same installed Python is used; WSL or a second Python installation is not required.
Cancellation is deferred while cleanup drains the owned process tree. Parent exit alone is
not proof of shutdown. If cleanup cannot be confirmed, exit status **125** stops the build
instead of allowing a downloader to race compilation; ordinary cache misses and completed
timeouts remain optional. The helpers never remove Git locks; forced termination can still
leave one behind.

Lean CI and API docs call this helper with `--lean-action`, preserving the Mathlib URL
handling that lean-action had: unset `MATHLIB_CACHE_GET_URL` selects
`https://cache.mathlib.org/mathlib4`, an empty value selects the Mathlib client's default, and an
explicit URL is retained. Local `get.sh` and the Guide workflow use the same retries while retaining
their existing client-default/environment behavior. API docs also use the existing missing-only
cslib-frontier restore before generation. The Guide workflow restores Lean CI's `.lake` entries from
the Actions cache and then uses the same missing-only restore. The restore helpers return zero on ordinary
misses. Workflows propagate unconfirmed shutdowns before starting another writer or the build.

Lean CI skips this helper when the `.lake/packages` restore was an exact hit
([#12389](https://github.com/cslib-community/cslib-frontier/issues/12389)). That entry already
holds Mathlib's compiled files, and `lake exe cache get` would download every archive again: it
looks for them only in `~/.cache/mathlib`, which is empty on a fresh runner. Since later jobs no
longer repair the entry, a push to `main` saves it only when this helper reported a complete
download (`restored=true`); after a failed download the next push tries again.

The Lean workflows also restore elan and the toolchain named in `lean-toolchain` (`~/.elan`,
about 600 MB) from the Actions cache, so that no run depends on a GitHub release download. Lean CI,
the guide and API docs no longer run `leanprover/lean-action`: with every feature off it only
reinstalled elan from GitHub releases, without retries, so a release outage failed every run. On a
miss, `.github/actions/install-lean` installs them with bounded
retries and saves the entry before any Lake command runs, so it never contains the local artifact
cache above.

## Guide dependency cache

Hosted Guide jobs separately restore the build directories of Verso, SubVerso, MD4Lean and
Illuminate. They initialize the locked package checkouts before restoring those directories.
The entry contains neither Guide chapter/generator outputs nor root/shared-library outputs or
Lake's global artifact store, so the normal example, build and render commands still run.

Only successful API documentation runs on `main` save this entry, after the Guide and generated
links have passed, and only when the exact entry was absent. PRs and other branches only read.
The key includes the OS, architecture, and base runner image family (`RUNNER_OS`, `RUNNER_ARCH`,
`ImageOS` — excluding patch `ImageVersion` rollouts so routine Ubuntu image patches do not bust
the cache), Lean toolchain, root and Guide lockfiles/configuration, and the cache action/helper
itself. It has no commit or run ID
and no less-specific fallback: a new compatible configuration gets one immutable entry, rather
than a new copy for every PR. `CACHE_RECOVERY_GENERATION` invalidates these entries too, and
`DISABLE_CACHE_RESTORE=true` or `1` disables both their restore and save. An unavailable cache
leaves the normal build to compile dependencies; a failed restore discards its partial dependency
outputs. Cache helpers and writes are optional, while Guide validation remains strict.

The [controlled eight-core profile](https://github.com/cslib-community/cslib-frontier/actions/runs/43532737369)
measured 2m35s to check examples with cold dependencies and 20s with them retained. Their build
directories compressed to 98 MiB. This identifies the reusable work; the one-machine comparison
did not include a cross-job cache transfer. Shared/root native object compilation is separate
and is not included in this cache.

The nightly docs run also retains a seven-day Actions artifact of those exact four build
directories. When the Actions cache evicts its entry, Guide PRs can recover it from a successful
scheduled docs run on `main` with the same compatibility key. Artifact names also include the
producer run ID and attempt, so a successful rerun whose optional backup failed cannot reuse
an earlier attempt's artifact. The runner reports that identity. Set `DISABLE_GUIDE_ARTIFACT=1`
to turn off this backup independently.

## Documentation database cache

API documentation runs (`.github/workflows/docs.yml`) cache `docbuild/.lake/build/api-docs.db`
and `docbuild/.lake/build/doc-data` across runs so `doc-gen4` skips unchanged `docInfo` passes. They
are stored as one tar file, because `actions/cache` cannot list a directory with as many files as
`doc-data`. `scripts/build_api_docs.sh` keeps the bibliography out of the `docInfo` passes, which
would otherwise all repeat whenever a citation is added.
Generated HTML under `docbuild/.lake/build/doc` is not cached and is rebuilt on every run. Only
`main` writes to the Actions cache, and only when the restore was not already an exact key hit;
non-`main` `workflow_dispatch` runs read without creating branch-scoped entries that would consume
the 10 GB repository Actions cache limit.

The cache key includes `CACHE_RECOVERY_GENERATION`, `lean-toolchain`, `lakefile.toml`,
`lake-manifest.json`, `docbuild/lakefile.toml`, and `docbuild/lake-manifest.json`, plus the commit
and run ID for exact hits. Increment `CACHE_RECOVERY_GENERATION` to invalidate cached entries without
a commit, or set `DISABLE_CACHE_RESTORE=true` (or `1`) to bypass both restore and save. Failed or
missed restores discard any partial `api-docs.db*` and `doc-data` outputs before generation.

Before `scripts/build_api_docs.sh` runs, `scripts/check_docs.py --prepare-cache --discard-corrupt`
removes non-marker files from `doc-data` (bibliography outputs, `.docs_built`, per-module search
JSON), deletes obsolete local `CslibFrontier*` markers, cascades deleted/renamed `CslibFrontier*`
module rows out of `api-docs.db` with `PRAGMA foreign_keys = ON` (so stale `tactics` and
`name_info` rows cannot leak into HTML or trigger `check_docs.py`'s obsolete-module check), and
runs `PRAGMA wal_checkpoint(TRUNCATE)`. After generation, `scripts/check_docs.py --checkpoint-cache`
checkpoints WAL before `actions/cache/save` archives `api-docs.db` without sidecars. To prevent
accumulated generations from crowding `.lake` and `elan` out of the 10 GB repository
Actions cache budget, `scripts/ci/prune_lake_caches.py` prunes superseded `docgen-db-v1-*`
entries (along with `codebase-viz-v1-*` and `lean-stats-v1-*`) on `main`, keeping only the newest
entry per prefix. Monitor compressed cache usage on `main`: if even a single retained generation
threatens `.lake`/`elan` eviction, move persistence to an `actions/upload-artifact` backup
following the Guide dependency pattern above.

## Hosted-runner disk space

Before restoring `.lake`, Lean CI runs `scripts/ci/prepare-runner.sh` to report available disk
space. On GitHub-hosted Linux runners it removes the unused Android and .NET SDKs only when less
than the configured threshold (60 GiB by default) is available, or the free-space measurement is
unavailable. This conservative headroom policy skips SDK deletion on standard `ubuntu-24.04` and
larger runners that already have ample space while retaining cleanup on smaller runner images; it is not an exact build-size estimate.
Local and self-hosted invocations skip cleanup. The Lean toolchain, compiler, Python, Node
actions, repository and caches are retained. Cleanup is optional; all validation still runs if
it fails.

Lean job summaries report initial space after setup, the lowest available space sampled every
five seconds and the largest decrease. Compare warm PRs, cold pin builds, merge groups and main
publication before setting the repository variable `SDK_CLEANUP_MIN_GIB`. Keep margin for short
peaks between samples. Unset the variable to restore the default.

## Runner for `main`, merge-group, pull-request, `bump/next` and docs builds

The `lean-checks` job of a push to `main` runs on the runner named by the repository variable
`MAIN_BUILD_RUNNER` (`gh variable set MAIN_BUILD_RUNNER --body cslib-ubuntu-24.04-8core`), and a
`merge_group` run optionally runs on the runner named by `MERGE_GROUP_RUNNER` when set. A
`pull_request` run from a branch of this repository likewise runs on the runner named by
`PR_BUILD_RUNNER` when set (all pull requests, including pin-bump PRs from `bump/next`, stay on
the ordinary PR runner rather than routing to `BUMP_BUILD_RUNNER` because GitHub Actions compares
strings case-insensitively and no server-side runner restriction enforces exact `bump/next` branch
identity on `pull_request` runs), and a `workflow_dispatch` run on `refs/heads/bump/next` runs on
the runner named by `BUMP_BUILD_RUNNER` when set. GitHub does not pass repository variables to
`pull_request` runs from forks, so those stay on `ubuntu-24.04`. The `docs`
job in `.github/workflows/docs.yml` (`schedule`, every three hours, and manual `workflow_dispatch` on `main`)
optionally runs on the runner named by `DOCS_BUILD_RUNNER` (`gh variable set DOCS_BUILD_RUNNER
--body cslib-ubuntu-24.04-8core`). Pull requests from forks, other manual runs of
`lean_action_ci.yml`,
non-`main` runs of `docs.yml`, and events whose variable is unset always use the standard
`ubuntu-24.04` runner. The `main` run saves the `.lake` snapshot and stages the remote-cache publication, so a
faster one publishes caches for more landed commits; setting `MERGE_GROUP_RUNNER` likewise drains
queued merge batches sooner when queue wait rises; setting `PR_BUILD_RUNNER` shortens
pull-request builds; setting `BUMP_BUILD_RUNNER` shortens `bump/next` verification and bucket
publication (because `bump/next` builds on newer pins, `BUMP_BUILD_RUNNER` **must not** share
`main`'s `overrides.cache-tag=cslib-frontier-lake` cache volume—use a volume-less profile); setting
`DOCS_BUILD_RUNNER` speeds up uncached
`doc-gen4` generation across the library and its dependencies. The cache keys depend on the
operating system, architecture and base image family (`ImageOS`), not the runner size or image
patch version, so standard and larger runners share `.lake` snapshots, Guide dependency caches and
merge-group handoffs.

Larger runners are billed per minute even in public repositories. The lightweight orchestration
jobs in `lean_action_ci.yml` (`select-checks`, `cache-origin-checks`, `source-checks`,
`prune-lake-caches`, `ci-checks`, `publish-gcs-cache`, `publish-bump-cache`, `publish-mit-cache`,
and `pr-notices`) and `check-title` in `pr-title.yml` can likewise be moved off `ubuntu-latest` by
setting `CONTROL_RUNNER` (fork PRs, manual `workflow_dispatch` runs outside `refs/heads/bump/next`,
and `cold-cache-gate` stay on `ubuntu-latest`). `CONTROL_RUNNER` must name an ephemeral `Linux-X64`
runner with `gh`, `gcloud` (`publish-gcs-cache` / `publish-bump-cache`), `curl` (`publish-mit-cache`), `go` /
`actions/setup-go`, and `node` plus passwordless `sudo`/`apt-get` (`cache-origin-checks`);
`Linux-X64` keeps `select-checks`'s `LAKE_KEY_PREFIX` (`${{ runner.os }}-${{ runner.arch }}`)
aligned with `cold-cache-gate` and `lean-checks`, and ephemerality isolates PR `source-checks` /
`cache-origin-checks` from privileged `main`/`bump/next` jobs (`prune-lake-caches`,
`publish-gcs-cache`, `publish-bump-cache`, `publish-mit-cache`). If the organization's Actions
budget is exhausted or the runner is unavailable, the job fails before a runner is allocated:
`main` shows a failed run and publishes no cache, `bump/next` fails until `BUMP_BUILD_RUNNER` is
deleted, a `docs` run fails without deploying,
`CONTROL_RUNNER` outages stall `main`, `bump/next`, `merge_group`, and same-repo `pull_request` runs at
`select-checks`/`source-checks`/`ci-checks`/`check-title` until `CONTROL_RUNNER` is deleted, and
merge groups stall until `MERGE_GROUP_RUNNER` is deleted, as do pull requests from branches of this
repository until `PR_BUILD_RUNNER` is deleted. Delete a variable (`gh variable delete MAIN_BUILD_RUNNER`, `MERGE_GROUP_RUNNER`,
`PR_BUILD_RUNNER`, `BUMP_BUILD_RUNNER`, `DOCS_BUILD_RUNNER` or `CONTROL_RUNNER`) to return that
event to the standard runner without a commit. A pull request from a branch of this repository runs its own copy
of the workflow, so these expressions do not stop a branch from naming a billed runner; restrict
the runner group in the organization's settings for that.

### `.lake` on the cache volume

The Namespace profiles for `main` and merge groups share one 100 GB cache volume (tag
`cslib-frontier-lake`), mounted at `/cache`. Only jobs on `main` may commit what they write to it
("Protected branches" in the profile). With the repository variable `LAKE_CACHE_VOLUME` set to
`main` (`gh variable set LAKE_CACHE_VOLUME --body main`), a push to `main` keeps `.lake` there
([#12122](https://github.com/cslib-community/cslib-frontier/issues/12122),
`scripts/ci/lake_volume.py`):

- The job bind-mounts `/cache/cslib-frontier-lake/<packages key>/lake` at `.lake` and deletes the
  directories of other keys, so a toolchain or manifest change starts from an empty directory.
- A copy counts only if a marker says that an earlier job's build succeeded on it. The job then
  only looks the packages entry up in the Actions cache instead of downloading it, and skips the
  Mathlib download. If the entry is gone, the job saves it again from the volume's packages.
  A marker without a `packages` directory beside it does not count.
- Without a marker the job empties the directory and runs the usual steps, which fill it.
- The handoff, remote-cache and build steps run unchanged. A job does not always get the newest
  committed volume (in the probe below, only 24 of the 142 hits found what the immediately
  preceding `main` job wrote), so the handoff still replaces `.lake/build`.
- Lake's artifact cache (`LAKE_CACHE_DIR`) is `.lake/artifact-cache`. It has to be under the
  same mount as `.lake/build` for Lake's hard links. The job deletes it, and any `handoff-*`
  directory an interrupted handoff left, when it attaches and before it writes the marker.
- The last step unmounts `.lake`.
- The job logs one `LAKE_VOLUME {…}` line when it attaches and one when it writes the marker,
  with the marker's age and the volume's free space.

The handoff unpacks a second `.lake/build` next to the first (23.5 GB on December 11, 2026), so
the job does not use the volume, and warns, when less than 30 GiB is free
(`LAKE_VOLUME_MIN_FREE_GIB` changes the threshold). Enlarge the volume in the profile then.
Without a volume, and on every other event, the job runs the same steps as with the variable
unset. To start over, delete the variable, or change `CACHE_RECOVERY_GENERATION`, which is part of
the key.

With the variable set to `all`, merge groups read the volume as well
([#10370](https://github.com/cslib-community/cslib-frontier/issues/10370)). A merge-group job
mounts a copy only if it has a marker, and then skips the packages and Mathlib downloads like a
push. Otherwise it leaves the volume as it found it and runs the usual steps. It writes no
marker, and the runner discards whatever it leaves on the volume. Its ancestor handoff still
replaces `.lake/build`: the copy is what a `main` job built, usually several commits back, and
the handoff comes from a merge group just ahead in the queue. Each job's `LAKE_VOLUME {…}` line
gives the copy's commit and age, to compare with the distance the handoff step logs.

A report-only probe ran on both profiles from December 7 to 9, 2026: 142 of 170 `main` jobs and
510 of 617 merge-group jobs found what an earlier `main` job had written (20 of the 28 `main`
misses were in the first seven hours), and no job saw a file written by a merge-group job.

## Cold-cache gate

After a change of `lean-toolchain` or `lake-manifest.json`, the `cold-cache-gate` job holds
pull-request and merge-group Lean builds until `main` has saved the `.lake/packages` entry for
the new pins, which it does after its first successful build on them, so that they do not compile
from scratch. The `cold-cache` step inside `select-checks` first runs `cold_cache_gate.py
--should-wait` and skips `cold-cache-gate` (`needed=false`) whenever the snapshot already exists,
this commit itself changes the pins, or no `main` build is running (failing safe to `cold-cache-gate`
on probe failure or timeout). The limits and release conditions are in
`scripts/ci/cold_cache_gate.py`. Set the repository variable `DISABLE_COLD_CACHE_GATE` to `1` or
`true` (`gh variable set DISABLE_COLD_CACHE_GATE --body 1`) to skip the job without a commit.

## The two `.lake` entries in the Actions cache

Lean CI keeps `.lake` in the Actions cache as two entries, both written only by pushes to `main`
([#9913](https://github.com/cslib-community/cslib-frontier/issues/9913)):

- **Packages**, `.lake/packages` (about 2.3 GB), under
  `lake-packages-<generation>-<os>-<arch>-<toolchain>-<manifest>`: saved once for each toolchain
  and manifest.
- **Build snapshot**, `.lake/build`, under
  `lake-build-<generation>-<os>-<arch>-<toolchain>-<manifest>-<commit>`: **disabled by default**
  since December 9, 2026 (`ENABLE_ACTIONS_BUILD_SNAPSHOT=true` opts back in). Once `.lake/build`
  reached 7.83 GB compressed, saving it alongside `.lake/packages` (~2.3 GB) and `elan` (~0.86 GB)
  exceeded the 10 GB Actions cache limit (~11.0 GB) and evicted `.lake/packages`, stalling
  `cold-cache-gate` and disabling merge-group handoffs. Build outputs now come from merge-group
  handoff artifacts and the remote per-module caches (`COMPLEXITYLIB_CACHE_URLS`).

The repository's Actions cache holds 10 GB, and once a save takes it past that, GitHub evicts
entries, including ones that jobs are reading. A push therefore deletes every other `lake-…`
entry of `main` (including any stale `lake-build-…` snapshots when `SNAPSHOT_KEY` is empty) once
`.lake/packages` (and any opted-in snapshot) is present (`scripts/ci/prune_lake_caches.py`), and in the
same `refs/heads/main` listing also prunes strictly older entries of the rolling
documentation caches (`docgen-db-v1-`, `codebase-viz-v1-`, `lean-stats-v1-`), keeping the newest
entry per prefix (by `created_at`, breaking ties by `id` descending) while leaving fixed-key
caches (`elan-`, `guide-deps-v1-`, `manual-debs-`) untouched. The deletion
needs `actions: write`, so it runs in its own job, `prune-lake-caches`, which only a push to
`main` starts; the job that builds pull requests and merge groups keeps `actions: read`. Between
the save and the deletion the cache holds two snapshots, and GitHub may evict an entry in that
time: a job that then misses the snapshot uses its build handoff or the remote cache, and the
next push to `main` saves a missing packages entry again.

`bump/next` (policy/build-and-files.md, "The bump/next branch") saves neither entry. Its pins
differ from `main`'s, so it would need its own packages entry and snapshot, about 7.6 GB next to
`main`'s 7.6 GB and the other entries (measured December 6, 2026: 5.3 GiB and 2.3 GiB for the two
`.lake` entries of `main`, 10.3 GB in all against the 10 GB limit), and GitHub would evict entries
that `main`'s jobs are reading. Builds there start from the Mathlib cache and the
[bump bucket](#the-bumpnext-bucket), and a pull request into the branch (and no other) is not
held by the cold-cache gate, which waits for a snapshot that only `main` saves. The daily run on
the branch uses the standard runner unless `BUMP_BUILD_RUNNER` or `CONTROL_RUNNER` is set
(`bump-next.yml` itself stays on `ubuntu-24.04`).

Every job restores the packages, then the build snapshot, then its handoff, which replaces that
build. The repository variable `SPLIT_LAKE_RESTORE` (`pr` for pull requests, `all` for pull
requests and merge groups) makes those jobs try the handoff first and restore the snapshot only
when the handoff installed no build. Jobs without a usable handoff, pushes to `main`, manual runs
and pull requests from forks keep the default order.

The Guide and daily-lint workflows restore both entries and save neither. The cold-cache gate
waits for the packages entry. `DISABLE_CACHE_RESTORE` disables all of these steps, and
`CACHE_RECOVERY_GENERATION` is part of both keys.

During the transition, a job that finds no build snapshot restores the newest whole-`.lake`
snapshot. The first push to `main` deletes those, and that step can then be removed.

## Merge-queue handoff

After all required checks pass, a merge-group run packages its root `.lake/build` outputs in a
GitHub Actions artifact retained for two days. A `push` to `main` can restore that artifact before
building, avoiding a second compilation of the exact revision just validated by the merge queue.
The existing build, test and lint commands still run, and Lake checks its normal input traces.

The handoff accepts only the latest run's current successful attempt of `lean_action_ci.yml` in
this repository, triggered by `merge_group` for the exact landed commit. It checks the source,
run and attempt, toolchain, Lake configuration, dependency manifest and runner platform before
installing outputs. Native validation tools are included, so unlike the public per-module cache,
this handoff requires a matching runner OS, architecture and base image family (`ImageOS`,
excluding `ImageVersion` patch builds so standard and larger `ubuntu-24.04` runners share
handoffs across concurrent minor image rollouts). The artifact name
includes a hash of the expected source, configuration, platform and recovery generation. Readers
select a compatible artifact before downloading it and independently check the downloaded
metadata and archive. Artifacts produced before this naming change miss until they expire.
A missing artifact, a rerun
still in progress, a changed commit or incompatible metadata leaves the normal build in place.
It never waits for another run to finish and does not reuse artifacts from pull-request runs.

A reader downloads the artifact with parallel range requests (`scripts/cache/ranged_artifact.py`,
#10473). `gh run download` fetches the artifact's zip over one connection, at about 100 MB/s, and
unzips it. On 2026-12-02 that took 51 to 102 seconds for a 4.6 GB handoff on Namespace runners,
where this download took 7 to 11, and 234 seconds on `ubuntu-24.04`, where it took 66. The artifact is uploaded with `compression-level: 0`, so the zip stores
`build.tar.zst` (or legacy `build.tar.gz`) and `metadata.json` as contiguous byte ranges. The reader asks the artifact API for
the download URL without following the redirect, so the job's token goes to the API only; reads the
zip's directory from its last 64 KiB; requires exactly those two files, stored uncompressed and
within the handoff's size limits; and writes each file's range straight to its destination, the
archive through up to 16 connections. Every request names the `ETag` that the first one returned,
and a part that is cut short resumes where it stopped, with at most three requests per part.

Any failure (no token, no redirect, a server that ignores or shifts a range, a part that keeps
failing, another zip layout, 120 seconds without finishing) deletes what was written and runs
`gh run download` with the rest of the step's 480-second download budget; the log says which
path ran and why. Both paths hand the same two files to the same validation, which compares the
archive's size and SHA-256 with the metadata and checks every member, so the range download adds
no trust: the archive's CRC-32 in the zip is not checked, and does not need to be. Set the
repository variable `HANDOFF_DOWNLOAD` to `gh` to use `gh run download` only. Each restore logs
`Build handoff timing: download … s, unpack … s`.

`scripts/cache_handoff.py` writes and unpacks a zstd-compressed tar archive (`build.tar.zst`)
through `zstd -1 -T0` / `zstd -d -T0` when available, falling back to `pigz` (up to 8 workers
matching `os.cpu_count()`) or Python gzip/tarfile (`build.tar.gz`) otherwise, and auto-detecting
either format on restore. It records the archive digest and provenance, validates
the complete archive before restoration, and swaps the root build directory without modifying
existing hard-linked cache objects. Merge groups do not publish to GCS: the normal successful
`main` run remains the only public-cache writer. This makes its outputs available sooner to
following builds while preserving the public cache's authorization boundary.

### Pull requests targeting main

Before the remote-cache restore, Lean CI reads the main parent directly from GitHub's synthetic
PR merge commit. If the restored Actions snapshot already matches that parent, it keeps the
snapshot. Otherwise it looks up the compatible handoff of that exact parent and checks the
producer just as a main push does. A miss leaves the snapshot in place. The PR build retains
all validation and compiles its changes. Stacked PRs targeting another branch skip this step.
Set the repository variable `DISABLE_PR_BUILD_HANDOFF=1` to disable only this consumer.

After a miss or non-`125` failure/timeout on the ordinary mirrors (an exit `125` unconfirmed
shutdown stops the job immediately via *Stop after an unconfirmed remote-cache shutdown*, matching
the ancestor-handoff and `bump/next` guards), a GitHub-hosted PR with no local Frontier library
can recover from the per-module publication that a successful push to `main` already uploaded.
Same-repository stacks also try this fallback, even if the package cache missed. They never
consume a lower PR's artifacts. The reader takes the nearest matching main publication among
up to 100 first-parent revisions of the actual PR base and 100 recent successful main pushes.
The toolchain, manifest and lakefile must match. It checks the repository, run, latest
successful attempt and artifact identity, then rechecks the source after the download.

The download is limited to one artifact of at most 4 GiB and 180 seconds. The reader verifies
the inventory, SHA-256 digests and mapping before giving `lake cache unstage` up to 120 seconds
to populate a private cache without the GitHub token. Only a successful import sets
`LAKE_CACHE_DIR` for later steps. The same disable switches apply, including
`DISABLE_PR_BUILD_HANDOFF`. Publications carry no recovery generation, so this path runs only at
generation zero. On a hit, the ordinary build and checks run against the restored cache.

If all sources miss or fail, a same-repository GitHub-hosted PR stops before a multi-hour
cold build in either of these cases.

- The PR targets `main` and the package cache hit.
- The PR targets another branch except `bump/next`, even if the package cache missed.

The guard checks for root outputs under `.lake/build/lib/lean/CslibFrontier` or an imported
publication in `LAKE_CACHE_DIR`. Partial downloads in `~/.elan` do not count. Forks,
`bump/next` repairs, main-targeting pin upgrades without cached packages, pushes, merge groups
and runs with cache restoration disabled retain their existing build paths.

Check the reported base and pin hashes against the lower branch and current main. When a
stack still uses pre-upgrade pins, start with the lowest layer and restack after it lands.
For a transient miss, retry after a matching publication is available. For an intentional
cold build set the repository variable `ALLOW_COLD_PR_BUILD=true` or `1`, retry a single
representative layer first, then clear the override.

**Draft pull requests (`run-ci` label).** Draft PRs skip `cold-cache-gate` and `lean-checks` to
save runner capacity while keeping `source-checks` and `pr-notices` active; `ci-checks` stays
fail-closed (red, with a notice explaining why `lean-checks` was deferred) until `lean-checks`
succeeds. Non-draft stacked PRs continue to run `lean-checks` so stacked-chain reviews keep their
`lean-advisory-notices`. Marking a draft ready for review automatically triggers a full run
(`ready_for_review`). To run `lean-checks` while a PR is still a draft, add the `run-ci` label
before pushing (or, if added after a push, push a new commit or close and reopen the PR—a manual
workflow re-run replays the original `pull_request` event payload and will not see a newly added
label). `labeled` and `edited` are intentionally omitted from `pull_request.types` so unrelated
labels (such as `queue-freeze`) and description edits do not cancel an active PR build.

### Later merge groups

A merge-group build also restores a handoff: that of its **nearest first-parent ancestor with a
compatible artifact** (`scripts/cache_handoff.py restore --ancestor`, step *Restore nearest ancestor merge-group
build outputs*). The step runs after the Actions `.lake` snapshot is restored and before the
remote cache. It replaces `.lake/build` as a unit, so in this order `scripts/cache/get-missing.sh`
compares its mapping with the installed build's traces and downloads only what that build still
lacks, instead of outputs the handoff would replace; after a miss the remote cache and the build
run as before. The other caches are published only when a build of `main` completes, one at a time,
so they lag the queue; two merge groups inspected on November 14, 2026 started 20 and 32 commits
behind and recompiled 908 and 2,292 modules. Every commit that lands through the queue has a
handoff from its own merge-group run, so the nearest one is normally the tip of `main` when the
group was formed, or a queue entry ahead of it whose run has already succeeded.

- **Search.** The script reads the first-parent chain of the checked-out commit, deepening the
  depth-1 checkout only when it holds fewer commits than it needs, and considers at most 20
  ancestors (`ANCESTOR_LIMIT`), nearest first. The fetch runs under the cache scripts' process
  supervisor (`scripts/cache/bounded.py`) with a 60-second limit: a timeout or failure, once the
  fetch's processes are confirmed stopped, only leaves fewer ancestors to consider. An
  unconfirmed shutdown is the one case in which this optional step fails the build: the script
  exits 125 before anything is downloaded, the step records that status, and the next step
  (*Stop after an unconfirmed ancestor-handoff shutdown*) fails the job, so that neither the
  remote cache nor `lake build` runs beside a fetch that may still be writing. Rerun the job. An ancestor
  with no merge-group run, a failed, cancelled or unfinished latest run, or a missing, expired
  or incompatible artifact is skipped without downloading a payload. The bound of 20 and the cost of a miss are
  operational assumptions, not guarantees: a listing usually returns in about a second, each is
  limited to 60 seconds, and only the step's 10-minute timeout bounds the whole search; a usable
  build more than 20 commits back is not found, on the expectation, not yet measured, that the
  `.lake` snapshot and the remote cache are then about as good.
- **Validation.** Each candidate is checked exactly as the `main` restoration checks its own
  commit, with the ancestor's SHA in place of the current one: the run must be the latest
  successful `merge_group` attempt of `lean_action_ci.yml` in this repository for that ancestor,
  on a `gh-readonly-queue/main/` branch, and the artifact and its metadata must name that run,
  attempt and ancestor. The toolchain, dependency manifest and `lakefile.toml` digests, runner
  platform and recovery generation recorded in the artifact must equal those of the *current*
  checkout and runner, so a toolchain or dependency bump in between is a miss.
- **Scope.** Only `merge_group` events may use this path; the script refuses any other event and
  the step does not run on pull requests, whose code is unreviewed. The ancestors are commits the
  current group contains, so the group reuses only builds of sources it already includes. It
  reads a GitHub artifact with the job's read-only token and obtains no cloud credential.
- **Outcome.** Restoration replaces the root `.lake/build` as a unit, like the `main`
  restoration; Lake's artifact cache and `.lake/packages` are untouched, and Lake then recompiles
  whatever the newer commits and the group changed. The log line is `Build handoff restored from
  ancestor <sha> (<n> first-parent commits back), run …`. Any miss is a `Build handoff
  unavailable` workflow warning with exit status 0, and the ordinary build runs. A failure after the ancestor is
  chosen (download, archive, metadata, a rerun in progress) is a miss; the script does not then
  try an older build, since the step has one download budget.
- **Limits.** If the nearest ancestor's pack or upload failed, the build restored can be older than
  the snapshot already in `.lake`, and replaces it; the remote cache then fills what it can, and
  Lake's artifact cache, which is outside `.lake/build`, is not replaced. After two days without a
  landed commit every handoff has expired and the step is a miss.

- **Payload.** The archive keeps compiled outputs (including private/server OLeans, IR and native
  code), hashes and traces. It omits `ir/**/*.setup.json` and `ir/**/*.irsetup.json` (Lake's
  transient compiler setup inputs, written inside compile actions and unused when reusing completed
  modules) together with `ir/**/*.ltar` and `ir/**/*.ltar.hash` (per-module remote-publication
  archives, consumed only by `publish.py stage` on `main`). Other JSON files are retained,
  file-type/link checks still cover omitted entries, and `unpack` still accepts older in-flight
  handoff archives that include `.ltar` files. When `install_build` swaps an existing `.lake/build`
  aside (such as `main`'s restored Actions `.lake` snapshot), it carries forward regular
  `ir/<Rel>.ltar` files from the displaced build whenever no `ir/<Rel>.ltar` exists in the staged
  build and `<Rel>`'s compiled trace, `.olean.hash` and companion output hashes/artifacts match
  byte-for-byte, without mutating shared hard-linked cache objects or aborting the handoff on an
  optional carry-over error. The limits are 750,000 files, 48 GiB unpacked and 16 GiB compressed
  with a 480-second download timeout. Before extracting, the consumer checks that the remaining
  space can hold the actual payload plus 8 KiB per file for filesystem overhead. An unavailable
  handoff produces a workflow warning and leaves the normal build in place.
- **Kill switch.** Setting the repository variable `DISABLE_BUILD_HANDOFF` to `1` or `true`
  (`gh variable set DISABLE_BUILD_HANDOFF --body 1`) disables merge-group staging and all handoff
  restorations without a commit; `scripts/cache_handoff.py`
  also honors `DISABLE_BUILD_HANDOFF` in its environment (treating any value other than empty,
  `0`, `false`, or `no` as disabled) as a defence in depth.
- **Cached dependencies required.** A merge-group run stages and uploads a handoff only when
  *Restore .lake/packages from the Actions cache* succeeded with an exact cache hit
  (`steps.packages-cache.outcome == 'success'` and `steps.packages-cache.outputs.cache-hit ==
  'true'`). When `.lake/packages` misses, is disabled, or fails partway during download (such as
  after cache eviction), `actions/cache/restore` does not set `cache-hit` to `'true'`, and the run
  skips handoff publication rather than shipping root outputs built against locally compiled
  dependencies whose traces mismatch the cached `.lake/packages` that pull requests and later runs
  restore (#9983). `scripts/cache_handoff.py pack` also requires `PACKAGES_CACHE_OUTCOME=success`
  and `PACKAGES_CACHE_HIT=true` in its environment as a defence in depth. Consumers then fall back
  to the nearest earlier handoff, the Actions build snapshot, or the remote cache.
- **Trace and warning retention.** The handoff archive preserves `.trace` files, which record both
  the input hashes and each module's build log. Lake replays a saved log when it treats a restored
  module as up to date, so `main` still shows the merge-group warnings and `lake build --wfail`
  still fails on them. The producer also stages the handoff only after its own `--wfail --iofail`
  build and tests have passed on the same commit and platform.
- **Interrupted swap fallback.** `install_build` moves any existing `.lake/build` aside to a
  staging backup before renaming the unpacked directory into place, rolling back if the rename
  fails. If the process is killed between moving the previous `.lake/build` aside and completing
  either the new rename or the rollback, `.lake/build` is absent (with the original outputs
  retained in the temporary staging directory) and the subsequent `lake build` safely recompiles
  from source and the local artifact cache.
- **Superseded merge-group runs.** Each merge-group run has its own concurrency group, so GitHub
  does not cancel a run whose entry has left the queue: the entry landed inside a later group, or
  its group was rebuilt after an ejection. The *Merge-queue cleanup* workflow
  (`scripts/ci/cancel_stale_merge_groups.py`) cancels such runs after each push to `main` and every
  10 minutes. These automatic runs on `main` use `CONTROL_RUNNER` when set. Manual runs keep
  `ubuntu-latest`. Cleanup skips runs under a minute old and the current `main` commit. It
  cancels only after confirming the queue branch is gone or has moved. Other errors keep the
  run. Run the script without `--apply` for a dry-run list.

## Automatic restoration

`scripts/build.sh` runs `scripts/cache/ensure.sh`, then forwards its arguments and exit status to
`lake build`. `scripts/check.sh` uses the same bootstrap before full or quick validation; a quick
check that falls back to the full check does not download twice. Bare `lake` commands do not
bootstrap. Before using Lean MCP diagnostics or another operation that can elaborate/build in a
cold checkout, restore available outputs with:

```bash
scripts/cache/ensure.sh
```

This guidance applies to every agent client. Retry for missing outputs or new toolchain/dependency
inputs; a new commit or branch switch alone does not require a manual bootstrap when outputs are
warm. MCP's `lean_build(fetch_cache=true)` only fetches Mathlib's cache, so it does not replace
cslib-frontier cache restoration.

The bootstrap records a completed **attempt**, not a successful cache hit, in
`.lake/cache-bootstrap/attempt.json`. For ten minutes it skips another attempt with the same
checkout path, `HEAD`, toolchain, manifest, Lake configuration, ordered origins/single-URL override,
download deadlines, recovery generation and `LAKE_CACHE_DIR`.
Working proof edits do not trigger another download. A changed `HEAD`, pin or configuration
triggers a new attempt; an unchanged state is retried after ten minutes, including a previous miss or
network failure. The stamp is written atomically after the fetch command finishes.
The bootstrap prints when it starts and finishes an attempt, and when it reuses a recent
attempt record. These messages include elapsed time or record age and the fetch exit status;
an optional fetch can exit zero after a miss, so neither a zero exit nor the stamp certifies a hit.

```bash
scripts/cache/ensure.sh --refresh             # retry now, e.g. after clearing caches
COMPLEXITYLIB_CACHE_AUTO=0 scripts/build.sh    # skip automatic downloads deliberately
```

For warm local builds, the opt-out avoids unnecessary remote attempts without disabling Lake's
normal source/input checks. It also applies to `scripts/check.sh`, `scripts/worktree.sh` and direct
bootstrap calls.
It leaves existing build outputs and Lake's local cache in place. `scripts/cache/get.sh` remains
the explicit, unstamped fetch command. Cache misses and download failures are optional: builds
compile what is missing, and the bootstrap never claims that all requested artifacts were
available.

The whole bootstrap has a watchdog as well. Its default budget is 630 seconds plus
`number_of_origins × (origin_timeout + 10)` seconds, allowing for Mathlib retries and cleanup.
`COMPLEXITYLIB_CACHE_BOOTSTRAP_TIMEOUT` can override that budget (0.1–7200 seconds). A normal
timeout leaves the build to compile missing outputs after child cleanup; an unconfirmed
shutdown returns 125 and stops the build/worktree preparation rather than racing a live writer.

By default, `scripts/worktree.sh create` and `scripts/worktree.sh seed` run
`scripts/cache/ensure.sh` in the worktree after seeding `.lake` caches. The helper never points a
worktree at the primary checkout, refuses targets or destination cache symlinks that do,
isolates dependency `.git` directories and
`gitdir:` pointer files so Git operations in a worktree cannot modify the primary checkout's `HEAD`
or `index`, and dereferences any package symlink whose target is absolute or escapes the package
directory. Pass `--copy-cslib` or `--copy-packages` when package sources must change.

Before copying, the helper compares both checkouts’ toolchains, manifests and root Lake
configuration files and verifies the primary dependency checkouts against the requested Git
revisions. If the destination already has a packages directory, every required dependency there
must also be clean and at its requested revision before root build/config outputs are copied;
missing packages or an absent manifest prevent that copy. Existing destination sources and
caches are preserved. Only packages listed in the
destination root manifest are seeded, even if the primary checkout also contains Guide or API
documentation dependencies. The helper checks for staged, unstaged
and nonignored untracked changes outside each dependency's `.lake`. When a pin or toolchain
differs, it seeds only the matching clean packages' sources and private Git controls. Lake
bootstraps the missing packages and build outputs. An unreadable destination manifest skips the
entire seed. With matching inputs, APFS and GNU `cp` use copy-on-write clones of build outputs where supported and copy
bytes on other filesystems. Each worker can rewrite its own outputs independently.

When the primary checkout's outputs are changing, create a worktree without copying them:

```bash
scripts/worktree.sh create feature/example example origin/main --source-only
```

`--source-only` skips initial root and dependency outputs, package sources and package Git controls.
The same target and cache isolation checks still run before bootstrap. Both modes refuse existing
symlinks anywhere in root cache trees or dependency `.lake` trees, including nested output paths;
package source and Git-control trees are not traversed by this check. Bootstrap remains automatic
unless `COMPLEXITYLIB_WORKTREE_SKIP_CACHE_BOOTSTRAP=1` or the usual cache opt-out is set; it may
populate the new checkout with independently materialized dependencies and restored outputs.
Lake can reuse its immutable artifact cache, but expect dependency downloads and disk use for
independent package checkouts, and compilation when outputs are unavailable. This option cannot
be combined with `--copy-cslib` or `--copy-packages`.

## The bump/next bucket

`bump/next` (policy/build-and-files.md, "The bump/next branch") is `main` on the next pins, so
nothing `main` has published matches its modules after a Mathlib or toolchain change, and the
Actions cache has no room for a second snapshot. Its outputs go to a second bucket,
`gs://complexitylib-bump-cache` in the same Google Cloud project, with the layout of the main
bucket (`a0/…` archives, `r0/…/<commit>.jsonl` mappings). Lean CI does nothing with it until the
repository variable `BUMP_CACHE_BUCKET` is set.

| Who | Does what | How |
| --- | --- | --- |
| The daily manual run of Lean CI on `bump/next` | writes | After every check has passed, the build job stages its outputs as `main` does; the separate job `publish-bump-cache` verifies that staged publication and uploads it. It is the only job of the workflow that requests the writer identity. |
| A run on `bump/next`, or a pull request into it | reads | The remote-cache step asks the bump bucket before the configured origins (`COMPLEXITYLIB_CACHE_EXTRA_URLS`), for ancestors of the checkout as usual: earlier heads of `bump/next` are ancestors. |
| Pin-changing same-repo PRs into `main`, their merge groups, and the first builds of `main` on new pins | read | See below. |
| Everything else (ordinary PRs into `main`, fork PRs, ordinary merge groups, local checkouts) | nothing | They neither read nor write it. |

**Bump PRs, bump merge groups, and `main` after a bump.** A pin-bump pull request into `main`,
its merge-queue build, and the first build of `main` after the bump lands have no `.lake/build`
snapshot or merge-group handoff on the new pins, and none of their ancestors has outputs on those
pins at the main origins. The step *Restore build outputs published by bump/next* runs on:

- a push build of `main` when no build snapshot matched its pins and no merge-group handoff was
  installed;
- a same-repo `pull_request` targeting `main` (`head.repo.full_name == github.repository`) or a
  `merge_group` build when `.lake/packages`, build snapshots, the cache volume (for merge groups),
  and handoffs all missed **and** `scripts/cache/restore.py --require-pin-change` verifies that
  `lean-toolchain` or `lake-manifest.json` changed relative to the base commit (failing closed
  with a diagnostic whenever the base commit or `git diff` is unavailable, so non-bump runs never
  fall through to the bump bucket; fork PRs are excluded both by `head.repo.full_name` and by
  `vars.BUMP_CACHE_BUCKET != ''`).

It fetches the five newest first-parent commits of `bump/next`, keeps those whose `lean-toolchain`
and `lake-manifest.json` are byte-identical to the checkout's (a commit that cannot be read is
dropped), and asks the bump bucket, and no other origin, for their mappings, newest first
(`restore.py --origin … --from-branch bump/next --missing`). The mapping passes the same checks
as any other before Lake sees it, only outputs that `.lake` lacks are downloaded, and Lake reuses
one only where a module's input hash matches: modules whose source or imports differ between
`bump/next` and `main` are compiled. `main` publishes its own results to the main origins as
before, so the bump bucket is read only while a pin bump is landing (until `main` has saved its
new `.lake/packages` cache and published to the main origins).

Set the repository variable `DISABLE_BUMP_CACHE_ON_MAIN` to `1` or `true` to skip the step
without a commit (for `main` pushes, merge groups, and bump PRs into `main`). The switch stops
later builds from asking the bump bucket, and that
is all it does. Outputs that an earlier successful build of `main` reused from the bucket are by
then part of that build's `.lake/build` snapshot in the Actions cache, of its merge-queue
successors' handoffs, and of what it published to the main GCS bucket and to MIT, under `main`'s
own revision; later builds, pull requests and local checkouts load them from there like any
other output of `main`. The switch does not recall them. If outputs from `bump/next` are
suspected, follow the [recovery procedure](../../tools/cache-origin/SECURITY.md#if-a-publisher-origin-or-restored-output-is-compromised),
which covers the bump bucket, its writer and the runs that read it.

A miss, a closed bucket (HTTP 403), a malformed mapping, a branch that cannot be fetched or a
timeout whose processes were confirmed stopped costs time and nothing else: the build compiles
what is missing. The one exception is the script's exit status 125, which says that it could
not confirm that its downloader stopped; the next step then fails the job, as after the ancestor
handoff, so that no build starts beside a cache writer that may still be running. When `bump/next` is on other pins the step makes no request. This is the rule
that the incident of November 17, 2026 taught, applied more strictly: outputs built on other
pins match nothing, so they are never downloaded.

Tests and results files are not `module` files, and their input hashes cover more of each
dependency's outputs. A run that compiles its dependencies itself, as every run on `bump/next`
and the first build of `main` do (neither has a packages entry in the Actions cache), may
therefore find the published test outputs stale and compile those; the library's modules are
unaffected ([#9983](https://github.com/cslib-community/cslib-frontier/issues/9983)). How much
of a published set the first build of `main` reuses has not been measured.

**Writer.** `bump-cache-writer` can create and read objects in the bump bucket and nothing else.
Its Workload Identity pool, `github-bump`, is separate from the main writer's pool `github`: the
main writer admits every identity of its pool that carries this repository's id, so a second
provider in that pool would have let `bump/next` impersonate it. The provider `bump-next` admits
only tokens of this repository with ref `refs/heads/bump/next` and event `workflow_dispatch`,
which is how `scripts/bump_next.py` and a maintainer start Lean CI on the branch. The provider
checks those three claims and nothing else: it does not identify a job or a workflow file. In
Lean CI, `publish-bump-cache` is the only job that asks for the identity, because it is the only
one granted `id-token: write`; but a manual run uses the workflow files of the branch it runs on,
so any workflow on `bump/next` that granted a job that permission would be admitted too. Whoever
can push to `bump/next` therefore controls what is published; that is why pushes there are
restricted (see the trust section).

**Limits.** The bucket has its own egress alert (10 GB per hour by default), notification channel,
Pub/Sub topic and kill switch, which remove public read from the bump bucket only. A second kill
switch for the bump bucket listens on the main topic, so reaching the project's budget, or the
main bucket's alert, closes the bump bucket too. Nothing that happens to the bump bucket closes
the main one, with one exception that the shared project makes unavoidable: its cost counts
towards the project's single budget, and reaching that budget closes both. Mappings expire after
30 days; a maintainer may empty the bucket whenever no bump is in progress.

## Trust and privacy

Downloaded `.olean` files are trusted by Lean: imported modules are not re-checked by the
kernel, and their compiled code (tactics, macros, initializers) runs during your build. Whoever
can write to the cache could therefore make a false theorem appear proved or run code on your
machine. Both default origins receive the same staged outputs from validated `main` builds,
but have different publication credentials and operators:

- Only push runs on `main` in this repository can obtain the GCS writer identity. It uses
  GitHub OIDC through Workload Identity Federation, restricted to this repository, main ref and
  push event. Pull requests, forks, merge groups and other branches cannot obtain that identity.
- The GCS writer can create objects but cannot delete them, so it cannot replace existing
  objects. The MIT publisher instead receives an upload password only in its final protected
  job step. MIT fallback also trusts that credential and the MIT origin operator, as described
  in the migration section below.
  Lake checks every downloaded artifact against the hash recorded in its mapping.

The bump bucket widens this in one place. Outputs there are built by Lean CI on `bump/next`,
whose head is not `main`, and the first builds of `main` on new pins import them
([The bump/next bucket](#the-bumpnext-bucket)). An output is reused only for an identical input
hash, so unreviewed source cannot enter `main` through it. But Lean code runs at build time, and
a manual run uses the branch's own workflow file, so whoever can change `bump/next` could make
its CI publish forged outputs for genuine input hashes, and `main` would import them unchecked.
The bump bucket is therefore as trustworthy as the control over what reaches `bump/next`:
the daily job and accounts with the admin or maintain role, which push to it or merge pull
requests they have read (policy/build-and-files.md, "The bump/next branch"), enforced by the
`bump/*` ruleset. Its writer's provider admits `workflow_dispatch` runs of this repository on
`refs/heads/bump/next`, whichever job or workflow file of that branch asks, and the writer
cannot write to the main bucket. Pin-changing same-repo pull requests into `main` and their merge
groups also read the bump bucket when normal caches miss (neither writes to any cache or stages a
handoff without a `.lake/packages` cache hit); ordinary pull requests into `main`, fork pull
requests, ordinary merge groups and local checkouts never ask the bump bucket, though they are not
isolated from it: once a build of `main` has reused
its outputs, `main` saves them in its snapshot and publishes them to the main GCS bucket and to
MIT as its own, and every reader of those gets them. `DISABLE_BUMP_CACHE_ON_MAIN` stops further
lookups without a commit and recalls nothing; the
[recovery procedure](../../tools/cache-origin/SECURITY.md#if-a-publisher-origin-or-restored-output-is-compromised)
treats a compromise of `bump/next`, its runs or its bucket as a compromise of every origin.

Merge-gating CI also reuses these outputs. Lean CI on pull requests, merge-queue groups and
`main` pushes restores modules that earlier `main` runs uploaded instead of compiling them, so a
module restored this way is not re-checked by the kernel in that run. CI already restores
`.lake` from the GitHub Actions cache, where runs on `main` save the copies that other branches
and pull requests fall back to, and Lake reuses those outputs in the
same way. Both remote publishers normally receive only validated `main` outputs; this does
not protect against a compromised publisher or origin (the Actions cache also holds a pull
request's own earlier runs).

Lake reuses an output only for a module whose input hash (its source, the outputs of its
imports, its options and the toolchain) matches the one uploaded. Every module that differs from
what `main` CI built, which includes every module a pull request changes and every module that
imports one, is still compiled and kernel-checked in the run. `lake test` rebuilds every such
test module, and `lake lint`, `mk_all --check`, `lint-style` and `checkInitImports` run as
before. Lake replays no build log for a restored module, so `--wfail` cannot see its warnings;
this loses nothing, because `main` uploads only outputs whose build and tests passed `--wfail`.
When nothing is cached, CI compiles everything, as before.

The cache contains only build outputs of commits on `main` (sources that are public in this
repository); build logs and machine paths are not uploaded. Downloads remain anonymous HTTPS
requests to GCS or, when GCS restoration fails, MIT. An explicit origin override can change
that order or select a single origin.

## MIT origin migration

The fallback [HTTP origin](../../tools/cache-origin/README.md) uses nginx for HTTPS,
upload authentication and public file serving, plus a small Linux Go executable for synchronous
publication and garbage collection. MIT owns the VM, operating-system updates, DNS/TLS,
credentials, bounded storage and monitoring. The repository supplies source and operator examples,
not automatic provisioning. There is no SSH upload or S3 service dependency.

The deployed MIT origin is **https://complexitycache.csail.mit.edu**. The
[dated deployment status](../../tools/cache-origin/README.md#mit-deployment-status) records the
installed source and completed host checks. As of November 7, 2026, main CI publishes real builds
successfully to MIT and GCS, and `cache-server-publish` is restricted to `main`. GCS remains the
preferred reader, with MIT as the default fallback. Making MIT the preferred origin remains a
separate decision; the real MIT cold restore and recovery exercise remain tracked in
[#2503](https://github.com/cslib-community/cslib-frontier/issues/2503).

After all required Lean checks, `publish.py stage` records the exact clean producer revision
and SHA-256 inventory once. GCS and the separate MIT publisher job consume those same staged bytes.
The MIT job verifies this run's artifact ID and producer revision before obtaining its upload
password for the final step. It sends the complete SHA-256 inventory and mapping in a small
USTAR probe to `PUT /publish/<commit>` over HTTPS, then uploads only missing archive payloads
alongside that same complete metadata. The server rechecks every omitted retained object under
its publication/GC lock before making the mapping visible. An old server's 415 triggers a full
upload; a GC race's 412 triggers one full retry. See the
[protocol and compatibility contract](../../tools/cache-origin/README.md#publication-contract).
curl retries transient failures; credentials travel through its stdin configuration rather
than URLs or command-line arguments.

The handler validates the whole package before publishing anything, installs artifacts before
the mapping and rejects conflicting existing keys even when the client omits conditional headers.
Identical retries succeed. HTTP credentials allow publication only: there is no remote deletion
or administration route. Anonymous `GET`/`HEAD` expose exact artifact/mapping keys without listing.
GC locally preserves the newest publication across all toolchains, expires other mappings after
two days and deletes artifacts immediately when no retained mapping refers to them. See the
[retention contract](../../tools/cache-origin/README.md#retention-and-cleanup).

The GitHub environment restricts when Actions receives the password; the server does not establish
that a request came from a main push. The publisher, credential and origin operator are trusted.
A stolen password can publish malicious bytes under unused or collected keys, and the origin
operator can change served bytes. Hashes establish transfer consistency, not producer provenance;
Lake's native artifact hash is 64-bit and not cryptographically secure. Existing keys reject
conflicting writes, but GC retains no permanent key ledger. Retention frees server storage and
does not revoke downloaded outputs. The [security contract and recovery procedure](../../tools/cache-origin/SECURITY.md)
explain this boundary and cleanup of **both origins, Actions caches/handoffs and local caches**
before rebuilding with restoration disabled. These MIT trust requirements apply whenever a
reader reaches the fallback, as well as to an explicit MIT-first override.

For a new installation, commission the actual server before enabling publication: verify TLS,
upload authentication, Unix-socket permissions, service restart, storage limits and GC; prove
concurrent conflicting uploads cannot replace a key; test unauthorized PUT and all DELETE requests.
Before making MIT the preferred reader, cold-restore a real build through the public HTTPS
origin and exercise recovery. CI checks the same nginx routes over loopback TLS, but cannot establish
the target host's identity, permissions or disk configuration.

A repository administrator can prepare the GitHub environment `cache-server-publish`, restrict it
to `main`, and configure the following using the privately supplied publisher password. On a new
installation, keep publication disabled until the commissioning evidence and integration are approved.

| Kind | Name |
|---|---|
| Environment secret | `CACHE_SERVER_PASSWORD` (43-character base64url encoding of 32 generated random bytes) |
| Environment variable | `CACHE_SERVER_USER=cache-publisher` |
| Environment variable | `CACHE_SERVER_URL=https://complexitycache.csail.mit.edu` (origin without a path) |
| Repository variable | `CACHE_SERVER_PUBLISH_ENABLED` (`false` until commissioning passes) |

Enabling publication does not change readers. The checked-in reader order is GCS first, MIT
second. Keep both publishers enabled so either origin can serve the same validated revision.
Making MIT primary or removing GCS requires a separate reviewed change after the cold-restore
and recovery checks; enabling fallback does not complete those checks. At every stage, an
empty cache remains an optional performance loss rather than a build failure.

For emergency recovery, `DISABLE_CACHE_RESTORE=true` disables the updated restoration helpers,
Actions `.lake` restoration/saving and merge-group handoffs. Updated workflows also disable
Lake's automatic cache use in this mode. `CACHE_RECOVERY_GENERATION` (default `0`) separates
Actions cache keys and handoff metadata from previous incidents. These controls do not delete
old data, revoke an origin, stop old workflow revisions or disable publishers: follow the
[full recovery sequence](../../tools/cache-origin/SECURITY.md#if-a-publisher-origin-or-restored-output-is-compromised).
Neither variable changes Lake's artifact IDs or ordinary retention.

This PR does not complete repository-managed provisioning or automated upgrades. Those remain
open under [#2503](https://github.com/cslib-community/cslib-frontier/issues/2503); the
[milestone scope](../../tools/cache-origin/SECURITY.md#scope-of-2506-and-remaining-2503-work) separates
the source/host checks from remaining cold-restore, recovery and preferred-reader decisions.

The HTTP publisher reports `CACHE_HTTP_PUBLICATION`: `mode` is `incremental`, `legacy-full`
(old server), or `race-full` (GC removed an omitted object). `archives_sent` counts payloads in
the final package; `request_body_bytes` lists every protocol package, including the probe and
any full fallback. It excludes curl's automatic retransmissions and HTTP/TLS overhead. This
measures transfer reduction, not archive preparation: the complete local staging directory
and its digest verification are still required. A 409 remains a hard conflict, not a cache miss.

## Profile cache publication

Publication reports separate wall times for the mapping/archive build, archive staging and
inventory hashing. Each phase prints its start and outcome; a successful stage also emits one
`CACHE_STAGING_METRICS` JSON line. A failed phase keeps its textual diagnostic and command failure.
The report records the source revision, toolchain, platform,
explicit `LEAN_NUM_THREADS` value (or null when unset), mapping entries and root `.ltar`
counts/bytes before and after the mapping build. Archive sizes are logical sizes, including
hard-linked files; they are not physical disk usage.

From a clean checkout with its dependencies and validated outputs available, stage into a new
directory outside the checkout and optionally keep the same metrics as JSON:

```bash
publication_dir=$(mktemp -d)
python3 -B scripts/cache/publish.py stage "$publication_dir/outputs" \
  --report "$publication_dir/metrics.json"
```

This stages local files. The report is kept outside the publication inventory. Wall time and
the Python process's CPU time are recorded on every platform; completed-child user/system CPU
times are included where Python's `resource` module is available. Child CPU includes the waited
command and its waited descendants, not a separate measurement of each subprocess or peak memory.
When profiling locally with carried-over `.ltar` files after a non-`-o` build has already cached
`ltar`-less module entries in `~/.elan`, pass a fresh `LAKE_CACHE_DIR` so Lake caches the
carried-over archives before `lake cache stage` copies them (ephemeral CI runners start with an
empty `LAKE_CACHE_DIR`).

`lake build ... -o` can create missing per-module archives even when the Lean outputs are warm.
The pinned Lake implementation calls `packLtar` when output tracking finds no archive
([source](https://github.com/leanprover/lean4/blob/v4.36.0-rc2/src/lake/Lake/Build/Module.lean#L1336)).
Compare archive counts, phase CPU/wall time and unchanged compiled outputs before attributing
a long mapping build to recompilation. The real-Lake publication test checks missing versus
retained archives with fixed tiny sources and verifies that OLean hashes and mtimes stay unchanged.
It establishes that mechanism, not a speedup estimate for a full CI build.

CI saves its Actions `.lake` snapshot after publication staging and before uploading the staged
package. This keeps newly packed archives for later builds. Merge-group handoff payloads omit
`ir/**/*.ltar` and `ir/**/*.ltar.hash` so queue runs do not ship publication archives; when `main`
(or a later handoff consumer) swaps its restored `.lake/build` for a handoff build, `install_build`
carries forward regular `ir/<Rel>.ltar` archives from the displaced `.lake/build` only when
`<Rel>`'s compiled `.trace`, `.olean.hash` and companion output hashes match byte-for-byte. No
additional archive-preparation step runs on the merge queue, chained ancestor handoffs cannot
erode `main`'s saved archive set, and no old archive is attached to a changed output by filename.

The save remains best-effort: it runs for a successful library build even when later checks or
staging fail, but neither a saved cache nor a failed stage authorizes publication. Cancellation
before the late save forfeits that run's snapshot. Cache-recovery controls still disable saving,
an exact existing cache key is not overwritten, and ordinary save failures are warnings. Retained
archives increase snapshot size and can evict older entries. The retired
`RETAIN_PUBLICATION_ARCHIVES` variable no longer changes the ordering.

Until December 9, 2026 every push to `main` saved this snapshot, deliberately
([#9913](https://github.com/cslib-community/cslib-frontier/issues/9913)). Staging needs one archive
for every module, and the snapshot carried them: a push that kept 16,489 archives packed
the few missing ones in 11 s, while packing all of them after a complete restore from a remote origin
took 21 to 33 minutes (December 2026). The save is now off by default
([The two `.lake` entries in the Actions cache](#the-two-lake-entries-in-the-actions-cache)). The
first push to `main` with neither a snapshot nor a handoff staged in 6 min 52 s
([run 48299630817](https://github.com/cslib-community/cslib-frontier/actions/runs/48299630817)).

Compare representative runs with the same toolchain, thread settings, recovery generation and
comparable source changes. Record source SHA, restored cache key, archive counts, and Actions
restore/save time and bytes. Include the merge group's build and handoff pack/upload and `main`'s
handoff download/unpack and publication staging. Confirm `Build handoff restored` rather than a
platform/configuration miss. A shorter `main` stage alone does not establish a faster complete
cycle; unchanged archives, source invalidations and a cold cache can have very different costs.
Both remote publishers still consume the same staged files, so their upload improvements do not
remove archive preparation cost.

## Maintainer runbook

The cache runs in a dedicated Google Cloud project maintained by Samuel Schlesinger.

**Setup.** `PROJECT=<id> BILLING_ACCOUNT=<id> ALERT_EMAIL=<address> scripts/cache/setup-gcs.sh`
creates, in order (each step can be rerun alone, e.g. `setup-gcs.sh alert`):

| Step | Creates |
| --- | --- |
| `project` | the project, billing link and APIs |
| `bucket` | `gs://complexitylib-lake-cache` (`us-east1`), public read by object name without listing, no soft delete or versioning, revision mappings expire after 180 days |
| `writer` | the GitHub identity pool and provider, and the `lake-cache-writer` service account (create + read on the bucket only) |
| `budget` | a monthly budget (default 100 USD, overridden by `BUDGET_USD`) with alerts at 50/90/100 % and a Pub/Sub topic |
| `killswitch` | a Cloud Run function that removes public read when the budget is reached or the egress alert fires |
| `alert` | an alert on more than 20 GB sent per hour, to the kill switch and `ALERT_EMAIL` |
| `variables` | prints the `gh variable set` commands for the three repository variables |

CI skips the upload until the repository variable `LAKE_CACHE_BUCKET` is set.

**Bump bucket setup.** `PROJECT=<id> PROFILE=bump ALERT_EMAIL=<address> scripts/cache/setup-gcs.sh`
runs in the existing project and leaves the main bucket, its writer, its identity pool and its
alert untouched ([The bump/next bucket](#the-bumpnext-bucket)). The target is named by
`BUMP_BUCKET` (default `complexitylib-bump-cache`), never by `BUCKET`, which in this profile
still names the main bucket. The script stops when the two names are equal. Beyond that it
changes the target in only two cases: the bucket existed, its IAM policy was read in full and
the main writer has no access to it; or this run created it. A lookup that fails proves neither,
so the `bucket` step then has to create the bucket, and a creation that fails (the bucket
exists after all) ends the run before any update or grant. The `writer` and `killswitch` steps
run alone make the same check:

| Step | Creates |
| --- | --- |
| `bucket` | `gs://complexitylib-bump-cache`, as the main bucket but with mappings expiring after 30 days |
| `writer` | the identity pool `github-bump`, its provider `bump-next` (this repository, `refs/heads/bump/next`, `workflow_dispatch`) and the `bump-cache-writer` service account (create + read on the bump bucket only) |
| `killswitch` | the topic `bump-cache-limits`, a function that removes public read from the bump bucket on a message there, and a second one that does so on the main topic (budget reached, or the main alert) |
| `alert` | an alert on more than 10 GB sent per hour from the bump bucket, to its own kill switch and `ALERT_EMAIL` |
| `variables` | prints the `gh variable set` commands for `BUMP_CACHE_BUCKET`, `BUMP_CACHE_SERVICE_ACCOUNT` and `BUMP_CACHE_WIF_PROVIDER` |

Run the main profile's `budget` step first if the topic `lake-cache-limits` does not exist. After
the bump bucket's kill switch fires, check its egress graph and function log, then restore public
read with the command below on `gs://complexitylib-bump-cache`. To stop further builds of `main`
asking the bucket, set `DISABLE_BUMP_CACHE_ON_MAIN`; to stop every further read and write, delete
`BUMP_CACHE_BUCKET`. Neither recalls outputs that `main` has already reused and republished
([The bump/next bucket](#the-bumpnext-bucket)).

**Costs.** Storage is small: each `main` push uploads only modules whose outputs changed. CI
downloads only what its restored `.lake` lacks: nothing when the Actions cache is current, about
12 MB when it is a few hundred modules behind, and a complete set (about 200 MB) when it misses.
Cloud Storage's free tier covers 5 GB of storage and 100 GB of egress per month in `us-east1`;
at 150–200 CI runs a day, a complete download on every run would exceed that several times over
and soon reach the budget. Workflows that read the bucket therefore restore `.lake` from the
Actions cache first and download only what it lacks. The budget alerts and the kill switch bound
abuse of the public bucket.

**After the kill switch fires.** GCS downloads fail and readers try MIT; if it also misses or
fails, builds compile the remaining outputs. The switch keeps objects and writer permissions,
so successful uploads do not establish public-reader health. Check the egress graph and the
function's log before restoring public read:

```bash
gcloud storage buckets add-iam-policy-binding gs://complexitylib-lake-cache \
  --member=allUsers --role=roles/storage.legacyObjectReader
```

**Pruning.** Artifacts are shared between revisions, so they are not expired by age. When storage
grows, delete the artifacts that no revision mapping still in the bucket refers to.

**Layout.** `a0/cslib-community/complexitylib/<hash>.art` holds module archives and
`r0/cslib-community/complexitylib/tc/<toolchain>/<commit>.jsonl` the input-to-output mappings of
each commit, as written by `scripts/cache/upload.sh` and read by `lake cache get`.
