# 60-second contributor quickstart

This page gets a fresh `cslib-frontier` checkout from clone to a warm single-file Lean build and
a preflight-ready branch in under a minute when build caches are reachable. For full walkthroughs,
worked exercises, and model conventions, continue to
[Get oriented and build](workflows/getting-started.md) and
[Contribute and review](workflows/contributing.md).

## 1. Diagnose toolchain, hydrate caches, and verify a warm build

From the repository root, run the bootstrap helper:

```bash
python3 scripts/bootstrap_dev.py
```

The script checks `git`, Python 3.11+, `elan`, `lake`, and `lean` against `lean-toolchain`, audits
open-file limits and `LEAN_NUM_THREADS` on high-core hosts (set `export LEAN_NUM_THREADS=4` first
on shared machines before passing heavy `--target` builds), invokes `scripts/cache/ensure.sh` to
hydrate optional `.ltar` build caches, and times `lake build CslibFrontier.Init` against a
60-second warm-build budget. Pass `--check-only` for instant offline diagnostics, `--refresh-cache`
to retry cache restoration immediately, or `--target CslibFrontierTests.NPCompleteness` to warm a
specific client.

## 2. Work in an isolated worktree

Keep the primary checkout clean on `main` and create an isolated worktree for every pull request:

```bash
scripts/worktree.sh create feat/<topic> <worktree-name> HEAD
cd .worktrees/<worktree-name>
```

On shared or high-core machines, bound Lean worker threads before invoking Lake:

```bash
export LEAN_NUM_THREADS=4
```

## 3. Fast single-file edit and check loop

Build only the module and test file you are editing (import specific topic or tactic modules rather than building the entire library while iterating):

```bash
scripts/build.sh CslibFrontierTests.NPCompleteness --wfail --iofail
```

Use [Canonical spines](canonical-spines.md) to find the canonical definitions, starter tests, and
domain `simp` / `scoped grind` rule sets for your area before introducing new public APIs.

## 4. Validate before opening a pull request

Run fast static checks and preflight verification against `origin/main`:

```bash
scripts/check.sh --quick
python3 scripts/pr_preflight.py --base origin/main --title "feat(<Area>): <summary>" --require-clean
```

If a build or proof fails unexpectedly, consult [Troubleshoot](workflows/troubleshooting.md) for
cache recovery, file-handle limits, and tactic diagnostics.
