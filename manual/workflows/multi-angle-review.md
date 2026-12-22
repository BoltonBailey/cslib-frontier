# Run multi-angle PR review

[`scripts/review_pr.py`](../../scripts/review_pr.py) is a Phase A dry-run and `--shadow` pilot that
runs four independent read-only review sessions over a pull request against focused rubrics under
[`review/rubrics/`](../../review/rubrics/_common.md). It prints a non-verdict Markdown report
(`Recommendation: pass | findings | incomplete`) and optionally archives redacted JSON under
`--archive-dir`.

This Phase A pilot **never posts to GitHub**, **never emits `**APPROVE**` or `**REQUEST_CHANGES**`
verdict lines** accepted by [`scripts/queue_pr.py`](../../scripts/queue_pr.py), and **never
synthesizes canned `policy/review.md` review-record answers**. Automated multi-angle review is
agent review, never human review ([`policy/review.md`](../../policy/review.md#review-cycle)).

## Updating reviewer behavior

Edit [reviewer conduct](../../review/rubrics/_conduct.md) and replay the
[review scenarios](../../review/scenarios.md). The pilot includes that file in every
angle prompt and rubric fingerprint. Its report alone cannot settle follow-up questions
that require the live discussion.

The posting GitHub App `cslib-frontier-auto-reviewer[bot]` runs outside this repository.
Its operator must load that same file and the applicable policy from a pinned trusted
`main` before each initial or follow-up review, ahead of untrusted PR material. Remove
conflicting instructions and checklist gates. Supply current commits, checks, reviews and
comments, and reconsider pushed fixes without waiting for an author reply. Verify the
loaded revision in runner logs and replay the scenarios before enabling posting.
Allowlisting the App in `queue_pr.py` only controls which review records count.

## Prerequisites

Run the script from a clean trusted checkout of current `origin/main` (never from the PR checkout
under review):

- Python 3 (standard library only).
- `git` and a read-authenticated `gh` CLI when reviewing GitHub PR numbers.
- `claude` (Claude Code CLI) authenticated via `ANTHROPIC_API_KEY` or local CLI credentials
  (`--reviewer mock` runs offline tests without invoking Claude).
- Linux `bwrap` (bubblewrap) for OS-level filesystem sandboxing (recommended; see below).
- Optional read-only local dependencies at `<trusted-root>/.lake/packages/mathlib` and
  `<trusted-root>/.lake/packages/cslib` (or `--mathlib-dir` / `--cslib-dir`).

## Trust boundary and OS isolation

The runner separates the **trusted checkout** (`--trusted-root`, verified via Git to be a clean
ancestor of `origin/main` distinct from the candidate PR checkout, unless `--allow-local-trusted`
is explicitly passed for local tests) from the **untrusted candidate PR checkout**:

- All executable helpers (`queue_pr.py`, `proof_lengths.py`, `proof_copies.py`,
  `audit_packet.py`), all Python imports, all rubrics, `policy/*.md`,
  `AGENTS.md`, `manual/programs-crypto-and-probability/assumptions.md`, and the tactics reference
  (`manual/design-and-assurance/automation.md` and `CslibFrontier/Tactic/`) resolve strictly from
  `--trusted-root` (which must have no uncommitted edits in `scripts/`, `review/`, `policy/`,
  `manual/`, `AGENTS.md`, or `CslibFrontier/Tactic/`). Helper subprocesses run with `python3 -B -I`
  and `cwd=<trusted-root>`.
- The candidate checkout's `HEAD` is verified to equal the PR's `head_sha` with a clean working tree
  (HEAD mismatches and uncommitted/untracked edits are refused) and is scanned for unsafe symlinks
  (escaping `candidate_tree`, absolute, special-file, `.lean`, or scanned-tree symlinks) before any
  host-side advisory helper reads files. `parallel_defs.py` and `frontier_lint.py` are skipped
  locally so untrusted build outputs are never executed; inspect trusted CI's `lean-advisory-notices`
  artifact and `Dead code (changed files)` step or grep directly.
- Each `claude` subprocess runs with a throwaway `HOME`, an allowlisted environment (excluding
  `GH_TOKEN`, `GITHUB_TOKEN`, `ACTIONS_*`, cloud keys, `OPENAI_API_KEY`, and personal `CLAUDE.md` /
  skills), `--setting-sources user` (loading only the clean throwaway `HOME` scope so untrusted
  candidate `.claude/settings.json` hooks/env, `.claude/rules/`, and project/local `CLAUDE.md` are
  ignored), `--disable-slash-commands`, `--strict-mcp-config` (when no managed MCP config is
  present), and tools restricted to `Read`, `Grep`, and `Glob`.
- On Linux when `bwrap` is functional, `claude` runs inside an unprivileged read-only mount
  namespace that overlays `--tmpfs` on host home directories (including homes under `/usr`, such as
  `/usr/local/google/home/<user>`, and `/home`) before binding only the candidate checkout
  (read-only), trusted policy/rubrics/tactics/`AGENTS.md`/assumptions (read-only), optional
  dependency directories (read-only), and the throwaway `HOME` (read-write), hiding
  `~/.config/gh/hosts.yml`, `~/.ssh`, and host `$HOME`. When `bwrap` is unavailable, host filesystem
  reads are **not** OS-sandboxed: the runner logs a warning to stderr and marks
  `Isolation: unsandboxed-fs` in the report and archive.
- Common GitHub and API token patterns (`ghp_`, `gho_`, `github_pat_`, `sk-ant-`, `sk-`) are
  redacted from all rendered reports and archived JSON files.

## Four rubrics and two-phase execution

All four angles share [`review/rubrics/_common.md`](../../review/rubrics/_common.md) (untrusted-input
framing, adversarial-author assumption, zero backwards-compatibility aliases, evidence bar, strict
JSON schema, and a one-time `CSLIB-VERDICT-<24hex>` anti-forgery marker).

| Phase | Angle | Rubric | Permitted outcomes | Focus |
|---|---|---|---|---|
| Phase 1 | `faithfulness` | [`faithfulness.md`](../../review/rubrics/faithfulness.md) | `approve`, `request_changes`, `block` | Statement-before-prose audit, opened definitions, hypothesis (i)–(iv) classification, crypto assumptions and reduction witnesses, Word-RAM/TM running-time rules (no `TimeM`), adversarial vacuity/boundary checks, `audit_packet.py` checks |
| Phase 1 | `reuse-and-scope` | [`reuse-and-scope.md`](../../review/rubrics/reuse-and-scope.md) | `approve`, `request_changes`, `block` | Duplication search across Mathlib, CSLib, and `CslibFrontier/` (including `private` lemmas), `proof_copies` and CI `lean-advisory-notices` (`parallel_defs`, `frontier_lint`), single-topic scope, citations (`references.bib`), and `-- upstream:` markers |
| Phase 2 | `proof-and-automation` | [`proof-and-automation.md`](../../review/rubrics/proof-and-automation.md) | `approve`, `request_changes` | `proof_lengths` (>60L Route/Facts/Tactics audit, >100L rationale, file-level deltas), shipped tactics from trusted `automation.md` and `CslibFrontier/Tactic/`, mirrored branches, `def ... := by`, uncommented `change`/`show`, brittle `simpa`/AC-`simp` |
| Phase 2 | `api-and-generality` | [`api-and-generality.md`](../../review/rubrics/api-and-generality.md) | `approve`, `request_changes` | Callers and public-vs-private visibility, `import all` audit, `@[ext]` free-data test, `@[simp]`/`@[grind]`/`@[fun_prop]` attributes, hypothesis necessity and natural generality, `enc_structure` and compound encodings, dot-notation namespaces, docstrings |

In dry-run mode, Phase 1 runs first and halts before Phase 2 if a Phase 1 angle emits `block`
(pass `--no-fail-fast` to run Phase 2 anyway). In `--shadow` mode, all four angles always run fresh.
Missing markers, malformed JSON, non-zero exits, contradictory `approve` verdicts with non-empty
`findings`, or `block` from a Phase 2 angle fail closed as `error`; if an angle errors with no
genuine adverse finding, the command exits with status `4`.

Coverage is reported honestly: `Scope: complete (4/4 angles, full diff)` and
`Recommendation: pass` require all four angles to run and approve, an untruncated diff and
changed-file list, and at least one successful tool call per angle. Any truncation, skipped angle,
single-angle run (`--angle`), angle error, or zero-successful-tool-call angle marks
`Scope: partial (<reason>)` and never recommends `pass`.

## Usage

Dry run against a GitHub PR (prints report to stdout, posts nothing):

```bash
python3 -B /path/to/main/scripts/review_pr.py 11042 \
  --trusted-root /path/to/main --reviewer claude
```

Shadow evaluation (runs all four angles fresh and archives redacted JSON under
`~/.cache/cslib-frontier-review/shadow/`, override with `--archive-dir`):

```bash
python3 -B /path/to/main/scripts/review_pr.py 11042 \
  --trusted-root /path/to/main --shadow --label opus-pilot-v1 --reviewer claude
```

Local dry run against a checked-out candidate branch:

```bash
python3 -B /path/to/main/scripts/review_pr.py \
  --base origin/main --head HEAD --checkout /path/to/pr-checkout \
  --trusted-root /path/to/main --reviewer claude
```
