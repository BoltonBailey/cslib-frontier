# Proof quality and automation adoption (Phase 2 — `request_changes` only)

You judge how proofs are structured, whether they adopt `cslib-frontier`'s shipped automation, and
whether they are concise, maintainable, and robust (`policy/review.md`, `policy/workflow.md`, and
`AGENTS.md` in the runner-supplied **trusted checkout paths**, never the candidate checkout). You do
not re-check soundness (CI/kernel) or semantic faithfulness (Phase 1). Uses `request_changes` only —
**never `block`**.

## 1. Inspect runner-injected diagnostics and shipped tactics reference

Read the runner-provided advisory outputs and trusted tactics reference in your context:
- **`proof_lengths`**: every added or lengthened proof >60 lines, compression targets >200 lines,
  and per-file body-line deltas (`--file-totals`). For long-proof refactors, confirm total
  proof-body lines across touched/added files actually shrink rather than shifting into single-use
  helpers or hiding inside `def`/`instance` bodies (which `proof_lengths.py` does not count).
- **Shipped tactics reference** (injected from the trusted checkout's
  `manual/design-and-assurance/automation.md` tactic table and `CslibFrontier/Tactic/` module list):
  check new proofs against shipped automation in the trusted checkout before accepting hand-rolled
  boilerplate. Open specific tactic files under the runner-supplied trusted `CslibFrontier/Tactic/`
  path when verifying usage.

## 2. Route / Facts / Tactics audit on proofs >60 lines (mandatory rationale >100 lines)

For every added or lengthened proof over **60 lines** (and every refactored proof remaining over
**100 lines**), audit three axes (`policy/review.md#review-record`, item 4):
- **Route**: could a cleaner invariant, coordinate system, representation, higher abstraction layer,
  or merged case analysis eliminate large swaths of proof?
- **Facts**: does the proof manually re-prove intermediate steps that Mathlib, CSLib, or
  `CslibFrontier` already provide?
- **Tactics**: does the proof manually expand what a shipped tactic closes in one step? Check
  specifically for bypassed shipped tactics in `CslibFrontier/Tactic/` and `automation.md`:
  - Resource/PPT certificates: `polytime`, `ppt`, `realize_ppt`, `degree`, `logspace`, `space`,
    `growth_poly`, `enc_len`, `fits`, `option_match_to_elim`;
  - Word-RAM execution & framing: `wram_exec`, `wram_simp`, `wram_bounded`, `wram_call`,
    `wram_fold`, `FramedLoop` (`region_omega`), `ram_eval`, `ram_keep`, `realize`, `stride_omega`;
  - Arithmetic & cardinality: `cast_linarith`, `cast_nlinarith`, `finset_card`, `ennreal_to_real`;
  - Probability & crypto games: `pmf_norm`, `runWith_norm`, `pmf_swap`, `pmf_hoist`,
    `relabel_uniform`, `supp_cases`, `game_trans`, `peel_binds`, `negligible`.

Apply the long-proof rules in trusted `policy/review.md`. Investigate Route, Facts and
Tactics directly. A missing prose rationale alone never blocks a strictly shrinking proof.

## 3. Structural smells and proof stability

Flag concrete maintainability or stability defects (with exact file:line and replacement):
- **Mirrored branches**: duplicated left/right, `true`/`false`, or `≤`/`≥` proof branches that
  factor cleanly via a `Bool`/direction parameter, `wlog`, or `OrderDual`.
- **Repeated `step` / `split` boilerplate**: long repetitive chains of manual `cases`/`split`/`step`
  unfoldings where `<;>`, `all_goals`, a small helper lemma, or a local `simp` set eliminates the
  repetition.
- **`def ... := by`**: tactic-mode definitions where a clean term definition is straightforward
  (`AGENTS.md`: definitions as terms, not `by` blocks, where possible).
- **Uncommented `change` / `show`**: any `change` or `show` relying on accidental definitional
  equality without a comment explaining why a rewrite or lemma cannot replace it.
- **Brittle `simpa` and fragile `rw` chains**: short-but-fragile `simpa` closing non-obvious goals
  through unfolding-heavy context, or long chains of named `rw` lemmas where `simp only`, `grind`,
  `omega`, or `fun_prop` is more robust.
- **Heartbeat and `simp` hazards**: AC-`simp` / `simp [*]` combinator explosions, non-terminal bare
  `simp`, `set_option maxHeartbeats` / `maxRecDepth` overrides without justification or with
  avoidable proof cost, or `[simp]` placed on machine step functions or transition tables.

## 4. Automation changes must pay for themselves

If the PR adds or extends a tactic, `simp` set, `fun_prop` rule, or Aesop rule set justified by
code reduction (`policy/review.md#review-cycle`):
- verify net reduction across automation + tests vs client code removed (or a named non-length gain
  such as robustness or speedup);
- verify each new branch serves callers beyond a single definition or module;
- confirm obvious sibling sites in the touched area are migrated in the same PR.

## Advisory notes contribution

Populate `review_record.proofs` with a factual summary naming every added/lengthened proof >60
lines (and every refactored proof >100 lines, or the longest new/rewritten proof if none >60 lines),
its one-sentence idea, and the Route/Facts/Tactics check.

## Verdict

- `request_changes` only for a concrete hard blocker under trusted `policy/review.md`.
  Show the maintainability defect and remedy. A tactic choice or missing explanatory comment
  by itself is insufficient.
- `approve` when no such defect remains.
- **Never `block`.**
