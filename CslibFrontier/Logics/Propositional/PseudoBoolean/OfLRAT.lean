/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.LRAT
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance
public import CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete
import CslibFrontier.Algorithms.Lean.DPLL
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm

/-! # LRUP (RUP-only LRAT) certificates are VeriPB proofs

A **RUP-only LRAT (LRUP) certificate without RAT steps** (the RUP fragment of
[Cruz-Filipe et al.][CruzFilipeHeuleHuntKaufmannSchneiderKamp2017]), accepted by
`Cslib.Logic.PL.CNF.checkLRUP`, translates step by step into a VeriPB kernel proof
[Bogaerts, Gocht, McCreesh and Nordström][BogaertsGochtMcCreeshNordstrom2023] that
`Cslib.Logic.PL.VeriPB.check` accepts for the same formula, its clauses read as the
pseudo-Boolean constraints `Cslib.Logic.PL.Clause.toPB` (`Cslib.Logic.PL.CNF.check_toVeriPB`).
Full LRAT with RAT steps (`Cslib.Logic.PL.CNF.checkLRATRat`) is **not** covered here: RAT steps
preserve satisfiability rather than all models and cannot be translated into the implicational
checker `VeriPB.check`; extending the translation to RAT and PR steps in `VeriPB.checkRed` is
tracked in [#8981](https://github.com/cslib-community/cslib-frontier/issues/8981).

The translation `Cslib.Logic.PL.CNF.toVeriPB` maps

* a RUP step `addRup i c hints` to `rup c.toPB : ~ hints'`, which starts from the negated
  constraint;
* the empty-clause step to `rup 0 ≥ 1 : hints'`, the conclusion of the proof;
* a deletion to `del` of the kernel numbers of the clauses it deletes;
* a RAT step, which `checkLRUP` rejects, to an empty proof with conclusion `0`.

**Numbering.** LRAT names each added clause with a number chosen by the certificate, and the
checker reads the first clause of a number, so a reused number shadows the earlier clause. The
kernel numbers constraints consecutively. The translation keeps a renaming from certificate numbers
to kernel numbers, the latest first, and `hints'` are the hints renumbered along it. A deletion in
LRAT ignores numbers that name no clause and deletes every clause of a number it names, shadowed
ones too; the kernel's `del` requires its numbers to be present, so the translation deletes
exactly the kernel numbers of those clauses.

**Normalization.** The kernel stores `c.toPB` normalized. `Cslib.Logic.PL.Clause.toPB` keeps the
distinct literals of a clause, each with coefficient `1`, so a repeated literal counts once, as in
LRUP. A clause without complementary literals normalizes to itself, with its terms reversed
(`Cslib.Logic.PL.Clause.normalize_toPB_of_not_isTautology`). A clause with complementary literals
is a tautology, and normalizes to a constraint of degree `0`
(`Cslib.Logic.PL.Clause.degree_normalize_toPB_of_isTautology`), which propagates nothing. On a
consistent trail LRUP also gains nothing from it: its residual is never empty, and is unit only on
a literal already on the trail. So on consistent trails, pseudo-Boolean propagation of every
clause is unit propagation (`Cslib.Logic.PL.VeriPB.propagate_toPB`): the slack of a clause is its
number of literals not false minus one, so it conflicts exactly when it is falsified and forces a
literal exactly when it is unit. The trails of the LRUP checker stay consistent, except from the
negation of a tautological RUP clause; the kernel refutes that negation at once, from the `~`
hint alone.

**When the converse holds.** The theorem is an implication. The kernel's
`Cslib.Logic.PL.VeriPB.rupHints` skips a hinted constraint that neither conflicts nor propagates,
while the LRUP checker's `Cslib.Logic.PL.CNF.propagateWith` rejects a hinted clause with two
literals left. So a RUP step with a superfluous non-unit hint is rejected by `checkLRUP`, while
its translation is accepted; the test client checks such a certificate. The kernel also refutes
the negation of a tautological RUP clause at once, whatever its hints, while the LRUP checker must
follow them from an inconsistent trail. Both checkers agree on everything else: a hint that names
no clause becomes the kernel hint `0`, which names no constraint; a deletion keeps the databases
equal under the renaming; a RAT step, or a certificate without an empty-clause step, leaves the
kernel's conclusion `0`, which names no contradiction (so both reject RAT steps); and both stop at
the first empty-clause step. So the converse holds for runs that skip no hint
(`Cslib.Logic.PL.VeriPB.hintTight`): in the kernel run of the translation, every hinted constraint
propagated without a conflict is *asserting* (`Cslib.Logic.PL.VeriPB.asserting`), a term not
falsified has a coefficient above the slack, and no `~` hint conflicts by itself. This is a
condition on the kernel run alone. It does not ask the run to succeed, and checks nothing after
the run of a step stops, at a conflict, at the end of the hints, at a hint that names no
constraint, or at a failing step; but a run that skips a hint before it fails violates it. On a
clause, an asserting constraint is unit, so a kernel run that skips no hint is an LRUP run, step
by step (`Cslib.Logic.PL.CNF.checkLRUP_iff_check_toVeriPB`). The back-translation of the clausal
`rup`/`del` fragment of the kernel format into LRUP, which drops skipped hints, is
`Cslib.Logic.PL.VeriPB.toLRUP`.

## Main definitions

* `Cslib.Logic.PL.Clause.unitStep`: unit propagation of one clause, skipping a clause with two
  literals left.
* `Cslib.Logic.PL.VeriPB.hintCount`: the number of hints of kernel steps.
* `Cslib.Logic.PL.CNF.toVeriPB`: the translation of RUP-only (LRUP) certificates.
* `Cslib.Logic.PL.VeriPB.asserting`, `Cslib.Logic.PL.VeriPB.hintTight`: asserting constraints,
  and kernel runs that skip no hint.

## Main results

* `Cslib.Logic.PL.VeriPB.propagate_eq_unitStep`, `Cslib.Logic.PL.VeriPB.propagate_toPB`: on a
  constraint of degree `1` on distinct variables, and on every clause on a consistent trail,
  pseudo-Boolean propagation is unit propagation.
* `Cslib.Logic.PL.CNF.check_toVeriPB`: an accepted LRUP (RUP-only LRAT) certificate translates
  into an accepted kernel proof.
* `Cslib.Logic.PL.CNF.checkLRUP_iff_check_toVeriPB`: when the kernel run of the translation skips
  no hint, the LRUP checker accepts the certificate exactly when the kernel accepts the
  translation.
* `Cslib.Logic.PL.CNF.length_toVeriPB_le`, `Cslib.Logic.PL.CNF.hintCount_toVeriPB_le`,
  `Cslib.Logic.PL.CNF.toVeriPB_fragment`: an LRUP certificate of `S` steps with `H` hints
  translates into at most `S` steps with at most `H + S` hints, all `rup` steps for clauses or
  `del` steps.
* `Cslib.Logic.PL.CNF.checkRed_toVeriPB`: the checker with redundance accepts the translation.
* `Cslib.Logic.PL.CNF.exists_check_iff`, `Cslib.Logic.PL.CNF.exists_checkRed_iff`: a CNF formula
  has an accepted kernel proof of `UNSAT` exactly when it is unsatisfiable.

## References

* [L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt, Jr., M. Kaufmann and P. Schneider-Kamp,
  *Efficient Certified RAT Verification*][CruzFilipeHeuleHuntKaufmannSchneiderKamp2017]
* [B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström, *Certified Dominance and Symmetry Breaking for
  Combinatorial Optimisation*][BogaertsGochtMcCreeshNordstrom2023]
-/

public section

namespace Cslib.Logic.PL

open Std.Tactic.BVDecide (LRAT.IntAction)
open PBConstr

/-! ### Unit propagation on one clause -/

/-- **Unit propagation of one clause** on the trail `ρ` of literals taken to be true, read through
its residual (`Cslib.Logic.PL.Clause.residual`): `none` when every literal is false, the trail
extended by the remaining literal when one is left, and the trail unchanged otherwise. Unlike
`Cslib.Logic.PL.CNF.propagateWith`, which rejects a clause with two literals left, this step
skips it, as pseudo-Boolean propagation does. -/
def Clause.unitStep (c : Clause ℕ) (ρ : List (Literal ℕ)) : Option (List (Literal ℕ)) :=
  match c.residual ρ with
  | .empty => none
  | .unit l => some (if ρ.contains l then ρ else l :: ρ)
  | .other => some ρ

theorem Clause.unitStep_def (c : Clause ℕ) (ρ : List (Literal ℕ)) :
    c.unitStep ρ = match c.residual ρ with
      | .empty => none
      | .unit l => some (if ρ.contains l then ρ else l :: ρ)
      | .other => some ρ := by rfl

/-- The residual of a clause reads the clause only through membership. -/
theorem Clause.residual_congr_left {c c' : Clause ℕ} (h : ∀ l, l ∈ c ↔ l ∈ c')
    (t : List (Literal ℕ)) : c.residual t = c'.residual t := by
  cases hc : c.residual t <;> cases hc' : c'.residual t <;>
    grind [residual_eq_empty_iff, residual_eq_unit_iff]

namespace VeriPB

mutual

/-- The number of hints of a step: those of a `rup` step, and those of the steps of a `pbc`
subproof. -/
@[expose] def Step.hintCount : Step → ℕ
  | .rup _ hs => hs.length
  | .pbc _ sub _ => VeriPB.hintCount sub
  | _ => 0

/-- The number of hints of a list of steps (`Cslib.Logic.PL.VeriPB.Step.hintCount`). -/
@[expose] def hintCount : List Step → ℕ
  | [] => 0
  | s :: ss => s.hintCount + VeriPB.hintCount ss

end

private theorem not_slack_lt_of_degree_eq_zero {c : PBConstr} (h : c.degree = 0)
    {ρ : List (Literal ℕ)} {t : ℕ × Literal ℕ} (ht : t ∈ c.terms) (hf : (!falsified ρ t) = true) :
    ¬ slack ρ c < t.1 := by
  have := le_coeffSum_of_mem ((List.mem_filter (p := fun t => !falsified ρ t)).2 ⟨ht, hf⟩)
  simp only [slack, h, Nat.cast_zero, sub_zero]
  omega

/-- **A constraint of degree `0` propagates nothing**: it never conflicts, and a term it could
force has a coefficient within the slack. -/
theorem propagate_of_degree_eq_zero {c : PBConstr} (h : c.degree = 0) (ρ : List (Literal ℕ)) :
    propagate ρ c = some ρ := by
  have hnil : (c.terms.filter fun t => !falsified ρ t && !ρ.contains t.2 &&
      decide (slack ρ c < t.1)) = [] :=
    List.filter_eq_nil_iff.2 fun t ht hp => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact not_slack_lt_of_degree_eq_zero h ht hp.1.1 hp.2
  rw [propagate, hnil]
  simp [slack, h]

/-- The literals of the terms of `c` that the trail does not falsify. -/
private theorem filter_map_snd (ρ : List (Literal ℕ)) (ts : List (ℕ × Literal ℕ)) :
    (ts.map (·.2)).filter (fun l => !ρ.contains (Std.Internal.Sat.Literal.negate l)) =
      (ts.filter fun t => !falsified ρ t).map (·.2) :=
  List.filter_map

private theorem lt_coeffSum_of_mem_cons_cons {t₁ t₂ t : ℕ × Literal ℕ} {ts : List (ℕ × Literal ℕ)}
    (h1 : 0 < t₁.1) (h2 : 0 < t₂.1) (ht : t ∈ t₁ :: t₂ :: ts) :
    t.1 < coeffSum (t₁ :: t₂ :: ts) := by
  simp only [List.mem_cons, coeffSum_cons] at ht ⊢
  rcases ht with rfl | rfl | ht
  · omega
  · omega
  · have := le_coeffSum_of_mem ht
    omega

/-- **On a constraint of degree `1`, pseudo-Boolean propagation is unit propagation** of the
clause of its literals: if its terms are on distinct variables and have positive coefficients,
the slack is the sum of the coefficients of the literals not falsified, minus `1`. So it
conflicts exactly when every literal is false, forces a literal exactly when that literal alone
is not false, and otherwise forces nothing. -/
theorem propagate_eq_unitStep {c : PBConstr} (hv : (c.terms.map termVar).Nodup)
    (hpos : ∀ t ∈ c.terms, 0 < t.1) (hd : c.degree = 1) (ρ : List (Literal ℕ)) :
    propagate ρ c = Clause.unitStep (c.terms.map (·.2)) ρ := by
  set F := c.terms.filter fun t => !falsified ρ t with hF
  have hFv : (F.map termVar).Nodup := hv.sublist (List.filter_sublist.map _)
  have hFpos : ∀ t ∈ F, 0 < t.1 := fun t ht => hpos t (List.mem_of_mem_filter ht)
  have hslack : slack ρ c = (coeffSum F : ℤ) - 1 := by simp [slack, hd, hF]
  have hforce : (c.terms.filter fun t => !falsified ρ t && !ρ.contains t.2 &&
      decide (slack ρ c < t.1)) =
      F.filter fun t => !ρ.contains t.2 && decide (slack ρ c < t.1) := by
    rw [hF, List.filter_filter]
    exact List.filter_congr fun t _ => by grind
  unfold propagate Clause.unitStep Clause.residual
  rw [filter_map_snd, ← hF, hforce]
  match hFm : F with
  | [] => simp [hslack, hFm]
  | [t] =>
    have h1 := hFpos t (by simp [hFm])
    by_cases hc : t.2 ∈ ρ <;> simp [hslack, hFm, h1.ne', hc]
  | t₁ :: t₂ :: ts =>
    have h1 := hFpos t₁ (by simp [hFm])
    have h2 := hFpos t₂ (by simp [hFm])
    have hs : ¬ slack ρ c < 0 := by
      simp only [hslack, hFm, coeffSum_cons]
      omega
    have hnil : ((t₁ :: t₂ :: ts).filter fun t => !ρ.contains t.2 &&
        decide (slack ρ c < t.1)) = [] :=
      List.filter_eq_nil_iff.2 fun t ht hp => by
        have := lt_coeffSum_of_mem_cons_cons h1 h2 ht
        simp only [Bool.and_eq_true, decide_eq_true_eq, hslack, hFm] at hp
        omega
    have hb : (t₂.2 == t₁.2) = false := by
      have := hFm ▸ hFv
      grind [termVar]
    simp only [List.contains_eq_mem] at hnil
    simp [hs, hb, hnil]

end VeriPB

/-! ### Clauses as constraints -/

/-- **A clause without complementary literals normalizes to itself**: its distinct literals, in
reverse order, with coefficient `1` and degree `1`. -/
theorem Clause.normalize_toPB_of_not_isTautology {d : Clause ℕ}
    (hd : ¬ ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d) :
    d.toPB.normalize = ⟨(d.dedup.map fun l => (1, l)).reverse, 1⟩ :=
  normalize_of_nodup (by
      simpa only [Clause.toPB, List.map_map, Function.comp_def, termVar] using
        CNF.nodup_map_fst_dedup_of_not_isTautClause (by simpa [CNF.isTautClause] using hd))
    (fun t ht => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht
      exact Nat.one_pos)

/-- **A tautological clause normalizes to a constraint of degree `0`**: it holds everywhere, and
the assignment falsifying every term of the normal form, whose variables are distinct, gives the
left side `0`. -/
theorem Clause.degree_normalize_toPB_of_isTautology {d : Clause ℕ}
    (hd : ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d) :
    d.toPB.normalize.degree = 0 :=
  normalize_degree_eq_zero fun σ =>
    (Clause.holds_toPB_iff σ d).2
      (CNF.eval_eq_true_of_isTautClause (by simpa [CNF.isTautClause] using hd) σ)

/-- A clause normalizes to a constraint of degree at most `1`. -/
theorem Clause.degree_normalize_toPB_le (d : Clause ℕ) : d.toPB.normalize.degree ≤ 1 := by
  by_cases hd : ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d
  · simp [Clause.degree_normalize_toPB_of_isTautology hd]
  · simp [Clause.normalize_toPB_of_not_isTautology hd]

namespace VeriPB

/-- The negation of a tautological clause conflicts at once. -/
private theorem propagate_nil_negate_toPB_of_isTautology {d : Clause ℕ}
    (hd : ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d) :
    propagate [] d.toPB.negate = none := by
  simp [propagate, slack, negate, falsified, coeffSum, Function.comp_def,
    Clause.degree_normalize_toPB_of_isTautology hd]

/-- **The negation of a clause without complementary literals** forces the negation of each of
its literals, starting from the empty trail. -/
private theorem propagate_nil_negate_toPB {d : Clause ℕ}
    (hd : ¬ ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d) :
    ∃ ρ, propagate [] d.toPB.negate = some ρ ∧
      ∀ l, l ∈ ρ ↔ l ∈ d.map Std.Internal.Sat.Literal.negate :=
  ⟨(d.dedup.map Std.Internal.Sat.Literal.negate).reverse,
    by simp [propagate, slack, negate, Clause.normalize_toPB_of_not_isTautology hd, coeffSum,
      falsified, List.map_reverse, List.map_map, Function.comp_def, List.filter_map],
    by simp [List.mem_dedup]⟩

/-- **On a clause, pseudo-Boolean propagation is unit propagation.** For every clause `d` and
every consistent trail, propagating the constraint `d.toPB`, normalized as the checker stores it,
conflicts exactly when every literal of `d` is false, forces `l` exactly when `l` is the only
literal of `d` not false, and otherwise leaves the trail unchanged
(`Cslib.Logic.PL.Clause.unitStep`). For a clause without complementary literals the normal form
is the clause with coefficient `1` and degree `1`, whose slack is its number of literals not
false minus one (`Cslib.Logic.PL.VeriPB.propagate_eq_unitStep`). A tautological clause
normalizes to degree `0` and propagates nothing; on a consistent trail its residual is never
empty, and a literal it is unit on is already on the trail. -/
theorem propagate_toPB (d : Clause ℕ) {ρ : List (Literal ℕ)} (hρ : TrailConsistent ρ) :
    propagate ρ d.toPB.normalize = d.unitStep ρ := by
  by_cases hd : ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d
  · rw [propagate_of_degree_eq_zero (Clause.degree_normalize_toPB_of_isTautology hd)]
    obtain ⟨x, hx, hnx⟩ := hd
    unfold Clause.unitStep
    rcases h : d.residual ρ with _ | l | _
    · have hall := Clause.residual_eq_empty_iff.1 h
      exact absurd (by simpa using hall _ hnx) (trailConsistent_iff.1 hρ _ (hall x hx))
    · obtain ⟨-, -, hall⟩ := Clause.residual_eq_unit_iff.1 h
      obtain ⟨v, b⟩ := x
      have hl : l ∈ ρ := by
        by_cases hxl : (v, b) = l
        · exact hxl ▸ by
            simpa [Std.Internal.Sat.Literal.negate] using hall (v, !b) hnx (by simp [← hxl])
        · by_cases hnl : (v, !b) = l
          · exact hnl ▸ hall (v, b) hx hxl
          · exact absurd (by simpa [Std.Internal.Sat.Literal.negate] using hall (v, !b) hnx hnl)
              (trailConsistent_iff.1 hρ _ (hall (v, b) hx hxl))
      simp [hl]
    · rfl
  · have hN := Clause.normalize_toPB_of_not_isTautology hd
    rw [propagate_eq_unitStep (nodup_termVar_normalize d.toPB)
      (fun _ ht => pos_of_mem_normalize ht) (by rw [hN])]
    unfold Clause.unitStep
    rw [Clause.residual_congr_left (c' := d) (by simp [hN, List.mem_dedup])]

/-! ### Runs that skip no hint -/

/-- A constraint is **asserting** on the trail `ρ` when a term the trail does not falsify has a
coefficient above the slack: propagation forces its literal, or finds it already on the trail. -/
@[expose] def asserting (ρ : List (Literal ℕ)) (c : PBConstr) : Bool :=
  c.terms.any fun t => !falsified ρ t && decide (slack ρ c < t.1)

/-- **The run of `Cslib.Logic.PL.VeriPB.rupHints` along `hs` from `ρ` skips no hint**: every
hinted database constraint it propagates without a conflict is asserting
(`Cslib.Logic.PL.VeriPB.asserting`), and the negated constraint `~` does not conflict by itself.
The run *skips* a hint when it propagates a constraint that neither conflicts nor asserts, which
LRAT forbids. The predicate says nothing once the run stops, at a conflict, at the end of the hints
or at a hint that names no constraint; in particular it does not ask the run to succeed. -/
@[expose] def hintsTight (db : List (ℕ × PBConstr)) (neg : PBConstr) :
    List Hint → List (Literal ℕ) → Bool
  | [], _ => true
  | h :: hs, ρ =>
    match resolve db neg h with
    | none => true
    | some c =>
      match propagate ρ c with
      | none => decide (h ≠ .neg)
      | some ρ' => (decide (h = .neg) || asserting ρ c) && hintsTight db neg hs ρ'

mutual

/-- **The kernel run of a step skips no hint**, from the database `db` and the next number `n`:
the hints of a `rup` step skip none (`Cslib.Logic.PL.VeriPB.hintsTight`), and the run of the
steps of a `pbc` subproof skips none, from the database extended by the negated constraint, as
`Cslib.Logic.PL.VeriPB.subproofRefutes` runs it. -/
@[expose] def Step.hintTight : List (ℕ × PBConstr) → ℕ → Step → Bool
  | db, _, .rup c hs => hintsTight db c.negate hs []
  | db, n, .pbc c sub _ => VeriPB.stepsTight ((n, c.negate) :: db) (n + 1) sub
  | _, _, _ => true

/-- **The kernel run of the steps skips no hint**: every step it runs from the database `db` and
the next number `n` skips none (`Cslib.Logic.PL.VeriPB.Step.hintTight`), so every `rup` step it
runs, also inside a `pbc` subproof, has hints that skip none. The steps are run as
`Cslib.Logic.PL.VeriPB.runSteps` runs them, and the predicate says nothing after a step that
fails. -/
@[expose] def stepsTight : List (ℕ × PBConstr) → ℕ → List Step → Bool
  | _, _, [] => true
  | db, n, s :: ss =>
    s.hintTight db n &&
    match runStep db n s with
    | some (db', n') => stepsTight db' n' ss
    | none => true

end

/-- **The kernel run of a proof for `F` skips no hint** (`Cslib.Logic.PL.VeriPB.stepsTight`). -/
@[expose] def hintTight (F : List PBConstr) (P : Proof) : Bool :=
  stepsTight (initDb F) (F.length + 1) P.steps

/-- A constraint of degree `0` is never asserting: the slack is the sum of the coefficients of
the terms not falsified. -/
theorem asserting_of_degree_eq_zero {c : PBConstr} (h : c.degree = 0) (ρ : List (Literal ℕ)) :
    asserting ρ c = false :=
  List.any_eq_false.2 fun t ht hp => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact not_slack_lt_of_degree_eq_zero h ht hp.1 hp.2

/-- **An asserting constraint of degree `1` leaves exactly one literal not false**: the asserting
term is not falsified, and with positive coefficients, two terms not falsified give a slack at
least the coefficient of each. -/
private theorem exists_residual_eq_unit_of_asserting {c : PBConstr}
    (hpos : ∀ t ∈ c.terms, 0 < t.1) (hd : c.degree = 1) {ρ : List (Literal ℕ)}
    (ha : asserting ρ c = true) : ∃ l, Clause.residual (c.terms.map (·.2)) ρ = .unit l := by
  set F := c.terms.filter fun t => !falsified ρ t with hF
  have hFpos : ∀ t ∈ F, 0 < t.1 := fun t ht => hpos t (List.mem_of_mem_filter ht)
  have hslack : slack ρ c = (coeffSum F : ℤ) - 1 := by simp [slack, hd, hF]
  obtain ⟨t, ht, hp⟩ := List.any_eq_true.1 ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have htF : t ∈ F := List.mem_filter.2 ⟨ht, hp.1⟩
  unfold Clause.residual
  rw [filter_map_snd, ← hF]
  match hFm : F with
  | [] => simp at htF
  | [t₀] => exact ⟨t₀.2, by simp⟩
  | t₁ :: t₂ :: ts =>
    have := lt_coeffSum_of_mem_cons_cons (hFpos t₁ (by simp)) (hFpos t₂ (by simp)) htF
    omega

/-- **An asserting clause is unit**: a tautological clause is never asserting, and otherwise its
normal form has degree `1`, and its asserting term is the one literal not false. -/
theorem exists_residual_eq_unit_of_asserting_toPB (d : Clause ℕ) {ρ : List (Literal ℕ)}
    (ha : asserting ρ d.toPB.normalize = true) : ∃ l, d.residual ρ = .unit l := by
  by_cases hd : ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d
  · simp [asserting_of_degree_eq_zero (Clause.degree_normalize_toPB_of_isTautology hd)] at ha
  · have hN := Clause.normalize_toPB_of_not_isTautology hd
    rw [Clause.residual_congr_left (c' := d.toPB.normalize.terms.map (·.2))
      (by simp [hN, List.mem_dedup])]
    exact exists_residual_eq_unit_of_asserting (fun _ ht => pos_of_mem_normalize ht) (by rw [hN])
      ha

end VeriPB

/-! ### The translation -/

namespace CNF

/-- The hints of an LRAT step as kernel hints, renumbered along `ren`, which maps certificate
numbers to kernel numbers, the first match counting. A hint without a number becomes the hint `0`,
a number the kernel never gives a constraint, so the kernel rejects it as the LRAT checker does. -/
@[expose] def renameHints (ren : List (ℕ × ℕ)) (hs : List ℕ) : List VeriPB.Hint :=
  hs.map fun h => .id ((ren.lookup h).getD 0)

/-- **The translation of the steps of an LRUP (RUP-only LRAT) certificate**, from the renaming
`ren` of certificate numbers to kernel numbers and the next kernel number `n`:
* a RUP step `addRup i c hints` becomes `rup c.toPB : ~ hints'`, with `hints'` the renumbered
  hints, and `i` is renamed to `n`, shadowing an earlier clause numbered `i`;
* the empty-clause step becomes `rup 0 ≥ 1 : hints'`, and the translation stops there, with that
  step as the conclusion, as `CNF.checkLRUP` stops;
* a deletion becomes `del` of the kernel numbers of the clauses it deletes, which are all present;
* a RAT step, which `CNF.checkLRUP` rejects, ends the translation (full LRAT with RAT steps
  requires `VeriPB.checkRed`, tracked in #8981). -/
@[expose] def toVeriPBAux : List (ℕ × ℕ) → ℕ → List LRAT.IntAction → VeriPB.Proof
  | _, _, [] => ⟨[], 0⟩
  | ren, n, .addEmpty _ hints :: _ =>
    ⟨[.rup (Clause.toPB []) (renameHints ren hints.toList)], n⟩
  | ren, n, .addRup i c hints :: rest =>
    let P := toVeriPBAux ((i, n) :: ren) (n + 1) rest
    ⟨.rup (Clause.ofDIMACS c.toList).toPB (.neg :: renameHints ren hints.toList) :: P.steps,
      P.conclusion⟩
  | _, _, .addRat .. :: _ => ⟨[], 0⟩
  | ren, n, .del ids :: rest =>
    let P := toVeriPBAux (ren.filter fun e => !ids.toList.contains e.1) n rest
    ⟨.del ((ren.filter fun e => ids.toList.contains e.1).map (·.2)) :: P.steps, P.conclusion⟩

/-- **An LRUP (RUP-only LRAT) certificate as a VeriPB kernel proof** for the formula
`φ.map Clause.toPB`. The clauses of `φ` keep their numbers `1, 2, …`, and the RUP/deletion/empty
steps translate one by one (`Cslib.Logic.PL.CNF.toVeriPBAux`); RAT steps abort the translation. -/
@[expose] def toVeriPB (φ : CNF ℕ) (cert : Array LRAT.IntAction) : VeriPB.Proof :=
  toVeriPBAux (φ.lratDB.map fun e => (e.1, e.1)) (φ.length + 1) cert.toList

end CNF

/-! ### Correctness -/

namespace VeriPB

/-- A clause of the LRAT database with its kernel number, during the translation. -/
private structure Entry where
  /-- The certificate number. -/
  key : ℕ
  /-- The kernel number. -/
  num : ℕ
  /-- The clause. -/
  clause : Clause ℕ

private def lratPart (J : List Entry) : List (ℕ × Clause ℕ) := J.map fun e => (e.key, e.clause)

private def renPart (J : List Entry) : List (ℕ × ℕ) := J.map fun e => (e.key, e.num)

private def pbPart (J : List Entry) : List (ℕ × PBConstr) :=
  J.map fun e => (e.num, e.clause.toPB.normalize)

private theorem pbPart_map_fst (J : List Entry) : (pbPart J).map (·.1) = J.map Entry.num := by
  simp [pbPart, Function.comp_def]

/-- A clause the LRAT database finds has a kernel number, under which the kernel database holds
its constraint. -/
private theorem lookup_parts {J : List Entry} (hJ : (J.map Entry.num).Nodup) {h : ℕ}
    {d : Clause ℕ} (hl : (lratPart J).lookup h = some d) :
    ∃ p, (renPart J).lookup h = some p ∧ lookup (pbPart J) p = some d.toPB.normalize := by
  induction J with
  | nil => simp [lratPart] at hl
  | cons e J ih =>
    simp only [List.map_cons, List.nodup_cons] at hJ
    by_cases he : h = e.key
    · subst he
      simp_all [lratPart, renPart, pbPart, lookup]
    · have hne : (h == e.key) = false := beq_false_of_ne he
      obtain ⟨p, hp, hq⟩ := ih hJ.2 (by simpa [lratPart, List.lookup_cons, hne] using hl)
      have hpe : e.num ≠ p := fun hpe => hJ.1 <| by
        have := (isSome_lookup_iff (pbPart J) p).1 (by simp [hq])
        grind [pbPart]
      exact ⟨p, by simpa [renPart, List.lookup_cons, hne] using hp,
        by simpa [lookup, pbPart, hpe] using hq⟩

private theorem trailConsistent_of_iff {t ρ : List (Literal ℕ)} (ht : TrailConsistent t)
    (hρ : ∀ l, l ∈ ρ ↔ l ∈ t) : TrailConsistent ρ :=
  trailConsistent_iff.2 fun l hl hn => trailConsistent_iff.1 ht l ((hρ l).1 hl) ((hρ _).1 hn)

/-- **The renumbered hints propagate in the kernel as the hints do in the LRAT checker**, from a
trail with the same literals. -/
private theorem rupHints_renameHints {J : List Entry} (hJ : (J.map Entry.num).Nodup)
    (neg : PBConstr) : ∀ (hs : List ℕ) (t ρ : List (Literal ℕ)), TrailConsistent t →
      (∀ l, l ∈ ρ ↔ l ∈ t) → CNF.propagateHints (lratPart J) t hs = true →
      rupHints (pbPart J) neg (CNF.renameHints (renPart J) hs) ρ = true
  | [], _, _, _, _, h => by simp [CNF.propagateHints_nil] at h
  | x :: hs, t, ρ, ht, hρ, h => by
    simp only [CNF.propagateHints, CNF.propagateWith] at h
    rcases hl : (lratPart J).lookup x with _ | d
    · simp [hl] at h
    obtain ⟨p, hp, hq⟩ := lookup_parts hJ hl
    simp only [CNF.renameHints, List.map_cons, hp, Option.getD_some, rupHints, resolve, hq,
      propagate_toPB d (trailConsistent_of_iff ht hρ), Clause.unitStep, Clause.residual_congr _ hρ]
    simp only [hl] at h
    rcases hr : d.residual t with _ | l | _ <;> simp only [hr] at h
    · rfl
    · obtain ⟨-, hlt, -⟩ := Clause.residual_eq_unit_iff.1 hr
      exact rupHints_renameHints hJ neg hs (l :: t) _ (ht.cons hlt)
        (fun m => by split_ifs <;> grind) h
    · simp at h

private theorem consistent_map_negate {d : Clause ℕ}
    (hd : ¬ ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d) :
    TrailConsistent (d.map Std.Internal.Sat.Literal.negate) :=
  trailConsistent_iff.2 fun x hx hnx => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    obtain ⟨m, hm, hml⟩ := List.mem_map.1 hnx
    grind [negate_negate]

/-- **A RUP step translates into an accepted `rup` step**: from the negation of a tautology the
kernel conflicts at once, and otherwise it propagates the negated literals, the trail the LRAT
checker starts from. -/
private theorem rup_toPB {J : List Entry} (hJ : (J.map Entry.num).Nodup) (d : Clause ℕ)
    (hs : List ℕ)
    (h : CNF.propagateHints (lratPart J) (d.map Std.Internal.Sat.Literal.negate) hs = true) :
    rup (pbPart J) d.toPB (.neg :: CNF.renameHints (renPart J) hs) = true := by
  simp only [rup, rupHints, resolve]
  by_cases hd : ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d
  · rw [propagate_nil_negate_toPB_of_isTautology hd]
  · obtain ⟨ρ, hρ, hset⟩ := propagate_nil_negate_toPB hd
    rw [hρ]
    exact rupHints_renameHints hJ _ _ _ _ (consistent_map_negate hd) hset h

/-- **A deletion on both sides**: the LRAT checker and the kernel delete the same entries, and
the kernel's `del` of the kernel numbers of the deleted clauses succeeds. -/
private theorem del_parts {J : List Entry} {n : ℕ} (hid : IdOk (pbPart J) n) (ids : Array ℕ) :
    lratPart (J.filter fun e => !ids.toList.contains e.key) =
        (lratPart J).filter (fun e => !ids.toList.contains e.1) ∧
      renPart (J.filter fun e => !ids.toList.contains e.key) =
        (renPart J).filter (fun e => !ids.toList.contains e.1) ∧
      IdOk (pbPart (J.filter fun e => !ids.toList.contains e.key)) n ∧
      runStep (pbPart J) n
        (.del (((renPart J).filter fun e => ids.toList.contains e.1).map (·.2))) =
        some (pbPart (J.filter fun e => !ids.toList.contains e.key), n) := by
  have hJ : (J.map Entry.num).Nodup := pbPart_map_fst J ▸ hid.nodup
  set J' := J.filter fun e => !ids.toList.contains e.key
  have hdel : ((renPart J).filter fun e => ids.toList.contains e.1).map (·.2) =
      (J.filter fun e => ids.toList.contains e.key).map Entry.num := by
    simp [renPart, List.filter_map, Function.comp_def]
  have hnd : ((J.filter fun e => ids.toList.contains e.key).map Entry.num).Nodup :=
    hJ.sublist (List.filter_sublist.map _)
  have hall : ((J.filter fun e => ids.toList.contains e.key).map Entry.num).all
      (fun i => (lookup (pbPart J) i).isSome) = true :=
    List.all_eq_true.2 fun p hp => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      exact (isSome_lookup_iff _ _).2
        ⟨_, List.mem_map_of_mem (List.mem_of_mem_filter he), rfl⟩
  have hp : (pbPart J).filter (fun e =>
      !((J.filter fun e => ids.toList.contains e.key).map Entry.num).contains e.1) =
      pbPart J' := by
    simp only [pbPart, J', List.filter_map]
    refine congrArg _ (List.filter_congr fun e he => ?_)
    simp only [Function.comp_apply, List.contains_eq_mem]
    congr 1
    refine decide_eq_decide.2 ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨e', ⟨he', hk⟩, hn⟩ => List.inj_on_of_nodup_map hJ he' he hn ▸ hk,
      fun hk => ⟨e, ⟨he, hk⟩, rfl⟩⟩
  refine ⟨by simp [J', lratPart, List.filter_map, Function.comp_def],
    by simp [J', renPart, List.filter_map, Function.comp_def], hp ▸ hid.filter _, ?_⟩
  simp only [runStep, hdel, hnd, hall, decide_true, Bool.and_self, ↓reduceIte, hp]

/-- **The invariant of the translation**: from LRUP and kernel databases that hold the same
clauses under the renaming, an accepted LRUP certificate translates into steps that the kernel runs
to a database naming a contradiction at the translated conclusion. -/
private theorem check_aux : ∀ (cert : List LRAT.IntAction) (J : List Entry) (n : ℕ),
    IdOk (pbPart J) n → CNF.checkLRUPAux (lratPart J) cert = true →
    ∃ D m, runSteps (pbPart J) n (CNF.toVeriPBAux (renPart J) n cert).steps = some (D, m) ∧
      namesContra D (CNF.toVeriPBAux (renPart J) n cert).conclusion = true
  | [], _, _, _, h | .addRat .. :: _, _, _, _, h => by simp [CNF.checkLRUPAux] at h
  | .addEmpty _ hints :: _, J, n, hid, h => by
    have hr := rupHints_renameHints (pbPart_map_fst J ▸ hid.nodup) (Clause.toPB []).negate
      hints.toList [] [] (by simp [trailConsistent_iff]) (by simp) h
    refine ⟨(n, (Clause.toPB []).normalize) :: pbPart J, n + 1,
      by simp [CNF.toVeriPBAux, runSteps, runStep, rup, hr], ?_⟩
    simp only [CNF.toVeriPBAux, namesContra, lookup_cons_self, Option.any_some]
    decide
  | .addRup i c hints :: rest, J, n, hid, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨D, m, hrun, hc⟩ :=
      check_aux rest (⟨i, n, Clause.ofDIMACS c.toList⟩ :: J) (n + 1) (hid.cons le_rfl _) h2
    refine ⟨D, m, ?_, hc⟩
    simp only [CNF.toVeriPBAux, runSteps, runStep, rup_toPB (pbPart_map_fst J ▸ hid.nodup) _ _ h1,
      ↓reduceIte]
    exact hrun
  | .del ids :: rest, J, n, hid, h => by
    obtain ⟨hl, hr, hid', hstep⟩ := del_parts hid ids
    obtain ⟨D, m, hrun, hc⟩ := check_aux rest _ n hid' (hl ▸ h)
    simp only [CNF.toVeriPBAux, ← hr, runSteps, hstep]
    exact ⟨D, m, hrun, hc⟩

/-! ### The converse, for runs that skip no hint -/

/-- A number that names no clause of the LRAT database has no kernel number. -/
private theorem lookup_renPart_eq_none {J : List Entry} {h : ℕ}
    (hl : (lratPart J).lookup h = none) : (renPart J).lookup h = none := by
  simp only [List.lookup_eq_none_iff, lratPart, renPart, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂] at hl ⊢
  exact hl

/-- The kernel database has no constraint numbered `0`. -/
private theorem lookup_pbPart_zero {J : List Entry} (h0 : ∀ e ∈ J, 0 < e.num) :
    lookup (pbPart J) 0 = none := by
  simp only [lookup, pbPart, Option.map_eq_none_iff, List.find?_eq_none, List.mem_map,
    beq_iff_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun e he => (h0 e he).ne'

/-- **A renumbered run that skips no hint propagates in the LRAT checker as in the kernel**, from
a consistent trail with the same literals: a hinted clause that conflicts in the kernel is
falsified, one that propagates without a conflict is asserting, so it is unit, and a hint that
names no clause names no constraint. -/
private theorem propagateHints_of_rupHints {J : List Entry} (hJ : (J.map Entry.num).Nodup)
    (h0 : ∀ e ∈ J, 0 < e.num) (neg : PBConstr) :
    ∀ (hs : List ℕ) (t ρ : List (Literal ℕ)), TrailConsistent t → (∀ l, l ∈ ρ ↔ l ∈ t) →
      hintsTight (pbPart J) neg (CNF.renameHints (renPart J) hs) ρ = true →
      rupHints (pbPart J) neg (CNF.renameHints (renPart J) hs) ρ = true →
      CNF.propagateHints (lratPart J) t hs = true
  | [], _, _, _, _, _, h => by simp [CNF.renameHints, rupHints] at h
  | x :: hs, t, ρ, ht, hρ, hT, h => by
    simp only [CNF.propagateHints, CNF.propagateWith]
    rcases hl : (lratPart J).lookup x with _ | d
    · simp [CNF.renameHints, lookup_renPart_eq_none hl, rupHints, resolve,
        lookup_pbPart_zero h0] at h
    obtain ⟨p, hp, hq⟩ := lookup_parts hJ hl
    simp only [CNF.renameHints, List.map_cons, hp, Option.getD_some, rupHints, hintsTight, resolve,
      hq, propagate_toPB d (trailConsistent_of_iff ht hρ), reduceCtorEq, decide_false,
      Bool.false_or, Clause.unitStep] at h hT
    dsimp only
    rw [← Clause.residual_congr _ hρ]
    rcases hr : d.residual ρ with _ | l | _ <;> simp only [hr] at h hT ⊢
    · obtain ⟨-, hlt, -⟩ := Clause.residual_eq_unit_iff.1 hr
      exact propagateHints_of_rupHints hJ h0 neg hs (l :: t) _
        (ht.cons fun hn => hlt ((hρ _).2 hn)) (fun m => by split_ifs <;> grind)
        (Bool.and_eq_true_iff.1 hT).2 h
    · obtain ⟨l, hl⟩ := exists_residual_eq_unit_of_asserting_toPB d (Bool.and_eq_true_iff.1 hT).1
      simp [hr] at hl

/-- **A `rup` step that skips no hint comes from a RUP step**: its negated clause does not
conflict by itself, so the clause is not a tautology, and the kernel and the LRAT checker start
from the negated literals. -/
private theorem propagateHints_of_rup {J : List Entry} (hJ : (J.map Entry.num).Nodup)
    (h0 : ∀ e ∈ J, 0 < e.num) (d : Clause ℕ) (hs : List ℕ)
    (hT : hintsTight (pbPart J) d.toPB.negate (.neg :: CNF.renameHints (renPart J) hs) [] = true)
    (h : rup (pbPart J) d.toPB (.neg :: CNF.renameHints (renPart J) hs) = true) :
    CNF.propagateHints (lratPart J) (d.map Std.Internal.Sat.Literal.negate) hs = true := by
  simp only [rup, rupHints, hintsTight, resolve] at h hT
  by_cases hd : ∃ l ∈ d, Std.Internal.Sat.Literal.negate l ∈ d
  · simp [propagate_nil_negate_toPB_of_isTautology hd] at hT
  · obtain ⟨ρ, hρ, hset⟩ := propagate_nil_negate_toPB hd
    rw [hρ] at h hT
    exact propagateHints_of_rupHints hJ h0 _ _ _ _ (consistent_map_negate hd) hset
      (Bool.and_eq_true_iff.1 hT).2 h

/-- **The converse invariant**: from LRUP and kernel databases that hold the same clauses under
the renaming, a translation that the kernel runs, skipping no hint, to a database naming a
contradiction at the translated conclusion comes from an accepted LRUP certificate. -/
private theorem checkLRUPAux_of_check {D : List (ℕ × PBConstr)} {m : ℕ} :
    ∀ (cert : List LRAT.IntAction) (J : List Entry) (n : ℕ),
      IdOk (pbPart J) n → 0 < n → (∀ e ∈ J, 0 < e.num) →
      stepsTight (pbPart J) n (CNF.toVeriPBAux (renPart J) n cert).steps = true →
      runSteps (pbPart J) n (CNF.toVeriPBAux (renPart J) n cert).steps = some (D, m) →
      namesContra D (CNF.toVeriPBAux (renPart J) n cert).conclusion = true →
      CNF.checkLRUPAux (lratPart J) cert = true
  | [], J, _, _, _, h0, _, hrun, hc | .addRat .. :: _, J, _, _, _, h0, _, hrun, hc => by
    obtain ⟨rfl, -⟩ := by simpa [CNF.toVeriPBAux, runSteps] using hrun
    simp [CNF.toVeriPBAux, namesContra, lookup_pbPart_zero h0] at hc
  | .addEmpty _ hints :: _, J, n, hid, _, h0, hT, hrun, _ => by
    simp only [CNF.toVeriPBAux, runSteps, runStep, stepsTight, Step.hintTight,
      Bool.and_eq_true] at hrun hT
    split_ifs at hrun with hr
    exact propagateHints_of_rupHints (pbPart_map_fst J ▸ hid.nodup) h0 _ _ [] []
      (by simp [trailConsistent_iff]) (by simp) hT.1 hr
  | .addRup i c hints :: rest, J, n, hid, hn, h0, hT, hrun, hc => by
    simp only [CNF.toVeriPBAux, stepsTight, Step.hintTight, runSteps, runStep,
      Bool.and_eq_true] at hT hrun hc
    split_ifs at hrun with hr
    simp only [hr, ↓reduceIte] at hT
    have h0' : ∀ e ∈ (⟨i, n, Clause.ofDIMACS c.toList⟩ :: J : List Entry), 0 < e.num := by grind
    simp only [CNF.checkLRUPAux, Bool.and_eq_true]
    exact ⟨propagateHints_of_rup (pbPart_map_fst J ▸ hid.nodup) h0 _ _ hT.1 hr,
      checkLRUPAux_of_check rest (⟨i, n, Clause.ofDIMACS c.toList⟩ :: J) (n + 1)
        (hid.cons le_rfl _) (by omega) h0' hT.2 hrun hc⟩
  | .del ids :: rest, J, n, hid, hn, h0, hT, hrun, hc => by
    obtain ⟨hl, hr, hid', hstep⟩ := del_parts hid ids
    simp only [CNF.toVeriPBAux, ← hr, stepsTight, Step.hintTight, runSteps, hstep, Bool.true_and]
      at hT hrun hc
    simp only [CNF.checkLRUPAux, ← hl]
    exact checkLRUPAux_of_check rest _ n hid' hn (fun e he => h0 e (List.mem_of_mem_filter he))
      hT hrun hc

end VeriPB

namespace CNF

open VeriPB

private theorem lratEntries_parts (φ : CNF ℕ) :
    let J : List Entry := φ.lratDB.map fun e => ⟨e.1, e.1, e.2⟩
    lratPart J = φ.lratDB ∧ renPart J = (φ.lratDB.map fun e => (e.1, e.1)) ∧
      pbPart J = initDb (φ.map Clause.toPB) ∧
      (φ.map Clause.toPB).length + 1 = φ.length + 1 :=
  ⟨by simp [lratPart, Function.comp_def], by simp [renPart, Function.comp_def],
    by simp [pbPart, initDb, lratDB, List.zipIdx_map, Function.comp_def], by simp⟩

/-- **LRUP (RUP-only LRAT) certificates are VeriPB proofs**: if `CNF.checkLRUP` accepts a
RUP-only certificate for `φ`, the implicational VeriPB kernel checker `VeriPB.check` accepts its
translation for the clauses of `φ` read as pseudo-Boolean constraints. Full LRAT certificates with
RAT steps (`CNF.checkLRATRat`) are not covered; translating RAT/PR steps into `VeriPB.checkRed` is
tracked in #8981. The converse fails for runs that skip a hint
(`Cslib.Logic.PL.CNF.checkLRUP_iff_check_toVeriPB`). -/
theorem check_toVeriPB {φ : CNF ℕ} {cert : Array LRAT.IntAction} (h : φ.checkLRUP cert = true) :
    check (φ.map Clause.toPB) (φ.toVeriPB cert) = true := by
  obtain ⟨hl, hr, hp, hn⟩ := lratEntries_parts φ
  obtain ⟨D, m, hrun, hc⟩ := check_aux cert.toList (φ.lratDB.map fun e => ⟨e.1, e.1, e.2⟩)
    (φ.length + 1) (hp ▸ hn ▸ idOk_initDb _) (by rwa [hl])
  simp only [check, toVeriPB, hn, ← hp, ← hr, hrun, hc]

/-- **For runs that skip no hint, LRUP (RUP-only LRAT) and `VeriPB.check` accept the same
certificates.** If the kernel run of the translation skips no hint
(`Cslib.Logic.PL.VeriPB.hintTight`: every hinted clause it propagates without a conflict is unit,
and no RUP step conflicts from its negated clause alone), then `CNF.checkLRUP` accepts the
certificate exactly when `VeriPB.check` accepts its translation (on certificates with RAT steps,
both sides return `false`, whereas full LRAT `CNF.checkLRATRat` may accept them). The hypothesis
is needed: the kernel skips a hinted clause with two literals left, which `checkLRUP` rejects, and
it refutes the negation of a tautological RUP clause at once, whatever its hints. -/
theorem checkLRUP_iff_check_toVeriPB {φ : CNF ℕ} {cert : Array LRAT.IntAction}
    (hT : hintTight (φ.map Clause.toPB) (φ.toVeriPB cert) = true) :
    φ.checkLRUP cert = true ↔ check (φ.map Clause.toPB) (φ.toVeriPB cert) = true := by
  refine ⟨check_toVeriPB, fun h => ?_⟩
  obtain ⟨hl, hr, hp, hn⟩ := lratEntries_parts φ
  have h0 : ∀ e ∈ (φ.lratDB.map fun e => (⟨e.1, e.1, e.2⟩ : Entry)), 0 < e.num := by
    simp [lratDB]
  simp only [check, hintTight, toVeriPB, hn, ← hp, ← hr] at h hT
  split at h
  · rename_i D m hrun
    rw [checkLRUP, ← hl]
    exact checkLRUPAux_of_check cert.toList _ _ (hp ▸ hn ▸ idOk_initDb _) (by omega) h0 hT hrun h
  · cases h

/-! ### Size and fragment -/

/-- The translation of the steps has at most one step per certificate step, and at most one hint
more than the certificate step: the `~` hint of a RUP step. -/
private theorem toVeriPBAux_size (ren : List (ℕ × ℕ)) (n : ℕ) (cert : List LRAT.IntAction) :
    (toVeriPBAux ren n cert).steps.length ≤ cert.length ∧
      VeriPB.hintCount (toVeriPBAux ren n cert).steps ≤ lrupHintCount cert + cert.length := by
  fun_induction toVeriPBAux ren n cert <;>
    simp_all +zetaDelta [VeriPB.hintCount, VeriPB.Step.hintCount, lrupHintCount, renameHints] <;>
    omega

/-- **The translation has at most one step per certificate step.** -/
theorem length_toVeriPB_le (φ : CNF ℕ) (cert : Array LRAT.IntAction) :
    (φ.toVeriPB cert).steps.length ≤ cert.size := by
  simpa [toVeriPB] using (toVeriPBAux_size _ _ cert.toList).1

/-- **The translation has at most `H + S` hints**, for an LRUP certificate of `S` steps with `H`
hints (`Cslib.Logic.PL.CNF.lrupHintCount`): the hints of each step, renumbered, and the `~` hint
of each RUP step. -/
theorem hintCount_toVeriPB_le (φ : CNF ℕ) (cert : Array LRAT.IntAction) :
    VeriPB.hintCount (φ.toVeriPB cert).steps ≤ lrupHintCount cert.toList + cert.size := by
  simpa [toVeriPB] using (toVeriPBAux_size _ _ cert.toList).2

private theorem toVeriPBAux_fragment (ren : List (ℕ × ℕ)) (n : ℕ) (cert : List LRAT.IntAction) :
    ∀ s ∈ (toVeriPBAux ren n cert).steps,
      (∃ (d : Clause ℕ) (hs : List VeriPB.Hint), s = .rup d.toPB hs) ∨ ∃ ids, s = .del ids := by
  fun_induction toVeriPBAux ren n cert <;> grind

/-- **The translation uses only `rup` steps for clauses and `del` steps**: no `pol`, `rupSearch`
or `pbc`. -/
theorem toVeriPB_fragment (φ : CNF ℕ) (cert : Array LRAT.IntAction) :
    ∀ s ∈ (φ.toVeriPB cert).steps,
      (∃ (d : Clause ℕ) (hs : List VeriPB.Hint), s = .rup d.toPB hs) ∨ ∃ ids, s = .del ids :=
  toVeriPBAux_fragment _ _ _

/-! ### Corollaries -/

/-- **The checker with redundance accepts the translation** of an accepted LRUP certificate with
the conclusion `UNSAT`, for every objective. -/
theorem checkRed_toVeriPB {φ : CNF ℕ} {cert : Array LRAT.IntAction}
    (h : φ.checkLRUP cert = true) (obj : Option VeriPB.Objective) :
    VeriPB.checkRed (φ.map Clause.toPB) obj
      ⟨(φ.toVeriPB cert).steps.map .step, .unsat (φ.toVeriPB cert).conclusion⟩ = true := by
  rw [VeriPB.checkRed_map_step]
  exact check_toVeriPB h

/-- **The kernel checker is complete for CNF**: a CNF formula has a kernel proof of `UNSAT` for
its clauses read as pseudo-Boolean constraints exactly when it is unsatisfiable. The proof is the
translation of the certificate of `Cslib.Algorithms.Lean.DPLL.solve`. -/
theorem exists_check_iff (φ : CNF ℕ) :
    (∃ P, VeriPB.check (φ.map Clause.toPB) P = true) ↔ ¬ φ.Satisfiable := by
  refine ⟨fun ⟨_, h⟩ => VeriPB.not_satisfiable_cnf_of_check h, fun h => ?_⟩
  obtain ⟨cert, hc⟩ := (Cslib.Algorithms.Lean.DPLL.exists_checkLRUP_iff φ).2 h
  exact ⟨_, check_toVeriPB hc⟩

/-- **The checker with redundance is complete for CNF**: for every objective, a CNF formula has
a proof of `UNSAT` that `Cslib.Logic.PL.VeriPB.checkRed` accepts exactly when it is
unsatisfiable. -/
theorem exists_checkRed_iff (φ : CNF ℕ) (obj : Option VeriPB.Objective) :
    (∃ (P : VeriPB.RedProof) (q : ℕ), P.conclusion = .unsat q ∧
      VeriPB.checkRed (φ.map Clause.toPB) obj P = true) ↔ ¬ φ.Satisfiable := by
  refine ⟨fun ⟨_, _, hq, h⟩ => VeriPB.not_satisfiable_cnf_of_checkRed h hq, fun h => ?_⟩
  obtain ⟨cert, hc⟩ := (Cslib.Algorithms.Lean.DPLL.exists_checkLRUP_iff φ).2 h
  exact ⟨_, _, rfl, checkRed_toVeriPB hc obj⟩

end CNF

end Cslib.Logic.PL
