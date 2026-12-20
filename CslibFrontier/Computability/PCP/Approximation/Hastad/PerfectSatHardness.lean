/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
public import CslibFrontier.Computability.PCP.Approximation.MaxExactThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PCP.Approximation.Hastad.SatReduction
import CslibFrontier.Computability.PCP.Approximation.Hastad.SatSoundness
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmoothHardness
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Håstad's optimal perfect-completeness MAX-E3SAT hardness (Theorem 6.5)

This module proves Håstad's optimal inapproximability theorem for **satisfiable** exact 3-CNF
formulas (`[Hastad2001]`, Section 6, Theorem 6.5, author PDF pp. 42–49): for every `0 < ε < 1 / 8`,
distinguishing satisfiable E3-CNF formulas with three pairwise distinct variables per clause
(`CNF.IsExactThreeDistinct`) from those in which every truth assignment satisfies at most the
fraction `7 / 8 + ε` of clauses is NP-hard under native multi-tape polynomial-time many-one promise
reductions (`PromiseProblem.NPHard encCNF (GapMaxExactThreeSAT 1 (7 / 8 + ε))`).

## Proof structure

1. **Multi-scale soundness of `3S_δ`**: given `0 < ε < 1 / 8`,
   `Cslib.PCP.Hastad.gapSmoothLabelCover_sat_dichotomy` (at tolerance `τ = ε / 4`) supplies a
   dyadic noise denominator `q > 0`, a nonempty numerator list `scales` with `2 * a ≤ q`,
   smoothness `ζ > 0`, and Label Cover soundness `0 < η < 1` forcing
   `multiScaleSatProb ≤ 7 / 8 + ε / 4` on every `ζ`-smooth Label Cover no-instance.
2. **Smooth, large-image Label Cover hardness**: choosing `minImg > 0` so that the zero-mask drop
   fraction `w := (1 / 2) ^ minImg` satisfies `w < ε / 2` ensures
   `(7 / 8 + ε / 4) / (1 - w) ≤ 7 / 8 + ε`. Then
   `Cslib.Complexity.exists_GapSmoothLabelCover_npHard` supplies finite nonempty alphabets `β, γ`,
   encoding `encG`, and NP-hardness of `GapSmoothLabelCover β γ η ζ minImg`.
3. **Two-sided folded unweighted reduction**: instantiating `Reduction.Tables.ofFintype` and
   composing with `Cslib.PCP.Hastad.SatReduction.reduceSat` (`isPolyTime_reduceSat`,
   `isExactThreeDistinct_reduceSat`, `satisfiable_reduceSat_of_satisfies`,
   `one_sub_unsatVal_reduceSat_le`) transfers perfect completeness `1`
   (`mem_yes_GapMaxExactThreeSAT_one`) and soundness `7 / 8 + ε` directly to
   `GapMaxExactThreeSAT 1 (7 / 8 + ε)`.

## Source-to-Lean mapping

* **Instance model and encoding**: `CNF ℕ` formulas encoded by `encCNF` (binary variable indices);
  formulas are unweighted lists of clauses counted with multiplicity, and `1 - φ.unsatVal` is the
  maximum fraction of satisfied clauses. `[Hastad2001]` Definition 2.3 (author PDF, Feb. 18, 2002,
  p. 7) requires clause length exactly 3; pairwise distinct variables per clause are the reading
  under which the random-assignment weight `7 / 8` of p. 8 and Theorem 2.15 hold.
  `GapMaxExactThreeSAT_one_npHard` proves the stronger distinct-variable statement
  (`CNF.IsExactThreeDistinct`), while `GapExactThreeSAT_seven_div_eight_add_npHard` gives the
  literal-length one (`GapExactThreeSAT`, three not necessarily distinct literals).
* **Reduction and algorithm model**: `PromiseProblem.NPHard` uses native multi-tape
  `ComputableInPolyTime` many-one reductions; `P_eq_NP_of_satisfiable_maxExactThreeSAT_approx`
  quantifies over native polynomial-time algorithms `A : CNF ℕ → List ℕ` (returning the list of
  variables set to `true`), matching Johnson's `7 / 8`-approximation
  `Cslib.Complexity.exists_polyTime_maxExactThreeSAT_approx`.
* **Proof route vs. statement**: the proof uses smooth, large-image Label Cover and a dyadic
  multi-scale mixture of Håstad's `3S_δ` test rather than Håstad's continuous exponential noise
  schedule, establishing the published statement for every non-degenerate `ε`, on a stricter
  instance class.

## Main results

* `Cslib.Complexity.GapMaxExactThreeSAT_one_npHard`: `[Hastad2001]` Theorem 6.5 (gap form,
  perfect completeness `1` vs. `7 / 8 + ε` on `CNF.IsExactThreeDistinct` formulas).
* `Cslib.Complexity.GapExactThreeSAT_seven_div_eight_add_npHard`: direct corollary on the
  existing `Cslib.Complexity.GapExactThreeSAT` interface (improving the fixed-constant PCP bound
  `Cslib.Complexity.GapExactThreeSAT_npHard`).
* `Cslib.Complexity.P_eq_NP_of_satisfiable_maxExactThreeSAT_approx`: corollary of `[Hastad2001]`
  Theorem 6.5 for algorithms returning an assignment (whereas `[Hastad2001]`'s formulation for
  satisfiable instances is the gap itself, Definition 2.17, and Definitions 2.12–2.14 are
  numerical): any polynomial-time algorithm satisfying at least `ρ * φ.length` clauses
  (`7 / 8 < ρ`) on every satisfiable `CNF.IsExactThreeDistinct` formula implies `P = NP`.

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Section 6, Theorem 6.5
  (author PDF pp. 42–49).
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.Hastad Cslib.PCP.Hastad.SatReduction
  Turing.MultiTapeTM ComputableInPolyTime

/-- Yes-instances of `GapMaxExactThreeSAT 1 s` are exactly the satisfiable E3-CNF formulas with
three distinct variables per clause (`CNF.IsExactThreeDistinct ∧ CNF.Satisfiable`). -/
theorem mem_yes_GapMaxExactThreeSAT_one {s : ℝ} {φ : CNF ℕ} :
    φ ∈ (GapMaxExactThreeSAT 1 s).yes ↔ φ.IsExactThreeDistinct ∧ φ.Satisfiable := by
  rw [mem_yes_GapMaxExactThreeSAT, ← CNF.unsatVal_eq_zero_iff]
  exact and_congr_right fun _ =>
    ⟨fun h => le_antisymm (by linarith) φ.unsatVal_nonneg, fun h => by linarith⟩

/-- **Håstad's Theorem 6.5 (perfect-completeness MAX-E3SAT hardness, gap form)** `[Hastad2001]`
(Section 6, Theorem 6.5, author PDF pp. 42–49): for every `0 < ε < 1 / 8`, distinguishing
satisfiable E3-CNF formulas with three pairwise distinct variables per clause
(`CNF.IsExactThreeDistinct`) from those in which every assignment satisfies at most the fraction
`7 / 8 + ε` of clauses is NP-hard under native multi-tape polynomial-time promise reductions. -/
theorem GapMaxExactThreeSAT_one_npHard {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    PromiseProblem.NPHard encCNF (GapMaxExactThreeSAT 1 (7 / 8 + ε)) := by
  obtain ⟨q, scales, ζ, η, hq, hscales, ha, hζ, hη0, hη1, hdich⟩ :=
    gapSmoothLabelCover_sat_dichotomy (by linarith : (0 : ℝ) < ε / 4)
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hw_lt : (1 / 2 : ℝ) ^ (k + 1) < ε / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt hk
  obtain ⟨β, γ, _, _, _, _, _, _, encG, hLC⟩ :=
    exists_GapSmoothLabelCover_npHard hη0 hη1 hζ (k + 1)
  let leftPivot : β := Classical.arbitrary β
  let T := Reduction.Tables.ofFintype (β := β) q (Classical.arbitrary γ)
  have hT : T.Valid := Reduction.Tables.valid_ofFintype q _
  refine hLC.trans ⟨reduceSat T leftPivot scales, isPolyTime_reduceSat T leftPivot scales encG,
    fun g hg => by
      obtain ⟨ℓ, r, hℓr⟩ := (satisfiable_toGraph_projectionEval_iff g).1
        (mem_yes_GapSmoothLabelCover.1 hg).1
      exact mem_yes_GapMaxExactThreeSAT_one.2 ⟨isExactThreeDistinct_reduceSat hT leftPivot scales g,
        satisfiable_reduceSat_of_satisfies hT leftPivot scales hℓr⟩,
    fun g hg => ?_⟩
  obtain ⟨hval, hsmooth, himg⟩ := (mem_no_GapSmoothLabelCover hη1).1 hg
  have hedge : g.edges ≠ [] := fun hnil => by
    rw [(ConstraintGraph.unsatVal_eq_zero_iff _).2 ((satisfiable_toGraph_projectionEval_iff g).2
      ⟨fun _ => leftPivot, fun _ => T.pivot, fun _ hd => absurd (hnil ▸ hd) List.not_mem_nil⟩)]
      at hval
    linarith
  exact (mem_no_GapMaxExactThreeSAT (by linarith)).2
    ⟨isExactThreeDistinct_reduceSat hT leftPivot scales g,
      (one_sub_unsatVal_reduceSat_le hq hT leftPivot hscales
        (fun a ha' => (Nat.le_mul_of_pos_left a two_pos).trans (ha a ha')) hedge
        (by omega : 0 < k + 1) himg (hdich.2 hsmooth
          ((PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => (1 : ℝ)) (s := fun _ => η) hη1).2
            hval))).trans
        ((div_le_iff₀ (by linarith)).2
          (by nlinarith [show (0 : ℝ) ≤ (1 / 2) ^ (k + 1) by positivity]))⟩

/-- **Håstad's Theorem 6.5 on `GapExactThreeSAT`**: for every `0 < ε < 1 / 8`, distinguishing
satisfiable exact 3-CNF formulas (with repeated literals permitted) from those in which every
assignment satisfies at most `7 / 8 + ε` of the clauses is NP-hard, improving the fixed-constant
PCP bound `Cslib.Complexity.GapExactThreeSAT_npHard`. -/
theorem GapExactThreeSAT_seven_div_eight_add_npHard {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 8) :
    PromiseProblem.NPHard encCNF (GapExactThreeSAT (7 / 8 + ε)) :=
  (GapMaxExactThreeSAT_one_npHard hε hε1).mono
    (fun _ hφ => let ⟨hdist, hsat⟩ := mem_yes_GapMaxExactThreeSAT_one.1 hφ
      yes_GapExactThreeSAT ▸ ⟨fun c hc => (hdist c hc).length_eq, hsat⟩)
    (fun _ hφ => let ⟨hdist, hval⟩ := (mem_no_GapMaxExactThreeSAT (by linarith)).1 hφ
      (mem_no_GapExactThreeSAT (by linarith)).2 ⟨fun c hc => (hdist c hc).length_eq, by linarith⟩)

/-- **Corollary of Håstad's Theorem 6.5 (assignment-returning approximation form)**: whereas
`[Hastad2001]`'s formulation for satisfiable instances is the gap itself (Definition 2.17) and
Definitions 2.12–2.14 are numerical, this corollary applies to algorithms returning an assignment:
for every `7 / 8 < ρ`, any polynomial-time algorithm `A` that outputs, on every **satisfiable**
`CNF.IsExactThreeDistinct` formula `φ`, a list of variables set to `true` satisfying at least
`ρ * φ.length` clauses implies `P = NP`. This strengthens `P_eq_NP_of_maxExactThreeSAT_approx` to
algorithms that need only succeed on satisfiable formulas and matches Johnson's
`7 / 8`-approximation `Cslib.Complexity.exists_polyTime_maxExactThreeSAT_approx`. -/
theorem P_eq_NP_of_satisfiable_maxExactThreeSAT_approx {A : CNF ℕ → List ℕ} {ρ : ℝ}
    (hρ : 7 / 8 < ρ) (hA : ComputableInPolyTime A encCNF (encList encNat))
    (happrox : ∀ φ : CNF ℕ, φ.IsExactThreeDistinct → φ.Satisfiable →
      ρ * φ.length ≤ φ.length - φ.countUnsat (fun v => decide (v ∈ A φ)))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  set ε : ℝ := (min ρ 1 - 7 / 8) / 2 with hε_def
  have hε0 : 0 < ε := by linarith [lt_min hρ (by norm_num : (7 / 8 : ℝ) < 1)]
  have hε1 : ε < 1 / 8 := by linarith [min_le_right ρ 1]
  obtain ⟨a, b, hb, hsa, haρ⟩ := exists_nat_div_nat_btwn (by linarith : (0 : ℝ) < ρ)
    (by linarith [min_le_left ρ 1] : 7 / 8 + ε < ρ)
  have hu : ComputableInPolyTime (fun φ : CNF ℕ => φ.countUnsat fun v => decide (v ∈ A φ))
      encCNF encNat := unary_to_binary.comp (by polytime)
  refine (GapMaxExactThreeSAT_one_npHard hε0 hε1).P_eq_NP_of_mem_PromiseP (mem_PromiseP_iff.2
    ⟨fun φ => decide (a * φ.length + b * φ.countUnsat (fun v => decide (v ∈ A φ)) ≤ b * φ.length),
      by polytime,
      fun φ hφ => let ⟨hdist, hsat⟩ := mem_yes_GapMaxExactThreeSAT_one.1 hφ
        decide_eq_true ((Nat.mul_add_mul_le_mul_iff_div_mul_le_sub hb).2 <|
          (mul_le_mul_of_nonneg_right haρ.le (Nat.cast_nonneg _)).trans (happrox φ hdist hsat)),
      fun φ hφ => decide_eq_false fun h => by
        obtain ⟨_, hval⟩ := (mem_no_GapMaxExactThreeSAT (by linarith)).1 hφ
        have hpos : (0 : ℝ) < φ.length :=
          Nat.cast_pos.2 (CNF.length_pos_of_unsatVal_pos (by linarith))
        have hle := (le_div_iff₀ hpos).1 (CNF.unsatVal_le φ (fun v => decide (v ∈ A φ)))
        nlinarith [(Nat.mul_add_mul_le_mul_iff_div_mul_le_sub (K := ℝ) hb).1 h]⟩) enc

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity and boundary check at `ε = 1 / 16` (`7 / 8 + 1 / 16 = 15 / 16 < 1`): exhibits a
satisfiable yes-instance and an unsatisfiable `7 / 8`-value no-instance of
`GapMaxExactThreeSAT 1 (15 / 16)`, verifies the no-instance is excluded from `.yes` under perfect
completeness, and checks that `.no` collapses to `∅` at the boundary `ε = 1 / 8`. -/
private example :
    let yesφ : CNF ℕ := [[(0, true), (1, true), (2, true)]]
    let all8 : CNF ℕ :=
      [ [(0, false), (1, false), (2, false)], [(0, false), (1, false), (2, true)],
        [(0, false), (1, true), (2, false)], [(0, false), (1, true), (2, true)],
        [(0, true), (1, false), (2, false)], [(0, true), (1, false), (2, true)],
        [(0, true), (1, true), (2, false)], [(0, true), (1, true), (2, true)] ]
    yesφ ∈ (GapMaxExactThreeSAT 1 (7 / 8 + 1 / 16)).yes ∧
      all8 ∈ (GapMaxExactThreeSAT 1 (7 / 8 + 1 / 16)).no ∧
      all8 ∉ (GapMaxExactThreeSAT 1 (7 / 8 + 1 / 16)).yes ∧
      (GapMaxExactThreeSAT 1 (7 / 8 + 1 / 8)).no = ∅ := by
  intro yesφ all8
  have hcount (σ : ℕ → Bool) : all8.countUnsat σ = 1 := by
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;>
      simp [all8, CNF.countUnsat, h0, h1, h2]
  have hval : all8.unsatVal = 1 / 8 := by
    refine le_antisymm ?_ ((CNF.le_unsatVal_iff _).2 fun σ => ?_)
    · simpa [hcount, all8] using all8.unsatVal_le (fun _ => false)
    · simp [hcount, all8]
  refine ⟨mem_yes_GapMaxExactThreeSAT_one.2 ⟨by decide, ⟨fun _ => true, by decide⟩⟩,
    (mem_no_GapMaxExactThreeSAT (by norm_num)).2 ⟨by decide, by linarith⟩,
    fun h => by
      linarith [(CNF.unsatVal_eq_zero_iff all8).2 (mem_yes_GapMaxExactThreeSAT_one.1 h).2],
    ?_⟩
  · ext φ
    simp only [GapMaxExactThreeSAT, PromiseProblem.no_restrict, Set.mem_inter_iff,
      PromiseProblem.mem_no_gapMax, Set.mem_empty_iff_false, iff_false, not_and]
    intro h _
    linarith

end Cslib.Complexity
