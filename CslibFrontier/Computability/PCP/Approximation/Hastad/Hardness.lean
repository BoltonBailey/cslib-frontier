/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.GapLin
public import CslibFrontier.Computability.PCP.Approximation.Hastad.Reduction
public import CslibFrontier.Computability.PCP.Approximation.ThreeXOR
public import CslibFrontier.Logics.Propositional.CSP.UnsatVal
import CslibFrontier.Computability.PCP.Approximation.LabelCover.SmallSoundness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.Rat.Approximation

/-!
# Håstad's optimal inapproximability for MAX-E3LIN-2 and MAX-E3SAT (imperfect completeness)

This module connects small-soundness Label Cover (`Cslib.Complexity.GapLabelCover_npHard_pow`),
Håstad's noisy 3-bit linear test dichotomy (`Cslib.PCP.Hastad.gapLabelCover_dichotomy_lt_one`),
the folded Long Code reduction (`Cslib.PCP.Hastad.Reduction.reduce`), and the four-clause XOR
gadget (`Cslib.Logic.PL.CSP.toCNFBounded`) to establish:

1. **MAX-E3LIN-2 (`GapExactThreeLin`, `[Hastad2001]` Theorem 5.4, author PDF pp. 27-29: statement
   p. 27, proof pp. 28-29 / JACM pp. 821-822)**: for every `0 < δ`, `0 < ε` with
   `1 / 2 + ε < 1 - δ`, distinguishing systems of
   parity equations on three distinct variables (`e.scope.length = 3 ∧ e.scope.Nodup`, matching
   `[Hastad2001]` Definition 2.5, author PDF p. 7) of value at least `1 - δ` from those of value
   at most `1 / 2 + ε` is NP-hard (`GapExactThreeLin_npHard`). Consequently, any polynomial-time
   `ρ`-approximation algorithm for MAX-E3LIN-2 with `1 / 2 < ρ` (approximation factor `2 - ε`)
   implies `P = NP` (`P_eq_NP_of_maxExactThreeLin_approx`).
2. **`GapLin (1 - δ) (1 / 2 + ε)` (`[Goldreich2007DraftR5]` Theorem 10.9, r5 PDF p. 80 / printed
   p. 462, in the corrected separated range)**: transferring `GapExactThreeLin` to
   `Cslib.Complexity.XORSAT.System` via `toGapLin` proves NP-hardness of
   `GapLin (1 - δ) (1 / 2 + ε)` for every `0 < δ`, `0 < ε` with `1 / 2 + ε < 1 - δ`
   (`GapLin_npHard_of_lt`), upgrading the fixed-constant Exercise 10.5 result
   `Cslib.Complexity.exists_GapLin_npHard`.
3. **MAX-E3SAT with imperfect completeness (`GapMaxExactThreeSAT`, `[Hastad2001]` Theorem 6.1,
   author PDF pp. 38-39: statement p. 38, proof pp. 38-39 / JACM p. 831)**: composing with
   `CSP.toCNFBounded 3 CSP.paritySem` transfers
   `CSP.unsatVal` by an exact factor of four (`CSP.unsatVal_toCNFBounded_parity`) and preserves
   distinctness (`CNF.IsExactThreeDistinct`), proving NP-hardness of
   `GapMaxExactThreeSAT (1 - δ) (7 / 8 + ε)` for every `0 < δ`, `0 < ε` with
   `7 / 8 + ε < 1 - δ` (`GapMaxExactThreeSAT_npHard`). Consequently, any polynomial-time
   `ρ`-approximation algorithm for MAX-E3SAT on `CNF.IsExactThreeDistinct` formulas with
   `7 / 8 < ρ` (approximation factor `8 / 7 - ε`) implies `P = NP`
   (`P_eq_NP_of_maxExactThreeSAT_approx`), matching Johnson's polynomial-time `7 / 8`-approximation
   `Cslib.Complexity.exists_polyTime_maxExactThreeSAT_approx`.

**Scope and distinction from `[Hastad2001]` Theorem 6.5.** `GapMaxExactThreeSAT (1 - δ) (7 / 8 + ε)`
has *imperfect completeness* `1 - δ < 1` and requires three distinct variables per clause
(`CNF.IsExactThreeDistinct`); it sits alongside `Cslib.Complexity.GapExactThreeSAT s` (which fixes
completeness `1` and permits repeated literals in a clause). For Håstad's stronger hardness for
*satisfiable* E3-CNF formulas (`[Hastad2001]` Theorem 6.5, author PDF pp. 42–49), see
`Cslib.Complexity.GapMaxExactThreeSAT_one_npHard` in
`CslibFrontier.Computability.PCP.Approximation.Hastad.PerfectSatHardness`.

## Main definitions

* `Cslib.Complexity.GapExactThreeLin`: MAX-E3LIN-2 gap problem on three distinct variables per
  equation (`CSP Bool ℕ` under `CSP.paritySem`).
* `Cslib.Complexity.GapMaxExactThreeSAT`: imperfect-completeness MAX-E3SAT gap problem on three
  distinct variables per clause (`CNF ℕ` under `CNF.IsExactThreeDistinct`).
* `Cslib.Complexity.toGapLin`: polynomial-time conversion from `CSP Bool ℕ` parity systems to
  `XORSAT.System`, mapping the empty system to a single satisfiable three-variable equation.

## Main results

* `Cslib.Logic.PL.CSP.unsatVal_toCNFBounded_parity`: exact quarter-factor value transfer under the
  four-clause XOR gadget.
* `Cslib.Complexity.polyTimeReducible_GapExactThreeLin_GapLin`: reduction from `GapExactThreeLin`
  to `GapLin`.
* `Cslib.Complexity.polyTimeReducible_GapExactThreeLin_GapMaxExactThreeSAT`: reduction from
  `GapExactThreeLin c s` to `GapMaxExactThreeSAT ((3 + c) / 4) ((3 + s) / 4)`.
* `Cslib.Complexity.GapExactThreeLin_npHard`: NP-hardness of `GapExactThreeLin (1 - δ) (1 / 2 + ε)`.
* `Cslib.Complexity.GapLin_npHard_of_lt`: NP-hardness of `GapLin (1 - δ) (1 / 2 + ε)`.
* `Cslib.Complexity.GapMaxExactThreeSAT_npHard`: NP-hardness of
  `GapMaxExactThreeSAT (1 - δ) (7 / 8 + ε)`.
* `Cslib.Complexity.gapMax_restrict_mem_PromiseP_of_approx`: an approximation algorithm decides
  the gap problem of a maximization objective.
* `Cslib.Complexity.P_eq_NP_of_maxExactThreeLin_approx`: `[Hastad2001]` Theorem 5.4,
  inapproximability of MAX-E3LIN-2 beyond `1 / 2` (factor `2 - ε`).
* `Cslib.Complexity.P_eq_NP_of_maxExactThreeSAT_approx`: `[Hastad2001]` Theorem 6.1,
  inapproximability of MAX-E3SAT beyond `7 / 8` (factor `8 / 7 - ε`).

## References

* [J. Håstad, *Some optimal inapproximability results*][Hastad2001], Definition 2.5 (author PDF
  p. 7), Theorem 5.4 (author PDF pp. 27-29: statement p. 27, proof pp. 28-29 / JACM pp. 821-822),
  and Theorem 6.1 (author PDF pp. 38-39: statement p. 38, proof pp. 38-39 / JACM p. 831).
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft of April 2007,
  Theorem 10.9 (r5.pdf PDF p. 80 / printed p. 462)][Goldreich2007DraftR5].
-/

public section

namespace Cslib.Logic.PL.CSP

/-- Under the four-clause parity gadget, the unsatisfiability value falls by an exact factor of
four on every system of three-variable parity equations (including the empty system). -/
theorem unsatVal_toCNFBounded_parity {V : Type*} {F : CSP Bool V}
    (hF : ∀ c ∈ F, c.scope.length = 3) :
    (F.toCNFBounded 3 paritySem).unsatVal = F.unsatVal paritySem / 4 := by
  obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal paritySem F
  exact le_antisymm
    (by simpa only [proportion_countUnsat_toCNFBounded_parity hF σ, hσ] using
      (F.toCNFBounded 3 paritySem).unsatVal_le σ)
    ((CNF.le_unsatVal_iff _).2 fun σ =>
      (proportion_countUnsat_toCNFBounded_parity hF σ).symm ▸
        div_le_div_of_nonneg_right (CSP.unsatVal_le paritySem F σ) (by norm_num))

end Cslib.Logic.PL.CSP

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.Hastad Cslib.PCP.Hastad.Reduction
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### Gap problems for MAX-E3LIN-2 and imperfect-completeness MAX-E3SAT -/

/-- The gap problem of **MAX-E3LIN-2** (`[Hastad2001]`, Definition 2.5): parity equations over
three distinct variables (`CSP Bool ℕ` under `CSP.paritySem`), separating systems of value
`1 - unsatVal ≥ c` from those of value `≤ s` (with `s < c`). -/
@[expose] noncomputable def GapExactThreeLin (c s : ℝ) : PromiseProblem (CSP Bool ℕ) :=
  (PromiseProblem.gapMax (fun F => 1 - F.unsatVal CSP.paritySem) (fun _ => c) (fun _ => s)).restrict
    {F | ∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup}

/-- Yes-instances of `GapExactThreeLin c s`: distinct 3-variable parity systems of value at least
`c`. -/
theorem mem_yes_GapExactThreeLin {c s : ℝ} {F : CSP Bool ℕ} :
    F ∈ (GapExactThreeLin c s).yes ↔
      (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) ∧ c ≤ 1 - F.unsatVal CSP.paritySem := by
  simp only [GapExactThreeLin, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, and_comm]

/-- No-instances of `GapExactThreeLin c s` for `s < c`: distinct 3-variable parity systems of value
at most `s`. -/
theorem mem_no_GapExactThreeLin {c s : ℝ} (hsc : s < c) {F : CSP Bool ℕ} :
    F ∈ (GapExactThreeLin c s).no ↔
      (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) ∧ 1 - F.unsatVal CSP.paritySem ≤ s := by
  simp only [GapExactThreeLin, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => c) (s := fun _ => s) hsc,
    Set.mem_ofPred_eq, and_comm]

/-- The gap problem of **MAX-E3SAT with completeness `c` and soundness `s`**, on formulas with
three distinct variables per clause (`CNF.IsExactThreeDistinct`). Unlike
`Cslib.Complexity.GapExactThreeSAT s` (which fixes completeness `1` and permits repeated literals),
this problem allows imperfect completeness `c < 1` and matches the distinct-variable model of
`Cslib.Complexity.exists_polyTime_maxExactThreeSAT_approx` and `[Hastad2001]` Theorem 6.1. -/
@[expose] noncomputable def GapMaxExactThreeSAT (c s : ℝ) : PromiseProblem (CNF ℕ) :=
  (PromiseProblem.gapMax (fun φ => 1 - φ.unsatVal) (fun _ => c) (fun _ => s)).restrict
    {φ | φ.IsExactThreeDistinct}

/-- Yes-instances of `GapMaxExactThreeSAT c s`. -/
theorem mem_yes_GapMaxExactThreeSAT {c s : ℝ} {φ : CNF ℕ} :
    φ ∈ (GapMaxExactThreeSAT c s).yes ↔ φ.IsExactThreeDistinct ∧ c ≤ 1 - φ.unsatVal := by
  simp only [GapMaxExactThreeSAT, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMax, Set.mem_ofPred_eq, and_comm]

/-- No-instances of `GapMaxExactThreeSAT c s` for `s < c`. -/
theorem mem_no_GapMaxExactThreeSAT {c s : ℝ} (hsc : s < c) {φ : CNF ℕ} :
    φ ∈ (GapMaxExactThreeSAT c s).no ↔ φ.IsExactThreeDistinct ∧ 1 - φ.unsatVal ≤ s := by
  simp only [GapMaxExactThreeSAT, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => c) (s := fun _ => s) hsc,
    Set.mem_ofPred_eq, and_comm]

/-! ### Bridge to `GapLin` (`XORSAT.System`) and four-clause reduction to `GapMaxExactThreeSAT` -/

/-- Convert a `CSP Bool ℕ` parity system to an `XORSAT.System`, replacing the empty system by the
single satisfiable equation `x₀ ⊕ x₁ ⊕ x₂ = 0` so that the empty yes-instance of `GapExactThreeLin`
maps to a nonempty yes-instance of `GapLin`. -/
@[expose] def toGapLin (F : CSP Bool ℕ) : XORSAT.System :=
  if F.isEmpty then [⟨[0, 1, 2], false⟩] else F.map fun c => ⟨c.scope, c.rel⟩

/-- `toGapLin` is computable in polynomial time under `encCSP encBool encNat` and
`XORSAT.encoding`. -/
@[fun_prop]
theorem computableInPolyTime_toGapLin :
    ComputableInPolyTime toGapLin (encCSP encBool encNat) XORSAT.encoding :=
  ComputableInPolyTime.ite (ComputableInPolyTime.listIsEmpty' (encConstraint encBool encNat))
    (.const ([⟨[0, 1, 2], false⟩] : XORSAT.System))
    (ComputableInPolyTime.map (by fun_prop : ComputableInPolyTime
      (fun c : Constraint Bool ℕ => (⟨c.scope, c.rel⟩ : AffineEquation ℕ)) _ _))

private theorem countSat_map_affine (F : CSP Bool ℕ) (σ : ℕ → Bool) :
    AffineSystem.countSat (F.map fun c => (⟨c.scope, c.rel⟩ : AffineEquation ℕ)) σ =
      F.countP (Constraint.eval CSP.paritySem σ) := by
  rw [AffineSystem.countSat, List.countP_map]
  exact List.countP_congr fun c _ => by
    simp [Constraint.eval, CSP.paritySem, AffineEquation.Holds, List.sum_eq_foldl,
      Bool.add_eq_xor, Bool.zero_eq_false]

private theorem countSat_div_add_countUnsat_div {F : CSP Bool ℕ} (hF : 0 < F.length)
    (σ : ℕ → Bool) :
    (F.countP (Constraint.eval CSP.paritySem σ) : ℝ) / F.length +
      (F.countP (fun c => !Constraint.eval CSP.paritySem σ c) : ℝ) / F.length = 1 := by
  rw [← add_div, ← Nat.cast_add,
    show F.countP (Constraint.eval CSP.paritySem σ) +
      F.countP (fun c => !Constraint.eval CSP.paritySem σ c) = F.length from
        (List.length_eq_countP_add_countP (Constraint.eval CSP.paritySem σ)).symm,
    div_self (Nat.cast_ne_zero.2 hF.ne')]

/-- **`GapExactThreeLin` reduces to `GapLin`**: for `c ≤ 1` and `s < s' ≤ c`, `toGapLin` maps
`GapExactThreeLin c s` to `GapLin c s'` in polynomial time. The strict slack `s < s'` bridges
`GapExactThreeLin`'s `≤ s` no-condition to `GapLin`'s `< s'` no-condition. -/
theorem polyTimeReducible_GapExactThreeLin_GapLin {c s s' : ℝ} (hc1 : c ≤ 1) (hs : s < s')
    (hs'c : s' ≤ c) :
    PromiseProblem.PolyTimeReducible (encCSP encBool encNat) XORSAT.encoding
      (GapExactThreeLin c s) (GapLin c s') := by
  refine ⟨toGapLin, computableInPolyTime_toGapLin, fun F hF => ?_, fun F hF => ?_⟩
  · simp only [mem_yes_GapExactThreeLin, mem_yes_GapLin] at hF ⊢
    rcases eq_or_ne F [] with rfl | he
    · exact ⟨fun _ => false, hc1.trans_eq (by
        norm_num [show AffineSystem.countSat (toGapLin []) (fun _ => false) = 1 by decide,
          show (toGapLin []).length = 1 by rfl])⟩
    · obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
      refine ⟨σ, ?_⟩
      simp only [toGapLin, List.isEmpty_eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte,
        countSat_map_affine, List.length_map]
      linarith [countSat_div_add_countUnsat_div (List.length_pos_of_ne_nil he) σ]
  · rw [mem_no_GapExactThreeLin (hs.trans_le hs'c)] at hF
    have he : F ≠ [] := fun h0 => by linarith [show F.unsatVal CSP.paritySem = 0 by simp [h0]]
    refine mem_no_GapLin.2 ⟨hs'c, fun σ => ?_⟩
    simp only [toGapLin, List.isEmpty_eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte,
      countSat_map_affine, List.length_map]
    linarith [CSP.unsatVal_le CSP.paritySem F σ,
      countSat_div_add_countUnsat_div (List.length_pos_of_ne_nil he) σ]

/-- **The four-clause reduction from MAX-E3LIN-2 to MAX-E3SAT** (`[Hastad2001]`, proof of
Theorem 6.1, author PDF pp. 38-39 / JACM p. 831): `CSP.toCNFBounded 3 CSP.paritySem` maps
`GapExactThreeLin c s` to `GapMaxExactThreeSAT ((3 + c) / 4) ((3 + s) / 4)` in polynomial time,
preserving distinctness of the three variables in every clause. -/
theorem polyTimeReducible_GapExactThreeLin_GapMaxExactThreeSAT {c s : ℝ} (hsc : s < c) :
    PromiseProblem.PolyTimeReducible (encCSP encBool encNat) encCNF
      (GapExactThreeLin c s) (GapMaxExactThreeSAT ((3 + c) / 4) ((3 + s) / 4)) :=
  ⟨CSP.toCNFBounded 3 CSP.paritySem, CSP.computableInPolyTime_toCNFBounded_parity encNat,
    fun _ hF => let ⟨h1, h2⟩ := mem_yes_GapExactThreeLin.1 hF
      mem_yes_GapMaxExactThreeSAT.2 ⟨CSP.isExactThreeDistinct_toCNFBounded_parity h1,
        by linarith [CSP.unsatVal_toCNFBounded_parity fun e he => (h1 e he).1]⟩,
    fun _ hF => let ⟨h1, h2⟩ := (mem_no_GapExactThreeLin hsc).1 hF
      (mem_no_GapMaxExactThreeSAT (by linarith)).2
        ⟨CSP.isExactThreeDistinct_toCNFBounded_parity h1,
          by linarith [CSP.unsatVal_toCNFBounded_parity fun e he => (h1 e he).1]⟩⟩

/-! ### NP-hardness of MAX-E3LIN-2, `GapLin`, and imperfect-completeness MAX-E3SAT -/

/-- **Håstad's Theorem 5.4 (gap form, distinct variables)** `[Hastad2001]` (author PDF pp. 27-29:
statement p. 27, proof pp. 28-29 / JACM pp. 821-822): for every `0 < δ`, `0 < ε` with
`1 / 2 + ε < 1 - δ`, distinguishing systems of
three-variable parity equations over distinct variables of value at least `1 - δ` from those of
value at most `1 / 2 + ε` is NP-hard. -/
theorem GapExactThreeLin_npHard {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (h : 1 / 2 + ε < 1 - δ) :
    PromiseProblem.NPHard (encCSP encBool encNat) (GapExactThreeLin (1 - δ) (1 / 2 + ε)) := by
  let m : ℕ := Nat.ceil (2 / δ) + 3
  have hm2 : 2 ≤ m := by omega
  have hinv_le : 1 / (m : ℝ) ≤ δ / 2 := (one_div_le (by positivity) (half_pos hδ)).2 <|
    (one_div_div δ 2).symm ▸ (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_right _ 3))
  have hinv_lt_half : 1 / (m : ℝ) < 1 / 2 :=
    one_div_lt_one_div_of_lt two_pos (by exact_mod_cast (by omega : 2 < m))
  obtain ⟨η, hη0, hη1, hdich⟩ :=
    gapLabelCover_dichotomy_lt_one (ε := ε / 8) (δ := 1 / (m : ℝ))
      (by linarith) (by positivity) hinv_lt_half
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hη0
    (by norm_num : (1 - 1 / (6000 * 2 ^ 186) : ℝ) < 1)
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (lt_min (half_pos hδ) (div_pos hε zero_lt_four))
    (sub_lt_self 1 (by positivity : 0 < 1 / (m : ℝ)))
  let n : ℕ := max n₁ n₂ + 1
  let k : ℕ := 21 * n
  let A := Bool × (Fin 6 → Bool)
  let β := Fin k → A × A
  let γ := Fin k → A
  have hLC_npHard : PromiseProblem.NPHard
      (Graph.encoding (encPi (encPi (encProd encBool (encPi encBool)))))
      (GapLabelCover β γ 1 η) :=
    (GapLabelCover_npHard_pow (by positivity : 0 < k)).mono (fun _ hg => hg) fun g hg => by
      rw [GapLabelCover, PromiseProblem.mem_no_gapMax] at hg ⊢
      rw [show (k : ℝ) / 21 = n from by simp [k], Real.rpow_natCast] at hg
      exact ⟨hg.1.trans <| (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((le_max_left n₁ n₂).trans (Nat.le_succ _))).trans hn₁.le, hη1⟩
  have hcard_ge : n₂ ≤ Fintype.card β :=
    ((le_max_right n₁ n₂).trans (Nat.le_succ _)).trans <|
      (Nat.le_mul_of_pos_left n (by omega : 0 < 21)).trans <|
        (Nat.lt_two_pow_self (n := k)).le.trans <|
          (Nat.pow_le_pow_left (by norm_num : 2 ≤ 128 * 128) k).trans_eq
            (by simp [β, A, Fintype.card_prod])
  obtain ⟨hw_lt_δ, hw_lt_ε⟩ := lt_min_iff.mp <|
    (pow_le_pow_of_le_one (by linarith) (sub_le_self 1 (by positivity)) hcard_ge).trans_lt hn₂
  let y₀ : γ := fun _ => (false, fun _ => false)
  let T : Tables β γ m := Tables.ofFintype m y₀
  have hT : T.Valid := Tables.valid_ofFintype m y₀
  refine hLC_npHard.trans ⟨reduce T, isPolyTime_reduce T (encPi (encProd encBool (encPi encBool))),
    fun g hg => ?_, fun g hg => ?_⟩
  · refine mem_yes_GapExactThreeLin.2 ⟨scopes_reduce hT g, ?_⟩
    by_cases hedge : g.edges = []
    · rw [reduce_of_edges_nil T hedge, (CSP.unsatVal_eq_zero_iff CSP.paritySem [trivialEq]).2
        ⟨fun _ => false, by decide⟩]
      linarith
    · obtain ⟨B, A_tbl, hB, hprob⟩ := (hdich hedge).1 hg
      obtain ⟨σ, hσ⟩ := exists_countSat_reduce_ge hm2 hT hedge hB A_tbl
      linarith [countSat_div_add_countUnsat_div (length_reduce_pos hm2 hT g) σ,
        CSP.unsatVal_le CSP.paritySem (reduce T g) σ]
  · refine (mem_no_GapExactThreeLin h).2 ⟨scopes_reduce hT g, ?_⟩
    have hedge : g.edges ≠ [] := fun hnil => by
      rw [GapLabelCover, PromiseProblem.mem_no_gapMax, (ConstraintGraph.unsatVal_eq_zero_iff _).2
        ⟨fun _ => ((fun _ => (y₀ 0, y₀ 0)), y₀),
          fun i => absurd (i.isLt.trans_eq (congrArg List.length hnil)) (Nat.not_lt_zero _)⟩] at hg
      linarith
    refine sub_le_comm.mp ((CSP.le_unsatVal_iff _ _).2 fun σ => ?_)
    have hprob := (hdich hedge).2 hg (decodeRight T σ) (decodeLeft T σ) (isOdd_decodeRight T σ)
    have hsat_le : _ ≤ 1 / 2 + ε := (countSat_reduce_div_length_le hm2 hT hedge σ).trans <|
      (div_le_div_of_nonneg_right hprob (by linarith)).trans
        ((div_le_iff₀ (by linarith)).2 (by nlinarith))
    linarith [countSat_div_add_countUnsat_div (length_reduce_pos hm2 hT g) σ]

/-- **Goldreich Theorem 10.9 (`gapLin_{1 - δ, 1 / 2 + ε}` is NP-hard)** `[Goldreich2007DraftR5]`
(r5.pdf PDF p. 80 / printed p. 462, in the corrected separated range `1 / 2 + ε < 1 - δ`;
`[Hastad2001]` Theorem 5.4): for every `0 < δ`, `0 < ε` with `1 / 2 + ε < 1 - δ`, the promise
problem `GapLin (1 - δ) (1 / 2 + ε)` on `XORSAT.System` is NP-hard. -/
theorem GapLin_npHard_of_lt {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (h : 1 / 2 + ε < 1 - δ) :
    PromiseProblem.NPHard XORSAT.encoding (GapLin (1 - δ) (1 / 2 + ε)) :=
  (GapExactThreeLin_npHard hδ (by linarith : 0 < ε / 2) (by linarith)).trans
    (polyTimeReducible_GapExactThreeLin_GapLin (c := 1 - δ) (s := 1 / 2 + ε / 2) (s' := 1 / 2 + ε)
      (by linarith) (by linarith) (by linarith))

/-- **Håstad's Theorem 6.1 (gap form, imperfect completeness, distinct variables)** `[Hastad2001]`
(author PDF pp. 38-39: statement p. 38, proof pp. 38-39 / JACM p. 831): for every `0 < δ`,
`0 < ε` with `7 / 8 + ε < 1 - δ`,
distinguishing E3-CNF formulas with three distinct variables per clause of value at least `1 - δ`
from those of value at most `7 / 8 + ε` is NP-hard.

This theorem has imperfect completeness `1 - δ < 1`; for `[Hastad2001]` Theorem 6.5 (perfect
completeness `1` vs `7 / 8 + ε`), see `Cslib.Complexity.GapMaxExactThreeSAT_one_npHard` in
`CslibFrontier.Computability.PCP.Approximation.Hastad.PerfectSatHardness`. -/
theorem GapMaxExactThreeSAT_npHard {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (h : 7 / 8 + ε < 1 - δ) :
    PromiseProblem.NPHard encCNF (GapMaxExactThreeSAT (1 - δ) (7 / 8 + ε)) :=
  (GapExactThreeLin_npHard (mul_pos zero_lt_four hδ)
    (mul_pos zero_lt_four hε) (by linarith)).trans <|
    (show (3 + (1 - 4 * δ)) / 4 = 1 - δ by ring) ▸
    (show (3 + (1 / 2 + 4 * ε)) / 4 = 7 / 8 + ε by ring) ▸
    polyTimeReducible_GapExactThreeLin_GapMaxExactThreeSAT (by linarith)

/-! ### Approximation-factor consequences (`2 - ε` for MAX-E3LIN-2 and `8 / 7 - ε` for MAX-E3SAT) -/

/-- For any threshold `0 ≤ t < 1` and ratio `t < ρ`, there exist `δ, ε > 0` separating
`t + ε < 1 - δ` and `t + ε < ρ * (1 - δ)`. -/
private theorem exists_gap_params_of_gt {t ρ : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hρ : t < ρ) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧ t + ε < 1 - δ ∧ t + ε < ρ * (1 - δ) :=
  ⟨(min ρ 1 - t) / 4, (min ρ 1 - t) / 4, by linarith [lt_min hρ ht1], by linarith [lt_min hρ ht1],
    by linarith [min_le_right ρ 1], by nlinarith [lt_min hρ ht1, min_le_left ρ 1, min_le_right ρ 1]⟩

/-- Generic rational-threshold decider turning a polynomial-time `ρ`-approximation algorithm into a
`PromiseP` decider for a restricted `gapMax (1 - uval)` problem when `s < 1` and `s < ρ * c`. -/
theorem gapMax_restrict_mem_PromiseP_of_approx {α : Type} {enc : α ↪ List Bool}
    {P : α → Prop} {len u : α → ℕ} {uval : α → ℝ} {ρ c s : ℝ}
    (hs1 : s < 1) (hsρc : s < ρ * c)
    (hlen : ComputableInPolyTime len enc encNat)
    (hu : ComputableInPolyTime u enc encNat)
    (huval_le : ∀ x, P x → uval x ≤ (u x : ℝ) / len x)
    (hlen_pos : ∀ x, P x → 0 < uval x → 0 < len x)
    (happrox : ∀ x, P x → ρ * (1 - uval x) * len x ≤ (len x : ℝ) - u x) :
    (PromiseProblem.gapMax (fun x => 1 - uval x) (fun _ => c) (fun _ => s)).restrict {x | P x} ∈
      PromiseP enc := by
  by_cases hno : c ≤ s ∨ ρ < 0
  · refine mem_PromiseP_iff.2 ⟨fun _ => true, ComputableInPolyTime.const true,
      fun _ _ => rfl, fun x hx => False.elim ?_⟩
    simp only [PromiseProblem.no_restrict, Set.mem_inter_iff, PromiseProblem.mem_no_gapMax,
      Set.mem_ofPred_eq] at hx
    rcases hno with hcs | hρ
    · exact hcs.not_gt hx.1.2
    · have hpos : (0 : ℝ) < len x := Nat.cast_pos.2 (hlen_pos x hx.2 (by linarith))
      by_cases hs0 : s < 0
      · have : 0 < ρ * (1 - uval x) := mul_pos_of_neg_of_neg hρ (by linarith)
        nlinarith [happrox x hx.2, (le_div_iff₀ hpos).1 (huval_le x hx.2)]
      · have : c < 0 := by nlinarith [not_lt.1 hs0]
        linarith
  · obtain ⟨hcs, hρ⟩ := not_or.1 hno
    rw [not_le] at hcs
    rw [not_lt] at hρ
    have hdec : ∃ (dec : α → Bool) (q : ℝ), ComputableInPolyTime dec enc encBool ∧
        s < q ∧ q < ρ * c ∧ ∀ y, dec y = true ↔ q * len y ≤ (len y : ℝ) - u y := by
      by_cases hs0 : 0 ≤ s
      · obtain ⟨a, b, hb, hsq, hqρc⟩ := exists_nat_div_nat_btwn (lt_of_le_of_lt hs0 hsρc) hsρc
        refine ⟨fun x => decide (a * len x + b * u x ≤ b * len x), (a : ℝ) / b, by polytime,
          hsq, hqρc, fun y => ?_⟩
        simpa [decide_eq_true_eq] using Nat.mul_add_mul_le_mul_iff_div_mul_le_sub (K := ℝ) hb
      · obtain ⟨a, b, hb, hqa, hqb⟩ :=
          exists_nat_div_nat_btwn (by linarith : 0 < -s) (by linarith : -ρ * c < -s)
        refine ⟨fun x => decide (b * u x ≤ (a + b) * len x), -((a : ℝ) / b), by polytime,
          by linarith, by linarith, fun y => ?_⟩
        rw [decide_eq_true_eq, ← Nat.cast_le (α := ℝ), neg_mul, neg_le_sub_iff_le_add,
          div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 hb)]
        push_cast
        constructor <;> intro h <;> linarith
    obtain ⟨dec, q, hpoly, hsq, hqρc, hiff⟩ := hdec
    refine mem_PromiseP_iff.2 ⟨dec, hpoly, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [PromiseProblem.yes_restrict, Set.mem_inter_iff, PromiseProblem.mem_yes_gapMax,
        Set.mem_ofPred_eq] at hx
      exact (hiff x).2 <|
        (mul_le_mul_of_nonneg_right (hqρc.le.trans (mul_le_mul_of_nonneg_left hx.1 hρ))
          (Nat.cast_nonneg _)).trans (happrox x hx.2)
    · simp only [PromiseProblem.no_restrict, Set.mem_inter_iff, PromiseProblem.mem_no_gapMax,
        Set.mem_ofPred_eq] at hx
      refine Bool.eq_false_iff.2 fun h => ?_
      have hpos : (0 : ℝ) < len x := Nat.cast_pos.2 (hlen_pos x hx.2 (by linarith))
      have hle := (le_div_iff₀ hpos).1 (huval_le x hx.2)
      nlinarith [(hiff x).1 h]

/-- **Håstad's Theorem 5.4: MAX-E3LIN-2 has no polynomial-time `(1 / 2 + ε)`-approximation
algorithm (factor `2 - ε`) unless `P = NP`** `[Hastad2001]` (author PDF pp. 27-29: statement
p. 27, proof pp. 28-29 / JACM pp. 821-822).
If a polynomial-time algorithm `A` outputs, on every system `F` of three-variable parity equations
over distinct variables, a list of variables set to `true` satisfying at least
`ρ · (1 - unsatVal F) · |F|` equations with `1 / 2 < ρ`, then `P = NP`. -/
theorem P_eq_NP_of_maxExactThreeLin_approx {A : CSP Bool ℕ → List ℕ} {ρ : ℝ}
    (hρ : 1 / 2 < ρ) (hA : ComputableInPolyTime A (encCSP encBool encNat) (encList encNat))
    (happrox : ∀ F : CSP Bool ℕ, (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) →
      ρ * (1 - F.unsatVal CSP.paritySem) * F.length ≤
        F.length - F.countP (fun e => !Constraint.eval CSP.paritySem
          (fun v => decide (v ∈ A F)) e))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  obtain ⟨δ, ε, hδ, hε, hgap, hsρc⟩ :=
    exists_gap_params_of_gt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hρ
  exact (GapExactThreeLin_npHard hδ hε hgap).P_eq_NP_of_mem_PromiseP
    (gapMax_restrict_mem_PromiseP_of_approx (by linarith) hsρc
      (length_list_binary _) (unary_to_binary.comp (by polytime))
      (fun F hF => CSP.countUnsat_toCNFBounded CSP.paritySem (fun e he => (hF e he).1.le) _ ▸
        CSP.unsatVal_le CSP.paritySem F _)
      (fun _ _ hpos => List.length_pos_of_ne_nil fun h0 => hpos.ne' (by simp [h0]))
      (fun F hF => CSP.countUnsat_toCNFBounded CSP.paritySem (fun e he => (hF e he).1.le) _ ▸
        happrox F hF)) enc

/-- **Håstad's Theorem 6.1: MAX-E3SAT has no polynomial-time `(7 / 8 + ε)`-approximation
algorithm (factor `8 / 7 - ε`) unless `P = NP`** `[Hastad2001]` (author PDF pp. 38-39: statement
p. 38, proof pp. 38-39 / JACM p. 831).
If a polynomial-time algorithm `A` outputs, on every formula `φ` with three distinct variables per
clause (`CNF.IsExactThreeDistinct`), a list of variables set to `true` satisfying at least
`ρ · (1 - unsatVal φ) · |φ|` clauses with `7 / 8 < ρ`, then `P = NP`. This matches the
`7 / 8`-approximation of Johnson's algorithm
`Cslib.Complexity.exists_polyTime_maxExactThreeSAT_approx`. -/
theorem P_eq_NP_of_maxExactThreeSAT_approx {A : CNF ℕ → List ℕ} {ρ : ℝ}
    (hρ : 7 / 8 < ρ) (hA : ComputableInPolyTime A encCNF (encList encNat))
    (happrox : ∀ φ : CNF ℕ, φ.IsExactThreeDistinct →
      ρ * (1 - φ.unsatVal) * φ.length ≤
        φ.length - φ.countUnsat (fun v => decide (v ∈ A φ)))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  obtain ⟨δ, ε, hδ, hε, hgap, hsρc⟩ :=
    exists_gap_params_of_gt (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num) hρ
  exact (GapMaxExactThreeSAT_npHard hδ hε hgap).P_eq_NP_of_mem_PromiseP
    (gapMax_restrict_mem_PromiseP_of_approx (by linarith) hsρc
      (by polytime) (unary_to_binary.comp (by polytime))
      (fun φ _ => CNF.unsatVal_le φ _)
      (fun _ _ hpos => CNF.length_pos_of_unsatVal_pos hpos) happrox) enc

end Cslib.Complexity
