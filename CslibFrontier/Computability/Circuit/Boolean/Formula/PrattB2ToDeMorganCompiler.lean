/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Equivalence
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Basic
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.SumsetExtractor
public import CslibFrontier.Foundations.Data.BitString.AffineSubspace
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.RandomRestriction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.Formula.B2Core
import CslibFrontier.Computability.Communication.XorPeriodAndMuxSensitivityKRW
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constant-1 `B₂ → De Morgan` Compilation, Unate Dichotomy, and Greedy Affine-Twig Bounds

This module develops three self-contained basis-comparison and shrinkage developments for Boolean
formulas over the full binary basis `B₂` (`Cslib.Circuits.fullSignature 2 Bool`,
`Cslib.Circuits.fullInterpretation`), upgrading the coarse exponent-`8` translation
`formulaSize_le_two_pow_eight_mul_clog_b2` in `B2Equivalence.lean` and delineating the coordinate-
vs. affine-restriction behavior of `B₂` formulas. It formalizes self-contained theorems and
intermediate steps after Pratt (1975), Chockler and Zwick (2001), and the greedy `L < 2n` base
regime of Seto and Tamaki (2013), pending primary-source verification and `CslibFrontierResults/`
registration rather than claiming finished registered cited endpoints.

## Scope

* Constant-`1` computable `B₂ → De Morgan` compilation (`prattB2ToDeMorgan`, after Pratt, 1975):
  preserves semantics (`eval_prattB2ToDeMorgan`) and satisfies
  `((prattB2ToDeMorgan F).leafSize : ℝ) ≤ (F.leafSize : ℝ) ^ Real.logb 3 10`
  (`leafSize_prattB2ToDeMorgan_le_rpow`), its exact `3 ^ k ↦ 10 ^ k` integer recurrence bound
  (`leafSize_prattB2ToDeMorgan_le_pow_ten`), the function-level simulation
  `(formulaSize f : ℝ) ≤ (b2FormulaSize f : ℝ) ^ Real.logb 3 10`
  (`formulaSize_le_b2FormulaSize_rpow_logb_three_ten`), and exact tightness on `parity 3`
  (`formulaSize_parity_three_eq_b2FormulaSize_rpow`).
* Binary (`B₂`) unate coordinate-restriction dichotomy (after Chockler and Zwick, 2001): exact
  14-vs-2 characterization of unate binary operations via `BitString.IsUnate`
  (`isUnate_fin2_iff_not_xor_xnor`, `card_isUnate_fin2`), a computable zero-leaf-blowup compiler
  `unateB2ToDeMorgan` for unate `B₂` formulas (`eval_unateB2ToDeMorgan`,
  `leafSize_unateB2ToDeMorgan_le`, `formulaSize_le_leafSize_of_allUnateB2`), and the exact `R_p`
  expected-size bound pinning `Γ_{B₂} = 1` on `parity n` (`b2FormulaSize_parity_comp_fill`,
  `rpExpect_b2FormulaSize_le`, `rpExpect_b2FormulaSize_parity_eq`).
* Greedy `L < 2n` affine-twig base regime (after Seto and Tamaki, 2013; this is the greedy base
  regime, not their full `c · n` `#SAT`/shrinkage theorem): every `B₂` formula `F` on `n` bits is
  constant on a nonempty `𝔽₂`-affine subspace of dimension at least `n - (F.leafSize + 1) / 2`
  (`exists_monochromatic_injective_affine_of_b2Formula`,
  `exists_monochromatic_affineSubspace_of_b2Formula`), yielding the subtraction-free
  `2 * n + 1 ≤ b2FormulaSize f + 2 * d` lower bound for `(n, d)`-affine dispersers
  (`two_mul_add_one_le_b2FormulaSize_add_of_isAffineDisperser`) and tightness of the greedy
  affine-twig codimension `(L + 1) / 2` bound at `L = 2 * m` on
  `AffineDisperser.Li.splitDotProduct (2 * m)` (`b2FormulaSize_splitDotProduct_even_le`,
  paired with `AffineDisperser.Li.isAffineDisperser_splitDotProduct_even`).
* No primary-source theorem, section, or page locators in Pratt (1975), Chockler and Zwick (2001),
  or Seto and Tamaki (2013) are claimed here, and no endpoint is registered in
  `CslibFrontierResults/`.

## Main definitions

* `Cslib.Circuits.Boolean.prattB2ToDeMorgan`: computable centroid-and-gadget compiler from `B₂`
  formulas to De Morgan formulas.
* `Cslib.Circuits.Boolean.AllUnateB2`, `Cslib.Circuits.Boolean.unateB2ToDeMorgan`: unate `B₂`
  formula predicate (via `Cslib.BitString.IsUnate`) and zero-leaf-blowup De Morgan compilation.
* `Cslib.Circuits.Boolean.b2Restrict`: partial-assignment restriction of a `B₂` formula.

## Main results

* `Cslib.Circuits.Boolean.eval_prattB2ToDeMorgan`,
  `Cslib.Circuits.Boolean.leafSize_prattB2ToDeMorgan_eq_zero`,
  `Cslib.Circuits.Boolean.leafSize_prattB2ToDeMorgan_le_rpow`,
  `Cslib.Circuits.Boolean.leafSize_prattB2ToDeMorgan_le_pow_ten`: semantic correctness and
  constant-`1` `L ^ (log₃ 10)` leaf-size bound for `prattB2ToDeMorgan`.
* `Cslib.Circuits.Boolean.formulaSize_le_b2FormulaSize_rpow_logb_three_ten`,
  `Cslib.Circuits.Boolean.formulaSize_parity_three_eq_b2FormulaSize_rpow`: basis-simulation
  inequality and equality witness at `parity 3`.
* `Cslib.Circuits.Boolean.isUnate_fin2_iff_not_xor_xnor`,
  `Cslib.Circuits.Boolean.card_isUnate_fin2`,
  `Cslib.Circuits.Boolean.eval_unateB2ToDeMorgan`,
  `Cslib.Circuits.Boolean.leafSize_unateB2ToDeMorgan_le`,
  `Cslib.Circuits.Boolean.formulaSize_le_leafSize_of_allUnateB2`: binary (`B₂`) 14-vs-2 unate
  classification and zero-blowup compilation.
* `Cslib.Circuits.Boolean.eval_b2Restrict`, `Cslib.Circuits.Boolean.leafSize_b2Restrict`,
  `Cslib.Circuits.Boolean.b2FormulaSize_parity_comp_fill`,
  `Cslib.Circuits.Boolean.rpExpect_b2FormulaSize_le`,
  `Cslib.Circuits.Boolean.rpExpect_b2FormulaSize_parity_eq`: exact `Γ_{B₂} = 1` shrinkage under
  `R_p`.
* `Cslib.Circuits.Boolean.exists_monochromatic_injective_affine_of_b2Formula`,
  `Cslib.Circuits.Boolean.exists_monochromatic_affineSubspace_of_b2Formula`,
  `Cslib.Circuits.Boolean.two_mul_add_one_le_b2FormulaSize_add_of_isAffineDisperser`,
  `Cslib.Circuits.Boolean.b2FormulaSize_splitDotProduct_even_le`: greedy `L < 2n` affine-twig
  monochromatic subspace bound, disperser lower bound, and `splitDotProduct` upper bound.

## References

* V. R. Pratt, *The effect of basis on size of Boolean expressions*, 16th Annual Symposium on
  Foundations of Computer Science (FOCS 1975), pp. 119–121.
* H. Chockler and U. Zwick, *Which bases admit non-trivial shrinkage of formulae?*, Computational
  Complexity 10(1):28–40, 2001.
* K. Seto and S. Tamaki, *A satisfiability algorithm and average-case hardness for formulas over
  the full binary basis*, Computational Complexity 22(2):245–274, 2013.
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [V. M. Khrapchenko, *Complexity of the realization of a linear function in the class of
  Π-circuits*][Khrapchenko1971]
* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Finset

variable {n : ℕ}

/-! ### Section 1: Computable Pratt `B₂ → De Morgan` compiler and `L ^ (log₃ 10)` bound -/

/-! #### Pratt `log₃ 10` convexity arithmetic -/

private theorem rpow_add_le_endpoints {α a b y z : ℝ} (hα : 1 ≤ α) (ha : 0 ≤ a)
    (hay : a ≤ y) (hyb : y ≤ b) (hsum : y + z = a + b) :
    y ^ α + z ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le (hay.trans hyb) with rfl | hab
  · have hya : y = a := le_antisymm hyb hay
    rw [hya, show z = a by linarith only [hsum, hya]]
  · have hd : 0 < b - a := sub_pos.mpr hab
    set t := (b - y) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyb) hd.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hd).mpr (sub_le_sub_left hay b))
    have htba : t * b - t * a = b - y := (mul_sub t b a).symm.trans (div_mul_cancel₀ _ hd.ne')
    have hy := (convexOn_rpow hα).2 ha (ha.trans hab.le) ht0 ht1 (add_sub_cancel t 1)
    have hz := (convexOn_rpow hα).2 ha (ha.trans hab.le) ht1 ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, sub_mul, one_mul] at hy hz
    rw [show t * a + (b - t * b) = y by rw [sub_eq_iff_eq_add'.mp htba]; ring] at hy
    rw [show a - t * a + t * b = z by
      rw [eq_sub_of_add_eq' hsum, sub_eq_iff_eq_add'.mp htba]; ring] at hz
    exact (add_le_add hy hz).trans_eq (by ring)

private theorem logb_three_ten_gt_two : (2 : ℝ) < Real.logb 3 10 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

private theorem logb_three_ten_nonneg : 0 ≤ Real.logb 3 10 :=
  zero_le_two.trans logb_three_ten_gt_two.le

private theorem rpow_div_twentyOne_pow {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((44 : ℝ) / 21)) ^ (21 : ℕ) = x ^ (44 : ℕ) := by
  rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx, ← Real.rpow_natCast]
  norm_num

private theorem fortyFour_div_twentyOne_le_logb_three_ten :
    (44 : ℝ) / 21 ≤ Real.logb 3 10 :=
  (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).mpr <|
    le_of_pow_le_pow_left₀ (by norm_num : (21 : ℕ) ≠ 0) (by norm_num) <| by
      rw [rpow_div_twentyOne_pow (by norm_num)]
      norm_num

private theorem rpow_logb_mul_le {L : ℝ} (hL : 0 ≤ L) (c u : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hu0 : 0 ≤ u) (hpow : c ^ (44 : ℕ) ≤ u ^ (21 : ℕ)) :
    (c * L) ^ Real.logb 3 10 ≤ u * L ^ Real.logb 3 10 := by
  rw [Real.mul_rpow hc0.le hL]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL _)
  exact (Real.rpow_le_rpow_of_exponent_ge hc0 hc1 fortyFour_div_twentyOne_le_logb_three_ten).trans
    (le_of_pow_le_pow_left₀ (by norm_num : (21 : ℕ) ≠ 0) hu0
      ((rpow_div_twentyOne_pow hc0.le).trans_le hpow))

private theorem rpow_logb_mul_five_thirteen {L : ℝ} (hL : 0 ≤ L) :
    (5 / 13 * L) ^ Real.logb 3 10 ≤ 5 / 37 * L ^ Real.logb 3 10 :=
  rpow_logb_mul_le hL (5 / 13) (5 / 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem pratt_shannon_bound {L x : ℝ} (hL : 0 < L) (hx1 : 5 * L ≤ 13 * x)
    (hx2 : 13 * x ≤ 8 * L) :
    2 * x ^ Real.logb 3 10 + 2 * (L - x) ^ Real.logb 3 10 ≤ L ^ Real.logb 3 10 := by
  have hadd := rpow_add_le_endpoints (α := Real.logb 3 10) (a := 5 / 13 * L) (b := 8 / 13 * L)
    (y := x) (z := L - x) (one_le_two.trans logb_three_ten_gt_two.le)
    (mul_nonneg (by norm_num) hL.le) (by linarith only [hx1]) (by linarith only [hx2]) (by ring)
  have hsum := add_le_add (rpow_logb_mul_five_thirteen hL.le)
    (rpow_logb_mul_le hL.le (8 / 13) (4 / 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  exact ((mul_add 2 _ _).symm.trans_le
    (mul_le_mul_of_nonneg_left (hadd.trans hsum) (by norm_num))).trans <|
    (by ring : _ = 406 / 407 * L ^ Real.logb 3 10).trans_le <|
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hL.le _)).trans_eq (one_mul _)

private theorem pratt_gadget_bound {L a b c : ℝ} (hL : 0 < L) (habc : a + b + c = L)
    (hba : b ≤ a) (hca : c ≤ a) (ha : 13 * a ≤ 5 * L) :
    2 * a ^ Real.logb 3 10 + 4 * b ^ Real.logb 3 10 + 4 * c ^ Real.logb 3 10 ≤
      L ^ Real.logb 3 10 := by
  set α := Real.logb 3 10
  have hα1 : 1 ≤ α := one_le_two.trans logb_three_ten_gt_two.le
  have hbc := rpow_add_le_endpoints (α := α) (a := L - 2 * a) (b := a) (y := b) (z := c)
    hα1 (by linarith only [ha, hL]) (by linarith only [habc, hca]) hba (by rw [← habc]; ring)
  set u := (39 * a - 13 * L) / (2 * L)
  have hu0 : 0 ≤ u := div_nonneg (by linarith only [habc, hba, hca]) (mul_pos two_pos hL).le
  have hu1 : 0 ≤ 1 - u :=
    sub_nonneg.mpr ((div_le_one (mul_pos two_pos hL)).mpr (by linarith only [ha]))
  have huL : u * L = (39 * a - 13 * L) / 2 :=
    (div_mul_eq_mul_div ..).trans (mul_div_mul_right _ 2 hL.ne')
  have h13 : (1 / 3 * L) ^ α = 1 / 10 * L ^ α := by
    rw [Real.mul_rpow (by norm_num) hL.le, one_div, Real.inv_rpow (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), one_div]
  have hcv {d ub : ℝ} (x : ℝ) (hd : 0 ≤ d)
      (hx : 1 / 3 * L + (d - 1 / 3) * ((39 * a - 13 * L) / 2) = x)
      (hub : (d * L) ^ α ≤ ub * L ^ α) :
      x ^ α ≤ (1 - u) * (1 / 10 * L ^ α) + u * (ub * L ^ α) := by
    have h := (convexOn_rpow hα1).2 (mul_nonneg (by norm_num) hL.le : (0 : ℝ) ≤ 1 / 3 * L)
      (mul_nonneg hd hL.le : (0 : ℝ) ≤ d * L) hu1 hu0 (sub_add_cancel 1 u)
    dsimp only at h
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      show (1 - u) * (1 / 3 * L) + u * (d * L) = 1 / 3 * L + (d - 1 / 3) * (u * L) by ring,
      huL, hx, h13] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hub hu0))
  have h5' := hcv a (by norm_num) (by ring) (rpow_logb_mul_five_thirteen hL.le)
  have h3' := hcv (L - 2 * a) (by norm_num) (by ring)
    (rpow_logb_mul_le hL.le (3 / 13) (3 / 64) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
  exact ((by ring : 2 * a ^ α + 4 * b ^ α + 4 * c ^ α = 2 * a ^ α + 4 * (b ^ α + c ^ α)).trans_le
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hbc (by norm_num))).trans_eq
      (by ring : _ = 6 * a ^ α + 4 * (L - 2 * a) ^ α))).trans <|
    ((add_le_add (mul_le_mul_of_nonneg_left h5' (by norm_num : (0 : ℝ) ≤ 6))
      (mul_le_mul_of_nonneg_left h3' (by norm_num : (0 : ℝ) ≤ 4))).trans_eq
      (by ring : _ = L ^ α - 1 / 592 * (u * L ^ α))).trans <|
      sub_le_self _ (mul_nonneg (by norm_num) (mul_nonneg hu0 (Real.rpow_nonneg hL.le α)))

/-! #### Computable Pratt centroid-and-gadget compiler -/

private def dmSplitGadget (op : (Fin 2 → Bool) → Bool) (u v w1 w0 : Formula signature n) :
    Formula signature n :=
  dmMux u
    (dmMux (dmPost v (op ![true, false]) (op ![true, true])) w1 w0)
    (dmMux (dmPost v (op ![false, false]) (op ![false, true])) w1 w0)

private def dmOuterGadget (op : (Fin 2 → Bool) → Bool) (u v w1 w0 : Formula signature n) :
    Formula signature n :=
  dmMux (dmMux u
    (dmPost v (op ![true, false]) (op ![true, true]))
    (dmPost v (op ![false, false]) (op ![false, true]))) w1 w0

private def prattGadget (sp : CentroidSplit n) (u v w1 w0 : Formula signature n) :
    Formula signature n :=
  let a := sp.left.leafSize
  let b := sp.right.leafSize
  let c := framesLeafSize sp.frames
  if b ≤ a ∧ c ≤ a then dmSplitGadget sp.op u v w1 w0
  else if a ≤ b ∧ c ≤ b then dmSplitGadget (fun s => sp.op ![s 1, s 0]) v u w1 w0
  else dmOuterGadget sp.op u v w1 w0

private def prattShannonStep (sp : CentroidSplit n) : B2Core n × List (B2Frame n) :=
  let a := sp.left.leafSize
  let b := sp.right.leafSize
  let c := framesLeafSize sp.frames
  if b ≤ a ∧ c ≤ a then (sp.left, ⟨false, sp.op, sp.right⟩ :: sp.frames)
  else if a ≤ b ∧ c ≤ b then (sp.right, ⟨true, sp.op, sp.left⟩ :: sp.frames)
  else (.node sp.op sp.left sp.right, sp.frames)

private theorem prattShannonStep_spec {L : ℕ} (sp : CentroidSplit n) (hL2 : 2 ≤ L)
    (hsum : framesLeafSize sp.frames + sp.left.leafSize + sp.right.leafSize = L)
    (h2a : 2 * sp.left.leafSize ≤ L) (h2b : 2 * sp.right.leafSize ≤ L)
    (h2ab : L < 2 * (sp.left.leafSize + sp.right.leafSize))
    (hsh : 5 * L ≤ 13 * sp.left.leafSize ∨ 5 * L ≤ 13 * sp.right.leafSize ∨
      5 * L ≤ 13 * framesLeafSize sp.frames) :
    let st := prattShannonStep sp
    framesLeafSize st.2 = L - st.1.leafSize ∧ st.1.leafSize < L ∧ framesLeafSize st.2 < L ∧
    5 * L ≤ 13 * st.1.leafSize ∧ 13 * st.1.leafSize ≤ 8 * L ∧
    ∀ x, resEval (plugFrames st.2 (.inr st.1)) x =
      resEval (plugFrames sp.frames (.inr (.node sp.op sp.left sp.right))) x := by
  have hpack {sub : B2Core n} {fr : List (B2Frame n)}
      (heq : framesLeafSize fr + sub.leafSize = L) (h5 : 5 * L ≤ 13 * sub.leafSize)
      (h8 : 13 * sub.leafSize ≤ 8 * L)
      (hev : ∀ x, resEval (plugFrames fr (.inr sub)) x =
        resEval (plugFrames sp.frames (.inr (.node sp.op sp.left sp.right))) x) :=
    And.intro (Nat.eq_sub_of_add_eq heq) <| And.intro (show sub.leafSize < L by omega) <|
      And.intro (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right sub.one_le_leafSize) heq.le) <|
      And.intro h5 (And.intro h8 hev)
  have h13 {k : ℕ} (hk : 2 * k ≤ L) : 13 * k ≤ 8 * L := by omega
  dsimp only [prattShannonStep]
  split_ifs with hA hB
  · exact hpack ((add_rotate _ _ _).trans hsum)
      (hsh.elim id (·.elim (·.trans (Nat.mul_le_mul_left 13 hA.1))
        (·.trans (Nat.mul_le_mul_left 13 hA.2))))
      (h13 h2a) fun x => resEval_plugFrames_congr sp.frames
        (by simp only [Bool.false_eq_true, ↓reduceIte, resEval_mkB2Node]; rfl)
  · exact hpack ((congrArg (· + _) (Nat.add_comm _ _)).trans hsum)
      (hsh.elim (·.trans (Nat.mul_le_mul_left 13 hB.1))
        (·.elim id (·.trans (Nat.mul_le_mul_left 13 hB.2))))
      (h13 h2b) fun x => resEval_plugFrames_congr sp.frames
        (by simp only [↓reduceIte, resEval_mkB2Node]; rfl)
  · have ⟨hac, hbc⟩ : sp.left.leafSize ≤ framesLeafSize sp.frames ∧
        sp.right.leafSize ≤ framesLeafSize sp.frames := by omega
    have h5c : 5 * L ≤ 13 * framesLeafSize sp.frames := hsh.elim
      (·.trans (Nat.mul_le_mul_left 13 hac)) (·.elim (·.trans (Nat.mul_le_mul_left 13 hbc)) id)
    clear hsh hA hB
    exact hpack ((Nat.add_assoc _ _ _).symm.trans hsum)
      (by simp only [B2Core.leafSize]; omega) (by simp only [B2Core.leafSize]; omega) fun _ => rfl

private def prattCoreAux : Bool ⊕ B2Core n → Formula signature n
  | .inl val => Formula.const val
  | .inr (.leaf i neg) => if neg then (Formula.input i).not else Formula.input i
  | .inr (.node op l r) =>
    let cur : B2Core n := .node op l r
    let L := cur.leafSize
    have hL2 : 2 ≤ L := Nat.add_le_add l.one_le_leafSize r.one_le_leafSize
    have hsp := findCentroid_spec hL2 [] cur (by omega)
    let sp := findCentroid L [] cur
    let a := sp.left.leafSize
    let b := sp.right.leafSize
    let c := framesLeafSize sp.frames
    have hsum : c + a + b = L := by simpa only [framesLeafSize, zero_add] using hsp.1
    have h2a : 2 * a ≤ L := hsp.2.1
    have h2b : 2 * b ≤ L := hsp.2.2.1
    have h2ab : L < 2 * (a + b) := hsp.2.2.2.1
    have ha_lt : resLeafSize (.inr sp.left) < resLeafSize (.inr cur) := by
      simp only [resLeafSize_inr]; omega
    have hb_lt : resLeafSize (.inr sp.right) < resLeafSize (.inr cur) := by
      simp only [resLeafSize_inr]; omega
    have hfc : c < L := by omega
    have hplug_lt : ∀ (fr : List (B2Frame n)) (k : Bool), framesLeafSize fr < L →
        resLeafSize (plugFrames fr (.inl k)) < resLeafSize (.inr cur) := fun fr k hlt =>
      (resLeafSize_plugFrames_inl_le fr k).trans_lt (by simpa only [resLeafSize_inr] using hlt)
    if hsh : 5 * L ≤ 13 * a ∨ 5 * L ≤ 13 * b ∨ 5 * L ≤ 13 * c then
      have hst := prattShannonStep_spec sp hL2 hsum h2a h2b h2ab hsh
      have hst_lt : resLeafSize (.inr (prattShannonStep sp).1) < resLeafSize (.inr cur) := hst.2.1
      have h1 := hplug_lt (prattShannonStep sp).2 true hst.2.2.1
      have h0 := hplug_lt (prattShannonStep sp).2 false hst.2.2.1
      dmMux (prattCoreAux (.inr (prattShannonStep sp).1))
        (prattCoreAux (plugFrames (prattShannonStep sp).2 (.inl true)))
        (prattCoreAux (plugFrames (prattShannonStep sp).2 (.inl false)))
    else
      have h1 := hplug_lt sp.frames true hfc
      have h0 := hplug_lt sp.frames false hfc
      prattGadget sp (prattCoreAux (.inr sp.left)) (prattCoreAux (.inr sp.right))
        (prattCoreAux (plugFrames sp.frames (.inl true)))
        (prattCoreAux (plugFrames sp.frames (.inl false)))
termination_by res => resLeafSize res
decreasing_by
  all_goals first | exact h1 | exact h0 | exact ha_lt | exact hb_lt | exact hst_lt

private theorem dmMux_leafSize_rpow_le {L s : ℕ} {sel t f : Formula signature n}
    (hLpos : 0 < (L : ℝ)) (hs1 : 5 * L ≤ 13 * s) (hs2 : 13 * s ≤ 8 * L)
    (hsel : (sel.leafSize : ℝ) ≤ (s : ℝ) ^ Real.logb 3 10)
    (ht : (t.leafSize : ℝ) ≤ ((L - s : ℕ) : ℝ) ^ Real.logb 3 10)
    (hf : (f.leafSize : ℝ) ≤ ((L - s : ℕ) : ℝ) ^ Real.logb 3 10) :
    ((dmMux sel t f).leafSize : ℝ) ≤ (L : ℝ) ^ Real.logb 3 10 := by
  rw [Nat.cast_sub (by omega : s ≤ L)] at ht hf
  have hbd := pratt_shannon_bound hLpos (x := (s : ℝ))
    (by exact_mod_cast hs1) (by exact_mod_cast hs2)
  rw [leafSize_dmMux]
  push_cast
  linarith only [hbd, hsel, ht, hf]

private theorem eval_dmSplitGadget {u v w1 w0 : Formula signature n}
    {op : (Fin 2 → Bool) → Bool} {x : BitString n} {a b r1 r0 : Bool}
    (hu : u.eval interpretation x = a) (hv : v.eval interpretation x = b)
    (h1 : w1.eval interpretation x = r1) (h0 : w0.eval interpretation x = r0) :
    (dmSplitGadget op u v w1 w0).eval interpretation x = if op ![a, b] then r1 else r0 := by
  simp only [dmSplitGadget, eval_dmMux, eval_dmPost, hu, hv, h1, h0]
  cases a <;> cases b <;> rfl

private theorem eval_dmOuterGadget {u v w1 w0 : Formula signature n}
    {op : (Fin 2 → Bool) → Bool} {x : BitString n} {a b r1 r0 : Bool}
    (hu : u.eval interpretation x = a) (hv : v.eval interpretation x = b)
    (h1 : w1.eval interpretation x = r1) (h0 : w0.eval interpretation x = r0) :
    (dmOuterGadget op u v w1 w0).eval interpretation x = if op ![a, b] then r1 else r0 := by
  simp only [dmOuterGadget, eval_dmMux, eval_dmPost, hu, hv, h1, h0]
  cases a <;> cases b <;> rfl

private theorem leafSize_dmSplitGadget_le (op : (Fin 2 → Bool) → Bool)
    (u v w1 w0 : Formula signature n) :
    (dmSplitGadget op u v w1 w0).leafSize ≤
      u.leafSize + u.leafSize + 4 * v.leafSize + 2 * w1.leafSize + 2 * w0.leafSize := by
  have := leafSize_dmPost_le v (op ![true, false]) (op ![true, true])
  have := leafSize_dmPost_le v (op ![false, false]) (op ![false, true])
  simp only [dmSplitGadget, leafSize_dmMux]; omega

private theorem leafSize_dmOuterGadget_le (op : (Fin 2 → Bool) → Bool)
    (u v w1 w0 : Formula signature n) :
    (dmOuterGadget op u v w1 w0).leafSize ≤
      w1.leafSize + w0.leafSize + 4 * u.leafSize + 2 * v.leafSize + 2 * v.leafSize := by
  have := leafSize_dmPost_le v (op ![true, false]) (op ![true, true])
  have := leafSize_dmPost_le v (op ![false, false]) (op ![false, true])
  simp only [dmOuterGadget, leafSize_dmMux]; omega

private theorem pratt_gadget_rpow_le {L a b c m sa1 sa2 sb sc1 sc2 : ℕ}
    (hLpos : 0 < (L : ℝ)) (hsum : a + b + c = L) (hba : b ≤ a) (hca : c ≤ a)
    (ha5 : 13 * a ≤ 5 * L) (hm : m ≤ sa1 + sa2 + 4 * sb + 2 * sc1 + 2 * sc2)
    (ha1 : (sa1 : ℝ) ≤ (a : ℝ) ^ Real.logb 3 10) (ha2 : (sa2 : ℝ) ≤ (a : ℝ) ^ Real.logb 3 10)
    (hb : (sb : ℝ) ≤ (b : ℝ) ^ Real.logb 3 10)
    (hc1 : (sc1 : ℝ) ≤ (c : ℝ) ^ Real.logb 3 10) (hc2 : (sc2 : ℝ) ≤ (c : ℝ) ^ Real.logb 3 10) :
    (m : ℝ) ≤ (L : ℝ) ^ Real.logb 3 10 := by
  have hbd := pratt_gadget_bound hLpos (by exact_mod_cast hsum)
    (Nat.cast_le.mpr hba) (Nat.cast_le.mpr hca) (by exact_mod_cast ha5)
  have hmR : (m : ℝ) ≤ sa1 + sa2 + 4 * sb + 2 * sc1 + 2 * sc2 := by exact_mod_cast hm
  linarith only [hmR, hbd, ha1, ha2, hb, hc1, hc2]

private theorem prattCoreAux_spec (res : Bool ⊕ B2Core n) :
    (∀ x : BitString n, (prattCoreAux res).eval interpretation x = resEval res x) ∧
    ((prattCoreAux res).leafSize : ℝ) ≤ (resLeafSize res : ℝ) ^ Real.logb 3 10 := by
  induction hm : resLeafSize res using Nat.strong_induction_on generalizing res with
  | ind m ih =>
    subst hm
    rcases res with val | ⟨i, neg⟩ | ⟨op, l, r⟩
    · rw [prattCoreAux]
      exact ⟨fun _ => rfl, by
        rw [leafSize_const, Nat.cast_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
    · rw [prattCoreAux]
      exact ⟨fun x => by cases neg <;> simp [resEval, B2Core.eval],
        by cases neg <;> simp [B2Core.leafSize]⟩
    · set cur : B2Core n := .node op l r
      set L := cur.leafSize
      simp only [resEval_inr, resLeafSize_inr]
      rw [prattCoreAux]
      dsimp only
      have hL2 : 2 ≤ L := Nat.add_le_add l.one_le_leafSize r.one_le_leafSize
      have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hL2
      set sp := findCentroid L [] cur
      obtain ⟨hsum, h2a, h2b, h2ab, hpev⟩ := findCentroid_spec hL2 [] cur (by omega)
      simp only [framesLeafSize, zero_add] at hsum
      set a := sp.left.leafSize
      set b := sp.right.leafSize
      set c := framesLeafSize sp.frames
      let hplug (fr : List (B2Frame n)) (k : Bool) (hlt : framesLeafSize fr < L) :=
        let hle := resLeafSize_plugFrames_inl_le fr k
        let h := ih _ (hle.trans_lt hlt) _ rfl
        And.intro h.1 (h.2.trans
          (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) logb_three_ten_nonneg))
      by_cases hsh : 5 * L ≤ 13 * a ∨ 5 * L ≤ 13 * b ∨ 5 * L ≤ 13 * c
      · rw [dite_eq_left hsh]
        obtain ⟨hs, ht1, ht2, h5, h8, hev⟩ := prattShannonStep_spec sp hL2 hsum h2a h2b h2ab hsh
        obtain ⟨hu, hlu⟩ := ih _ ht1 (.inr (prattShannonStep sp).1) rfl
        obtain ⟨h1, hl1⟩ := hplug (prattShannonStep sp).2 true ht2
        obtain ⟨h0, hl0⟩ := hplug (prattShannonStep sp).2 false ht2
        exact ⟨fun x => by
            rw [eval_dmMux, hu, h1, h0]
            exact (resEval_plugFrames_eq_ite _ _ x).symm.trans ((hev x).trans (hpev x)),
          dmMux_leafSize_rpow_le hLpos h5 h8 hlu (hs ▸ hl1) (hs ▸ hl0)⟩
      · rw [dite_eq_right hsh]
        simp only [not_or, not_le] at hsh
        obtain ⟨hu, hlu⟩ := ih _ (show a < L by omega) (.inr sp.left) rfl
        obtain ⟨hv, hlv⟩ := ih _ (show b < L by omega) (.inr sp.right) rfl
        obtain ⟨h1, hl1⟩ := hplug sp.frames true (by omega)
        obtain ⟨h0, hl0⟩ := hplug sp.frames false (by omega)
        have hite x := (resEval_plugFrames_eq_ite sp.frames _ x).symm.trans (hpev x)
        dsimp only [prattGadget]
        split_ifs with hA hB
        · exact ⟨fun x => (eval_dmSplitGadget (hu x) (hv x) (h1 x) (h0 x)).trans (hite x),
            pratt_gadget_rpow_le hLpos ((add_rotate _ _ _).symm.trans hsum) hA.1 hA.2 hsh.1.le
              (leafSize_dmSplitGadget_le sp.op ..) hlu hlu hlv hl1 hl0⟩
        · exact ⟨fun x => (eval_dmSplitGadget (hv x) (hu x) (h1 x) (h0 x)).trans (hite x),
            pratt_gadget_rpow_le hLpos (Nat.add_comm b a ▸ (add_rotate _ _ _).symm.trans hsum)
              hB.1 hB.2 hsh.2.1.le (leafSize_dmSplitGadget_le _ ..) hlv hlv hlu hl1 hl0⟩
        · have ⟨hac, hbc⟩ : a ≤ c ∧ b ≤ c := by omega
          exact ⟨fun x => (eval_dmOuterGadget (hu x) (hv x) (h1 x) (h0 x)).trans (hite x),
            pratt_gadget_rpow_le hLpos hsum hac hbc hsh.2.2.le
              (leafSize_dmOuterGadget_le sp.op ..) hl1 hl0 hlu hlv hlv⟩

/-- Computable centroid-and-gadget compiler (after Pratt, 1975) translating any full binary basis
`B₂` formula into an equivalent De Morgan formula of leaf size at most
`F.leafSize ^ (Real.logb 3 10)`. -/
def prattB2ToDeMorgan (F : Formula (fullSignature 2 Bool) n) : Formula signature n :=
  prattCoreAux (toB2Core F)

/-- `prattB2ToDeMorgan F` computes the exact same Boolean function as `F`. -/
theorem eval_prattB2ToDeMorgan (F : Formula (fullSignature 2 Bool) n) (x : BitString n) :
    (prattB2ToDeMorgan F).eval interpretation x = F.eval fullInterpretation x :=
  ((prattCoreAux_spec (toB2Core F)).1 x).trans (eval_toB2Core F x)

/-- A leaf-free `B₂` formula compiles to a leaf-free De Morgan constant formula. -/
theorem leafSize_prattB2ToDeMorgan_eq_zero {F : Formula (fullSignature 2 Bool) n}
    (hF : F.leafSize = 0) : (prattB2ToDeMorgan F).leafSize = 0 := by
  have hle := hF ▸ resLeafSize_toB2Core_le F
  rcases h : toB2Core F with c | t
  · simp [prattB2ToDeMorgan, h, prattCoreAux]
  · exact absurd (t.one_le_leafSize.trans (h ▸ hle)) (by decide)

/-- Constant-`1` leaf-size bound (after Pratt, 1975): compiling `F` via `prattB2ToDeMorgan` produces
a De Morgan formula of leaf size at most `(F.leafSize : ℝ) ^ Real.logb 3 10`. -/
theorem leafSize_prattB2ToDeMorgan_le_rpow (F : Formula (fullSignature 2 Bool) n) :
    ((prattB2ToDeMorgan F).leafSize : ℝ) ≤ (F.leafSize : ℝ) ^ Real.logb 3 10 :=
  (prattCoreAux_spec (toB2Core F)).2.trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (resLeafSize_toB2Core_le F))
      logb_three_ten_nonneg)

/-- Pure-integer `3 ^ k ↦ 10 ^ k` corollary of `leafSize_prattB2ToDeMorgan_le_rpow`. -/
theorem leafSize_prattB2ToDeMorgan_le_pow_ten {k : ℕ} {F : Formula (fullSignature 2 Bool) n}
    (hF : F.leafSize ≤ 3 ^ k) : (prattB2ToDeMorgan F).leafSize ≤ 10 ^ k := by
  exact_mod_cast (leafSize_prattB2ToDeMorgan_le_rpow F).trans <|
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hF : (F.leafSize : ℝ) ≤ (3 : ℝ) ^ k)
      logb_three_ten_nonneg).trans_eq <|
      Real.pow_rpow_logb (by norm_num) (by norm_num) (by norm_num) k

/-- Basis-simulation leaf-size bound (after Pratt, 1975): every Boolean function satisfies
`(formulaSize f : ℝ) ≤ (b2FormulaSize f : ℝ) ^ Real.logb 3 10`. -/
theorem formulaSize_le_b2FormulaSize_rpow_logb_three_ten (f : BooleanFunction n) :
    (formulaSize f : ℝ) ≤ (b2FormulaSize f : ℝ) ^ Real.logb 3 10 := by
  obtain ⟨F, hF, hL⟩ := exists_computes_b2_leafSize_eq f
  exact hL ▸ (Nat.cast_le.mpr <| formulaSize_le fun x =>
    (eval_prattB2ToDeMorgan F x).trans (hF x)).trans (leafSize_prattB2ToDeMorgan_le_rpow F)

/-- Sharpness at `L = 3`: `parity 3` attains the constant-`1` `L ^ (log₃ 10)` bound with exact
equality (`10 = 3 ^ Real.logb 3 10`). -/
theorem formulaSize_parity_three_eq_b2FormulaSize_rpow :
    (formulaSize (parity 3) : ℝ) = (b2FormulaSize (parity 3) : ℝ) ^ Real.logb 3 10 := by
  rw [Cslib.Communication.formulaSize_parity_three, b2FormulaSize_parity, Nat.cast_ofNat,
    Nat.cast_ofNat, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-! ### Section 2: Binary (`B₂`) Chockler–Zwick unate dichotomy and exact `Γ_{B₂} = 1` shrinkage -/

private theorem forall_fin2_bool (P : (Fin 2 → Bool) → Prop) :
    (∀ x : Fin 2 → Bool, P x) ↔ ∀ a b : Bool, P ![a, b] :=
  ⟨fun h a b => h ![a, b], fun h x =>
    (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl : x = ![x 0, x 1]) ▸ h (x 0) (x 1)⟩

private theorem isUnate_fin2_iff (f : (Fin 2 → Bool) → Bool) :
    IsUnate f ↔
      ((f ![false, false] ≤ f ![true, false] ∧ f ![false, true] ≤ f ![true, true]) ∨
       (f ![true, false] ≤ f ![false, false] ∧ f ![true, true] ≤ f ![false, true])) ∧
      ((f ![false, false] ≤ f ![false, true] ∧ f ![true, false] ≤ f ![true, true]) ∨
       (f ![false, true] ≤ f ![false, false] ∧ f ![true, true] ≤ f ![true, false])) := by
  have hu0 (a b c : Bool) : Function.update ![a, b] 0 c = ![c, b] :=
    funext fun | ⟨0, _⟩ => by simp | ⟨1, _⟩ => by simp
  have hu1 (a b c : Bool) : Function.update ![a, b] 1 c = ![a, c] :=
    funext fun | ⟨0, _⟩ => by simp | ⟨1, _⟩ => by simp
  simp only [IsUnate, IsUnateIn, Fin.forall_fin_two, forall_fin2_bool, hu0, hu1,
    Bool.forall_bool, and_self]

/-- Exact 14-vs-2 classification of `B₂`: a binary operation is unate (`BitString.IsUnate`) iff it
is neither `XOR` nor `XNOR`. -/
theorem isUnate_fin2_iff_not_xor_xnor (f : (Fin 2 → Bool) → Bool) :
    IsUnate f ↔ (f ≠ fun v => v 0 ^^ v 1) ∧ (f ≠ fun v => !(v 0 ^^ v 1)) := by
  simp only [isUnate_fin2_iff, ne_eq, funext_iff, forall_fin2_bool, Bool.forall_bool]
  generalize f ![false, false] = a, f ![false, true] = b,
    f ![true, false] = c, f ![true, true] = d
  revert a b c d
  decide

/-- Exactly `14` of the `16` binary Boolean operations in `B₂` are unate (`BitString.IsUnate`). -/
theorem card_isUnate_fin2 [DecidablePred (IsUnate (ι := Fin 2))] :
    (Finset.univ.filter fun f : (Fin 2 → Bool) → Bool => IsUnate f).card = 14 := by
  have heq : (Finset.univ.filter fun f : (Fin 2 → Bool) → Bool => IsUnate f) =
      ({fun v => v 0 ^^ v 1, fun v => !(v 0 ^^ v 1)} : Finset ((Fin 2 → Bool) → Bool))ᶜ := by
    ext f
    simp [isUnate_fin2_iff_not_xor_xnor]
  rw [heq, Finset.card_compl,
    Finset.card_pair (fun h => Bool.false_ne_true (congrFun h ![false, false]))]
  simp

/-- Predicate asserting that every binary gate in a `B₂` formula uses a unate operation. -/
@[expose] def AllUnateB2 : Formula (fullSignature 2 Bool) n → Prop
  | .input _ => True
  | .gate (.con _) _ => True
  | .gate (.fn op) args =>
    IsUnate op ∧ AllUnateB2 (args ⟨0, Nat.zero_lt_two⟩) ∧
      AllUnateB2 (args ⟨1, Nat.one_lt_two⟩)

private def unateGateToDeMorgan (op : (Fin 2 → Bool) → Bool)
    (A B : Formula signature n) : Formula signature n :=
  cond (depOnly0 op) (dmPost A (op ![false, false]) (op ![true, false])) <|
    cond (depOnly1 op) (dmPost B (op ![false, false]) (op ![false, true])) <|
      let maj := (op ![false, false] && op ![false, true]) ||
        (op ![true, false] && op ![true, true])
      let A' := dmPost A (op ![false, false] ^^ maj || op ![false, true] ^^ maj)
                         (op ![true, false] ^^ maj || op ![true, true] ^^ maj)
      let B' := dmPost B (op ![false, false] ^^ maj || op ![true, false] ^^ maj)
                         (op ![false, true] ^^ maj || op ![true, true] ^^ maj)
      dmPost (A'.and B') maj (!maj)

private theorem eval_unateGateToDeMorgan {op : (Fin 2 → Bool) → Bool} (hop : IsUnate op)
    (A B : Formula signature n) (x : BitString n) :
    (unateGateToDeMorgan op A B).eval interpretation x =
      op ![A.eval interpretation x, B.eval interpretation x] := by
  have hc (b : Bool) (F G : Formula signature n) :
      (cond b F G).eval interpretation x =
        cond b (F.eval interpretation x) (G.eval interpretation x) := by cases b <;> rfl
  have hv (u v : Bool) : op ![u, v] =
      cond u (cond v (op ![true, true]) (op ![true, false]))
        (cond v (op ![false, true]) (op ![false, false])) := by cases u <;> cases v <;> rfl
  rw [hv, unateGateToDeMorgan]
  rw [isUnate_fin2_iff] at hop
  simp only [hc, eval_dmPost, eval_and, depOnly0, depOnly1]
  generalize op ![false, false] = a, op ![false, true] = b,
    op ![true, false] = c, op ![true, true] = d,
    A.eval interpretation x = u, B.eval interpretation x = v at hop ⊢
  revert a b c d u v
  decide

private theorem leafSize_unateGateToDeMorgan_le (op : (Fin 2 → Bool) → Bool)
    (A B : Formula signature n) :
    (unateGateToDeMorgan op A B).leafSize ≤ A.leafSize + B.leafSize := by
  dsimp only [unateGateToDeMorgan]
  cases depOnly0 op <;> cases depOnly1 op
  · exact (leafSize_dmPost_le _ _ _).trans <|
      (leafSize_and _ _).trans_le (Nat.add_le_add (leafSize_dmPost_le A _ _)
        (leafSize_dmPost_le B _ _))
  · exact (leafSize_dmPost_le B _ _).trans (Nat.le_add_left _ _)
  all_goals exact (leafSize_dmPost_le A _ _).trans (Nat.le_add_right _ _)

/-- Computable zero-leaf-blowup compiler translating unate `B₂` formulas into De Morgan formulas. -/
def unateB2ToDeMorgan : Formula (fullSignature 2 Bool) n → Formula signature n
  | .input i => .input i
  | .gate (.con c) _ => Formula.const c
  | .gate (.fn op) args =>
    unateGateToDeMorgan op (unateB2ToDeMorgan (args ⟨0, Nat.zero_lt_two⟩))
      (unateB2ToDeMorgan (args ⟨1, Nat.one_lt_two⟩))

/-- `unateB2ToDeMorgan` preserves evaluation on every all-unate `B₂` formula. -/
theorem eval_unateB2ToDeMorgan {F : Formula (fullSignature 2 Bool) n} (hF : AllUnateB2 F)
    (x : BitString n) :
    (unateB2ToDeMorgan F).eval interpretation x = F.eval fullInterpretation x := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    rcases op with op | _
    · rw [unateB2ToDeMorgan, eval_unateGateToDeMorgan hF.1, ih _ hF.2.1, ih _ hF.2.2]
      exact congrArg op (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
    · rfl

/-- `unateB2ToDeMorgan` never increases leaf size. -/
theorem leafSize_unateB2ToDeMorgan_le (F : Formula (fullSignature 2 Bool) n) :
    (unateB2ToDeMorgan F).leafSize ≤ F.leafSize := by
  induction F with
  | input _ => exact le_rfl
  | gate op args ih =>
    rcases op with op | _
    · rw [unateB2ToDeMorgan, leafSize_b2Fn_gate]
      exact (leafSize_unateGateToDeMorgan_le op _ _).trans (Nat.add_le_add (ih _) (ih _))
    · simp [unateB2ToDeMorgan]

/-- Every Boolean function computed by an all-unate `B₂` formula `F` has De Morgan formula size at
most `F.leafSize`. -/
theorem formulaSize_le_leafSize_of_allUnateB2 {f : BooleanFunction n}
    {F : Formula (fullSignature 2 Bool) n} (hcomp : F.Computes fullInterpretation f)
    (hunate : AllUnateB2 F) : formulaSize f ≤ F.leafSize :=
  (formulaSize_le fun x => (eval_unateB2ToDeMorgan hunate x).trans (hcomp x)).trans
    (leafSize_unateB2ToDeMorgan_le F)

/-- Restrict a `B₂` formula by replacing each fixed coordinate of `ρ` with a constant gate. -/
@[expose] def b2Restrict (ρ : PartialAssignment (Fin n))
    (F : Formula (fullSignature 2 Bool) n) : Formula (fullSignature 2 Bool) n :=
  F.bind fun i => (ρ i).elim (.input i) fun b =>
    Formula.gate (σ := fullSignature 2 Bool) (FullOp.con b) Fin.elim0

/-- `b2Restrict ρ F` evaluates to `F` composed with `ρ.fill`. -/
theorem eval_b2Restrict (ρ : PartialAssignment (Fin n)) (F : Formula (fullSignature 2 Bool) n)
    (x : BitString n) :
    (b2Restrict ρ F).eval fullInterpretation x = F.eval fullInterpretation (ρ.fill x) := by
  rw [b2Restrict, Formula.eval_bind]
  congr 1 with i
  cases h : ρ i <;> rw [PartialAssignment.fill, h] <;> rfl

/-- `b2Restrict ρ F` keeps exactly the leaves of `F` reading free coordinates of `ρ`. -/
theorem leafSize_b2Restrict (ρ : PartialAssignment (Fin n)) (F : Formula (fullSignature 2 Bool) n) :
    (b2Restrict ρ F).leafSize = F.leafSizeIn ρ.free := by
  induction F with
  | input i =>
    cases h : ρ i with
    | none => simp [b2Restrict, h, Formula.leafSizeIn]
    | some b => simp [b2Restrict, h, Formula.leafSizeIn, Formula.leafSize_gate, fullSignature]
  | gate op args ih =>
    simp only [b2Restrict, Formula.gate_bind, Formula.leafSize_gate, Formula.leafSizeIn_gate]
    exact Finset.sum_congr rfl fun j _ => ih j

private theorem one_le_leafSizeIn_singleton_of_flip {f : BooleanFunction n}
    {F : Formula (fullSignature 2 Bool) n} (hF : F.Computes fullInterpretation f)
    {i : Fin n} (x : BitString n) (hflip : f (Function.update x i (!x i)) = !f x) :
    1 ≤ F.leafSizeIn {i} := by
  by_contra hlt
  have heq := Formula.dependsOn_eval_of_leafSizeIn_eq_zero (Nat.eq_zero_of_not_pos hlt)
    fullInterpretation (x := x) (y := Function.update x i (!x i)) fun j hj => by
      simp [Function.update_of_ne (by simpa using hj : j ≠ i)]
  exact Bool.self_ne_not (f x) ((hF x).symm.trans (heq.trans ((hF _).trans hflip)))

/-- Exact `B₂` formula size of `parity n` under any partial assignment `ρ`: equals `#ρ.free`. -/
theorem b2FormulaSize_parity_comp_fill (ρ : PartialAssignment (Fin n)) :
    b2FormulaSize (parity n ∘ ρ.fill) = #ρ.free := by
  have hcard_le (S : Finset (Fin n)) (G : Formula (fullSignature 2 Bool) n)
      (h : ∀ i ∈ S, 1 ≤ G.leafSizeIn {i}) : #S ≤ G.leafSizeIn S := by
    simpa [Formula.sum_leafSizeIn_singleton] using Finset.sum_le_sum h
  refine le_antisymm ?_ (le_b2FormulaSize_iff.mpr fun F hF =>
    (hcard_le ρ.free F fun i hi => one_le_leafSizeIn_singleton_of_flip hF (fun _ => false) <| by
      have hnone : ρ i = none := by simpa using hi
      have hfill : ρ.fill (Function.update (fun _ => false) i true) =
          Function.update (ρ.fill fun _ => false) i (!(ρ.fill (fun _ => false) i)) :=
        funext fun j => by
          rcases eq_or_ne j i with rfl | hji <;> simp [PartialAssignment.fill, *]
      simpa only [Function.comp_apply, Bool.not_false, hfill] using
        parity_update_not (ρ.fill fun _ => false) i).trans
      (Formula.leafSizeIn_le_leafSize ρ.free F))
  obtain ⟨F, hF, hL⟩ := exists_computes_b2_leafSize_eq (parity n)
  rw [b2FormulaSize_parity] at hL
  have hcompl := hcard_le ρ.freeᶜ F fun i _ =>
    one_le_leafSizeIn_singleton_of_flip hF (fun _ => false) (parity_update_not _ i)
  have hsplit := Formula.leafSizeIn_add_leafSizeIn_compl ρ.free F
  have hcard := (Fintype.card_fin n) ▸ Finset.card_add_card_compl ρ.free
  exact (b2FormulaSize_le fun x => (eval_b2Restrict ρ F x).trans (hF _)).trans
    (by rw [leafSize_b2Restrict]; omega)

@[local simp] private theorem sum_rpWeight_indicator (p : ℝ) (i : Fin n) :
    (∑ ρ : PartialAssignment (Fin n), if ρ i = none then rpWeight p ρ else 0) = p := by
  have h := rpProb_all_free_eq_pow (n := n) p {i}
  rw [rpProb, Finset.sum_filter, Finset.card_singleton, pow_one] at h
  exact (Finset.sum_congr rfl fun ρ _ => by simp).trans h

private theorem sum_rpWeight_mul_leafSizeIn (p : ℝ) (F : Formula (fullSignature 2 Bool) n) :
    (∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (F.leafSizeIn ρ.free : ℝ)) =
      p * (F.leafSize : ℝ) := by
  induction F with
  | input i => simp [Formula.leafSizeIn]
  | gate op args ih =>
    simp only [Formula.leafSizeIn_gate, Formula.leafSize_gate, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => ih j

/-- Universal `R_p` expected `B₂` leaf-size upper bound (`Γ_{B₂} ≥ 1`). -/
theorem rpExpect_b2FormulaSize_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : BooleanFunction n) :
    (∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (b2FormulaSize (f ∘ ρ.fill) : ℝ)) ≤
      p * (b2FormulaSize f : ℝ) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_b2_leafSize_eq f
  rw [← hL, ← sum_rpWeight_mul_leafSizeIn p F]
  refine Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left ?_ (rpWeight_nonneg hp0 hp1 ρ)
  exact Nat.cast_le.mpr <| (b2FormulaSize_le fun x =>
    (eval_b2Restrict ρ F x).trans (hF (ρ.fill x))).trans_eq (leafSize_b2Restrict ρ F)

/-- Exact `R_p` expected `B₂` leaf-size identity on `parity n`, pinning `Γ_{B₂} = 1`. -/
theorem rpExpect_b2FormulaSize_parity_eq {p : ℝ} :
    (∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * (b2FormulaSize (parity n ∘ ρ.fill) : ℝ)) =
      p * (b2FormulaSize (parity n) : ℝ) := by
  simp_rw [b2FormulaSize_parity_comp_fill, b2FormulaSize_parity]
  have hcard (ρ : PartialAssignment (Fin n)) :
      (#ρ.free : ℝ) = ∑ i : Fin n, (if i ∈ ρ.free then (1 : ℝ) else 0) := by
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_comm]

/-! ### Section 3: Greedy `L < 2n` affine-twig monochromatic subspace and disperser bounds -/

private theorem resLeafSize_step_le {m : ℕ} (step : B2Core n → Bool ⊕ B2Core m)
    (hnode : ∀ op l r, step (.node op l r) = mkB2Node op (step l) (step r))
    (hleaf : ∀ k c, resLeafSize (step (.leaf k c)) ≤ 1) :
    ∀ t : B2Core n, resLeafSize (step t) ≤ t.leafSize
  | .leaf k c => hleaf k c
  | .node op l r => (hnode op l r).symm ▸ (resLeafSize_mkB2Node_le op _ _).trans
      (Nat.add_le_add (resLeafSize_step_le step hnode hleaf l)
        (resLeafSize_step_le step hnode hleaf r))

private theorem exists_twig_of_clean {t : B2Core n} (hc : IsCleanCore t) (hL : 2 ≤ t.leafSize) :
    ∃ (op : (Fin 2 → Bool) → Bool) (i j : Fin n) (a b : Bool),
      depOnly0 op = false ∧ depOnly1 op = false ∧ i ≠ j ∧
      ∀ (m : ℕ) (step : B2Core n → Bool ⊕ B2Core m),
        (∀ op' l r, step (.node op' l r) = mkB2Node op' (step l) (step r)) →
        (∀ k c, resLeafSize (step (.leaf k c)) ≤ 1) →
        resLeafSize (step (.node op (.leaf i a) (.leaf j b))) = 0 →
        resLeafSize (step t) + 2 ≤ t.leafSize := by
  induction t with
  | leaf _ _ => simp only [B2Core.leafSize] at hL; omega
  | node op l r ihl ihr =>
    obtain ⟨h0, h1, hneq, hcl, hcr⟩ := hc
    by_cases hlr : 2 ≤ l.leafSize ∨ 2 ≤ r.leafSize
    · rcases hlr with hsub | hsub <;>
      · obtain ⟨op', i', j', a', b', h0', h1', hne', hdrop⟩ := by
          first | exact ihl hcl hsub | exact ihr hcr hsub
        refine ⟨op', i', j', a', b', h0', h1', hne', fun m step hnode hleaf hzero => ?_⟩
        have := resLeafSize_mkB2Node_le op (step l) (step r)
        have := resLeafSize_step_le step hnode hleaf l
        have := resLeafSize_step_le step hnode hleaf r
        have := hdrop m step hnode hleaf hzero
        rw [hnode]
        simp only [B2Core.leafSize]; omega
    · rcases l with ⟨i, a⟩ | ⟨_, ll, lr⟩
      · rcases r with ⟨j, b⟩ | ⟨_, rl, rr⟩
        · exact ⟨op, i, j, a, b, h0, h1, fun hij => hneq i a b rfl (hij ▸ rfl),
            fun _ _ _ _ hz => by simp only [hz, B2Core.leafSize]; omega⟩
        · exact (hlr (.inr (Nat.add_le_add rl.one_le_leafSize rr.one_le_leafSize))).elim
      · exact (hlr (.inl (Nat.add_le_add ll.one_le_leafSize lr.one_le_leafSize))).elim

private theorem exists_fixing_val_of_unate {op : (Fin 2 → Bool) → Bool}
    (hu : IsUnate op) (h1 : depOnly1 op = false) :
    ∃ v0 : Bool, op ![v0, false] = op ![v0, true] := by
  refine Or.elim (?_ : op ![false, false] = op ![false, true] ∨
      op ![true, false] = op ![true, true]) (⟨false, ·⟩) (⟨true, ·⟩)
  rw [isUnate_fin2_iff] at hu
  dsimp only [depOnly1] at h1
  generalize op ![false, false] = a, op ![false, true] = b,
    op ![true, false] = c, op ![true, true] = d at hu h1 ⊢
  revert a b c d
  decide

private theorem xor_diag_eq_of_not_unate {op : (Fin 2 → Bool) → Bool}
    (hnu : ¬ IsUnate op) (a b : Bool) :
    op ![a, b] = op ![!a, !b] := by
  rw [isUnate_fin2_iff_not_xor_xnor] at hnu
  rcases not_and_or.mp hnu with h | h <;>
  · rw [not_ne_iff.mp h]
    cases a <;> cases b <;> rfl

private def insertAffine {m : ℕ} (i : Fin (m + 1)) (rhs : Bool ⊕ Fin m) (u : BitString m) :
    BitString (m + 1) :=
  Fin.insertNth i (rhs.elim id u) u

private theorem isAffine_insertAffine {m : ℕ} (i : Fin (m + 1)) (rhs : Bool ⊕ Fin m) :
    IsAffine (insertAffine i rhs) := fun _ _ _ => funext <| Fin.succAboveCases i
  (by
    simp only [insertAffine, Pi.add_apply, Fin.insertNth_apply_same]
    rcases rhs with (_ | _) | _ <;> rfl)
  (fun _ => by simp only [insertAffine, Pi.add_apply, Fin.insertNth_apply_succAbove])

private theorem injective_insertAffine {m : ℕ} (i : Fin (m + 1)) (rhs : Bool ⊕ Fin m) :
    Function.Injective (insertAffine i rhs) := fun _ _ h => funext fun j => by
  simpa only [insertAffine, Fin.insertNth_apply_succAbove] using congrFun h (i.succAbove j)

private def substAffineCore {m : ℕ} (i : Fin (m + 1)) (rhs : Bool ⊕ Fin m) :
    B2Core (m + 1) → Bool ⊕ B2Core m
  | .leaf k neg =>
    Fin.succAboveCases i
      (rhs.elim (fun c => .inl (c ^^ neg)) (fun j' => .inr (.leaf j' neg)))
      (fun k' => .inr (.leaf k' neg)) k
  | .node op l r => mkB2Node op (substAffineCore i rhs l) (substAffineCore i rhs r)

private theorem isCleanRes_substAffineCore {m : ℕ} (i : Fin (m + 1)) (rhs : Bool ⊕ Fin m) :
    ∀ t : B2Core (m + 1), IsCleanRes (substAffineCore i rhs t)
  | .leaf k _ => Fin.succAboveCases i
      (by cases rhs <;> simp [substAffineCore, IsCleanRes, IsCleanCore])
      (fun _ => by simp [substAffineCore, IsCleanRes, IsCleanCore]) k
  | .node op l r => isCleanRes_mkB2Node op
      (isCleanRes_substAffineCore i rhs l) (isCleanRes_substAffineCore i rhs r)

private theorem resLeafSize_substAffineCore_leaf_le {m : ℕ} (i : Fin (m + 1)) (rhs : Bool ⊕ Fin m)
    (k : Fin (m + 1)) (neg : Bool) :
    resLeafSize (substAffineCore i rhs (.leaf k neg)) ≤ 1 :=
  Fin.succAboveCases i
    (by cases rhs <;> simp [substAffineCore, B2Core.leafSize])
    (fun _ => by simp [substAffineCore, B2Core.leafSize]) k

@[local simp] private theorem resEval_substAffineCore {m : ℕ} (i : Fin (m + 1))
    (rhs : Bool ⊕ Fin m) (t : B2Core (m + 1)) (u : BitString m) :
    resEval (substAffineCore i rhs t) u = t.eval (insertAffine i rhs u) := by
  induction t with
  | leaf k neg =>
    exact Fin.succAboveCases i
      (by cases rhs <;> simp [substAffineCore, insertAffine, B2Core.eval])
      (fun _ => by simp [substAffineCore, insertAffine, B2Core.eval]) k
  | node op l r ihl ihr =>
    rw [substAffineCore, resEval_mkB2Node, ihl, ihr]; rfl

private theorem exists_monochromatic_injective_affine_res (L : ℕ) :
    ∀ (n d : ℕ) (res : Bool ⊕ B2Core n),
      IsCleanRes res → resLeafSize res ≤ L → d ≤ n - (L + 1) / 2 →
      ∃ g : BitString d → BitString n, IsAffine g ∧ Function.Injective g ∧
        ∃ c : Bool, ∀ u : BitString d, resEval res (g u) = c := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    rintro n (_ | d') res hclean hL hdn
    · exact ⟨fun _ => 0, isAffine_const (BitString.add_self 0),
        fun _ _ _ => Subsingleton.elim _ _, resEval res 0, fun _ => rfl⟩
    · rcases res with c | t
      · exact ⟨zeroExtend, isAffine_zeroExtend, zeroExtend_injective (by omega), c, fun _ => rfl⟩
      · rcases n with _ | m
        · omega
        have hdn : d' + 1 + (L + 1) / 2 ≤ m + 1 := by omega
        rcases t with ⟨i, neg⟩ | ⟨op, l, r⟩
        · exact ⟨insertAffine i (.inl false) ∘ zeroExtend,
            (isAffine_insertAffine _ _).comp isAffine_zeroExtend,
            (injective_insertAffine _ _).comp
              (zeroExtend_injective (by simp only [resLeafSize_inr, B2Core.leafSize] at hL; omega)),
            neg, fun _ => by simp [insertAffine, B2Core.eval]⟩
        · obtain ⟨op', i, j, a, b, h0, h1, hij, hdrop⟩ :=
            exists_twig_of_clean hclean (Nat.add_le_add l.one_le_leafSize r.one_le_leafSize)
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
          obtain ⟨rhs, htwig0⟩ : ∃ rhs : Bool ⊕ Fin m,
              resLeafSize (substAffineCore i rhs
                (.node op' (.leaf i a) (.leaf (i.succAbove j') b))) = 0 := by
            by_cases hu : IsUnate op'
            · obtain ⟨v0, hv0⟩ := exists_fixing_val_of_unate hu h1
              exact ⟨.inl (v0 ^^ a), by
                cases v0 <;> cases a <;> simp [substAffineCore, mkB2Node, postcompCore, hv0]⟩
            · exact ⟨.inr j', by
                simp [substAffineCore, mkB2Node, h0, h1, postcompCore,
                  xor_diag_eq_of_not_unate hu a b]⟩
          have hle2 := hdrop m (substAffineCore i rhs) (fun _ _ _ => rfl)
            (resLeafSize_substAffineCore_leaf_le i rhs) htwig0
          simp only [resLeafSize_inr] at hL
          obtain ⟨g', hg', hinj', val, hval⟩ := ih (L - 2) (by omega) m (d' + 1)
            (substAffineCore i rhs (.node op l r)) (isCleanRes_substAffineCore i rhs _)
            (by omega) (by omega)
          exact ⟨insertAffine i rhs ∘ g', (isAffine_insertAffine i rhs).comp hg',
            (injective_insertAffine i rhs).comp hinj', val, fun u => by simpa using hval u⟩

/-- Greedy `L < 2n` affine-twig bound (injective-map form; base regime after Seto and Tamaki,
2013): any `B₂` formula `F` on `n` bits is constant on the image of an injective `𝔽₂`-affine map
from `BitString d` whenever `d + (F.leafSize + 1) / 2 ≤ n`. -/
theorem exists_monochromatic_injective_affine_of_b2Formula {d : ℕ}
    (F : Formula (fullSignature 2 Bool) n) (hd : d + (F.leafSize + 1) / 2 ≤ n) :
    ∃ g : BitString d → BitString n, IsAffine g ∧ Function.Injective g ∧
      ∃ c : Bool, ∀ u : BitString d, F.eval fullInterpretation (g u) = c := by
  obtain ⟨g, hg, hinj, c, hc⟩ := exists_monochromatic_injective_affine_res F.leafSize n d
    (toB2Core F) (isCleanRes_toB2Core F) (resLeafSize_toB2Core_le F) (Nat.le_sub_of_add_le hd)
  exact ⟨g, hg, hinj, c, fun u => (eval_toB2Core F (g u)).symm.trans (hc u)⟩

/-- Greedy `L < 2n` affine-twig bound (`AffineSubspace` form; base regime after Seto and Tamaki,
2013): every `B₂` formula `F` on `n` bits is constant on a nonempty `𝔽₂`-affine subspace `A`
satisfying `n ≤ Module.finrank Bool A.direction + (F.leafSize + 1) / 2`. -/
theorem exists_monochromatic_affineSubspace_of_b2Formula (F : Formula (fullSignature 2 Bool) n) :
    ∃ A : AffineSubspace Bool (BitString n), (A : Set (BitString n)).Nonempty ∧
      (∃ c : Bool, ∀ x ∈ A, F.eval fullInterpretation x = c) ∧
      n ≤ Module.finrank Bool A.direction + (F.leafSize + 1) / 2 := by
  obtain ⟨g, hg, hinj, c, hc⟩ := exists_monochromatic_injective_affine_res F.leafSize n
    (n - (F.leafSize + 1) / 2) (toB2Core F) (isCleanRes_toB2Core F) (resLeafSize_toB2Core_le F)
    le_rfl
  refine ⟨(⊤ : AffineSubspace Bool (BitString _)).map hg.toAffineMap,
    ⟨g 0, AffineSubspace.mem_map.2 ⟨0, trivial, rfl⟩⟩, ⟨c, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨u, -, rfl⟩ := AffineSubspace.mem_map.1 hx
    exact (eval_toB2Core F (g u)).symm.trans (hc u)
  · rw [(hg.finrank_direction_map_top hinj).trans (Module.finrank_fin_fun Bool)]
    omega

/-- Every `(n, d)`-affine disperser requires `B₂` formula leaf size at least `2 * (n - d) + 1`,
stated without `ℕ` subtraction as `2 * n + 1 ≤ b2FormulaSize f + 2 * d`. -/
theorem two_mul_add_one_le_b2FormulaSize_add_of_isAffineDisperser {d : ℕ}
    {f : BooleanFunction n} (hf : IsAffineDisperser f d) :
    2 * n + 1 ≤ b2FormulaSize f + 2 * d := by
  obtain ⟨F, hF, hL⟩ := exists_computes_b2_leafSize_eq f
  by_contra hlt
  obtain ⟨g, hg, hinj, c, hc⟩ :=
    exists_monochromatic_injective_affine_of_b2Formula F (d := d) (by omega)
  obtain ⟨x, y, hxy⟩ := hf g hg hinj
  exact hxy ((hF _).symm.trans ((hc x).trans ((hc y).symm.trans (hF _))))

private def b2SplitDot (m : ℕ) : ∀ k ≤ m, Formula (fullSignature 2 Bool) (2 * m)
  | 0, _ => Formula.gate (σ := fullSignature 2 Bool) (FullOp.con false) fun j => Fin.elim0 j
  | k + 1, hk =>
    Formula.gate₂ (σ := fullSignature 2 Bool)
      (FullOp.fn (fun v => v 0 ^^ v 1) : (fullSignature 2 Bool).Op)
      (rfl : (fullSignature 2 Bool).Arity (FullOp.fn _) = 2)
      (Formula.gate₂ (σ := fullSignature 2 Bool)
        (FullOp.fn (fun v => v 0 && v 1) : (fullSignature 2 Bool).Op)
        (rfl : (fullSignature 2 Bool).Arity (FullOp.fn _) = 2)
        (.input ⟨k, by omega⟩) (.input ⟨m + k, by omega⟩))
      (b2SplitDot m k (Nat.le_of_succ_le hk))

private theorem eval_b2SplitDot (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (x : BitString (2 * m)),
      (b2SplitDot m k hk).eval fullInterpretation x =
        ∑ i : Fin k, x ⟨i.val, by omega⟩ * x ⟨m + i.val, by omega⟩
  | 0, _, _ => rfl
  | k + 1, hk, x => by
    have ih := eval_b2SplitDot m k (Nat.le_of_succ_le hk) x
    conv_rhs => rw [Fin.sum_univ_castSucc, add_comm]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    rfl

private theorem leafSize_b2SplitDot (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m), (b2SplitDot m k hk).leafSize = 2 * k
  | 0, _ => (Formula.leafSize_gate (σ := fullSignature 2 Bool) (FullOp.con false) _).trans
      (Finset.sum_eq_zero fun j _ => Fin.elim0 j)
  | k + 1, hk =>
    (Formula.leafSize_gate₂ _ _).trans <|
      (congrArg₂ (· + ·) (Formula.leafSize_gate₂ _ _)
        (leafSize_b2SplitDot m k (Nat.le_of_succ_le hk))).trans
        (by simp only [Formula.leafSize_input]; omega)

/-- The inner-product bent function `splitDotProduct (2 * m)` has a `2 * m`-leaf `B₂` formula. -/
theorem b2FormulaSize_splitDotProduct_even_le (m : ℕ) :
    b2FormulaSize (AffineDisperser.Li.splitDotProduct (2 * m)) ≤ 2 * m := by
  refine (b2FormulaSize_le (F := b2SplitDot m m le_rfl) fun x => ?_).trans_eq
    (leafSize_b2SplitDot m m le_rfl)
  rw [eval_b2SplitDot, AffineDisperser.Li.splitDotProduct, dite_eq_right (by omega),
    ← Bool.zero_eq_false, add_zero]
  refine Finset.sum_equiv (finCongr (by omega : m = 2 * m / 2)) (fun _ => by simp) fun i _ => ?_
  exact congrArg (x _ * x ·) (Fin.ext (by simp only [finCongr_apply, Fin.val_cast]; omega))

-- Non-vacuity and tightness witness pairing
-- `two_mul_add_one_le_b2FormulaSize_add_of_isAffineDisperser` with
-- `AffineDisperser.Li.isAffineDisperser_splitDotProduct_even` and
-- `b2FormulaSize_splitDotProduct_even_le`.
private example (m : ℕ) :
    2 * m ≤ b2FormulaSize (AffineDisperser.Li.splitDotProduct (2 * m)) + 1 ∧
      b2FormulaSize (AffineDisperser.Li.splitDotProduct (2 * m)) ≤ 2 * m :=
  ⟨by have h := two_mul_add_one_le_b2FormulaSize_add_of_isAffineDisperser
        (AffineDisperser.Li.isAffineDisperser_splitDotProduct_even m)
      omega,
    b2FormulaSize_splitDotProduct_even_le m⟩

end Cslib.Circuits.Boolean
