/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Fractional block sensitivity and marginal stability

The fractional block sensitivity `fbs_x(f)` of a Boolean function `f` at a point `x` is the value of
the linear relaxation of block sensitivity: the largest total weight of nonnegative weights on the
sensitive blocks of `f` at `x` with total weight at most `1` through each coordinate
([BrownCohenIrvingPiliourasChenLiXun2026, Definition A.6]). A Boolean function is `ρ`-stable at `z`
when moving every marginal of its input by at most `ε` changes its value with probability at most
`ρ ε` ([BrownCohenIrvingPiliourasChenLiXun2026, Definition 5.3]). The two are the same condition
(`isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le`,
[BrownCohenIrvingPiliourasChenLiXun2026, Observation A.7]).

## Deviations from the source

* The weights of a packing are indexed by all blocks and vanish off the sensitive ones; the source
  indexes them by sensitive blocks only. It is the same program. The empty block, which the source
  excludes, is never sensitive.
* The fractional block sensitivity is a real supremum over packings; no linear-programming duality
  is used.
* Stability quantifies over `ε : ℝ≥0∞`, including `0` and `⊤`, where the source has real `ε > 0`,
  and it is stated for any Boolean function and one point, where the source applies it to the node
  functions of a recursive decomposition. Neither change alters the notion.

## Main definitions

* `Cslib.QueryComplexity.fractionalBlockSensitivityAt`,
  `Cslib.QueryComplexity.fractionalBlockSensitivity`: `fbs_x(f)` and `fbs(f)`.
* `Cslib.QueryComplexity.IsMarginallyClose`: the set `D_ε(z)` of distributions whose marginals are
  `ε`-close to `z`.
* `Cslib.QueryComplexity.IsMarginallyStableAt`: `ρ`-stability at a point.

## Main results

* `Cslib.QueryComplexity.isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le`:
  [BrownCohenIrvingPiliourasChenLiXun2026, Observation A.7].
* `Cslib.QueryComplexity.blockSensitivityAt_le_fractionalBlockSensitivityAt`,
  `Cslib.QueryComplexity.blockSensitivity_le_fractionalBlockSensitivity`: block sensitivity, the
  integral program, is at most its relaxation, `bs_x(f) ≤ fbs_x(f)` and `bs(f) ≤ fbs(f)`.
* `Cslib.QueryComplexity.fractionalBlockSensitivityAt_le_certificateComplexityAt`,
  `Cslib.QueryComplexity.fractionalBlockSensitivity_le_certificateComplexity`:
  `fbs_x(f) ≤ C(f, x)` and `fbs(f) ≤ C(f)`.

The bound `fbs_x(f) ≤ n` (`fractionalBlockSensitivityAt_le_card`) is what makes the supremum
finite.

## References

* [J. Brown-Cohen, G. Irving, G. Piliouras, L. Chen, J. Li, Z. Xun, *Avoiding obfuscation with
  prover-estimator debate*][BrownCohenIrvingPiliourasChenLiXun2026]
-/

public section

open scoped ENNReal NNReal

namespace Cslib.QueryComplexity

open BitString

variable {n : ℕ}

/-- A fractional packing of sensitive blocks of `f` at `x`: nonnegative weights on blocks, zero off
the sensitive blocks, with total weight at most `1` through each coordinate. These are the feasible
points of the linear program of [BrownCohenIrvingPiliourasChenLiXun2026, Definition A.6]. -/
@[expose] def IsFractionalBlockPacking (f : BooleanFunction n) (x : BitString n)
    (w : Block n → ℝ) : Prop :=
  (∀ B, 0 ≤ w B) ∧ (∀ B, ¬ IsSensitiveBlock f x B → w B = 0) ∧
    ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B ≤ 1

/-- The fractional block sensitivity of `f` at `x`, `fbs_x(f)`: the largest total weight of a
fractional packing of sensitive blocks. -/
noncomputable def fractionalBlockSensitivityAt (f : BooleanFunction n) (x : BitString n) : ℝ :=
  ⨆ w : {w : Block n → ℝ // IsFractionalBlockPacking f x w}, ∑ B, w.val B

private theorem isFractionalBlockPacking_zero (f : BooleanFunction n) (x : BitString n) :
    IsFractionalBlockPacking f x 0 :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩

private theorem sum_filter_mem_subset_eq (S : Finset (Fin n)) (w : Block n → ℝ) :
    ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B =
      ∑ B, ((B ∩ S).card : ℝ) * w B := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.inter_comm]

/-- A packing has total weight at most the size of any certificate for `f` at `x`: every sensitive
block meets the certificate in at least one coordinate. -/
theorem sum_le_card_of_isCertificate {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockPacking f x w) {S : Finset (Fin n)}
    (hS : IsCertificate f x S) : ∑ B, w B ≤ S.card := by
  calc ∑ B, w B ≤ ∑ B, ((B ∩ S).card : ℝ) * w B := Finset.sum_le_sum fun B _ => by
        by_cases hB : IsSensitiveBlock f x B
        · exact le_mul_of_one_le_left (hw.1 B)
            (by exact_mod_cast (sensitiveBlock_inter_nonempty hB hS).card_pos)
        · simp [hw.2.1 B hB]
    _ = ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B :=
        (sum_filter_mem_subset_eq S w).symm
    _ ≤ S.card := by simpa using Finset.sum_le_sum fun i (_ : i ∈ S) => hw.2.2 i

/-- A packing has total weight at most `n`, so the supremum that defines `fbs_x(f)` is finite. -/
theorem sum_le_card_of_isFractionalBlockPacking {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockPacking f x w) : ∑ B, w B ≤ n := by
  simpa using sum_le_card_of_isCertificate hw (isCertificate_univ f x)

private theorem bddAbove_range_sum (f : BooleanFunction n) (x : BitString n) :
    BddAbove (Set.range fun w : {w : Block n → ℝ // IsFractionalBlockPacking f x w} =>
      ∑ B, w.val B) :=
  ⟨n, by rintro _ ⟨w, rfl⟩; exact sum_le_card_of_isFractionalBlockPacking w.property⟩

private instance (f : BooleanFunction n) (x : BitString n) :
    Nonempty {w : Block n → ℝ // IsFractionalBlockPacking f x w} :=
  ⟨⟨0, isFractionalBlockPacking_zero f x⟩⟩

/-- Any feasible fractional block packing bounds `fbs_x(f)` from below by its total weight. -/
theorem sum_le_fractionalBlockSensitivityAt {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockPacking f x w) :
    ∑ B, w B ≤ fractionalBlockSensitivityAt f x :=
  le_ciSup (f := fun w : {w : Block n → ℝ // IsFractionalBlockPacking f x w} => ∑ B, w.val B)
    (bddAbove_range_sum f x) ⟨w, hw⟩

/-- `fbs_x(f)` is nonnegative. -/
theorem fractionalBlockSensitivityAt_nonneg (f : BooleanFunction n) (x : BitString n) :
    0 ≤ fractionalBlockSensitivityAt f x := by
  simpa using sum_le_fractionalBlockSensitivityAt (isFractionalBlockPacking_zero f x)

/-- Block sensitivity is the integral version of the same program. -/
theorem blockSensitivityAt_le_fractionalBlockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) : (blockSensitivityAt f x : ℝ) ≤ fractionalBlockSensitivityAt f x := by
  obtain ⟨F, hF, hsup⟩ := Finset.exists_mem_eq_sup (sensitiveFamilies f x)
    ⟨∅, by simp [IsSensitiveFamily]⟩ Finset.card
  rw [mem_sensitiveFamilies] at hF
  have hw : IsFractionalBlockPacking f x fun B => if B ∈ F then 1 else 0 := by
    refine ⟨fun B => by positivity,
      fun B hB => ite_eq_right fun hBF => hB (hF.1 B hBF), fun i => ?_⟩
    rw [Finset.sum_boole]
    exact_mod_cast Finset.card_le_one.2 fun P hP Q hQ => by_contra fun hPQ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
      exact Finset.disjoint_left.1 (hF.2 hP.2 hQ.2 hPQ) hP.1 hQ.1
  simpa [blockSensitivityAt, hsup] using sum_le_fractionalBlockSensitivityAt hw

/-- Pointwise certificate bound: `fbs_x(f) ≤ C(f, x)`. -/
theorem fractionalBlockSensitivityAt_le_certificateComplexityAt (f : BooleanFunction n)
    (x : BitString n) : fractionalBlockSensitivityAt f x ≤ certificateComplexityAt f x := by
  obtain ⟨S, hS, hcard⟩ := exists_isCertificate_card_eq f x
  exact hcard ▸ ciSup_le fun w => sum_le_card_of_isCertificate w.property hS

/-- `fbs_x(f)` is at most the number of coordinates. -/
theorem fractionalBlockSensitivityAt_le_card (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ n :=
  ciSup_le fun w => sum_le_card_of_isFractionalBlockPacking w.property

/-- The fractional block sensitivity of `f`, `fbs(f) = max_x fbs_x(f)`
([BrownCohenIrvingPiliourasChenLiXun2026, Definition A.6]). -/
@[expose] noncomputable def fractionalBlockSensitivity (f : BooleanFunction n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fractionalBlockSensitivityAt f)

theorem fractionalBlockSensitivityAt_le_fractionalBlockSensitivity (f : BooleanFunction n)
    (x : BitString n) : fractionalBlockSensitivityAt f x ≤ fractionalBlockSensitivity f :=
  Finset.le_sup' (fractionalBlockSensitivityAt f) (Finset.mem_univ x)

/-- `bs(f) ≤ fbs(f)`. -/
theorem blockSensitivity_le_fractionalBlockSensitivity (f : BooleanFunction n) :
    (blockSensitivity f : ℝ) ≤ fractionalBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (blockSensitivityAt f)
  exact (hx ▸ blockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x)

/-- `fbs(f) ≤ C(f)`. -/
theorem fractionalBlockSensitivity_le_certificateComplexity (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ certificateComplexity f :=
  Finset.sup'_le _ _ fun x _ =>
    (fractionalBlockSensitivityAt_le_certificateComplexityAt f x).trans
      (by exact_mod_cast certificateComplexityAt_le_certificateComplexity f x)

/-- A sensitive block makes `fbs_x(f)` at least `1`. -/
theorem one_le_fractionalBlockSensitivityAt {f : BooleanFunction n} {x : BitString n}
    {B : Block n} (hB : IsSensitiveBlock f x B) : 1 ≤ fractionalBlockSensitivityAt f x := by
  refine le_trans ?_ (blockSensitivityAt_le_fractionalBlockSensitivityAt f x)
  exact_mod_cast Finset.card_singleton B ▸ card_le_blockSensitivityAt (F := {B})
    ⟨by simp [hB], by simp⟩

/-- `fbs_x(f)` is `0` exactly when `f` has no sensitive block at `x`, and is at least `1` otherwise
(`one_le_fractionalBlockSensitivityAt`). -/
theorem fractionalBlockSensitivityAt_eq_zero_iff (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x = 0 ↔ ∀ B : Block n, ¬ IsSensitiveBlock f x B := by
  refine ⟨fun h B hB => by linarith [one_le_fractionalBlockSensitivityAt hB], fun h => ?_⟩
  refine le_antisymm (ciSup_le fun w => ?_) (fractionalBlockSensitivityAt_nonneg f x)
  simp [w.property.2.1 _ (h _)]

/-- `p ∈ D_ε(z)` of [BrownCohenIrvingPiliourasChenLiXun2026, Definition 5.3]: under `p`, each
coordinate differs from the one of `z` with probability at most `ε`. -/
@[expose] def IsMarginallyClose (z : BitString n) (ε : ℝ≥0∞) (p : PMF (BitString n)) : Prop :=
  ∀ i : Fin n, p.toOuterMeasure {z' | z' i ≠ z i} ≤ ε

/-- `f` is `ρ`-stable at `z` ([BrownCohenIrvingPiliourasChenLiXun2026, Definition 5.3], for one node
function and one point): moving every marginal of the input by at most `ε` changes the value of `f`
with probability at most `ρ * ε`. -/
@[expose] def IsMarginallyStableAt (ρ : ℝ≥0) (f : BooleanFunction n) (z : BitString n) : Prop :=
  ∀ (ε : ℝ≥0∞) (p : PMF (BitString n)), IsMarginallyClose z ε p →
    p.toOuterMeasure {z' | f z' ≠ f z} ≤ ρ * ε

/-- Stability with a constant gives stability with every larger constant. -/
theorem IsMarginallyStableAt.mono {ρ ρ' : ℝ≥0} {f : BooleanFunction n} {z : BitString n}
    (h : IsMarginallyStableAt ρ f z) (hρ : ρ ≤ ρ') : IsMarginallyStableAt ρ' f z :=
  fun ε p hp => (h ε p hp).trans (by gcongr)

private theorem flipBlock_ne_iff {B : Block n} {z : BitString n} {i : Fin n} :
    flipBlock B z i ≠ z i ↔ i ∈ B := by
  by_cases hi : i ∈ B <;> simp [hi]

/-- Blocks correspond to points: a block `B` to `z` with `B` flipped. -/
private def flipEquiv (z : BitString n) : Block n ≃ BitString n where
  toFun B := flipBlock B z
  invFun z' := Finset.univ.filter fun i => z' i ≠ z i
  left_inv B := by
    ext i
    simpa using flipBlock_ne_iff
  right_inv z' := flipBlock_filter_ne z z'

private theorem toOuterMeasure_eq_sum (p : PMF (BitString n)) (z : BitString n)
    (T : Set (BitString n)) :
    p.toOuterMeasure T = ∑ B : Block n, T.indicator p (flipBlock B z) := by
  rw [PMF.toOuterMeasure_apply_fintype]
  exact (Equiv.sum_comp (flipEquiv z) (T.indicator p)).symm

/-- The probability that coordinate `i` differs from the one of `z`, as a sum over the blocks
through `i`. -/
private theorem toOuterMeasure_ne_eq_sum (p : PMF (BitString n)) (z : BitString n) (i : Fin n) :
    p.toOuterMeasure {z' | z' i ≠ z i} =
      ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), p (flipBlock B z) := by
  rw [toOuterMeasure_eq_sum p z, Finset.sum_filter]
  exact Finset.sum_congr rfl fun B _ => by by_cases hi : i ∈ B <;> simp [hi]

/-- Real weights with coordinate loads at most `c` and support in the sensitive blocks have total
weight at most `c` times the fractional block sensitivity. -/
private theorem sum_le_mul_of_forall {f : BooleanFunction n} {x : BitString n}
    {v : Block n → ℝ} {c : ℝ} (hc : 0 ≤ c) (hv0 : ∀ B, 0 ≤ v B)
    (hvs : ∀ B, ¬ IsSensitiveBlock f x B → v B = 0)
    (hvi : ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), v B ≤ c) :
    ∑ B, v B ≤ fractionalBlockSensitivityAt f x * c := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [mul_zero]
    refine Finset.sum_nonpos fun B _ => ?_
    by_cases hB : IsSensitiveBlock f x B
    · obtain ⟨i, hi⟩ := hB.nonempty
      exact (Finset.single_le_sum (fun B' _ => hv0 B')
        (Finset.mem_filter.2 ⟨Finset.mem_univ B, hi⟩)).trans (hvi i)
    · simp [hvs B hB]
  · rw [← div_le_iff₀ hc, Finset.sum_div]
    refine sum_le_fractionalBlockSensitivityAt
      ⟨fun B => div_nonneg (hv0 B) hc.le, fun B hB => by simp [hvs B hB], fun i => ?_⟩
    rw [← Finset.sum_div, div_le_one hc]
    exact hvi i

/-- **[BrownCohenIrvingPiliourasChenLiXun2026, Observation A.7].** `f` is `ρ`-stable at `z` if and
only if its fractional block sensitivity at `z` is at most `ρ`. The source states it for the node
functions of a recursive decomposition and real `ε > 0`; here `f` is any Boolean function and
`ε : ℝ≥0∞`. -/
theorem isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le {ρ : ℝ≥0} {f : BooleanFunction n}
    {z : BitString n} : IsMarginallyStableAt ρ f z ↔ fractionalBlockSensitivityAt f z ≤ ρ := by
  constructor
  · intro h
    refine ciSup_le fun ⟨w, hw⟩ => ?_
    rcases (Finset.sum_nonneg fun B _ => hw.1 B : 0 ≤ ∑ B, w B).eq_or_lt with h0 | hpos
    · exact h0 ▸ ρ.coe_nonneg
    set W := ∑ B, w B
    have hsumB : ∑ B, ENNReal.ofReal (w B / W) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun B _ => div_nonneg (hw.1 B) hpos.le,
        ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]
    have hsum : ∑ z', ENNReal.ofReal (w ((flipEquiv z).symm z') / W) = 1 :=
      (Equiv.sum_comp (flipEquiv z) _).symm.trans
        (by simpa only [Equiv.symm_apply_apply] using hsumB)
    set q := PMF.ofFintype _ hsum
    have hq (B : Block n) : q (flipBlock B z) = ENNReal.ofReal (w B / W) :=
      congrArg (fun B' => ENNReal.ofReal (w B' / W)) ((flipEquiv z).symm_apply_apply B)
    have hclose : IsMarginallyClose z (ENNReal.ofReal (1 / W)) q := fun i => by
      rw [toOuterMeasure_ne_eq_sum, Finset.sum_congr rfl fun B _ => hq B,
        ← ENNReal.ofReal_sum_of_nonneg fun B _ => div_nonneg (hw.1 B) hpos.le, ← Finset.sum_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hw.2.2 i) hpos.le)
    have hflip : q.toOuterMeasure {z' | f z' ≠ f z} = 1 := by
      rw [toOuterMeasure_eq_sum q z, ← hsumB]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hB : f (flipBlock B z) ≠ f z
      · simp [hB, hq]
      · simp [hB, hw.2.1 B hB]
    have h1 := h _ q hclose
    rwa [hflip, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ρ.coe_nonneg,
      ENNReal.one_le_ofReal, mul_one_div, one_le_div hpos] at h1
  · intro h ε p hp
    rcases eq_or_ne ε ⊤ with rfl | hε
    · rcases eq_or_ne ρ 0 with rfl | hρ
      · have hns := (fractionalBlockSensitivityAt_eq_zero_iff f z).1
          (le_antisymm (by simpa using h) (fractionalBlockSensitivityAt_nonneg f z))
        rw [toOuterMeasure_eq_sum p z]
        simp [show ∀ B, ¬ f (flipBlock B z) ≠ f z from hns]
      · simp [ENNReal.mul_top (ENNReal.coe_ne_zero.2 hρ)]
    rw [toOuterMeasure_eq_sum p z]
    ennreal_to_real
    refine (sum_le_mul_of_forall ENNReal.toReal_nonneg
      (fun B => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)
      (fun B hB => Set.indicator_of_notMem (show flipBlock B z ∉ {z' | f z' ≠ f z} from hB) _)
      fun i => (Finset.sum_le_sum fun B _ => Set.indicator_le_self'
        (s := {z' | f z' ≠ f z}) (f := fun x => (p x).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (flipBlock B z)).trans ?_).trans (by gcongr)
    have hi := hp i
    rw [toOuterMeasure_ne_eq_sum p z i] at hi
    ennreal_to_real using hi

end Cslib.QueryComplexity
