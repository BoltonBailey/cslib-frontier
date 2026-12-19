/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Convolution
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.FreimanCompression
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.LinearHash
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting Components for Real 3SUM to Real Convolution 3SUM (§4)

This module formalizes supporting set-based decomposition, probabilistic-counting, and algebraic
exponent-inequality steps for Section 4 of [FischerPolakSchmidt2026] (pp. 20–24; computational
model §1.1, p. 3; input conventions §2.2, p. 9). It does not formalize a comparison-addition or
Real-RAM machine decider or certified running time:

1. **Symmetric-to-canonical convolution bridges:** exact equivalences between symmetric
   three-sequence and one-sequence `[-M, M]` Real Convolution 3SUM (`HasSymmThreeRealConv`,
   `HasSymmRealConv`), canonical three-array convolution
   (`Cslib.Query.ThreeSum.HasThreeArrayConvolution`), and canonical one-array convolution
   (`Cslib.Query.ThreeSum.HasRealConvolution`).
2. **Modeled instances (Definition 4.2, p. 20):** `RealModeling g s c A` packages a map
   `phi : ℝ → ℝ` and threshold `delta ≥ 0` with `|phi(A)| ≤ g`, `(delta, c)`-spacing of `phi(A)`,
   fiber size `≤ s`, and `|phi a + phi b + phi c| ≤ delta` on every exact 3SUM triple in `A`.
3. **Scale separation and modeled decomposition (a step of Lemma 4.3, pp. 20–22):**
   `exists_modeled_decomp` uses minimum-width `s`-element windows and greedy width-`Δ` covers
   (`greedyStarts`, satisfying `|S| * t ≤ 5 * |E|`) to decompose any finite real set `A` of
   size `≤ n` into bounded direct candidate pairs (`case1` and `case21`) plus at most `B * n / M`
   modeled subinstances of size `(5 * n / tLow, s, 5)`.
4. **Composed popular-to-linear hashing & modeled bucket sampling (a step of Lemma 4.4,
   pp. 22–23):** `ComposedPopHash` bundles `PopularIntHash` + `LinearHashFamily` + random shifts
   from `shiftSet3 m` (reused in §5 Lemmas 5.7–5.8, pp. 29–31), proving `1 / (27 * 25^3)`
   completeness, false-positive probability `≤ 50 / m` outside `±100 Δ`, and expected bad-bucket
   count `≤ (65 * c + 4) * g * s / t`. `exists_modeled_conv_reduction` and `goodBuckets_to_realConv`
   lower good buckets into canonical `Cslib.Query.ThreeSum.HasRealConvolution` arrays of length
   `48 * g + 20`.
5. **Algebraic exponent inequalities (a step of Theorem 4.1, pp. 20, 24):**
   `realToConv_exponent_transfer` proves the numerical `2 - ε ↦ 2 - ε ^ 2 / 5000` inequalities on
   the chosen Lemma 4.3 + Lemma 4.4 work terms.

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.HasFinsetThreeSum`: set-based Real 3SUM predicate.
* `Cslib.Algorithms.ThreeSum.RealToInt.HasSymmThreeRealConv`,
  `Cslib.Algorithms.ThreeSum.RealToInt.HasSymmRealConv`: symmetric `[-M, M]` convolution 3SUM.
* `Cslib.Algorithms.ThreeSum.RealToInt.symmThreeConvToOneArray`: explicit reduction to
  `Cslib.Query.ThreeSum.HasRealConvolution` of length `16 * M + 4`.
* `Cslib.Algorithms.ThreeSum.RealToInt.oneArrayToSymmConv`: explicit reverse reduction from
  canonical length-`N` `HasRealConvolution` to `HasSymmRealConv (3 * N + 2)`.
* `Cslib.Algorithms.ThreeSum.RealToInt.RealModeling`: `(g, s, c)`-modeling (Definition 4.2).
* `Cslib.Algorithms.ThreeSum.RealToInt.greedyStarts`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledDecomp`: Lemma 4.3 scale separation.
* `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction`: composed popular + linear hash
  and Lemma 4.4 reduction data.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.hasThreeArrayConvolution_iff_hasRealConvolution`,
  `Cslib.Algorithms.ThreeSum.RealToInt.hasSymmThreeRealConv_iff_hasRealConvolution`,
  `Cslib.Algorithms.ThreeSum.RealToInt.hasRealConvolution_iff_hasSymmRealConv`: bidirectional
  exact equivalences with canonical `Cslib.Query.ThreeSum.HasRealConvolution`.
* `Cslib.Algorithms.ThreeSum.RealToInt.card_greedyStarts_mul_le`: `|S| * t ≤ 5 * |E|`.
* `Cslib.Algorithms.ThreeSum.RealToInt.exists_minWidth_window`: minimum-width `s`-element window.
* `Cslib.Algorithms.ThreeSum.RealToInt.exists_modeled_decomp`: Lemma 4.3 scale separation.
* `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash.completeness`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ComposedPopHash.falsePositive_count_le`: shared
  completeness and false-positive guarantees for Sections 4 and 5.
* `Cslib.Algorithms.ThreeSum.RealToInt.exists_modeled_conv_reduction`,
  `Cslib.Algorithms.ThreeSum.RealToInt.goodBuckets_to_realConv`: Lemma 4.4 reduction.
* `Cslib.Algorithms.ThreeSum.RealToInt.realToConv_exponent_transfer`: supporting algebraic
  exponent inequalities (`2 - ε ↦ 2 - Ω(ε²)`, a step of Theorem 4.1, pp. 20, 24).

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §1.1 (p. 3), §2.2 (p. 9), and §4 (Definition 4.2,
  Lemmas 4.3–4.4, Theorem 4.1, pp. 20–24).
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset Cslib.Query.ThreeSum

/-! ### Reusable finite-counting and Markov helpers -/

/-- Exact coordinate-pinning count on a finite function space `Idx → Fin m`:
for any `i₀ : Idx` and `pos : Fin m`, `Fintype.card (Idx → Fin m) = m * #{p | p i₀ = pos}`. -/
private theorem card_pi_filter_eval_eq {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {m : ℕ} (i₀ : Idx) (pos : Fin m) :
    Fintype.card (Idx → Fin m) =
      m * #(Finset.univ.filter fun p : Idx → Fin m => p i₀ = pos) := by
  let fix (p : Idx → Fin m) (i : Idx) : Fin m := if i = i₀ then pos else p i
  set F := Finset.univ.filter fun p : Idx → Fin m => p i₀ = pos
  have hfib : ∀ q ∈ F, #(Finset.univ.filter fun p : Idx → Fin m => fix p = q) = m := by
    intro q hq
    have hqi : q i₀ = pos := (mem_filter.mp hq).2
    refine (Finset.card_bij (fun p _ => p i₀)
      (fun _ _ => mem_univ _) ?_ ?_).trans (by rw [card_univ, Fintype.card_fin])
    · intro p₁ h₁ p₂ h₂ heq
      have e1 := (mem_filter.mp h₁).2; have e2 := (mem_filter.mp h₂).2
      funext i
      by_cases hi : i = i₀
      · exact hi ▸ heq
      · have c1 := congrFun e1 i; have c2 := congrFun e2 i
        simp only [fix, hi, ↓reduceIte] at c1 c2
        exact c1.trans c2.symm
    · intro v _
      refine ⟨fun i => if i = i₀ then v else q i, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [fix, hqi]
      · simp [fix, hi]
  calc Fintype.card (Idx → Fin m) = (Finset.univ : Finset (Idx → Fin m)).card := rfl
    _ = ∑ q ∈ F, #(Finset.univ.filter fun p : Idx → Fin m => fix p = q) :=
        Finset.card_eq_sum_card_fiberwise fun p _ => mem_filter.mpr ⟨mem_univ _, by simp [fix]⟩
    _ = ∑ _q ∈ F, m := Finset.sum_congr rfl hfib
    _ = m * #F := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Finite Markov + union-bound lemma: if an event `Hit` holds on at least `1 / C0` of `Ω` and a
nonnegative statistic `val : Ω → ℕ` has average `≤ B / t`, then at least `1 / (2 * C0)` of `Ω`
satisfies BOTH `Hit` AND `val ω * t ≤ 2 * C0 * B`. -/
private theorem markov_joint_hit_and_bound {Ω : Type*} [Fintype Ω]
    {P : Ω → Prop} [DecidablePred P] (val : Ω → ℕ) {C0 B t : ℕ} (hB : 0 < B)
    (hhit : Fintype.card Ω ≤ C0 * #(Finset.univ.filter P))
    (hexp : t * ∑ ω : Ω, val ω ≤ B * Fintype.card Ω) :
    Fintype.card Ω ≤
      (2 * C0) * #(Finset.univ.filter fun ω : Ω => P ω ∧ val ω * t ≤ 2 * C0 * B) := by
  classical
  set Hit := Finset.univ.filter P
  set Overflow := Finset.univ.filter fun ω : Ω => 2 * C0 * B < val ω * t
  set Both := Finset.univ.filter fun ω : Ω => P ω ∧ val ω * t ≤ 2 * C0 * B
  have hover : (2 * C0 * B) * #Overflow ≤ B * Fintype.card Ω := by
    have hm := Finset.mul_card_filter_le_sum (Finset.univ : Finset Ω)
      (fun ω => 2 * C0 * B < val ω * t) (fun ω => val ω * t) (fun _ _ h => Nat.le_of_lt h)
    have hsum : ∑ ω : Ω, val ω * t = t * ∑ ω : Ω, val ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact hm.trans (hsum.symm ▸ hexp)
  have hover2 : 2 * C0 * #Overflow ≤ Fintype.card Ω := by
    have hrew : B * (2 * C0 * #Overflow) = (2 * C0 * B) * #Overflow := by ring
    exact Nat.le_of_mul_le_mul_left (hrew ▸ hover) hB
  have hsub : Hit ⊆ Both ∪ Overflow := fun ω hω => by
    by_cases hle : val ω * t ≤ 2 * C0 * B
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2, hle⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Nat.lt_of_not_ge hle⟩)
  have hcard_le : #Hit ≤ #Both + #Overflow := (card_le_card hsub).trans (card_union_le _ _)
  nlinarith

/-! ### Finite-set Real 3SUM and symmetric-to-canonical convolution bridges -/

/-- Set-based Real 3SUM predicate (§2.2 of [FischerPolakSchmidt2026], p. 9):
there exist `a, b, c ∈ A` with `a + b + c = 0`. -/
@[expose] def HasFinsetThreeSum (A : Finset ℝ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = 0

/-- Symmetric three-sequence Real Convolution 3SUM on `[-M, M]`: there exist
`i, j, k ∈ [-M, M]` with `i + j + k = 0` and defined real entries summing to zero. -/
@[expose] def HasSymmThreeRealConv (M : ℕ) (u v w : ℤ → Option ℝ) : Prop :=
  ∃ i ∈ Finset.Icc (-(M : ℤ)) M, ∃ j ∈ Finset.Icc (-(M : ℤ)) M,
    ∃ k ∈ Finset.Icc (-(M : ℤ)) M, i + j + k = 0 ∧
      ∃ a b c : ℝ, u i = some a ∧ v j = some b ∧ w k = some c ∧ a + b + c = 0

/-- Symmetric one-sequence Real Convolution 3SUM on `[-M, M]` (§2.2, p. 9 & §5.2, pp. 25–26 of
[FischerPolakSchmidt2026]). -/
@[expose] def HasSymmRealConv (M : ℕ) (v : ℤ → Option ℝ) : Prop :=
  HasSymmThreeRealConv M v v v

/-- Bridge between finite-set Real 3SUM and canonical 3-set Real 3SUM on an enumeration. -/
theorem hasFinsetThreeSum_iff_hasThreeSetSum {n : ℕ} (x : Fin n → ℝ) :
    HasFinsetThreeSum (Finset.univ.image x) ↔ HasThreeSetSum x x x := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    obtain ⟨k, -, rfl⟩ := mem_image.mp hc
    exact ⟨i, j, k, hsum⟩
  · rintro ⟨i, j, k, hsum⟩
    exact ⟨x i, mem_image_of_mem x (mem_univ i),
      x j, mem_image_of_mem x (mem_univ j),
      x k, mem_image_of_mem x (mem_univ k), hsum⟩

/-- Strict upper bound `1 + ∑ |entry|` over all entries of three arrays `A, B, C : Fin N → ℝ`. -/
private def threeArrayScale {N : ℕ} (A B C : Fin N → ℝ) : ℝ :=
  1 + ∑ i : Fin N, (|A i| + |B i| + |C i|)

private theorem threeArrayScale_pos {N : ℕ} (A B C : Fin N → ℝ) :
    0 < threeArrayScale A B C := by
  unfold threeArrayScale
  have hnn : 0 ≤ ∑ i : Fin N, (|A i| + |B i| + |C i|) :=
    Finset.sum_nonneg fun i _ => by positivity
  linarith

private theorem abs_le_threeArrayScale {N : ℕ} (A B C : Fin N → ℝ) (i : Fin N) :
    |A i| < threeArrayScale A B C ∧
    |B i| < threeArrayScale A B C ∧
    |C i| < threeArrayScale A B C := by
  have hmem : |A i| + |B i| + |C i| ≤ ∑ t : Fin N, (|A t| + |B t| + |C t|) :=
    Finset.single_le_sum (f := fun t : Fin N => |A t| + |B t| + |C t|)
      (fun t _ => by positivity) (mem_univ i)
  unfold threeArrayScale
  refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_nonneg (A i), abs_nonneg (B i), abs_nonneg (C i)]

/-- Pack three length-`N` real arrays `(A, B, C)` into a single length-`4 * N` array for canonical
one-array `HasRealConvolution`:
* `[0, N)` receives large filler `1000 * W`,
* `[N, 2N)` holds `A i + W`,
* `[2N, 3N)` holds `B j + 10 * W`,
* `[3N, 4N)` holds `C k + 11 * W`,
where `W = 100 * threeArrayScale A B C`. -/
def threeArrayToOneArray {N : ℕ} (A B C : Fin N → ℝ) (p : Fin (4 * N)) : ℝ :=
  let W := 100 * threeArrayScale A B C
  if h1 : p.val < N then 1000 * W
  else if h2 : p.val < 2 * N then A ⟨p.val - N, by omega⟩ + W
  else if h3 : p.val < 3 * N then B ⟨p.val - 2 * N, by omega⟩ + 10 * W
  else C ⟨p.val - 3 * N, by omega⟩ + 11 * W

/-- Band separation for `threeArrayToOneArray`: each of the four `N`-blocks stays strictly within
`threeArrayScale A B C` of its guard center `{1000 W, W, 10 W, 11 W}`. -/
private theorem threeArrayToOneArray_band {N : ℕ} (A B C : Fin N → ℝ) (p : Fin (4 * N)) :
    let Bnd := threeArrayScale A B C
    let W := 100 * Bnd
    (p.val < N → threeArrayToOneArray A B C p = 1000 * W) ∧
    (N ≤ p.val → p.val < 2 * N → |threeArrayToOneArray A B C p - W| < Bnd) ∧
    (2 * N ≤ p.val → p.val < 3 * N → |threeArrayToOneArray A B C p - 10 * W| < Bnd) ∧
    (3 * N ≤ p.val → |threeArrayToOneArray A B C p - 11 * W| < Bnd) := by
  dsimp only
  unfold threeArrayToOneArray
  refine ⟨fun h1 => dite_eq_left h1, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · rw [dite_eq_right (by omega), dite_eq_left h2, add_sub_cancel_right]
    exact (abs_le_threeArrayScale A B C ⟨p.val - N, by omega⟩).1
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2, add_sub_cancel_right]
    exact (abs_le_threeArrayScale A B C ⟨p.val - 2 * N, by omega⟩).2.1
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      add_sub_cancel_right]
    exact (abs_le_threeArrayScale A B C ⟨p.val - 3 * N, by omega⟩).2.2

/-- Guard-band center classification for `threeArrayToOneArray A B C`. -/
private theorem threeArrayToOneArray_center {N : ℕ} (A B C : Fin N → ℝ) (r : Fin (4 * N)) :
    let Bnd := threeArrayScale A B C
    let W := 100 * Bnd
    ∃ c : ℝ, (c = 1000 ∨ c = 1 ∨ c = 10 ∨ c = 11) ∧
      |threeArrayToOneArray A B C r - c * W| < Bnd ∧
      (c = 1 → N ≤ r.val ∧ r.val < 2 * N) ∧
      (c = 10 → 2 * N ≤ r.val ∧ r.val < 3 * N) := by
  dsimp only
  have hBnd : 0 < threeArrayScale A B C := threeArrayScale_pos A B C
  have hb := threeArrayToOneArray_band A B C r
  by_cases h1 : r.val < N
  · refine ⟨1000, Or.inl rfl, ?_, by norm_num, by norm_num⟩
    rw [hb.1 h1, sub_self, abs_zero]
    exact hBnd
  · by_cases h2 : r.val < 2 * N
    · refine ⟨1, Or.inr (Or.inl rfl), ?_, fun _ => ⟨by omega, h2⟩, by norm_num⟩
      simpa only [one_mul] using hb.2.1 (by omega) h2
    · by_cases h3 : r.val < 3 * N
      · exact ⟨10, Or.inr (Or.inr (Or.inl rfl)), hb.2.2.1 (by omega) h3,
          by norm_num, fun _ => ⟨by omega, h3⟩⟩
      · exact ⟨11, Or.inr (Or.inr (Or.inr rfl)), hb.2.2.2 (by omega),
          by norm_num, by norm_num⟩

/-- Decoding an in-band solution `(a, b)` of `threeArrayToOneArray A B C` back to
`HasThreeArrayConvolution A B C`. -/
private theorem hasThreeArrayConvolution_of_inBand {N : ℕ} (A B C : Fin N → ℝ)
    (a b : Fin (4 * N)) (hab : a.val + b.val < 4 * N)
    (ha1 : N ≤ a.val) (ha2 : a.val < 2 * N) (hb1 : 2 * N ≤ b.val) (hb2 : b.val < 3 * N)
    (heq : threeArrayToOneArray A B C a + threeArrayToOneArray A B C b =
      threeArrayToOneArray A B C ⟨a.val + b.val, hab⟩) :
    HasThreeArrayConvolution A B C := by
  refine ⟨⟨a.val - N, by omega⟩, ⟨b.val - 2 * N, by omega⟩, by dsimp; omega, ?_⟩
  unfold threeArrayToOneArray at heq
  rw [dite_eq_right (by omega), dite_eq_left ha2, dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left hb2, dite_eq_right (by dsimp only; omega),
    dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega)] at heq
  have hidx : (⟨a.val + b.val - 3 * N, by omega⟩ : Fin N) =
      ⟨a.val - N + (b.val - 2 * N), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx] at heq
  linarith

/-- Exact equivalence between canonical three-array and canonical one-array
Real Convolution 3SUM. -/
theorem hasThreeArrayConvolution_iff_hasRealConvolution {N : ℕ} (A B C : Fin N → ℝ) :
    HasThreeArrayConvolution A B C ↔ HasRealConvolution (threeArrayToOneArray A B C) := by
  set Bnd := threeArrayScale A B C
  have hBnd : 0 < Bnd := threeArrayScale_pos A B C
  set W := 100 * Bnd
  constructor
  · rintro ⟨i, j, hij, hsum⟩
    refine ⟨⟨N + i.val, by omega⟩, ⟨2 * N + j.val, by omega⟩, by dsimp; omega, ?_⟩
    unfold threeArrayToOneArray
    rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
      dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
      dite_eq_left (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
      dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega)]
    have hfi : (⟨N + i.val - N, by omega⟩ : Fin N) = i := Fin.ext (by simp)
    have hfj : (⟨2 * N + j.val - 2 * N, by omega⟩ : Fin N) = j := Fin.ext (by simp)
    have hfc : (⟨N + i.val + (2 * N + j.val) - 3 * N, by omega⟩ : Fin N) =
        ⟨i.val + j.val, hij⟩ := Fin.ext (by dsimp; omega)
    rw [hfi, hfj, hfc]
    linarith
  · rintro ⟨p, q, hpq, hsum⟩
    obtain ⟨cp, hcp_in, hcp_b, hcp1, hcp10⟩ := threeArrayToOneArray_center A B C p
    obtain ⟨cq, hcq_in, hcq_b, hcq1, hcq10⟩ := threeArrayToOneArray_center A B C q
    obtain ⟨cr, hcr_in, hcr_b, _, _⟩ := threeArrayToOneArray_center A B C ⟨p.val + q.val, hpq⟩
    have hcdiff : |(cp + cq - cr) * W| < 3 * Bnd := by
      have h1 := abs_lt.mp hcp_b
      have h2 := abs_lt.mp hcq_b
      have h3 := abs_lt.mp hcr_b
      rw [abs_lt]
      constructor <;> linarith
    have hcase : (cp = 1 ∧ cq = 10 ∧ cr = 11) ∨ (cp = 10 ∧ cq = 1 ∧ cr = 11) := by
      rcases hcp_in with rfl | rfl | rfl | rfl <;>
        rcases hcq_in with rfl | rfl | rfl | rfl <;>
        rcases hcr_in with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl⟩ |
          (exfalso; rw [abs_lt] at hcdiff; linarith)
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hasThreeArrayConvolution_of_inBand A B C p q hpq
        (hcp1 rfl).1 (hcp1 rfl).2 (hcq10 rfl).1 (hcq10 rfl).2 hsum
    · have hpq' : q.val + p.val < 4 * N := by omega
      have hsum' : threeArrayToOneArray A B C q + threeArrayToOneArray A B C p =
          threeArrayToOneArray A B C ⟨q.val + p.val, hpq'⟩ := by
        have hfin : (⟨q.val + p.val, hpq'⟩ : Fin (4 * N)) = ⟨p.val + q.val, hpq⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, add_comm]
        exact hsum
      exact hasThreeArrayConvolution_of_inBand A B C q p hpq'
        (hcq1 rfl).1 (hcq1 rfl).2 (hcp10 rfl).1 (hcp10 rfl).2 hsum'

/-- Strict magnitude bound `1 + ∑ |entries|` over `[-M, M]` for three optional sequences. -/
private def symmConvScale (M : ℕ) (u v w : ℤ → Option ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.Icc (-(M : ℤ)) M,
    ((u i).elim 0 (fun x => |x|) + (v i).elim 0 (fun x => |x|) + (w i).elim 0 (fun x => |x|))

private theorem symmConvScale_pos (M : ℕ) (u v w : ℤ → Option ℝ) :
    0 < symmConvScale M u v w := by
  unfold symmConvScale
  have hnn : 0 ≤ ∑ i ∈ Finset.Icc (-(M : ℤ)) M,
      ((u i).elim 0 (fun x => |x|) + (v i).elim 0 (fun x => |x|) + (w i).elim 0 (fun x => |x|)) :=
    Finset.sum_nonneg fun i _ => by
      cases u i <;> cases v i <;> cases w i <;> simp only [Option.elim_none, Option.elim_some] <;>
        positivity
  linarith

private theorem abs_lt_symmConvScale (M : ℕ) (u v w : ℤ → Option ℝ)
    {i : ℤ} (hi : i ∈ Finset.Icc (-(M : ℤ)) M) :
    (∀ a, u i = some a → |a| < symmConvScale M u v w) ∧
    (∀ b, v i = some b → |b| < symmConvScale M u v w) ∧
    (∀ c, w i = some c → |c| < symmConvScale M u v w) := by
  have hterm : ∀ j, 0 ≤ (u j).elim 0 (fun x => |x|) + (v j).elim 0 (fun x => |x|) +
      (w j).elim 0 (fun x => |x|) := fun j => by
    cases u j <;> cases v j <;> cases w j <;> simp only [Option.elim_none, Option.elim_some] <;>
      positivity
  have hle := Finset.single_le_sum (fun j _ => hterm j) hi
  have hnn_u : 0 ≤ (u i).elim 0 (fun x => |x|) := by cases u i <;> simp [abs_nonneg]
  have hnn_v : 0 ≤ (v i).elim 0 (fun x => |x|) := by cases v i <;> simp [abs_nonneg]
  have hnn_w : 0 ≤ (w i).elim 0 (fun x => |x|) := by cases w i <;> simp [abs_nonneg]
  unfold symmConvScale
  refine ⟨fun a ha => ?_, fun b hb => ?_, fun c hc => ?_⟩
  · rw [ha, Option.elim_some] at hle; linarith
  · rw [hb, Option.elim_some] at hle; linarith
  · rw [hc, Option.elim_some] at hle; linarith

/-- First length-`(4 * M + 1)` array encoding `u` on `[-M, M]` at index `i + M ∈ [0, 2M]`, with
filler `10 * symmConvScale`. -/
private def symmConvArrA (M : ℕ) (u v w : ℤ → Option ℝ) (p : Fin (4 * M + 1)) : ℝ :=
  if p.val ≤ 2 * M then
    (u ((p.val : ℤ) - M)).getD (10 * symmConvScale M u v w)
  else 10 * symmConvScale M u v w

/-- Second length-`(4 * M + 1)` array encoding `v` on `[-M, M]` at index `j + M ∈ [0, 2M]`, with
filler `100 * symmConvScale`. -/
private def symmConvArrB (M : ℕ) (u v w : ℤ → Option ℝ) (p : Fin (4 * M + 1)) : ℝ :=
  if p.val ≤ 2 * M then
    (v ((p.val : ℤ) - M)).getD (100 * symmConvScale M u v w)
  else 100 * symmConvScale M u v w

/-- Third length-`(4 * M + 1)` array encoding `-w` on `[-M, M]` at index `2M - k ∈ [M, 3M]`, with
filler `1000 * symmConvScale`. -/
private def symmConvArrC (M : ℕ) (u v w : ℤ → Option ℝ) (p : Fin (4 * M + 1)) : ℝ :=
  if M ≤ p.val ∧ p.val ≤ 3 * M then
    match w (2 * (M : ℤ) - p.val) with
    | some c => -c
    | none => 1000 * symmConvScale M u v w
  else 1000 * symmConvScale M u v w

private theorem symmConvArr_cases {M : ℕ} {f : ℤ → Option ℝ} {Bnd fill : ℝ}
    (hf : ∀ i ∈ Finset.Icc (-(M : ℤ)) M, ∀ x, f i = some x → |x| < Bnd)
    (p : Fin (4 * M + 1)) :
    (p.val ≤ 2 * M ∧ ∃ x, f ((p.val : ℤ) - M) = some x ∧
      (if p.val ≤ 2 * M then (f ((p.val : ℤ) - M)).getD fill else fill) = x ∧ |x| < Bnd) ∨
    (if p.val ≤ 2 * M then (f ((p.val : ℤ) - M)).getD fill else fill) = fill := by
  split_ifs with hp
  · have hmem : (p.val : ℤ) - M ∈ Finset.Icc (-(M : ℤ)) M := mem_Icc.mpr ⟨by omega, by omega⟩
    cases hfx : f ((p.val : ℤ) - M) with
    | none => exact Or.inr rfl
    | some x => exact Or.inl ⟨hp, x, rfl, rfl, hf _ hmem x hfx⟩
  · exact Or.inr rfl

/-- Exact equivalence between symmetric three-sequence `[-M, M]` Real Convolution 3SUM and
canonical `HasThreeArrayConvolution` of length `4 * M + 1`. -/
private theorem hasSymmThreeRealConv_iff_hasThreeArrayConvolution (M : ℕ) (u v w : ℤ → Option ℝ) :
    HasSymmThreeRealConv M u v w ↔
      HasThreeArrayConvolution (symmConvArrA M u v w) (symmConvArrB M u v w)
        (symmConvArrC M u v w) := by
  set Bnd := symmConvScale M u v w
  have hBnd : 0 < Bnd := symmConvScale_pos M u v w
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, hijk, a, b, c, hu, hv, hw, habc⟩
    have hi_b := mem_Icc.mp hi
    have hj_b := mem_Icc.mp hj
    have hk_b := mem_Icc.mp hk
    let p : Fin (4 * M + 1) := ⟨(i + M).toNat, by omega⟩
    let q : Fin (4 * M + 1) := ⟨(j + M).toNat, by omega⟩
    have hpq : p.val + q.val < 4 * M + 1 := by dsimp [p, q]; omega
    refine ⟨p, q, hpq, ?_⟩
    have hp_val : (p.val : ℤ) - M = i := by dsimp [p]; omega
    have hq_val : (q.val : ℤ) - M = j := by dsimp [q]; omega
    have hr_val : 2 * (M : ℤ) - ((p.val + q.val : ℕ) : ℤ) = k := by dsimp [p, q]; omega
    have hA : symmConvArrA M u v w p = a := by
      unfold symmConvArrA
      rw [ite_eq_left (by dsimp [p]; omega), hp_val, hu, Option.getD_some]
    have hB : symmConvArrB M u v w q = b := by
      unfold symmConvArrB
      rw [ite_eq_left (by dsimp [q]; omega), hq_val, hv, Option.getD_some]
    have hC : symmConvArrC M u v w ⟨p.val + q.val, hpq⟩ = -c := by
      unfold symmConvArrC
      rw [ite_eq_left (by dsimp [p, q]; omega), hr_val, hw]
    rw [hA, hB, hC]
    linarith
  · rintro ⟨p, q, hpq, hsum⟩
    have hA_cases := symmConvArr_cases (fill := 10 * Bnd)
      (fun i hi x hx => (abs_lt_symmConvScale M u v w hi).1 x hx) p
    have hB_cases := symmConvArr_cases (fill := 100 * Bnd)
      (fun i hi x hx => (abs_lt_symmConvScale M u v w hi).2.1 x hx) q
    have hC_cases : ((M ≤ p.val + q.val ∧ p.val + q.val ≤ 3 * M) ∧
        ∃ c, w (2 * (M : ℤ) - (p.val + q.val : ℕ)) = some c ∧
        symmConvArrC M u v w ⟨p.val + q.val, hpq⟩ = -c ∧ |c| < Bnd) ∨
        symmConvArrC M u v w ⟨p.val + q.val, hpq⟩ = 1000 * Bnd := by
      unfold symmConvArrC
      split_ifs with hr
      · dsimp only at hr
        have hsc := abs_lt_symmConvScale M u v w (i := 2 * (M : ℤ) - (p.val + q.val : ℕ))
          (mem_Icc.mpr ⟨by omega, by omega⟩)
        cases hw : w (2 * (M : ℤ) - (p.val + q.val : ℕ)) with
        | none => exact Or.inr rfl
        | some c => exact Or.inl ⟨hr, c, rfl, rfl, hsc.2.2 c hw⟩
      · exact Or.inr rfl
    rcases hA_cases with ⟨hp, a, hu, hA, ha⟩ | hA <;>
      rcases hB_cases with ⟨hq, b, hv, hB, hb⟩ | hB <;>
      rcases hC_cases with ⟨hr, c, hw, hC, hc⟩ | hC
    · refine ⟨(p.val : ℤ) - M, mem_Icc.mpr ⟨by omega, by omega⟩,
        (q.val : ℤ) - M, mem_Icc.mpr ⟨by omega, by omega⟩,
        2 * (M : ℤ) - (p.val + q.val : ℕ),
        mem_Icc.mpr ⟨by have := hr.2; omega, by have := hr.1; omega⟩, by push_cast; ring,
        a, b, c, hu, hv, hw, ?_⟩
      change _ + _ = _ at hsum
      unfold symmConvArrA symmConvArrB at hsum
      rw [hA, hB, hC] at hsum
      linarith
    all_goals
      unfold symmConvArrA symmConvArrB at hsum
      rw [hA, hB, hC] at hsum
      try have := abs_lt.mp ha
      try have := abs_lt.mp hb
      try have := abs_lt.mp hc
      linarith

/-- One-array reduction from symmetric three-sequence `[-M, M]` Real Convolution 3SUM to canonical
`Cslib.Query.ThreeSum.HasRealConvolution` of length `4 * (4 * M + 1) = 16 * M + 4`. -/
def symmThreeConvToOneArray (M : ℕ) (u v w : ℤ → Option ℝ) :
    Fin (4 * (4 * M + 1)) → ℝ :=
  threeArrayToOneArray (symmConvArrA M u v w) (symmConvArrB M u v w) (symmConvArrC M u v w)

/-- Exact equivalence between symmetric three-sequence `[-M, M]` Real Convolution 3SUM and
canonical one-array `Cslib.Query.ThreeSum.HasRealConvolution`. -/
theorem hasSymmThreeRealConv_iff_hasRealConvolution (M : ℕ) (u v w : ℤ → Option ℝ) :
    HasSymmThreeRealConv M u v w ↔
      HasRealConvolution (symmThreeConvToOneArray M u v w) :=
  (hasSymmThreeRealConv_iff_hasThreeArrayConvolution M u v w).trans
    (hasThreeArrayConvolution_iff_hasRealConvolution _ _ _)

/-- Exact equivalence between symmetric one-sequence `[-M, M]` Real Convolution 3SUM and
canonical one-array `Cslib.Query.ThreeSum.HasRealConvolution`. -/
theorem hasSymmRealConv_iff_hasRealConvolution (M : ℕ) (v : ℤ → Option ℝ) :
    HasSymmRealConv M v ↔ HasRealConvolution (symmThreeConvToOneArray M v v v) :=
  hasSymmThreeRealConv_iff_hasRealConvolution M v v v

/-- Explicit reduction from canonical length-`N` one-array `HasRealConvolution` to symmetric
one-sequence `HasSymmRealConv (3 * N + 2)`: encodes `i ∈ [0, N)` at positive index `i + (N + 1)`
with value `x i + 10 * S`, and `k ∈ [0, N)` at negative index `-(k + 2 * (N + 1))` with value
`-x k - 20 * S`, where `S = (∑ i, |x i|) + 1`. -/
@[expose] def oneArrayToSymmConv {N : ℕ} (x : Fin N → ℝ) (idx : ℤ) : Option ℝ :=
  let S : ℝ := (∑ i : Fin N, |x i|) + 1
  if h1 : (N + 1 : ℤ) ≤ idx ∧ idx < 2 * N + 1 then
    some (x ⟨(idx - (N + 1)).toNat, by omega⟩ + 10 * S)
  else if h2 : -(3 * (N : ℤ) + 1) ≤ idx ∧ idx ≤ -(2 * (N : ℤ) + 2) then
    some (-x ⟨(-idx - 2 * (N + 1)).toNat, by omega⟩ - 20 * S)
  else none

/-- Exact equivalence between canonical length-`N` one-array
`Cslib.Query.ThreeSum.HasRealConvolution` and symmetric one-sequence
`HasSymmRealConv (3 * N + 2) (oneArrayToSymmConv x)`. Connects Stage 1 (`RealToConv.lean`)
directly into Stage 2 (`ConvToInt.lean`). -/
theorem hasRealConvolution_iff_hasSymmRealConv {N : ℕ} (x : Fin N → ℝ) :
    HasRealConvolution x ↔ HasSymmRealConv (3 * N + 2) (oneArrayToSymmConv x) := by
  set S : ℝ := (∑ i : Fin N, |x i|) + 1
  have hS_pos : 0 < S := by
    have : 0 ≤ ∑ i : Fin N, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hx_lt : ∀ i : Fin N, |x i| < S := fun i => by
    have hle : |x i| ≤ ∑ j : Fin N, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i)
    linarith
  constructor
  · rintro ⟨i, j, hij, hsum⟩
    have hpos : ∀ t : Fin N, oneArrayToSymmConv x ((t.val : ℤ) + (N + 1)) = some (x t + 10 * S) :=
      fun t => by
        unfold oneArrayToSymmConv; dsimp only
        rw [dite_eq_left
          (by omega : (N + 1 : ℤ) ≤ t.val + (N + 1) ∧ (t.val : ℤ) + (N + 1) < 2 * N + 1)]
        have ht : (⟨((t.val : ℤ) + (N + 1) - (N + 1)).toNat, by omega⟩ : Fin N) = t :=
          Fin.ext (by dsimp only; omega)
        rw [ht]
    refine ⟨(i.val : ℤ) + (N + 1), mem_Icc.mpr ⟨by omega, by omega⟩,
      (j.val : ℤ) + (N + 1), mem_Icc.mpr ⟨by omega, by omega⟩,
      -(((i.val + j.val : ℕ) : ℤ) + 2 * (N + 1)), mem_Icc.mpr ⟨by omega, by omega⟩,
      by push_cast; ring, x i + 10 * S, x j + 10 * S, -x ⟨i.val + j.val, hij⟩ - 20 * S,
      hpos i, hpos j, ?_, by linarith⟩
    unfold oneArrayToSymmConv; dsimp only
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    have hk : (⟨(-(-(((i.val + j.val : ℕ) : ℤ) + 2 * (N + 1))) - 2 * (N + 1)).toNat,
        by omega⟩ : Fin N) = ⟨i.val + j.val, hij⟩ := Fin.ext (by dsimp only; omega)
    rw [hk]
  · rintro ⟨p, _, q, _, r, _, hpqr, vp, vq, vr, hp, hq, hr, hv⟩
    have classify : ∀ (idx : ℤ) (v : ℝ), oneArrayToSymmConv x idx = some v →
        (∃ i : Fin N, idx = (i.val : ℤ) + (N + 1) ∧ v = x i + 10 * S ∧ 9 * S < v ∧ v < 11 * S) ∨
        (∃ k : Fin N, idx = -((k.val : ℤ) + 2 * (N + 1)) ∧ v = -x k - 20 * S ∧
          -21 * S < v ∧ v < -19 * S) := by
      intro idx v h
      unfold oneArrayToSymmConv at h; dsimp only at h
      split_ifs at h with h1 h2
      · obtain ⟨rfl⟩ := Option.some.inj h
        set i : Fin N := ⟨(idx - (N + 1)).toNat, by omega⟩
        have hb := abs_lt.mp (hx_lt i)
        exact Or.inl ⟨i, by dsimp only [i]; omega, rfl, by linarith, by linarith⟩
      · obtain ⟨rfl⟩ := Option.some.inj h
        set k : Fin N := ⟨(-idx - 2 * (N + 1)).toNat, by omega⟩
        have hb := abs_lt.mp (hx_lt k)
        exact Or.inr ⟨k, by dsimp only [k]; omega, rfl, by linarith, by linarith⟩
    have mkSol : ∀ (i j k : Fin N),
        ((i.val : ℤ) + (N + 1)) + ((j.val : ℤ) + (N + 1)) + -((k.val : ℤ) + 2 * (N + 1)) = 0 →
        (x i + 10 * S) + (x j + 10 * S) + (-x k - 20 * S) = 0 → HasRealConvolution x := by
      intro i j k hidx hval
      have hij : i.val + j.val = k.val := by omega
      exact ⟨i, j, hij ▸ k.isLt, by
        have hk : (⟨i.val + j.val, hij ▸ k.isLt⟩ : Fin N) = k := Fin.ext hij
        rw [hk]; linarith⟩
    rcases classify p vp hp with ⟨ip, rfl, rfl, _, _⟩ | ⟨kp, rfl, rfl, _, _⟩ <;>
    rcases classify q vq hq with ⟨iq, rfl, rfl, _, _⟩ | ⟨kq, rfl, rfl, _, _⟩ <;>
    rcases classify r vr hr with ⟨ir, rfl, rfl, _, _⟩ | ⟨kr, rfl, rfl, _, _⟩
    · linarith
    · exact mkSol ip iq kr hpqr hv
    · exact mkSol ip ir kq (by linarith) (by linarith)
    · linarith
    · exact mkSol iq ir kp (by linarith) (by linarith)
    all_goals linarith

/-! ### Definition 4.2: Modeled Real 3SUM instances -/

/-- A `(g, s, c)`-modeling of a finite real set `A` (Definition 4.2 of [FischerPolakSchmidt2026],
p. 20): a map `phi : ℝ → ℝ` and threshold `delta ≥ 0` such that `phi(A)` has size `≤ g` and is
`(delta, c)`-spaced, every fiber `phi⁻¹(x) ∩ A` has size `≤ s`, and every exact 3SUM triple in
`A` maps to a `delta`-approximate 3SUM triple. -/
structure RealModeling (g s c : ℕ) (A : Finset ℝ) where
  /-- Modeling map `phi : ℝ → ℝ`. -/
  phi : ℝ → ℝ
  /-- Approximation threshold `delta ≥ 0`. -/
  delta : ℝ
  /-- Nonnegativity of `delta`. -/
  delta_nonneg : 0 ≤ delta
  /-- Image cardinality bound `|phi(A)| ≤ g`. -/
  image_card_le : #(A.image phi) ≤ g
  /-- Approximate spacing of the image `phi(A)`. -/
  image_spaced : IsApproxSpaced delta c (A.image phi)
  /-- Uniform fiber bound `|phi⁻¹(x) ∩ A| ≤ s`. -/
  fiber_card_le : ∀ x ∈ A.image phi, #{a ∈ A | phi a = x} ≤ s
  /-- Approximate preservation of exact 3SUM solutions. -/
  threeSum_approx : ∀ a ∈ A, ∀ b ∈ A, ∀ c' ∈ A,
    a + b + c' = 0 → |phi a + phi b + phi c'| ≤ delta

/-! ### Greedy width-`Δ` interval cover and minimum-width windows -/

open Classical in
/-- Elements of `A` having at least `t` neighbors within distance `Δ` in `A`. -/
@[expose] noncomputable def densePts (A : Finset ℝ) (Δ : ℝ) (t : ℕ) : Finset ℝ :=
  A.filter fun a => t ≤ #{b ∈ A | |a - b| ≤ Δ}

open Classical in
/-- Union of all `Δ`-neighborhoods in `A` around `t`-dense points (`A_k` in Lemma 4.3). -/
@[expose] noncomputable def denseCoverSet (A : Finset ℝ) (Δ : ℝ) (t : ℕ) : Finset ℝ :=
  A.filter fun b => ∃ d ∈ densePts A Δ t, |b - d| ≤ Δ

private theorem densePts_subset_denseCoverSet {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℕ) :
    densePts A Δ t ⊆ denseCoverSet A Δ t := by
  intro d hd
  refine mem_filter.mpr ⟨(mem_filter.mp hd).1, d, hd, ?_⟩
  simpa only [sub_self, abs_zero] using hΔ

private theorem denseCoverSet_subset (A : Finset ℝ) (Δ : ℝ) (t : ℕ) :
    denseCoverSet A Δ t ⊆ A :=
  filter_subset _ _

private theorem denseCoverSet_anti {A : Finset ℝ} {Δ : ℝ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    denseCoverSet A Δ t₂ ⊆ denseCoverSet A Δ t₁ := by
  intro b hb
  obtain ⟨hbA, d, hd, hbd⟩ := mem_filter.mp hb
  obtain ⟨hdA, hdcard⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hbA, d, mem_filter.mpr ⟨hdA, ht.trans hdcard⟩, hbd⟩

open Classical in
/-- Greedy left-to-right selection of disjoint width-`Δ` interval starting points covering `E`
([FischerPolakSchmidt2026], Lemma 4.3, p. 21). -/
@[expose] noncomputable def greedyStarts (E : Finset ℝ) (Δ : ℝ) : Finset ℝ :=
  if hE : E.Nonempty then
    let x := E.min' hE
    insert x (greedyStarts (E.filter fun b => x + max Δ 0 < b) Δ)
  else ∅
termination_by #E
decreasing_by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩)
  intro heq
  have hmem : E.min' hE ∈ E.filter fun b => E.min' hE + max Δ 0 < b := by
    rw [heq]; exact min'_mem E hE
  have hlt := (mem_filter.mp hmem).2
  have hnn : 0 ≤ max Δ 0 := le_max_right Δ 0
  linarith

private theorem greedyStarts_subset (E : Finset ℝ) (Δ : ℝ) : greedyStarts E Δ ⊆ E := by
  classical
  induction hcard : #E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    unfold greedyStarts
    split_ifs with hE
    · set x := E.min' hE
      set rest := E.filter fun b => x + max Δ 0 < b
      have hlt : #rest < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩)
        intro heq
        have hmem : x ∈ rest := heq ▸ min'_mem E hE
        have h1 := (mem_filter.mp hmem).2
        have hnn : 0 ≤ max Δ 0 := le_max_right Δ 0
        linarith
      exact insert_subset (min'_mem E hE) ((ih #rest hlt rest rfl).trans (filter_subset _ _))
    · exact empty_subset E

private theorem greedyStarts_gt {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∀ x ∈ greedyStarts E Δ, ∀ y ∈ greedyStarts E Δ, x ≠ y → Δ < |x - y| := by
  classical
  induction hcard : #E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    intro x hx y hy hxy
    unfold greedyStarts at hx hy
    split_ifs at hx hy with hE
    · set m := E.min' hE
      set rest := E.filter fun b => m + max Δ 0 < b
      have hmax : max Δ 0 = Δ := max_eq_left hΔ
      have hlt : #rest < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩)
        intro heq
        have hmem : m ∈ rest := heq ▸ min'_mem E hE
        have h1 := (mem_filter.mp hmem).2
        rw [hmax] at h1; linarith
      rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · have hyr : y ∈ rest := greedyStarts_subset rest Δ hy'
        have hgt := (mem_filter.mp hyr).2
        rw [hmax] at hgt
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · have hxr : x ∈ rest := greedyStarts_subset rest Δ hx'
        have hgt := (mem_filter.mp hxr).2
        rw [hmax] at hgt
        rw [abs_of_pos (by linarith)]; linarith
      · exact ih #rest hlt rfl x hx' y hy' hxy
    · exact absurd hx (notMem_empty _)

private theorem greedyStarts_isSpaced {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsSpaced Δ (greedyStarts E Δ) := by
  classical
  intro a ha
  have hsub : {b ∈ greedyStarts E Δ | |a - b| ≤ Δ} ⊆ {a} := by
    intro b hb
    obtain ⟨hbS, hab⟩ := mem_filter.mp hb
    by_contra hne
    have hgt := greedyStarts_gt hΔ a ha b hbS (fun h => hne (mem_singleton.mpr h.symm))
    linarith
  exact (card_le_card hsub).trans_eq (card_singleton a)

private theorem greedyStarts_covers {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∀ b ∈ E, ∃ x ∈ greedyStarts E Δ, x ≤ b ∧ b ≤ x + Δ := by
  classical
  induction hcard : #E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    intro b hb
    have hE : E.Nonempty := ⟨b, hb⟩
    set m := E.min' hE
    set rest := E.filter fun u => m + max Δ 0 < u
    have hmax : max Δ 0 = Δ := max_eq_left hΔ
    have hdef : greedyStarts E Δ = insert m (greedyStarts rest Δ) := by
      conv_lhs => unfold greedyStarts
      simp only [hE, ↓reduceDIte, m, rest]
    rw [hdef]
    by_cases hle : b ≤ m + Δ
    · exact ⟨m, mem_insert_self m _, min'_le E b hb, hle⟩
    · have hbr : b ∈ rest := mem_filter.mpr ⟨hb, by rw [hmax]; linarith⟩
      have hlt : #rest < n := by
        rw [← hcard]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩)
        intro heq
        have hmem : m ∈ rest := heq ▸ min'_mem E hE
        have h1 := (mem_filter.mp hmem).2
        rw [hmax] at h1; linarith
      obtain ⟨x, hx, hxb, hbx⟩ := ih #rest hlt rfl b hbr
      exact ⟨x, mem_insert_of_mem hx, hxb, hbx⟩

/-- **Greedy interval cover density bound** ([FischerPolakSchmidt2026], Lemma 4.3, p. 21):
the greedy disjoint width-`Δ` starts `S = greedyStarts (denseCoverSet A Δ t) Δ` satisfy
`#S * t ≤ 5 * #(denseCoverSet A Δ t)`. -/
theorem card_greedyStarts_mul_le {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (t : ℕ) :
    #(greedyStarts (denseCoverSet A Δ t) Δ) * t ≤ 5 * #(denseCoverSet A Δ t) := by
  classical
  set E := denseCoverSet A Δ t
  set S := greedyStarts E Δ
  have hS_sub : S ⊆ E := greedyStarts_subset E Δ
  have hS_sp : IsSpaced Δ S := greedyStarts_isSpaced hΔ
  let rep (x : ℝ) : ℝ :=
    if h : ∃ d ∈ densePts A Δ t, |x - d| ≤ Δ then Classical.choose h else x
  have hrep : ∀ x ∈ S, rep x ∈ densePts A Δ t ∧ |x - rep x| ≤ Δ := fun x hx => by
    have hEx : ∃ d ∈ densePts A Δ t, |x - d| ≤ Δ := (mem_filter.mp (hS_sub hx)).2
    have hch := Classical.choose_spec hEx
    simpa only [rep, hEx, ↓reduceDIte] using hch
  set P := (S ×ˢ E).filter fun xb => |xb.2 - rep xb.1| ≤ Δ
  have hlo : #S * t ≤ #P := by
    have hfib : #P = ∑ x ∈ S, #(P.filter fun xb => xb.1 = x) :=
      Finset.card_eq_sum_card_fiberwise fun xb hxb => (mem_product.mp (mem_filter.mp hxb).1).1
    rw [hfib]
    calc #S * t = ∑ _x ∈ S, t := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S, #(P.filter fun xb => xb.1 = x) := Finset.sum_le_sum fun x hx => by
          obtain ⟨hd, _⟩ := hrep x hx
          have ht : t ≤ #{b ∈ A | |rep x - b| ≤ Δ} := (mem_filter.mp hd).2
          refine ht.trans (Finset.card_le_card_of_injOn (fun b => (x, b)) ?_ ?_)
          · intro b hb
            obtain ⟨hbA, hdist⟩ := mem_filter.mp hb
            have hdist' : |b - rep x| ≤ Δ := by rwa [abs_sub_comm]
            have hbE : b ∈ E := mem_filter.mpr ⟨hbA, rep x, hd, hdist'⟩
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx, hbE⟩, hdist'⟩, rfl⟩
          · intro b₁ _ b₂ _ h; exact congrArg Prod.snd h
  have hhi : #P ≤ 5 * #E := by
    have hfib : #P = ∑ b ∈ E, #(P.filter fun xb => xb.2 = b) :=
      Finset.card_eq_sum_card_fiberwise fun xb hxb => (mem_product.mp (mem_filter.mp hxb).1).2
    rw [hfib]
    calc ∑ b ∈ E, #(P.filter fun xb => xb.2 = b)
        ≤ ∑ _b ∈ E, 5 := Finset.sum_le_sum fun b _ => by
          have hball := hS_sp.card_ball_mul_le hΔ 2 b
          have h5 : (2 * 2 + 1) * 1 = 5 := by decide
          rw [h5] at hball
          refine (Finset.card_le_card_of_injOn Prod.fst ?_ ?_).trans hball
          · intro xb hxb
            obtain ⟨hxbP, rfl⟩ := mem_filter.mp hxb
            obtain ⟨hprod, hbd⟩ := mem_filter.mp hxbP
            have hxS : xb.1 ∈ S := (mem_product.mp hprod).1
            have hxd : |xb.1 - rep xb.1| ≤ Δ := (hrep xb.1 hxS).2
            refine mem_filter.mpr ⟨hxS, ?_⟩
            have htri : |xb.1 - xb.2| ≤ |xb.1 - rep xb.1| + |rep xb.1 - xb.2| :=
              abs_sub_le xb.1 (rep xb.1) xb.2
            rw [abs_sub_comm (rep xb.1) xb.2] at htri
            cast_linarith
          · intro p₁ h₁ p₂ h₂ heq
            exact Prod.ext heq ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
      _ = 5 * #E := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]
  exact hlo.trans hhi

/-- If every `(s - 1)`-step span `L[j + (s - 1)] - L[j]` in the sorted order `L = A.sort (· ≤ ·)`
is at least `Δ`, then every closed width-`Δ` interval `[x, x + Δ]` contains at most `s` elements
of `A`. -/
private theorem card_interval_le_of_minSpan {A : Finset ℝ} {s : ℕ} {Δ : ℝ} (hs : 2 ≤ s)
    (hmin : ∀ (j : ℕ) (hj : j + (s - 1) < (A.sort (· ≤ ·)).length),
      Δ ≤ (A.sort (· ≤ ·))[j + (s - 1)] - (A.sort (· ≤ ·))[j]'(by omega))
    (x : ℝ) : #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s := by
  classical
  set L := A.sort (· ≤ ·)
  have hsort : L.Pairwise (· ≤ ·) := A.pairwise_sort (· ≤ ·)
  have hnd : L.Nodup := A.sort_nodup (· ≤ ·)
  have hstrict : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] := by
    intro i j hi hj hij
    exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hsort i j hi hj hij)
      (fun heq => by have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega)
  by_contra hgt
  push Not at hgt
  set B := A.filter fun a => x ≤ a ∧ a ≤ x + Δ
  set I := (Finset.univ : Finset (Fin L.length)).filter fun idx => L[idx.val] ∈ B
  have hLpos : 0 < L.length := by
    rw [Finset.length_sort]
    have hBA : #B ≤ #A := card_filter_le _ _
    omega
  have hcard_I : #B ≤ #I := by
    refine Finset.card_le_card_of_injOn
      (fun a => if h : a ∈ L then ⟨L.idxOf a, List.idxOf_lt_length_iff.mpr h⟩
        else ⟨0, hLpos⟩) ?_ ?_
    · intro a ha
      have haL : a ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (mem_filter.mp ha).1
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [haL, ↓reduceDIte, List.getElem_idxOf]; exact ha
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1L : a₁ ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (mem_filter.mp ha₁).1
      have h2L : a₂ ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (mem_filter.mp ha₂).1
      simp only [h1L, h2L, ↓reduceDIte, Fin.mk.injEq] at heq
      have := congrArg (fun k => L[k]?) heq
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h1L),
        List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h2L),
        List.getElem_idxOf, List.getElem_idxOf] at this
      exact Option.some.inj this
  have hI_ne : I.Nonempty := card_pos.mp (by omega)
  set imin := I.min' hI_ne; set imax := I.max' hI_ne
  have hI_sub : I.image Fin.val ⊆ Finset.Icc imin.val imax.val := fun v hv => by
    obtain ⟨idx, hidx, rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr ⟨min'_le I idx hidx, le_max' I idx hidx⟩
  have hspan : s + 1 ≤ imax.val - imin.val + 1 := by
    have h1 : #I = #(I.image Fin.val) :=
      (card_image_of_injOn fun _ _ _ _ h => Fin.ext h).symm
    have h2 := (card_le_card hI_sub).trans_eq (Nat.card_Icc imin.val imax.val)
    omega
  have hlt_len : imin.val + (s - 1) < L.length := by have := imax.isLt; omega
  have hgap := hmin imin.val hlt_len
  have hlt_max : L[imin.val + (s - 1)] < L[imax.val] :=
    hstrict (imin.val + (s - 1)) imax.val hlt_len imax.isLt (by omega)
  have hmin_B : x ≤ L[imin.val] := (mem_filter.mp (mem_filter.mp (min'_mem I hI_ne)).2).2.1
  have hmax_B : L[imax.val] ≤ x + Δ := (mem_filter.mp (mem_filter.mp (max'_mem I hI_ne)).2).2.2
  linarith

/-- Every element in a length-`s` consecutive window `[L[j₀], L[j₀ + s - 1]]` of width `Δ`
belongs to `densePts A Δ s`. -/
private theorem card_densePts_ge_of_window {A : Finset ℝ} {s j₀ : ℕ} (hs : 2 ≤ s)
    (hj₀ : j₀ + (s - 1) < (A.sort (· ≤ ·)).length) :
    s ≤ #(densePts A ((A.sort (· ≤ ·))[j₀ + (s - 1)] - (A.sort (· ≤ ·))[j₀]'(by omega)) s) := by
  classical
  set L := A.sort (· ≤ ·)
  have hsort : L.Pairwise (· ≤ ·) := A.pairwise_sort (· ≤ ·)
  have hnd : L.Nodup := A.sort_nodup (· ≤ ·)
  set Δ := L[j₀ + (s - 1)] - L[j₀]'(by omega)
  set J := Finset.Icc j₀ (j₀ + (s - 1))
  have hJ_card : #J = s := by rw [Nat.card_Icc]; omega
  have hJ_sub : ∀ idx ∈ J, idx < L.length := fun idx hidx => by have := (mem_Icc.mp hidx).2; omega
  have hJ_mem : ∀ idx (hidx : idx ∈ J), L[idx]'(hJ_sub idx hidx) ∈ A := fun idx hidx =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (hJ_sub idx hidx))
  have hle_sorted : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a ≤ b → L[a] ≤ L[b] :=
    fun a b ha hb hab => by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · exact List.pairwise_iff_getElem.mp hsort a b ha hb hlt
  have hJ_dist : ∀ idx (hidx : idx ∈ J), ∀ idx' (hidx' : idx' ∈ J),
      |L[idx]'(hJ_sub idx hidx) - L[idx']'(hJ_sub idx' hidx')| ≤ Δ := by
    intro idx hidx idx' hidx'
    have hb1 := mem_Icc.mp hidx; have hb2 := mem_Icc.mp hidx'
    have h1 := hle_sorted j₀ idx (by omega) (hJ_sub idx hidx) hb1.1
    have h2 := hle_sorted idx (j₀ + (s - 1)) (hJ_sub idx hidx) hj₀ hb1.2
    have h3 := hle_sorted j₀ idx' (by omega) (hJ_sub idx' hidx') hb2.1
    have h4 := hle_sorted idx' (j₀ + (s - 1)) (hJ_sub idx' hidx') hj₀ hb2.2
    rw [abs_le]; constructor <;> linarith
  rw [← hJ_card]
  refine Finset.card_le_card_of_injOn (fun idx => if h : idx < L.length then L[idx] else 0) ?_ ?_
  · intro idx hidx
    have hi := hJ_sub idx hidx
    simp only [hi, ↓reduceDIte]
    refine mem_filter.mpr ⟨hJ_mem idx hidx, ?_⟩
    refine Finset.card_le_card_of_injOn (fun k => if hk : k < L.length then L[k] else 0) ?_ ?_
    · intro k hk
      have hklt := hJ_sub k hk
      simp only [hklt, ↓reduceDIte]
      exact mem_filter.mpr ⟨hJ_mem k hk, hJ_dist idx hidx k hk⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := hJ_sub k₁ hk₁; have h2 := hJ_sub k₂ hk₂
      simp only [h1, h2, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hnd).mp heq
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 := hJ_sub k₁ hk₁; have h2 := hJ_sub k₂ hk₂
    simp only [h1, h2, ↓reduceDIte] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq

/-- **Minimum-width `s`-element window** ([FischerPolakSchmidt2026], Lemma 4.3, p. 21):
for any `A : Finset ℝ` with `2 ≤ s ≤ #A`, there exists `Δ > 0` such that every closed
width-`Δ` interval contains at most `s` elements of `A`, and at least `s` elements of `A`
have `≥ s` neighbors within distance `Δ`. -/
theorem exists_minWidth_window {A : Finset ℝ} {s : ℕ} (hs : 2 ≤ s) (hA : s ≤ #A) :
    ∃ Δ : ℝ, 0 < Δ ∧ (∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s) ∧ s ≤ #(densePts A Δ s) := by
  classical
  set L := A.sort (· ≤ ·)
  have hlen : L.length = #A := Finset.length_sort (· ≤ ·)
  have hsort : L.Pairwise (· ≤ ·) := A.pairwise_sort (· ≤ ·)
  have hnd : L.Nodup := A.sort_nodup (· ≤ ·)
  set W := Finset.range (#A - (s - 1))
  have hW_ne : W.Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  let gap (j : ℕ) : ℝ := if h : j + (s - 1) < L.length then L[j + (s - 1)] - L[j] else 0
  obtain ⟨j₀, hj₀W, hj₀_min⟩ := Finset.exists_min_image W gap hW_ne
  have hj₀_lt : j₀ + (s - 1) < L.length := by have := mem_range.mp hj₀W; omega
  set Δ := L[j₀ + (s - 1)] - L[j₀]'(by omega)
  have hΔ_pos : 0 < Δ := sub_pos.mpr (lt_of_le_of_ne
    (List.pairwise_iff_getElem.mp hsort j₀ (j₀ + (s - 1)) (by omega) hj₀_lt (by omega))
    (fun heq => by have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega))
  have hmin : ∀ (j : ℕ) (hj : j + (s - 1) < L.length), Δ ≤ L[j + (s - 1)] - L[j]'(by omega) := by
    intro j hj
    have hle := hj₀_min j (mem_range.mpr (by omega))
    simpa only [gap, hj₀_lt, hj, ↓reduceDIte, Δ] using hle
  exact ⟨Δ, hΔ_pos, card_interval_le_of_minSpan hs hmin, card_densePts_ge_of_window hs hj₀_lt⟩

/-! ### Lemma 4.3: Scale separation and reduction to modeled instances -/

/-- A modeled subinstance emitted during Lemma 4.3 scale separation. -/
structure ModeledInstance (g s c : ℕ) (A : Finset ℝ) where
  /-- The subset `A' ⊆ A`. -/
  subset : Finset ℝ
  /-- Containment `subset ⊆ A`. -/
  subset_le : subset ⊆ A
  /-- The `(g, s, c)`-modeling of `subset`. -/
  modeling : RealModeling g s c subset

open Classical in
/-- Left endpoint of the greedy width-`Δ` interval containing `a`, or `a` outside the cover. -/
private noncomputable def greedyIntervalBase (E : Finset ℝ) (Δ : ℝ) (a : ℝ) : ℝ :=
  if h : ∃ x ∈ greedyStarts E Δ, x ≤ a ∧ a ≤ x + Δ then Classical.choose h else a

open Classical in
/-- Midpoint modeling map `a ↦ greedyIntervalBase E Δ a + Δ / 2` for Lemma 4.3. -/
private noncomputable def greedyModelPhi (E : Finset ℝ) (Δ : ℝ) (a : ℝ) : ℝ :=
  greedyIntervalBase E Δ a + Δ / 2

private theorem greedyIntervalBase_spec {E : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) {a : ℝ} (ha : a ∈ E) :
    greedyIntervalBase E Δ a ∈ greedyStarts E Δ ∧
    greedyIntervalBase E Δ a ≤ a ∧ a ≤ greedyIntervalBase E Δ a + Δ := by
  have hex := greedyStarts_covers hΔ a ha
  simpa only [greedyIntervalBase, hex, ↓reduceDIte] using Classical.choose_spec hex

/-- Existence of a `RealModeling (5 * n / tLow) s 5` on `denseCoverSet A Δ t` from
`greedyStarts` and a width-`Δ` window bound `s`. -/
private theorem exists_greedyModeling {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {n tLow t s : ℕ} (htLow_pos : 1 ≤ tLow) (ht_ge : tLow ≤ t) (hA_le : #A ≤ n)
    (hwin : ∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s) :
    Nonempty (RealModeling (5 * n / tLow) s 5 (denseCoverSet A Δ t)) := by
  classical
  set E := denseCoverSet A Δ t
  set S := greedyStarts E Δ
  have himg : E.image (greedyModelPhi E Δ) ⊆ S.image (· + Δ / 2) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨greedyIntervalBase E Δ a, (greedyIntervalBase_spec hΔ ha).1, rfl⟩
  have hS_card : #S ≤ 5 * n / tLow := by
    have h1 := card_greedyStarts_mul_le (A := A) hΔ t
    have h2 : #S * tLow ≤ #S * t := Nat.mul_le_mul_left #S ht_ge
    have h3 : 5 * #E ≤ 5 * n :=
      Nat.mul_le_mul_left 5 ((card_le_card (denseCoverSet_subset _ _ _)).trans hA_le)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (h2.trans (h1.trans h3))
  have hsp : IsSpaced Δ (S.image (· + Δ / 2)) := fun z hz => by
    obtain ⟨x, hxS, rfl⟩ := mem_image.mp hz
    have hsub : {w ∈ S.image (· + Δ / 2) | |x + Δ / 2 - w| ≤ Δ} ⊆ {x + Δ / 2} := fun w hw => by
      obtain ⟨hwI, hdist⟩ := mem_filter.mp hw
      obtain ⟨x', hx'S, rfl⟩ := mem_image.mp hwI
      have hd' : |x - x'| ≤ Δ := by
        simpa only [show x + Δ / 2 - (x' + Δ / 2) = x - x' by ring] using hdist
      by_contra hne
      have hgt := greedyStarts_gt hΔ x hxS x' hx'S (fun h => hne (by simp [h]))
      linarith
    exact (card_le_card hsub).trans_eq (card_singleton _)
  refine ⟨{
    phi := greedyModelPhi E Δ
    delta := 2 * Δ
    delta_nonneg := by linarith
    image_card_le := ((card_le_card himg).trans card_image_le).trans hS_card
    image_spaced := fun y _ => by
      have h5 := hsp.card_ball_mul_le hΔ 2 y
      have hsub : {z ∈ E.image (greedyModelPhi E Δ) | |y - z| ≤ 2 * Δ} ⊆
          {z ∈ S.image (· + Δ / 2) | |z - y| ≤ ((2 : ℕ) : ℝ) * Δ} := fun z hz => by
        obtain ⟨hzI, hdist⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨himg hzI, ?_⟩
        rw [abs_sub_comm]; simpa only [Nat.cast_ofNat] using hdist
      exact (card_le_card hsub).trans
        (by simpa only [Nat.reduceMul, Nat.reduceAdd, mul_one] using h5)
    fiber_card_le := fun y hy => by
      obtain ⟨a₀, _, rfl⟩ := mem_image.mp hy
      set x := greedyIntervalBase E Δ a₀
      have hsub : {a ∈ E | greedyModelPhi E Δ a = x + Δ / 2} ⊆
          {a ∈ A | x ≤ a ∧ a ≤ x + Δ} := fun a ha => by
        obtain ⟨haE, hphi⟩ := mem_filter.mp ha
        have hbeq : greedyIntervalBase E Δ a = x := by unfold greedyModelPhi at hphi; linarith
        obtain ⟨_, h1, h2⟩ := greedyIntervalBase_spec hΔ haE
        rw [hbeq] at h1 h2
        exact mem_filter.mpr ⟨denseCoverSet_subset A Δ t haE, h1, h2⟩
      exact (card_le_card hsub).trans (hwin x)
    threeSum_approx := fun a ha b hb c' hc' hsum => by
      obtain ⟨_, ha1, ha2⟩ := greedyIntervalBase_spec hΔ ha
      obtain ⟨_, hb1, hb2⟩ := greedyIntervalBase_spec hΔ hb
      obtain ⟨_, hc1, hc2⟩ := greedyIntervalBase_spec hΔ hc'
      unfold greedyModelPhi; rw [abs_le]; constructor <;> linarith
  }⟩

open Classical in
/-- Explicit Case-1 candidate pairs `(b, c) ∈ A × A` arising from intervals `x ∈ S_k` whose
shifted target interval `[-(c + x + Δ), -(c + x)]` contains fewer than `tNext` elements of `A`. -/
private noncomputable def case1Candidates (A S : Finset ℝ) (Δ : ℝ) (tNext : ℕ) :
    Finset (ℝ × ℝ) :=
  (A ×ˢ S).biUnion fun cx =>
    if #{b ∈ A | -(cx.1 + cx.2 + Δ) ≤ b ∧ b ≤ -(cx.1 + cx.2)} < tNext then
      (A.filter fun b => -(cx.1 + cx.2 + Δ) ≤ b ∧ b ≤ -(cx.1 + cx.2)).image fun b => (b, cx.1)
    else ∅

private theorem card_case1Candidates_le (A S : Finset ℝ) (Δ : ℝ) (tNext : ℕ) :
    #(case1Candidates A S Δ tNext) ≤ #A * #S * tNext := by
  classical
  unfold case1Candidates
  refine card_biUnion_le.trans ?_
  calc ∑ cx ∈ A ×ˢ S, #(if #{b ∈ A | -(cx.1 + cx.2 + Δ) ≤ b ∧ b ≤ -(cx.1 + cx.2)} < tNext then
          (A.filter fun b => -(cx.1 + cx.2 + Δ) ≤ b ∧ b ≤ -(cx.1 + cx.2)).image fun b => (b, cx.1)
        else ∅)
      ≤ ∑ _cx ∈ A ×ˢ S, tNext := Finset.sum_le_sum fun cx _ => by
        split_ifs with h
        · exact card_image_le.trans (Nat.le_of_lt h)
        · simp
    _ = #(A ×ˢ S) * tNext := by simp only [Finset.sum_const, smul_eq_mul]
    _ = #A * #S * tNext := by rw [card_product]

private theorem mem_case1Candidates_of_cross {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {tCur tNext : ℕ} {a b c : ℝ} (ha : a ∈ denseCoverSet A Δ tCur) (hbA : b ∈ A)
    (hb_not : b ∉ denseCoverSet A Δ tNext) (hcA : c ∈ A) (hsum : a + b + c = 0) :
    (b, c) ∈ case1Candidates A (greedyStarts (denseCoverSet A Δ tCur) Δ) Δ tNext := by
  classical
  obtain ⟨x, hxS, hxa, hax⟩ := greedyStarts_covers hΔ a ha
  have hblt : #{b' ∈ A | -(c + x + Δ) ≤ b' ∧ b' ≤ -(c + x)} < tNext := by
    by_contra hge
    push Not at hge
    have hsub : {b' ∈ A | -(c + x + Δ) ≤ b' ∧ b' ≤ -(c + x)} ⊆ {b' ∈ A | |b - b'| ≤ Δ} := by
      intro b' hb'
      obtain ⟨hb'A, h1, h2⟩ := mem_filter.mp hb'
      refine mem_filter.mpr ⟨hb'A, abs_le.mpr ?_⟩
      constructor <;> linarith
    have hbdense : b ∈ densePts A Δ tNext :=
      mem_filter.mpr ⟨hbA, hge.trans (card_le_card hsub)⟩
    exact hb_not (densePts_subset_denseCoverSet hΔ tNext hbdense)
  unfold case1Candidates
  refine mem_biUnion.mpr ⟨(c, x), mem_product.mpr ⟨hcA, hxS⟩, ?_⟩
  simp only [hblt, ↓reduceIte]
  exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hbA, by linarith, by linarith⟩, rfl⟩

/-- Case-split lemma for a single scale-separation peel `Ak ⊆ Ak1 ⊆ A`: every 3SUM solution in `A`
either hits `case1Candidates`, lies wholly in `Ak1`, or lies wholly in `A \ Ak`. -/
private theorem scale_peel_threeSum_cases {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {tCur tNext : ℕ} (ht : tNext ≤ tCur)
    {a b c : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hsum : a + b + c = 0) :
    (∃ p ∈ case1Candidates A (greedyStarts (denseCoverSet A Δ tCur) Δ) Δ tNext,
      p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
    HasFinsetThreeSum (denseCoverSet A Δ tNext) ∨
    HasFinsetThreeSum (A \ denseCoverSet A Δ tCur) := by
  set Ak := denseCoverSet A Δ tCur
  set Ak1 := denseCoverSet A Δ tNext
  have hAk_sub : Ak ⊆ A := denseCoverSet_subset A Δ tCur
  have hAk_le : Ak ⊆ Ak1 := denseCoverSet_anti ht
  have handle_Ak : ∀ u ∈ Ak, ∀ v ∈ A, ∀ w ∈ A, u + v + w = 0 →
      (∃ p ∈ case1Candidates A (greedyStarts Ak Δ) Δ tNext,
        p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨ HasFinsetThreeSum Ak1 := by
    intro u hu v hv w hw huvw
    by_cases hv1 : v ∈ Ak1
    · by_cases hw1 : w ∈ Ak1
      · exact Or.inr ⟨u, hAk_le hu, v, hv1, w, hw1, huvw⟩
      · refine Or.inl ⟨(w, v),
          mem_case1Candidates_of_cross hΔ hu hw hw1 hv (by linarith), hw, hv, ?_⟩
        have : -(w + v) = u := by linarith
        rw [this]; exact hAk_sub hu
    · refine Or.inl ⟨(v, w), mem_case1Candidates_of_cross hΔ hu hv hv1 hw huvw, hv, hw, ?_⟩
      have : -(v + w) = u := by linarith
      rw [this]; exact hAk_sub hu
  by_cases haK : a ∈ Ak
  · exact (handle_Ak a haK b hb c hc hsum).elim Or.inl (Or.inr ∘ Or.inl)
  · by_cases hbK : b ∈ Ak
    · exact (handle_Ak b hbK a ha c hc (by linarith)).elim Or.inl (Or.inr ∘ Or.inl)
    · by_cases hcK : c ∈ Ak
      · exact (handle_Ak c hcK a ha b hb (by linarith)).elim Or.inl (Or.inr ∘ Or.inl)
      · exact Or.inr (Or.inr ⟨a, mem_sdiff.mpr ⟨ha, haK⟩,
          b, mem_sdiff.mpr ⟨hb, hbK⟩, c, mem_sdiff.mpr ⟨hc, hcK⟩, hsum⟩)

/-- Output of the Lemma 4.3 scale-separation decomposition on `A` of size `≤ n`. -/
structure ModeledDecomp (n tLow R B M s : ℕ) (A : Finset ℝ) where
  /-- Direct candidate pairs `(b, c)` tested for `-(b + c) ∈ A`. -/
  directPairs : Finset (ℝ × ℝ)
  /-- Upper bound budget for Case-1 candidate pairs. -/
  case1Budget : ℕ
  /-- Upper bound budget for Case-2.1 (and base-case) candidate pairs. -/
  case21Budget : ℕ
  /-- Emitted `(5 * n / tLow, s, 5)`-modeled subinstances of `A`. -/
  instances : List (ModeledInstance (5 * n / tLow) s 5 A)
  /-- Exact 3SUM equivalence between `A` and (direct pairs ∨ emitted modeled instances). -/
  threeSum_iff : HasFinsetThreeSum A ↔
    (∃ p ∈ directPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
    (∃ inst ∈ instances, HasFinsetThreeSum inst.subset)
  /-- Direct candidate pair count bounded by `case1Budget + case21Budget`. -/
  directPairs_card_le : #directPairs ≤ case1Budget + case21Budget
  /-- Case-1 budget bound `R * case1Budget ≤ 5 * n * #A`. -/
  case1Budget_le : R * case1Budget ≤ 5 * n * #A
  /-- Case-2.1 budget bound `case21Budget ≤ M * B * #A + s ^ 2`. -/
  case21Budget_le : case21Budget ≤ M * B * #A + s ^ 2
  /-- Modeled instance count bound `instances.length * M ≤ B * #A`. -/
  instances_length_le : instances.length * M ≤ B * #A

/-- Unified Lemma 4.3 peel step: eliminates `Ak = denseCoverSet A Δ tCur`, folds Case-1 pairs into
`directPairs`, and handles `Ak1 = denseCoverSet A Δ tNext` either via Case 2.1 (`#Ak1 ≤ M`,
direct pairs `Ak1 ×ˢ Ak1`) or via Case 2.2 (`M < #Ak1`, emitting greedy-modeled `Ak1`). -/
private theorem ModeledDecomp.exists_peelStep {n tLow R B M s tCur tNext : ℕ}
    {A : Finset ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (htLow : 1 ≤ tLow) (hR : 1 ≤ R)
    (hA : #A ≤ n) (hth_eq : tCur = R * tNext) (htNext_ge : tLow ≤ tNext)
    (hwin : ∀ x : ℝ, #{a ∈ A | x ≤ a ∧ a ≤ x + Δ} ≤ s)
    (hk_ratio : #(denseCoverSet A Δ tNext) ≤ B * #(denseCoverSet A Δ tCur))
    (decRem : ModeledDecomp n tLow R B M s (A \ denseCoverSet A Δ tCur)) :
    Nonempty (ModeledDecomp n tLow R B M s A) := by
  classical
  set Ak := denseCoverSet A Δ tCur
  set Ak1 := denseCoverSet A Δ tNext
  set Sk := greedyStarts Ak Δ
  set c1Pairs := case1Candidates A Sk Δ tNext
  let liftInst : ModeledInstance (5 * n / tLow) s 5 (A \ Ak) →
      ModeledInstance (5 * n / tLow) s 5 A :=
    fun inst => ⟨inst.subset, inst.subset_le.trans sdiff_subset, inst.modeling⟩
  have hAk_sub : Ak ⊆ A := denseCoverSet_subset A Δ tCur
  have hAk1_sub : Ak1 ⊆ A := denseCoverSet_subset A Δ tNext
  have hrem_add : #(A \ Ak) + #Ak = #A := Finset.card_sdiff_add_card_eq_card hAk_sub
  have hth_le : tNext ≤ tCur := hth_eq ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hc1_le : R * (#A * #Sk * tNext + decRem.case1Budget) ≤ 5 * n * #A := by
    have hSk := card_greedyStarts_mul_le (A := A) hΔ tCur
    have h1 : R * (#A * #Sk * tNext) ≤ 5 * n * #Ak := by
      calc R * (#A * #Sk * tNext) = #A * (#Sk * (R * tNext)) := by ring
        _ = #A * (#Sk * tCur) := by rw [← hth_eq]
        _ ≤ n * (5 * #Ak) := Nat.mul_le_mul hA hSk
        _ = 5 * n * #Ak := by ring
    have hrem := decRem.case1Budget_le
    have hmul : 5 * n * #Ak + 5 * n * #(A \ Ak) = 5 * n * #A := by
      rw [← mul_add, add_comm, hrem_add]
    rw [mul_add]; omega
  have hback : ∀ (dp : Finset (ℝ × ℝ)) (insts : List (ModeledInstance (5 * n / tLow) s 5 A)),
      ((∃ p ∈ dp, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
        ∃ inst ∈ insts, HasFinsetThreeSum inst.subset) → HasFinsetThreeSum A := by
    rintro _ _ (⟨⟨u, v⟩, _, hu, hv, hw⟩ | ⟨inst, _, u, hu, v, hv, w, hw, huvw⟩)
    · exact ⟨u, hu, v, hv, -(u + v), hw, by ring⟩
    · exact ⟨u, inst.subset_le hu, v, inst.subset_le hv, w, inst.subset_le hw, huvw⟩
  have hc1_card : #c1Pairs ≤ #A * #Sk * tNext := card_case1Candidates_le A Sk Δ tNext
  have hdp_rem := decRem.directPairs_card_le
  by_cases hSmall : #Ak1 ≤ M
  · refine ⟨⟨c1Pairs ∪ (Ak1 ×ˢ Ak1) ∪ decRem.directPairs,
      #A * #Sk * tNext + decRem.case1Budget, #Ak1 ^ 2 + decRem.case21Budget,
      decRem.instances.map liftInst, ⟨?_, hback _ _⟩, ?_, hc1_le, ?_, ?_⟩⟩
    · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
      rcases scale_peel_threeSum_cases hΔ hth_le ha hb hc hsum with
        ⟨p, hp, h1, h2, h3⟩ | ⟨u, hu, v, hv, w, hw, huvw⟩ | hrem
      · exact Or.inl ⟨p, mem_union_left _ (mem_union_left _ hp), h1, h2, h3⟩
      · exact Or.inl ⟨(u, v), mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hu, hv⟩)),
          hAk1_sub hu, hAk1_sub hv, by rw [show -(u + v) = w by linarith]; exact hAk1_sub hw⟩
      · rcases decRem.threeSum_iff.mp hrem with ⟨p, hp, h1, h2, h3⟩ | ⟨inst, hinst, hs⟩
        · exact Or.inl ⟨p, mem_union_right _ hp, sdiff_subset h1, sdiff_subset h2, sdiff_subset h3⟩
        · exact Or.inr ⟨liftInst inst, List.mem_map_of_mem hinst, hs⟩
    · have h1 : #(c1Pairs ∪ (Ak1 ×ˢ Ak1) ∪ decRem.directPairs) ≤
          #c1Pairs + #(Ak1 ×ˢ Ak1) + #decRem.directPairs := by finset_card
      rw [card_product, ← sq] at h1; omega
    · have hsq : #Ak1 ^ 2 ≤ M * B * #Ak := by
        calc #Ak1 ^ 2 = #Ak1 * #Ak1 := sq _
          _ ≤ M * (B * #Ak) := Nat.mul_le_mul hSmall hk_ratio
          _ = M * B * #Ak := by ring
      have hrem := decRem.case21Budget_le
      have hmul : M * B * #Ak + M * B * #(A \ Ak) = M * B * #A := by
        rw [← mul_add, add_comm, hrem_add]
      omega
    · rw [List.length_map]
      exact decRem.instances_length_le.trans (Nat.mul_le_mul_left B (by omega))
  · obtain ⟨mod1⟩ := exists_greedyModeling hΔ htLow htNext_ge hA hwin
    let newInst : ModeledInstance (5 * n / tLow) s 5 A := ⟨Ak1, hAk1_sub, mod1⟩
    refine ⟨⟨c1Pairs ∪ decRem.directPairs, #A * #Sk * tNext + decRem.case1Budget,
      decRem.case21Budget, newInst :: decRem.instances.map liftInst,
      ⟨?_, hback _ _⟩, ?_, hc1_le, ?_, ?_⟩⟩
    · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
      rcases scale_peel_threeSum_cases hΔ hth_le ha hb hc hsum with
        ⟨p, hp, h1, h2, h3⟩ | h2 | hrem
      · exact Or.inl ⟨p, mem_union_left _ hp, h1, h2, h3⟩
      · exact Or.inr ⟨newInst, List.mem_cons_self, h2⟩
      · rcases decRem.threeSum_iff.mp hrem with ⟨p, hp, h1, h2, h3⟩ | ⟨inst, hinst, hs⟩
        · exact Or.inl ⟨p, mem_union_right _ hp, sdiff_subset h1, sdiff_subset h2, sdiff_subset h3⟩
        · exact Or.inr ⟨liftInst inst, List.mem_cons_of_mem _ (List.mem_map_of_mem hinst), hs⟩
    · have h1 := card_union_le c1Pairs decRem.directPairs; omega
    · exact decRem.case21Budget_le.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left (M * B) (by omega)) _)
    · rw [List.length_cons, List.length_map, Nat.add_mul, one_mul]
      have hM_le : M ≤ B * #Ak := by omega
      have hrem := decRem.instances_length_le
      have hmul : B * #Ak + B * #(A \ Ak) = B * #A := by rw [← mul_add, add_comm, hrem_add]
      omega

/-- Pigeonhole step in Lemma 4.3: among `L` geometric threshold levels with `n ≤ B ^ L` and
`1 ≤ f 0`, there exists `k < L` with `f (k + 1) ≤ B * f k`. -/
private theorem exists_good_scale_level {L B n : ℕ} (hL : 1 ≤ L)
    (hn : n ≤ B ^ L) (f : ℕ → ℕ) (hf0 : 1 ≤ f 0) (hfL : f L ≤ n) :
    ∃ k < L, f (k + 1) ≤ B * f k := by
  by_contra hall
  push Not at hall
  have hpow : ∀ k ≤ L, B ^ k ≤ f k := by
    intro k hk
    induction k with
    | zero => simpa only [pow_zero] using hf0
    | succ k ih =>
      have hgt := hall k (by omega)
      have hstep := Nat.mul_le_mul_left B (ih (by omega))
      rw [pow_succ']
      omega
  have hgtL : B ^ L < f L := by
    have hprev := hpow (L - 1) (by omega)
    have hgt := hall (L - 1) (by omega)
    have hmul := Nat.mul_le_mul_left B hprev
    have heq : L - 1 + 1 = L := by omega
    rw [heq] at hgt
    have hpow' : B ^ L = B * B ^ (L - 1) := by conv_lhs => rw [← heq, pow_succ']
    omega
  omega

/-- **Reduction to Modeled Instances** ([FischerPolakSchmidt2026], Lemma 4.3, pp. 20–22):
for any `A : Finset ℝ` with `#A ≤ n` and geometric scale parameters `(tLow, R, L, B, M, s)`
satisfying `n ≤ B ^ L` and `tLow * R ^ L ≤ s`, there exists a `ModeledDecomp n tLow R B M s A`. -/
theorem exists_modeled_decomp {n tLow R L B M s : ℕ}
    (htLow : 1 ≤ tLow) (hR : 1 ≤ R) (hL : 1 ≤ L) (hs : 2 ≤ s)
    (hn : n ≤ B ^ L) (ht0 : tLow * R ^ L ≤ s)
    {A : Finset ℝ} (hA : #A ≤ n) : Nonempty (ModeledDecomp n tLow R B M s A) := by
  classical
  induction hcard : #A using Nat.strong_induction_on generalizing A with
  | _ m ih =>
    by_cases hsmall : #A < s
    · refine ⟨{
        directPairs := A ×ˢ A
        case1Budget := 0
        case21Budget := #A ^ 2
        instances := []
        threeSum_iff := by
          refine ⟨?_, ?_⟩
          · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
            exact Or.inl ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, ha, hb, by
              have : -(a + b) = c := by linarith
              rw [this]; exact hc⟩
          · rintro (⟨⟨a, b⟩, _, ha, hb, hc⟩ | ⟨_, hmem, _⟩)
            · exact ⟨a, ha, b, hb, -(a + b), hc, by ring⟩
            · simp at hmem
        directPairs_card_le := by rw [card_product, zero_add, sq]
        case1Budget_le := by simp
        case21Budget_le := by
          have hsq : #A ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hsmall) 2
          omega
        instances_length_le := by simp
      }⟩
    · obtain ⟨Δ, hΔ_pos, hwin, hdense0⟩ := exists_minWidth_window hs (Nat.le_of_not_lt hsmall)
      have hΔ : 0 ≤ Δ := hΔ_pos.le
      let thresh (k : ℕ) : ℕ := tLow * R ^ (L - k)
      have hth0 : thresh 0 ≤ s := by simpa only [thresh, Nat.sub_zero] using ht0
      have hA0_pos : 1 ≤ #(denseCoverSet A Δ (thresh 0)) := by
        have h1 : densePts A Δ s ⊆ densePts A Δ (thresh 0) := fun a ha =>
          mem_filter.mpr ⟨(mem_filter.mp ha).1, hth0.trans (mem_filter.mp ha).2⟩
        have h2 := card_le_card (h1.trans (densePts_subset_denseCoverSet hΔ (thresh 0)))
        omega
      have hAL_le : #(denseCoverSet A Δ (thresh L)) ≤ n :=
        (card_le_card (denseCoverSet_subset _ _ _)).trans hA
      obtain ⟨k, hkL, hk_ratio⟩ := exists_good_scale_level hL hn
        (fun j => #(denseCoverSet A Δ (thresh j))) hA0_pos hAL_le
      have hth_eq : thresh k = R * thresh (k + 1) := by
        dsimp only [thresh]
        have hsub : L - k = (L - (k + 1)) + 1 := by omega
        rw [hsub, pow_succ']; ring
      have hth1_ge : tLow ≤ thresh (k + 1) :=
        Nat.le_mul_of_pos_right tLow (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
      have hAk_pos : 1 ≤ #(denseCoverSet A Δ (thresh k)) :=
        hA0_pos.trans (card_le_card (denseCoverSet_anti
          (Nat.mul_le_mul_left tLow (Nat.pow_le_pow_right (by omega) (by omega)))))
      have hAk_sub : denseCoverSet A Δ (thresh k) ⊆ A := denseCoverSet_subset A Δ (thresh k)
      have hrem_lt : #(A \ denseCoverSet A Δ (thresh k)) < m := by
        have := Finset.card_sdiff_add_card_eq_card hAk_sub; omega
      obtain ⟨decRem⟩ := ih #(A \ denseCoverSet A Δ (thresh k)) hrem_lt
        (by finset_card) rfl
      exact decRem.exists_peelStep hΔ htLow hR hA hth_eq hth1_ge hwin hk_ratio

/-! ### Composed Popular-to-Linear Hash (shared by §4 Lemma 4.4 and §5 Lemmas 5.7–5.8) -/

/-- Composed popular-element integer hash `h_ω(x) = linearHash(h₁(σ, x)) + λ(x)` built from a
`PopularIntHash Δ c P` and a `LinearHashFamily h₁.bound m`. Shared across Section 4 (Lemma 4.4)
and Section 5 (Lemmas 5.7–5.8) of [FischerPolakSchmidt2026]. -/
structure ComposedPopHash (Δ : ℝ) (c m : ℕ) (P : Finset ℝ) where
  /-- Popular-to-integer hash from Lemma 3.9 (`FreimanCompression.lean`). -/
  popHash : PopularIntHash Δ c P
  /-- Almost-additive pairwise-independent linear hash from Lemma 3.11 (`LinearHash.lean`). -/
  linFam : LinearHashFamily popHash.bound m

/-- Finite seed space `(P → Fin 3) × (ZMod p × ZMod p) × (P → shiftSet3 m)` of a
`ComposedPopHash`. -/
abbrev ComposedPopHash.Seed {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) : Type :=
  (↥P → Fin 3) × (ZMod H.linFam.prime × ZMod H.linFam.prime) ×
    (↥P → ↥(shiftSet3 m))

noncomputable instance ComposedPopHash.instFintypeSeed {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) : Fintype H.Seed :=
  letI : NeZero H.linFam.prime := H.linFam.instNeZero
  inferInstance

instance ComposedPopHash.instNonemptySeed {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) : Nonempty H.Seed :=
  ⟨(fun _ => 0, (0, 0), fun _ => ⟨0, zero_mem_shiftSet3 m⟩)⟩

open Classical in
/-- Inner `PopularIntHash` evaluation `h₁(σ, x)` extended by `0` outside `P`. -/
@[expose] noncomputable def ComposedPopHash.evalInner {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (σ : ↥P → Fin 3) (x : ℝ) : ℤ :=
  H.popHash.base x + if hx : x ∈ P then ((σ ⟨x, hx⟩).val : ℤ) else 0

open Classical in
/-- Composed hash evaluation `h_ω(x) = linearHash(h₁(σ, x)) + λ(x)` on `P` (and `0` outside). -/
@[expose] noncomputable def ComposedPopHash.eval {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (ω : H.Seed) (x : ℝ) : ℤ :=
  match ω with
  | (σ, sd, lam) =>
    if hx : x ∈ P then H.linFam.eval sd (H.evalInner σ x) + (lam ⟨x, hx⟩).val else 0

theorem ComposedPopHash.eval_range {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (hm : 1 ≤ m) (ω : H.Seed) {x : ℝ} (hx : x ∈ P) :
    H.eval ω x ∈ Finset.Icc (-(3 * m + 1 : ℤ)) (3 * m + 1) := by
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  rcases ω with ⟨σ, sd, lam⟩
  simp only [ComposedPopHash.eval, hx, ↓reduceDIte]
  have h1 := linearHash_abs_le (p := H.linFam.prime) (m := m) (by omega) sd (H.evalInner σ x)
  have h2 := shiftSet3_abs_le (lam ⟨x, hx⟩).property
  rw [abs_le] at h1 h2
  exact mem_Icc.mpr ⟨by unfold LinearHashFamily.eval; linarith,
    by unfold LinearHashFamily.eval; linarith⟩

/-- **Completeness of `ComposedPopHash`** (Lemmas 4.4(i), 5.7(i), 5.8(i)):
for any `x, y, z ∈ P` with `|x + y + z| ≤ Δ`, at least a `1 / (27 * 25 ^ 3)` fraction of seeds
`ω : H.Seed` satisfy `H.eval ω x + H.eval ω y + H.eval ω z = 0`. -/
theorem ComposedPopHash.completeness {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) {x y z : ℝ} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (hxyz : |x + y + z| ≤ Δ) :
    Fintype.card H.Seed ≤ (27 * 25 ^ 3) *
      #(Finset.univ.filter fun ω : H.Seed => H.eval ω x + H.eval ω y + H.eval ω z = 0) := by
  classical
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  have hσ_cnt := H.popHash.completeness x hx y hy z hz hxyz
  set Gσ := Finset.univ.filter fun σ : ↥P → Fin 3 =>
    (H.popHash.base x + ((σ ⟨x, hx⟩).val : ℤ)) +
    (H.popHash.base y + ((σ ⟨y, hy⟩).val : ℤ)) +
    (H.popHash.base z + ((σ ⟨z, hz⟩).val : ℤ)) = 0
  set G := Finset.univ.filter fun ω : H.Seed => H.eval ω x + H.eval ω y + H.eval ω z = 0
  have hG_ge : ∑ σ ∈ Gσ, ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
      #(Finset.univ.filter fun lam : ↥P → ↥(shiftSet3 m) =>
        H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) ≤ #G := by
    have hfib : #G = ∑ σ : ↥P → Fin 3, ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
        #(Finset.univ.filter fun lam : ↥P → ↥(shiftSet3 m) =>
          H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun sd _ => (Finset.card_filter _ _).symm
    rw [hfib]
    exact Finset.sum_le_sum_of_subset (subset_univ Gσ)
  have hinner : ∀ σ ∈ Gσ, ∀ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
      Fintype.card (↥P → ↥(shiftSet3 m)) ≤
        25 ^ 3 * #(Finset.univ.filter fun lam : ↥P → ↥(shiftSet3 m) =>
          H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) := by
    intro σ hσ sd
    have hsum1 : H.evalInner σ x + H.evalInner σ y + H.evalInner σ z = 0 := by
      simpa only [ComposedPopHash.evalInner, hx, hy, hz, ↓reduceDIte] using (mem_filter.mp hσ).2
    have hlam := card_shiftSet3_zero_sum_ge (p := H.linFam.prime) (m := m) sd
      (fun u : ↥P => H.evalInner σ u.val) ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hsum1
    simpa only [ComposedPopHash.eval, LinearHashFamily.eval, hx, hy, hz, ↓reduceDIte] using hlam
  have hsum_inner :
      #Gσ * Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
        Fintype.card (↥P → ↥(shiftSet3 m)) ≤ 25 ^ 3 * #G := by
    calc #Gσ * Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
          Fintype.card (↥P → ↥(shiftSet3 m))
        = ∑ _σ ∈ Gσ, ∑ _sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
            Fintype.card (↥P → ↥(shiftSet3 m)) := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
      _ ≤ ∑ σ ∈ Gσ, ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
            25 ^ 3 * #(Finset.univ.filter fun lam : ↥P → ↥(shiftSet3 m) =>
              H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) :=
          Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun sd _ => hinner σ hσ sd
      _ = 25 ^ 3 * ∑ σ ∈ Gσ, ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
            #(Finset.univ.filter fun lam : ↥P → ↥(shiftSet3 m) =>
              H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) := by
          simp only [← Finset.mul_sum]
      _ ≤ 25 ^ 3 * #G := Nat.mul_le_mul_left _ hG_ge
  have hcard_prod : Fintype.card H.Seed =
      Fintype.card (↥P → Fin 3) * Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
      Fintype.card (↥P → ↥(shiftSet3 m)) := by
    simp only [ComposedPopHash.Seed, Fintype.card_prod, mul_assoc]
  rw [hcard_prod]
  calc Fintype.card (↥P → Fin 3) * Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
        Fintype.card (↥P → ↥(shiftSet3 m))
      ≤ (27 * #Gσ) * Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
        Fintype.card (↥P → ↥(shiftSet3 m)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hσ_cnt)
    _ = 27 * (#Gσ * Fintype.card (ZMod H.linFam.prime × ZMod H.linFam.prime) *
        Fintype.card (↥P → ↥(shiftSet3 m))) := by ring
    _ ≤ 27 * (25 ^ 3 * #G) := Nat.mul_le_mul_left 27 hsum_inner
    _ = (27 * 25 ^ 3) * #G := by ring

/-- **False-positive probability bound for `ComposedPopHash`** (Lemmas 5.7(ii) and 5.8(ii) of
[FischerPolakSchmidt2026], pp. 29–31):
for any triple `x, y, z ∈ P` with `100 * Δ < |x + y + z|`, the fraction of seeds `ω : H.Seed`
yielding a false positive `H.eval ω x + H.eval ω y + H.eval ω z = 0` is at most `50 / m`. -/
theorem ComposedPopHash.falsePositive_count_le {Δ : ℝ} {c m : ℕ} {P : Finset ℝ}
    (H : ComposedPopHash Δ c m P) (hm : 1 ≤ m) {x y z : ℝ}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hfar : 100 * Δ < |x + y + z|) :
    m * #(Finset.univ.filter fun ω : H.Seed =>
      H.eval ω x + H.eval ω y + H.eval ω z = 0) ≤ 50 * Fintype.card H.Seed := by
  classical
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  have hper : ∀ (σ : ↥P → Fin 3) (lam : ↥P → ↥(shiftSet3 m)),
      m * #(Finset.univ.filter fun sd : ZMod H.linFam.prime × ZMod H.linFam.prime =>
        H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) ≤
        50 * H.linFam.prime ^ 2 := by
    intro σ lam
    let σExt : ℝ → Fin 3 := fun u => if hu : u ∈ P then σ ⟨u, hu⟩ else 0
    have hsum_ne : H.evalInner σ x + H.evalInner σ y + H.evalInner σ z ≠ 0 := by
      intro hzero
      have h100 := H.popHash.soundness σExt x hx y hy z hz (by
        simpa only [ComposedPopHash.evalInner, σExt, hx, hy, hz, ↓reduceDIte] using hzero)
      linarith
    have hbx : |H.evalInner σ x| ≤ (H.popHash.bound : ℤ) := by
      simpa only [ComposedPopHash.evalInner, σExt, hx, ↓reduceDIte] using H.popHash.abs_le σExt x hx
    have hby : |H.evalInner σ y| ≤ (H.popHash.bound : ℤ) := by
      simpa only [ComposedPopHash.evalInner, σExt, hy, ↓reduceDIte] using H.popHash.abs_le σExt y hy
    have hbz : |H.evalInner σ z| ≤ (H.popHash.bound : ℤ) := by
      simpa only [ComposedPopHash.evalInner, σExt, hz, ↓reduceDIte] using H.popHash.abs_le σExt z hz
    set tgt : ℤ := -((lam ⟨x, hx⟩).val + (lam ⟨y, hy⟩).val + (lam ⟨z, hz⟩).val)
    have hfilt : (Finset.univ.filter fun sd : ZMod H.linFam.prime × ZMod H.linFam.prime =>
        H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) =
      (Finset.univ.filter fun sd : ZMod H.linFam.prime × ZMod H.linFam.prime =>
        linearHash H.linFam.prime m sd (H.evalInner σ x) +
        linearHash H.linFam.prime m sd (H.evalInner σ y) +
        linearHash H.linFam.prime m sd (H.evalInner σ z) = tgt) := by
      ext sd
      simp only [mem_filter, mem_univ, true_and, ComposedPopHash.eval, LinearHashFamily.eval,
        hx, hy, hz, ↓reduceDIte, tgt]
      constructor <;> intro h <;> linarith
    rw [hfilt]
    exact linearHash_triple_eq_const_le H.linFam.prime_isPrime H.linFam.four_mul_lt hm
      H.linFam.range_le hbx hby hbz hsum_ne tgt
  have hfib : #(Finset.univ.filter fun ω : H.Seed =>
        H.eval ω x + H.eval ω y + H.eval ω z = 0) =
      ∑ σ : ↥P → Fin 3, ∑ lam : ↥P → ↥(shiftSet3 m),
        #(Finset.univ.filter fun sd : ZMod H.linFam.prime × ZMod H.linFam.prime =>
          H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun lam _ => (Finset.card_filter _ _).symm
  rw [hfib, Finset.mul_sum]
  calc ∑ σ : ↥P → Fin 3, m * ∑ lam : ↥P → ↥(shiftSet3 m),
          #(Finset.univ.filter fun sd : ZMod H.linFam.prime × ZMod H.linFam.prime =>
            H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0)
      = ∑ σ : ↥P → Fin 3, ∑ lam : ↥P → ↥(shiftSet3 m),
          m * #(Finset.univ.filter fun sd : ZMod H.linFam.prime × ZMod H.linFam.prime =>
            H.eval (σ, sd, lam) x + H.eval (σ, sd, lam) y + H.eval (σ, sd, lam) z = 0) :=
        Finset.sum_congr rfl fun σ _ => Finset.mul_sum _ _ _
    _ ≤ ∑ _σ : ↥P → Fin 3, ∑ _lam : ↥P → ↥(shiftSet3 m), 50 * H.linFam.prime ^ 2 :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun lam _ => hper σ lam
    _ = 50 * Fintype.card H.Seed := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ComposedPopHash.Seed,
          Fintype.card_prod, ZMod.card]
        ring

/-- **Expected bucket size under `ComposedPopHash`** (Lemma 4.4(ii), p. 22):
pulling `H` back through a modeling map `phi` with fiber size `≤ s` and `#popSet ≤ g * s` yields
average bucket load `≤ (65 * c + 4) * s` for every `a ∈ popSet`. -/
theorem ComposedPopHash.expected_bucket_le {Δ : ℝ} {g s c : ℕ} (hg : 1 ≤ g)
    {A P popSet : Finset ℝ} {phi : ℝ → ℝ} (H : ComposedPopHash Δ c g P)
    (hpop_sub : popSet ⊆ A) (hpop_img : ∀ a ∈ popSet, phi a ∈ P)
    (hpop_card : #popSet ≤ g * s)
    (hfiber : ∀ y ∈ P, #{a ∈ A | phi a = y} ≤ s)
    {a : ℝ} (ha : a ∈ popSet) :
    ∑ ω : H.Seed, #{b ∈ popSet | H.eval ω (phi b) = H.eval ω (phi a)} ≤
      (65 * c + 4) * s * Fintype.card H.Seed := by
  classical
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  have haP : phi a ∈ P := hpop_img a ha
  have hper : ∀ (σ : ↥P → Fin 3) (lam : ↥P → ↥(shiftSet3 g)),
      ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
        #{b ∈ popSet | H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)} ≤
        (65 * c + 4) * s * H.linFam.prime ^ 2 := by
    intro σ lam
    let σExt : ℝ → Fin 3 := fun x => if hx : x ∈ P then σ ⟨x, hx⟩ else 0
    set Ssame := popSet.filter fun b => H.evalInner σ (phi b) = H.evalInner σ (phi a)
    set Sdiff := popSet.filter fun b => H.evalInner σ (phi b) ≠ H.evalInner σ (phi a)
    have hsame_card : #Ssame ≤ 65 * c * s := by
      set B₁ := P.filter fun y => H.popHash.base (phi a) + ((σExt (phi a)).val : ℤ) =
        H.popHash.base y + ((σExt y).val : ℤ)
      have hB1 : #B₁ ≤ 65 * c := H.popHash.bucket_le σExt (phi a) haP
      have hfib : #Ssame = ∑ y ∈ B₁, #(Ssame.filter fun b => phi b = y) :=
        Finset.card_eq_sum_card_fiberwise fun b hb => by
          have hbP : phi b ∈ P := hpop_img b (mem_filter.mp hb).1
          refine mem_filter.mpr ⟨hbP, ?_⟩
          have heq := (mem_filter.mp hb).2
          simp only [σExt, haP, hbP, ↓reduceDIte]
          simp only [ComposedPopHash.evalInner, haP, hbP, ↓reduceDIte] at heq
          exact heq.symm
      rw [hfib]
      calc ∑ y ∈ B₁, #(Ssame.filter fun b => phi b = y)
          ≤ ∑ _y ∈ B₁, s := Finset.sum_le_sum fun y hy =>
            (card_le_card fun b hb =>
              mem_filter.mpr ⟨hpop_sub (mem_filter.mp (mem_filter.mp hb).1).1,
                (mem_filter.mp hb).2⟩).trans (hfiber y (mem_filter.mp hy).1)
        _ = #B₁ * s := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ 65 * c * s := Nat.mul_le_mul_right s hB1
    have hswap : ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
          #{b ∈ popSet | H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)} =
        (∑ b ∈ Ssame, #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
          H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)}) +
        (∑ b ∈ Sdiff, #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
          H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)}) := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not popSet
        (fun b => H.evalInner σ (phi b) = H.evalInner σ (phi a))]
    rw [hswap]
    have hpart1 : ∑ b ∈ Ssame, #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
          H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)} ≤
        65 * c * s * H.linFam.prime ^ 2 := by
      calc _ ≤ ∑ _b ∈ Ssame, H.linFam.prime ^ 2 := Finset.sum_le_sum fun _ _ =>
            (card_filter_le _ _).trans_eq (by
              simp only [card_univ, Fintype.card_prod, ZMod.card, sq])
        _ = #Ssame * H.linFam.prime ^ 2 := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ 65 * c * s * H.linFam.prime ^ 2 := Nat.mul_le_mul_right _ hsame_card
    have hpart2_mul : g * ∑ b ∈ Sdiff, #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
          H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)} ≤
        g * (4 * s * H.linFam.prime ^ 2) := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ Sdiff, g * #{sd : ZMod H.linFam.prime × ZMod H.linFam.prime |
            H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)}
          ≤ ∑ _b ∈ Sdiff, 4 * H.linFam.prime ^ 2 := Finset.sum_le_sum fun b hb => by
            have hbP : phi b ∈ P := hpop_img b (mem_filter.mp hb).1
            have hne : H.evalInner σ (phi b) ≠ H.evalInner σ (phi a) := (mem_filter.mp hb).2
            have hxb : |H.evalInner σ (phi b)| ≤ (H.popHash.bound : ℤ) := by
              simpa only [ComposedPopHash.evalInner, σExt, hbP, ↓reduceDIte] using
                H.popHash.abs_le σExt (phi b) hbP
            have hxa : |H.evalInner σ (phi a)| ≤ (H.popHash.bound : ℤ) := by
              simpa only [ComposedPopHash.evalInner, σExt, haP, ↓reduceDIte] using
                H.popHash.abs_le σExt (phi a) haP
            set d := (lam ⟨phi a, haP⟩).val - (lam ⟨phi b, hbP⟩).val
            have heq_f : (Finset.univ.filter fun sd : ZMod H.linFam.prime × ZMod H.linFam.prime =>
                H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)) =
              (Finset.univ.filter fun sd : ZMod H.linFam.prime × ZMod H.linFam.prime =>
                linearHash H.linFam.prime g sd (H.evalInner σ (phi b)) -
                linearHash H.linFam.prime g sd (H.evalInner σ (phi a)) = d) := by
              ext sd
              simp only [mem_filter, mem_univ, true_and, ComposedPopHash.eval,
                LinearHashFamily.eval, hbP, haP, ↓reduceDIte, d]
              constructor <;> intro h <;> linarith
            rw [heq_f]
            exact linearHash_sub_eq_const_le H.linFam.prime_isPrime H.linFam.four_mul_lt hg
              H.linFam.range_le hxb hxa hne d
        _ = #Sdiff * (4 * H.linFam.prime ^ 2) := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ (g * s) * (4 * H.linFam.prime ^ 2) :=
            Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hpop_card)
        _ = g * (4 * s * H.linFam.prime ^ 2) := by ring
    have hpart2 := Nat.le_of_mul_le_mul_left hpart2_mul (by omega)
    calc _ ≤ 65 * c * s * H.linFam.prime ^ 2 + 4 * s * H.linFam.prime ^ 2 :=
          Nat.add_le_add hpart1 hpart2
      _ = (65 * c + 4) * s * H.linFam.prime ^ 2 := by ring
  calc ∑ ω : H.Seed, #{b ∈ popSet | H.eval ω (phi b) = H.eval ω (phi a)}
      = ∑ σ : ↥P → Fin 3, ∑ lam : ↥P → ↥(shiftSet3 g),
          ∑ sd : ZMod H.linFam.prime × ZMod H.linFam.prime,
            #{b ∈ popSet | H.eval (σ, sd, lam) (phi b) = H.eval (σ, sd, lam) (phi a)} := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ _σ : ↥P → Fin 3, ∑ _lam : ↥P → ↥(shiftSet3 g),
          (65 * c + 4) * s * H.linFam.prime ^ 2 :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun lam _ => hper σ lam
    _ = (65 * c + 4) * s * Fintype.card H.Seed := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ComposedPopHash.Seed,
          Fintype.card_prod, ZMod.card]
        ring

/-! ### Lemma 4.4: Modeled Real 3SUM to Real Convolution 3SUM -/

/-- Bundled output of Lemma 4.4 ([FischerPolakSchmidt2026], pp. 22–23) on a `(g, s, c)`-modeled
Real 3SUM instance `A`. -/
structure ModeledConvReduction (g s c K t : ℕ) (A : Finset ℝ) where
  /-- Explicit candidate pairs covering all partially unpopular solutions. -/
  unpopPairs : Finset (ℝ × ℝ)
  /-- Count bound `K * (#unpopPairs) ^ 2 ≤ 81 * c * s ^ 4 * g ^ 4`. -/
  unpopPairs_card_le : K * (#unpopPairs) ^ 2 ≤ 81 * c * s ^ 4 * g ^ 4
  /-- Popular subset `A_P ⊆ A` (elements whose modeled image is popular). -/
  popSet : Finset ℝ
  /-- Containment `popSet ⊆ A`. -/
  popSet_subset : popSet ⊆ A
  /-- Every 3SUM solution in `A` is either covered by `unpopPairs` or lies in `popSet ^ 3`. -/
  solution_split : ∀ a ∈ A, ∀ b ∈ A, ∀ c' ∈ A, a + b + c' = 0 →
    (∃ p ∈ unpopPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A) ∨
    (a ∈ popSet ∧ b ∈ popSet ∧ c' ∈ popSet)
  /-- Finite randomness space `Ω` for the composed hash `h_ω = h₂ ∘ h₁ + λ`. -/
  seedType : Type
  /-- Finiteness of `seedType`. -/
  seedFintype : Fintype seedType
  /-- Nonemptiness of `seedType`. -/
  seedNonempty : Nonempty seedType
  /-- Composed integer hash `h_ω : ℝ → ℤ` landing in `[-(3 * g + 1), 3 * g + 1]` on `popSet`. -/
  hashFn : seedType → ℝ → ℤ
  /-- Range bound on `popSet`. -/
  hashFn_range : ∀ ω : seedType, ∀ a ∈ popSet,
    hashFn ω a ∈ Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1)
  /-- Bad elements under seed `ω`: elements whose bucket in `popSet` has size `≥ s * t`. -/
  badSet : seedType → Finset ℝ
  /-- Exact characterization of `badSet ω`. -/
  badSet_eq : ∀ ω : seedType, ∀ a : ℝ,
    a ∈ badSet ω ↔ a ∈ popSet ∧ s * t ≤ #{b ∈ popSet | hashFn ω b = hashFn ω a}
  /-- Completeness (i): every exact 3SUM triple in `popSet ^ 3` hashes to zero on at least a
  `1 / (27 * 25 ^ 3)` fraction of seeds. -/
  completeness : ∀ a ∈ popSet, ∀ b ∈ popSet, ∀ c' ∈ popSet, a + b + c' = 0 →
    @Fintype.card seedType seedFintype ≤
      (27 * 25 ^ 3) * #(@Finset.univ seedType seedFintype |>.filter fun ω =>
        hashFn ω a + hashFn ω b + hashFn ω c' = 0)
  /-- Expected bad-element bound (ii): average bad count over `Ω` is at most
  `(65 * c + 4) * g * s / t`. -/
  expected_bad_le : t * ∑ ω ∈ @Finset.univ seedType seedFintype, #(badSet ω) ≤
    (65 * c + 4) * g * s * @Fintype.card seedType seedFintype
  /-- Simultaneous completeness + Markov bad-count bound: at least a `1 / (2 * 27 * 25 ^ 3)`
  fraction of seeds preserve `(a, b, c)` AND keep
  `#(badSet ω) * t ≤ 2 * (27 * 25 ^ 3) * (65 * c + 4) * g * s`. -/
  joint_good_seed : ∀ a ∈ popSet, ∀ b ∈ popSet, ∀ c' ∈ popSet, a + b + c' = 0 →
    @Fintype.card seedType seedFintype ≤
      (2 * 27 * 25 ^ 3) * #(@Finset.univ seedType seedFintype |>.filter fun ω =>
        hashFn ω a + hashFn ω b + hashFn ω c' = 0 ∧
        #(badSet ω) * t ≤ 2 * (27 * 25 ^ 3) * (65 * c + 4) * g * s)

/-- Unpopular candidate-pair bound for Lemma 4.4 (Step 1): bounds the number of pairs covering
all 3SUM triples touching an unpopular subset `U` via approximate additive energy. -/
private theorem unpopular_pairs_bound {g s c K : ℕ} {A : Finset ℝ}
    (mod : RealModeling g s c A) {U : Finset ℝ}
    (hE : K * approxEnergy mod.delta (A.image mod.phi) U ≤ #(A.image mod.phi) ^ 3) :
    ∃ unpopPairs : Finset (ℝ × ℝ),
      K * (#unpopPairs) ^ 2 ≤ 81 * c * s ^ 4 * g ^ 4 ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c' ∈ A, a + b + c' = 0 →
        (mod.phi a ∈ U ∨ mod.phi b ∈ U ∨ mod.phi c' ∈ U) →
        ∃ p ∈ unpopPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A := by
  classical
  set X := A.image mod.phi
  set T := (X ×ˢ U ×ˢ X).filter fun (x, y, z) => |x + y + z| ≤ mod.delta
  have hT_card : #T = approxThreeSumCount mod.delta X U X := rfl
  set unpopPairs : Finset (ℝ × ℝ) :=
    T.biUnion fun (x, y, _) =>
      (A.filter fun a => mod.phi a = x) ×ˢ (A.filter fun b => mod.phi b = y)
  have hU_card : #unpopPairs ≤ #T * s ^ 2 := by
    refine card_biUnion_le.trans ?_
    calc ∑ t ∈ T, #((A.filter fun a => mod.phi a = t.1) ×ˢ (A.filter fun b => mod.phi b = t.2.1))
        ≤ ∑ _t ∈ T, s ^ 2 := Finset.sum_le_sum fun t ht => by
          have htX1 : t.1 ∈ X := (mem_product.mp (mem_filter.mp ht).1).1
          rw [card_product, sq]
          by_cases htX2 : t.2.1 ∈ X
          · exact Nat.mul_le_mul (mod.fiber_card_le _ htX1) (mod.fiber_card_le _ htX2)
          · have hemp : (A.filter fun b => mod.phi b = t.2.1) = ∅ := by
              ext b
              simp only [mem_filter, notMem_empty, iff_false]
              rintro ⟨hbA, hfb⟩
              exact htX2 (hfb ▸ mem_image_of_mem _ hbA)
            rw [hemp, card_empty, mul_zero]
            exact Nat.zero_le _
      _ = #T * s ^ 2 := by simp only [Finset.sum_const, smul_eq_mul]
  refine ⟨unpopPairs, ?_, ?_⟩
  · have hT_sq : K * (#T) ^ 2 ≤ 9 * c * g ^ 4 := by
      have h1 := Nat.mul_le_mul_left K
        (approxThreeSumCount_sq_le_energy mod.delta_nonneg mod.image_spaced (A := X) (B := U))
      calc K * (#T) ^ 2 ≤ 9 * c * #X * (K * approxEnergy mod.delta X U) := by
            rw [hT_card]
            linarith
        _ ≤ 9 * c * #X * (#X ^ 3) := Nat.mul_le_mul_left _ hE
        _ = 9 * c * #X ^ 4 := by ring
        _ ≤ 9 * c * g ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mod.image_card_le 4)
    calc K * (#unpopPairs) ^ 2
        ≤ K * (#T * s ^ 2) ^ 2 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hU_card 2)
      _ = (K * (#T) ^ 2) * s ^ 4 := by ring
      _ ≤ (9 * c * g ^ 4) * s ^ 4 := Nat.mul_le_mul_right _ hT_sq
      _ ≤ 81 * c * s ^ 4 * g ^ 4 := by
          rw [show (9 * c * g ^ 4) * s ^ 4 = 9 * (c * s ^ 4 * g ^ 4) by ring,
            show 81 * c * s ^ 4 * g ^ 4 = 81 * (c * s ^ 4 * g ^ 4) by ring]
          exact Nat.mul_le_mul_right _ (by decide)
  · intro a ha b hb c' hc' hsum hunpop
    have happrox : |mod.phi a + mod.phi b + mod.phi c'| ≤ mod.delta :=
      mod.threeSum_approx a ha b hb c' hc' hsum
    have hmem_of : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, u + v + w = 0 → mod.phi v ∈ U →
        |mod.phi u + mod.phi v + mod.phi w| ≤ mod.delta →
        ∃ p ∈ unpopPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A := by
      intro u hu v hv w hw huvw hvU happ
      refine ⟨(u, v), mem_biUnion.mpr ⟨(mod.phi u, mod.phi v, mod.phi w),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hu,
          mem_product.mpr ⟨hvU, mem_image_of_mem _ hw⟩⟩, happ⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨hu, rfl⟩, mem_filter.mpr ⟨hv, rfl⟩⟩⟩, hu, hv, ?_⟩
      have : -(u + v) = w := by linarith
      rw [this]
      exact hw
    rcases hunpop with haU | hbU | hcU
    · exact hmem_of b hb a ha c' hc' (by linarith) haU (by
        simpa only [show mod.phi b + mod.phi a + mod.phi c' =
          mod.phi a + mod.phi b + mod.phi c' by ring] using happrox)
    · exact hmem_of a ha b hb c' hc' hsum hbU happrox
    · exact hmem_of a ha c' hc' b hb (by linarith) hcU (by
        simpa only [show mod.phi a + mod.phi c' + mod.phi b =
          mod.phi a + mod.phi b + mod.phi c' by ring] using happrox)

/-- **Modeled Real 3SUM to Real Convolution 3SUM Hashing Stage** ([FischerPolakSchmidt2026],
Lemma 4.4, pp. 22–23): constructs a `ModeledConvReduction g s c K t A` for any `(g, s, c)`-modeled
instance `A` with `1 ≤ g, s`. -/
theorem exists_modeled_conv_reduction {g s c K t : ℕ}
    (hg : 1 ≤ g) (hs : 1 ≤ s)
    {A : Finset ℝ} (mod : RealModeling g s c A) :
    Nonempty (ModeledConvReduction g s c K t A) := by
  classical
  set X := A.image mod.phi
  obtain ⟨P, hP_sub, hPop, hE, _⟩ := exists_popular_unpopular_decomp mod.delta X K
  set U := X \ P
  have hPU : P ∪ U = X := Finset.union_sdiff_of_subset hP_sub
  obtain ⟨unpopPairs, hunpop_card, hunpop_cov⟩ := unpopular_pairs_bound mod hE
  have hP_sp : IsApproxSpaced mod.delta c P := mod.image_spaced.mono_subset hP_sub
  obtain ⟨h₁, _⟩ := exists_popularIntHash mod.delta_nonneg (C := 1) (t := c) (K := 4 * K)
    (by omega) hP_sp (fun x hx => by
      have h1 := hPop x hx
      have h2 : (#P) ^ 2 ≤ (#X) ^ 2 := Nat.pow_le_pow_left (card_le_card hP_sub) 2
      simpa only [Nat.cast_one, one_mul] using h2.trans h1)
  obtain ⟨F⟩ := exists_linearHashFamily h₁.bound g
  let H : ComposedPopHash mod.delta c g P := ⟨h₁, F⟩
  set popSet := A.filter fun a => mod.phi a ∈ P
  have hpop_sub : popSet ⊆ A := filter_subset _ _
  have hpop_img : ∀ a ∈ popSet, mod.phi a ∈ P := fun a ha => (mem_filter.mp ha).2
  have hpop_card : #popSet ≤ g * s := by
    have hfib : #popSet = ∑ x ∈ P, #(popSet.filter fun a => mod.phi a = x) :=
      Finset.card_eq_sum_card_fiberwise hpop_img
    rw [hfib]
    calc ∑ x ∈ P, #(popSet.filter fun a => mod.phi a = x)
        ≤ ∑ _x ∈ P, s := Finset.sum_le_sum fun x hx =>
          (card_le_card fun a ha =>
            mem_filter.mpr ⟨hpop_sub (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩).trans
              (mod.fiber_card_le x (hP_sub hx))
      _ = #P * s := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ g * s := Nat.mul_le_mul_right s ((card_le_card hP_sub).trans mod.image_card_le)
  let hFn (ω : H.Seed) (a : ℝ) : ℤ := H.eval ω (mod.phi a)
  let bad (ω : H.Seed) : Finset ℝ :=
    popSet.filter fun a => s * t ≤ #{b ∈ popSet | hFn ω b = hFn ω a}
  have hexp_bad : t * ∑ ω : H.Seed, #(bad ω) ≤ (65 * c + 4) * g * s * Fintype.card H.Seed := by
    have hmul : s * (t * ∑ ω : H.Seed, #(bad ω)) ≤
        s * ((65 * c + 4) * g * s * Fintype.card H.Seed) := by
      calc s * (t * ∑ ω : H.Seed, #(bad ω))
          = ∑ ω : H.Seed, #(bad ω) * (s * t) := by
            rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ ω : H.Seed, ∑ a ∈ popSet, #{b ∈ popSet | hFn ω b = hFn ω a} :=
            Finset.sum_le_sum fun ω _ =>
              (Finset.sum_const (s * t)).symm.le.trans
                ((Finset.sum_le_sum fun a ha => (mem_filter.mp ha).2).trans
                  (Finset.sum_le_sum_of_subset (filter_subset _ _)))
        _ = ∑ a ∈ popSet, ∑ ω : H.Seed, #{b ∈ popSet | hFn ω b = hFn ω a} := Finset.sum_comm
        _ ≤ ∑ _a ∈ popSet, (65 * c + 4) * s * Fintype.card H.Seed :=
            Finset.sum_le_sum fun a ha =>
              H.expected_bucket_le hg hpop_sub hpop_img hpop_card
                (fun y hy => mod.fiber_card_le y (hP_sub hy)) ha
        _ = #popSet * ((65 * c + 4) * s * Fintype.card H.Seed) := by
            simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ (g * s) * ((65 * c + 4) * s * Fintype.card H.Seed) :=
            Nat.mul_le_mul_right _ hpop_card
        _ = s * ((65 * c + 4) * g * s * Fintype.card H.Seed) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hcomp : ∀ a ∈ popSet, ∀ b ∈ popSet, ∀ c' ∈ popSet, a + b + c' = 0 →
      Fintype.card H.Seed ≤ (27 * 25 ^ 3) *
        #(Finset.univ.filter fun ω : H.Seed => hFn ω a + hFn ω b + hFn ω c' = 0) :=
    fun a ha b hb c' hc' hsum =>
      H.completeness (hpop_img a ha) (hpop_img b hb) (hpop_img c' hc')
        (mod.threeSum_approx a (hpop_sub ha) b (hpop_sub hb) c' (hpop_sub hc') hsum)
  exact ⟨{
    unpopPairs := unpopPairs
    unpopPairs_card_le := hunpop_card
    popSet := popSet
    popSet_subset := hpop_sub
    solution_split := fun a ha b hb c' hc' hsum => by
      by_cases hu : mod.phi a ∈ U ∨ mod.phi b ∈ U ∨ mod.phi c' ∈ U
      · exact Or.inl (hunpop_cov a ha b hb c' hc' hsum hu)
      · push Not at hu
        have inP : ∀ x ∈ A, mod.phi x ∉ U → x ∈ popSet := fun x hx hnot => by
          have hmem : mod.phi x ∈ P ∪ U := hPU ▸ mem_image_of_mem _ hx
          rcases mem_union.mp hmem with hP | hU
          · exact mem_filter.mpr ⟨hx, hP⟩
          · exact absurd hU hnot
        exact Or.inr ⟨inP a ha hu.1, inP b hb hu.2.1, inP c' hc' hu.2.2⟩
    seedType := H.Seed
    seedFintype := H.instFintypeSeed
    seedNonempty := H.instNonemptySeed
    hashFn := hFn
    hashFn_range := fun ω a ha => H.eval_range hg ω (hpop_img a ha)
    badSet := bad
    badSet_eq := fun ω a => by simp only [bad, mem_filter]
    completeness := hcomp
    expected_bad_le := hexp_bad
    joint_good_seed := fun a ha b hb c' hc' hsum => by
      have hm := markov_joint_hit_and_bound (fun ω => #(bad ω)) (C0 := 27 * 25 ^ 3)
        (B := (65 * c + 4) * g * s) (t := t) (by nlinarith)
        (hcomp a ha b hb c' hc' hsum) hexp_bad
      simpa only [mul_assoc] using hm
  }⟩

open Classical in
/-- Bucket-representative optional sequence built from a picker
`pick : ↥(Icc (-(3 * g + 1)) (3 * g + 1)) → Fin (s * t)` on the good elements
`good = popSet \ badSet ω`. -/
@[expose] noncomputable def goodBucketSeq {g s c K t : ℕ} {A : Finset ℝ}
    (red : ModeledConvReduction g s c K t A) (ω : red.seedType)
    (pick : ↥(Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1)) → Fin (s * t))
    (i : ℤ) : Option ℝ :=
  if hi : i ∈ Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1) then
    (((red.popSet \ red.badSet ω).filter fun a => red.hashFn ω a = i).sort (· ≤ ·))[
      (pick ⟨i, hi⟩).val]?
  else none

open Classical in
/-- **Lowering good popular buckets to canonical one-array Real Convolution 3SUM**
([FischerPolakSchmidt2026], Lemma 4.4, step 2(b), p. 23):
using three independent uniform bucket pickers `(pA, pB, pC)` lowers `good = popSet \ badSet ω`
into canonical `Cslib.Query.ThreeSum.HasRealConvolution` arrays of length `48 * g + 20` such that:
1. **Soundness:** every solution in any sampled convolution instance yields `HasFinsetThreeSum A`.
2. **Completeness:** every good exact solution `(a, b, c)` with `h_ω(a) + h_ω(b) + h_ω(c) = 0`
   survives in at least a `1 / (s * t) ^ 3` fraction of picker triples `(pA, pB, pC)`. -/
theorem goodBuckets_to_realConv {g s c K t : ℕ} {A : Finset ℝ}
    (red : ModeledConvReduction g s c K t A) (ω : red.seedType) :
    let Idx := ↥(Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1))
    let Pick := Idx → Fin (s * t)
    (∀ pA pB pC : Pick,
      HasRealConvolution (symmThreeConvToOneArray (3 * g + 1)
        (goodBucketSeq red ω pA) (goodBucketSeq red ω pB) (goodBucketSeq red ω pC)) →
      HasFinsetThreeSum A) ∧
    (∀ a ∈ red.popSet \ red.badSet ω, ∀ b ∈ red.popSet \ red.badSet ω,
      ∀ c' ∈ red.popSet \ red.badSet ω,
      a + b + c' = 0 → red.hashFn ω a + red.hashFn ω b + red.hashFn ω c' = 0 →
      Fintype.card (Pick × Pick × Pick) ≤
        (s * t) ^ 3 * #(Finset.univ.filter fun (pA, pB, pC) =>
          HasRealConvolution (symmThreeConvToOneArray (3 * g + 1)
            (goodBucketSeq red ω pA) (goodBucketSeq red ω pB)
            (goodBucketSeq red ω pC)))) := by
  set Idx := ↥(Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1))
  set Pick := Idx → Fin (s * t)
  set good := red.popSet \ red.badSet ω
  have hmem_seq : ∀ (p : Pick) (i : ℤ) (a : ℝ),
      goodBucketSeq red ω p i = some a → a ∈ A := by
    intro p i a ha
    unfold goodBucketSeq at ha
    split_ifs at ha with hi
    have hmemL : a ∈ (good.filter fun x => red.hashFn ω x = i).sort (· ≤ ·) :=
      List.mem_of_getElem? ha
    exact red.popSet_subset (mem_sdiff.mp (mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hmemL)).1).1
  refine ⟨fun pA pB pC hconv => ?_, fun a ha b hb c' hc' hsum hhash => ?_⟩
  · obtain ⟨i, _, j, _, k, _, _, a, b, c', hu, hv, hw, habc⟩ :=
      (hasSymmThreeRealConv_iff_hasRealConvolution (3 * g + 1) _ _ _).mpr hconv
    exact ⟨a, hmem_seq pA i a hu, b, hmem_seq pB j b hv, c', hmem_seq pC k c' hw, habc⟩
  · have hpos_of_good : ∀ x ∈ good,
        ∃ pos : Fin (s * t),
          ((good.filter fun u => red.hashFn ω u = red.hashFn ω x).sort (· ≤ ·))[pos.val]? =
            some x := fun x hx => by
      have hxpop : x ∈ red.popSet := (mem_sdiff.mp hx).1
      have hxnot : x ∉ red.badSet ω := (mem_sdiff.mp hx).2
      have hlt_st : #{u ∈ red.popSet | red.hashFn ω u = red.hashFn ω x} < s * t := by
        by_contra hge
        exact hxnot ((red.badSet_eq ω x).mpr ⟨hxpop, Nat.le_of_not_lt hge⟩)
      set B := good.filter fun u => red.hashFn ω u = red.hashFn ω x
      have hB_lt : #B < s * t :=
        (card_le_card fun u hu => mem_filter.mpr
          ⟨(mem_sdiff.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩).trans_lt hlt_st
      have hxL : x ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (mem_filter.mpr ⟨hx, rfl⟩)
      have hidx_lt : (B.sort (· ≤ ·)).idxOf x < (B.sort (· ≤ ·)).length :=
        List.idxOf_lt_length_iff.mpr hxL
      have hlen_eq : (B.sort (· ≤ ·)).length = #B := Finset.length_sort (· ≤ ·)
      refine ⟨⟨(B.sort (· ≤ ·)).idxOf x, by omega⟩, ?_⟩
      rw [List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf]
    obtain ⟨posA, hposA⟩ := hpos_of_good a ha
    obtain ⟨posB, hposB⟩ := hpos_of_good b hb
    obtain ⟨posC, hposC⟩ := hpos_of_good c' hc'
    set ia : Idx := ⟨red.hashFn ω a, red.hashFn_range ω a (mem_sdiff.mp ha).1⟩
    set ib : Idx := ⟨red.hashFn ω b, red.hashFn_range ω b (mem_sdiff.mp hb).1⟩
    set ic : Idx := ⟨red.hashFn ω c', red.hashFn_range ω c' (mem_sdiff.mp hc').1⟩
    set FA := Finset.univ.filter fun p : Pick => p ia = posA
    set FB := Finset.univ.filter fun p : Pick => p ib = posB
    set FC := Finset.univ.filter fun p : Pick => p ic = posC
    have hsub : FA ×ˢ FB ×ˢ FC ⊆ Finset.univ.filter fun (pA, pB, pC) =>
        HasRealConvolution (symmThreeConvToOneArray (3 * g + 1)
          (goodBucketSeq red ω pA) (goodBucketSeq red ω pB)
          (goodBucketSeq red ω pC)) := by
      rintro ⟨pA, pB, pC⟩ hp
      obtain ⟨hpA, hpBC⟩ := mem_product.mp hp
      obtain ⟨hpB, hpC⟩ := mem_product.mp hpBC
      refine mem_filter.mpr ⟨mem_univ _,
        (hasSymmThreeRealConv_iff_hasRealConvolution (3 * g + 1) _ _ _).mp ?_⟩
      refine ⟨ia.val, ia.property, ib.val, ib.property, ic.val, ic.property, hhash,
        a, b, c', ?_, ?_, ?_, hsum⟩
      · unfold goodBucketSeq; simp only [ia.property, ↓reduceDIte]
        have hpa : pA ⟨ia.val, ia.property⟩ = posA := (mem_filter.mp hpA).2
        rw [hpa]; exact hposA
      · unfold goodBucketSeq; simp only [ib.property, ↓reduceDIte]
        have hpb : pB ⟨ib.val, ib.property⟩ = posB := (mem_filter.mp hpB).2
        rw [hpb]; exact hposB
      · unfold goodBucketSeq; simp only [ic.property, ↓reduceDIte]
        have hpc : pC ⟨ic.val, ic.property⟩ = posC := (mem_filter.mp hpC).2
        rw [hpc]; exact hposC
    calc Fintype.card (Pick × Pick × Pick)
        = Fintype.card Pick * Fintype.card Pick * Fintype.card Pick := by
          simp only [Fintype.card_prod, mul_assoc]
      _ = ((s * t) * #FA) * ((s * t) * #FB) * ((s * t) * #FC) := by
          rw [← card_pi_filter_eval_eq ia posA, ← card_pi_filter_eval_eq ib posB,
            ← card_pi_filter_eval_eq ic posC]
      _ = (s * t) ^ 3 * #(FA ×ˢ FB ×ˢ FC) := by rw [card_product, card_product]; ring
      _ ≤ (s * t) ^ 3 * _ := Nat.mul_le_mul_left _ (card_le_card hsub)

/-! ### Supporting algebraic exponent inequalities for §4 (after Theorem 4.1, pp. 20, 24) -/

/-- **Supporting algebraic exponent inequalities for Stage 1** (a step of [FischerPolakSchmidt2026],
Theorem 4.1, pp. 20, 24; numerical inequalities on chosen work terms, not a comparison-addition
runtime bound): for real `ε ∈ (0, 1]` and `n ≥ 1`, setting `γ = ε / 100`, `δ = 4 * γ`, `β = ε / 8`,
and `α = ε ^ 2 / 5000`, every chosen Lemma 4.3 + Lemma 4.4 work term with `g = n ^ (1 - δ / 2)`
and `s = n ^ δ` is bounded by `n ^ (2 - α)`. -/
theorem realToConv_exponent_transfer {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {n : ℝ} (hn : 1 ≤ n) :
    let γ : ℝ := ε / 100
    let δ : ℝ := 4 * γ
    let β : ℝ := ε / 8
    let α : ℝ := ε ^ 2 / 5000
    let g : ℝ := n ^ (1 - δ / 2)
    let s : ℝ := n ^ δ
    0 < α ∧
    n ^ (2 - δ * γ / 2) ≤ n ^ (2 - α) ∧
    n ^ (2 - γ) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * g ^ (2 : ℝ) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (2 : ℝ) * g ^ (2 - β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (2 - ε + 4 * β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (1 + 4 * β)) ≤ n ^ (2 - α) := by
  dsimp only
  have hn0 : 0 ≤ n := by linarith
  have hpos : 0 < ε ^ 2 / 5000 := by positivity
  have collapse : ∀ (a b c : ℝ), n ^ a * (n ^ b) ^ c = n ^ (a + b * c) := fun a b c => by
    rw [← Real.rpow_mul hn0, ← Real.rpow_add (by linarith : 0 < n)]
  have collapse3 : ∀ (a b c d e : ℝ),
      n ^ a * ((n ^ b) ^ c * (n ^ d) ^ e) = n ^ (a + b * c + d * e) := fun a b c d e => by
    rw [← Real.rpow_mul hn0, ← Real.rpow_mul hn0,
      ← Real.rpow_add (by linarith : 0 < n), ← Real.rpow_add (by linarith : 0 < n), add_assoc]
  refine ⟨hpos,
    Real.rpow_le_rpow_of_exponent_le hn (by linarith),
    Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    by rw [collapse]; exact Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    by rw [collapse3]; exact Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    by rw [collapse3]; exact Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    by rw [collapse3]; exact Real.rpow_le_rpow_of_exponent_le hn (by nlinarith)⟩

/-! ### Inline Non-Vacuity Examples -/

private example :
    HasRealConvolution (symmThreeConvToOneArray 1
      (fun i => if i = 0 then some (0 : ℝ) else none)
      (fun i => if i = 0 then some (0 : ℝ) else none)
      (fun i => if i = 0 then some (0 : ℝ) else none)) :=
  (hasSymmThreeRealConv_iff_hasRealConvolution 1 _ _ _).mp
    ⟨0, by decide, 0, by decide, 0, by decide, by decide, 0, 0, 0,
      by simp, by simp, by simp, by norm_num⟩

private example :
    ¬HasRealConvolution (symmThreeConvToOneArray 1
      (fun _ => (none : Option ℝ)) (fun _ => none) (fun _ => none)) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hu, -⟩ :=
    (hasSymmThreeRealConv_iff_hasRealConvolution 1 _ _ _).mpr h
  cases hu

end Cslib.Algorithms.ThreeSum.RealToInt
