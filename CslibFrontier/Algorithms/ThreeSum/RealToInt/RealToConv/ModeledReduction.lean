/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ConvBridge
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ScaleSeparation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ComposedPopHash
import CslibFrontier.Foundations.Data.Finset.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modeled Real 3SUM to Real Convolution 3SUM Reduction (Lemma 4.4 & §4 Exponent Inequalities)

Formalizes the Lemma 4.4 hashing and bucket-lowering stages (`ModeledConvReduction`,
`exists_modeled_conv_reduction`, `goodBucketSeq`, `goodBuckets_to_realConv`) and supporting §4
algebraic exponent inequalities (`realToConv_exponent_transfer`) from [FischerPolakSchmidt2026]
(pp. 20, 22–24).

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction`: Lemma 4.4 reduction data.
* `Cslib.Algorithms.ThreeSum.RealToInt.goodBucketSeq`: bucket-representative optional sequence.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.exists_modeled_conv_reduction`,
  `Cslib.Algorithms.ThreeSum.RealToInt.goodBuckets_to_realConv`: Lemma 4.4 reduction and
  good-bucket lowering to canonical `HasRealConvolution`.
* `Cslib.Algorithms.ThreeSum.RealToInt.realToConv_exponent_transfer`: supporting algebraic
  exponent inequalities (`2 - ε ↦ 2 - Ω(ε²)`, a step of Theorem 4.1, pp. 20, 24).

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §4 (Lemma 4.4 and Theorem 4.1, pp. 20, 22–24).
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
  rw [← card_univ, Finset.card_eq_sum_card_fiberwise (f := fun p : Idx → Fin m => p i₀)
    (t := Finset.univ) fun _ _ => mem_univ _]
  have heq : ∀ v : Fin m,
      #(Finset.univ.filter fun p : Idx → Fin m => p i₀ = v) =
      #(Finset.univ.filter fun p : Idx → Fin m => p i₀ = pos) := fun v =>
    Finset.card_bij (fun p _ => Function.update p i₀ pos)
      (fun _ _ => mem_filter.mpr ⟨mem_univ _, by simp⟩)
      (fun p₁ h₁ p₂ h₂ h => funext fun i => by
        by_cases hi : i = i₀
        · exact hi ▸ (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
        · simpa only [Function.update_of_ne hi] using congrFun h i)
      (fun q hq => ⟨Function.update q i₀ v, mem_filter.mpr ⟨mem_univ _, by simp⟩,
        by rw [Function.update_idem, Function.update_eq_self_iff.mpr (mem_filter.mp hq).2.symm]⟩)
  simp only [heq, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Finite Markov + union-bound lemma: if an event `Hit` holds on at least `1 / C0` of `Ω` and a
nonnegative statistic `val : Ω → ℕ` has average `≤ B / t`, then at least `1 / (2 * C0)` of `Ω`
satisfies BOTH `Hit` AND `val ω * t ≤ 2 * C0 * B`. -/
private theorem markov_joint_hit_and_bound {Ω : Type*} [Fintype Ω]
    {P : Ω → Prop} [DecidablePred P] (val : Ω → ℕ) {C0 B t : ℕ}
    (hhit : Fintype.card Ω ≤ C0 * #(Finset.univ.filter P))
    (hexp : t * ∑ ω : Ω, val ω ≤ B * Fintype.card Ω) :
    Fintype.card Ω ≤
      (2 * C0) * #(Finset.univ.filter fun ω : Ω => P ω ∧ val ω * t ≤ 2 * C0 * B) := by
  classical
  set Overflow := Finset.univ.filter fun ω : Ω => 2 * C0 * B < val ω * t
  have hover2 : 2 * C0 * #Overflow ≤ Fintype.card Ω := by
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · have hzero : Overflow = ∅ := Finset.filter_eq_empty_iff.mpr fun ω _ hgt => by
        have hle := (Nat.mul_le_mul_left t
          (Finset.single_le_sum (f := val) (fun _ _ => Nat.zero_le _) (mem_univ ω))).trans hexp
        rw [mul_comm] at hle
        omega
      simp only [hzero, card_empty, mul_zero, Nat.zero_le]
    · exact Nat.le_of_mul_le_mul_left
        ((show B * (2 * C0 * #Overflow) = (2 * C0 * B) * #Overflow by ring) ▸
          (Finset.mul_card_filter_le_sum Finset.univ _ (fun ω => val ω * t)
            fun _ _ h => Nat.le_of_lt h).trans
            ((Finset.sum_mul _ _ _).symm.trans (mul_comm _ t) ▸ hexp)) hB
  have hcard_le := (card_le_card (s := Finset.univ.filter P)
    (t := (Finset.univ.filter fun ω : Ω => P ω ∧ val ω * t ≤ 2 * C0 * B) ∪ Overflow)
    fun ω hω => (le_or_gt (val ω * t) (2 * C0 * B)).elim
      (fun hle => mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2, hle⟩))
      (fun hgt => mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hgt⟩))).trans (card_union_le _ _)
  nlinarith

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
  set unpopPairs : Finset (ℝ × ℝ) :=
    T.biUnion fun (x, y, _) =>
      (A.filter fun a => mod.phi a = x) ×ˢ (A.filter fun b => mod.phi b = y)
  have hfib_all : ∀ y : ℝ, #{a ∈ A | mod.phi a = y} ≤ s := fun y => by
    by_cases hy : y ∈ X
    · exact mod.fiber_card_le y hy
    · have hemp : A.filter (fun a => mod.phi a = y) = ∅ :=
        filter_eq_empty_iff.mpr fun a ha hfa => hy (hfa ▸ mem_image_of_mem _ ha)
      rw [hemp, card_empty]
      exact Nat.zero_le s
  have hU_card : #unpopPairs ≤ #T * s ^ 2 :=
    card_biUnion_le.trans <|
      (Finset.sum_le_card_nsmul T _ (s ^ 2) fun (x, y, _) _ => by
        rw [card_product, sq]
        exact Nat.mul_le_mul (hfib_all x) (hfib_all y)).trans_eq (smul_eq_mul _ _)
  refine ⟨unpopPairs, ?_, fun a ha b hb c' hc' hsum hunpop => ?_⟩
  · have hT_sq : K * (#T) ^ 2 ≤ 9 * c * g ^ 4 :=
      ((Nat.mul_le_mul_left K (approxThreeSumCount_sq_le_energy mod.delta_nonneg
        mod.image_spaced (A := X) (B := U))).trans_eq (by ring)).trans <|
        ((Nat.mul_le_mul_left (9 * c * #X) hE).trans_eq (by ring)).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mod.image_card_le 4))
    have h2 : K * (#unpopPairs) ^ 2 ≤ (9 * c * g ^ 4) * s ^ 4 :=
      ((Nat.mul_le_mul_left K (Nat.pow_le_pow_left hU_card 2)).trans_eq (by ring)).trans
        (Nat.mul_le_mul_right _ hT_sq)
    linarith [show (9 * c * g ^ 4) * s ^ 4 ≤ 81 * c * s ^ 4 * g ^ 4 by nlinarith]
  · have hmem_of : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, u + v + w = 0 → mod.phi v ∈ U →
        ∃ p ∈ unpopPairs, p.1 ∈ A ∧ p.2 ∈ A ∧ -(p.1 + p.2) ∈ A :=
      fun u hu v hv w hw huvw hvU =>
        ⟨(u, v), mem_biUnion.mpr ⟨(mod.phi u, mod.phi v, mod.phi w),
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hu,
            mem_product.mpr ⟨hvU, mem_image_of_mem _ hw⟩⟩, mod.threeSum_approx u hu v hv w hw huvw⟩,
          mem_product.mpr ⟨mem_filter.mpr ⟨hu, rfl⟩, mem_filter.mpr ⟨hv, rfl⟩⟩⟩, hu, hv,
          (show -(u + v) = w by linarith) ▸ hw⟩
    rcases hunpop with haU | hbU | hcU
    · exact hmem_of b hb a ha c' hc' (by linarith) haU
    · exact hmem_of a ha b hb c' hc' hsum hbU
    · exact hmem_of a ha c' hc' b hb (by linarith) hcU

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
  obtain ⟨unpopPairs, hunpop_card, hunpop_cov⟩ := unpopular_pairs_bound mod hE
  obtain ⟨h₁, _⟩ := exists_popularIntHash mod.delta_nonneg (C := 1) (t := c) (K := 4 * K)
    (by omega) (mod.image_spaced.mono_subset hP_sub) (fun x hx => by
      simpa only [Nat.cast_one, one_mul] using
        (Nat.pow_le_pow_left (card_le_card hP_sub) 2).trans (hPop x hx))
  obtain ⟨F⟩ := exists_linearHashFamily h₁.bound g
  let H : ComposedPopHash mod.delta c g P := ⟨h₁, F⟩
  set popSet := A.filter fun a => mod.phi a ∈ P
  have hpop_sub : popSet ⊆ A := filter_subset _ _
  have hpop_img : ∀ a ∈ popSet, mod.phi a ∈ P := fun _ ha => (mem_filter.mp ha).2
  have hpop_card : #popSet ≤ g * s := by
    rw [Finset.card_eq_sum_card_fiberwise hpop_img]
    exact (Finset.sum_le_card_nsmul P _ s fun x hx =>
      (card_le_card fun _ ha => mem_filter.mpr ⟨hpop_sub (mem_filter.mp ha).1,
        (mem_filter.mp ha).2⟩).trans (mod.fiber_card_le x (hP_sub hx))).trans <| by
      simpa only [smul_eq_mul] using
        Nat.mul_le_mul_right s ((card_le_card hP_sub).trans mod.image_card_le)
  let hFn (ω : H.Seed) (a : ℝ) : ℤ := H.eval ω (mod.phi a)
  let bad (ω : H.Seed) : Finset ℝ :=
    popSet.filter fun a => s * t ≤ #{b ∈ popSet | hFn ω b = hFn ω a}
  have hexp_bad : t * ∑ ω : H.Seed, #(bad ω) ≤ (65 * c + 4) * g * s * Fintype.card H.Seed := by
    refine Nat.le_of_mul_le_mul_left (c := s) ?_ (by omega)
    calc s * (t * ∑ ω : H.Seed, #(bad ω))
        = ∑ ω : H.Seed, #(bad ω) * (s * t) := by
          rw [← mul_assoc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ω : H.Seed, ∑ a ∈ popSet, #{b ∈ popSet | hFn ω b = hFn ω a} :=
          Finset.sum_le_sum fun ω _ => (Finset.card_nsmul_le_sum (bad ω) _ (s * t) fun _ ha =>
            (mem_filter.mp ha).2).trans (Finset.sum_le_sum_of_subset (filter_subset _ _))
      _ = ∑ a ∈ popSet, ∑ ω : H.Seed, #{b ∈ popSet | hFn ω b = hFn ω a} := Finset.sum_comm
      _ ≤ (g * s) * ((65 * c + 4) * s * Fintype.card H.Seed) :=
          (Finset.sum_le_card_nsmul popSet _ _ fun _ ha => H.expected_bucket_le hg hpop_sub
            hpop_img hpop_card (fun y hy => mod.fiber_card_le y (hP_sub hy)) ha).trans
            (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right _ hpop_card)
      _ = s * ((65 * c + 4) * g * s * Fintype.card H.Seed) := by ring
  have hcomp : ∀ a ∈ popSet, ∀ b ∈ popSet, ∀ c' ∈ popSet, a + b + c' = 0 →
      Fintype.card H.Seed ≤ (27 * 25 ^ 3) *
        #(Finset.univ.filter fun ω : H.Seed => hFn ω a + hFn ω b + hFn ω c' = 0) :=
    fun a ha b hb c' hc' hsum =>
      H.completeness (hpop_img a ha) (hpop_img b hb) (hpop_img c' hc')
        (mod.threeSum_approx a (hpop_sub ha) b (hpop_sub hb) c' (hpop_sub hc') hsum)
  refine ⟨⟨unpopPairs, hunpop_card, popSet, hpop_sub, fun a ha b hb c' hc' hsum => ?_,
    H.Seed, H.instFintypeSeed, H.instNonemptySeed, hFn,
    fun ω _ ha => H.eval_range hg ω (hpop_img _ ha), bad, fun _ _ => mem_filter, hcomp, hexp_bad,
    fun a ha b hb c' hc' hsum => by
      simpa only [mul_assoc] using markov_joint_hit_and_bound (fun ω => #(bad ω))
        (C0 := 27 * 25 ^ 3) (B := (65 * c + 4) * g * s) (t := t)
        (hcomp a ha b hb c' hc' hsum) hexp_bad⟩⟩
  by_cases hu : mod.phi a ∈ X \ P ∨ mod.phi b ∈ X \ P ∨ mod.phi c' ∈ X \ P
  · exact Or.inl (hunpop_cov a ha b hb c' hc' hsum hu)
  · push Not at hu
    have inP : ∀ x ∈ A, mod.phi x ∉ X \ P → x ∈ popSet := fun x hx hnot =>
      mem_filter.mpr ⟨hx, by_contra fun hP => hnot (mem_sdiff.mpr ⟨mem_image_of_mem _ hx, hP⟩)⟩
    exact Or.inr ⟨inP a ha hu.1, inP b hb hu.2.1, inP c' hc' hu.2.2⟩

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
  have hmem_seq : ∀ (p : Pick) (i : ℤ) (a : ℝ), goodBucketSeq red ω p i = some a → a ∈ A := by
    intro p i a ha
    unfold goodBucketSeq at ha
    split_ifs at ha with hi
    exact red.popSet_subset
      (mem_sdiff.mp (mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (List.mem_of_getElem? ha))).1).1
  refine ⟨fun pA pB pC hconv => ?_, fun a ha b hb c' hc' hsum hhash => ?_⟩
  · obtain ⟨i, _, j, _, k, _, _, a, b, c', hu, hv, hw, habc⟩ :=
      (hasSymmThreeRealConv_iff_hasRealConvolution (3 * g + 1) _ _ _).mpr hconv
    exact ⟨a, hmem_seq pA i a hu, b, hmem_seq pB j b hv, c', hmem_seq pC k c' hw, habc⟩
  · let mkIdx (x : ℝ) (hx : x ∈ good) : Idx :=
      ⟨red.hashFn ω x, red.hashFn_range ω x (mem_sdiff.mp hx).1⟩
    have hpick : ∀ x (hx : x ∈ good), ∃ pos : Fin (s * t), ∀ p : Pick,
        p (mkIdx x hx) = pos → goodBucketSeq red ω p (red.hashFn ω x) = some x := fun x hx => by
      have hlt_st : #{u ∈ red.popSet | red.hashFn ω u = red.hashFn ω x} < s * t :=
        lt_of_not_ge fun hge => (mem_sdiff.mp hx).2 ((red.badSet_eq ω x).mpr
          ⟨(mem_sdiff.mp hx).1, hge⟩)
      set B := good.filter fun u => red.hashFn ω u = red.hashFn ω x
      have hB_lt : #B < s * t := (card_le_card fun _ hu => mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_filter.mp hu).1).1, (mem_filter.mp hu).2⟩).trans_lt hlt_st
      have hidx_lt : (B.sort (· ≤ ·)).idxOf x < (B.sort (· ≤ ·)).length :=
        List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr (mem_filter.mpr ⟨hx, rfl⟩))
      have hidx_B : (B.sort (· ≤ ·)).idxOf x < #B :=
        (Finset.length_sort (s := B) (· ≤ ·)) ▸ hidx_lt
      refine ⟨⟨(B.sort (· ≤ ·)).idxOf x, hidx_B.trans hB_lt⟩, fun p hp => ?_⟩
      unfold goodBucketSeq
      dsimp only [mkIdx] at hp
      simp only [red.hashFn_range ω x (mem_sdiff.mp hx).1, ↓reduceDIte, hp]
      rw [List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf]
    obtain ⟨posA, hposA⟩ := hpick a ha
    obtain ⟨posB, hposB⟩ := hpick b hb
    obtain ⟨posC, hposC⟩ := hpick c' hc'
    set FA := Finset.univ.filter fun p : Pick => p (mkIdx a ha) = posA
    set FB := Finset.univ.filter fun p : Pick => p (mkIdx b hb) = posB
    set FC := Finset.univ.filter fun p : Pick => p (mkIdx c' hc') = posC
    have hsub : FA ×ˢ FB ×ˢ FC ⊆ Finset.univ.filter fun (pA, pB, pC) =>
        HasRealConvolution (symmThreeConvToOneArray (3 * g + 1)
          (goodBucketSeq red ω pA) (goodBucketSeq red ω pB)
          (goodBucketSeq red ω pC)) := fun ⟨pA, pB, pC⟩ hp => by
      obtain ⟨hpA, hpBC⟩ := mem_product.mp hp
      obtain ⟨hpB, hpC⟩ := mem_product.mp hpBC
      exact mem_filter.mpr ⟨mem_univ _,
        (hasSymmThreeRealConv_iff_hasRealConvolution (3 * g + 1) _ _ _).mp
          ⟨_, (mkIdx a ha).property, _, (mkIdx b hb).property, _, (mkIdx c' hc').property, hhash,
            a, b, c', hposA pA (mem_filter.mp hpA).2, hposB pB (mem_filter.mp hpB).2,
            hposC pC (mem_filter.mp hpC).2, hsum⟩⟩
    calc Fintype.card (Pick × Pick × Pick)
        = ((s * t) * #FA) * ((s * t) * #FB) * ((s * t) * #FC) := by
          rw [Fintype.card_prod, Fintype.card_prod, ← card_pi_filter_eval_eq (mkIdx a ha) posA,
            ← card_pi_filter_eval_eq (mkIdx b hb) posB,
            ← card_pi_filter_eval_eq (mkIdx c' hc') posC, mul_assoc]
      _ = (s * t) ^ 3 * #(FA ×ˢ FB ×ˢ FC) := by
          rw [card_product, card_product]
          ring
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
  have hn_pos : 0 < n := by linarith
  have collapse : ∀ (a b c : ℝ), n ^ a * (n ^ b) ^ c = n ^ (a + b * c) := fun a b c => by
    rw [← Real.rpow_mul hn0, ← Real.rpow_add hn_pos]
  have collapse3 : ∀ (a b c d e : ℝ),
      n ^ a * ((n ^ b) ^ c * (n ^ d) ^ e) = n ^ (a + b * c + d * e) := fun a b c d e => by
    rw [← Real.rpow_mul hn0, ← Real.rpow_mul hn0, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      add_assoc]
  refine ⟨by positivity,
    Real.rpow_le_rpow_of_exponent_le hn (by linarith),
    Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    (collapse _ _ _).symm ▸ Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    (collapse3 _ _ _ _ _).symm ▸ Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    (collapse3 _ _ _ _ _).symm ▸ Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    (collapse3 _ _ _ _ _).symm ▸ Real.rpow_le_rpow_of_exponent_le hn (by nlinarith)⟩

end Cslib.Algorithms.ThreeSum.RealToInt
