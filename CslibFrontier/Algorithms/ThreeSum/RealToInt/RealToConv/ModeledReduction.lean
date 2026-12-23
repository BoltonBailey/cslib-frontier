/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ComposedPopHash
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ConvBridge
public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv.ScaleSeparation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Finset.Markov
import Mathlib.Tactic.Positivity

/-!
# Modeled Real 3SUM to Real Convolution 3SUM Reduction (a step of Lemma 4.4 & §4 Exponents)

Formalizes a step of the Lemma 4.4 hashing and bucket-lowering stages (`unpopPairsOf`, `popSetOf`,
`modeledPopHashBound`, `ModeledConvReduction`, `exists_modeled_conv_reduction_of_pop`,
`exists_modeled_conv_reduction`, `goodBucketSeq`, `goodBuckets_to_realConv`) and supporting §4
algebraic exponent inequalities (`realToConv_exponent_transfer`) from [FischerPolakSchmidt2026]
(pp. 20, 22–24). This is a set-based combinatorial/probabilistic decomposition; no
comparison-addition or Real-RAM running time is proved here.

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.unpopPairsOf`,
  `Cslib.Algorithms.ThreeSum.RealToInt.popSetOf`,
  `Cslib.Algorithms.ThreeSum.RealToInt.modeledPopHashBound`: explicit Lemma 4.4 unpopular pair
  set, popular preimage, and Lemma 3.9 integer-hash magnitude bound.
* `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction`: Lemma 4.4 hashing data indexed by
  a `RealModeling` and popular image subset `P`.
* `Cslib.Algorithms.ThreeSum.RealToInt.goodBucketSeq`: bucket-representative optional sequence.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction.unpop_energy_le`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction.unpopPairs_card_le`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction.solution_split`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction.completeness`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction.expected_bad_le`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction.joint_good_seed`,
  `Cslib.Algorithms.ThreeSum.RealToInt.ModeledConvReduction.seed_card_le`: quantitative bounds,
  per-triple coverage, completeness, Markov bad-count, and seed-cardinality bounds.
* `Cslib.Algorithms.ThreeSum.RealToInt.exists_modeled_conv_reduction_of_pop`,
  `Cslib.Algorithms.ThreeSum.RealToInt.exists_modeled_conv_reduction`,
  `Cslib.Algorithms.ThreeSum.RealToInt.goodBuckets_to_realConv`: a step of Lemma 4.4 and
  good-bucket lowering to canonical `HasRealConvolution`.
* `Cslib.Algorithms.ThreeSum.RealToInt.realToConv_exponent_transfer`: supporting algebraic
  exponent inequalities (`2 - ε ↦ 2 - Ω((min ε (1 / D)) ^ 2)`, a step of Theorem 4.1, pp. 20, 24).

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

/-! ### A step of Lemma 4.4: Modeled Real 3SUM to Real Convolution 3SUM -/

open Classical in
/-- Explicit unpopular candidate pairs for a `(g, s, c)`-modeling `mod` and popular image subset
`P ⊆ A.image mod.phi` (Step 1 of Lemma 4.4, [FischerPolakSchmidt2026], p. 22): all pairs
`(a, b) ∈ A × A` whose modeled images extend to a `mod.delta`-approximate 3SUM triple with
`mod.phi b ∈ (A.image mod.phi) \ P`. -/
@[expose] noncomputable def unpopPairsOf {g s c : ℕ} {A : Finset ℝ}
    (mod : RealModeling g s c A) (P : Finset ℝ) : Finset (ℝ × ℝ) :=
  let X := A.image mod.phi
  let U := X \ P
  let T := (X ×ˢ U ×ˢ X).filter fun (x, y, z) => |x + y + z| ≤ mod.delta
  T.biUnion fun (x, y, _) =>
    (A.filter fun a => mod.phi a = x) ×ˢ (A.filter fun b => mod.phi b = y)

open Classical in
/-- Popular element subset `A_P = {a ∈ A | mod.phi a ∈ P}` induced by a modeling `mod` and
popular image subset `P`. -/
@[expose] noncomputable def popSetOf {g s c : ℕ} {A : Finset ℝ}
    (mod : RealModeling g s c A) (P : Finset ℝ) : Finset ℝ :=
  A.filter fun a => mod.phi a ∈ P

/-- Explicit Lemma 3.9 (`exists_popularIntHash`) integer-hash magnitude bound at `C = 1`,
spacing `c`, popularity parameter `4 * K`, and popular image cardinality `pCard`. -/
@[expose] def modeledPopHashBound (c K pCard : ℕ) : ℕ :=
  let t' := (2 * 1 + 1) * c
  let dMax := 4 * t' * (4 * K) +
    2 * (4 * t' * (4 * K) * (Nat.log 2 pCard + 1) ^ 2 + 1) * (Nat.log 2 pCard + 1) +
    2 * (Nat.log 2 1 + 1)
  10 * dMax * 2 ^ (5 * ((dMax + 1) * 14) ^ 3) + 2

private theorem modeledPopHashBound_mono {c K p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    modeledPopHashBound c K p₁ ≤ modeledPopHashBound c K p₂ := by
  unfold modeledPopHashBound
  dsimp only
  have hlog : Nat.log 2 p₁ + 1 ≤ Nat.log 2 p₂ + 1 := Nat.succ_le_succ (Nat.log_mono_right hp)
  have hd : 4 * ((2 * 1 + 1) * c) * (4 * K) +
      2 * (4 * ((2 * 1 + 1) * c) * (4 * K) * (Nat.log 2 p₁ + 1) ^ 2 + 1) * (Nat.log 2 p₁ + 1) +
      2 * (Nat.log 2 1 + 1) ≤
      4 * ((2 * 1 + 1) * c) * (4 * K) +
      2 * (4 * ((2 * 1 + 1) * c) * (4 * K) * (Nat.log 2 p₂ + 1) ^ 2 + 1) * (Nat.log 2 p₂ + 1) +
      2 * (Nat.log 2 1 + 1) := by
    refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 2)) 1)) hlog
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 10 hd)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 5
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right 14 (Nat.succ_le_succ hd)) 3)))) 2

/-- Bundled hashing data for a step of Lemma 4.4 ([FischerPolakSchmidt2026], pp. 22–23; set-based
decomposition and hashing stage, no comparison-addition runtime is proved), indexed by a
`(g, s, c)`-modeling `mod` of `A` and an explicit popular image subset `P ⊆ A.image mod.phi`. -/
structure ModeledConvReduction {g s c : ℕ} {A : Finset ℝ}
    (mod : RealModeling g s c A) (P : Finset ℝ) (K t : ℕ) where
  /-- Containment `P ⊆ A.image mod.phi`. -/
  popImg_subset : P ⊆ A.image mod.phi
  /-- Lemma 3.5 popularity of every `x ∈ P`. -/
  popImg_popular : ∀ x ∈ P, #(A.image mod.phi) ^ 2 ≤ 4 * K * approxRepTriple mod.delta P x
  /-- Strict Lemma 3.5 energy bound when `A.image mod.phi` is nonempty. -/
  unpop_energy_lt : (A.image mod.phi).Nonempty →
    K * approxEnergy mod.delta (A.image mod.phi) (A.image mod.phi \ P) < #(A.image mod.phi) ^ 3
  /-- Composed popular + linear hash family on `P`. -/
  hash : ComposedPopHash mod.delta c g P
  /-- Explicit Lemma 3.9 (`exists_popularIntHash`) inner-hash magnitude bound. -/
  popHash_bound_le : hash.popHash.bound ≤ modeledPopHashBound c K #P

open Classical in
/-- Explicit unpopular candidate pairs `unpopPairsOf mod P`. -/
@[expose] noncomputable def ModeledConvReduction.unpopPairs {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (_ : ModeledConvReduction mod P K t) :
    Finset (ℝ × ℝ) :=
  unpopPairsOf mod P

open Classical in
/-- Explicit popular subset `popSetOf mod P = {a ∈ A | mod.phi a ∈ P}`. -/
@[expose] noncomputable def ModeledConvReduction.popSet {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (_ : ModeledConvReduction mod P K t) :
    Finset ℝ :=
  popSetOf mod P

open Classical in
/-- Composed integer hash pulled back along `mod.phi`: `a ↦ red.hash.eval ω (mod.phi a)`. -/
@[expose] noncomputable def ModeledConvReduction.hashFn {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t)
    (ω : red.hash.Seed) (a : ℝ) : ℤ :=
  red.hash.eval ω (mod.phi a)

open Classical in
/-- Bad elements under seed `ω`: elements of `red.popSet` whose bucket has size `≥ s * t`. -/
@[expose] noncomputable def ModeledConvReduction.badSet {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t)
    (ω : red.hash.Seed) : Finset ℝ :=
  red.popSet.filter fun a => s * t ≤ #{b ∈ red.popSet | red.hashFn ω b = red.hashFn ω a}

/-- Containment `red.popSet ⊆ A`. -/
theorem ModeledConvReduction.popSet_subset {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t) :
    red.popSet ⊆ A :=
  filter_subset _ _

/-- Exact characterization of `red.badSet ω`. -/
theorem ModeledConvReduction.badSet_eq {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t)
    (ω : red.hash.Seed) (a : ℝ) :
    a ∈ red.badSet ω ↔
      a ∈ red.popSet ∧ s * t ≤ #{b ∈ red.popSet | red.hashFn ω b = red.hashFn ω a} :=
  mem_filter

/-- Lemma 3.5 approximate additive energy bound on `U = (A.image mod.phi) \ P`, derived from
`unpop_energy_lt`. -/
theorem ModeledConvReduction.unpop_energy_le {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t) :
    K * approxEnergy mod.delta (A.image mod.phi) (A.image mod.phi \ P) ≤
      #(A.image mod.phi) ^ 3 := by
  rcases (A.image mod.phi).eq_empty_or_nonempty with hemp | hne
  · simp only [hemp, approxEnergy, empty_sdiff, empty_product, filter_empty, card_empty, mul_zero,
      Nat.zero_le]
  · exact (red.unpop_energy_lt hne).le

/-- Count bound `K * (#red.unpopPairs) ^ 2 ≤ 81 * c * s ^ 4 * g ^ 4` via approximate energy. -/
theorem ModeledConvReduction.unpopPairs_card_le {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t) :
    K * (#red.unpopPairs) ^ 2 ≤ 81 * c * s ^ 4 * g ^ 4 := by
  classical
  set X := A.image mod.phi
  set U := X \ P
  set T := (X ×ˢ U ×ˢ X).filter fun (x, y, z) => |x + y + z| ≤ mod.delta
  have hfib_all : ∀ y : ℝ, #{a ∈ A | mod.phi a = y} ≤ s := fun y => by
    by_cases hy : y ∈ X
    · exact mod.fiber_card_le y hy
    · have hemp : A.filter (fun a => mod.phi a = y) = ∅ :=
        filter_eq_empty_iff.mpr fun a ha hfa => hy (hfa ▸ mem_image_of_mem _ ha)
      rw [hemp, card_empty]
      exact Nat.zero_le s
  have hU_card : #red.unpopPairs ≤ #T * s ^ 2 :=
    card_biUnion_le.trans <|
      (Finset.sum_le_card_nsmul T _ (s ^ 2) fun (x, y, _) _ => by
        rw [card_product, sq]
        exact Nat.mul_le_mul (hfib_all x) (hfib_all y)).trans_eq (smul_eq_mul _ _)
  have hT_sq : K * (#T) ^ 2 ≤ 9 * c * g ^ 4 :=
    ((Nat.mul_le_mul_left K (approxThreeSumCount_sq_le_energy mod.delta_nonneg
      mod.image_spaced (A := X) (B := U))).trans_eq (by ring)).trans <|
      ((Nat.mul_le_mul_left (9 * c * #X) red.unpop_energy_le).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mod.image_card_le 4))
  have h2 : K * (#red.unpopPairs) ^ 2 ≤ (9 * c * g ^ 4) * s ^ 4 :=
    ((Nat.mul_le_mul_left K (Nat.pow_le_pow_left hU_card 2)).trans_eq (by ring)).trans
      (Nat.mul_le_mul_right _ hT_sq)
  linarith [show (9 * c * g ^ 4) * s ^ 4 ≤ 81 * c * s ^ 4 * g ^ 4 by nlinarith]

/-- Per-triple solution split: every exact 3SUM triple `(a, b, c')` in `A` either has one of
`(a, b)`, `(b, a)`, `(a, c')` in `red.unpopPairs` or lies wholly in `red.popSet ^ 3`. -/
theorem ModeledConvReduction.solution_split {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t)
    {a b c' : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hc' : c' ∈ A) (hsum : a + b + c' = 0) :
    ((a, b) ∈ red.unpopPairs ∨ (b, a) ∈ red.unpopPairs ∨ (a, c') ∈ red.unpopPairs) ∨
    (a ∈ red.popSet ∧ b ∈ red.popSet ∧ c' ∈ red.popSet) := by
  classical
  set X := A.image mod.phi
  have hmem_of : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, u + v + w = 0 → mod.phi v ∈ X \ P →
      (u, v) ∈ red.unpopPairs := fun u hu v hv w hw huvw hvU =>
    mem_biUnion.mpr ⟨(mod.phi u, mod.phi v, mod.phi w),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hu,
        mem_product.mpr ⟨hvU, mem_image_of_mem _ hw⟩⟩, mod.threeSum_approx u hu v hv w hw huvw⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hu, rfl⟩, mem_filter.mpr ⟨hv, rfl⟩⟩⟩
  by_cases haU : mod.phi a ∈ X \ P
  · exact Or.inl (Or.inr (Or.inl (hmem_of b hb a ha c' hc' (by linarith) haU)))
  · by_cases hbU : mod.phi b ∈ X \ P
    · exact Or.inl (Or.inl (hmem_of a ha b hb c' hc' hsum hbU))
    · by_cases hcU : mod.phi c' ∈ X \ P
      · exact Or.inl (Or.inr (Or.inr (hmem_of a ha c' hc' b hb (by linarith) hcU)))
      · have inP : ∀ x ∈ A, mod.phi x ∉ X \ P → x ∈ red.popSet := fun x hx hnot =>
          mem_filter.mpr ⟨hx, by_contra fun hP => hnot (mem_sdiff.mpr ⟨mem_image_of_mem _ hx, hP⟩)⟩
        exact Or.inr ⟨inP a ha haU, inP b hb hbU, inP c' hc' hcU⟩

/-- Range bound of `red.hashFn` on `red.popSet`. -/
theorem ModeledConvReduction.hashFn_range {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t)
    (ω : red.hash.Seed) {a : ℝ} (ha : a ∈ red.popSet) :
    red.hashFn ω a ∈ Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1) :=
  red.hash.eval_range
    ((card_pos.mpr ⟨mod.phi a, mem_image_of_mem _ (red.popSet_subset ha)⟩).trans_le
      mod.image_card_le)
    ω (mem_filter.mp ha).2

/-- Completeness (i): every exact 3SUM triple in `red.popSet ^ 3` hashes to zero on at least a
`1 / (27 * 25 ^ 3)` fraction of seeds `ω : red.hash.Seed`. -/
theorem ModeledConvReduction.completeness {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t)
    {a b c' : ℝ} (ha : a ∈ red.popSet) (hb : b ∈ red.popSet) (hc' : c' ∈ red.popSet)
    (hsum : a + b + c' = 0) :
    Fintype.card red.hash.Seed ≤ (27 * 25 ^ 3) *
      #(Finset.univ.filter fun ω : red.hash.Seed =>
        red.hashFn ω a + red.hashFn ω b + red.hashFn ω c' = 0) :=
  red.hash.completeness (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc').2
    (mod.threeSum_approx a (red.popSet_subset ha) b (red.popSet_subset hb)
      c' (red.popSet_subset hc') hsum)

/-- Expected bad-element bound (ii): average bad count over `red.hash.Seed` is at most
`(65 * c + 4) * g * s / t`. -/
theorem ModeledConvReduction.expected_bad_le {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t) :
    t * ∑ ω : red.hash.Seed, #(red.badSet ω) ≤
      (65 * c + 4) * g * s * Fintype.card red.hash.Seed := by
  classical
  have hpop_img : ∀ a ∈ red.popSet, mod.phi a ∈ P := fun _ ha => (mem_filter.mp ha).2
  have hpop_card : #red.popSet ≤ g * s := by
    rw [Finset.card_eq_sum_card_fiberwise hpop_img]
    exact (Finset.sum_le_card_nsmul P _ s fun x hx =>
      (card_le_card fun _ ha => mem_filter.mpr ⟨red.popSet_subset (mem_filter.mp ha).1,
        (mem_filter.mp ha).2⟩).trans (mod.fiber_card_le x (red.popImg_subset hx))).trans <| by
      simpa only [smul_eq_mul] using
        Nat.mul_le_mul_right s ((card_le_card red.popImg_subset).trans mod.image_card_le)
  rcases red.popSet.eq_empty_or_nonempty with hemp | ⟨a₀, ha₀⟩
  · simp only [ModeledConvReduction.badSet, hemp, filter_empty, card_empty,
      Finset.sum_const_zero, mul_zero, Nat.zero_le]
  have hgs_pos : 0 < g * s := (card_pos.mpr ⟨a₀, ha₀⟩).trans_le hpop_card
  have hg : 1 ≤ g := Nat.pos_of_mul_pos_right hgs_pos
  have hs : 1 ≤ s := Nat.pos_of_mul_pos_left hgs_pos
  refine Nat.le_of_mul_le_mul_left (c := s) ?_ hs
  calc s * (t * ∑ ω : red.hash.Seed, #(red.badSet ω))
      = ∑ ω : red.hash.Seed, #(red.badSet ω) * (s * t) := by
        rw [← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ ω : red.hash.Seed, ∑ a ∈ red.popSet,
          #{b ∈ red.popSet | red.hashFn ω b = red.hashFn ω a} :=
        Finset.sum_le_sum fun ω _ => (Finset.card_nsmul_le_sum (red.badSet ω) _ (s * t)
          fun _ ha => (mem_filter.mp ha).2).trans (Finset.sum_le_sum_of_subset (filter_subset _ _))
    _ = ∑ a ∈ red.popSet, ∑ ω : red.hash.Seed,
          #{b ∈ red.popSet | red.hashFn ω b = red.hashFn ω a} := Finset.sum_comm
    _ ≤ (g * s) * ((65 * c + 4) * s * Fintype.card red.hash.Seed) :=
        (Finset.sum_le_card_nsmul red.popSet _ _ fun _ ha =>
          red.hash.expected_bucket_le hg red.popSet_subset hpop_img hpop_card
            (fun y hy => mod.fiber_card_le y (red.popImg_subset hy)) ha).trans
          (by simpa only [smul_eq_mul] using Nat.mul_le_mul_right _ hpop_card)
    _ = s * ((65 * c + 4) * g * s * Fintype.card red.hash.Seed) := by ring

/-- Simultaneous completeness + Markov bad-count bound on `red.hash.Seed`. -/
theorem ModeledConvReduction.joint_good_seed {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t)
    {a b c' : ℝ} (ha : a ∈ red.popSet) (hb : b ∈ red.popSet) (hc' : c' ∈ red.popSet)
    (hsum : a + b + c' = 0) :
    Fintype.card red.hash.Seed ≤ (2 * 27 * 25 ^ 3) *
      #(Finset.univ.filter fun ω : red.hash.Seed =>
        red.hashFn ω a + red.hashFn ω b + red.hashFn ω c' = 0 ∧
        #(red.badSet ω) * t ≤ 2 * (27 * 25 ^ 3) * (65 * c + 4) * g * s) := by
  simpa only [mul_assoc] using markov_joint_hit_and_bound (fun ω => #(red.badSet ω))
    (C0 := 27 * 25 ^ 3) (B := (65 * c + 4) * g * s) (t := t)
    (red.completeness ha hb hc' hsum) red.expected_bad_le

/-- Explicit upper bound on `Fintype.card red.hash.Seed` in terms of `g`, `c`, and `K`, combining
the retained Lemma 3.9 `popHash_bound_le` bound with Bertrand's prime bound
`LinearHashFamily.prime_le`. -/
theorem ModeledConvReduction.seed_card_le {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ} (red : ModeledConvReduction mod P K t) :
    Fintype.card red.hash.Seed ≤
      75 ^ g * (2 * max (4 * modeledPopHashBound c K g + 1) g) ^ 2 := by
  have : NeZero red.hash.linFam.prime := red.hash.linFam.instNeZero
  have hP_le : #P ≤ g := (card_le_card red.popImg_subset).trans mod.image_card_le
  have hp_le : red.hash.linFam.prime ≤ 2 * max (4 * modeledPopHashBound c K g + 1) g :=
    red.hash.linFam.prime_le.trans <| Nat.mul_le_mul_left 2 <|
      max_le_max_right g <| Nat.add_le_add_right
        (Nat.mul_le_mul_left 4 (red.popHash_bound_le.trans (modeledPopHashBound_mono hP_le))) 1
  have h3 : 3 ^ #P ≤ 3 ^ g := Nat.pow_le_pow_right (by decide) hP_le
  have h25 : (#(shiftSet3 g)) ^ #P ≤ 25 ^ g :=
    (Nat.pow_le_pow_left (card_shiftSet3_le g) #P).trans (Nat.pow_le_pow_right (by decide) hP_le)
  have hsq : red.hash.linFam.prime * red.hash.linFam.prime ≤
      (2 * max (4 * modeledPopHashBound c K g + 1) g) ^ 2 :=
    (sq red.hash.linFam.prime).symm ▸ Nat.pow_le_pow_left hp_le 2
  calc Fintype.card red.hash.Seed
      = 3 ^ #P * (red.hash.linFam.prime * red.hash.linFam.prime) * (#(shiftSet3 g)) ^ #P := by
        simp only [ComposedPopHash.Seed, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, ZMod.card]
        ring
    _ ≤ 3 ^ g * (2 * max (4 * modeledPopHashBound c K g + 1) g) ^ 2 * 25 ^ g :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 hsq) h25
    _ = 75 ^ g * (2 * max (4 * modeledPopHashBound c K g + 1) g) ^ 2 := by
        rw [show (75 : ℕ) ^ g = 3 ^ g * 25 ^ g by rw [← Nat.mul_pow]]
        ring

/-- **Modeled hashing stage for an explicit popular image subset** (a step of
[FischerPolakSchmidt2026], Lemma 4.4, pp. 22–23; set-based hashing stage, no comparison-addition
runtime is proved): given a `(g, s, c)`-modeling `mod` and popular subset `P ⊆ A.image mod.phi`
satisfying the Lemma 3.5 bounds, builds a `ModeledConvReduction mod P K t` retaining the explicit
Lemma 3.9 `modeledPopHashBound` and Bertrand prime bound. -/
theorem exists_modeled_conv_reduction_of_pop {g s c K t : ℕ}
    {A : Finset ℝ} (mod : RealModeling g s c A) {P : Finset ℝ}
    (hP_sub : P ⊆ A.image mod.phi)
    (hPop : ∀ x ∈ P, #(A.image mod.phi) ^ 2 ≤ 4 * K * approxRepTriple mod.delta P x)
    (hElt : (A.image mod.phi).Nonempty →
      K * approxEnergy mod.delta (A.image mod.phi) (A.image mod.phi \ P) <
        #(A.image mod.phi) ^ 3) :
    Nonempty (ModeledConvReduction mod P K t) := by
  classical
  obtain ⟨h₁, hh₁_bound⟩ := exists_popularIntHash mod.delta_nonneg (C := 1) (t := c) (K := 4 * K)
    (by omega) (mod.image_spaced.mono_subset hP_sub) (fun x hx => by
      simpa only [Nat.cast_one, one_mul] using
        (Nat.pow_le_pow_left (card_le_card hP_sub) 2).trans (hPop x hx))
  obtain ⟨F⟩ := exists_linearHashFamily h₁.bound g
  exact ⟨⟨hP_sub, hPop, hElt, ⟨h₁, F⟩, hh₁_bound⟩⟩

/-- **Modeled Real 3SUM to Real Convolution 3SUM Hashing Stage** (a step of
[FischerPolakSchmidt2026], Lemma 4.4, pp. 22–23; set-based hashing stage, no comparison-addition
runtime is proved): combines Lemma 3.5 (`exists_popular_unpopular_decomp`) with
`exists_modeled_conv_reduction_of_pop` to produce a popular image subset `P` and a
`ModeledConvReduction mod P K t`. -/
theorem exists_modeled_conv_reduction {g s c K t : ℕ}
    {A : Finset ℝ} (mod : RealModeling g s c A) :
    ∃ P : Finset ℝ, Nonempty (ModeledConvReduction mod P K t) := by
  obtain ⟨P, hP_sub, hPop, -, hElt⟩ :=
    exists_popular_unpopular_decomp mod.delta (A.image mod.phi) K
  exact ⟨P, exists_modeled_conv_reduction_of_pop mod hP_sub hPop hElt⟩

open Classical in
/-- Bucket-representative optional sequence built from a picker
`pick : ↥(Icc (-(3 * g + 1)) (3 * g + 1)) → Fin (s * t)` on the good elements
`good = popSet \ badSet ω`. -/
@[expose] noncomputable def goodBucketSeq {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ}
    (red : ModeledConvReduction mod P K t) (ω : red.hash.Seed)
    (pick : ↥(Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1)) → Fin (s * t))
    (i : ℤ) : Option ℝ :=
  if hi : i ∈ Finset.Icc (-(3 * g + 1 : ℤ)) (3 * g + 1) then
    (((red.popSet \ red.badSet ω).filter fun a => red.hashFn ω a = i).sort (· ≤ ·))[
      (pick ⟨i, hi⟩).val]?
  else none

open Classical in
/-- **Lowering good popular buckets to canonical one-array Real Convolution 3SUM**
(a step of [FischerPolakSchmidt2026], Lemma 4.4, step 2(b), p. 23; no runtime bound is proved):
using three independent uniform bucket pickers `(pA, pB, pC)` lowers `good = popSet \ badSet ω`
into canonical `Cslib.Query.ThreeSum.HasRealConvolution` arrays of length `48 * g + 20` such that:
1. **Soundness:** every solution in any sampled convolution instance yields `HasFinsetThreeSum A`.
2. **Completeness:** every good exact solution `(a, b, c)` with `h_ω(a) + h_ω(b) + h_ω(c) = 0`
   survives in at least a `1 / (s * t) ^ 3` fraction of picker triples `(pA, pB, pC)`. -/
theorem goodBuckets_to_realConv {g s c K t : ℕ} {A : Finset ℝ}
    {mod : RealModeling g s c A} {P : Finset ℝ}
    (red : ModeledConvReduction mod P K t) (ω : red.hash.Seed) :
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
      ⟨red.hashFn ω x, red.hashFn_range ω (mem_sdiff.mp hx).1⟩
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
      simp only [red.hashFn_range ω (mem_sdiff.mp hx).1, ↓reduceDIte, hp]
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
runtime bound): for real `ε > 0`, degree `D ≥ 1`, and `n ≥ 1`, setting
`ε₀ = min ε (1 / D)`, `γ = ε₀ / 100`, `δ = 4 * γ`, `β = ε₀ / 8`, and `α = δ * γ / 4`
(`= ε₀ ^ 2 / 10000`, leaving slack for integer scale-level count `L = ⌈1 / γ⌉₊`), every chosen
Lemma 4.3 + Lemma 4.4 work term with `g = n ^ (1 - δ / 2)` and `s = n ^ δ` (including the
degree-`D` Lemma 3.9 / LLL term `n ^ (3 * γ) * (g * g ^ (2 * β * D))`) is bounded by
`n ^ (2 - α)`. -/
theorem realToConv_exponent_transfer {ε D : ℝ} (hε0 : 0 < ε) (hD : 1 ≤ D)
    {n : ℝ} (hn : 1 ≤ n) :
    let ε₀ : ℝ := min ε (1 / D)
    let γ : ℝ := ε₀ / 100
    let δ : ℝ := 4 * γ
    let β : ℝ := ε₀ / 8
    let α : ℝ := δ * γ / 4
    let g : ℝ := n ^ (1 - δ / 2)
    let s : ℝ := n ^ δ
    0 < α ∧
    n ^ (2 - δ / (2 * (⌈1 / γ⌉₊ : ℝ))) ≤ n ^ (2 - α) ∧
    n ^ (2 - δ * γ / 2) ≤ n ^ (2 - α) ∧
    n ^ (2 - γ) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * g ^ (2 : ℝ) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (2 : ℝ) * g ^ (2 - β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (2 - ε + 4 * β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (s ^ (3 : ℝ) * g ^ (1 + 4 * β)) ≤ n ^ (2 - α) ∧
    n ^ (3 * γ) * (g * g ^ (2 * β * D)) ≤ n ^ (2 - α) := by
  dsimp only
  set ε₀ : ℝ := min ε (1 / D)
  have hD_pos : 0 < D := by linarith
  have hε₀_pos : 0 < ε₀ := lt_min hε0 (div_pos one_pos hD_pos)
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_right _ _).trans ((div_le_one hD_pos).mpr hD)
  have hε₀_D : ε₀ * D ≤ 1 := (le_div_iff₀ hD_pos).mp (min_le_right _ _)
  have hn0 : 0 ≤ n := by linarith
  have hn_pos : 0 < n := by linarith
  have collapse : ∀ (a b c : ℝ), n ^ a * (n ^ b) ^ c = n ^ (a + b * c) := fun a b c => by
    rw [← Real.rpow_mul hn0, ← Real.rpow_add hn_pos]
  have collapse3 : ∀ (a b c d e : ℝ),
      n ^ a * ((n ^ b) ^ c * (n ^ d) ^ e) = n ^ (a + b * c + d * e) := fun a b c d e => by
    rw [← Real.rpow_mul hn0, ← Real.rpow_mul hn0, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      add_assoc]
  have hceil : 4 * (ε₀ / 100) * (ε₀ / 100) / 4 ≤
      4 * (ε₀ / 100) / (2 * (⌈1 / (ε₀ / 100)⌉₊ : ℝ)) := by
    have hγ_pos : 0 < ε₀ / 100 := by positivity
    have hinv_ge : (1 : ℝ) ≤ 1 / (ε₀ / 100) := (one_le_div hγ_pos).mpr (by linarith)
    have hceil_lt : (⌈1 / (ε₀ / 100)⌉₊ : ℝ) < 2 / (ε₀ / 100) := by
      linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / (ε₀ / 100) by positivity),
        show 2 / (ε₀ / 100) = 1 / (ε₀ / 100) + 1 / (ε₀ / 100) by ring]
    have hceil_pos : (0 : ℝ) < (⌈1 / (ε₀ / 100)⌉₊ : ℝ) :=
      lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    rw [le_div_iff₀ (by positivity)]
    have hle := mul_le_mul_of_nonneg_left hceil_lt.le (by positivity : 0 ≤ (ε₀ / 100) ^ 2 * 2)
    have hsimp : (ε₀ / 100) ^ 2 * 2 * (2 / (ε₀ / 100)) = 4 * (ε₀ / 100) := by
      field_simp
      ring
    linarith [show 4 * (ε₀ / 100) * (ε₀ / 100) / 4 * (2 * (⌈1 / (ε₀ / 100)⌉₊ : ℝ)) =
      (ε₀ / 100) ^ 2 * 2 * (⌈1 / (ε₀ / 100)⌉₊ : ℝ) by ring]
  have hD_rew := collapse3 (3 * (ε₀ / 100)) (1 - 4 * (ε₀ / 100) / 2) 1
    (1 - 4 * (ε₀ / 100) / 2) (2 * (ε₀ / 8) * D)
  rw [Real.rpow_one] at hD_rew
  have hprod_nn : 0 ≤ (4 * (ε₀ / 100) / 2) * (2 * (ε₀ / 8) * D) := by positivity
  refine ⟨by positivity,
    Real.rpow_le_rpow_of_exponent_le hn (by linarith),
    Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    (collapse _ _ _).symm ▸ Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    (collapse3 _ _ _ _ _).symm ▸ Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    (collapse3 _ _ _ _ _).symm ▸ Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    (collapse3 _ _ _ _ _).symm ▸ Real.rpow_le_rpow_of_exponent_le hn (by nlinarith),
    hD_rew.symm ▸ Real.rpow_le_rpow_of_exponent_le hn (by nlinarith)⟩

/-! ### Inline Non-Vacuity & Boundary Witnesses -/

/-- Positive witness for `exists_modeled_conv_reduction` with nonempty `popSet`: on `A = {0}` with
`id` modeling and `K = 1`, Lemma 3.5's strict energy bound forces `P = {0}` and `red.popSet = {0}`,
with explicit `unpopPairs_card_le`, `popHash_bound_le`, and `seed_card_le` bounds. -/
private example :
    let A : Finset ℝ := {0}
    let mod : RealModeling 1 1 1 A :=
      { phi := id
        delta := 0
        delta_nonneg := le_rfl
        image_card_le := by simp [A]
        image_spaced := fun _ _ => (card_le_card (filter_subset _ _)).trans (by simp [A])
        fiber_card_le := fun _ _ => (card_le_card (filter_subset _ _)).trans (by simp [A])
        threeSum_approx := fun a _ b _ c' _ h => by simp only [id, h, abs_zero, le_rfl] }
    ∃ (P : Finset ℝ) (red : ModeledConvReduction mod P 1 1),
      (0 : ℝ) ∈ red.popSet ∧ red.popSet.Nonempty ∧
      1 * (#red.unpopPairs) ^ 2 ≤ 81 * 1 * 1 ^ 4 * 1 ^ 4 ∧
      red.hash.popHash.bound ≤ modeledPopHashBound 1 1 1 ∧
      Fintype.card red.hash.Seed ≤
        75 ^ 1 * (2 * max (4 * modeledPopHashBound 1 1 1 + 1) 1) ^ 2 := by
  classical
  intro A mod
  obtain ⟨P, ⟨red⟩⟩ := exists_modeled_conv_reduction (K := 1) (t := 1) mod
  have himg : A.image mod.phi = {0} := by simp [A, mod]
  have h0P : (0 : ℝ) ∈ P := by
    by_contra hnot
    have hsdiff : A.image mod.phi \ P = {0} := by
      rw [himg, sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hnot)]
    have hene : 1 ≤ approxEnergy mod.delta (A.image mod.phi) (A.image mod.phi \ P) := by
      refine card_pos.mpr ⟨((0, 0), (0, 0)), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨himg ▸ mem_singleton_self 0, himg ▸ mem_singleton_self 0⟩,
          mem_product.mpr ⟨hsdiff ▸ mem_singleton_self 0, hsdiff ▸ mem_singleton_self 0⟩⟩, ?_⟩⟩
      simp [mod]
    have hlt := red.unpop_energy_lt ⟨0, himg ▸ mem_singleton_self 0⟩
    have hcard1 : #(A.image mod.phi) = 1 := by rw [himg, card_singleton]
    rw [hcard1] at hlt
    omega
  have hPeq : P = {0} := Subset.antisymm (himg ▸ red.popImg_subset) (singleton_subset_iff.mpr h0P)
  have h0pop : (0 : ℝ) ∈ red.popSet := mem_filter.mpr ⟨mem_singleton_self 0, h0P⟩
  exact ⟨P, red, h0pop, ⟨0, h0pop⟩, red.unpopPairs_card_le,
    by simpa only [hPeq, card_singleton] using red.popHash_bound_le, red.seed_card_le⟩

/-- Negative witness: on `A = {1, -2, 10, -20}` with two disjoint 3SUM triples `(1, 1, -2)` and
`(10, 10, -20)`, a singleton peeking pair set `{(1, 1)}` is rejected both by the per-triple
`solution_split` condition (with `popSet = ∅`) and by the explicit `unpopPairsOf mod ∅`. -/
private example :
    let A : Finset ℝ := {1, -2, 10, -20}
    let mod : RealModeling 4 1 1 A :=
      { phi := id
        delta := 0
        delta_nonneg := le_rfl
        image_card_le := by
          refine card_image_le.trans ?_
          simp only [A]
          repeat rw [card_insert_of_notMem (by norm_num)]
          rw [card_singleton]
        image_spaced := fun x _ => by
          refine (card_le_card (t := {x}) fun y hy => ?_).trans_eq (card_singleton x)
          have hdist := (mem_filter.mp hy).2
          rw [abs_le] at hdist
          exact mem_singleton.mpr (by linarith)
        fiber_card_le := fun x _ =>
          (card_le_card (t := {x}) fun a ha => mem_singleton.mpr (mem_filter.mp ha).2).trans_eq
            (card_singleton x)
        threeSum_approx := fun a _ b _ c' _ h => by simp only [id, h, abs_zero, le_rfl] }
    (¬ ∀ a ∈ A, ∀ b ∈ A, ∀ c' ∈ A, a + b + c' = 0 →
      (((a, b) ∈ ({(1, 1)} : Finset (ℝ × ℝ)) ∨ (b, a) ∈ ({(1, 1)} : Finset (ℝ × ℝ)) ∨
        (a, c') ∈ ({(1, 1)} : Finset (ℝ × ℝ))) ∨
        (a ∈ (∅ : Finset ℝ) ∧ b ∈ (∅ : Finset ℝ) ∧ c' ∈ (∅ : Finset ℝ)))) ∧
    unpopPairsOf mod ∅ ≠ ({(1, 1)} : Finset (ℝ × ℝ)) := by
  classical
  intro A mod
  refine ⟨fun h => ?_, fun heq => ?_⟩
  · have h2 := h 10 (by simp [A]) 10 (by simp [A]) (-20) (by simp [A]) (by norm_num)
    simp only [mem_singleton, Prod.mk.injEq, notMem_empty, and_self, or_false] at h2
    rcases h2 with h1 | h1 | ⟨h1, _⟩ <;> norm_num at h1
  · have hmem : ((10 : ℝ), (10 : ℝ)) ∈ unpopPairsOf mod ∅ := by
      refine mem_biUnion.mpr ⟨(10, 10, -20), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image.mpr ⟨10, by simp [A], rfl⟩, mem_product.mpr
          ⟨mem_sdiff.mpr ⟨mem_image.mpr ⟨10, by simp [A], rfl⟩, notMem_empty _⟩,
            mem_image.mpr ⟨-20, by simp [A], rfl⟩⟩⟩, by norm_num [mod]⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨by simp [A], rfl⟩, mem_filter.mpr ⟨by simp [A], rfl⟩⟩⟩
    rw [heq, mem_singleton, Prod.mk.injEq] at hmem
    norm_num at hmem

/-- Positive witnesses for `realToConv_exponent_transfer` at `ε = 1, D = 9, n = 2` (exercising the
`D`-scaled LLL conjunct) and at `ε = 99 / 100, D = 1, n = 2` (verifying `⌈1 / γ⌉₊ = 102` and the
integer-level slack bound). -/
private example :
    let ε₀ : ℝ := min (1 : ℝ) (1 / 9)
    let γ : ℝ := ε₀ / 100
    let δ : ℝ := 4 * γ
    let β : ℝ := ε₀ / 8
    let α : ℝ := δ * γ / 4
    let g : ℝ := (2 : ℝ) ^ (1 - δ / 2)
    0 < α ∧
    (2 : ℝ) ^ (3 * γ) * (g * g ^ (2 * β * (9 : ℝ))) ≤ (2 : ℝ) ^ (2 - α) ∧
    (⌈1 / (min (99 / 100 : ℝ) (1 / 1) / 100)⌉₊ = 102) ∧
    (2 : ℝ) ^ (2 - 4 * (min (99 / 100 : ℝ) (1 / 1) / 100) / (2 * (102 : ℝ))) ≤
      (2 : ℝ) ^ (2 - 4 * (min (99 / 100 : ℝ) (1 / 1) / 100) *
        (min (99 / 100 : ℝ) (1 / 1) / 100) / 4) := by
  have hceil : ⌈1 / (min (99 / 100 : ℝ) (1 / 1) / 100)⌉₊ = 102 := by
    rw [show min (99 / 100 : ℝ) (1 / 1) = 99 / 100 by norm_num]
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  have h9 := realToConv_exponent_transfer (ε := 1) (D := 9) (by norm_num)
    (by norm_num) (n := 2) (by norm_num)
  have h99 := realToConv_exponent_transfer (ε := 99 / 100) (D := 1) (by norm_num)
    (by norm_num) (n := 2) (by norm_num)
  refine ⟨h9.1, h9.2.2.2.2.2.2.2.2, hceil, ?_⟩
  have h2 := h99.2.1
  rwa [hceil] at h2

end Cslib.Algorithms.ThreeSum.RealToInt
