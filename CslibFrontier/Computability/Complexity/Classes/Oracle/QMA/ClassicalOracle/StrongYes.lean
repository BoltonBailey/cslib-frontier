/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.ClassicalOracle.OracleTask
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.Purification
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Sum
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Yes Instances for Spectral Forrelation (Lemma 7.3)

This module proves the strong-yes concentration theorem of [Bostanci, Haferkamp, Nirkhe, and
Zhandry][BostanciHaferkampNirkheZhandry2026], Section 7 (Lemma 7.3 / `lem:strong-instance`):

* **Good multisets (Claim 7.5):** a uniformly random `ℓ`-element multiset `S` avoids all
  nontrivial 2-, 4-, and 6-term XOR collisions except with probability at most `ℓ^6 / 2^n`.
* **Entrywise Hoeffding concentration (Claims 7.6–7.7):** conditioned on `S`, every entry of
  `M^{S, U}` concentrates around `M^S = E_U[M^{S, U}]` via
  `Cslib.Probability.HasBoundedDifferences`, transferring to all principal submatrices `M^{Δ, U}`
  (`Δ ⊆ S`).
* **PSD sandwich and good-`S` eigenvalue bounds (Claim 7.8):** sandwiches `M^S` between `A^S` and
  `B^S` via `1 - z ≤ e^{-z} ≤ 1 - z + z^2 / 2`, bounds `‖B^S_{[Δ]}‖ ≤ (1 + κ)/2 + v/ℓ`, and
  lower-bounds `⟨S|A^S|S⟩ ≥ (1 + 3κ)/2 - 15κ^2/4 - 5κ/ℓ` using the 15-matching bound on zero-sum
  6-tuples.
* **Flagship Lemma 7.3 (`strongWeight_not_isStrongYes_le`) and concrete specialization
  (`strongWeight_not_isStrongYes_concrete_le`):** at `κ = 1/10`, `ρ = 1/1000`, `500 ≤ ℓ`,
  `100 * v ≤ ℓ`, `(symIndicator s, strongUSet u)` is a `(57/100, 59/100, v)`-strong yes instance
  except with probability at most `ℓ^6 / 2^n + 2 ℓ^2 exp(-2^n / (2000000 ℓ^2))`.

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Section 7
-/

public section

namespace Cslib.Complexity.ClassicalOracleQMA

open Finset Matrix Cslib.BitString Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Quantum.CompressedOracle.SecondQuantization Cslib.Probability
open scoped BigOperators InnerProductSpace

/-! ### Good multisets and Claim 7.5 -/

section GoodMultisets

/-- Boolean support indicator of an `ℓ`-element multiset `s : Sym (BitString n) ℓ`. -/
@[expose] def symIndicator {n ℓ : ℕ} (s : Sym (BitString n) ℓ) (x : BitString n) : Bool :=
  decide (x ∈ s)

/-- Polarity-aligned `U` set associated with a table `u : BitString n → Bool` drawn from
`strongWeightU κ n ℓ s`: `y ∈ strongUSet u ↔ u y = false`, which occurs independently with
probability `1 - strongProb κ n ℓ s y = 1 - exp(-κ γ_y^{(S)}) / 2`
([BostanciHaferkampNirkheZhandry2026], Definition 7.2 / `def:def-of-strong-dist`). -/
@[expose] def strongUSet {n : ℕ} (u : BitString n → Bool) (y : BitString n) : Bool :=
  !u y

/-- A tuple `f : Fin ℓ → BitString n` is *good* if no nonempty subset of 2, 4, or 6 distinct
indices sums to `0^n` ([BostanciHaferkampNirkheZhandry2026], Section 7, proof of Lemma 7.3). -/
private def IsGoodTuple {n ℓ : ℕ} (f : Fin ℓ → BitString n) : Prop :=
  ∀ T : Finset (Fin ℓ), (T.card = 2 ∨ T.card = 4 ∨ T.card = 6) → ∑ i ∈ T, f i ≠ 0

/-- A multiset `s : Sym (BitString n) ℓ` is *good* if it is represented by a good tuple. -/
private def IsGoodSym {n ℓ : ℕ} (s : Sym (BitString n) ℓ) : Prop :=
  ∃ f : Fin ℓ → BitString n, tupleToSym f = s ∧ IsGoodTuple f

/-- Element membership in `tupleToSym f` is equivalent to lying in the range of `f`. -/
private theorem mem_tupleToSym_iff {n ℓ : ℕ} (f : Fin ℓ → BitString n) (x : BitString n) :
    x ∈ tupleToSym f ↔ ∃ i : Fin ℓ, f i = x := by
  have hcnt : fockOcc (tupleToSym f) x = (univ.filter fun i : Fin ℓ => f i = x).card := by
    have h := sum_tuple_eq_sum_fockOcc f (fun z => if z = x then (1 : ℕ) else 0)
    rw [Finset.sum_eq_single x] at h
    · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      simpa using h.symm
    · intro y _ hy
      simp [hy]
    · simp
  rw [← fockOcc_pos_iff_mem, hcnt, Finset.card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_univ, true_and]

private theorem IsGoodTuple.injective {n ℓ : ℕ} {f : Fin ℓ → BitString n} (hf : IsGoodTuple f) :
    Function.Injective f := by
  intro i j hij
  by_contra hne
  have hT : ({i, j} : Finset (Fin ℓ)).card = 2 := Finset.card_pair hne
  have hsum : ∑ k ∈ ({i, j} : Finset (Fin ℓ)), f k = 0 := by
    rw [Finset.sum_pair hne, hij, BitString.add_self]
  exact hf {i, j} (Or.inl hT) hsum

private theorem fockOcc_tupleToSym_of_injective {n ℓ : ℕ} {f : Fin ℓ → BitString n}
    (hf : Function.Injective f) (x : BitString n) :
    fockOcc (tupleToSym f) x = if x ∈ tupleToSym f then 1 else 0 := by
  have hcnt : fockOcc (tupleToSym f) x = (univ.filter fun i : Fin ℓ => f i = x).card := by
    have h := sum_tuple_eq_sum_fockOcc f (fun z => if z = x then (1 : ℕ) else 0)
    rw [Finset.sum_eq_single x] at h
    · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      simpa using h.symm
    · intro y _ hy
      simp [hy]
    · simp
  rw [hcnt]
  by_cases hx : x ∈ tupleToSym f
  · rw [ite_eq_left hx]
    obtain ⟨i, rfl⟩ := (mem_tupleToSym_iff f x).mp hx
    have heq : univ.filter (fun j : Fin ℓ => f j = f i) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hj => hf hj, fun hj => hj ▸ rfl⟩
    rw [heq, Finset.card_singleton]
  · rw [ite_eq_right hx, ← hcnt]
    exact fockOcc_eq_zero_iff_notMem.mpr hx

private theorem isGoodTuple_of_tupleToSym_eq {n ℓ : ℕ} {f g : Fin ℓ → BitString n}
    (hfg : tupleToSym f = tupleToSym g) (hf : IsGoodTuple f) :
    IsGoodTuple g := by
  have hfinj : Function.Injective f := hf.injective
  have hginj : Function.Injective g := by
    intro i j hij
    have hocc : fockOcc (tupleToSym g) (g i) ≤ 1 := by
      rw [← hfg, fockOcc_tupleToSym_of_injective hfinj]
      split_ifs <;> omega
    have hcnt : fockOcc (tupleToSym g) (g i) = (univ.filter fun k : Fin ℓ => g k = g i).card := by
      have h := sum_tuple_eq_sum_fockOcc g (fun z => if z = g i then (1 : ℕ) else 0)
      rw [Finset.sum_eq_single (g i)] at h
      · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        simpa using h.symm
      · intro y _ hy
        simp [hy]
      · simp
    rw [hcnt] at hocc
    by_contra hne
    have hsub : ({i, j} : Finset (Fin ℓ)) ⊆ univ.filter fun k : Fin ℓ => g k = g i := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hij]
    have h2 : 2 ≤ (univ.filter fun k : Fin ℓ => g k = g i).card :=
      (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
    omega
  have hmem (i : Fin ℓ) : ∃ j : Fin ℓ, f j = g i := by
    have hgi : g i ∈ tupleToSym f := hfg.symm ▸ (mem_tupleToSym_iff g (g i)).mpr ⟨i, rfl⟩
    exact (mem_tupleToSym_iff f (g i)).mp hgi
  choose σ hσ using hmem
  have hσinj : Function.Injective σ := fun i j hij =>
    hginj ((hσ i).symm.trans ((congrArg f hij).trans (hσ j)))
  intro T hT hsum
  have hmap : ∑ j ∈ T.map ⟨σ, hσinj⟩, f j = ∑ i ∈ T, g i := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => hσ i
  exact hf (T.map ⟨σ, hσinj⟩) (by simpa [Finset.card_map] using hT) (hmap.trans hsum)

private theorem isGoodSym_tupleToSym_iff {n ℓ : ℕ} (f : Fin ℓ → BitString n) :
    IsGoodSym (tupleToSym f) ↔ IsGoodTuple f :=
  ⟨fun ⟨_g, hg, hgood⟩ => isGoodTuple_of_tupleToSym_eq hg hgood, fun hf => ⟨f, rfl, hf⟩⟩

/-- For any nonempty subset `T` of indices, exactly `2^{n(ℓ - 1)}` tuples have `∑_{i ∈ T} f i = 0`.
-/
private theorem card_filter_sum_eq_zero_mul {n ℓ : ℕ} {T : Finset (Fin ℓ)} (hT : T.Nonempty) :
    (univ.filter fun f : Fin ℓ → BitString n => ∑ i ∈ T, f i = 0).card * 2 ^ n =
      (2 ^ n) ^ ℓ := by
  obtain ⟨i₀, hi₀⟩ := hT
  have hupd_sum (f : Fin ℓ → BitString n) (c : BitString n) :
      ∑ i ∈ T, Function.update f i₀ (f i₀ + c) i = (∑ i ∈ T, f i) + c := by
    rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ _ hi₀, Function.update_self]
    have hrest : ∑ i ∈ T.erase i₀, Function.update f i₀ (f i₀ + c) i = ∑ i ∈ T.erase i₀, f i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    rw [hrest, add_right_comm]
  have hfiber (c : BitString n) :
      (univ.filter fun f : Fin ℓ → BitString n => ∑ i ∈ T, f i = c).card =
        (univ.filter fun f : Fin ℓ → BitString n => ∑ i ∈ T, f i = 0).card := by
    refine Finset.card_bij (fun f _ => Function.update f i₀ (f i₀ + c)) ?_ ?_ ?_
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      rw [hupd_sum, hf, BitString.add_self]
    · intro f₁ _ f₂ _ heq
      funext i
      by_cases hi : i = i₀
      · rw [hi]
        have h0 := congrFun heq i₀
        simp only [Function.update_self] at h0
        have hadd := congrArg (· + c) h0
        simpa only [add_assoc, BitString.add_self, add_zero] using hadd
      · have h0 := congrFun heq i
        simpa only [Function.update_of_ne hi] using h0
    · intro g hg
      refine ⟨Function.update g i₀ (g i₀ + c), ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hg ⊢
        rw [hupd_sum, hg, zero_add]
      · funext i
        by_cases hi : i = i₀
        · rw [hi]
          simp [add_assoc]
        · simp [Function.update_of_ne hi]
  have hpart : ∑ c : BitString n,
      (univ.filter fun f : Fin ℓ → BitString n => ∑ i ∈ T, f i = c).card =
      Fintype.card (Fin ℓ → BitString n) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun f : Fin ℓ → BitString n =>
      ∑ i ∈ T, f i) (t := (univ : Finset (BitString n))) (fun _ _ => mem_univ _)]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hpart
  have hcard1 : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
  have hcard2 : Fintype.card (Fin ℓ → BitString n) = (2 ^ n) ^ ℓ := by simp [BitString]
  rw [hcard1, hcard2] at hpart
  linarith

private theorem choose_two_four_six_le (ℓ : ℕ) :
    Nat.choose ℓ 2 + Nat.choose ℓ 4 + Nat.choose ℓ 6 ≤ ℓ ^ 6 := by
  by_cases h0 : ℓ = 0
  · subst h0
    decide
  · have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero h0
    have h2 : Nat.choose ℓ 2 * 2 ≤ ℓ ^ 2 := by
      calc Nat.choose ℓ 2 * 2 = ℓ.descFactorial 2 := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num [Nat.factorial]; ring
        _ ≤ ℓ ^ 2 := Nat.descFactorial_le_pow ℓ 2
    have h4 : Nat.choose ℓ 4 * 24 ≤ ℓ ^ 4 := by
      calc Nat.choose ℓ 4 * 24 = ℓ.descFactorial 4 := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num [Nat.factorial]; ring
        _ ≤ ℓ ^ 4 := Nat.descFactorial_le_pow ℓ 4
    have h6 : Nat.choose ℓ 6 * 720 ≤ ℓ ^ 6 := by
      calc Nat.choose ℓ 6 * 720 = ℓ.descFactorial 6 := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; norm_num [Nat.factorial]; ring
        _ ≤ ℓ ^ 6 := Nat.descFactorial_le_pow ℓ 6
    have hp2 : ℓ ^ 2 ≤ ℓ ^ 6 := Nat.pow_le_pow_right hℓ1 (by norm_num)
    have hp4 : ℓ ^ 4 ≤ ℓ ^ 6 := Nat.pow_le_pow_right hℓ1 (by norm_num)
    omega

/-- **Claim 7.5**: under `strongWeightS n ℓ`, the probability that `S` is not good is at most
`ℓ^6 / 2^n` ([BostanciHaferkampNirkheZhandry2026], Claim 7.5). -/
private theorem sum_strongWeightS_not_isGoodSym_le (n ℓ : ℕ) :
    ∑ s : Sym (BitString n) ℓ,
      (by classical exact if ¬IsGoodSym s then strongWeightS n ℓ s else 0) ≤
      (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n := by
  classical
  have hbridge :
      ∑ s : Sym (BitString n) ℓ, (if ¬IsGoodSym s then strongWeightS n ℓ s else 0) =
        ((univ.filter fun f : Fin ℓ → BitString n => ¬IsGoodTuple f).card : ℝ) /
          ((2 : ℝ) ^ n) ^ ℓ := by
    have hcard :
        (univ.filter fun f : Fin ℓ → BitString n => ¬IsGoodTuple f).card =
          ∑ s : Sym (BitString n) ℓ, if ¬IsGoodSym s then (symFiber s).card else 0 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := tupleToSym)
        (t := (univ : Finset (Sym (BitString n) ℓ))) (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : IsGoodSym s
      · rw [ite_eq_right (not_not.mpr hs), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f hf hfs
        exact (mem_filter.mp hf).2 ((isGoodSym_tupleToSym_iff f).mp (hfs.symm ▸ hs))
      · rw [ite_eq_left hs]
        congr 1
        ext f
        simp only [mem_filter, mem_univ, true_and, mem_symFiber]
        exact ⟨And.right, fun h => ⟨by rwa [← isGoodSym_tupleToSym_iff, h], h⟩⟩
    rw [hcard, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : IsGoodSym s <;> simp [hs, strongWeightS]
  rw [hbridge]
  let badSets : Finset (Finset (Fin ℓ)) :=
    univ.filter fun T : Finset (Fin ℓ) => T.card = 2 ∨ T.card = 4 ∨ T.card = 6
  have hsub : (univ.filter fun f : Fin ℓ → BitString n => ¬IsGoodTuple f) ⊆
      badSets.biUnion fun T => univ.filter fun f : Fin ℓ → BitString n => ∑ i ∈ T, f i = 0 := by
    intro f hf
    simp only [mem_filter, mem_univ, true_and, IsGoodTuple, not_forall, not_not] at hf
    obtain ⟨T, hT, hsum⟩ := hf
    exact Finset.mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_univ _, hT⟩,
      mem_filter.mpr ⟨mem_univ _, hsum⟩⟩
  have hcard_badSets : badSets.card ≤ ℓ ^ 6 := by
    have hdisj : badSets =
        (univ.powersetCard 2 ∪ univ.powersetCard 4) ∪ univ.powersetCard 6 := by
      ext T
      simp only [badSets, mem_filter, mem_univ, true_and, mem_union, mem_powersetCard,
        subset_univ, or_assoc]
    rw [hdisj]
    calc ((univ.powersetCard 2 ∪ univ.powersetCard 4) ∪ univ.powersetCard 6).card
        ≤ (univ.powersetCard 2 ∪ univ.powersetCard 4).card + (univ.powersetCard 6).card :=
          Finset.card_union_le _ _
      _ ≤ (univ.powersetCard 2).card + (univ.powersetCard 4).card + (univ.powersetCard 6).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = Nat.choose ℓ 2 + Nat.choose ℓ 4 + Nat.choose ℓ 6 := by
          simp [Finset.card_powersetCard, Finset.card_univ]
      _ ≤ ℓ ^ 6 := choose_two_four_six_le ℓ
  have hnat : (univ.filter fun f : Fin ℓ → BitString n => ¬IsGoodTuple f).card * 2 ^ n ≤
      ℓ ^ 6 * (2 ^ n) ^ ℓ := by
    calc (univ.filter fun f : Fin ℓ → BitString n => ¬IsGoodTuple f).card * 2 ^ n
        ≤ (badSets.biUnion fun T =>
            univ.filter fun f : Fin ℓ → BitString n => ∑ i ∈ T, f i = 0).card * 2 ^ n :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ T ∈ badSets,
            (univ.filter fun f : Fin ℓ → BitString n => ∑ i ∈ T, f i = 0).card) * 2 ^ n :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ T ∈ badSets,
            (univ.filter fun f : Fin ℓ → BitString n => ∑ i ∈ T, f i = 0).card * 2 ^ n :=
          Finset.sum_mul _ _ _
      _ = ∑ _T ∈ badSets, (2 ^ n) ^ ℓ := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hcardT : T.card = 2 ∨ T.card = 4 ∨ T.card = 6 := (mem_filter.mp hT).2
          exact card_filter_sum_eq_zero_mul (Finset.card_pos.mp (by omega))
      _ = badSets.card * (2 ^ n) ^ ℓ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ℓ ^ 6 * (2 ^ n) ^ ℓ := Nat.mul_le_mul_right _ hcard_badSets
  have hreal : ((univ.filter fun f : Fin ℓ → BitString n => ¬IsGoodTuple f).card : ℝ) *
      (2 : ℝ) ^ n ≤ (ℓ : ℝ) ^ 6 * ((2 : ℝ) ^ n) ^ ℓ := by
    exact_mod_cast hnat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact hreal

end GoodMultisets

/-! ### Entrywise Hoeffding concentration and quadratic-form perturbation (Claims 7.6–7.7) -/

section EntryConcentration

/-- Single-bit Bernoulli `PMF Bool` matching `strongWeightU` at coordinate `y`. -/
private noncomputable def strongBitPMF {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (y : BitString n) : PMF Bool :=
  PMF.ofFintype
    (fun b => ENNReal.ofReal (if b then strongProb κ n ℓ s y else 1 - strongProb κ n ℓ s y))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (strongProb_nonneg κ n ℓ s y)
        (by linarith [strongProb_le_one hκ n ℓ s y]), add_sub_cancel, ENNReal.ofReal_one])

/-- Product `PMF` on `BitString n → Bool` whose real masses equal `strongWeightU κ n ℓ s`. -/
private noncomputable def strongPMFU {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) : PMF (BitString n → Bool) :=
  Cslib.Probability.PMF.pi (strongBitPMF hκ n ℓ s)

private theorem strongPMFU_toReal {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ)
    (u : BitString n → Bool) :
    (strongPMFU hκ n ℓ s u).toReal = strongWeightU κ n ℓ s u := by
  rw [strongPMFU, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun y _ => ?_
  change (ENNReal.ofReal
    (if u y then strongProb κ n ℓ s y else 1 - strongProb κ n ℓ s y)).toReal = _
  rw [ENNReal.toReal_ofReal]
  split_ifs
  · exact strongProb_nonneg κ n ℓ s y
  · linarith [strongProb_le_one hκ n ℓ s y]

/-- Real `(x, x')` entry of `H^{⊗ n} Π_{strongUSet u} H^{⊗ n}`. -/
private noncomputable def forrelationEntryReal {n : ℕ} (x x' : BitString n)
    (u : BitString n → Bool) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ y : BitString n, (if !u y then (1 : ℝ) else 0) * signVal ((x + x') ⬝ᵥ y)

/-- Expected real `(x, x')` entry of `H^{⊗ n} Π_{strongUSet u} H^{⊗ n}` over `u ~ strongWeightU`. -/
private noncomputable def expectedEntryReal (κ : ℝ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ)
    (x x' : BitString n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ y : BitString n, (1 - strongProb κ n ℓ s y) * signVal ((x + x') ⬝ᵥ y)

/-- Expected matrix `M^s = E_U[M^{s, U}] = Π_s H^{⊗ n} Diag(1 - p_y) H^{⊗ n} Π_s`. -/
private noncomputable def expectedForrelationMatrix (κ : ℝ) (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) : Matrix (BitString n) (BitString n) ℂ :=
  indicatorProj (symIndicator s) *
    (hadamardN n * diagonal (fun y => ((1 - strongProb κ n ℓ s y : ℝ) : ℂ)) * hadamardN n) *
    indicatorProj (symIndicator s)

private theorem expectedForrelationMatrix_apply (κ : ℝ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ)
    (x x' : BitString n) :
    expectedForrelationMatrix κ n ℓ s x x' =
      if symIndicator s x && symIndicator s x' then
        (expectedEntryReal κ n ℓ s x x' : ℂ)
      else 0 := by
  simp only [expectedForrelationMatrix, indicatorProj, diagonal_mul, mul_diagonal]
  rw [hadamardN_mul_diagonal_mul_hadamardN_apply]
  cases symIndicator s x <;> cases symIndicator s x' <;> simp [expectedEntryReal]

private theorem hasBoundedDifferences_forrelationEntryReal {n : ℕ} (x x' : BitString n) :
    HasBoundedDifferences (forrelationEntryReal x x') (fun _ : BitString n => ((2 : ℝ) ^ n)⁻¹) := by
  have h := hasBoundedDifferences_sum (ι := BitString n) (α := fun _ => Bool)
    (score := fun y b =>
      ((2 : ℝ) ^ n)⁻¹ * ((if !b then (1 : ℝ) else 0) * signVal ((x + x') ⬝ᵥ y)))
    (c := fun _ => ((2 : ℝ) ^ n)⁻¹) (fun y a b => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [← sub_mul, abs_mul]
      have hsign : |signVal ((x + x') ⬝ᵥ y)| = 1 := by
        cases (x + x') ⬝ᵥ y <;> simp [signVal]
      rw [hsign, mul_one]
      cases a <;> cases b <;> norm_num)
  have heq : (fun u : BitString n → Bool =>
      ∑ y : BitString n,
        ((2 : ℝ) ^ n)⁻¹ * ((if !u y then (1 : ℝ) else 0) * signVal ((x + x') ⬝ᵥ y))) =
      forrelationEntryReal x x' := by
    funext u
    rw [forrelationEntryReal, Finset.mul_sum]
  rwa [heq] at h

private theorem mean_forrelationEntryReal {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ)
    (x x' : BitString n) :
    ∑ u : BitString n → Bool,
      (Cslib.Probability.PMF.pi (strongBitPMF hκ n ℓ s) u).toReal * forrelationEntryReal x x' u =
      expectedEntryReal κ n ℓ s x x' := by
  have hterm (u : BitString n → Bool) :
      forrelationEntryReal x x' u =
        ∑ y : BitString n,
          ((2 : ℝ) ^ n)⁻¹ * ((if !u y then (1 : ℝ) else 0) * signVal ((x + x') ⬝ᵥ y)) := by
    rw [forrelationEntryReal, Finset.mul_sum]
  simp_rw [hterm]
  rw [Cslib.Probability.PMF.sum_pi_mul_sum
    (score := fun (y : BitString n) (b : Bool) =>
      ((2 : ℝ) ^ n)⁻¹ * ((if !b then (1 : ℝ) else 0) * signVal ((x + x') ⬝ᵥ y))),
    expectedEntryReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool]
  change (ENNReal.ofReal (strongProb κ n ℓ s y)).toReal * _ +
      (ENNReal.ofReal (1 - strongProb κ n ℓ s y)).toReal * _ = _
  rw [ENNReal.toReal_ofReal (strongProb_nonneg κ n ℓ s y),
    ENNReal.toReal_ofReal (by linarith [strongProb_le_one hκ n ℓ s y])]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, Bool.not_false,
    one_mul, zero_add]
  ring

/-- Single-entry Hoeffding deviation bound for `(x, x')` under `strongWeightU`. -/
private theorem sum_strongWeightU_entry_dev_le {κ ρ' : ℝ} (hκ : 0 ≤ κ) (hρ' : 0 ≤ ρ') (n ℓ : ℕ)
    (s : Sym (BitString n) ℓ) (x x' : BitString n) :
    ∑ u : BitString n → Bool,
      (if ρ' ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| then
        strongWeightU κ n ℓ s u else 0) ≤
      2 * Real.exp (-(ρ' ^ 2 * (2 : ℝ) ^ n / 2)) := by
  have hsum_c : ∑ _y : BitString n, (((2 : ℝ) ^ n)⁻¹) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast
    field_simp [hpos]
  have hbd := (hasBoundedDifferences_forrelationEntryReal x x').pi_abs_sub_mean_ge
    (strongBitPMF hκ n ℓ s) (by rw [hsum_c]; positivity) hρ'
  rw [mean_forrelationEntryReal hκ n ℓ s x x',
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hbd
  have hlhs :
      ∑ u : BitString n → Bool,
        (if ρ' ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| then
          strongWeightU κ n ℓ s u else 0) =
      ∑ u : BitString n → Bool,
        if u ∈ {u | ρ' ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'|} then
          (Cslib.Probability.PMF.pi (strongBitPMF hκ n ℓ s) u).toReal else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Set.mem_ofPred_eq]
    rw [← strongPMFU_toReal hκ n ℓ s u, strongPMFU]
  rw [hlhs]
  refine hbd.trans ?_
  rw [hsum_c]
  have hexp : -2 * ρ' ^ 2 / ((2 : ℝ) ^ n)⁻¹ ≤ -(ρ' ^ 2 * (2 : ℝ) ^ n / 2) := by
    rw [div_inv_eq_mul]
    nlinarith [sq_nonneg ρ', pow_pos (by norm_num : (0 : ℝ) < 2) n]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)

/-- **Claim 7.6**: union-bounded entrywise Hoeffding concentration over all pairs `(x, x') ∈ s × s`
([BostanciHaferkampNirkheZhandry2026], Claim 7.6 / `claim:expectedMentries`). -/
private theorem sum_strongWeightU_exists_entry_dev_le {κ ρ' : ℝ} (hκ : 0 ≤ κ) (hρ' : 0 ≤ ρ')
    (n ℓ : ℕ) (s : Sym (BitString n) ℓ) :
    ∑ u : BitString n → Bool,
      (by classical exact
        if ∃ x ∈ s, ∃ x' ∈ s,
            ρ' ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| then
          strongWeightU κ n ℓ s u
        else 0) ≤
      2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ' ^ 2 * (2 : ℝ) ^ n / 2)) := by
  classical
  let Sfin : Finset (BitString n) := (s : Multiset (BitString n)).toFinset
  have hSfin_card : Sfin.card ≤ ℓ := by
    calc Sfin.card ≤ Multiset.card (s : Multiset (BitString n)) := Multiset.toFinset_card_le _
      _ = ℓ := Sym.card_coe
  let g : BitString n → BitString n → (BitString n → Bool) → ℝ := fun x x' u =>
    if ρ' ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| then
      strongWeightU κ n ℓ s u else 0
  have hg_nn (x x' : BitString n) (u : BitString n → Bool) : 0 ≤ g x x' u := by
    by_cases h : ρ' ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'|
    · simp [g, h, strongWeightU_nonneg hκ]
    · simp [g, h]
  have hpoint (u : BitString n → Bool) :
      (if ∃ x ∈ s, ∃ x' ∈ s,
            ρ' ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| then
          strongWeightU κ n ℓ s u else 0) ≤
        ∑ x ∈ Sfin, ∑ x' ∈ Sfin, g x x' u := by
    by_cases h : ∃ x ∈ s, ∃ x' ∈ s,
        ρ' ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'|
    · rw [ite_eq_left h]
      obtain ⟨x, hx, x', hx', hdev⟩ := h
      have hxS : x ∈ Sfin := Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr hx)
      have hx'S : x' ∈ Sfin := Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr hx')
      calc strongWeightU κ n ℓ s u
          = g x x' u := by simp [g, hdev]
        _ ≤ ∑ y' ∈ Sfin, g x y' u := Finset.single_le_sum (fun y' _ => hg_nn x y' u) hx'S
        _ ≤ ∑ y ∈ Sfin, ∑ y' ∈ Sfin, g y y' u :=
            Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun y' _ => hg_nn y y' u) hxS
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun y' _ => hg_nn y y' u
  calc ∑ u : BitString n → Bool,
        (if ∃ x ∈ s, ∃ x' ∈ s,
            ρ' ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| then
          strongWeightU κ n ℓ s u else 0)
      ≤ ∑ u : BitString n → Bool, ∑ x ∈ Sfin, ∑ x' ∈ Sfin, g x x' u :=
        Finset.sum_le_sum fun u _ => hpoint u
    _ = ∑ x ∈ Sfin, ∑ x' ∈ Sfin, ∑ u : BitString n → Bool, g x x' u := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ ∑ _x ∈ Sfin, ∑ _x' ∈ Sfin, 2 * Real.exp (-(ρ' ^ 2 * (2 : ℝ) ^ n / 2)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
          sum_strongWeightU_entry_dev_le hκ hρ' n ℓ s x x'
    _ = (Sfin.card : ℝ) ^ 2 * (2 * Real.exp (-(ρ' ^ 2 * (2 : ℝ) ^ n / 2))) := by
        simp [sq, mul_assoc]
    _ ≤ (ℓ : ℝ) ^ 2 * (2 * Real.exp (-(ρ' ^ 2 * (2 : ℝ) ^ n / 2))) := by
        have hcast : (Sfin.card : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hSfin_card
        gcongr
    _ = 2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ' ^ 2 * (2 : ℝ) ^ n / 2)) := by ring

/-- Quadratic-form perturbation bound for a matrix supported on `Sfin × Sfin` with entries bounded
by `c`: `|Re ⟨ψ, E ψ⟩| ≤ c * |Sfin| * ‖ψ‖^2`. -/
private theorem abs_re_inner_le_of_entry_le {n : ℕ} (Sfin : Finset (BitString n))
    (E : Matrix (BitString n) (BitString n) ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hsupp : ∀ x x', x ∉ Sfin ∨ x' ∉ Sfin → E x x' = 0)
    (hentry : ∀ x ∈ Sfin, ∀ x' ∈ Sfin, ‖E x x'‖ ≤ c)
    (ψ : EuclideanSpace ℂ (BitString n)) :
    |(⟪ψ, E.toEuclideanLin ψ⟫_ℂ).re| ≤ c * (Sfin.card : ℝ) * ‖ψ‖ ^ 2 := by
  have hinner : ⟪ψ, E.toEuclideanLin ψ⟫_ℂ =
      ∑ x ∈ Sfin, ∑ x' ∈ Sfin, star (ψ.ofLp x) * E x x' * ψ.ofLp x' := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    have houter : ∀ x ∉ Sfin, (E.toEuclideanLin ψ).ofLp x * star (ψ.ofLp x) = 0 := by
      intro x hx
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
      rw [Finset.sum_eq_zero fun x' _ => by rw [hsupp x x' (Or.inl hx), zero_mul], zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ Sfin) fun x _ hx => houter x hx]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.subset_univ Sfin) fun x' _ hx' => by
      rw [hsupp x x' (Or.inr hx'), zero_mul, zero_mul]]
    refine Finset.sum_congr rfl fun x' _ => by ring
  have hcs : (∑ x ∈ Sfin, ‖ψ.ofLp x‖) ^ 2 ≤ (Sfin.card : ℝ) * ∑ x ∈ Sfin, ‖ψ.ofLp x‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsub_norm : ∑ x ∈ Sfin, ‖ψ.ofLp x‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  calc |(⟪ψ, E.toEuclideanLin ψ⟫_ℂ).re|
      ≤ ‖⟪ψ, E.toEuclideanLin ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ = ‖∑ x ∈ Sfin, ∑ x' ∈ Sfin, star (ψ.ofLp x) * E x x' * ψ.ofLp x'‖ := by rw [hinner]
    _ ≤ ∑ x ∈ Sfin, ‖∑ x' ∈ Sfin, star (ψ.ofLp x) * E x x' * ψ.ofLp x'‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ Sfin, ∑ x' ∈ Sfin, ‖star (ψ.ofLp x) * E x x' * ψ.ofLp x'‖ :=
        Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ x ∈ Sfin, ∑ x' ∈ Sfin, ‖ψ.ofLp x‖ * c * ‖ψ.ofLp x'‖ := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun x' hx' => ?_
        rw [norm_mul, norm_mul, norm_star]
        have h1 := hentry x hx x' hx'
        gcongr
    _ = c * (∑ x ∈ Sfin, ‖ψ.ofLp x‖) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => by ring
    _ ≤ c * ((Sfin.card : ℝ) * ∑ x ∈ Sfin, ‖ψ.ofLp x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hc
    _ ≤ c * ((Sfin.card : ℝ) * ‖ψ‖ ^ 2) := by gcongr
    _ = c * (Sfin.card : ℝ) * ‖ψ‖ ^ 2 := by ring

/-- **Claim 7.7** (quadratic-form perturbation): if every `(x, x') ∈ s × s` entry of `M^{s, u}`
lies within `ρ / ℓ` of `M^s`, then for every subset `Δ ⊆ s` and unit vector `ψ`,
`Re ⟨ψ, M^{Δ, u} ψ⟩` is within `ρ` of `Re ⟨ψ, Π_Δ M^s Π_Δ ψ⟩`
([BostanciHaferkampNirkheZhandry2026], Claim 7.7 / `claim:expectedMeigenvalue`). -/
private theorem abs_forrelation_sub_expected_le {κ ρ : ℝ} (hρ : 0 ≤ ρ) {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (s : Sym (BitString n) ℓ) (u : BitString n → Bool)
    (hdev : ∀ x ∈ s, ∀ x' ∈ s,
      |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| ≤ ρ / (ℓ : ℝ))
    (Δ : BitString n → Bool) (hΔ : ∀ x, Δ x = true → symIndicator s x = true)
    (ψ : EuclideanSpace ℂ (BitString n)) (hψ : ‖ψ‖ = 1) :
    |‖(forrelationOp Δ (strongUSet u)).toEuclideanLin ψ‖ ^ 2 -
      (⟪ψ, (indicatorProj Δ * expectedForrelationMatrix κ n ℓ s * indicatorProj Δ).toEuclideanLin
        ψ⟫_ℂ).re| ≤ ρ := by
  let Sfin : Finset (BitString n) := (s : Multiset (BitString n)).toFinset
  have hSfin_card : Sfin.card ≤ ℓ := (Multiset.toFinset_card_le _).trans_eq Sym.card_coe
  let E : Matrix (BitString n) (BitString n) ℂ :=
    spectralForrelationMatrix Δ (strongUSet u) -
      indicatorProj Δ * expectedForrelationMatrix κ n ℓ s * indicatorProj Δ
  have hE_eq :
      ‖(forrelationOp Δ (strongUSet u)).toEuclideanLin ψ‖ ^ 2 -
        (⟪ψ, (indicatorProj Δ * expectedForrelationMatrix κ n ℓ s * indicatorProj Δ).toEuclideanLin
          ψ⟫_ℂ).re =
      (⟪ψ, E.toEuclideanLin ψ⟫_ℂ).re := by
    rw [norm_sq_forrelationOp_eq_re_inner]
    simp only [E, map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  rw [hE_eq]
  have hsupp : ∀ x x', x ∉ Sfin ∨ x' ∉ Sfin → E x x' = 0 := by
    intro x x' hnot
    have hΔ0 : Δ x = false ∨ Δ x' = false := by
      rcases hnot with hx | hx'
      · left
        cases hdx : Δ x with
        | false => rfl
        | true =>
          have hmem : x ∈ s := by simpa [symIndicator] using hΔ x hdx
          exact absurd (Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr hmem)) hx
      · right
        cases hdx' : Δ x' with
        | false => rfl
        | true =>
          have hmem : x' ∈ s := by simpa [symIndicator] using hΔ x' hdx'
          exact absurd (Multiset.mem_toFinset.mpr (Sym.mem_coe.mpr hmem)) hx'
    simp only [E, Matrix.sub_apply, spectralForrelationMatrix_apply, indicatorProj, diagonal_mul,
      mul_diagonal]
    rcases hΔ0 with hx | hx'
    · simp [hx]
    · simp [hx']
  have hentry : ∀ x ∈ Sfin, ∀ x' ∈ Sfin, ‖E x x'‖ ≤ ρ / (ℓ : ℝ) := by
    intro x hx x' hx'
    have hxs : x ∈ s := Sym.mem_coe.mp (Multiset.mem_toFinset.mp hx)
    have hx's : x' ∈ s := Sym.mem_coe.mp (Multiset.mem_toFinset.mp hx')
    have hSx : symIndicator s x = true := by simp [symIndicator, hxs]
    have hSx' : symIndicator s x' = true := by simp [symIndicator, hx's]
    simp only [E, Matrix.sub_apply, spectralForrelationMatrix_apply, indicatorProj, diagonal_mul,
      mul_diagonal, expectedForrelationMatrix_apply, hSx, hSx', Bool.and_self, ↓reduceIte]
    cases hdx : Δ x <;> cases hdx' : Δ x'
    · simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte, zero_mul, mul_zero, sub_self,
        norm_zero]
      exact div_nonneg hρ (Nat.cast_nonneg _)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_mul, mul_one, sub_self,
        norm_zero]
      exact div_nonneg hρ (Nat.cast_nonneg _)
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul, mul_zero, sub_self,
        norm_zero]
      exact div_nonneg hρ (Nat.cast_nonneg _)
    · simp only [Bool.and_self, ↓reduceIte, one_mul, mul_one]
      have hreal :
          ((((2 : ℝ) ^ n)⁻¹ * ∑ y : BitString n,
              (if strongUSet u y = true then (1 : ℝ) else 0) * signVal ((x + x') ⬝ᵥ y) : ℝ) : ℂ) -
            (expectedEntryReal κ n ℓ s x x' : ℂ) =
          ((forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x' : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub]
        rfl
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      exact hdev x hxs x' hx's
  have hb := abs_re_inner_le_of_entry_le Sfin E (by positivity) hsupp hentry ψ
  rw [hψ, one_pow, mul_one] at hb
  have hle : ρ / (ℓ : ℝ) * (Sfin.card : ℝ) ≤ ρ := by
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    calc ρ / (ℓ : ℝ) * (Sfin.card : ℝ)
        ≤ ρ / (ℓ : ℝ) * (ℓ : ℝ) := by gcongr
      _ = ρ := div_mul_cancel₀ ρ hℓpos.ne'
  exact hb.trans hle

end EntryConcentration

/-! ### PSD sandwich `A^S ≼ M^S ≼ B^S` (Claim 7.8) and good-`S` bounds -/

section PSDSandwich

/-- Quadratic-form identity `Re ⟨φ, H D H φ⟩ = ∑ y, d y * ‖(H φ)_y‖^2` for real diagonal `D`. -/
private theorem re_inner_hadamardN_diagonal_hadamardN {n : ℕ} (d : BitString n → ℝ)
    (φ : EuclideanSpace ℂ (BitString n)) :
    (⟪φ, (hadamardN n * diagonal (fun y => (d y : ℂ)) * hadamardN n).toEuclideanLin φ⟫_ℂ).re =
      ∑ y : BitString n, d y * ‖((hadamardN n).toEuclideanLin φ).ofLp y‖ ^ 2 := by
  let η : EuclideanSpace ℂ (BitString n) := (hadamardN n).toEuclideanLin φ
  have h1 : ⟪φ, (hadamardN n * diagonal (fun y => (d y : ℂ)) * hadamardN n).toEuclideanLin φ⟫_ℂ =
      ⟪η, (diagonal fun y => (d y : ℂ)).toEuclideanLin η⟫_ℂ := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, ← (hadamardN_isHermitian n).eq,
      ← inner_toEuclideanLin_left, (hadamardN_isHermitian n).eq, toEuclideanLin_mul_apply]
  rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.star_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal]
  have hmul : (d y : ℂ) * η.ofLp y * star (η.ofLp y) =
      (d y : ℂ) * ((‖η.ofLp y‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

/-- **Claim 7.8** (PSD sandwich in quadratic-form shape): for any `κ ≥ 0`, `s`, `Δ ⊆ s`, and `ψ`,
`Re ⟨ψ, Π_Δ A^s Π_Δ ψ⟩ ≤ Re ⟨ψ, Π_Δ M^s Π_Δ ψ⟩ ≤ Re ⟨ψ, Π_Δ B^s Π_Δ ψ⟩`
([BostanciHaferkampNirkheZhandry2026], Claim 7.8 / `claim:psdsandwich`). -/
private theorem re_inner_psd_sandwich {κ : ℝ} (hκ : 0 ≤ κ) (n ℓ : ℕ) (s : Sym (BitString n) ℓ)
    (Δ : BitString n → Bool) (hΔ : ∀ x, Δ x = true → symIndicator s x = true)
    (ψ : EuclideanSpace ℂ (BitString n)) :
    let dA : BitString n → ℝ := fun y =>
      1 / 2 + κ / 2 * gammaWeight n ℓ s y - κ ^ 2 / 4 * (gammaWeight n ℓ s y) ^ 2
    let dB : BitString n → ℝ := fun y => 1 / 2 + κ / 2 * gammaWeight n ℓ s y
    (⟪ψ, (indicatorProj Δ * (hadamardN n * diagonal (fun y => (dA y : ℂ)) * hadamardN n) *
        indicatorProj Δ).toEuclideanLin ψ⟫_ℂ).re ≤
      (⟪ψ, (indicatorProj Δ * expectedForrelationMatrix κ n ℓ s *
        indicatorProj Δ).toEuclideanLin ψ⟫_ℂ).re ∧
    (⟪ψ, (indicatorProj Δ * expectedForrelationMatrix κ n ℓ s *
        indicatorProj Δ).toEuclideanLin ψ⟫_ℂ).re ≤
      (⟪ψ, (indicatorProj Δ * (hadamardN n * diagonal (fun y => (dB y : ℂ)) * hadamardN n) *
        indicatorProj Δ).toEuclideanLin ψ⟫_ℂ).re := by
  intro dA dB
  have hΔS : indicatorProj Δ * indicatorProj (symIndicator s) = indicatorProj Δ := by
    simp only [indicatorProj, diagonal_mul_diagonal]
    congr 1
    funext x
    cases hdx : Δ x
    · simp
    · simp [hΔ x hdx]
  have hSΔ : indicatorProj (symIndicator s) * indicatorProj Δ = indicatorProj Δ := by
    simp only [indicatorProj, diagonal_mul_diagonal]
    congr 1
    funext x
    cases hdx : Δ x
    · simp
    · simp [hΔ x hdx]
  have hM : indicatorProj Δ * expectedForrelationMatrix κ n ℓ s * indicatorProj Δ =
      indicatorProj Δ *
        (hadamardN n * diagonal (fun y => ((1 - strongProb κ n ℓ s y : ℝ) : ℂ)) * hadamardN n) *
        indicatorProj Δ := by
    unfold expectedForrelationMatrix
    calc indicatorProj Δ *
          (indicatorProj (symIndicator s) *
            (hadamardN n * diagonal (fun y => ((1 - strongProb κ n ℓ s y : ℝ) : ℂ)) * hadamardN n) *
            indicatorProj (symIndicator s)) * indicatorProj Δ
        = (indicatorProj Δ * indicatorProj (symIndicator s)) *
            (hadamardN n * diagonal (fun y => ((1 - strongProb κ n ℓ s y : ℝ) : ℂ)) * hadamardN n) *
            (indicatorProj (symIndicator s) * indicatorProj Δ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΔS, hSΔ]
  let φ : EuclideanSpace ℂ (BitString n) := (indicatorProj Δ).toEuclideanLin ψ
  have hquad (d : BitString n → ℝ) :
      (⟪ψ, (indicatorProj Δ * (hadamardN n * diagonal (fun y => (d y : ℂ)) * hadamardN n) *
          indicatorProj Δ).toEuclideanLin ψ⟫_ℂ).re =
        ∑ y : BitString n, d y * ‖((hadamardN n).toEuclideanLin φ).ofLp y‖ ^ 2 := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, ← (indicatorProj_isHermitian Δ).eq,
      ← inner_toEuclideanLin_left, (indicatorProj_isHermitian Δ).eq, toEuclideanLin_mul_apply]
    exact re_inner_hadamardN_diagonal_hadamardN d φ
  rw [hM, hquad dA, hquad (fun y => 1 - strongProb κ n ℓ s y), hquad dB]
  constructor
  · refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsw := Real.exp_neg_le_one_sub_add_sq_div_two
      (mul_nonneg hκ (gammaWeight_nonneg n ℓ s y))
    dsimp only [dA, strongProb]
    have hsq : (κ * gammaWeight n ℓ s y) ^ 2 = κ ^ 2 * (gammaWeight n ℓ s y) ^ 2 := by ring
    have hneg : -(κ * gammaWeight n ℓ s y) = -κ * gammaWeight n ℓ s y := by ring
    rw [hneg] at hsw
    nlinarith [hsq]
  · refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsw := Real.add_one_le_exp (-(κ * gammaWeight n ℓ s y))
    dsimp only [dB, strongProb]
    have hneg : -(κ * gammaWeight n ℓ s y) = -κ * gammaWeight n ℓ s y := by ring
    rw [hneg] at hsw
    linarith

/-- For a tuple `f`, `γ_y^{(tupleToSym f)} = ℓ⁻¹ * (∑ i, (-1)^{f i · y})^2`. -/
private theorem gammaWeight_tupleToSym_eq {n ℓ : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → BitString n)
    (y : BitString n) :
    gammaWeight n ℓ (tupleToSym f) y =
      (ℓ : ℝ)⁻¹ * (∑ i : Fin ℓ, signVal (f i ⬝ᵥ y)) ^ 2 := by
  rw [gammaWeight, ite_eq_right hℓ.ne']
  congr 2
  have h := sum_tuple_eq_sum_fockOcc f (fun x => signVal (x ⬝ᵥ y))
  simpa only [nsmul_eq_mul] using h.symm

/-- Expansion of the Fourier sum defining `(B^s)_{f a, f b}`. -/
private theorem matrixB_fourier_sum {κ : ℝ} {n ℓ : ℕ} (hℓ : 0 < ℓ) (f : Fin ℓ → BitString n)
    (a b : Fin ℓ) :
    ∑ y : BitString n,
        (1 / 2 + κ / 2 * gammaWeight n ℓ (tupleToSym f) y) * signVal ((f a + f b) ⬝ᵥ y) =
      (1 / 2 : ℝ) * (if f a + f b = 0 then (2 : ℝ) ^ n else 0) +
        (κ / (2 * (ℓ : ℝ))) *
          ∑ i : Fin ℓ, ∑ j : Fin ℓ,
            if f a + f b + f i + f j = 0 then (2 : ℝ) ^ n else 0 := by
  have hgamma (y : BitString n) :
      (1 / 2 + κ / 2 * gammaWeight n ℓ (tupleToSym f) y) * signVal ((f a + f b) ⬝ᵥ y) =
        (1 / 2 : ℝ) * signVal ((f a + f b) ⬝ᵥ y) +
          (κ / (2 * (ℓ : ℝ))) *
            ∑ i : Fin ℓ, ∑ j : Fin ℓ, signVal ((f a + f b + f i + f j) ⬝ᵥ y) := by
    rw [gammaWeight_tupleToSym_eq hℓ f y, add_mul]
    congr 1
    rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsign : signVal (f i ⬝ᵥ y) * signVal (f j ⬝ᵥ y) * signVal ((f a + f b) ⬝ᵥ y) =
        signVal ((f a + f b + f i + f j) ⬝ᵥ y) := by
      rw [← signVal_xor, ← signVal_xor]
      congr 1
      simp only [add_dotProduct, Bool.add_eq_xor]
      cases f a ⬝ᵥ y <;> cases f b ⬝ᵥ y <;> cases f i ⬝ᵥ y <;> cases f j ⬝ᵥ y <;> rfl
    rw [← hsign]
    ring
  have horth (z : BitString n) :
      ∑ y : BitString n, signVal (z ⬝ᵥ y) = if z = 0 then (2 : ℝ) ^ n else 0 := by
    simpa [signVal] using
      Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct z (0 : BitString n)
  simp_rw [hgamma, Finset.sum_add_distrib, ← Finset.mul_sum, horth]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => horth _

/-- For a good tuple `f` and distinct `a ≠ b`, `f a + f b + f i + f j = 0` iff `{i, j} = {a, b}`.
-/
private theorem good_four_sum_iff {n ℓ : ℕ} {f : Fin ℓ → BitString n} (hf : IsGoodTuple f)
    {a b : Fin ℓ} (hab : a ≠ b) (i j : Fin ℓ) :
    (f a + f b + f i + f j = 0) ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h0
    by_contra hnot
    by_cases hij : i = j
    · subst hij
      rw [add_assoc, BitString.add_self, add_zero] at h0
      exact hab (hf.injective (by simpa using congrArg (· + f b) h0))
    · let T : Finset (Fin ℓ) := symmDiff ({a, b} : Finset (Fin ℓ)) ({i, j} : Finset (Fin ℓ))
      have hTsum : ∑ k ∈ T, f k = 0 := by
        rw [← sum_bitString_eq_iff_sum_symmDiff_eq_zero, Finset.sum_pair hab, Finset.sum_pair hij]
        have h1 : f a + f b + (f i + f j) = 0 := by rwa [← add_assoc]
        simpa using congrArg (· + (f i + f j)) h1
      have hinter : (({a, b} : Finset (Fin ℓ)) ∩ {i, j}).card ≤ 1 := by
        by_contra hgt
        have hle : (({a, b} : Finset (Fin ℓ)) ∩ {i, j}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_pair hab)
        have heq2 : (({a, b} : Finset (Fin ℓ)) ∩ {i, j}).card = 2 := by omega
        have hsub1 : ({a, b} : Finset (Fin ℓ)) = {i, j} := by
          have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [Finset.card_pair hab, heq2])
          have h2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [Finset.card_pair hij, heq2])
          exact h1.symm.trans h2
        have ha_mem : a ∈ ({i, j} : Finset (Fin ℓ)) := hsub1 ▸ Finset.mem_insert_self a {b}
        have hb_mem : b ∈ ({i, j} : Finset (Fin ℓ)) :=
          hsub1 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp only [mem_insert, mem_singleton] at ha_mem hb_mem
        rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl <;> tauto
      have hTcard : T.card = 2 ∨ T.card = 4 := by
        have h1 := Finset.card_sdiff_add_card_inter ({a, b} : Finset (Fin ℓ)) {i, j}
        have h2 := Finset.card_sdiff_add_card_inter ({i, j} : Finset (Fin ℓ)) {a, b}
        rw [Finset.inter_comm {i, j} {a, b}] at h2
        have h3 : T.card = ({a, b} \ {i, j} : Finset (Fin ℓ)).card +
            ({i, j} \ {a, b} : Finset (Fin ℓ)).card :=
          Finset.card_union_of_disjoint disjoint_sdiff_sdiff
        rw [Finset.card_pair hab] at h1
        rw [Finset.card_pair hij] at h2
        omega
      exact hf T (by rcases hTcard with h2 | h4 <;> [exact Or.inl h2; exact Or.inr (Or.inl h4)])
        hTsum
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · funext r
      simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor]
      cases f i r <;> cases f j r <;> rfl
    · funext r
      simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor]
      cases f i r <;> cases f j r <;> rfl

/-- For a good tuple `f` and `a, b : Fin ℓ`, `B^s_{f a, f b} = 1/2 + κ/2` if `a = b`, else `κ/ℓ`.
-/
private theorem matrixB_apply_good {κ : ℝ} {n ℓ : ℕ} (hℓ : 0 < ℓ) {f : Fin ℓ → BitString n}
    (hf : IsGoodTuple f) (a b : Fin ℓ) :
    let dB : BitString n → ℝ := fun y => 1 / 2 + κ / 2 * gammaWeight n ℓ (tupleToSym f) y
    (hadamardN n * diagonal (fun y => (dB y : ℂ)) * hadamardN n) (f a) (f b) =
      ((if a = b then 1 / 2 + κ / 2 else κ / (ℓ : ℝ) : ℝ) : ℂ) := by
  intro dB
  rw [hadamardN_mul_diagonal_mul_hadamardN_apply]
  congr 1
  rw [matrixB_fourier_sum hℓ f a b]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  by_cases hab : a = b
  · subst hab
    have hdiag (i j : Fin ℓ) : (f a + f a + f i + f j = 0) ↔ i = j := by
      refine ⟨fun h => hf.injective ?_, fun h => by simp [h]⟩
      rw [BitString.add_self, zero_add] at h
      simpa using congrArg (· + f j) h
    simp_rw [hdiag]
    rw [BitString.add_self, ite_eq_left rfl]
    simp only [↓reduceIte, Finset.sum_ite_eq, mem_univ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [h2pos.ne', hℓpos.ne']
  · have hne : f a + f b ≠ 0 :=
      fun h => hab (hf.injective (by simpa using congrArg (· + f b) h))
    rw [ite_eq_right hab, ite_eq_right hne, mul_zero, zero_add]
    have hcount :
        (∑ i : Fin ℓ, ∑ j : Fin ℓ, if f a + f b + f i + f j = 0 then (2 : ℝ) ^ n else 0) =
          2 * (2 : ℝ) ^ n := by
      simp_rw [good_four_sum_iff hf hab]
      have hsplit (i j : Fin ℓ) :
          (if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then (2 : ℝ) ^ n else 0) =
            (if i = a ∧ j = b then (2 : ℝ) ^ n else 0) +
              (if i = b ∧ j = a then (2 : ℝ) ^ n else 0) := by
        by_cases h1 : i = a ∧ j = b
        · have h2 : ¬(i = b ∧ j = a) := fun h => hab (h1.1.symm.trans h.1)
          rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, add_zero]
        · by_cases h2 : i = b ∧ j = a
          · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
          · rw [ite_eq_right (not_or.mpr ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsingle (p q : Fin ℓ) :
          (∑ i : Fin ℓ, ∑ j : Fin ℓ, if i = p ∧ j = q then (2 : ℝ) ^ n else 0) = (2 : ℝ) ^ n := by
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro j _ hj; simp [hj]
          · simp
        · intro i _ hi
          exact Finset.sum_eq_zero fun j _ => by simp [hi]
        · simp
      rw [hsingle a b, hsingle b a]
      ring
    rw [hcount]
    field_simp [h2pos.ne', hℓpos.ne']

/-- Exact quadratic-form formula for `Π_Δ B^s Π_Δ` on a good tuple `f` and subset `Δ ⊆ s`. -/
private theorem re_inner_matrixB_eq {κ : ℝ} {n ℓ : ℕ} (hℓ : 0 < ℓ) {f : Fin ℓ → BitString n}
    (hf : IsGoodTuple f) (Δ : BitString n → Bool)
    (hΔ : ∀ x, Δ x = true → symIndicator (tupleToSym f) x = true)
    (ψ : EuclideanSpace ℂ (BitString n)) :
    let dB : BitString n → ℝ := fun y => 1 / 2 + κ / 2 * gammaWeight n ℓ (tupleToSym f) y
    let Dfin : Finset (BitString n) := univ.filter fun x => Δ x = true
    (⟪ψ, (indicatorProj Δ * (hadamardN n * diagonal (fun y => (dB y : ℂ)) * hadamardN n) *
        indicatorProj Δ).toEuclideanLin ψ⟫_ℂ).re =
      (1 / 2 + κ / 2 - κ / (ℓ : ℝ)) * (∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2) +
        (κ / (ℓ : ℝ)) * ‖∑ x ∈ Dfin, ψ.ofLp x‖ ^ 2 := by
  intro dB Dfin
  let B : Matrix (BitString n) (BitString n) ℂ :=
    hadamardN n * diagonal (fun y => (dB y : ℂ)) * hadamardN n
  have hB_entry : ∀ x ∈ Dfin, ∀ x' ∈ Dfin,
      B x x' = ((if x = x' then 1 / 2 + κ / 2 - κ / (ℓ : ℝ) else 0 : ℝ) : ℂ) +
        ((κ / (ℓ : ℝ) : ℝ) : ℂ) := by
    intro x hx x' hx'
    obtain ⟨a, rfl⟩ := (mem_tupleToSym_iff f x).mp
      (by simpa [symIndicator] using hΔ x (mem_filter.mp hx).2)
    obtain ⟨b, rfl⟩ := (mem_tupleToSym_iff f x').mp
      (by simpa [symIndicator] using hΔ x' (mem_filter.mp hx').2)
    dsimp only [B]
    rw [matrixB_apply_good (κ := κ) hℓ hf a b, ← Complex.ofReal_add]
    congr 1
    by_cases hab : a = b
    · subst hab; simp
    · have hne : f a ≠ f b := fun h => hab (hf.injective h)
      simp [hab, hne]
  let φ : EuclideanSpace ℂ (BitString n) := (indicatorProj Δ).toEuclideanLin ψ
  have hφ (x : BitString n) : φ.ofLp x = if x ∈ Dfin then ψ.ofLp x else 0 := by
    simp only [φ, indicatorProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal,
      Dfin, mem_filter, mem_univ, true_and]
    cases Δ x <;> simp
  have h1 : ⟪ψ, (indicatorProj Δ * B * indicatorProj Δ).toEuclideanLin ψ⟫_ℂ =
      ∑ x ∈ Dfin, ∑ x' ∈ Dfin, star (ψ.ofLp x) * B x x' * ψ.ofLp x' := by
    have hstep : ⟪ψ, (indicatorProj Δ * B * indicatorProj Δ).toEuclideanLin ψ⟫_ℂ =
        ⟪φ, B.toEuclideanLin φ⟫_ℂ := by
      rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, ← (indicatorProj_isHermitian Δ).eq,
        ← inner_toEuclideanLin_left, (indicatorProj_isHermitian Δ).eq, toEuclideanLin_mul_apply]
    rw [hstep, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply]
    rw [← Finset.sum_subset (Finset.subset_univ Dfin) fun x _ hx => by
      rw [hφ x, ite_eq_right hx, star_zero, mul_zero]]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hφ x, ite_eq_left hx]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.subset_univ Dfin) fun x' _ hx' => by
      rw [hφ x', ite_eq_right hx', mul_zero, zero_mul]]
    refine Finset.sum_congr rfl fun x' hx' => by
      rw [hφ x', ite_eq_left hx']; ring
  have h2 :
      ∑ x ∈ Dfin, ∑ x' ∈ Dfin, star (ψ.ofLp x) * B x x' * ψ.ofLp x' =
        (((1 / 2 + κ / 2 - κ / (ℓ : ℝ)) * (∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2) +
          (κ / (ℓ : ℝ)) * ‖∑ x ∈ Dfin, ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
    have hsplit :
        ∑ x ∈ Dfin, ∑ x' ∈ Dfin, star (ψ.ofLp x) * B x x' * ψ.ofLp x' =
          (∑ x ∈ Dfin, ∑ x' ∈ Dfin,
            star (ψ.ofLp x) *
              ((if x = x' then 1 / 2 + κ / 2 - κ / (ℓ : ℝ) else 0 : ℝ) : ℂ) * ψ.ofLp x') +
          (∑ x ∈ Dfin, ∑ x' ∈ Dfin,
            star (ψ.ofLp x) * ((κ / (ℓ : ℝ) : ℝ) : ℂ) * ψ.ofLp x') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x' hx' => ?_
      rw [hB_entry x hx x' hx']
      ring
    rw [hsplit, Complex.ofReal_add]
    congr 1
    · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        have hnorm : star (ψ.ofLp x) * ψ.ofLp x = ((‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        calc star (ψ.ofLp x) * ((1 / 2 + κ / 2 - κ / (ℓ : ℝ) : ℝ) : ℂ) * ψ.ofLp x
            = ((1 / 2 + κ / 2 - κ / (ℓ : ℝ) : ℝ) : ℂ) * (star (ψ.ofLp x) * ψ.ofLp x) := by ring
          _ = _ := by rw [hnorm]
      · intro x' _ hx'; simp [Ne.symm hx']
      · intro h; exact absurd hx h
    · have hnorm_sum :
          ((‖∑ x ∈ Dfin, ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) =
            (∑ x ∈ Dfin, star (ψ.ofLp x)) * (∑ x' ∈ Dfin, ψ.ofLp x') := by
        rw [mul_comm, ← star_sum, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hnorm_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => by ring
  rw [h1, h2, Complex.ofReal_re]

/-- Upper bound on the `B^s` quadratic form restricted to `Δ ⊆ s` of size `≤ v`
([BostanciHaferkampNirkheZhandry2026], Section 7, proof of Lemma 7.3). -/
private theorem re_inner_matrixB_le {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {n ℓ v : ℕ} (hℓ : 0 < ℓ)
    {s : Sym (BitString n) ℓ} (hs : IsGoodSym s) (Δ : BitString n → Bool)
    (hΔ : ∀ x, Δ x = true → symIndicator s x = true)
    (hcard : (univ.filter fun x => Δ x = true).card ≤ v)
    (ψ : EuclideanSpace ℂ (BitString n)) (hψ : ‖ψ‖ = 1) :
    let dB : BitString n → ℝ := fun y => 1 / 2 + κ / 2 * gammaWeight n ℓ s y
    (⟪ψ, (indicatorProj Δ * (hadamardN n * diagonal (fun y => (dB y : ℂ)) * hadamardN n) *
        indicatorProj Δ).toEuclideanLin ψ⟫_ℂ).re ≤
      (1 + κ) / 2 + (v : ℝ) / (ℓ : ℝ) := by
  intro dB
  obtain ⟨f, rfl, hf⟩ := hs
  let Dfin : Finset (BitString n) := univ.filter fun x => Δ x = true
  rw [re_inner_matrixB_eq hℓ hf Δ hΔ ψ]
  have hcs : ‖∑ x ∈ Dfin, ψ.ofLp x‖ ^ 2 ≤ (Dfin.card : ℝ) * ∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2 := by
    calc ‖∑ x ∈ Dfin, ψ.ofLp x‖ ^ 2
        ≤ (∑ x ∈ Dfin, ‖ψ.ofLp x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Dfin.card : ℝ) * ∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsub_norm : ∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2 ≤ 1 := by
    have hle : ∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    simpa [hψ] using hle
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hD_le_v : (Dfin.card : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hcard
  have hcoeff : (1 / 2 + κ / 2 - κ / (ℓ : ℝ)) + (κ / (ℓ : ℝ)) * (Dfin.card : ℝ) ≤
      (1 + κ) / 2 + (v : ℝ) / (ℓ : ℝ) := by
    have hκv : κ * (Dfin.card : ℝ) ≤ (v : ℝ) := by
      calc κ * (Dfin.card : ℝ) ≤ 1 * (v : ℝ) :=
            mul_le_mul hκ1 hD_le_v (Nat.cast_nonneg _) zero_le_one
        _ = (v : ℝ) := one_mul _
    have hdiv : κ / (ℓ : ℝ) * (Dfin.card : ℝ) ≤ (v : ℝ) / (ℓ : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hκv hℓpos.le
    have hκℓ : 0 ≤ κ / (ℓ : ℝ) := by positivity
    linarith
  by_cases hD0 : Dfin = ∅
  · simp only [Dfin, hD0, Finset.sum_empty, mul_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    have h1 : 0 ≤ (1 + κ) / 2 := by linarith
    have h2 : 0 ≤ (v : ℝ) / (ℓ : ℝ) := by positivity
    linarith
  · have hD1 : (1 : ℝ) ≤ (Dfin.card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hD0))
    have hcoeff_nn : 0 ≤ (1 / 2 + κ / 2 - κ / (ℓ : ℝ)) + (κ / (ℓ : ℝ)) * (Dfin.card : ℝ) := by
      have h1 : κ / (ℓ : ℝ) ≤ (κ / (ℓ : ℝ)) * (Dfin.card : ℝ) :=
        le_mul_of_one_le_right (by positivity) hD1
      linarith
    calc (1 / 2 + κ / 2 - κ / (ℓ : ℝ)) * (∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2) +
          (κ / (ℓ : ℝ)) * ‖∑ x ∈ Dfin, ψ.ofLp x‖ ^ 2
        ≤ (1 / 2 + κ / 2 - κ / (ℓ : ℝ)) * (∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2) +
          (κ / (ℓ : ℝ)) * ((Dfin.card : ℝ) * ∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2) := by gcongr
      _ = ((1 / 2 + κ / 2 - κ / (ℓ : ℝ)) + (κ / (ℓ : ℝ)) * (Dfin.card : ℝ)) *
          (∑ x ∈ Dfin, ‖ψ.ofLp x‖ ^ 2) := by ring
      _ ≤ ((1 / 2 + κ / 2 - κ / (ℓ : ℝ)) + (κ / (ℓ : ℝ)) * (Dfin.card : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hsub_norm hcoeff_nn
      _ ≤ (1 + κ) / 2 + (v : ℝ) / (ℓ : ℝ) := by linarith

/-! ### 15-matching bound on zero-sum 6-tuples and lower bound on `⟨S|A^s|S⟩` -/

/-- Valid `(a, c)` parameter pairs indexing the 15 perfect matchings of `Fin 6`. -/
private def validPair6 : Finset (Fin 6 × Fin 6) :=
  univ.filter fun p =>
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧ p.2 ≠ (if p.1 = 1 then 2 else 1)

private theorem card_validPair6 : validPair6.card = 15 := by decide

/-- Map `Fin 6 → Fin 3` assigning pair `0` to `{0, a}`, pair `1` to `{b, c}` where
`b = if a = 1 then 2 else 1`, and pair `2` to the remaining two elements. -/
private def mkPairing6 (p : Fin 6 × Fin 6) (k : Fin 6) : Fin 3 :=
  if k = 0 ∨ k = p.1 then 0
  else if k = (if p.1 = 1 then 2 else 1) ∨ k = p.2 then 1
  else 2

/-- Removing two distinct equal-value elements from a finite set preserves evenness of every fiber
count. -/
private theorem even_filter_erase_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {idx : α → β} {u v : α} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (heq : idx u = idx v) (heven : ∀ j : β, Even (S.filter fun k => idx k = j).card) (j : β) :
    Even (((S.erase u).erase v).filter fun k => idx k = j).card := by
  let S' := (S.erase u).erase v
  have hsplit : (S.filter fun k => idx k = j) =
      (S'.filter fun k => idx k = j) ∪ (({u, v} : Finset α).filter fun k => idx k = j) := by
    ext k
    simp only [mem_filter, mem_union, S', mem_erase, mem_insert, mem_singleton]
    constructor
    · intro ⟨hkS, hkj⟩
      by_cases hku : k = u
      · exact Or.inr ⟨Or.inl hku, hkj⟩
      · by_cases hkv : k = v
        · exact Or.inr ⟨Or.inr hkv, hkj⟩
        · exact Or.inl ⟨⟨hkv, hku, hkS⟩, hkj⟩
    · rintro (⟨⟨_, _, hkS⟩, hkj⟩ | ⟨rfl | rfl, hkj⟩)
      · exact ⟨hkS, hkj⟩
      · exact ⟨hu, hkj⟩
      · exact ⟨hv, hkj⟩
  have hdisj : Disjoint (S'.filter fun k => idx k = j)
      (({u, v} : Finset α).filter fun k => idx k = j) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [mem_filter, S', mem_erase, mem_insert, mem_singleton] at hk1 hk2
    tauto
  have hc := Finset.card_union_of_disjoint hdisj
  rw [← hsplit] at hc
  have hpair_even : Even (({u, v} : Finset α).filter fun k => idx k = j).card := by
    by_cases hj : idx u = j
    · have hfull : ({u, v} : Finset α).filter (fun k => idx k = j) = {u, v} := by
        ext k
        simp only [mem_filter, mem_insert, mem_singleton]
        refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
        rcases h with rfl | rfl
        · exact hj
        · exact heq.symm.trans hj
      rw [hfull, Finset.card_pair huv]
      exact ⟨1, rfl⟩
    · have hempty : ({u, v} : Finset α).filter (fun k => idx k = j) = ∅ := by
        ext k
        simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hk⟩
        · exact hj hk
        · exact hj (heq.trans hk)
      rw [hempty, Finset.card_empty]
      exact ⟨0, rfl⟩
  obtain ⟨m1, hm1⟩ := heven j
  obtain ⟨m2, hm2⟩ := hpair_even
  dsimp only [S'] at hc
  exact ⟨m1 - m2, by omega⟩

/-- Every even-multiplicity 6-tuple `idx : Fin 6 → Fin ℓ` factors through one of the 15 matchings
in `validPair6`, so there are at most `15 * ℓ^3` such 6-tuples. -/
private theorem card_even_six_tuples_le (ℓ : ℕ) :
    (univ.filter fun idx : Fin 6 → Fin ℓ =>
      ∀ j : Fin ℓ, Even (univ.filter fun k : Fin 6 => idx k = j).card).card ≤ 15 * ℓ ^ 3 := by
  have hsub :
      (univ.filter fun idx : Fin 6 → Fin ℓ =>
        ∀ j : Fin ℓ, Even (univ.filter fun k : Fin 6 => idx k = j).card) ⊆
      (validPair6 ×ˢ (univ : Finset (Fin 3 → Fin ℓ))).image
        (fun pg => fun k : Fin 6 => pg.2 (mkPairing6 pg.1 k)) := by
    intro idx hidx
    have heven : ∀ j : Fin ℓ, Even (univ.filter fun k : Fin 6 => idx k = j).card :=
      (mem_filter.mp hidx).2
    have hcard0 : 2 ≤ (univ.filter fun k : Fin 6 => idx k = idx 0).card := by
      have hpos : 0 < (univ.filter fun k : Fin 6 => idx k = idx 0).card :=
        Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ 0, rfl⟩⟩
      obtain ⟨m, hm⟩ := heven (idx 0)
      omega
    obtain ⟨a, ha_mem, ha0⟩ : ∃ a ∈ univ.filter (fun k : Fin 6 => idx k = idx 0), a ≠ 0 :=
      Finset.exists_mem_ne (by omega) 0
    have hia : idx a = idx 0 := (mem_filter.mp ha_mem).2
    let b : Fin 6 := if a = 1 then 2 else 1
    have hb0 : b ≠ 0 := by dsimp only [b]; split_ifs <;> decide
    have hba : b ≠ a := by
      dsimp only [b]
      split_ifs with h1
      · rw [h1]; decide
      · exact Ne.symm h1
    let R : Finset (Fin 6) := (univ.erase 0).erase a
    have hbR : b ∈ R := mem_erase.mpr ⟨hba, mem_erase.mpr ⟨hb0, mem_univ b⟩⟩
    have hevenR : ∀ j : Fin ℓ, Even (R.filter fun k : Fin 6 => idx k = j).card :=
      even_filter_erase_pair (mem_univ 0) (mem_univ a) ha0.symm hia.symm heven
    have hcardb : 2 ≤ (R.filter fun k : Fin 6 => idx k = idx b).card := by
      have hpos : 0 < (R.filter fun k : Fin 6 => idx k = idx b).card :=
        Finset.card_pos.mpr ⟨b, mem_filter.mpr ⟨hbR, rfl⟩⟩
      obtain ⟨m, hm⟩ := hevenR (idx b)
      omega
    obtain ⟨c, hc_mem, hcb⟩ : ∃ c ∈ R.filter (fun k : Fin 6 => idx k = idx b), c ≠ b :=
      Finset.exists_mem_ne (by omega) b
    have hcR : c ∈ R := (mem_filter.mp hc_mem).1
    have hic : idx c = idx b := (mem_filter.mp hc_mem).2
    let R' : Finset (Fin 6) := (R.erase b).erase c
    have hR'card : R'.card = 2 := by
      have hcRb : c ∈ R.erase b := mem_erase.mpr ⟨hcb, hcR⟩
      have hRcard : R.card = 4 := by
        rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨ha0, mem_univ a⟩),
          Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_erase_of_mem hcRb, Finset.card_erase_of_mem hbR, hRcard]
    obtain ⟨d, hdR'⟩ := Finset.card_pos.mp (hR'card ▸ (by decide : 0 < 2))
    have hR'eq : ∀ k ∈ R', idx k = idx d := by
      have hevenR' := even_filter_erase_pair hbR hcR hcb.symm hic.symm hevenR (idx d)
      have hpos : 0 < (R'.filter fun k : Fin 6 => idx k = idx d).card :=
        Finset.card_pos.mpr ⟨d, mem_filter.mpr ⟨hdR', rfl⟩⟩
      have hle : (R'.filter fun k : Fin 6 => idx k = idx d).card ≤ 2 :=
        hR'card ▸ Finset.card_filter_le _ _
      obtain ⟨m, hm⟩ := hevenR'
      change (R'.filter fun k : Fin 6 => idx k = idx d).card = m + m at hm
      have hfull : (R'.filter fun k : Fin 6 => idx k = idx d) = R' :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hR'card]; omega)
      intro k hk
      rw [← hfull] at hk
      exact (mem_filter.mp hk).2
    refine Finset.mem_image.mpr ⟨((a, c), ![idx 0, idx b, idx d]), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, mem_univ _⟩
      have hc0 : c ≠ 0 := (mem_erase.mp (mem_erase.mp hcR).2).1
      have hca : c ≠ a := (mem_erase.mp hcR).1
      exact mem_filter.mpr ⟨mem_univ _, ha0, hc0, hca, hcb⟩
    · funext k
      simp only [mkPairing6]
      by_cases h0a : k = 0 ∨ k = a
      · rw [ite_eq_left h0a]
        rcases h0a with rfl | rfl
        · rfl
        · exact hia.symm
      · rw [ite_eq_right h0a]
        push Not at h0a
        by_cases hbc : k = b ∨ k = c
        · rw [ite_eq_left hbc]
          rcases hbc with rfl | rfl
          · rfl
          · exact hic.symm
        · rw [ite_eq_right hbc]
          push Not at hbc
          have hkR' : k ∈ R' :=
            mem_erase.mpr ⟨hbc.2, mem_erase.mpr ⟨hbc.1,
              mem_erase.mpr ⟨h0a.2, mem_erase.mpr ⟨h0a.1, mem_univ k⟩⟩⟩⟩
          exact (hR'eq k hkR').symm
  calc (univ.filter fun idx : Fin 6 → Fin ℓ =>
        ∀ j : Fin ℓ, Even (univ.filter fun k : Fin 6 => idx k = j).card).card
      ≤ ((validPair6 ×ˢ (univ : Finset (Fin 3 → Fin ℓ))).image
          (fun pg => fun k : Fin 6 => pg.2 (mkPairing6 pg.1 k))).card := Finset.card_le_card hsub
    _ ≤ (validPair6 ×ˢ (univ : Finset (Fin 3 → Fin ℓ))).card := Finset.card_image_le
    _ = 15 * ℓ ^ 3 := by
        rw [Finset.card_product, card_validPair6, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]

/-- For a good tuple `f`, every zero-sum 6-tuple `∑_{k : Fin 6} f (idx k) = 0` has even
multiplicity at every index `j : Fin ℓ`. -/
private theorem even_of_sum_six_eq_zero {n ℓ : ℕ} {f : Fin ℓ → BitString n} (hf : IsGoodTuple f)
    (idx : Fin 6 → Fin ℓ) (hsum : ∑ k : Fin 6, f (idx k) = 0) (j : Fin ℓ) :
    Even (univ.filter fun k : Fin 6 => idx k = j).card := by
  let T : Finset (Fin ℓ) := univ.filter fun i => Odd (univ.filter fun k : Fin 6 => idx k = i).card
  have hTsum : ∑ i ∈ T, f i = ∑ k : Fin 6, f (idx k) := by
    have hfib : ∑ k : Fin 6, f (idx k) =
        ∑ i : Fin ℓ, (univ.filter fun k : Fin 6 => idx k = i).card • f i := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_congr rfl fun k hk => congrArg f (mem_filter.mp hk).2, Finset.sum_const]
    have hnsmul (m : ℕ) (x : BitString n) : m • x = if Odd m then x else 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [succ_nsmul, ih]
        by_cases hm : Odd m
        · have hm' : ¬Odd (m + 1) := by
            obtain ⟨r, rfl⟩ := hm
            exact Nat.not_odd_iff_even.mpr ⟨r + 1, by omega⟩
          rw [ite_eq_left hm, ite_eq_right hm', BitString.add_self]
        · have hm' : Odd (m + 1) := by
            obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hm
            exact ⟨r, by omega⟩
          rw [ite_eq_right hm, ite_eq_left hm', zero_add]
    rw [hfib]
    simp_rw [hnsmul]
    rw [← Finset.sum_filter]
  have hTcard_le : T.card ≤ 6 := by
    calc T.card = ∑ _i ∈ T, 1 := by simp
      _ ≤ ∑ i ∈ T, (univ.filter fun k : Fin 6 => idx k = i).card :=
          Finset.sum_le_sum fun i hi => by obtain ⟨r, hr⟩ := (mem_filter.mp hi).2; omega
      _ ≤ ∑ i : Fin ℓ, (univ.filter fun k : Fin 6 => idx k = i).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = 6 := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := idx) (t := univ) (fun _ _ => mem_univ _),
            Finset.card_univ, Fintype.card_fin]
  have hTcard_even : Even T.card := by
    have htot : ∑ i : Fin ℓ, (univ.filter fun k : Fin 6 => idx k = i).card = 6 := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := idx) (t := univ) (fun _ _ => mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hmod : (∑ i : Fin ℓ, (univ.filter fun k : Fin 6 => idx k = i).card) % 2 = T.card % 2 := by
      have hpart :
          ∑ i : Fin ℓ, (univ.filter fun k : Fin 6 => idx k = i).card =
            (∑ i ∈ T, (univ.filter fun k : Fin 6 => idx k = i).card) +
              ∑ i ∈ univ \ T, (univ.filter fun k : Fin 6 => idx k = i).card :=
        (Finset.sum_add_sum_compl T _).symm
      rw [hpart, Nat.add_mod, Finset.sum_nat_mod T, Finset.sum_nat_mod (univ \ T)]
      have h1 : (∑ i ∈ T, (univ.filter fun k : Fin 6 => idx k = i).card % 2) = T.card := by
        calc ∑ i ∈ T, (univ.filter fun k : Fin 6 => idx k = i).card % 2
            = ∑ _i ∈ T, 1 := Finset.sum_congr rfl fun i hi => Nat.odd_iff.mp (mem_filter.mp hi).2
          _ = T.card := by simp
      have h2 : (∑ i ∈ univ \ T, (univ.filter fun k : Fin 6 => idx k = i).card % 2) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnot : ¬Odd (univ.filter fun k : Fin 6 => idx k = i).card := fun ho =>
          (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, ho⟩)
        exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp hnot)
      rw [h1, h2, Nat.zero_mod, add_zero, Nat.mod_mod]
    rw [htot] at hmod
    exact Nat.even_iff.mpr (by omega)
  have hTempty : T = ∅ := by
    by_contra hne
    have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne)
    obtain ⟨m, hm⟩ := hTcard_even
    have h246 : T.card = 2 ∨ T.card = 4 ∨ T.card = 6 := by omega
    exact hf T h246 (hTsum.trans hsum)
  by_contra hnot
  have hjT : j ∈ T := mem_filter.mpr ⟨mem_univ j, Nat.not_even_iff_odd.mp hnot⟩
  rw [hTempty] at hjT
  exact notMem_empty j hjT

/-- Uniform superposition `|S⟩ = ℓ^{-1/2} ∑_{x ∈ S} |x⟩` over the support of a multiset `s`. -/
private noncomputable def uniformSupportState {n ℓ : ℕ} (s : Sym (BitString n) ℓ) :
    EuclideanSpace ℂ (BitString n) :=
  WithLp.toLp 2 fun x =>
    if symIndicator s x then (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) else 0

private theorem support_filter_eq_image {n ℓ : ℕ} (f : Fin ℓ → BitString n) :
    (univ.filter fun x : BitString n => symIndicator (tupleToSym f) x = true) = univ.image f := by
  ext x
  simp only [mem_filter, mem_univ, true_and, symIndicator, decide_eq_true_eq, mem_image,
    mem_tupleToSym_iff]

private theorem norm_uniformSupportState {n ℓ : ℕ} (hℓ : 0 < ℓ) {f : Fin ℓ → BitString n}
    (hf : Function.Injective f) :
    ‖uniformSupportState (tupleToSym f)‖ = 1 := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hsq : ‖uniformSupportState (tupleToSym f)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (x : BitString n) :
        ‖(uniformSupportState (tupleToSym f)).ofLp x‖ ^ 2 =
          if symIndicator (tupleToSym f) x = true then (ℓ : ℝ)⁻¹ else 0 := by
      dsimp only [uniformSupportState]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hℓpos.le]
      · simp
    simp_rw [hterm, ← Finset.sum_filter, support_filter_eq_image, Finset.sum_const, nsmul_eq_mul,
      Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    exact mul_inv_cancel₀ hℓpos.ne'
  nlinarith [norm_nonneg (uniformSupportState (tupleToSym f))]

/-- Hadamard amplitudes of `|S⟩` equal `2^{-n} γ_y^{(S)}` in squared norm. -/
private theorem norm_sq_hadamardN_uniformSupportState {n ℓ : ℕ} (hℓ : 0 < ℓ)
    {f : Fin ℓ → BitString n} (hf : Function.Injective f) (y : BitString n) :
    ‖((hadamardN n).toEuclideanLin (uniformSupportState (tupleToSym f))).ofLp y‖ ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ * gammaWeight n ℓ (tupleToSym f) y := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hSfin := support_filter_eq_image f
  have hval : ((hadamardN n).toEuclideanLin (uniformSupportState (tupleToSym f))).ofLp y =
      ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt (ℓ : ℝ))⁻¹ *
        ∑ a : Fin ℓ, signVal (f a ⬝ᵥ y) : ℝ) : ℂ)) := by
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (univ.image f)) fun x _ hx => by
      have hfx : symIndicator (tupleToSym f) x = false := by
        cases h : symIndicator (tupleToSym f) x with
        | false => rfl
        | true => exact absurd (hSfin ▸ mem_filter.mpr ⟨mem_univ x, h⟩) hx
      simp [uniformSupportState, hfx], Finset.sum_image (fun a _ b _ h => hf h)]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfa : symIndicator (tupleToSym f) (f a) = true := by
      have hmem : f a ∈ univ.filter fun z : BitString n => symIndicator (tupleToSym f) z = true :=
        hSfin.symm ▸ Finset.mem_image_of_mem f (mem_univ a)
      exact (mem_filter.mp hmem).2
    rw [hadamardN_apply, dotProduct_comm y (f a)]
    simp only [uniformSupportState, hfa, ↓reduceIte]
    change (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (signVal (f a ⬝ᵥ y) : ℂ) *
        (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) *
        (signVal (f a ⬝ᵥ y) : ℂ)
    ring
  rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt hℓpos.le, gammaWeight_tupleToSym_eq hℓ f y]
  ring

/-- Cubic moment bound `2^{-n} ∑_y (γ_y^{(S)})^3 ≤ 15` for any good tuple `f`. -/
private theorem sum_gammaWeight_cubed_le {n ℓ : ℕ} (hℓ : 0 < ℓ) {f : Fin ℓ → BitString n}
    (hf : IsGoodTuple f) :
    ∑ y : BitString n, (gammaWeight n ℓ (tupleToSym f) y) ^ 2 *
        (((2 : ℝ) ^ n)⁻¹ * gammaWeight n ℓ (tupleToSym f) y) ≤ 15 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hsum6 :
      ∑ y : BitString n, (gammaWeight n ℓ (tupleToSym f) y) ^ 2 *
          (((2 : ℝ) ^ n)⁻¹ * gammaWeight n ℓ (tupleToSym f) y) =
        ((ℓ : ℝ) ^ 3)⁻¹ *
          ((univ.filter fun idx : Fin 6 → Fin ℓ => ∑ k : Fin 6, f (idx k) = 0).card : ℝ) := by
    have hterm (y : BitString n) :
        (gammaWeight n ℓ (tupleToSym f) y) ^ 2 *
            (((2 : ℝ) ^ n)⁻¹ * gammaWeight n ℓ (tupleToSym f) y) =
          ((ℓ : ℝ) ^ 3)⁻¹ * ((2 : ℝ) ^ n)⁻¹ *
            ∑ idx : Fin 6 → Fin ℓ, signVal ((∑ k : Fin 6, f (idx k)) ⬝ᵥ y) := by
      rw [gammaWeight_tupleToSym_eq hℓ f y]
      have hpow6 : (∑ i : Fin ℓ, signVal (f i ⬝ᵥ y)) ^ 6 =
          ∑ idx : Fin 6 → Fin ℓ, signVal ((∑ k : Fin 6, f (idx k)) ⬝ᵥ y) := by
        rw [Fintype.sum_pow]
        refine Finset.sum_congr rfl fun idx _ => ?_
        have hprod (s : Finset (Fin 6)) :
            ∏ k ∈ s, signVal (f (idx k) ⬝ᵥ y) = signVal ((∑ k ∈ s, f (idx k)) ⬝ᵥ y) := by
          induction s using Finset.induction_on with
          | empty => simp [signVal]
          | insert k s hk ih =>
            rw [Finset.prod_insert hk, ih, Finset.sum_insert hk, add_dotProduct, ← signVal_xor]
            rfl
        exact hprod univ
      calc ((ℓ : ℝ)⁻¹ * (∑ i : Fin ℓ, signVal (f i ⬝ᵥ y)) ^ 2) ^ 2 *
            (((2 : ℝ) ^ n)⁻¹ * ((ℓ : ℝ)⁻¹ * (∑ i : Fin ℓ, signVal (f i ⬝ᵥ y)) ^ 2))
          = ((ℓ : ℝ) ^ 3)⁻¹ * ((2 : ℝ) ^ n)⁻¹ * (∑ i : Fin ℓ, signVal (f i ⬝ᵥ y)) ^ 6 := by ring
        _ = _ := by rw [hpow6]
    have horth (z : BitString n) :
        ∑ y : BitString n, signVal (z ⬝ᵥ y) = if z = 0 then (2 : ℝ) ^ n else 0 := by
      simpa [signVal] using
        Cslib.BitString.sum_signVal_dotProduct_mul_signVal_dotProduct z (0 : BitString n)
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [horth]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    field_simp [h2pos.ne', hℓpos.ne']
  rw [hsum6]
  have hcard6 : (univ.filter fun idx : Fin 6 → Fin ℓ => ∑ k : Fin 6, f (idx k) = 0).card ≤
      15 * ℓ ^ 3 :=
    (Finset.card_le_card fun idx hidx =>
      mem_filter.mpr ⟨mem_univ _, even_of_sum_six_eq_zero hf idx (mem_filter.mp hidx).2⟩).trans
      (card_even_six_tuples_le ℓ)
  have hcard6_r :
      ((univ.filter fun idx : Fin 6 → Fin ℓ => ∑ k : Fin 6, f (idx k) = 0).card : ℝ) ≤
        15 * (ℓ : ℝ) ^ 3 := by exact_mod_cast hcard6
  calc ((ℓ : ℝ) ^ 3)⁻¹ *
        ((univ.filter fun idx : Fin 6 → Fin ℓ => ∑ k : Fin 6, f (idx k) = 0).card : ℝ)
      ≤ ((ℓ : ℝ) ^ 3)⁻¹ * (15 * (ℓ : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hcard6_r (by positivity)
    _ = 15 := by field_simp [hℓpos.ne']

/-- Exact value of `⟨S|B^s|S⟩ = (1 + 3κ) / 2 - κ / ℓ` on a good tuple `f`. -/
private theorem re_inner_matrixB_uniformSupportState {κ : ℝ} {n ℓ : ℕ} (hℓ : 0 < ℓ)
    {f : Fin ℓ → BitString n} (hf : IsGoodTuple f) :
    let dB : BitString n → ℝ := fun y => 1 / 2 + κ / 2 * gammaWeight n ℓ (tupleToSym f) y
    (⟪uniformSupportState (tupleToSym f),
      (indicatorProj (symIndicator (tupleToSym f)) *
        (hadamardN n * diagonal (fun y => (dB y : ℂ)) * hadamardN n) *
        indicatorProj (symIndicator (tupleToSym f))).toEuclideanLin
        (uniformSupportState (tupleToSym f))⟫_ℂ).re =
      (1 + 3 * κ) / 2 - κ / (ℓ : ℝ) := by
  intro dB
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  rw [re_inner_matrixB_eq hℓ hf (symIndicator (tupleToSym f)) (fun _ h => h)]
  have hSfin := support_filter_eq_image f
  rw [hSfin]
  have hnorm_sum :
      ∑ x ∈ univ.image f, ‖(uniformSupportState (tupleToSym f)).ofLp x‖ ^ 2 = 1 := by
    have hpt (x : BitString n) (hx : x ∈ univ.image f) :
        ‖(uniformSupportState (tupleToSym f)).ofLp x‖ ^ 2 = (ℓ : ℝ)⁻¹ := by
      have hmem : x ∈ univ.filter fun z : BitString n => symIndicator (tupleToSym f) z = true :=
        hSfin.symm ▸ hx
      have hfx : symIndicator (tupleToSym f) x = true := (mem_filter.mp hmem).2
      simp only [uniformSupportState, hfx, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, inv_pow, Real.sq_sqrt hℓpos.le]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_image_of_injective _ hf.injective,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hℓpos.ne']
  have hsum_val :
      ‖∑ x ∈ univ.image f, (uniformSupportState (tupleToSym f)).ofLp x‖ ^ 2 = (ℓ : ℝ) := by
    have hpt (x : BitString n) (hx : x ∈ univ.image f) :
        (uniformSupportState (tupleToSym f)).ofLp x = (((Real.sqrt (ℓ : ℝ))⁻¹ : ℝ) : ℂ) := by
      have hmem : x ∈ univ.filter fun z : BitString n => symIndicator (tupleToSym f) z = true :=
        hSfin.symm ▸ hx
      have hfx : symIndicator (tupleToSym f) x = true := (mem_filter.mp hmem).2
      simp [uniformSupportState, hfx]
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_image_of_injective _ hf.injective,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt hℓpos.le]
    field_simp [hℓpos.ne']
  rw [hnorm_sum, hsum_val]
  field_simp [hℓpos.ne']
  ring

/-- Lower bound on `⟨S|A^s|S⟩` for a good multiset `s` using the uniform witness `|S⟩`
([BostanciHaferkampNirkheZhandry2026], Section 7, proof of Lemma 7.3). -/
private theorem exists_unit_re_inner_matrixA_ge {κ : ℝ} (hκ0 : 0 ≤ κ) {n ℓ : ℕ} (hℓ : 0 < ℓ)
    {s : Sym (BitString n) ℓ} (hs : IsGoodSym s) :
    let dA : BitString n → ℝ := fun y =>
      1 / 2 + κ / 2 * gammaWeight n ℓ s y - κ ^ 2 / 4 * (gammaWeight n ℓ s y) ^ 2
    ∃ ψ : EuclideanSpace ℂ (BitString n), ‖ψ‖ = 1 ∧
      (1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / (ℓ : ℝ) ≤
        (⟪ψ, (indicatorProj (symIndicator s) *
          (hadamardN n * diagonal (fun y => (dA y : ℂ)) * hadamardN n) *
          indicatorProj (symIndicator s)).toEuclideanLin ψ⟫_ℂ).re := by
  intro dA
  obtain ⟨f, rfl, hf⟩ := hs
  let ψ := uniformSupportState (tupleToSym f)
  refine ⟨ψ, norm_uniformSupportState hℓ hf.injective, ?_⟩
  have hProjψ : (indicatorProj (symIndicator (tupleToSym f))).toEuclideanLin ψ = ψ := by
    ext x
    simp only [indicatorProj, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, ψ,
      uniformSupportState]
    cases symIndicator (tupleToSym f) x <;> simp
  have hquad (d : BitString n → ℝ) :
      (⟪ψ, (indicatorProj (symIndicator (tupleToSym f)) *
        (hadamardN n * diagonal (fun y => (d y : ℂ)) * hadamardN n) *
        indicatorProj (symIndicator (tupleToSym f))).toEuclideanLin ψ⟫_ℂ).re =
      ∑ y : BitString n, d y * ‖((hadamardN n).toEuclideanLin ψ).ofLp y‖ ^ 2 := by
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, ← (indicatorProj_isHermitian _).eq,
      ← inner_toEuclideanLin_left, (indicatorProj_isHermitian _).eq, toEuclideanLin_mul_apply,
      hProjψ]
    exact re_inner_hadamardN_diagonal_hadamardN d ψ
  have hBval := re_inner_matrixB_uniformSupportState (κ := κ) hℓ hf
  dsimp only at hBval
  rw [hquad dA]
  rw [hquad (fun y => 1 / 2 + κ / 2 * gammaWeight n ℓ (tupleToSym f) y)] at hBval
  have hsplit :
      ∑ y : BitString n, dA y * ‖((hadamardN n).toEuclideanLin ψ).ofLp y‖ ^ 2 =
        (∑ y : BitString n, (1 / 2 + κ / 2 * gammaWeight n ℓ (tupleToSym f) y) *
            ‖((hadamardN n).toEuclideanLin ψ).ofLp y‖ ^ 2) -
        (κ ^ 2 / 4) *
          ∑ y : BitString n, (gammaWeight n ℓ (tupleToSym f) y) ^ 2 *
            ‖((hadamardN n).toEuclideanLin ψ).ofLp y‖ ^ 2 := by
    simp only [dA, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsplit, hBval]
  have hcubic :
      ∑ y : BitString n, (gammaWeight n ℓ (tupleToSym f) y) ^ 2 *
          ‖((hadamardN n).toEuclideanLin ψ).ofLp y‖ ^ 2 ≤ 15 := by
    dsimp only [ψ]
    simp_rw [norm_sq_hadamardN_uniformSupportState hℓ hf.injective]
    exact sum_gammaWeight_cubed_le hℓ hf
  have hκℓ : κ / (ℓ : ℝ) ≤ 5 * κ / (ℓ : ℝ) := by
    have h0 : 0 ≤ κ / (ℓ : ℝ) := by positivity
    rw [mul_div_assoc]
    linarith
  nlinarith [sq_nonneg κ]

end PSDSandwich

/-! ### Flagship Lemma 7.3 (`lem:strong-instance`) and concrete specialization -/

section StrongYesLemma

/-- Good multiset plus `ρ / ℓ`-entrywise concentration implies `(t₁, t₂, v)`-strong yesness. -/
private theorem isStrongYes_of_isGood_and_dev {n ℓ v : ℕ} (hℓ : 0 < ℓ) {κ ρ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hρ : 0 ≤ ρ) {s : Sym (BitString n) ℓ} (hs : IsGoodSym s)
    {u : BitString n → Bool}
    (hdev : ∀ x ∈ s, ∀ x' ∈ s,
      |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| ≤ ρ / (ℓ : ℝ)) :
    IsStrongYesInstance ((1 + κ) / 2 + (v : ℝ) / (ℓ : ℝ) + ρ)
      ((1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / (ℓ : ℝ) - ρ) v
      (symIndicator s) (strongUSet u) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ψ, hψ, hA⟩ := exists_unit_re_inner_matrixA_ge hκ0 hℓ hs
    have hS_sub : ∀ x, symIndicator s x = true → symIndicator s x = true := fun _ h => h
    have hsand := (re_inner_psd_sandwich hκ0 n ℓ s (symIndicator s) hS_sub ψ).1
    have hpert := abs_forrelation_sub_expected_le hρ hℓ s u hdev (symIndicator s) hS_sub ψ hψ
    exact ⟨ψ, hψ, by linarith [(abs_le.mp hpert).1]⟩
  · intro Δ hsub hcard ψ hψ
    have hB := re_inner_matrixB_le hκ0 hκ1 hℓ hs Δ hsub hcard ψ hψ
    have hsand := (re_inner_psd_sandwich hκ0 n ℓ s Δ hsub ψ).2
    have hpert := abs_forrelation_sub_expected_le hρ hℓ s u hdev Δ hsub ψ hψ
    linarith [(abs_le.mp hpert).2]

/-- **Lemma 7.3 (`lem:strong-instance`)**: for `κ ∈ [0, 1]`, `ρ ≥ 0`, and `ℓ ≥ 1`, a pair
`(symIndicator s, strongUSet u)` sampled from `strongWeight κ n ℓ` is a `(t₁, t₂, v)`-strong yes
instance except with probability at most `ℓ^6 / 2^n + 2 ℓ^2 exp(-ρ^2 2^n / (2 ℓ^2))`
([BostanciHaferkampNirkheZhandry2026], Lemma 7.3). -/
theorem strongWeight_not_isStrongYes_le {n ℓ v : ℕ} (hℓ : 0 < ℓ) {κ ρ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hρ : 0 ≤ ρ) :
    let t₁ : ℝ := (1 + κ) / 2 + (v : ℝ) / (ℓ : ℝ) + ρ
    let t₂ : ℝ := (1 + 3 * κ) / 2 - 15 * κ ^ 2 / 4 - 5 * κ / (ℓ : ℝ) - ρ
    ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
      (by classical exact
        if ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u) then
          strongWeight κ n ℓ s u
        else 0) ≤
      (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n +
        2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2))) := by
  classical
  intro t₁ t₂
  have hsplit (s : Sym (BitString n) ℓ) :
      ∑ u : BitString n → Bool,
        (if ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u) then
          strongWeight κ n ℓ s u else 0) ≤
        (if ¬IsGoodSym s then strongWeightS n ℓ s else 0) +
          strongWeightS n ℓ s *
            (2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2)))) := by
    by_cases hs : IsGoodSym s
    · rw [ite_eq_right (not_not.mpr hs), zero_add]
      have hpt (u : BitString n → Bool) :
          (if ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u) then
            strongWeight κ n ℓ s u else 0) ≤
          strongWeightS n ℓ s *
            (if ∃ x ∈ s, ∃ x' ∈ s,
                ρ / (ℓ : ℝ) ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| then
              strongWeightU κ n ℓ s u else 0) := by
        by_cases hbad : ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u)
        · have hex : ∃ x ∈ s, ∃ x' ∈ s,
              ρ / (ℓ : ℝ) ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'| := by
            by_contra hno
            push Not at hno
            exact hbad (isStrongYes_of_isGood_and_dev hℓ hκ0 hκ1 hρ hs
              fun x hx x' hx' => (hno x hx x' hx').le)
          rw [ite_eq_left hbad, ite_eq_left hex, strongWeight]
        · rw [ite_eq_right hbad]
          refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_
          by_cases hex : ∃ x ∈ s, ∃ x' ∈ s,
              ρ / (ℓ : ℝ) ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'|
          · rw [ite_eq_left hex]; exact strongWeightU_nonneg hκ0 n ℓ s u
          · rw [ite_eq_right hex]
      calc ∑ u : BitString n → Bool,
            (if ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u) then
              strongWeight κ n ℓ s u else 0)
          ≤ strongWeightS n ℓ s *
              ∑ u : BitString n → Bool,
                (if ∃ x ∈ s, ∃ x' ∈ s,
                    ρ / (ℓ : ℝ) ≤ |forrelationEntryReal x x' u - expectedEntryReal κ n ℓ s x x'|
                  then strongWeightU κ n ℓ s u else 0) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun u _ => hpt u
        _ ≤ strongWeightS n ℓ s *
              (2 * (ℓ : ℝ) ^ 2 * Real.exp (-((ρ / (ℓ : ℝ)) ^ 2 * (2 : ℝ) ^ n / 2))) :=
            mul_le_mul_of_nonneg_left
              (sum_strongWeightU_exists_entry_dev_le hκ0 (by positivity) n ℓ s)
              (div_nonneg (Nat.cast_nonneg _) (by positivity))
        _ = strongWeightS n ℓ s *
              (2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2)))) := by
            have harg : (ρ / (ℓ : ℝ)) ^ 2 * (2 : ℝ) ^ n / 2 =
                ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2) := by ring
            rw [harg]
    · rw [ite_eq_left hs]
      have hle : ∑ u : BitString n → Bool,
          (if ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u) then
            strongWeight κ n ℓ s u else 0) ≤ strongWeightS n ℓ s := by
        calc ∑ u : BitString n → Bool,
              (if ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u) then
                strongWeight κ n ℓ s u else 0)
            ≤ ∑ u : BitString n → Bool, strongWeight κ n ℓ s u := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hbad : ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u)
              · rw [ite_eq_left hbad]
              · rw [ite_eq_right hbad]; exact strongWeight_nonneg hκ0 n ℓ s u
          _ = strongWeightS n ℓ s * ∑ u : BitString n → Bool, strongWeightU κ n ℓ s u := by
              simp only [strongWeight, Finset.mul_sum]
          _ = strongWeightS n ℓ s := by rw [sum_strongWeightU, mul_one]
      have hnn : 0 ≤ strongWeightS n ℓ s *
          (2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2)))) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity)
      linarith
  calc ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        (if ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u) then
          strongWeight κ n ℓ s u else 0)
      ≤ ∑ s : Sym (BitString n) ℓ,
          ((if ¬IsGoodSym s then strongWeightS n ℓ s else 0) +
            strongWeightS n ℓ s *
              (2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2))))) :=
        Finset.sum_le_sum fun s _ => hsplit s
    _ = (∑ s : Sym (BitString n) ℓ, if ¬IsGoodSym s then strongWeightS n ℓ s else 0) +
          (∑ s : Sym (BitString n) ℓ, strongWeightS n ℓ s) *
            (2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2)))) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n +
          1 * (2 * (ℓ : ℝ) ^ 2 * Real.exp (-(ρ ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2)))) := by
        rw [sum_strongWeightS]
        linarith [sum_strongWeightS_not_isGoodSym_le n ℓ]
    _ = _ := by rw [one_mul]

/-- Concrete `(57/100, 59/100, v)` specialization of Lemma 7.3 at `κ = 1/10`, `ρ = 1/1000`,
`500 ≤ ℓ`, and `100 * v ≤ ℓ` ([BostanciHaferkampNirkheZhandry2026], Section 7). -/
theorem strongWeight_not_isStrongYes_concrete_le {n ℓ v : ℕ} (hℓ : 500 ≤ ℓ) (hv : 100 * v ≤ ℓ) :
    ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
      (by classical exact
        if ¬IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u) then
          strongWeight (1 / 10) n ℓ s u
        else 0) ≤
      (ℓ : ℝ) ^ 6 / (2 : ℝ) ^ n +
        2 * (ℓ : ℝ) ^ 2 * Real.exp (-((2 : ℝ) ^ n / (2000000 * (ℓ : ℝ) ^ 2))) := by
  classical
  have hℓpos : 0 < ℓ := by omega
  have hℓr : (500 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hvr : 100 * (v : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hv
  let t₁ : ℝ := (1 + (1 / 10 : ℝ)) / 2 + (v : ℝ) / (ℓ : ℝ) + 1 / 1000
  let t₂ : ℝ := (1 + 3 * (1 / 10 : ℝ)) / 2 - 15 * (1 / 10 : ℝ) ^ 2 / 4 -
    5 * (1 / 10 : ℝ) / (ℓ : ℝ) - 1 / 1000
  have h1 : t₁ ≤ 57 / 100 := by
    have hvℓ : (v : ℝ) / (ℓ : ℝ) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp only [t₁]
    linarith
  have h2 : (59 / 100 : ℝ) ≤ t₂ := by
    have h5ℓ : 5 * (1 / 10 : ℝ) / (ℓ : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp only [t₂]
    linarith
  have hlem := strongWeight_not_isStrongYes_le (n := n) (ℓ := ℓ) (v := v) hℓpos
    (κ := 1 / 10) (ρ := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
  have hmono :
      ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        (if ¬IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u) then
          strongWeight (1 / 10) n ℓ s u else 0) ≤
      ∑ s : Sym (BitString n) ℓ, ∑ u : BitString n → Bool,
        (if ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u) then
          strongWeight (1 / 10) n ℓ s u else 0) := by
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun u _ => ?_
    by_cases h : IsStrongYesInstance (57 / 100) (59 / 100) v (symIndicator s) (strongUSet u)
    · rw [ite_eq_right (not_not.mpr h)]
      by_cases h' : ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u)
      · rw [ite_eq_left h']; exact strongWeight_nonneg (by norm_num) n ℓ s u
      · rw [ite_eq_right h']
    · have h' : ¬IsStrongYesInstance t₁ t₂ v (symIndicator s) (strongUSet u) :=
        fun hstrong => h (hstrong.mono h1 h2)
      rw [ite_eq_left h, ite_eq_left h']
  refine hmono.trans ?_
  have heq : (1 / 1000 : ℝ) ^ 2 * (2 : ℝ) ^ n / (2 * (ℓ : ℝ) ^ 2) =
      (2 : ℝ) ^ n / (2000000 * (ℓ : ℝ) ^ 2) := by ring
  simpa only [t₁, t₂, heq] using hlem

/-- Concrete non-vacuity check: at `n = 100`, `ℓ = 500`, `v = 5`, Lemma 7.3's failure-probability
upper bound is strictly less than `1`, witnessing that strong yes instances exist with positive
weight under `strongWeight (1 / 10) 100 500`. -/
private example :
    ∑ s : Sym (BitString 100) 500, ∑ u : BitString 100 → Bool,
      (by classical exact
        if ¬IsStrongYesInstance (57 / 100) (59 / 100) 5 (symIndicator s) (strongUSet u) then
          strongWeight (1 / 10) 100 500 s u
        else 0) < (1 : ℝ) := by
  refine (strongWeight_not_isStrongYes_concrete_le (n := 100) (ℓ := 500) (v := 5)
    (by norm_num) (by norm_num)).trans_lt ?_
  have h2pow : (2 : ℝ) ^ (100 : ℕ) = ((2 : ℝ) ^ (10 : ℕ)) ^ (10 : ℕ) := by
    rw [show (100 : ℕ) = 10 * 10 from rfl, pow_mul]
  have h1 : ((500 : ℝ) ^ 6) / (2 : ℝ) ^ 100 < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity), h2pow]
    norm_num
  have h2 : 2 * (500 : ℝ) ^ 2 *
      Real.exp (-((2 : ℝ) ^ 100 / (2000000 * (500 : ℝ) ^ 2))) < 1 / 4 := by
    have harg : (10 ^ 7 : ℝ) ≤ (2 : ℝ) ^ 100 / (2000000 * (500 : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity), h2pow]
      norm_num
    have hexp : Real.exp (-((2 : ℝ) ^ 100 / (2000000 * (500 : ℝ) ^ 2))) ≤ (10 ^ 7 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (by positivity) ?_
      linarith [Real.add_one_le_exp ((2 : ℝ) ^ 100 / (2000000 * (500 : ℝ) ^ 2))]
    calc 2 * (500 : ℝ) ^ 2 * Real.exp (-((2 : ℝ) ^ 100 / (2000000 * (500 : ℝ) ^ 2)))
        ≤ 2 * (500 : ℝ) ^ 2 * (10 ^ 7 : ℝ)⁻¹ := by gcongr
      _ < 1 / 4 := by norm_num
  linarith

end StrongYesLemma

end Cslib.Complexity.ClassicalOracleQMA
