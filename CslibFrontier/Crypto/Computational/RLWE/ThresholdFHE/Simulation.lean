/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
public import CslibFrontier.Languages.Probabilistic.Sharing
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import Mathlib.Tactic.Abel

/-!
# Unconditional Statistical Simulation for 1-Round Threshold BFV and BGV Decryption

Formalizes unconditional statistical simulation of 1-round threshold partial decryption with
polynomial noise smudging (zero computational assumptions), covering both single-ciphertext (`dist`)
and fixed-`Q` shared-key multi-ciphertext (`CloseTo`) transcripts under:

1. **Additive `n`-of-`n` secret sharing**: single-ciphertext (`AdditiveView`, `additiveReal`,
   `additiveSim`, `bfvAdditiveReal`, `bfvAdditiveSim`, `bgvAdditiveReal`, `bgvAdditiveSim`,
   `partialDecrypt_sim_dist_le`, `bfv_partialDecrypt_sim_dist_le`,
   `bgv_partialDecrypt_sim_dist_le`) and shared-key `Q`-ciphertext (`MultiAdditiveView`,
   `multiAdditiveReal`, `multiAdditiveSim`, `partialDecrypt_multi_closeTo`, with canonical honest
   pivot `canonicalHonest`, `canonicalHonest_mem_sdiff`, and the shared combined-smudging pivot
   lemma `polySmudging_sum_sub_closeTo_of_ne_univ`). For any proper corrupt coalition
   `C ≠ Finset.univ`, real and simulated transcripts (given only `(cts, targets)`) satisfy
   `CloseTo` within `∑ k, ENNReal.ofReal ((d * B_e k : ℝ) / (2 * B_sm + 1))` (and `dist` at most
   `(d * B_e : ℝ) / (2 * B_sm + 1)` for a single ciphertext).
2. **General monotone access structures via `replicatedAccessScheme`**: single-ciphertext
   (`ReplicatedView`, `replicatedReal`, `replicatedSim`, `bfvReplicatedReal`, `bfvReplicatedSim`,
   `bgvReplicatedReal`, `bgvReplicatedSim`, `replicated_partialDecrypt_sim_dist_le`,
   `bfv_replicated_partialDecrypt_sim_dist_le`, `bgv_replicated_partialDecrypt_sim_dist_le`) and
   shared-key `Q`-ciphertext (`MultiReplicatedView`, `multiReplicatedReal`, `multiReplicatedSim`,
   `replicated_partialDecrypt_multi_closeTo`, with pivot/effective-share definitions
   `canonicalHiddenSet`, `replicatedCanonicalHonest`, `replicatedCanonicalHonest_mem_sdiff`,
   `replicatedEff`, `replicatedEff_replicateView_corrupt_eq`). For any monotone access structure
   `A` (`¬ A.authorized ∅`), authorized decrypting coalition `S`, and unauthorized corrupt
   coalition `C`, real and simulated transcripts satisfy the same `CloseTo` and `dist` bounds.

## Scope and modeling boundaries

* Models single-ciphertext and fixed-`Q` shared-key multi-ciphertext 1-round static passive
  (honest-but-curious) partial-decryption transcripts given fixed ciphertexts `cts` whose phases
  equal `targets k + castPoly (scale • errs k)` with `‖errs k‖_∞ ≤ B_e k` under one secret sharing
  and fresh independent smudging polynomials per decryption. The simulators (`additiveSim`,
  `multiAdditiveSim`, `replicatedSim`, `multiReplicatedSim`) are `noncomputable` ideal `PMF`s with
  no PPT efficiency witness; adaptive corruption and distributed key generation are outside scope.
* Primary paper PDFs were not locally inspected for internal theorem or section locators; no
  `CslibFrontierResults/` entries are claimed.

## References

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared Single-Honest-Pivot Smudging Core -/

section PivotCore

private theorem smudging_rat_nonneg (d B_e B_sm : ℕ) :
    0 ≤ ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) zero_le_one)

/-- Partition a dependent map on `U.erase x₀` into maps on `A ⊆ U` (when `x₀ ∉ A`) and
`(U \ A).erase x₀`. -/
private def splitEraseEquiv {α : Type*} [DecidableEq α] {G : Type*} {U A : Finset α}
    (hAU : A ⊆ U) {x₀ : α} (hx₀A : x₀ ∉ A) :
    (((i : A) → G) × ((i : ↥((U \ A).erase x₀)) → G)) ≃ ((i : ↥(U.erase x₀)) → G) where
  toFun p i :=
    if hi : i.val ∈ A then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp i.property).1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp i.property).2, hi⟩⟩⟩
  invFun f :=
    (fun i => f ⟨i.val, Finset.mem_erase.mpr ⟨fun h => hx₀A (h ▸ i.property), hAU i.property⟩⟩,
     fun i => f ⟨i.val, Finset.mem_erase.mpr
       ⟨(Finset.mem_erase.mp i.property).1,
         (Finset.mem_sdiff.mp (Finset.mem_erase.mp i.property).2).1⟩⟩)
  left_inv p := by
    ext ⟨i, hi⟩
    · simp [hi]
    · have hiA : i ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).2
      simp [hiA]
  right_inv f := by
    ext ⟨i, hi⟩
    by_cases hiA : i ∈ A <;> simp [hiA]

/-- Single-ciphertext honest partial-decryption vector constructed by placing smudged noise `z`
into the honest pivot coordinate `hstar ∈ S \ C`. -/
private def pivotSingleRow {Party : Type*} [DecidableEq Party] {d q : ℕ}
    (S C : Finset Party) (hstar : Party) (scale : ℤ) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (eff : Party → Negacyclic (ZMod q) d)
    (e_rem : ↥((S \ C).erase hstar) → Negacyclic ℤ d) (z : Negacyclic ℤ d) :
    ↥(S \ C) → Negacyclic (ZMod q) d :=
  fun i =>
    if hi : i.val = hstar then
      ct.body - target_pub - (∑ j ∈ S.erase hstar, ct.mask * eff j) + castPoly (scale • z)
    else
      partialScaled scale ct (eff i.val)
        (e_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩)

/-- Single-ciphertext honest-pivot smudging `CloseTo` bound: given fixed `eff` and
`ct.phase s = target_pub + castPoly (scale • e)` with `‖e‖_∞ ≤ B_e`, replacing the honest pivot
secret `s - ∑ j ∈ S.erase hstar, eff j` by simulated `ct.body - target_pub - ∑ ...` incurs
`CloseTo` error at most `ENNReal.ofReal ((d * B_e : ℝ) / (2 * B_sm + 1))`. -/
private theorem pivot_singleRow_closeTo {Party : Type*} [DecidableEq Party]
    {d q B_e B_sm : ℕ} (S C : Finset Party) {hstar : Party} (hhstar : hstar ∈ S \ C)
    (scale : ℤ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (eff : Party → Negacyclic (ZMod q) d) :
    CloseTo
      ((piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
        partialScaled scale ct
          (if i.val = hstar then s - ∑ j ∈ S.erase hstar, eff j else eff i.val) (e_sm i))
      ((piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
        if i.val = hstar then
          ct.body - target_pub - (∑ j ∈ S.erase hstar, ct.mask * eff j) +
            castPoly (scale • e_sm i)
        else partialScaled scale ct (eff i.val) (e_sm i))
      (ENNReal.ofReal (((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1))) := by
  let hstar_sdiff : ↥(S \ C) := ⟨hstar, hhstar⟩
  have hct1s : ct.mask * s = ct.body - target_pub - castPoly (scale • e) := by
    have := congrArg (ct.body - ·) hphase
    simp only [Ciphertext.phase] at this
    linear_combination this
  have hsplit {f : (↥(S \ C) → Negacyclic ℤ d) → ↥(S \ C) → Negacyclic (ZMod q) d}
      {g : (↥((S \ C).erase hstar) → Negacyclic ℤ d) → Negacyclic ℤ d →
        ↥(S \ C) → Negacyclic (ZMod q) d}
      (hg : ∀ e_rem z, f (combineFinsetElem hstar_sdiff z e_rem) = g e_rem z) :
      (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map f =
        (piFintype fun _ : ↥((S \ C).erase hstar) => polyUniformPMF d B_sm).bind fun e_rem =>
          (polyUniformPMF d B_sm).map (g e_rem) := by
    rw [piFintype_finset_eq_bind_erase hstar_sdiff (fun _ => polyUniformPMF d B_sm),
      _root_.PMF.map_bind]
    exact congrArg _ (funext fun e_rem => by
      rw [_root_.PMF.map_comp]
      congr 1
      exact funext (hg e_rem))
  rw [hsplit (g := fun e_rem z => pivotSingleRow S C hstar scale ct target_pub eff e_rem (z - e))
    fun e_rem z => funext fun ⟨i, hiSC⟩ => by
      by_cases hih : i = hstar
      · subst hih
        simp only [pivotSingleRow, combineFinsetElem, hstar_sdiff, ite_true, dite_true,
          partialScaled, mul_sub, Finset.mul_sum, smul_sub, map_sub]
        rw [hct1s]; abel
      · have hne : (⟨i, hiSC⟩ : ↥(S \ C)) ≠ hstar_sdiff := fun h => hih (congrArg Subtype.val h)
        simp [pivotSingleRow, combineFinsetElem, hih, hne],
    hsplit (g := pivotSingleRow S C hstar scale ct target_pub eff) fun e_rem z =>
      funext fun ⟨i, hiSC⟩ => by
        by_cases hih : i = hstar
        · subst hih; simp [pivotSingleRow, combineFinsetElem, hstar_sdiff]
        · have hne : (⟨i, hiSC⟩ : ↥(S \ C)) ≠ hstar_sdiff := fun h => hih (congrArg Subtype.val h)
          simp [pivotSingleRow, combineFinsetElem, hih, hne]]
  refine CloseTo.bind_right _ fun e_rem _ => ?_
  have hL : (polyUniformPMF d B_sm).map
      (fun z => pivotSingleRow S C hstar scale ct target_pub eff e_rem (z - e)) =
      ((polyUniformPMF d B_sm).map (· - e)).map
        (pivotSingleRow S C hstar scale ct target_pub eff e_rem) := by
    rw [_root_.PMF.map_comp]; rfl
  rw [hL]
  refine (((polySmudging_sub_closeTo (B_sm := B_sm) e he).map
    (pivotSingleRow S C hstar scale ct target_pub eff e_rem)).symm).mono (le_of_eq ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  push_cast
  rfl

private theorem pivot_multiPartialDecrypt_closeTo {Party α β V : Type*} [DecidableEq Party]
    {d q Q B_sm : ℕ} (S C : Finset Party) {hstar : Party} (hhstar : hstar ∈ S \ C)
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e k : ℤ))
    (visLaw : PMF α) (hidLaw : α → PMF β)
    (visOf : α → V) (eff : α → β → Party → Negacyclic (ZMod q) d)
    (realLaw simLaw : PMF (V × (Fin Q → ↥(S \ C) → Negacyclic (ZMod q) d)))
    (hreal : realLaw = visLaw.bind fun a => (hidLaw a).bind fun b =>
      (PMF.piFin fun k : Fin Q =>
        (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
          partialScaled scale (cts k)
            (if i.val = hstar then s - ∑ j ∈ S.erase hstar, eff a b j else eff a b i.val)
            (e_sm i)).map (visOf a, ·))
    (hsim : simLaw = visLaw.bind fun a => (hidLaw a).bind fun b =>
      (PMF.piFin fun k : Fin Q =>
        (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
          if i.val = hstar then
            (cts k).body - targets k - (∑ j ∈ S.erase hstar, (cts k).mask * eff a b j) +
              castPoly (scale • e_sm i)
          else partialScaled scale (cts k) (eff a b i.val) (e_sm i)).map (visOf a, ·)) :
    CloseTo realLaw simLaw
      (∑ k : Fin Q, ENNReal.ofReal (((d : ℝ) * (B_e k : ℝ)) / (2 * (B_sm : ℝ) + 1))) := by
  rw [hreal, hsim]
  refine CloseTo.bind_right _ fun a _ => CloseTo.bind_right _ fun b _ => ?_
  exact (CloseTo.piFin_sum fun k =>
    pivot_singleRow_closeTo S C hhstar scale s (cts k) (targets k) (errs k)
      (hphase k) (he k) (eff a b)).map (visOf a, ·)

private theorem map_fst_piFin_one {α β : Type*} (a : α) (μ : PMF β) :
    ((PMF.piFin fun _ : Fin 1 => μ).map (a, ·)).map (fun p => (p.1, p.2 0)) = μ.map (a, ·) := by
  rw [_root_.PMF.map_comp,
    show (fun p : α × (Fin 1 → β) => (p.1, p.2 0)) ∘ (a, ·) = (a, ·) ∘ (fun f => f 0) from rfl,
    ← _root_.PMF.map_comp, PMF.piFin_map_eval]

end PivotCore

/-! ### Part A: Additive `n`-of-`n` Threshold Partial-Decryption Simulation -/

/-- Adversary transcript space for additive `n`-of-`n` 1-round threshold decryption: corrupt shares
`(s_i)_{i ∈ C}` paired with honest partial decryptions `(p_i)_{i ∈ univ \ C}`. -/
abbrev AdditiveView (d q : ℕ) {n : ℕ} (C : Finset (Fin n)) : Type :=
  ((i : C) → Negacyclic (ZMod q) d) × ((i : ↥(Finset.univ \ C)) → Negacyclic (ZMod q) d)

/-- Canonical honest party `min' (univ \ C)` chosen for a proper corrupt coalition
`C ≠ Finset.univ`. -/
def canonicalHonest {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : Fin n :=
  (Finset.univ \ C).min' (Finset.sdiff_nonempty.mpr fun h => hC (Finset.eq_univ_iff_forall.mpr
    fun i => h (Finset.mem_univ i)))

/-- `canonicalHonest C hC` lies in `Finset.univ \ C`. -/
theorem canonicalHonest_mem_sdiff {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    canonicalHonest C hC ∈ Finset.univ \ C :=
  Finset.min'_mem _ _

private theorem canonicalHonest_not_mem {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    canonicalHonest C hC ∉ C :=
  (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2

/-- Combined-smudging pivot lemma: for any proper corrupt coalition `C ≠ Finset.univ` and bounded
polynomial `e` (`∀ r, |e.coeffs r| ≤ B_e`), pivoting on `canonicalHonest C hC ∉ C` absorbs `e` into
that honest party's uniform smudging polynomial while keeping `C`'s exposed smudging coins
identical, giving `CloseTo` distance at most `(d * B_e) / (2 * B_sm + 1)`. -/
theorem polySmudging_sum_sub_closeTo_of_ne_univ {d n B_e B_sm : ℕ}
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (e : Negacyclic ℤ d) (he : ∀ r : Fin d, |e.coeffs r| ≤ (B_e : ℤ)) :
    CloseTo
      ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (e - ∑ i : Fin n, e_sm i, fun i : C => e_sm i.val))
      ((piFintype fun _ : Fin n => polyUniformPMF d B_sm).map fun e_sm =>
        (-(∑ i : Fin n, e_sm i), fun i : C => e_sm i.val))
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  let x₀ : ↥(Finset.univ : Finset (Fin n)) := ⟨canonicalHonest C hC, Finset.mem_univ _⟩
  have hnotC : x₀.val ∉ C := canonicalHonest_not_mem C hC
  let σ : Fin n ≃ ↥(Finset.univ : Finset (Fin n)) := (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
  have hpi : (piFintype fun _ : Fin n => polyUniformPMF d B_sm) =
      (piFintype fun _ : ↥(Finset.univ : Finset (Fin n)) => polyUniformPMF d B_sm).map
        fun f i => f (σ i) := by
    rw [piFintype_eq_map_piFin _ (Equiv.refl (Fin n)), piFintype_eq_map_piFin _ σ,
      _root_.PMF.map_comp]
    rfl
  have hsum_comb z (e_rem : ↥((Finset.univ : Finset (Fin n)).erase x₀.val) → Negacyclic ℤ d) :
      ∑ i : Fin n, combineFinsetElem x₀ z e_rem (σ i) =
        z + ∑ j : ↥((Finset.univ : Finset (Fin n)).erase x₀.val), e_rem j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀.val),
      ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).erase x₀.val)]
    refine congrArg₂ (· + ·) (by simp [combineFinsetElem, σ]) (Finset.sum_congr rfl fun j _ => ?_)
    exact dite_eq_right fun h => (Finset.mem_erase.mp j.property).1 (congrArg Subtype.val h)
  have hcoins z (e_rem : ↥((Finset.univ : Finset (Fin n)).erase x₀.val) → Negacyclic ℤ d) (i : C) :
      combineFinsetElem x₀ z e_rem (σ i.val) =
        e_rem ⟨i.val, Finset.mem_erase.mpr
          ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩ :=
    dite_eq_right fun h => hnotC (congrArg Subtype.val h ▸ i.property)
  rw [hpi, piFintype_finset_eq_bind_erase x₀ (fun _ => polyUniformPMF d B_sm)]
  simp only [_root_.PMF.map_bind]
  refine CloseTo.bind_right _ fun e_rem _ => ?_
  let c : (i : C) → Negacyclic ℤ d := fun i =>
    e_rem ⟨i.val, Finset.mem_erase.mpr ⟨fun h => hnotC (h ▸ i.property), Finset.mem_univ _⟩⟩
  let g : Negacyclic ℤ d → Negacyclic ℤ d × ((i : C) → Negacyclic ℤ d) := fun x =>
    (-(∑ j : ↥((Finset.univ : Finset (Fin n)).erase x₀.val), e_rem j) - x, c)
  have hL : ∀ z, (e - ∑ i : Fin n, combineFinsetElem x₀ z e_rem (σ i),
      fun i : C => combineFinsetElem x₀ z e_rem (σ i.val)) = g (z - e) := fun z =>
    Prod.ext (by
      rw [hsum_comb]
      dsimp only [g]
      abel) (funext (hcoins z e_rem))
  have hR : ∀ z, (-(∑ i : Fin n, combineFinsetElem x₀ z e_rem (σ i)),
      fun i : C => combineFinsetElem x₀ z e_rem (σ i.val)) = g z := fun z =>
    Prod.ext (by
      rw [hsum_comb]
      exact neg_add_rev _ _ |>.trans (sub_eq_add_neg _ _).symm) (funext (hcoins z e_rem))
  simp only [_root_.PMF.map_comp, Function.comp_def, hL, hR]
  rw [show ((polyUniformPMF d B_sm).map fun z => g (z - e)) =
    ((polyUniformPMF d B_sm).map (· - e)).map g from
      (_root_.PMF.map_comp (· - e) (polyUniformPMF d B_sm) g).symm]
  exact (polySmudging_sub_closeTo (B_sm := B_sm) e he).symm.map g

/-- Real 1-round threshold partial-decryption transcript under uniform additive `n`-of-`n` secret
sharing: adversary sees corrupt shares `(s_i)_{i ∈ C}` and honest partial decryptions
`(ct.mask * s_i + castPoly (scale • e_sm_i))_{i ∉ C}`. -/
noncomputable def additiveReal {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (C : Finset (Fin n)) : PMF (AdditiveView d q C) :=
  (ProbComp.eval (ProbComp.sampleAdditiveShares n s)).bind fun shares =>
    (piFintype fun _ : ↥(Finset.univ \ C) => polyUniformPMF d B_sm).map fun e_sm =>
      (fun i : C => shares i.val, fun i : ↥(Finset.univ \ C) =>
        partialScaled scale ct (shares i.val) (e_sm i))

/-- Simulator for honest partial decryptions given only `(ct, target_pub, s_C)` (no knowledge of
`s` or ciphertext error `e`): draws fresh uniform shares outside `{h*} ∪ C` and sets `h*`'s
partial decryption so that, together with partial decryptions `partialScaled scale ct (s_j) e_sm_j`
for all `j ≠ h*`, the partial decryptions sum to
`ct.body - target_pub + castPoly (scale • ∑ j, e_sm_j)` and `combine` yields
`target_pub - castPoly (scale • ∑ j, e_sm_j)`. -/
private noncomputable def additiveSimOfCorrupt {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (s_C : (i : C) → Negacyclic (ZMod q) d) :
    PMF ((i : ↥(Finset.univ \ C)) → Negacyclic (ZMod q) d) :=
  let hstar := canonicalHonest C hC
  (PMF.uniformOfFintype ((i : ↥((Finset.univ \ C).erase hstar)) → Negacyclic (ZMod q) d)).bind
    fun s_rem =>
      (piFintype fun _ : ↥(Finset.univ \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
        if hi : i.val = hstar then
          ct.body - target_pub - (∑ j : C, ct.mask * s_C j) -
            (∑ j : ↥((Finset.univ \ C).erase hstar), ct.mask * s_rem j) + castPoly (scale • e_sm i)
        else
          partialScaled scale ct (s_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩) (e_sm i)

/-- Full simulated additive `n`-of-`n` 1-round partial-decryption transcript given
`(ct, target_pub)`: corrupt shares are uniform, independent of `s`. -/
noncomputable def additiveSim {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (AdditiveView d q C) :=
  (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
    (additiveSimOfCorrupt scale B_sm ct target_pub C hC s_C).map (s_C, ·)

/-- Real additive `n`-of-`n` threshold BFV partial-decryption transcript (`scale = 1`). -/
@[expose] noncomputable def bfvAdditiveReal {d q n : ℕ} [NeZero q]
    (B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (C : Finset (Fin n)) : PMF (AdditiveView d q C) :=
  additiveReal 1 B_sm s ct C

/-- Simulated additive `n`-of-`n` threshold BFV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def bfvAdditiveSim {d t q n : ℕ} [NeZero q]
    (B_sm : ℕ) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (AdditiveView d q C) :=
  additiveSim 1 B_sm ct (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) C hC

/-- Real additive `n`-of-`n` threshold BGV partial-decryption transcript (`scale = t`). -/
@[expose] noncomputable def bgvAdditiveReal {d q n : ℕ} [NeZero q]
    (t B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (C : Finset (Fin n)) : PMF (AdditiveView d q C) :=
  additiveReal (t : ℤ) B_sm s ct C

/-- Simulated additive `n`-of-`n` threshold BGV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def bgvAdditiveSim {d q n : ℕ} [NeZero q]
    (t B_sm : ℕ) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (AdditiveView d q C) :=
  additiveSim (t : ℤ) B_sm ct (castPoly (centerLiftPoly m)) C hC

/-- Adversary transcript space for `Q`-ciphertext shared-key additive `n`-of-`n` threshold
decryption: corrupt shares `(s_i)_{i ∈ C}` paired with `Q` honest partial-decryption tuples. -/
abbrev MultiAdditiveView (d q Q : ℕ) {n : ℕ} (C : Finset (Fin n)) : Type :=
  ((i : C) → Negacyclic (ZMod q) d) × (Fin Q → (i : ↥(Finset.univ \ C)) → Negacyclic (ZMod q) d)

/-- Real `Q`-ciphertext shared-key additive `n`-of-`n` partial-decryption transcript: one uniform
additive secret sharing `shares` of `s` is reused across all `Q` ciphertexts with fresh independent
smudging polynomials per decryption. -/
@[expose] noncomputable def multiAdditiveReal {d q n Q : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (C : Finset (Fin n)) : PMF (MultiAdditiveView d q Q C) :=
  (ProbComp.eval (ProbComp.sampleAdditiveShares n s)).bind fun shares =>
    (PMF.piFin fun k : Fin Q =>
      (piFintype fun _ : ↥(Finset.univ \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
        partialScaled scale (cts k) (shares i.val) (e_sm i)).map (fun i : C => shares i.val, ·)

/-- Simulated `Q`-ciphertext shared-key additive `n`-of-`n` partial-decryption transcript given
only `(cts, targets)`: samples corrupt shares `s_C` and non-pivot honest shares `s_rem` once, then
simulates all `Q` honest partial-decryption tuples consistently with fresh smudging noise. -/
@[expose] noncomputable def multiAdditiveSim {d q n Q : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (cts : Fin Q → Ciphertext d q)
    (targets : Fin Q → Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (MultiAdditiveView d q Q C) :=
  let hstar := canonicalHonest C hC
  (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
    (PMF.uniformOfFintype ((i : ↥((Finset.univ \ C).erase hstar)) → Negacyclic (ZMod q) d)).bind
      fun s_rem =>
        (PMF.piFin fun k : Fin Q =>
          (piFintype fun _ : ↥(Finset.univ \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
            if hi : i.val = hstar then
              (cts k).body - targets k - (∑ j : C, (cts k).mask * s_C j) -
                (∑ j : ↥((Finset.univ \ C).erase hstar), (cts k).mask * s_rem j) +
                castPoly (scale • e_sm i)
            else
              partialScaled scale (cts k)
                (s_rem ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩) (e_sm i)).map (s_C, ·)

/-- Simulated additive effective shares assigning `s_C` on `C`, `0` on `hstar`, and `s_rem`
outside. -/
private def additiveEff {G : Type*} [Zero G] {n : ℕ} (C : Finset (Fin n)) (hstar : Fin n)
    (s_C : (i : C) → G) (s_rem : (i : ↥((Finset.univ \ C).erase hstar)) → G) (i : Fin n) : G :=
  if hi : i ∈ C then s_C ⟨i, hi⟩
  else if h : i = hstar then 0
  else s_rem ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩

/-- Shared `Q`-ciphertext additive `n`-of-`n` partial-decryption `CloseTo` simulation bound:
reusing one additive secret sharing across `Q` ciphertexts with error bounds `B_e k` incurs
`CloseTo` distance at most `∑ k : Fin Q, ENNReal.ofReal ((d * B_e k : ℝ) / (2 * B_sm + 1))`. -/
theorem partialDecrypt_multi_closeTo {d q n Q B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e k : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    CloseTo (multiAdditiveReal scale B_sm s cts C)
      (multiAdditiveSim scale B_sm cts targets C hC)
      (∑ k : Fin Q, ENNReal.ofReal (((d : ℝ) * (B_e k : ℝ)) / (2 * (B_sm : ℝ) + 1))) := by
  classical
  have : NeZero n := ⟨fun h => by subst h; exact hC (Finset.eq_univ_of_forall fun i => i.elim0)⟩
  let Rq := Negacyclic (ZMod q) d
  let hstar := canonicalHonest C hC
  have hhstar : hstar ∈ Finset.univ \ C := canonicalHonest_mem_sdiff C hC
  have hnotC : hstar ∉ C := canonicalHonest_not_mem C hC
  let eqv := splitEraseEquiv (G := Rq) (Finset.subset_univ C) hnotC
  let eff := additiveEff (G := Rq) C hstar
  have heff_sum (s_C : (i : C) → Rq) (s_rem : (i : ↥((Finset.univ \ C).erase hstar)) → Rq) :
      ∑ j ∈ Finset.univ.erase hstar, eff s_C s_rem j =
        ∑ k : ↥(Finset.univ.erase hstar), eqv (s_C, s_rem) k := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by
      by_cases hjC : j ∈ C <;>
        simp [eff, additiveEff, eqv, splitEraseEquiv, hjC, (Finset.mem_erase.mp hj).1]
  refine pivot_multiPartialDecrypt_closeTo Finset.univ C hhstar scale s cts targets errs B_e
    hphase he (PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _) id eff _ _ ?_ ?_
  · unfold multiAdditiveReal
    rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase hstar s, _root_.PMF.bind_map,
      ← PMF.uniformOfFintype_map_equiv eqv, _root_.PMF.bind_map, ← PMF.uniformOfFintype_prod,
      _root_.PMF.bind_bind]
    refine congrArg _ (funext fun s_C => ?_)
    rw [_root_.PMF.bind_map]
    refine congrArg _ (funext fun s_rem =>
      congrArg₂ _root_.PMF.map ?_ (congrArg PMF.piFin (funext fun k =>
        congrArg (_root_.PMF.map · _) (funext fun e_sm => funext fun ⟨i, hi⟩ => ?_))))
    · funext rest
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl
      have hne : i ≠ hstar := fun h => hnotC (h ▸ hi)
      simp [ProbComp.completeSharesErase, hne, eqv, splitEraseEquiv, hi]
    · by_cases hih : i = hstar
      · simp [hih, ProbComp.completeSharesErase, heff_sum]
      · simp [hih, ProbComp.completeSharesErase, eff, additiveEff, eqv, splitEraseEquiv,
          (Finset.mem_sdiff.mp hi).2]
  · dsimp only [multiAdditiveSim]
    refine congrArg _ (funext fun s_C => congrArg _ (funext fun s_rem =>
      congrArg (_root_.PMF.map (s_C, ·)) (congrArg PMF.piFin (funext fun k =>
        congrArg (_root_.PMF.map · _) (funext fun e_sm => funext fun ⟨i, hi⟩ => ?_)))))
    by_cases hih : i = hstar
    · subst hih
      have hsub : C ⊆ Finset.univ.erase hstar :=
        Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnotC⟩
      have h1 : ∑ j : C, (cts k).mask * eff s_C s_rem j.val = ∑ j : C, (cts k).mask * s_C j :=
        Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [eff, additiveEff, hj]
      have h2 : ∑ j : ↥((Finset.univ \ C).erase hstar), (cts k).mask * eff s_C s_rem j.val =
          ∑ j : ↥((Finset.univ \ C).erase hstar), (cts k).mask * s_rem j :=
        Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by
          simp [eff, additiveEff, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2,
            (Finset.mem_erase.mp hj).1]
      rw [dite_eq_left rfl, ite_eq_left rfl, ← Finset.sum_sdiff hsub,
        show Finset.univ.erase hstar \ C = (Finset.univ \ C).erase hstar by ext; simp,
        ← Finset.sum_coe_sort C (fun j => (cts k).mask * eff s_C s_rem j), h1,
        ← Finset.sum_coe_sort ((Finset.univ \ C).erase hstar)
          (fun j => (cts k).mask * eff s_C s_rem j), h2]
      abel
    · rw [dite_eq_right hih, ite_eq_right hih]
      simp [eff, additiveEff, hih, (Finset.mem_sdiff.mp hi).2]

/-- Unified additive `n`-of-`n` unconditional statistical simulation: for any ciphertext with
`ct.phase s = target_pub + castPoly (scale • e)` (`‖e‖_∞ ≤ B_e`) and any proper corrupt coalition
`C ≠ Finset.univ`, the real and simulated 1-round partial-decryption transcripts have statistical
distance at most `(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem partialDecrypt_sim_dist_le {d q n B_e B_sm : ℕ} [NeZero q]
    (scale : ℤ) (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    dist (additiveReal scale B_sm s ct C) (additiveSim scale B_sm ct target_pub C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) := by
  refine (closeTo_ofReal_iff_dist_le (smudging_rat_nonneg d B_e B_sm)).mp ?_
  have hmap := (partialDecrypt_multi_closeTo (B_sm := B_sm) scale s (fun _ : Fin 1 => ct)
    (fun _ => target_pub) (fun _ => e) (fun _ => B_e) (fun _ => hphase) (fun _ => he) C hC).map
      (fun p => (p.1, p.2 0))
  have hreal : (multiAdditiveReal scale B_sm s (fun _ : Fin 1 => ct) C).map
      (fun p => (p.1, p.2 0)) = additiveReal scale B_sm s ct C := by
    simp only [multiAdditiveReal, additiveReal, _root_.PMF.map_bind, map_fst_piFin_one]
    simp only [_root_.PMF.map_comp]
    rfl
  have hsim : (multiAdditiveSim scale B_sm (fun _ : Fin 1 => ct) (fun _ => target_pub) C hC).map
      (fun p => (p.1, p.2 0)) = additiveSim scale B_sm ct target_pub C hC := by
    simp only [multiAdditiveSim, additiveSim, additiveSimOfCorrupt, _root_.PMF.map_bind,
      map_fst_piFin_one]
  simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hreal, hsim] using hmap

/-- Threshold BFV additive `n`-of-`n` simulation: for any proper corrupt coalition
`C ≠ Finset.univ`, real and simulated BFV partial decryptions have statistical distance
`≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem bfv_partialDecrypt_sim_dist_le {d t q n B_e B_sm : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    dist (bfvAdditiveReal B_sm s ct C) (bfvAdditiveSim B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  partialDecrypt_sim_dist_le 1 s ct (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) e
    (by simpa only [map_add, one_smul] using hphase) he C hC

/-- Threshold BGV additive `n`-of-`n` simulation: for any proper corrupt coalition `C ≠ Finset.univ`
and BGV phase `centerLiftPoly m + t • e` with `‖e‖_∞ ≤ B_e`, real and simulated BGV partial
decryptions have statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem bgv_partialDecrypt_sim_dist_le {d t q n B_e B_sm : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    dist (bgvAdditiveReal t B_sm s ct C) (bgvAdditiveSim t B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  partialDecrypt_sim_dist_le (t : ℤ) s ct (castPoly (centerLiftPoly m)) e
    (by simpa only [map_add] using hphase) he C hC

/-! ### Part B: General Monotone Access Structure Simulation via `replicatedAccessScheme` -/

section ReplicatedSimulation

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- Adversary transcript space for replicated-SS 1-round threshold decryption: `C`'s replicated
shares paired with the honest decryptors' partial decryptions over `S \ C`. -/
abbrev ReplicatedView (A : AccessStructure Party) [DecidablePred A.authorized]
    (d q : ℕ) (S C : Finset Party) : Type _ :=
  ((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) ×
    ((i : ↥(S \ C)) → Negacyclic (ZMod q) d)

/-- Canonical hidden share set `Tstar ∈ hiddenShares A C` for an unauthorized coalition `C`. -/
noncomputable def canonicalHiddenSet (A : AccessStructure Party)
    [DecidablePred A.authorized] (C : Finset Party) (hC : ¬ A.authorized C) : Finset Party :=
  Classical.choose (hiddenShares_nonempty A hC)

private theorem canonicalHiddenSet_mem (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) :
    canonicalHiddenSet A C hC ∈ hiddenShares A C :=
  Classical.choose_spec (hiddenShares_nonempty A hC)

private theorem canonicalHiddenSet_mem_maxUnqual (A : AccessStructure Party)
    [DecidablePred A.authorized] (C : Finset Party) (hC : ¬ A.authorized C) :
    canonicalHiddenSet A C hC ∈ maxUnqual A :=
  ((mem_hiddenShares A C _).mp (canonicalHiddenSet_mem A C hC)).1

private theorem subset_canonicalHiddenSet (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) :
    C ⊆ canonicalHiddenSet A C hC :=
  ((mem_hiddenShares A C _).mp (canonicalHiddenSet_mem A C hC)).2

/-- Canonical honest owner `replicatedOwner A S hS` of the pivot hidden share set. -/
noncomputable def replicatedCanonicalHonest (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C) : Party :=
  replicatedOwner A S hS ⟨canonicalHiddenSet A C hC, canonicalHiddenSet_mem_maxUnqual A C hC⟩

/-- `replicatedCanonicalHonest A S hS C hC` lies in `S \ C`. -/
theorem replicatedCanonicalHonest_mem_sdiff (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C) :
    replicatedCanonicalHonest A S hS C hC ∈ S \ C :=
  Finset.mem_sdiff.mpr ⟨replicatedOwner_mem A S hS _, fun hiC =>
    replicatedOwner_not_mem A S hS _ (subset_canonicalHiddenSet A C hC hiC)⟩

private noncomputable def extractVisibleShares (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} (C : Finset Party)
    (s_C : (i : C) → ReplicatedShare A G i.val) (T : visibleShares A C) : G :=
  let h := (mem_visibleShares_iff_exists A C T.val).mp T.property
  let i : Party := Classical.choose h.2
  have hi : i ∈ C ∧ i ∉ T.val := Classical.choose_spec h.2
  s_C ⟨i, hi.1⟩ ⟨T.val, (mem_maxUnqualNotMem A i T.val).mpr ⟨h.1, hi.2⟩⟩

private theorem extractVisibleShares_replicateView (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} (C : Finset Party)
    (vis : (T : visibleShares A C) → G) :
    extractVisibleShares A C (replicateView A C vis) = vis := by
  ext ⟨T, hT⟩
  simp [extractVisibleShares, replicateView]

private noncomputable def replicatedVal {G : Type*} (A : AccessStructure Party)
    [DecidablePred A.authorized] (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    (U : ↥((maxUnqual A).erase (canonicalHiddenSet A C hC))) : G :=
  if hvis : U.val ∈ visibleShares A C then vis ⟨U.val, hvis⟩
  else
    hid_rem ⟨U.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp U.property).1,
      (mem_hiddenShares A C U.val).mpr ⟨(Finset.mem_erase.mp U.property).2,
        by_contra fun hnot => hvis ((mem_visibleShares A C U.val).mpr
          ⟨(Finset.mem_erase.mp U.property).2, hnot⟩)⟩⟩⟩

/-- Effective party shares induced by `vis` and `hid_rem` via `replicatedOwner A S hS` outside the
pivot hidden set `canonicalHiddenSet A C hC`. -/
noncomputable def replicatedEff {G : Type*} [AddCommGroup G] (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    (i : Party) : G :=
  ∑ U : ↥((maxUnqual A).erase (canonicalHiddenSet A C hC)),
    if replicatedOwner A S hS ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ = i then
      replicatedVal A C hC vis hid_rem U
    else 0

/-- Real 1-round threshold partial-decryption transcript under `replicatedAccessScheme` for
arbitrary monotone access structure `A`, authorized decrypting coalition `S`, and corrupt coalition
`C`: adversary sees `(replicatedShare_i)_{i ∈ C}` and honest partial decryptions over `S \ C`. -/
noncomputable def replicatedReal {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (C : Finset Party) :
    PMF (ReplicatedView A d q S C) :=
  (PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
    (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm =>
      (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val,
       fun i : ↥(S \ C) =>
         partialScaled scale ct
           (replicatedEffectiveShare A S hS i.val
             ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val))
           (e_sm i))

/-- Simulator for honest partial decryptions in `replicatedAccessScheme` given only
`(ct, target_pub, s_C)` (no knowledge of `s` or ciphertext error `e`): extracts `vis` from `s_C`,
samples remaining hidden shares outside `T*` uniformly, and sets `h*`'s partial decryption so that,
together with `partialScaled scale ct (eff j) (e_sm j)` on `S.erase h*`, the sum over the
combining set `S` equals `ct.body - target_pub + castPoly (scale • ∑ j ∈ S, e_sm j)` and
`combine` evaluates to `target_pub - castPoly (scale • ∑ j ∈ S, e_sm j)`, including every
participating party's smudging term. -/
private noncomputable def replicatedSimOfCorrupt {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C)
    (s_C : (i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) :
    PMF ((i : ↥(S \ C)) → Negacyclic (ZMod q) d) :=
  let Tstar := canonicalHiddenSet A C hC
  let hstar := replicatedCanonicalHonest A S hS C hC
  let vis := extractVisibleShares A C s_C
  (PMF.uniformOfFintype ((T : ↥((hiddenShares A C).erase Tstar)) → Negacyclic (ZMod q) d)).bind
    fun hid_rem =>
      let eff := replicatedEff A S hS C hC vis hid_rem
      (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
        if i.val = hstar then
          ct.body - target_pub - (∑ j ∈ S.erase hstar, ct.mask * eff j) + castPoly (scale • e_sm i)
        else
          partialScaled scale ct (eff i.val) (e_sm i)

/-- Full simulated replicated-SS partial-decryption transcript: samples `C`'s corrupt view from its
exact secret-independent distribution `(uniformOfFintype _).map (replicateView A C)` and runs
`replicatedSimOfCorrupt`. -/
noncomputable def replicatedSim {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (ct : Ciphertext d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C) : PMF (ReplicatedView A d q S C) :=
  ((PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).map
      (replicateView A C)).bind fun s_C =>
    (replicatedSimOfCorrupt A S hS scale B_sm ct target_pub C hC s_C).map (s_C, ·)

/-- Real replicated-SS threshold BFV partial-decryption transcript (`scale = 1`). -/
@[expose] noncomputable def bfvReplicatedReal {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (C : Finset Party) :
    PMF (ReplicatedView A d q S C) :=
  replicatedReal A hempty S hS 1 B_sm s ct C

/-- Simulated replicated-SS threshold BFV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def bfvReplicatedSim {d t q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (B_sm : ℕ)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (C : Finset Party) (hC : ¬ A.authorized C) :
    PMF (ReplicatedView A d q S C) :=
  replicatedSim A S hS 1 B_sm ct (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) C hC

/-- Real replicated-SS threshold BGV partial-decryption transcript (`scale = t`). -/
@[expose] noncomputable def bgvReplicatedReal {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (t B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (C : Finset Party) :
    PMF (ReplicatedView A d q S C) :=
  replicatedReal A hempty S hS (t : ℤ) B_sm s ct C

/-- Simulated replicated-SS threshold BGV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def bgvReplicatedSim {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (t B_sm : ℕ)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (C : Finset Party) (hC : ¬ A.authorized C) :
    PMF (ReplicatedView A d q S C) :=
  replicatedSim A S hS (t : ℤ) B_sm ct (castPoly (centerLiftPoly m)) C hC

private theorem sum_maxUnqual_split {G : Type*} [AddCommMonoid G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (Tstar : Finset Party) (hTstar : Tstar ∈ maxUnqual A) (f : maxUnqual A → G) :
    ∑ U : maxUnqual A, f U = f ⟨Tstar, hTstar⟩ +
      ∑ U : ↥((maxUnqual A).erase Tstar), f ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (⟨Tstar, hTstar⟩ : maxUnqual A))]
  refine congrArg (f ⟨Tstar, hTstar⟩ + ·) ?_
  let eqv : ↥(Finset.univ.erase (⟨Tstar, hTstar⟩ : maxUnqual A)) ≃ ↥((maxUnqual A).erase Tstar) :=
    { toFun := fun ⟨U, hU⟩ => ⟨U.val, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hU).1 (Subtype.ext h), U.property⟩⟩
      invFun := fun ⟨U, hU⟩ => ⟨⟨U, (Finset.mem_erase.mp hU).2⟩, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hU).1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_attach (Finset.univ.erase (⟨Tstar, hTstar⟩ : maxUnqual A))]
  exact Fintype.sum_equiv eqv _ _ fun _ => rfl

private noncomputable def replicatedFullShares {G : Type*} [AddCommGroup G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) (s : G)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    (T : maxUnqual A) : G :=
  let Tstar := canonicalHiddenSet A C hC
  if h : T.val = Tstar then
    s - ∑ U : ↥((maxUnqual A).erase Tstar), replicatedVal A C hC vis hid_rem U
  else replicatedVal A C hC vis hid_rem ⟨T.val, Finset.mem_erase.mpr ⟨h, T.property⟩⟩

private theorem replicatedAllShares_uniform_eq {G : Type} [AddCommGroup G] [Fintype G]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (C : Finset Party) (hC : ¬ A.authorized C) (s : G) :
    (PMF.uniformOfFintype (ReplicatedKey A G)).map (fun r => replicatedAllShares A r s) =
      (PMF.uniformOfFintype ((T : visibleShares A C) → G)).bind fun vis =>
        (PMF.uniformOfFintype ((T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) →
          G)).map fun hid_rem => replicatedFullShares A C hC s vis hid_rem := by
  classical
  let Tstar := canonicalHiddenSet A C hC
  let hTstar : Tstar ∈ maxUnqual A := canonicalHiddenSet_mem_maxUnqual A C hC
  have hvis_Tstar : visibleShares A Tstar = (maxUnqual A).erase Tstar := by
    ext U; simp only [mem_visibleShares, Finset.mem_erase]
    exact ⟨fun ⟨hU, hns⟩ => ⟨fun h => hns (h ▸ Finset.Subset.rfl), hU⟩,
      fun ⟨hne, hU⟩ => ⟨hU, fun hs => hne (maxUnqual_eq_of_subset A hTstar hU hs).symm⟩⟩
  let eqVis : visibleShares A Tstar ≃ ↥((maxUnqual A).erase Tstar) :=
    Equiv.subtypeEquivRight fun U => by simp [hvis_Tstar]
  let eqSplit :
      (((T : visibleShares A C) → G) × ((T : ↥((hiddenShares A C).erase Tstar)) → G)) ≃
      ((U : ↥((maxUnqual A).erase Tstar)) → G) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrLeft' (fun _ => G)
      (Equiv.subtypeEquivRight fun T => by
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter, mem_hiddenShares]
        tauto))).trans
      (splitEraseEquiv (Finset.filter_subset _ _) fun h =>
        ((mem_visibleShares A C Tstar).mp h).2 (subset_canonicalHiddenSet A C hC))
  have hcomp : (fun r : ReplicatedKey A G => replicatedAllShares A r s) =
      (fun f T => if h : T.val = Tstar then s - ∑ U : ↥((maxUnqual A).erase Tstar), f U
        else f ⟨T.val, Finset.mem_erase.mpr ⟨h, T.property⟩⟩) ∘
        (Equiv.piCongrLeft' (fun _ => G) eqVis) ∘ fun r (T : visibleShares A Tstar) =>
          replicatedAllShares A r s ⟨T.val,
            ((mem_visibleShares A Tstar T.val).mp T.property).1⟩ := by
    funext r; ext ⟨T, hT⟩
    by_cases hEq : T = Tstar
    · subst hEq
      have hsum := sum_replicatedAllShares A hempty r s
      rw [sum_maxUnqual_split A Tstar hT] at hsum
      simpa [eqVis, Tstar] using eq_sub_of_add_eq hsum
    · simp [eqVis, hEq]
  rw [hcomp, ← _root_.PMF.map_comp, ← _root_.PMF.map_comp,
    replicatedUniform_visibleSharesDist_eq A G ((mem_maxUnqual A Tstar).mp hTstar).1 s,
    PMF.uniformOfFintype_map_equiv (Equiv.piCongrLeft' (fun _ => G) eqVis),
    ← PMF.uniformOfFintype_map_equiv eqSplit, ← PMF.uniformOfFintype_prod, _root_.PMF.map_bind,
    _root_.PMF.map_bind]
  refine congrArg _ (funext fun vis => ?_)
  rw [_root_.PMF.map_comp, _root_.PMF.map_comp]
  refine congrArg (_root_.PMF.map · _) (funext fun hid_rem => ?_)
  have heq : eqSplit (vis, hid_rem) = replicatedVal A C hC vis hid_rem := funext fun U => by
    change (if hi : U.val ∈ visibleShares A C then vis ⟨U.val, hi⟩ else hid_rem ⟨U.val, _⟩) = _
    unfold replicatedVal
    by_cases hvis : U.val ∈ visibleShares A C <;> simp only [hvis, ↓reduceDIte]
  simp only [Function.comp_apply, heq]
  rfl

/-- On any corrupt party `i ∈ C`, the effective share reconstructed from `replicateView A C vis`
matches `replicatedEff A S hS C hC vis hid_rem i`. -/
theorem replicatedEff_replicateView_corrupt_eq {G : Type*} [AddCommGroup G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    {i : Party} (hi : i ∈ C) :
    replicatedEffectiveShare A S hS i (replicateView A C vis ⟨i, hi⟩) =
      replicatedEff A S hS C hC vis hid_rem i := by
  let Tstar := canonicalHiddenSet A C hC
  have hTstar := canonicalHiddenSet_mem_maxUnqual A C hC
  have hne_star : replicatedOwner A S hS ⟨Tstar, hTstar⟩ ≠ i := fun h =>
    replicatedOwner_not_mem A S hS _
      (h ▸ subset_canonicalHiddenSet A C hC hi)
  simp only [replicatedEffectiveShare, replicateView, replicatedEff]
  rw [sum_maxUnqual_split A Tstar hTstar]
  simp only [hne_star, ↓reduceDIte, zero_add]
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases hown : replicatedOwner A S hS ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ = i
  · have hvis := (mem_visibleShares_iff_exists A C U.val).mpr ⟨(Finset.mem_erase.mp U.property).2,
      i, hi, hown ▸ replicatedOwner_not_mem A S hS _⟩
    simp [hown, replicatedVal, hvis]
  · simp [hown]

/-- Adversary transcript space for `Q`-ciphertext shared-key replicated-SS threshold decryption:
`C`'s replicated shares paired with `Q` honest partial-decryption tuples over `S \ C`. -/
abbrev MultiReplicatedView (A : AccessStructure Party) [DecidablePred A.authorized]
    (d q Q : ℕ) (S C : Finset Party) : Type _ :=
  ((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.val) ×
    (Fin Q → (i : ↥(S \ C)) → Negacyclic (ZMod q) d)

/-- Real `Q`-ciphertext shared-key replicated-SS partial-decryption transcript: one replicated
sharing of `s` under `replicatedAccessScheme` is reused across all `Q` ciphertexts with fresh
independent smudging polynomials per decryption. -/
@[expose] noncomputable def multiReplicatedReal {d q Q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q) (C : Finset Party) :
    PMF (MultiReplicatedView A d q Q S C) :=
  (PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
    (PMF.piFin fun k : Fin Q =>
      (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm (i : ↥(S \ C)) =>
        partialScaled scale (cts k)
          (replicatedEffectiveShare A S hS i.val
            ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val))
          (e_sm i)).map
      (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.val, ·)

/-- Simulated `Q`-ciphertext shared-key replicated-SS partial-decryption transcript given only
`(cts, targets)`: samples `C`'s visible shares and the remaining hidden shares outside
`canonicalHiddenSet A C hC` once, then simulates all `Q` honest partial-decryption tuples. -/
@[expose] noncomputable def multiReplicatedSim {d q Q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C) : PMF (MultiReplicatedView A d q Q S C) :=
  let Tstar := canonicalHiddenSet A C hC
  let hstar := replicatedCanonicalHonest A S hS C hC
  (PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).bind fun vis =>
    (PMF.uniformOfFintype ((T : ↥((hiddenShares A C).erase Tstar)) → Negacyclic (ZMod q) d)).bind
      fun hid_rem =>
        let eff := replicatedEff A S hS C hC vis hid_rem
        (PMF.piFin fun k : Fin Q =>
          (piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm i =>
            if i.val = hstar then
              (cts k).body - targets k - (∑ j ∈ S.erase hstar, (cts k).mask * eff j) +
                castPoly (scale • e_sm i)
            else partialScaled scale (cts k) (eff i.val) (e_sm i)).map (replicateView A C vis, ·)

/-- Shared `Q`-ciphertext replicated-SS partial-decryption `CloseTo` simulation bound: reusing one
replicated sharing across `Q` ciphertexts with error bounds `B_e k` incurs `CloseTo` distance at
most `∑ k : Fin Q, ENNReal.ofReal ((d * B_e k : ℝ) / (2 * B_sm + 1))`. -/
theorem replicated_partialDecrypt_multi_closeTo {d q Q B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (errs : Fin Q → Negacyclic ℤ d) (B_e : Fin Q → ℕ)
    (hphase : ∀ k : Fin Q, (cts k).phase s = targets k + castPoly (scale • errs k))
    (he : ∀ k : Fin Q, ∀ j : Fin d, |(errs k).coeffs j| ≤ (B_e k : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    CloseTo (multiReplicatedReal A hempty S hS scale B_sm s cts C)
      (multiReplicatedSim A S hS scale B_sm cts targets C hC)
      (∑ k : Fin Q, ENNReal.ofReal (((d : ℝ) * (B_e k : ℝ)) / (2 * (B_sm : ℝ) + 1))) := by
  let Rq := Negacyclic (ZMod q) d
  let Tstar := canonicalHiddenSet A C hC
  have hTstar : Tstar ∈ maxUnqual A := canonicalHiddenSet_mem_maxUnqual A C hC
  let hstar := replicatedCanonicalHonest A S hS C hC
  have hhstar : hstar ∈ S \ C := replicatedCanonicalHonest_mem_sdiff A S hS C hC
  let eff := replicatedEff (G := Rq) A S hS C hC
  refine pivot_multiPartialDecrypt_closeTo S C hhstar scale s cts targets errs B_e hphase he
    (PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _) (replicateView A C) eff _ _ ?_ rfl
  have hreal_map : multiReplicatedReal A hempty S hS scale B_sm s cts C =
      ((PMF.uniformOfFintype (ReplicatedKey A Rq)).map (fun r => replicatedAllShares A r s)).bind
        fun shares => (PMF.piFin fun k : Fin Q => (piFintype fun _ : ↥(S \ C) =>
          polyUniformPMF d B_sm).map fun e_sm (i : ↥(S \ C)) => partialScaled scale (cts k)
          (replicatedEffectiveShare A S hS i.val (replicatedShareOfAdditive A shares i.val))
          (e_sm i)).map (fun i : C => replicatedShareOfAdditive A shares i.val, ·) := by
    simp only [multiReplicatedReal, replicatedAccessScheme, replicatedShare_eq_ofAdditive,
      _root_.PMF.bind_map, Function.comp_def]
    rfl
  rw [hreal_map, replicatedAllShares_uniform_eq A hempty C hC s, _root_.PMF.bind_bind]
  refine congrArg _ (funext fun vis => ?_)
  rw [_root_.PMF.bind_map]
  refine congrArg _ (funext fun hid_rem => congrArg₂ _root_.PMF.map ?_ (congrArg PMF.piFin
    (funext fun k => congrArg (_root_.PMF.map · _) (funext fun e_sm => funext fun ⟨i, _⟩ =>
      congrArg (fun x => partialScaled scale (cts k) x (e_sm ⟨i, _⟩)) ?_))))
  · funext rest
    refine Prod.ext (funext fun ⟨i, hiC⟩ => funext fun ⟨T, hT⟩ => ?_) rfl
    have hT' := (mem_maxUnqualNotMem A i T).mp hT
    simp [replicateView, replicatedShareOfAdditive, replicatedFullShares, replicatedVal,
      (show T ≠ canonicalHiddenSet A C hC from
        fun heq => hT'.2 (heq ▸ subset_canonicalHiddenSet A C hC hiC)),
      (mem_visibleShares_iff_exists A C T).mpr ⟨hT'.1, i, hiC, hT'.2⟩]
  · simp only [replicatedEffectiveShare, replicatedShareOfAdditive, Subtype.eta]
    rw [sum_maxUnqual_split A Tstar hTstar]
    have hrest : (∑ U : ↥((maxUnqual A).erase Tstar), if _h : replicatedOwner A S hS
        ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ = i then
          replicatedFullShares A C hC s vis hid_rem ⟨U.val, (Finset.mem_erase.mp U.property).2⟩
        else 0) = eff vis hid_rem i := by
      dsimp only [eff, replicatedEff]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hown : replicatedOwner A S hS ⟨U.val, (Finset.mem_erase.mp U.property).2⟩ = i
      · simp [hown, replicatedFullShares,
          (show U.val ≠ canonicalHiddenSet A C hC from (Finset.mem_erase.mp U.property).1)]
      · simp [hown]
    have hown : replicatedOwner A S hS ⟨Tstar, hTstar⟩ = hstar := rfl
    have heff_sum := (Finset.add_sum_erase S (eff vis hid_rem) (Finset.mem_sdiff.mp hhstar).1).trans
      (sum_replicatedOwner_ite A S hS
        (fun U : ↥((maxUnqual A).erase Tstar) => ⟨U.val, (Finset.mem_erase.mp U.property).2⟩)
        (replicatedVal A C hC vis hid_rem))
    by_cases hih : i = hstar
    · rw [hown, dite_eq_left hih.symm, hrest, replicatedFullShares, dite_eq_left rfl, ← heff_sum,
        hih]
      simp only [eff, hstar, ↓reduceIte]
      abel
    · rw [hown, dite_eq_right (Ne.symm hih), hrest, zero_add]
      simp [hih]

/-- General monotone access structure unconditional statistical simulation: for any monotone
access structure `A` (`¬ A.authorized ∅`), any authorized decrypting coalition `S`, and any
unauthorized corrupt coalition `C`, the real and simulated 1-round partial-decryption transcripts
under `replicatedAccessScheme` have statistical distance at most
`(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem replicated_partialDecrypt_sim_dist_le {d q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : ct.phase s = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    dist (replicatedReal A hempty S hS scale B_sm s ct C)
        (replicatedSim A S hS scale B_sm ct target_pub C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) := by
  refine (closeTo_ofReal_iff_dist_le (smudging_rat_nonneg d B_e B_sm)).mp ?_
  have hmap := (replicated_partialDecrypt_multi_closeTo (B_sm := B_sm) A hempty S hS scale s
    (fun _ : Fin 1 => ct) (fun _ => target_pub) (fun _ => e) (fun _ => B_e) (fun _ => hphase)
    (fun _ => he) C hC).map (fun p => (p.1, p.2 0))
  have hreal : (multiReplicatedReal A hempty S hS scale B_sm s (fun _ : Fin 1 => ct) C).map
      (fun p => (p.1, p.2 0)) = replicatedReal A hempty S hS scale B_sm s ct C := by
    simp only [multiReplicatedReal, replicatedReal, _root_.PMF.map_bind, map_fst_piFin_one]
    simp only [_root_.PMF.map_comp]
    rfl
  have hsim : (multiReplicatedSim A S hS scale B_sm (fun _ : Fin 1 => ct) (fun _ => target_pub)
      C hC).map (fun p => (p.1, p.2 0)) = replicatedSim A S hS scale B_sm ct target_pub C hC := by
    rw [replicatedSim, _root_.PMF.bind_map]
    simp only [multiReplicatedSim, replicatedSimOfCorrupt, Function.comp_def,
      extractVisibleShares_replicateView, _root_.PMF.map_bind, map_fst_piFin_one]
  simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hreal, hsim] using hmap

/-- Threshold BFV general access structure simulation: statistical distance
`≤ (d * B_e : ℝ) / (2 * B_sm + 1)` against any unauthorized coalition `C`. -/
theorem bfv_replicated_partialDecrypt_sim_dist_le {d t q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    dist (bfvReplicatedReal A hempty S hS B_sm s ct C)
        (bfvReplicatedSim A S hS B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  replicated_partialDecrypt_sim_dist_le A hempty S hS 1 s ct
    (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m)) e
    (by simpa only [map_add, one_smul] using hphase) he C hC

/-- Threshold BGV general access structure simulation: statistical distance
`≤ (d * B_e : ℝ) / (2 * B_sm + 1)` against any unauthorized coalition `C`. -/
theorem bgv_replicated_partialDecrypt_sim_dist_le {d q t B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s : Negacyclic (ZMod q) d) (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d)
    (e : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    dist (bgvReplicatedReal A hempty S hS t B_sm s ct C)
        (bgvReplicatedSim A S hS t B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  replicated_partialDecrypt_sim_dist_le A hempty S hS (t : ℤ) s ct
    (castPoly (centerLiftPoly m)) e (by simpa only [map_add] using hphase) he C hC

end ReplicatedSimulation

end Cslib.Crypto.RLWE.ThresholdFHE
