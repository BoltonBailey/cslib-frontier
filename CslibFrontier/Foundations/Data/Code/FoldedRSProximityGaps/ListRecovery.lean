/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.LinearAlgebra.Pi

/-!
# Weighted Polymatroid List Recovery and Higher-Dimensional Barriers

This module proves the exact weighted `ℓ`-list-recovery bound in dimension `d = 2` and establishes
two sharp higher-dimensional barriers (`d ≥ 2`) showing that coordinate hyperplanes and coordinate
axes force strictly super-unit factors `d / (d - 1)` and `d` respectively.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.polymatroid_list_recovery_dim2`: exact weighted
  `ℓ`-list-recovery bound `∑ α ∈ D, c α * posSub (C α).card ℓ ≤ (P.card + ℓ^2 - 2 * ℓ) * M` in
  dimension `d = 2`.
* `Cslib.Code.FoldedRSProximityGaps.polymatroid_list_recovery_barrier_hyperplanes`:
  coordinate-hyperplane `ℓ`-list-recovery barrier with factor `d / (d - 1)`.
* `Cslib.Code.FoldedRSProximityGaps.polymatroid_list_recovery_barrier_lines`:
  coordinate-axis `ℓ`-list-recovery barrier with exact factor `d`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Finset

/-- Distinct one-dimensional subspaces have trivial intersection. -/
private theorem inf_eq_bot_of_finrank_eq_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {A B : Submodule F V}
    (hA : Module.finrank F A = 1) (hB : Module.finrank F B = 1) (hne : A ≠ B) : A ⊓ B = ⊥ :=
  by_contra fun h => by
    have hpos : 1 ≤ Module.finrank F (A ⊓ B : Submodule F V) :=
      Nat.pos_of_ne_zero fun h0 => h (Submodule.finrank_eq_zero.1 h0)
    have hle : Module.finrank F (A ⊓ B : Submodule F V) ≤ 1 :=
      hA ▸ Submodule.finrank_mono inf_le_left
    exact hne <| Submodule.eq_of_le_of_finrank_eq
      ((Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega) : A ⊓ B = A).symm ▸ inf_le_right)
      (hA.trans hB.symm)

open Classical in
/-- Maximum cardinality of an `ℓ`-translate cover of `P` among subspaces satisfying `Q`. -/
private theorem exists_max_cov {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Finset V) (hP : P.Nonempty) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (Q : Submodule F V → Prop) (hQ : ∃ L, Q L) :
    ∃ (m : ℕ) (L : Submodule F V) (xs : Fin ℓ → V),
      Q L ∧ 1 ≤ m ∧ m ≤ P.card ∧
      (P.filter fun y => ∃ j, y - xs j ∈ L).card = m ∧
      ∀ L', Q L' → ∀ xs' : Fin ℓ → V, (P.filter fun y => ∃ j, y - xs' j ∈ L').card ≤ m := by
  obtain ⟨p0, hp0⟩ := hP
  obtain ⟨L0, hL0⟩ := hQ
  let R (k : ℕ) := ∃ L, Q L ∧ ∃ xs : Fin ℓ → V, (P.filter fun y => ∃ j, y - xs j ∈ L).card = k
  have hle (L : Submodule F V) (xs : Fin ℓ → V) :=
    card_le_card (filter_subset (fun y => ∃ j, y - xs j ∈ L) P)
  have h1 : 1 ≤ (P.filter fun y => ∃ j : Fin ℓ, y - p0 ∈ L0).card :=
    card_pos.2 ⟨p0, mem_filter.2 ⟨hp0, ⟨0, by omega⟩, by simp⟩⟩
  obtain ⟨L, hQL, xs, hxs⟩ : R (Nat.findGreatest R P.card) :=
    Nat.findGreatest_spec (hle L0 (fun _ => p0)) ⟨L0, hL0, fun _ => p0, rfl⟩
  exact ⟨Nat.findGreatest R P.card, L, xs, hQL,
    h1.trans (Nat.le_findGreatest (hle L0 (fun _ => p0)) ⟨L0, hL0, _, rfl⟩),
    Nat.findGreatest_le P.card, hxs,
    fun L' hQ' xs' => Nat.le_findGreatest (hle L' xs') ⟨L', hQ', xs', rfl⟩⟩

open Classical in
/-- Two `ℓ`-translate covers by transversely intersecting subspaces satisfy
`|A₁| + |A₂| ≤ |P| + ℓ^2`. -/
private theorem card_cov_add_card_cov_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : Finset V) {ℓ : ℕ} {L1 L2 : Submodule F V} (hinf : L1 ⊓ L2 = ⊥) (xs1 xs2 : Fin ℓ → V) :
    (P.filter fun y => ∃ j, y - xs1 j ∈ L1).card +
      (P.filter fun y => ∃ j, y - xs2 j ∈ L2).card ≤ P.card + ℓ ^ 2 := by
  set A1 := P.filter fun y => ∃ j, y - xs1 j ∈ L1
  set A2 := P.filter fun y => ∃ j, y - xs2 j ∈ L2
  choose f1 hf1 using fun y : ↥(A1 ∩ A2) => (mem_filter.1 (mem_inter.1 y.property).1).2
  choose f2 hf2 using fun y : ↥(A1 ∩ A2) => (mem_filter.1 (mem_inter.1 y.property).2).2
  have hinj : Function.Injective fun y : ↥(A1 ∩ A2) => (f1 y, f2 y) := fun y1 y2 heq =>
    let ⟨h1, h2⟩ := Prod.mk.inj heq
    Subtype.ext <| sub_eq_zero.1 <| (Submodule.mem_bot F).1 <| hinf ▸
      ⟨sub_sub_sub_cancel_right y1.val y2.val (xs1 (f1 y1)) ▸ L1.sub_mem (hf1 y1) (h1 ▸ hf1 y2),
       sub_sub_sub_cancel_right y1.val y2.val (xs2 (f2 y1)) ▸ L2.sub_mem (hf2 y1) (h2 ▸ hf2 y2)⟩
  have hinter : (A1 ∩ A2).card ≤ ℓ ^ 2 := by simpa [sq] using Fintype.card_le_of_injective _ hinj
  have := card_le_card (union_subset (filter_subset _ P) (filter_subset _ P) : A1 ∪ A2 ⊆ P)
  have := card_union_add_card_inter A1 A2
  omega

/-- Theorem 8: Exact weighted `ℓ`-list-recovery bound in dimension `d = 2`. -/
theorem polymatroid_list_recovery_dim2 {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    (hdim : Module.finrank F V = 2) (D : Finset ι) (K : ι → Submodule F V) (c : ι → ℝ)
    (M : ℝ) (hb : IsHereditarilyBounded D K c M) (P : Finset V) (hP : P.Nonempty)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (C : ι → Finset V) (hCP : ∀ α ∈ D, C α ⊆ P)
    (hcov : ∀ α ∈ D, ∃ xs : Fin ℓ → V, ∀ y ∈ C α, ∃ j, y - xs j ∈ K α) :
    ∑ α ∈ D, c α * posSub (C α).card ℓ ≤ ((P.card : ℝ) + (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ)) * M := by
  classical
  let B := (Module.finBasis F V).reindex (finCongr hdim)
  have hLa : Module.finrank F (F ∙ B 0) = 1 := finrank_span_singleton (B.ne_zero 0)
  have hLb : Module.finrank F (F ∙ B 1) = 1 := finrank_span_singleton (B.ne_zero 1)
  have hLab : (F ∙ B 0) ≠ (F ∙ B 1) := fun h =>
    let ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h.symm ▸ Submodule.mem_span_singleton_self (B 1))
    one_ne_zero (α := F) (by
      simpa [Fin.sum_univ_two, ha] using
        Fintype.linearIndependent_iff.1 B.linearIndependent ![a, -1]
          (by simp [Fin.sum_univ_two, ha]) 1)
  obtain ⟨m1, L1, xs1, hL1_dim, _, hm1_le, hxs1, hm1_max⟩ :=
    exists_max_cov P hP hℓ (fun L => Module.finrank F L = 1) ⟨_, hLa⟩
  obtain ⟨m2, L2, xs2, ⟨hL2_dim, hL2_ne⟩, hm2_ge1, _, hxs2, hm2_max⟩ :=
    exists_max_cov P hP hℓ (fun L => Module.finrank F L = 1 ∧ L ≠ L1)
      (if h : (F ∙ B 0) = L1 then ⟨_, hLb, h ▸ hLab.symm⟩ else ⟨_, hLa, h⟩)
  have hsum_mR : (m1 : ℝ) + m2 ≤ (P.card : ℝ) + (ℓ : ℝ) ^ 2 := by
    exact_mod_cast (hxs1 ▸ hxs2 ▸
      card_cov_add_card_cov_le P (inf_eq_bot_of_finrank_eq_one hL1_dim hL2_dim hL2_ne.symm)
        xs1 xs2 : m1 + m2 ≤ P.card + ℓ ^ 2)
  set y1 : ℝ := (m1 : ℝ) - m2 with hy1
  set yV : ℝ := ((P.card : ℝ) + (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ) - y1) / 2 with hyV
  have hy1_nn : 0 ≤ y1 := sub_nonneg.2 (Nat.cast_le.2 (hxs2 ▸ hm1_max L2 hL2_dim xs2))
  have hyV_nn : 0 ≤ yV := by
    nlinarith [sq_nonneg ((ℓ : ℝ) - 1), (Nat.cast_le (α := ℝ)).2 hm1_le,
      (Nat.one_le_cast (α := ℝ)).2 hm2_ge1]
  have hpt α (hα : α ∈ D) : posSub (C α).card ℓ ≤
      yV * (Module.finrank F (K α) : ℝ) +
        y1 * (Module.finrank F (K α ⊓ L1 : Submodule F V) : ℝ) := by
    by_cases hle : (C α).card ≤ ℓ
    · rw [posSub_eq_zero_of_le hle]
      positivity
    · rw [posSub_eq_sub_of_ge (by omega)]
      obtain ⟨xs, hxs⟩ := hcov α hα
      have hC_cov := card_le_card fun y hy => mem_filter.2 ⟨hCP α hα hy, hxs y hy⟩
      have hK_le : Module.finrank F (K α) ≤ 2 := hdim ▸ Submodule.finrank_le (K α)
      rcases Nat.lt_trichotomy (Module.finrank F (K α)) 1 with hK0 | hK1 | hK2
      · exact absurd ((card_le_card (t := univ.image xs) fun y hy =>
          let ⟨j, hj⟩ := hxs y hy
          mem_image.2 ⟨j, mem_univ j, (sub_eq_zero.1 ((Submodule.mem_bot F).1
            (Submodule.finrank_eq_zero.1 (Nat.lt_one_iff.1 hK0) ▸ hj))).symm⟩).trans
          (card_image_le.trans (by simp))) hle
      · by_cases hKL1 : K α = L1
        · rw [hK1, hKL1, inf_idem, hL1_dim, Nat.cast_one]
          linarith [(Nat.cast_le (α := ℝ)).2 (hC_cov.trans (hm1_max (K α) hK1 xs))]
        · rw [hK1, inf_eq_bot_of_finrank_eq_one hK1 hL1_dim hKL1, finrank_bot, Nat.cast_one,
            Nat.cast_zero]
          linarith [(Nat.cast_le (α := ℝ)).2 (hC_cov.trans (hm2_max (K α) ⟨hK1, hKL1⟩ xs))]
      · have hK2' : Module.finrank F (K α) = 2 := by omega
        rw [hK2', Submodule.eq_top_of_finrank_eq (hK2'.trans hdim.symm), top_inf_eq, hL1_dim,
          Nat.cast_ofNat, Nat.cast_one]
        nlinarith [(Nat.cast_le (α := ℝ)).2 (card_le_card (hCP α hα)),
          (Nat.one_le_cast (α := ℝ)).2 hℓ]
  have htop : ∑ α ∈ D, c α * (Module.finrank F (K α) : ℝ) ≤ M * 2 :=
    (sum_congr (g := fun α => c α * (Module.finrank F (K α ⊓ ⊤ : Submodule F V) : ℝ))
      rfl fun _ _ => by rw [inf_top_eq]).trans_le <| by
      simpa only [finrank_top, hdim, Nat.cast_ofNat] using hb.2.2 ⊤
  have hL1b : ∑ α ∈ D, c α * (Module.finrank F (K α ⊓ L1 : Submodule F V) : ℝ) ≤ M * 1 := by
    simpa only [hL1_dim, Nat.cast_one] using hb.2.2 L1
  have hsum : ∑ α ∈ D, c α * posSub (C α).card ℓ ≤
      yV * (∑ α ∈ D, c α * (Module.finrank F (K α) : ℝ)) +
        y1 * (∑ α ∈ D, c α * (Module.finrank F (K α ⊓ L1 : Submodule F V) : ℝ)) := by
    simpa only [mul_add, sum_add_distrib, mul_sum, mul_left_comm] using
      sum_le_sum fun α hα => mul_le_mul_of_nonneg_left (hpt α hα) (hb.1 α hα)
  nlinarith only [hsum, htop, hL1b, hyV_nn, hy1_nn,
    show yV * (M * 2) + y1 * (M * 1) = ((P.card : ℝ) + (ℓ : ℝ) ^ 2 - 2 * (ℓ : ℝ)) * M by
      dsimp only [yV]
      ring]

/-- Theorem 9a: Coordinate-hyperplane `ℓ`-list-recovery barrier (`L = m^d` at agreement `1`). -/
theorem polymatroid_list_recovery_barrier_hyperplanes {F : Type*} [Field F]
    {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (S : Finset F) (hS : S.card = m)
    {M : ℝ} (hM : 0 ≤ M) :
    let P : Finset (Fin d → F) := Fintype.piFinset (fun _ => S)
    let K : Fin d → Submodule F (Fin d → F) := fun i => LinearMap.ker (LinearMap.proj i)
    let c : Fin d → ℝ := fun _ => M / ((d : ℝ) - 1)
    IsHereditarilyBounded Finset.univ K c M ∧
      (∀ i, ∃ xs : Fin m → (Fin d → F), ∀ y ∈ P, ∃ j, y - xs j ∈ K i) ∧
      ∑ i : Fin d, c i * posSub P.card m =
        ((d : ℝ) / ((d : ℝ) - 1)) * ((m : ℝ) ^ d - (m : ℝ)) * M := by
  intro P K c
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.2 (by exact_mod_cast (by omega : 1 < d))
  have hP_card : P.card = m ^ d := by simp [P, hS]
  refine ⟨⟨fun _ _ => div_nonneg hM hd1_pos.le, hM, fun U => ?_⟩, fun i => ?_, ?_⟩
  · have hproj_rn i :
        Module.finrank F (LinearMap.range ((LinearMap.proj (R := F) i).comp U.subtype)) +
        Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) = Module.finrank F U := by
      rw [← show (LinearMap.ker ((LinearMap.proj (R := F) i).comp U.subtype)).map U.subtype =
          K i ⊓ U from Submodule.ext fun _ => by simp [K], Submodule.finrank_map_subtype_eq]
      exact LinearMap.finrank_range_add_finrank_ker _
    have hU_le_sum : Module.finrank F U ≤ ∑ i : Fin d,
        Module.finrank F (LinearMap.range ((LinearMap.proj (R := F) i).comp U.subtype)) :=
      (LinearMap.finrank_le_finrank_of_injective
        (f := LinearMap.pi fun i => ((LinearMap.proj (R := F) i).comp U.subtype).rangeRestrict)
        fun _ _ h => Subtype.ext <| funext fun i => congrArg Subtype.val (congrFun h i)).trans_eq
        (Module.finrank_pi_fintype F)
    have htot : ∑ i : Fin d, Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) +
        Module.finrank F U ≤ d * Module.finrank F U := by
      have : (∑ i : Fin d,
          Module.finrank F (LinearMap.range ((LinearMap.proj (R := F) i).comp U.subtype))) +
          ∑ i : Fin d, Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) =
            d * Module.finrank F U := by simp [← sum_add_distrib, hproj_rn]
      omega
    have htotR : (∑ i : Fin d, (Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) : ℝ)) +
        Module.finrank F U ≤ (d : ℝ) * Module.finrank F U := by exact_mod_cast htot
    simp only [c, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (by linarith only [htotR] :
        ∑ i : Fin d, (Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) : ℝ) ≤
          ((d : ℝ) - 1) * Module.finrank F U)
      (div_nonneg hM hd1_pos.le)).trans_eq (by field_simp [hd1_pos.ne'])
  · let e : Fin m ≃ S := (S.equivFin.trans (finCongr hS)).symm
    exact ⟨fun j => Pi.single i (e j : F), fun y hy =>
      ⟨e.symm ⟨y i, (Fintype.mem_piFinset.1 hy) i⟩, by simp [K, Pi.single_eq_same]⟩⟩
  · rw [hP_card, posSub_eq_sub_of_ge ((pow_one m).symm.trans_le
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp only [c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    field_simp [hd1_pos.ne']

/-- Theorem 9b: Coordinate-axis `ℓ`-list-recovery barrier (exact factor `d`). -/
theorem polymatroid_list_recovery_barrier_lines {F : Type*} [Field F]
    {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (S : Finset F) (hS : S.card = m)
    {M : ℝ} (hM : 0 ≤ M) :
    let P : Finset (Fin d → F) := Fintype.piFinset (fun _ => S)
    let K : Fin d → Submodule F (Fin d → F) := fun i => Submodule.span F {Pi.single i (1 : F)}
    let c : Fin d → ℝ := fun _ => M
    IsHereditarilyBounded Finset.univ K c M ∧
      (∀ i, ∃ xs : Fin (m ^ (d - 1)) → (Fin d → F), ∀ y ∈ P, ∃ j, y - xs j ∈ K i) ∧
      ∑ i : Fin d, c i * posSub P.card (m ^ (d - 1)) =
        (d : ℝ) * ((m : ℝ) ^ d - (m : ℝ) ^ (d - 1)) * M := by
  intro P K c
  have hP_card : P.card = m ^ d := by simp [P, hS]
  refine ⟨⟨fun _ _ => hM, hM, fun U => ?_⟩, fun i => ?_, ?_⟩
  · let Ψ : ((i : Fin d) → (K i ⊓ U : Submodule F (Fin d → F))) →ₗ[F] U :=
      { toFun := fun f => ∑ i : Fin d, ⟨(f i).val, (f i).property.2⟩
        map_add' := fun _ _ => Subtype.ext (by simp [sum_add_distrib])
        map_smul' := fun _ _ => Subtype.ext (by simp [smul_sum]) }
    have hsum_le : ∑ i : Fin d, Module.finrank F (K i ⊓ U : Submodule F (Fin d → F)) ≤
        Module.finrank F U := (Module.finrank_pi_fintype F).symm.trans_le <|
      LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero Ψ).2 fun f hf =>
        funext fun j => Subtype.ext <| funext fun k =>
          have hcoord (i : Fin d) (hki : k ≠ i) : (f i).val k = 0 :=
            let ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (f i).property.1
            by rw [← ha, Pi.smul_apply, Pi.single_eq_of_ne hki, smul_zero]
          if hkj : k = j then by
            subst hkj
            have h0 : ∑ c : Fin d, (f c).val k = 0 := by
              simpa [Ψ] using congrFun (congrArg Subtype.val hf) k
            rwa [sum_eq_single k (fun i _ hik => hcoord i hik.symm) (by simp)] at h0
          else hcoord j hkj)
    simp only [c, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le) hM
  · let e' : Fin (m ^ (d - 1)) ≃ ({j : Fin d // j ≠ i} → S) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl, hS])).symm
    refine ⟨fun idx k => if hk : k = i then 0 else (e' idx ⟨k, hk⟩ : F), fun y hy =>
      ⟨e'.symm fun k => ⟨y k.val, (Fintype.mem_piFinset.1 hy) k.val⟩, ?_⟩⟩
    rw [show y - (fun k => if hk : k = i then 0 else
        (e' (e'.symm fun k => ⟨y k.val, (Fintype.mem_piFinset.1 hy) k.val⟩) ⟨k, hk⟩ : F)) =
      y i • Pi.single i (1 : F) from funext fun k => by by_cases hk : k = i <;> simp [hk]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [hP_card, posSub_eq_sub_of_ge (Nat.pow_le_pow_right (by omega) (by omega))]
    simp only [c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    ring

end Cslib.Code.FoldedRSProximityGaps
