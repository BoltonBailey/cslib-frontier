/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.DualTensorAnnihilator

/-!
# Section 4b (Core Engine): Base Case `k = 1` & Modulo-`𝔪^{k+1}` All-`C` Lower Bound

Proves unconditionally (`0` custom axioms) over every nontrivial commutative ring `K` (in
particular every field of characteristic `p ≥ 0`), all space `m ≥ 0`, arbitrary finite shear
polynomial degrees, and both active and passive output `R_0`:
1. `thm_1_1_1_base_case_k1`: `C*_K(1) = C*_Z(1) = 1` (`0` calls impossible, `1` passive unit call
   over `ℤ` computes `x^1` cleanly in every associative ring `R`).
2. `no_clean_pow_modAug`: for every `k ≥ 2` and every `C ≤ k`, no `C`-call register program can
   match `outAut k` modulo `𝔪^{k+1}` across `(τ_0, …, τ_m)` (unifying all `2 ≤ C ≤ k` under
   split index `q = 1`).
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section ModAugLowerBoundEngine
variable {K : Type*} [CommRing K] {m : ℕ}

private lemma coeff_pow_genX_replicate (k : ℕ) :
    ((genX K m) ^ k).coeff (FreeMonoid.ofList (List.replicate k none)) = 1 := by
  classical
  rw [pow_genX_eq_of_replicate, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]

private lemma isPureTau_coeff_replicate_none {P : FreeAlg K m} (hP : IsPureTau P)
    {k : ℕ} (hk : 1 ≤ k) :
    P.coeff (FreeMonoid.ofList (List.replicate k none)) = 0 := by
  by_contra hc
  have hmem := hP _ (Finsupp.mem_support_iff.mpr hc)
  rw [FreeMonoid.toList_ofList] at hmem
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simp at hmem

/-- **`Theorem 1.1(1)` (Exact Base Case `k = 1`):**
    (i) Over any nontrivial commutative ring `K`, no `0`-call register program computes `X^1`.
    (ii) Over `ℤ`, an explicit `1`-unit-call passive program on `m = 0` work registers computes
         `x^1` cleanly in `FreeAlg ℤ 0` and in every associative ring `R` with `1`. -/
theorem thm_1_1_1_base_case_k1 :
    (∀ (K : Type*) [CommRing K] [Nontrivial K] (m : ℕ) (P : RegProg K m),
      P.numCalls = 0 → ¬ CleanlyComputesPowFree P 1) ∧
    (∃ P : RegProg ℤ 0,
      P.IsPassive ∧ P.IsUnitCall ∧ P.numCalls = 1 ∧
      CleanlyComputesPowFree P 1 ∧
      ∀ (R : Type*) [Ring R] [Algebra ℤ R], CleanlyComputesPowInAlg R P 1) := by
  refine ⟨?_, ?_⟩
  · intro K _ _ m P h0 hClean
    obtain ⟨Us, S_end, hlen, hSend, _, heq⟩ := progAut_factor_general P FreeAut.id isPureTauAut_id
    rw [FreeAut.id_comp] at heq
    have hUs_nil : Us = [] := List.length_eq_zero_iff.mp (hlen.trans h0)
    subst hUs_nil
    rw [FreeAut.listProd_nil, FreeAut.id_comp] at heq
    have hPure0 : IsPureTau (evalProgFree P 0) := by
      rw [evalProgFree_eq_progAut, heq]
      exact hSend.1 0
    have hc1 := congrArg
      (fun Q : FreeAlg K m => Q.coeff (FreeMonoid.ofList (List.replicate 1 none))) hClean.1
    rw [isPureTau_coeff_replicate_none hPure0 le_rfl, MonoidAlgebra.coeff_add, add_apply,
      isPureTau_coeff_replicate_none (isPureTau_genTau 0) le_rfl,
      coeff_pow_genX_replicate 1, zero_add] at hc1
    exact zero_ne_one hc1
  · let P₁ : RegProg ℤ 0 := [RegInstr.call 0 1]
    refine ⟨P₁, ?_, ?_, rfl, ?_, ?_⟩
    · intro I hI
      rcases List.mem_singleton.mp hI with rfl
      trivial
    · intro I hI
      rcases List.mem_singleton.mp hI with rfl
      exact Or.inl rfl
    · refine ⟨?_, fun j => Fin.elim0 j⟩
      simp [P₁, evalProgFree, evalProgInAlg, evalInstrInAlg, initRegsFree]
    · intro R _ _ x tau
      refine ⟨?_, fun j => Fin.elim0 j⟩
      simp [P₁, evalProgInAlg, evalInstrInAlg, Algebra.smul_def]

private lemma suffixInvAut_eq_rightChain_ge3 {C : ℕ} (hC3 : 3 ≤ C)
    (G : Fin C → FreeAut K m) (φ : Fin C → (Fin (m + 1) → K)) :
    let U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
    let α : ℕ → (Fin (m + 1) → K) := fun r =>
      if hr : r + 2 < C then -φ ⟨r + 2, hr⟩ else 0
    let Gseq : ℕ → FreeAut K m := fun r =>
      if hr3 : r + 3 < C then (G ⟨r + 3, hr3⟩).symm.comp (G ⟨r + 2, by omega⟩)
      else if hr2 : r + 2 < C then (G ⟨0, by omega⟩).symm.comp (G ⟨r + 2, hr2⟩)
      else FreeAut.id
    ∀ (j : ℕ) (hj : j ≤ C - 3),
      (G ⟨0, by omega⟩).inv.comp (suffixInvAut U (j + 2)).hom =
        (rightChain α Gseq j (C - 3)).comp (G ⟨j + 2, by omega⟩).inv := by
  intro U α Gseq j hj
  obtain ⟨d, hd⟩ : ∃ d, (C - 3) - j = d := ⟨(C - 3) - j, rfl⟩
  induction d generalizing j with
  | zero =>
    have hj_eq : j = C - 3 := by omega
    subst hj_eq
    let rLast : Fin C := ⟨C - 3 + 2, by omega⟩
    rw [suffixInvAut_step U rLast, suffixInvAut_eq_id_of_le U (by dsimp [rLast]; omega),
      FreeAut.id_comp, unipotentCall_symm, rightChain_diag]
    have hr3 : ¬ (C - 3 + 3 < C) := by omega
    have hr2 : C - 3 + 2 < C := by omega
    have hGtop : Gseq (C - 3) = (G ⟨0, by omega⟩).symm.comp (G ⟨C - 3 + 2, hr2⟩) := by
      simp [Gseq, hr3, hr2]
    have hαtop : α (C - 3) = -φ ⟨C - 3 + 2, hr2⟩ := by simp [α, hr2]
    rw [hGtop, hαtop]
    dsimp only [rLast]
    simp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_assoc]
  | succ d ih =>
    have hj1_le : j + 1 ≤ C - 3 := by omega
    let rCurr : Fin C := ⟨j + 2, by omega⟩
    rw [suffixInvAut_step U rCurr, unipotentCall_symm]
    calc (G ⟨0, by omega⟩).inv.comp ((suffixInvAut U (j + 1 + 2)).hom.comp
          (FreeAut.conj (G rCurr) (sigmaAut (-φ rCurr))).hom)
        = ((G ⟨0, by omega⟩).inv.comp (suffixInvAut U (j + 1 + 2)).hom).comp
            (FreeAut.conj (G rCurr) (sigmaAut (-φ rCurr))).hom := by
            rw [← AlgHom.comp_assoc]
      _ = ((rightChain α Gseq (j + 1) (C - 3)).comp (G ⟨j + 1 + 2, by omega⟩).inv).comp
            (FreeAut.conj (G rCurr) (sigmaAut (-φ rCurr))).hom := by
            rw [ih (j + 1) hj1_le (by omega)]
      _ = ((rightChain α Gseq (j + 1) (C - 3)).comp
            ((Gseq j).hom.comp (sigmaAut (α j)).hom)).comp (G rCurr).inv := by
          have hr3 : j + 3 < C := by omega
          have hr2 : j + 2 < C := by omega
          have hGj : Gseq j = (G ⟨j + 3, hr3⟩).symm.comp (G ⟨j + 2, hr2⟩) := by simp [Gseq, hr3]
          have hαj : α j = -φ ⟨j + 2, hr2⟩ := by simp [α, hr2]
          have hfin3 : (⟨j + 1 + 2, by omega⟩ : Fin C) = ⟨j + 3, hr3⟩ := rfl
          rw [hGj, hαj, hfin3]
          dsimp [rCurr]
          simp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_assoc]
      _ = (rightChain α Gseq j (C - 3)).comp (G rCurr).inv := by
          rw [rightChain_comp_step α Gseq hj1_le]

private lemma firstCallInv_preserves_modAugEq {G0 : FreeAut K m} (hG0 : IsUnipotentAut G0)
    (φ0 : Fin (m + 1) → K) {q : ℕ} {A B : FreeAlg K m} (hAB : ModAugEq q A B) :
    ModAugEq q (((sigmaAut (-φ0)).comp G0.symm).hom A)
      (((sigmaAut (-φ0)).comp G0.symm).hom B) := by
  have hG0inv := isUnipotentAut_symm hG0
  refine modAugEq_algHom (by simpa [((sigmaAut (-φ0)).comp G0.symm).hom_X] using inAugPow_genX)
    (fun j => by
      change InAugPow 1 ((sigmaAut (-φ0)).hom (G0.symm.hom (genTau K j)))
      exact algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX])
        (sigmaAut_inAugPow_one (-φ0)) (unipotentAut_inAugPow_one hG0inv j)) hAB

private lemma firstCallInv_comp_call (G0 : FreeAut K m) (φ0 : Fin (m + 1) → K) :
    ((sigmaAut (-φ0)).comp G0.symm).comp (FreeAut.conj G0 (sigmaAut φ0)) = G0.symm := by
  apply FreeAut.ext
  calc ((sigmaAut (-φ0)).hom.comp G0.inv).comp
        (G0.hom.comp ((sigmaAut φ0).hom.comp G0.inv))
      = (sigmaAut (-φ0)).hom.comp ((G0.inv.comp G0.hom).comp
          ((sigmaAut φ0).hom.comp G0.inv)) := by
          simp only [AlgHom.comp_assoc]
    _ = ((sigmaAut (-φ0)).hom.comp (sigmaAut φ0).hom).comp G0.inv := by
          rw [G0.inv_hom, AlgHom.id_comp, AlgHom.comp_assoc]
    _ = G0.inv := by
          rw [sigmaAut_hom_comp_neg_self φ0, AlgHom.id_comp]

private lemma unipotent_inv_pureTau_augOne {G0 : FreeAut K m} (hG0 : IsUnipotentAut G0)
    {h : FreeAlg K m} (hp : IsPureTau h) (ha2 : InAugPow 2 h) :
    IsPureTau (G0.inv h) ∧ InAugPow 1 (G0.inv h) := by
  have hGi := isUnipotentAut_symm hG0
  exact ⟨algHom_preserves_isPureTau hGi.1.1 hp,
    inAugPow_mono (by decide : 1 ≤ 2)
      (algHom_preserves_inAugPow (by simpa [G0.inv_X] using inAugPow_genX)
        (unipotentAut_inAugPow_one hGi) ha2)⟩

/-- Core modulo-`𝔪^{k+1}` impossibility for any `C ≤ k` tuple of unipotent calls (`2 ≤ k`).
    All `2 ≤ C ≤ k` are unified under split index `q = 1`. -/
private lemma no_clean_pow_modAug_from_calls [Nontrivial K] {C k : ℕ}
    (hk : 2 ≤ k) (hCk : C ≤ k)
    (G : Fin C → FreeAut K m) (φ : Fin C → (Fin (m + 1) → K))
    (hG : ∀ r, IsUnipotentAut (G r))
    (hU_mod : ∀ j : Fin (m + 1), ModAugEq (k + 1)
      ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom (genTau K j))
      ((outAut k).hom (genTau K j))) : False := by
  let U := fun r : Fin C => FreeAut.conj (G r) (sigmaAut (φ r))
  rcases Nat.eq_zero_or_pos C with hC0 | hCpos
  · have hlist : List.ofFn U = [] := List.length_eq_zero_iff.mp (by simp [hC0])
    have h0 := hU_mod 0
    change ModAugEq (k + 1) ((FreeAut.listProd (List.ofFn U)).hom (genTau K 0))
      ((outAut k).hom (genTau K 0)) at h0
    rw [hlist, FreeAut.listProd_nil, outAut_hom_genTau_zero] at h0
    have hc := h0 (FreeMonoid.ofList (List.replicate k none)) (by unfold wordLen; simp)
    have hdiff : (FreeAut.id : FreeAut K m).hom (genTau K 0) - (genTau K 0 + (genX K m) ^ k) =
        -(genX K m) ^ k := by simp
    rw [hdiff, MonoidAlgebra.coeff_neg, neg_apply,
      coeff_pow_genX_replicate, neg_eq_zero] at hc
    exact one_ne_zero hc
  · by_cases hC1 : C = 1
    · obtain ⟨hh0P, _, _, hsp⟩ := thm_34_1_unipotent_telescoping hCpos hk G hG φ hU_mod 0
      rw [Finset.sum_eq_zero (fun e _ => Fin.elim0 (Fin.cast (by omega : C - 1 = 0) e)),
        add_zero] at hsp
      have hc := hsp (FreeMonoid.ofList (List.replicate k none)) (by unfold wordLen; simp)
      rw [MonoidAlgebra.coeff_sub, sub_apply,
        isPureTau_coeff_replicate_none hh0P (by omega), coeff_pow_genX_replicate,
        zero_sub, neg_eq_zero] at hc
      exact one_ne_zero hc
    · let r0 : Fin C := ⟨0, hCpos⟩
      let ψ₁ := -φ r0
      let T₁ : FreeAut K m := (sigmaAut ψ₁).comp (G r0).symm
      obtain ⟨hh0P, hh0A, hhe, hsp⟩ := thm_34_1_unipotent_telescoping hCpos hk G hG φ hU_mod 1
      have hTsp := firstCallInv_preserves_modAugEq (hG r0) (φ r0) hsp
      rw [map_pow, T₁.hom_X, map_add, map_sum] at hTsp
      let α : ℕ → (Fin (m + 1) → K) := fun r => if hr : r + 2 < C then -φ ⟨r + 2, hr⟩ else 0
      let Gseq : ℕ → FreeAut K m := fun r =>
        if hr3 : r + 3 < C then (G ⟨r + 3, hr3⟩).symm.comp (G ⟨r + 2, by omega⟩)
        else if hr2 : r + 2 < C then (G r0).symm.comp (G ⟨r + 2, hr2⟩)
        else FreeAut.id
      have hGseq : ∀ r, IsUnipotentAut (Gseq r) := fun r => by
        dsimp [Gseq]
        split_ifs
        · exact isUnipotentAut_comp (isUnipotentAut_symm (hG _)) (hG _)
        · exact isUnipotentAut_comp (isUnipotentAut_symm (hG r0)) (hG _)
        · exact isUnipotentAut_id
      obtain ⟨hL0, hVan, hNorm, hAnn⟩ := lemma_4_1_recursive_right_chain α Gseq hGseq (C - 3)
      let baseAnn : FreeAlg K m →ₗ[K] K :=
        if 3 ≤ C then ctensor (ell 0) (psiChain α Gseq (C - 3)) else ell 0
      have hbase0 : InLPlus baseAnn := by
        dsimp only [baseAnn]; split_ifs <;> [exact ctensor_inLPlus _ _; exact ell_inLPlus 0]
      have hbase_van : ∀ P : FreeAlg K m, InAugPow C P → baseAnn P = 0 := fun P hP => by
        dsimp only [baseAnn]
        split_ifs with hC3
        · rw [show C = (C - 3 + 2) + 1 by omega] at hP
          exact ctensor_ell_vanishes_on_augPow hL0 hVan hP
        · exact ell_eq_zero_of_inAugPow_two 0 (by rwa [show C = 2 by omega] at hP)
      have hbase_X : baseAnn ((genX K m) ^ (C - 1)) = 1 := by
        dsimp only [baseAnn]
        split_ifs with hC3
        · rw [show C - 1 = 1 + (C - 2) by omega, pow_add, pow_one, ctensor_ell_genX_mul 0 hL0,
            hNorm]
          simp [show C - 2 = (C - 3) + 1 by omega]
        · rw [show C - 1 = 1 by omega, pow_one, ell_genX]
      let Ψ := pullFunc baseAnn (sigmaAut (-ψ₁)).hom
      have hΨ0 : InLPlus Ψ := pullFunc_inLPlus hbase0 _
      let Ω := tensorLeftPow (ell 0) (k - C + 1) Ψ
      have hΩ_van : ∀ Q : FreeAlg K m, InAugPow (k + 1) Q → Ω Q = 0 := fun Q hQ => by
        rw [show k + 1 = (k - C + 1) + C by omega] at hQ
        exact tensorLeftPow_vanishes_on_augPow 0 hΨ0 (fun R hR => hbase_van _
          (algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX])
            (sigmaAut_inAugPow_one _) hR)) (k - C + 1) hQ
      have hΩ_Xk : Ω ((genX K m) ^ k) = 1 := by
        rw [show k = (k - C + 1) + (C - 1) by omega]
        dsimp only [Ω]
        rw [tensorLeftPow_genX_pow 0 hΨ0 (k - C + 1) (C - 1)]
        simp [Ψ, sigmaAut, hbase_X]
      obtain ⟨Φ_pre, hΦ_pre, hre⟩ := tensorLeftPow_reassoc_right (θ := ψ₁) hbase0 (k - C)
      have hpull_Ω : pullFunc Ω (sigmaAut ψ₁).hom = ctensor Φ_pre baseAnn := by
        dsimp only [Ω, Ψ]
        rw [tensorLeftPow_comp_sigmaAut, ell_comp_sigmaAut, zero_add, pullFunc_comp,
          sigmaAut_hom_comp_neg_self, pullFunc_id, hre]
      let fhat : Fin C → FreeAlg K m := fun r => (G r).hom (genTau K 0) - genTau K 0
      let he : Fin (C - 1) → FreeAlg K m :=
        fun e => fhat ⟨e.val + 1, by omega⟩ - fhat ⟨e.val, by omega⟩
      have hΩ_h0 : Ω (T₁.hom (fhat r0 - fhat ⟨C - 1, Nat.sub_lt hCpos Nat.one_pos⟩)) = 0 := by
        obtain ⟨hp, ha⟩ := unipotent_inv_pureTau_augOne (hG r0) hh0P hh0A
        change pullFunc Ω (sigmaAut ψ₁).hom _ = 0
        rw [hpull_Ω]
        dsimp only [baseAnn]
        split_ifs
        · exact (hAnn Φ_pre hΦ_pre _ hp ha).1
        · exact ctensor_ell0_right_annihilates_pureTau hΦ_pre hp
      have hΩ_sum : ∀ e : Fin (C - 1),
          Ω (T₁.hom (if e.val < 1 then (prefixAut U (e.val + 1)).hom (he e)
            else (suffixInvAut U (e.val + 1)).hom (he e))) = 0 := by
        intro e
        split_ifs with he1
        · have hp1 : prefixAut U (e.val + 1) = U r0 := by
            rw [show e.val = 0 by omega]
            simpa [r0] using prefixAut_succ U r0
          rw [hp1]
          change Ω ((T₁.comp (U r0)).hom (he e)) = 0
          rw [firstCallInv_comp_call (G r0) (φ r0)]
          have hp := algHom_preserves_isPureTau (isUnipotentAut_symm (hG r0)).1.1 (hhe e).1
          exact ctensor_ell0_left_annihilates_pureTau (tensorLeftPow_inLPlus hΨ0 (k - C)) hp
        · have hC3 : 3 ≤ C := by omega
          let j := e.val - 1
          have hj_le : j ≤ C - 3 := by omega
          rw [show e.val + 1 = j + 2 by omega]
          have hT_suf : T₁.hom ((suffixInvAut U (j + 2)).hom (he e)) =
              (sigmaAut ψ₁).hom
                (rightChain α Gseq j (C - 3) ((G ⟨j + 2, by omega⟩).inv (he e))) := by
            change (sigmaAut ψ₁).hom (((G r0).inv.comp (suffixInvAut U (j + 2)).hom) (he e)) = _
            rw [suffixInvAut_eq_rightChain_ge3 hC3 G φ j hj_le]
            rfl
          rw [hT_suf]
          obtain ⟨hp, ha⟩ :=
            unipotent_inv_pureTau_augOne (hG ⟨j + 2, by omega⟩) (hhe e).1 (hhe e).2
          change pullFunc Ω (sigmaAut ψ₁).hom _ = 0
          rw [hpull_Ω]
          simp only [baseAnn, hC3, ↓reduceIte]
          exact (hAnn Φ_pre hΦ_pre _ hp ha).2 j hj_le
      have hdiff0 := hΩ_van _ hTsp
      rw [map_sub, map_add, map_sum, hΩ_h0, Finset.sum_eq_zero fun e _ => hΩ_sum e,
        hΩ_Xk, add_zero, zero_sub, neg_eq_zero] at hdiff0
      exact one_ne_zero hdiff0

/-- Core `mod 𝔪^{k+1}` lower-bound engine (`covers both Theorem 34.3 and Corollary 34.4`):
    over any nontrivial commutative ring `K`, if `2 ≤ k` and `P.numCalls ≤ k`, then `progAut P`
    cannot match `outAut k` modulo `𝔪^{k+1}` across `(τ_0, …, τ_m)`. -/
theorem no_clean_pow_modAug [Nontrivial K] {P : RegProg K m} {k : ℕ}
    (hk : 2 ≤ k) (hCk : P.numCalls ≤ k)
    (hMod : ∀ j : Fin (m + 1), ModAugEq (k + 1)
      ((progAut P).hom (genTau K j)) ((outAut k).hom (genTau K j))) : False := by
  obtain ⟨G, φ, hG, hU_mod⟩ := lemma_2_1_modAug_factorization (by omega : 1 ≤ k) hMod
  exact no_clean_pow_modAug_from_calls hk hCk G φ hG hU_mod

end ModAugLowerBoundEngine
end Cslib.Catalytic.NoncommPowering

end
