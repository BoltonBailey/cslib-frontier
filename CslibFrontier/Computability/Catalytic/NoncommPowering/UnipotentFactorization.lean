/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.FreeAut
import Mathlib.Tactic.Abel

/-!
# Section 2a: Constant Elimination, `GL(V_τ)` Absorption, & Unipotent Factorization (`Lemma 2.1`)

Proves unconditionally over any commutative ring `K` that every `C`-call clean register program
`P` computing `X^k` (identically or modulo `𝔪^{k+1}`) factors into a product of `C` unipotent
conjugates `U_r = G̃_r ∘ Σ_{φ_r} ∘ G̃_r⁻¹`:
- `progAut_factor_general`: pushes all pure-`τ` shears to the right and absorbs constants and
  invertible linear parts into unipotent conjugates.
- `lemma_2_1_unipotent_call_factorization`: exact identity `U_0 ∘ ⋯ ∘ U_{C-1} = outAut k`.
- `lemma_2_1_modAug_factorization`: modulo-`𝔪^{k+1}` factorization used by `Corollary 34.4`.
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section UnipotentFactorization
variable {K : Type*} [CommRing K] {m : ℕ}

/-! ### 1. Pure Scalar Translation and Linear `GL(V_τ)` Extraction -/

/-- Pure scalar translation `T_c` (`τ_j ↦ τ_j + c_j`). -/
private def transAut (c : Fin (m + 1) → K) : FreeAut K m where
  hom := mkEndo fun j => genTau K j + algebraMap K (FreeAlg K m) (c j)
  inv := mkEndo fun j => genTau K j - algebraMap K (FreeAlg K m) (c j)
  hom_inv := freeAlg_algHom_ext (by simp) fun j => by
    simp only [AlgHom.comp_apply, mkEndo_genTau, map_sub, AlgHom.commutes, AlgHom.id_apply]
    abel
  inv_hom := freeAlg_algHom_ext (by simp) fun j => by
    simp only [AlgHom.comp_apply, mkEndo_genTau, map_add, AlgHom.commutes, AlgHom.id_apply]
    abel
  hom_X := by simp

private lemma isPureTauAut_trans (c : Fin (m + 1) → K) : IsPureTauAut (transAut c) :=
  ⟨fun j => by
    simp only [transAut, mkEndo_genTau]
    exact isPureTau_add (isPureTau_genTau j) (isPureTau_algebraMap (c j)),
   fun j => by
    simp only [transAut, mkEndo_genTau]
    exact isPureTau_sub (isPureTau_genTau j) (isPureTau_algebraMap (c j))⟩

private lemma conj_transAut_sigmaAut (c ψ : Fin (m + 1) → K) :
    FreeAut.conj (transAut c) (sigmaAut ψ) = sigmaAut ψ := by
  apply FreeAut.ext
  refine freeAlg_algHom_ext (by simp) fun j => ?_
  simp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_apply,
    transAut, sigmaAut, mkEndo_genTau, mkEndo_genX, map_sub, map_add, map_smul, AlgHom.commutes]
  abel

/-- Homogeneous length-`1` `τ`-part of an endomorphism `Φ`. -/
private def linHom (Φ : FreeAlg K m →ₐ[K] FreeAlg K m) : FreeAlg K m →ₐ[K] FreeAlg K m :=
  mkEndo fun j => ∑ i : Fin (m + 1),
    ((Φ (genTau K j)).coeff (FreeMonoid.of (some i))) • genTau K i

private lemma inAugPow_two_sub_linPart {P : FreeAlg K m}
    (hPure : IsPureTau P) (hP1 : InAugPow 1 P) :
    InAugPow 2 (P - ∑ i : Fin (m + 1), (P.coeff (FreeMonoid.of (some i))) • genTau K i) := by
  intro w hw
  rw [MonoidAlgebra.coeff_sub, sub_apply, coeff_finset_sum]
  cases w using FreeMonoid.mulCasesOn with
  | one =>
    have hsum : ∑ i : Fin (m + 1),
        ((P.coeff (FreeMonoid.of (some i))) • genTau K i).coeff 1 = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, inAugPow_genTau i 1 (by simp), mul_zero]
    rw [hP1 1 (by simp), hsum, sub_self]
  | of_mul s ws =>
    rw [wordLen_mul, wordLen_of] at hw
    have hws : ws = 1 := wordLen_eq_zero_iff.mp (by omega)
    subst hws
    rw [mul_one]
    cases s with
    | none =>
      have hp0 : P.coeff (FreeMonoid.of none) = 0 := by
        by_contra hc
        exact absurd (by simp : (none : Sym m) ∈ FreeMonoid.toList (FreeMonoid.of none))
          (hPure (FreeMonoid.of none) (Finsupp.mem_support_iff.mpr hc))
      have hsum : ∑ i : Fin (m + 1),
          ((P.coeff (FreeMonoid.of (some i))) • genTau K i).coeff (FreeMonoid.of none) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_genTau_of_none, mul_zero]
      rw [hp0, hsum, sub_self]
    | some r =>
      have hsum : ∑ i : Fin (m + 1),
          ((P.coeff (FreeMonoid.of (some i))) • genTau K i).coeff (FreeMonoid.of (some r)) =
          P.coeff (FreeMonoid.of (some r)) := by
        simp_rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_genTau_of_some]
        simp
      rw [hsum, sub_self]

private lemma coeff_of_some_apply_pureTau_augOne {Φ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hX : InAugPow 1 (Φ (genX K m))) (hAug : ∀ r, InAugPow 1 (Φ (genTau K r)))
    {P : FreeAlg K m} (hPure : IsPureTau P) (hP1 : InAugPow 1 P) (i : Fin (m + 1)) :
    (Φ P).coeff (FreeMonoid.of (some i)) =
      ∑ r : Fin (m + 1), P.coeff (FreeMonoid.of (some r)) *
        (Φ (genTau K r)).coeff (FreeMonoid.of (some i)) := by
  set L : FreeAlg K m := ∑ r : Fin (m + 1), (P.coeff (FreeMonoid.of (some r))) • genTau K r
  have h0 : (Φ (P - L)).coeff (FreeMonoid.of (some i)) = 0 :=
    algHom_preserves_inAugPow hX hAug (inAugPow_two_sub_linPart hPure hP1)
      (FreeMonoid.of (some i)) (by simp [wordLen_of])
  rw [map_sub, MonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero] at h0
  rw [h0]
  simp only [L, map_sum, map_smul, coeff_finset_sum, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private lemma linHom_id : linHom (AlgHom.id K (FreeAlg K m)) = AlgHom.id K (FreeAlg K m) := by
  refine freeAlg_algHom_ext (by simp [linHom]) fun j => ?_
  simp only [linHom, mkEndo_genTau, AlgHom.id_apply, coeff_genTau_of_some]
  simp

private lemma linHom_idem (Φ : FreeAlg K m →ₐ[K] FreeAlg K m) : linHom (linHom Φ) = linHom Φ := by
  refine freeAlg_algHom_ext (by simp [linHom]) fun j => ?_
  simp only [linHom, mkEndo_genTau]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [coeff_finset_sum]
  simp_rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_genTau_of_some]
  simp

private lemma linHom_comp {Φ Ψ : FreeAlg K m →ₐ[K] FreeAlg K m}
    (hΦX : InAugPow 1 (Φ (genX K m))) (hΦAug : ∀ r, InAugPow 1 (Φ (genTau K r)))
    (hΨPure : ∀ j, IsPureTau (Ψ (genTau K j))) (hΨAug : ∀ j, InAugPow 1 (Ψ (genTau K j))) :
    (linHom Φ).comp (linHom Ψ) = linHom (Φ.comp Ψ) := by
  refine freeAlg_algHom_ext (by simp [linHom]) fun j => ?_
  simp only [AlgHom.comp_apply, linHom, mkEndo_genTau, map_sum, map_smul]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, coeff_of_some_apply_pureTau_augOne hΦX hΦAug (hΨPure j) (hΨAug j) i]

/-- Invertible linear part `L ∈ GL(V_τ)` extended to `FreeAut K m`. -/
private def linAut (G : FreeAut K m) (hPure : IsPureTauAut G)
    (hAug : ∀ j, InAugPow 1 (G.hom (genTau K j))) : FreeAut K m where
  hom := linHom G.hom
  inv := linHom G.inv
  hom_inv := by
    rw [linHom_comp (by simpa [G.hom_X] using inAugPow_genX) hAug hPure.2
      (inv_inAugPow_one_of_hom hAug), G.hom_inv, linHom_id]
  inv_hom := by
    rw [linHom_comp (by simpa [G.inv_X] using inAugPow_genX) (inv_inAugPow_one_of_hom hAug)
      hPure.1 hAug, G.inv_hom, linHom_id]
  hom_X := by simp [linHom]

private lemma conj_linAut_sigmaAut (G : FreeAut K m) (hPure : IsPureTauAut G)
    (hAug : ∀ j, InAugPow 1 (G.hom (genTau K j))) (ψ : Fin (m + 1) → K) :
    ∃ φ : Fin (m + 1) → K, FreeAut.conj (linAut G hPure hAug) (sigmaAut ψ) = sigmaAut φ := by
  obtain ⟨L, hL_def⟩ : ∃ L, L = linAut G hPure hAug := ⟨_, rfl⟩
  rw [← hL_def]
  refine ⟨fun j => ∑ i : Fin (m + 1),
      ((G.inv (genTau K j)).coeff (FreeMonoid.of (some i))) * ψ i, ?_⟩
  apply FreeAut.ext
  refine freeAlg_algHom_ext (by simp) fun j => ?_
  have hexp : (sigmaAut ψ).hom (L.inv (genTau K j)) =
      L.inv (genTau K j) +
      (∑ i : Fin (m + 1), ((G.inv (genTau K j)).coeff (FreeMonoid.of (some i))) * ψ i) •
        genX K m := by
    have hLinv : L.inv (genTau K j) = linHom G.inv (genTau K j) := by rw [hL_def]; rfl
    rw [hLinv]
    simp only [linHom, mkEndo_genTau, map_sum, map_smul, sigmaAut, smul_add, smul_smul,
      Finset.sum_add_distrib, ← Finset.sum_smul]
  dsimp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_apply]
  change L.hom ((sigmaAut ψ).hom (L.inv (genTau K j))) = _
  rw [hexp, map_add, map_smul, L.hom_inv_apply, L.hom_X]
  simp [sigmaAut]

private lemma exists_augOne_pureTau_conj {S : FreeAut K m} (hS : IsPureTauAut S)
    (ψ : Fin (m + 1) → K) :
    ∃ G' : FreeAut K m,
      IsPureTauAut G' ∧
      (∀ j, InAugPow 1 (G'.hom (genTau K j))) ∧
      FreeAut.conj S (sigmaAut ψ) = FreeAut.conj G' (sigmaAut ψ) := by
  obtain ⟨c, hc_def⟩ : ∃ c : Fin (m + 1) → K, c = fun j => (S.hom (genTau K j)).coeff 1 := ⟨_, rfl⟩
  obtain ⟨G', hG'_def⟩ : ∃ G' : FreeAut K m, G' = S.comp (transAut (-c)) := ⟨_, rfl⟩
  have hG'Pure : IsPureTauAut G' := hG'_def ▸ isPureTauAut_comp hS (isPureTauAut_trans (-c))
  have hG'Aug : ∀ j, InAugPow 1 (G'.hom (genTau K j)) := fun j => by
    rw [inAugPow_one_iff_coeff_one]
    have hGj : G'.hom (genTau K j) = S.hom (genTau K j) - algebraMap K (FreeAlg K m) (c j) := by
      rw [hG'_def]
      dsimp only [FreeAut.comp, transAut]
      rw [AlgHom.comp_apply, mkEndo_genTau, Pi.neg_apply, map_add, AlgHom.commutes, map_neg]
      abel
    rw [hGj, MonoidAlgebra.coeff_sub, sub_apply, coeff_algebraMap_one, hc_def, sub_self]
  have hS_eq : S = G'.comp (transAut c) := by
    apply FreeAut.ext
    refine freeAlg_algHom_ext (by simp) fun j => ?_
    rw [hG'_def]
    simp only [FreeAut.comp, transAut, AlgHom.comp_apply, mkEndo_genTau, Pi.neg_apply,
      map_add, AlgHom.commutes, map_neg]
    abel
  refine ⟨G', hG'Pure, hG'Aug, ?_⟩
  rw [hS_eq, FreeAut.conj_comp, conj_transAut_sigmaAut]

private lemma exists_unipotent_of_augOne_conj {G' : FreeAut K m}
    (hG'Pure : IsPureTauAut G') (hG'Aug : ∀ j, InAugPow 1 (G'.hom (genTau K j)))
    (ψ : Fin (m + 1) → K) :
    ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
      IsUnipotentAut G ∧ FreeAut.conj G' (sigmaAut ψ) = FreeAut.conj G (sigmaAut φ) := by
  obtain ⟨L, hL_def⟩ : ∃ L, L = linAut G' hG'Pure hG'Aug := ⟨_, rfl⟩
  obtain ⟨Gtilde, hGt_def⟩ : ∃ Gtilde, Gtilde = G'.comp L.symm := ⟨_, rfl⟩
  have hL_hom : L.hom = linHom G'.hom := by rw [hL_def]; rfl
  have hL_inv : L.inv = linHom G'.inv := by rw [hL_def]; rfl
  have hGt_hom : Gtilde.hom = G'.hom.comp L.inv := by rw [hGt_def]; rfl
  have hLPure : IsPureTauAut L :=
    ⟨fun j => by
      rw [hL_hom]; simp only [linHom, mkEndo_genTau]
      exact isPureTau_sum _ fun i _ => isPureTau_smul _ (isPureTau_genTau i),
     fun j => by
      rw [hL_inv]; simp only [linHom, mkEndo_genTau]
      exact isPureTau_sum _ fun i _ => isPureTau_smul _ (isPureTau_genTau i)⟩
  have hGtPure : IsPureTauAut Gtilde :=
    hGt_def ▸ isPureTauAut_comp hG'Pure (isPureTauAut_symm hLPure)
  have hLAugInv : ∀ j, InAugPow 1 (L.inv (genTau K j)) := fun j => by
    rw [hL_inv]; simp only [linHom, mkEndo_genTau]
    exact inAugPow_sum _ fun i _ => inAugPow_smul _ (inAugPow_genTau i)
  have hGtAug : ∀ j, InAugPow 1 (Gtilde.hom (genTau K j)) := fun j => by
    rw [hGt_hom, AlgHom.comp_apply]
    exact algHom_preserves_inAugPow (by simpa using inAugPow_genX) hG'Aug (hLAugInv j)
  have hGtLin : linHom Gtilde.hom = AlgHom.id K (FreeAlg K m) := by
    rw [hGt_hom, ← linHom_comp (by simpa using inAugPow_genX) hG'Aug hLPure.2 hLAugInv,
      ← hL_hom, hL_inv, linHom_idem, ← hL_inv]
    exact L.hom_inv
  have hGtUni : IsUnipotentAut Gtilde := by
    refine ⟨hGtPure, fun j => ?_⟩
    have hsub := inAugPow_two_sub_linPart (hGtPure.1 j) (hGtAug j)
    have hlinj : (∑ i : Fin (m + 1),
        ((Gtilde.hom (genTau K j)).coeff (FreeMonoid.of (some i))) • genTau K i) = genTau K j := by
      have hlin_app : linHom Gtilde.hom (genTau K j) =
          ∑ i : Fin (m + 1),
            ((Gtilde.hom (genTau K j)).coeff (FreeMonoid.of (some i))) • genTau K i := by
        simp [linHom]
      rw [← hlin_app, hGtLin, AlgHom.id_apply]
    rwa [hlinj] at hsub
  obtain ⟨φ, hφ⟩ := conj_linAut_sigmaAut G' hG'Pure hG'Aug ψ
  rw [← hL_def] at hφ
  have hG'_eq : G' = Gtilde.comp L := by
    rw [hGt_def, FreeAut.comp_assoc, FreeAut.symm_comp, FreeAut.comp_id]
  refine ⟨Gtilde, φ, hGtUni, ?_⟩
  rw [hG'_eq, FreeAut.conj_comp, hφ]

/-- Single-call unipotent conjugation (`core step of Lemma 2.1`): for any pure-`τ` automorphism
    `S` and covector `ψ`, `S ∘ Σ_ψ ∘ S⁻¹ = G̃ ∘ Σ_φ ∘ G̃⁻¹` for a unipotent `G̃`. -/
private lemma single_call_unipotent_conj {S : FreeAut K m}
    (hS : IsPureTauAut S) (ψ : Fin (m + 1) → K) :
    ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
      IsUnipotentAut G ∧ FreeAut.conj S (sigmaAut ψ) = FreeAut.conj G (sigmaAut φ) := by
  obtain ⟨G', hG'Pure, hG'Aug, hconj₁⟩ := exists_augOne_pureTau_conj hS ψ
  obtain ⟨G, φ, hGUni, hconj₂⟩ := exists_unipotent_of_augOne_conj hG'Pure hG'Aug ψ
  exact ⟨G, φ, hGUni, hconj₁.trans hconj₂⟩

/-! ### 2. Program Factorization and `Lemma 2.1` -/

lemma progAut_factor_general (P : RegProg K m) :
    ∀ (S : FreeAut K m), IsPureTauAut S →
      ∃ (Us : List (FreeAut K m)) (S_end : FreeAut K m),
        Us.length = P.numCalls ∧
        IsPureTauAut S_end ∧
        (∀ U ∈ Us, ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
          IsUnipotentAut G ∧ U = FreeAut.conj G (sigmaAut φ)) ∧
        S.comp (progAut P) = (FreeAut.listProd Us).comp S_end := by
  induction P with
  | nil =>
    intro S hS
    refine ⟨[], S, rfl, hS, fun _ h => (List.not_mem_nil h).elim, ?_⟩
    simp
  | cons I rest ih =>
    intro S hS
    cases I with
    | shear dst poly =>
      have hS' : IsPureTauAut (S.comp (shearAut dst poly)) :=
        isPureTauAut_comp hS (isPureTauAut_shear dst poly)
      obtain ⟨Us, S_end, hlen, hSend, hUs, heq⟩ := ih (S.comp (shearAut dst poly)) hS'
      refine ⟨Us, S_end, by simpa [RegProg.numCalls, RegInstr.isCall] using hlen, hSend, hUs, ?_⟩
      rw [progAut_cons_shear, ← FreeAut.comp_assoc]
      exact heq
    | call dst lam =>
      obtain ⟨G, φ, hG, hconj⟩ := single_call_unipotent_conj hS (Pi.single dst lam)
      obtain ⟨Us_rest, S_end, hlen, hSend, hUs, heq⟩ := ih S hS
      obtain ⟨U0, hU0_def⟩ : ∃ U0, U0 = FreeAut.conj G (sigmaAut φ) := ⟨_, rfl⟩
      refine ⟨U0 :: Us_rest, S_end,
        by simp [RegProg.numCalls, RegInstr.isCall, hlen, Nat.add_comm], hSend, ?_, ?_⟩
      · intro U hU
        rcases List.mem_cons.mp hU with rfl | hmem
        · exact ⟨G, φ, hG, hU0_def⟩
        · exact hUs U hmem
      · calc S.comp (progAut (RegInstr.call dst lam :: rest))
            = (S.comp (sigmaAut (Pi.single dst lam))).comp (progAut rest) := by
                rw [progAut_cons_call, FreeAut.comp_assoc]
          _ = ((FreeAut.conj S (sigmaAut (Pi.single dst lam))).comp S).comp (progAut rest) := by
                rw [FreeAut.conj_comp_self]
          _ = (U0.comp S).comp (progAut rest) := by rw [hconj, ← hU0_def]
          _ = U0.comp (S.comp (progAut rest)) := by rw [FreeAut.comp_assoc]
          _ = U0.comp ((FreeAut.listProd Us_rest).comp S_end) := by rw [heq]
          _ = (FreeAut.listProd (U0 :: Us_rest)).comp S_end := by
                rw [FreeAut.listProd_cons, FreeAut.comp_assoc]

private lemma killXHom_comp_pureTauAut {G : FreeAut K m} (hG : IsPureTauAut G) :
    (killXHom (K := K) (m := m)).comp G.hom = G.hom.comp killXHom := by
  refine freeAlg_algHom_ext (by simp [G.hom_X]) fun j => ?_
  simp only [AlgHom.comp_apply, killXHom_genTau]
  exact killXHom_eq_self_of_isPureTau (hG.1 j)

private lemma killXHom_comp_unipotentCall {G : FreeAut K m}
    (hG : IsUnipotentAut G) (φ : Fin (m + 1) → K) :
    (killXHom (K := K) (m := m)).comp (FreeAut.conj G (sigmaAut φ)).hom = killXHom := by
  have h1 := killXHom_comp_pureTauAut hG.1
  have h2 := killXHom_comp_pureTauAut (isPureTauAut_symm hG.1)
  refine freeAlg_algHom_ext (by simp) fun j => ?_
  simp only [FreeAut.conj, FreeAut.comp, FreeAut.symm, AlgHom.comp_apply, killXHom_genTau]
  have step1 := DFunLike.congr_fun h1 ((sigmaAut φ).hom (G.inv (genTau K j)))
  have step2 := DFunLike.congr_fun (killXHom_comp_sigmaAut φ) (G.inv (genTau K j))
  have step3 := DFunLike.congr_fun h2 (genTau K j)
  simp only [AlgHom.comp_apply, killXHom_genTau, FreeAut.symm_hom] at step1 step2 step3
  rw [step1, step2, step3, G.hom_inv_apply]

private lemma killXHom_comp_listProd {Us : List (FreeAut K m)}
    (hUs : ∀ U ∈ Us, ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
      IsUnipotentAut G ∧ U = FreeAut.conj G (sigmaAut φ)) :
    (killXHom (K := K) (m := m)).comp (FreeAut.listProd Us).hom = killXHom := by
  induction Us with
  | nil => rfl
  | cons U rest ih =>
    obtain ⟨G, φ, hG, rfl⟩ := hUs U List.mem_cons_self
    calc killXHom.comp ((FreeAut.conj G (sigmaAut φ)).hom.comp (FreeAut.listProd rest).hom)
        = (killXHom.comp (FreeAut.conj G (sigmaAut φ)).hom).comp (FreeAut.listProd rest).hom := rfl
      _ = killXHom.comp (FreeAut.listProd rest).hom := by rw [killXHom_comp_unipotentCall hG φ]
      _ = killXHom := ih fun V hV => hUs V (List.mem_cons_of_mem _ hV)

private lemma listProd_unipotentCalls_inAugPow_one {L : List (FreeAut K m)}
    (hL : ∀ U ∈ L, ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
      IsUnipotentAut G ∧ U = FreeAut.conj G (sigmaAut φ)) (j : Fin (m + 1)) :
    InAugPow 1 ((FreeAut.listProd L).hom (genTau K j)) := by
  induction L generalizing j with
  | nil => exact inAugPow_genTau j
  | cons U rest ih =>
    obtain ⟨G, φ, hG, rfl⟩ := hL U List.mem_cons_self
    exact algHom_preserves_inAugPow (by simpa using inAugPow_genX)
      (unipotentCall_inAugPow_one hG φ)
      (ih (fun V hV => hL V (List.mem_cons_of_mem _ hV)) j)

private lemma exists_unipotentCall_tuple {C : ℕ} {Us : List (FreeAut K m)} (hlen : Us.length = C)
    (hUs : ∀ U ∈ Us, ∃ (G : FreeAut K m) (φ : Fin (m + 1) → K),
      IsUnipotentAut G ∧ U = FreeAut.conj G (sigmaAut φ)) :
    ∃ (G : Fin C → FreeAut K m) (φ : Fin C → (Fin (m + 1) → K)),
      (∀ r, IsUnipotentAut (G r)) ∧
      List.ofFn (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) = Us := by
  let idxEquiv : Fin C ≃ Fin Us.length := finCongr hlen.symm
  have hchoose : ∀ r : Fin C, ∃ (Gr : FreeAut K m) (φr : Fin (m + 1) → K),
      IsUnipotentAut Gr ∧ Us.get (idxEquiv r) = FreeAut.conj Gr (sigmaAut φr) :=
    fun r => hUs _ (List.get_mem Us (idxEquiv r))
  choose G φ hG hUeq using hchoose
  refine ⟨G, φ, hG, List.ext_getElem (by simp [hlen]) fun i _ hi2 => ?_⟩
  rw [List.getElem_ofFn]
  simpa [idxEquiv] using (hUeq ⟨i, by simpa [hlen] using hi2⟩).symm

/-- **`Lemma 2.1` (Division-Free Constant Elimination & Unipotent Call Factorization):**
    For any `C`-call clean register program `P` computing `X^k` (`k ≥ 1`) over any `CommRing K`,
    `P` factors identically in `FreeAut K m` as `U_0 ∘ ⋯ ∘ U_{C-1} = Σ_out`
    with `U_r = G̃_r ∘ Σ_{φ_r} ∘ G̃_r⁻¹`. -/
theorem lemma_2_1_unipotent_call_factorization {P : RegProg K m} {k : ℕ} (hk : 1 ≤ k)
    (hClean : CleanlyComputesPowFree P k) :
    ∃ (G : Fin P.numCalls → FreeAut K m) (φ : Fin P.numCalls → (Fin (m + 1) → K)),
      (∀ r, IsUnipotentAut (G r)) ∧
      FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r))) = outAut k := by
  obtain ⟨Us, S_end, hlen, hSend, hUs, heq⟩ := progAut_factor_general P FreeAut.id isPureTauAut_id
  rw [FreeAut.id_comp] at heq
  have hprog_out : progAut P = outAut k := by
    apply FreeAut.ext
    refine freeAlg_algHom_ext (by simp [(progAut P).hom_X, outAut]) fun j => ?_
    rw [← evalProgFree_eq_progAut]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp [hClean.1]
    · simp [hClean.2 i, Fin.succ_ne_zero]
  rw [hprog_out] at heq
  have hkill_rhs : (killXHom (K := K) (m := m)).comp ((FreeAut.listProd Us).comp S_end).hom =
      killXHom.comp S_end.hom := by
    calc killXHom.comp ((FreeAut.listProd Us).hom.comp S_end.hom)
        = (killXHom.comp (FreeAut.listProd Us).hom).comp S_end.hom := rfl
      _ = killXHom.comp S_end.hom := by rw [killXHom_comp_listProd hUs]
  have hSend_id : S_end = FreeAut.id := by
    apply FreeAut.ext
    refine freeAlg_algHom_ext (by simp [S_end.hom_X]) fun j => ?_
    have hj := congrArg (fun f : FreeAlg K m →ₐ[K] FreeAlg K m => f (genTau K j))
      (hkill_rhs.symm.trans (congrArg (fun x : FreeAut K m => killXHom.comp x.hom) heq.symm
        |>.trans (killXHom_comp_outAut hk)))
    simpa [killXHom_eq_self_of_isPureTau (hSend.1 j)] using hj
  rw [hSend_id, FreeAut.comp_id] at heq
  obtain ⟨G, φ, hG, hlist⟩ := exists_unipotentCall_tuple hlen hUs
  exact ⟨G, φ, hG, hlist.symm ▸ heq.symm⟩

/-- Modulo-`𝔪^{k+1}` generalization of `Lemma 2.1` (`used directly by Corollary 34.4`):
    whenever `(progAut P)(τ_j) ≡ Σ_out(τ_j) (mod 𝔪^{k+1})` for all `j`, `P` factors into `C`
    unipotent calls `U_r` satisfying `(U_0 ∘ ⋯ ∘ U_{C-1})(τ_j) ≡ Σ_out(τ_j) (mod 𝔪^{k+1})`. -/
theorem lemma_2_1_modAug_factorization {P : RegProg K m} {k : ℕ} (hk : 1 ≤ k)
    (hMod : ∀ j : Fin (m + 1), ModAugEq (k + 1) ((progAut P).hom (genTau K j))
      ((outAut k).hom (genTau K j))) :
    ∃ (G : Fin P.numCalls → FreeAut K m) (φ : Fin P.numCalls → (Fin (m + 1) → K)),
      (∀ r, IsUnipotentAut (G r)) ∧
      (∀ j : Fin (m + 1), ModAugEq (k + 1)
        ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom
          (genTau K j))
        ((outAut k).hom (genTau K j))) := by
  obtain ⟨Us, S_end, hlen, hSend, hUs, heq⟩ := progAut_factor_general P FreeAut.id isPureTauAut_id
  rw [FreeAut.id_comp] at heq
  have hSend_mod : ∀ j : Fin (m + 1), ModAugEq (k + 1) (S_end.hom (genTau K j)) (genTau K j) := by
    intro j
    have h1 := modAugEq_algHom (Φ := killXHom) (by simpa using inAugPow_zero_elem 1)
      (fun i => by simpa using inAugPow_genTau i) (hMod j)
    have hlhs : killXHom ((progAut P).hom (genTau K j)) = S_end.hom (genTau K j) := by
      have hf : killXHom.comp (progAut P).hom = killXHom.comp S_end.hom := by
        rw [heq]
        calc killXHom.comp ((FreeAut.listProd Us).hom.comp S_end.hom)
            = (killXHom.comp (FreeAut.listProd Us).hom).comp S_end.hom := rfl
          _ = killXHom.comp S_end.hom := by rw [killXHom_comp_listProd hUs]
      simpa [killXHom_eq_self_of_isPureTau (hSend.1 j)] using DFunLike.congr_fun hf (genTau K j)
    have hrhs : killXHom ((outAut (K := K) (m := m) k).hom (genTau K j)) = genTau K j := by
      simpa using DFunLike.congr_fun (killXHom_comp_outAut (K := K) (m := m) hk) (genTau K j)
    rwa [hlhs, hrhs] at h1
  have hSend_aug1 : ∀ j, InAugPow 1 (S_end.hom (genTau K j)) := fun j => by
    have hsplit : S_end.hom (genTau K j) =
        (S_end.hom (genTau K j) - genTau K j) + genTau K j := by abel
    rw [hsplit]
    exact inAugPow_add (inAugPow_mono (by omega) (hSend_mod j)) (inAugPow_genTau j)
  have hSendInv_mod : ∀ j, ModAugEq (k + 1) (S_end.inv (genTau K j)) (genTau K j) := fun j => by
    simpa using modAugEq_algHom (by simpa [S_end.inv_X] using inAugPow_genX)
      (inv_inAugPow_one_of_hom hSend_aug1) (modAugEq_symm (hSend_mod j))
  have hprog_aug1 : ∀ j, InAugPow 1 ((progAut P).hom (genTau K j)) := fun j => by
    rw [heq]
    exact algHom_preserves_inAugPow (by simpa [(FreeAut.listProd Us).hom_X] using inAugPow_genX)
      (listProd_unipotentCalls_inAugPow_one hUs) (hSend_aug1 j)
  have hUs_mod : ∀ j, ModAugEq (k + 1) ((FreeAut.listProd Us).hom (genTau K j))
      ((outAut k).hom (genTau K j)) := fun j => by
    have hstep1 : (FreeAut.listProd Us).hom (genTau K j) =
        (progAut P).hom (S_end.inv (genTau K j)) := by
      rw [heq]
      simp [FreeAut.comp]
    rw [hstep1]
    exact modAugEq_trans
      (modAugEq_algHom (by simpa [(progAut P).hom_X] using inAugPow_genX) hprog_aug1
        (hSendInv_mod j))
      (hMod j)
  obtain ⟨G, φ, hG, hlist⟩ := exists_unipotentCall_tuple hlen hUs
  exact ⟨G, φ, hG, fun j => hlist.symm ▸ hUs_mod j⟩

end UnipotentFactorization
end Cslib.Catalytic.NoncommPowering

end
