/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.FreeAlg
public import CslibFrontier.Computability.Catalytic.NoncommPowering.FreeAut
public import CslibFrontier.Computability.Catalytic.NoncommPowering.UnipotentFactorization
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Section 2: Substitution Factorization & Unipotent Telescoping (`Lemma 2.1`, `Thm 34.1`)

Umbrella module re-exporting `FreeAlg`, `FreeAut`, and `UnipotentFactorization`, and proving
`Theorem 34.1(1)–(3)` unconditionally over any commutative ring `K` (including every field `F` of
characteristic `p ≥ 0` and `ℤ`):
1. Prefix/suffix products `prefixAut` and `suffixInvAut` with `suffixInvAut_eq_id_of_le`.
2. `thm_34_1_single_call_identity` & `thm_34_1_linear_cancel`: exact single-call unipotent
   identity and linear cancellation `∑_r φ_r(τ_0) = 0`.
3. `thm_34_1_midpoint_identity` & `thm_34_1_unipotent_telescoping`: midpoint split and
   active-to-passive reduction `(♠_C)` modulo `𝔪^{k+1}`.
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section UnipotentTelescoping
variable {K : Type*} [CommRing K] {m : ℕ}

/-- Prefix product `U_0 ∘ ⋯ ∘ U_{q-1}` of a `C`-tuple of automorphisms. -/
@[expose] def prefixAut {C : ℕ} (U : Fin C → FreeAut K m) (q : ℕ) : FreeAut K m :=
  FreeAut.listProd ((List.ofFn U).take q)

/-- Inverse suffix product `U_{C-1}⁻¹ ∘ ⋯ ∘ U_q⁻¹` of a `C`-tuple of automorphisms. -/
@[expose] def suffixInvAut {C : ℕ} (U : Fin C → FreeAut K m) (q : ℕ) : FreeAut K m :=
  (FreeAut.listProd ((List.ofFn U).drop q)).symm

@[simp] lemma prefixAut_zero {C : ℕ} (U : Fin C → FreeAut K m) :
    prefixAut U 0 = FreeAut.id := rfl

@[simp] lemma suffixInvAut_eq_id_of_le {C : ℕ} (U : Fin C → FreeAut K m) {q : ℕ} (hq : C ≤ q) :
    suffixInvAut U q = FreeAut.id := by
  have hdrop : (List.ofFn U).drop q = [] := List.drop_eq_nil_of_le (by simp [hq])
  simp [suffixInvAut, hdrop]

private lemma prefixAut_full {C : ℕ} (U : Fin C → FreeAut K m) :
    prefixAut U C = FreeAut.listProd (List.ofFn U) := by
  simp [prefixAut, List.take_of_length_le]

private lemma prefixAut_eq_full_comp_suffixInv {C : ℕ} (U : Fin C → FreeAut K m) (q : ℕ) :
    prefixAut U q = (FreeAut.listProd (List.ofFn U)).comp (suffixInvAut U q) := by
  have happ : (prefixAut U q).comp (FreeAut.listProd ((List.ofFn U).drop q)) =
      FreeAut.listProd (List.ofFn U) := by
    rw [prefixAut, ← FreeAut.listProd_append, List.take_append_drop]
  calc prefixAut U q
      = ((prefixAut U q).comp (FreeAut.listProd ((List.ofFn U).drop q))).comp
          (suffixInvAut U q) := by
          simp [suffixInvAut, FreeAut.comp_assoc]
    _ = (FreeAut.listProd (List.ofFn U)).comp (suffixInvAut U q) := by rw [happ]

lemma prefixAut_succ {C : ℕ} (U : Fin C → FreeAut K m) (r : Fin C) :
    prefixAut U (r.val + 1) = (prefixAut U r.val).comp (U r) := by
  have hr : r.val < (List.ofFn U).length := by simp
  rw [prefixAut, ← List.take_append_getElem hr, FreeAut.listProd_append]
  simp [prefixAut]

lemma suffixInvAut_step {C : ℕ} (U : Fin C → FreeAut K m) (r : Fin C) :
    suffixInvAut U r.val = (suffixInvAut U (r.val + 1)).comp (U r).symm := by
  have hr : r.val < (List.ofFn U).length := by simp
  rw [suffixInvAut, List.drop_eq_getElem_cons hr, FreeAut.listProd_cons,
    FreeAut.symm_comp_distrib]
  simp [suffixInvAut]

private lemma listProd_unipotent_inAugPow {Us : List (FreeAut K m)}
    (hUs : ∀ U ∈ Us, ∀ j, InAugPow 1 (U.hom (genTau K j))) {q : ℕ} {P : FreeAlg K m}
    (hP : InAugPow q P) : InAugPow q ((FreeAut.listProd Us).hom P) := by
  induction Us generalizing P with
  | nil => exact hP
  | cons U rest ih =>
    exact algHom_preserves_inAugPow (by simpa [U.hom_X] using inAugPow_genX)
      (hUs U List.mem_cons_self)
      (ih (fun V hV => hUs V (List.mem_cons_of_mem _ hV)) hP)

private lemma prefixAut_preserves_inAugPow {C : ℕ} {G : Fin C → FreeAut K m}
    (hG : ∀ r, IsUnipotentAut (G r)) (φ : Fin C → (Fin (m + 1) → K))
    (n q : ℕ) {P : FreeAlg K m} (hP : InAugPow q P) :
    InAugPow q ((prefixAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) n).hom P) := by
  refine listProd_unipotent_inAugPow ?_ hP
  intro U hU
  rcases List.mem_ofFn.mp (List.mem_of_mem_take hU) with ⟨r, rfl⟩
  exact unipotentCall_inAugPow_one (hG r) (φ r)

private lemma suffixInvAut_preserves_inAugPow {C : ℕ} {G : Fin C → FreeAut K m}
    (hG : ∀ r, IsUnipotentAut (G r)) (φ : Fin C → (Fin (m + 1) → K))
    (n q : ℕ) {P : FreeAlg K m} (hP : InAugPow q P) :
    InAugPow q ((suffixInvAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) n).hom P) := by
  have hdrop : ∀ j, InAugPow 1
      ((FreeAut.listProd ((List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r))).drop n)).hom
        (genTau K j)) := fun j =>
    listProd_unipotent_inAugPow (fun U hU => by
      rcases List.mem_ofFn.mp (List.mem_of_mem_drop hU) with ⟨r, rfl⟩
      exact unipotentCall_inAugPow_one (hG r) (φ r)) (inAugPow_genTau j)
  exact algHom_preserves_inAugPow
    (by simpa [(FreeAut.listProd _).inv_X] using inAugPow_genX)
    (inv_inAugPow_one_of_hom hdrop) hP

/-- **`Theorem 34.1(1)` (Exact Single-Call Unipotent Identity):**
    `U_r(τ_0) = τ_0 + φ_r(τ_0) X + f̂_r - U_r(f̂_r)` where `f̂_r = G̃_r(τ_0) - τ_0 ∈ 𝔪_τ^2`. -/
theorem thm_34_1_single_call_identity {G : FreeAut K m} (φ : Fin (m + 1) → K) :
    let U := FreeAut.conj G (sigmaAut φ)
    let fhat := G.hom (genTau K 0) - genTau K 0
    U.hom (genTau K 0) = genTau K 0 + (φ 0) • genX K m + fhat - U.hom fhat := by
  intro U fhat
  have hGinv : G.inv (genTau K 0) = genTau K 0 - G.inv fhat := by
    have : G.hom (genTau K 0) = genTau K 0 + fhat := by simp [fhat]
    have h := congrArg G.inv this
    rw [G.inv_hom_apply, map_add] at h
    exact eq_sub_of_add_eq h.symm
  have hU : U.hom (genTau K 0) = G.hom ((sigmaAut φ).hom (G.inv (genTau K 0))) := rfl
  rw [hU, hGinv, map_sub, map_sub]
  have hsig : G.hom ((sigmaAut φ).hom (genTau K 0)) = genTau K 0 + (φ 0) • genX K m + fhat := by
    simp only [sigmaAut, mkEndo_genTau, map_add, map_smul, G.hom_X, fhat]
    abel
  rw [hsig]
  rfl

private lemma prefixAut_tau0_expansion {C : ℕ} (G : Fin C → FreeAut K m)
    (φ : Fin C → (Fin (m + 1) → K)) :
    ∀ (n : ℕ) (hn : n ≤ C),
      (prefixAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) n).hom (genTau K 0) =
        genTau K 0 +
        (∑ i : Fin n, φ ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ 0) • genX K m +
        ∑ i : Fin n,
          ((prefixAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) i.val).hom
            ((G ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).hom (genTau K 0) - genTau K 0) -
          (prefixAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) (i.val + 1)).hom
            ((G ⟨i.val, lt_of_lt_of_le i.isLt hn⟩).hom (genTau K 0) - genTau K 0)) := by
  set U : Fin C → FreeAut K m := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
  set fhat : Fin C → FreeAlg K m := fun r => (G r).hom (genTau K 0) - genTau K 0
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    let r : Fin C := ⟨n, hn⟩
    have hp_succ : prefixAut U (n + 1) = (prefixAut U n).comp (U r) := prefixAut_succ U r
    have hstep1 : (prefixAut U (n + 1)).hom (genTau K 0) =
        (prefixAut U n).hom ((U r).hom (genTau K 0)) := by rw [hp_succ]; rfl
    have hstep2 : (prefixAut U n).hom ((U r).hom (fhat r)) =
        (prefixAut U (n + 1)).hom (fhat r) := by rw [hp_succ]; rfl
    have hsingle : (U r).hom (genTau K 0) =
        genTau K 0 + (φ r 0) • genX K m + (fhat r - (U r).hom (fhat r)) := by
      have h := thm_34_1_single_call_identity (G := G r) (φ r)
      change (U r).hom (genTau K 0) =
        genTau K 0 + (φ r 0) • genX K m + fhat r - (U r).hom (fhat r) at h
      rw [h]
      abel
    rw [hstep1, hsingle, map_add, map_add, map_smul, (prefixAut U n).hom_X, map_sub,
      ih (Nat.le_of_succ_le hn), hstep2, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_smul]
    simp only [Fin.val_castSucc, Fin.val_last, fhat, r]
    abel

/-- **`Theorem 34.1(1)` (Linear Cancellation `∑_{r=0}^{C-1} φ_r(τ_0) = 0` for `k ≥ 2`):** -/
theorem thm_34_1_linear_cancel {C k : ℕ} (hk : 2 ≤ k)
    (G : Fin C → FreeAut K m) (hG : ∀ r, IsUnipotentAut (G r))
    (φ : Fin C → (Fin (m + 1) → K))
    (hMod0 : ModAugEq (k + 1)
      ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom (genTau K 0))
      (genTau K 0 + (genX K m) ^ k)) :
    ∑ r : Fin C, φ r 0 = 0 := by
  let U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
  let fhat := fun r => (G r).hom (genTau K 0) - genTau K 0
  have hexp := prefixAut_tau0_expansion G φ C le_rfl
  rw [prefixAut_full] at hexp
  have hrem2 : InAugPow 2 (∑ r : Fin C, ((prefixAut U r.val).hom (fhat r) -
      (prefixAut U (r.val + 1)).hom (fhat r))) :=
    inAugPow_sum _ fun r _ => inAugPow_sub
      (prefixAut_preserves_inAugPow hG φ r.val 2 ((hG r).2 0))
      (prefixAut_preserves_inAugPow hG φ (r.val + 1) 2 ((hG r).2 0))
  have hdiff0 : ((FreeAut.listProd (List.ofFn U)).hom (genTau K 0) -
      (genTau K 0 + (genX K m) ^ k)).coeff (FreeMonoid.of none) = 0 :=
    hMod0 (FreeMonoid.of none) (by simp [wordLen_of]; omega)
  rw [hexp] at hdiff0
  simp only [MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add, sub_apply,
    add_apply, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hdiff0
  rw [coeff_genTau_of_none, hrem2 (FreeMonoid.of none) (by simp [wordLen_of]),
    pow_genX_inAugPow k (FreeMonoid.of none) (by simp [wordLen_of]; omega),
    coeff_genX_of_none, mul_one, zero_add, add_zero, add_zero, sub_zero] at hdiff0
  exact hdiff0

private lemma suffixInvAut_tau0_decomp {C : ℕ} (G : Fin C → FreeAut K m)
    (hG : ∀ r, IsUnipotentAut (G r))
    (φ : Fin C → (Fin (m + 1) → K)) (q : ℕ) :
    ∃ (α : K) (u : FreeAlg K m),
      InAugPow 2 u ∧
      (suffixInvAut (fun r => FreeAut.conj (G r) (sigmaAut (φ r))) q).hom (genTau K 0) =
        genTau K 0 + α • genX K m + u := by
  set U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
  obtain ⟨d, hd⟩ : ∃ d, C - q = d := ⟨C - q, rfl⟩
  induction d generalizing q with
  | zero =>
    refine ⟨0, 0, inAugPow_zero_elem 2, ?_⟩
    rw [suffixInvAut_eq_id_of_le U (by omega)]
    simp
  | succ d ih =>
    have hlt : q < C := by omega
    let r : Fin C := ⟨q, hlt⟩
    let Uinv := FreeAut.conj (G r) (sigmaAut (-φ r))
    let fhat := (G r).hom (genTau K 0) - genTau K 0
    have h1 : InAugPow 2 (fhat - Uinv.hom fhat) :=
      inAugPow_sub ((hG r).2 0) (algHom_preserves_inAugPow (by simpa using inAugPow_genX)
        (unipotentCall_inAugPow_one (hG r) (-φ r)) ((hG r).2 0))
    obtain ⟨α', u', hu', heq'⟩ := ih (q + 1) (by omega)
    refine ⟨α' - φ r 0, (suffixInvAut U (q + 1)).hom (fhat - Uinv.hom fhat) + u',
      inAugPow_add (suffixInvAut_preserves_inAugPow hG φ (q + 1) 2 h1) hu', ?_⟩
    rw [show q = r.val from rfl, suffixInvAut_step U r]
    change (suffixInvAut U (r.val + 1)).hom ((U r).symm.hom (genTau K 0)) = _
    rw [unipotentCall_symm]
    change (suffixInvAut U (r.val + 1)).hom (Uinv.hom (genTau K 0)) = _
    rw [thm_34_1_single_call_identity (G := G r) (-φ r), Pi.neg_apply]
    have hadd_sub : genTau K 0 + (-φ r 0) • genX K m + fhat - Uinv.hom fhat =
        genTau K 0 + (-φ r 0) • genX K m + (fhat - Uinv.hom fhat) := by abel
    dsimp only [Uinv, fhat, r] at hadd_sub ⊢
    rw [hadd_sub, map_add, map_add, map_smul, (suffixInvAut U (q + 1)).hom_X, heq',
      sub_smul, neg_smul]
    abel

/-- **`Theorem 34.1(2)` (Normalized Midpoint Identity):**
    `(U_0 ∘ ⋯ ∘ U_{q-1})(τ_0) - (U_{C-1}⁻¹ ∘ ⋯ ∘ U_q⁻¹)(τ_0) ≡ X^k (mod 𝔪^{k+1})`. -/
theorem thm_34_1_midpoint_identity {C k : ℕ} (hk : 2 ≤ k)
    (G : Fin C → FreeAut K m) (hG : ∀ r, IsUnipotentAut (G r))
    (φ : Fin C → (Fin (m + 1) → K))
    (hMod : ∀ j : Fin (m + 1), ModAugEq (k + 1)
      ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom (genTau K j))
      ((outAut k).hom (genTau K j)))
    (q : ℕ) :
    let U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
    ModAugEq (k + 1)
      ((prefixAut U q).hom (genTau K 0) - (suffixInvAut U q).hom (genTau K 0))
      ((genX K m) ^ k) := by
  intro U
  let W := FreeAut.listProd (List.ofFn U)
  obtain ⟨α, u, hu2, hy⟩ := suffixInvAut_tau0_decomp G hG φ q
  rw [prefixAut_eq_full_comp_suffixInv U q]
  change ModAugEq (k + 1) (W.hom ((suffixInvAut U q).hom (genTau K 0)) -
    (suffixInvAut U q).hom (genTau K 0)) ((genX K m) ^ k)
  have hW_out : ModAugEq (k + 1)
      (W.hom ((suffixInvAut U q).hom (genTau K 0)))
      ((outAut k).hom ((suffixInvAut U q).hom (genTau K 0))) :=
    algHom_modAugEq_of_gen (by simpa using modAugEq_refl (k + 1) (genX K m)) hMod _
  refine modAugEq_trans (modAugEq_sub hW_out (modAugEq_refl _ _)) ?_
  rw [hy, map_add, map_add, map_smul, (outAut k).hom_X, outAut_hom_genTau_zero]
  have hgoal : (genTau K 0 + (genX K m) ^ k + α • genX K m + (outAut k).hom u) -
      (genTau K 0 + α • genX K m + u) - (genX K m) ^ k = (outAut k).hom u - u := by abel
  unfold ModAugEq
  rw [hgoal]
  exact outAut_modAugEq_self hk hu2

private lemma fin_succ_telescoping {M : Type*} [AddCommGroup M] (c : ℕ) (a b : Fin (c + 1) → M) :
    ∑ r : Fin (c + 1), (a r - b r) =
      (a ⟨0, Nat.succ_pos c⟩ - b ⟨c, Nat.lt_succ_self c⟩) +
      ∑ e : Fin c,
        (a ⟨e.val + 1, Nat.succ_lt_succ e.isLt⟩ - b ⟨e.val, Nat.lt_succ_of_lt e.isLt⟩) := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin c, a i.succ) = ∑ e : Fin c, a ⟨e.val + 1, Nat.succ_lt_succ e.isLt⟩ := rfl
  have h2 : (∑ i : Fin c, b i.castSucc) = ∑ e : Fin c, b ⟨e.val, Nat.lt_succ_of_lt e.isLt⟩ := rfl
  rw [h1, h2]
  change (a ⟨0, Nat.succ_pos c⟩ + _) - (_ + b ⟨c, Nat.lt_succ_self c⟩) = _
  abel

private lemma fin_telescoping_sum {C : ℕ} (hC : 0 < C) {M : Type*} [AddCommGroup M]
    (a b : Fin C → M) :
    ∑ r : Fin C, (a r - b r) =
      (a ⟨0, hC⟩ - b ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩) +
      ∑ e : Fin (C - 1), (a ⟨e.val + 1, by omega⟩ - b ⟨e.val, by omega⟩) := by
  obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, (Nat.sub_add_cancel hC).symm⟩
  exact fin_succ_telescoping c a b

/-- **`Theorem 34.1(3)` (Universal Active-to-Passive Unipotent Telescoping `(♠_C)`):**
    For `C ≥ 1`, `k ≥ 2`, and split index `q ≤ C - 1`, setting `h_0 := f̂_0 - f̂_{C-1} ∈ 𝔪_τ^2`
    and `h_e := f̂_{e+1} - f̂_e ∈ 𝔪_τ^2` (`e : Fin (C - 1)`), we have:
    `h_0 + ∑_{e < q} (U_0 ∘ ⋯ ∘ U_e)(h_e) + ∑_{e ≥ q} (U_{C-1}⁻¹ ∘ ⋯ ∘ U_{e+1}⁻¹)(h_e)`
    `≡ X^k (mod 𝔪^{k+1})`. -/
theorem thm_34_1_unipotent_telescoping {C k : ℕ} (hC : 0 < C) (hk : 2 ≤ k)
    (G : Fin C → FreeAut K m) (hG : ∀ r, IsUnipotentAut (G r))
    (φ : Fin C → (Fin (m + 1) → K))
    (hMod : ∀ j : Fin (m + 1), ModAugEq (k + 1)
      ((FreeAut.listProd (List.ofFn fun r => FreeAut.conj (G r) (sigmaAut (φ r)))).hom (genTau K j))
      ((outAut k).hom (genTau K j)))
    (q : ℕ) :
    let U := fun r => FreeAut.conj (G r) (sigmaAut (φ r))
    let fhat := fun r => (G r).hom (genTau K 0) - genTau K 0
    let h0 := fhat ⟨0, hC⟩ - fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩
    let he : Fin (C - 1) → FreeAlg K m :=
      fun e => fhat ⟨e.val + 1, by omega⟩ - fhat ⟨e.val, by omega⟩
    IsPureTau h0 ∧ InAugPow 2 h0 ∧
    (∀ e : Fin (C - 1), IsPureTau (he e) ∧ InAugPow 2 (he e)) ∧
    ModAugEq (k + 1)
      (h0 + ∑ e : Fin (C - 1),
        if e.val < q then (prefixAut U (e.val + 1)).hom (he e)
        else (suffixInvAut U (e.val + 1)).hom (he e))
      ((genX K m) ^ k) := by
  intro U fhat h0 he
  have hfPure : ∀ r : Fin C, IsPureTau (fhat r) := fun r =>
    isPureTau_sub ((hG r).1.1 0) (isPureTau_genTau 0)
  have hfAug2 : ∀ r : Fin C, InAugPow 2 (fhat r) := fun r => (hG r).2 0
  refine ⟨isPureTau_sub (hfPure _) (hfPure _), inAugPow_sub (hfAug2 _) (hfAug2 _),
    fun e => ⟨isPureTau_sub (hfPure _) (hfPure _), inAugPow_sub (hfAug2 _) (hfAug2 _)⟩, ?_⟩
  let W := FreeAut.listProd (List.ofFn U)
  have hW_id_on_aug2 : ∀ {z : FreeAlg K m}, InAugPow 2 z → ModAugEq (k + 1) (W.hom z) z := fun hz =>
    modAugEq_trans
      (algHom_modAugEq_of_gen (by simpa using modAugEq_refl (k + 1) (genX K m)) hMod _)
      (outAut_modAugEq_self hk hz)
  have hW0 := hMod 0
  rw [outAut_hom_genTau_zero] at hW0
  have hlin0 : ∑ r : Fin C, φ r 0 = 0 := thm_34_1_linear_cancel hk G hG φ hW0
  have hexp := prefixAut_tau0_expansion G φ C le_rfl
  rw [prefixAut_full] at hexp
  change W.hom (genTau K 0) = genTau K 0 + (∑ r : Fin C, φ r 0) • genX K m +
    ∑ r : Fin C, ((prefixAut U r.val).hom (fhat r) - (prefixAut U (r.val + 1)).hom (fhat r)) at hexp
  rw [hlin0, zero_smul, add_zero,
    fin_telescoping_sum hC (fun r => (prefixAut U r.val).hom (fhat r))
      (fun r => (prefixAut U (r.val + 1)).hom (fhat r))] at hexp
  simp only [prefixAut_zero, FreeAut.id_hom_apply, Nat.sub_add_cancel hC, prefixAut_full,
    ← map_sub] at hexp
  change W.hom (genTau K 0) = genTau K 0 +
    ((fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩)) +
      ∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e)) at hexp
  rw [hexp] at hW0
  have hcancel_tau : ModAugEq (k + 1)
      ((fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩)) +
        ∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e))
      ((genX K m) ^ k) := by
    unfold ModAugEq at hW0 ⊢
    have heq : (fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩) +
        ∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e)) - (genX K m) ^ k =
        (genTau K 0 + (fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩) +
        ∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e))) -
        (genTau K 0 + (genX K m) ^ k) := by abel
    rwa [heq]
  have hh0_mod : ModAugEq (k + 1) h0
      (fhat ⟨0, hC⟩ - W.hom (fhat ⟨C - 1, Nat.sub_lt hC Nat.one_pos⟩)) :=
    modAugEq_sub (modAugEq_refl _ _) (modAugEq_symm (hW_id_on_aug2 (hfAug2 _)))
  have hsum_mod : ModAugEq (k + 1)
      (∑ e : Fin (C - 1), if e.val < q then (prefixAut U (e.val + 1)).hom (he e)
        else (suffixInvAut U (e.val + 1)).hom (he e))
      (∑ e : Fin (C - 1), (prefixAut U (e.val + 1)).hom (he e)) := by
    unfold ModAugEq
    rw [← Finset.sum_sub_distrib]
    refine inAugPow_sum _ fun e _ => ?_
    split_ifs
    · simpa using inAugPow_zero_elem (k + 1)
    · rw [prefixAut_eq_full_comp_suffixInv U (e.val + 1)]
      exact modAugEq_symm (hW_id_on_aug2 (suffixInvAut_preserves_inAugPow hG φ (e.val + 1) 2
        (inAugPow_sub (hfAug2 _) (hfAug2 _))))
  exact modAugEq_trans (modAugEq_add hh0_mod hsum_mod) hcancel_tau

end UnipotentTelescoping
end Cslib.Catalytic.NoncommPowering

end
