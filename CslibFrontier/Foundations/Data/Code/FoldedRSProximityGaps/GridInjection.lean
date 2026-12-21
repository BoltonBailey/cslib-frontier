/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Schwartz–Zippel and Point-Sampling Injection Counts on Product Grids

Division-free multivariate Schwartz–Zippel bounds on finite product grids `Fintype.piFinset A`,
its nonvanishing-filter corollary, and the sub-coordinate evaluation injection count for
low-degree polynomial subspaces over arbitrary fields.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.mvPolynomial_schwartz_zippel`: division-free Schwartz–Zippel
  bound on `Fintype.piFinset A` over any integral domain.
* `Cslib.Code.FoldedRSProximityGaps.card_filter_mvPolynomial_eval_ne_zero_ge`: real lower bound
  on the nonvanishing subset `{z ∈ H | eval z P ≠ 0}` for `H ⊆ Fintype.piFinset A`.
* `Cslib.Code.FoldedRSProximityGaps.point_sampling_injection_count`: lower bound on the number of
  `d`-tuples of folded sub-coordinates `(α, j)` whose joint evaluation is injective on a
  `d`-dimensional subspace `V ≤ degreeLT F P.k`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Polynomial MvPolynomial Finset

/-- Cardinality of a filtered Cartesian product equals the sum of fiber cardinalities. -/
private theorem card_filter_prod_eq_sum {α β : Type*}
    (s : Finset α) (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    ((s ×ˢ t).filter p).card = ∑ b ∈ t, (s.filter (fun a => p (a, b))).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_product_right s t (fun q => if p q then 1 else 0)

/-- Division-free Schwartz–Zippel bound on finite product grids `Fintype.piFinset A`. -/
theorem mvPolynomial_schwartz_zippel {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    {ℓ D qA : ℕ} (P : MvPolynomial (Fin ℓ) F) (hP : P ≠ 0) (hdeg : P.totalDegree ≤ D)
    (A : Fin ℓ → Finset F) (hq : ∀ i, qA ≤ (A i).card) :
    qA * ((Fintype.piFinset A).filter (fun z => MvPolynomial.eval z P = 0)).card ≤
      D * (Fintype.piFinset A).card :=
  Cslib.ForMathlib.MvPolynomial.mul_card_filter_eval_eq_zero_piFinset_le hP hdeg A hq

/-- Real lower bound on `{z ∈ H | eval z P ≠ 0}` derived from `mvPolynomial_schwartz_zippel`. -/
theorem card_filter_mvPolynomial_eval_ne_zero_ge {F : Type*} [CommRing F] [IsDomain F]
    [DecidableEq F] {ℓ D qA : ℕ} (P : MvPolynomial (Fin ℓ) F) (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ D) (A : Fin ℓ → Finset F) (hq : ∀ i, qA ≤ (A i).card)
    (H : Finset (Fin ℓ → F)) (hH : H ⊆ Fintype.piFinset A) :
    (qA * H.card : ℝ) - (D : ℝ) * (Fintype.piFinset A).card ≤
      (qA * (H.filter (fun z => MvPolynomial.eval z P ≠ 0)).card : ℝ) := by
  refine sub_le_iff_le_add.mpr ?_
  exact_mod_cast Cslib.ForMathlib.MvPolynomial.mul_card_le_mul_card_filter_eval_ne_zero_add
    hP hdeg A hq hH

/-- Sub-coordinate evaluation injection count for `d`-tuples over a `d`-dimensional subspace
`V ≤ Polynomial.degreeLT F P.k`. -/
theorem point_sampling_injection_count {F : Type*} [Field F] (P : FRSParams F)
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F P.k)
    {d : ℕ} (hd : Module.finrank F V = d) (_hdk : d ≤ P.k)
    (S : Finset P.D) (_hS : P.k - 1 ≤ P.s * S.card) :
    (P.s * S.card - (P.k - 1)) ^ d ≤
      open scoped Classical in
      (Finset.univ.filter (fun J : Fin d → S × Fin P.s =>
        ∀ v ∈ V, (∀ a, v.eval (P.γ ^ ((J a).snd : ℕ) * ((J a).fst : F)) = 0) → v = 0)).card := by
  classical
  have hdegLT := degreeLT_finiteDimensional F P.k
  have : FiniteDimensional F (Polynomial.degreeLT F P.k) := hdegLT.left
  have : FiniteDimensional F V := FiniteDimensional.of_injective (Submodule.inclusion hV)
    (Submodule.inclusion_injective hV)
  let Ω := S × Fin P.s
  have hΩ_card : Fintype.card Ω = P.s * S.card := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
  let pt : Ω → F := fun ω => P.γ ^ (ω.snd : ℕ) * (ω.fst.val : F)
  have hpt_inj : Function.Injective pt := by
    intro ω1 ω2 h
    have hinj := P.horb (a₁ := (ω1.fst.val, ω1.snd)) (a₂ := (ω2.fst.val, ω2.snd)) h
    have h1 : ω1.fst = ω2.fst := Subtype.ext (congr_arg (fun p : P.D × Fin P.s => p.fst) hinj)
    have h2 : ω1.snd = ω2.snd := congr_arg (fun p : P.D × Fin P.s => p.snd) hinj
    exact Prod.ext h1 h2
  let evalLin (ω : Ω) : V →ₗ[F] F :=
    { toFun := fun v : V => v.val.eval (pt ω)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp [Polynomial.smul_eq_C_mul] }
  let evalKer (ω : Ω) : Submodule F V := LinearMap.ker (evalLin ω)
  let jointKer {a : ℕ} (J : Fin a → Ω) : Submodule F V := ⨅ i : Fin a, evalKer (J i)
  suffices ∀ (a : ℕ), a ≤ d →
      (P.s * S.card - (P.k - 1)) ^ a ≤
        (Finset.univ.filter (fun J : Fin a → Ω => Module.finrank F (jointKer J) = d - a)).card by
    have hmain := this d le_rfl
    rw [Nat.sub_self] at hmain
    refine hmain.trans (Finset.card_le_card ?_)
    intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
    intro v hvV hv0
    have hbot : jointKer J = ⊥ := Submodule.finrank_eq_zero.mp hJ
    have hmem : (⟨v, hvV⟩ : V) ∈ jointKer J := by
      rw [Submodule.mem_iInf]
      intro a
      exact hv0 a
    rw [hbot, Submodule.mem_bot] at hmem
    exact congr_arg Subtype.val hmem
  intro a
  induction a with
  | zero =>
    intro _
    rw [pow_zero, Nat.sub_zero]
    have hmem : (Fin.elim0 : Fin 0 → Ω) ∈
        Finset.univ.filter (fun J : Fin 0 → Ω => Module.finrank F (jointKer J) = d) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have htop : jointKer (Fin.elim0 : Fin 0 → Ω) = ⊤ := iInf_of_empty _
      rw [htop, finrank_top, hd]
    exact Finset.card_pos.mpr ⟨Fin.elim0, hmem⟩
  | succ a ih =>
    intro ha
    let GoodA := Finset.univ.filter (fun J : Fin a → Ω => Module.finrank F (jointKer J) = d - a)
    let GoodA1 :=
      Finset.univ.filter (fun J : Fin (a + 1) → Ω => Module.finrank F (jointKer J) = d - (a + 1))
    have hext : ∀ J ∈ GoodA,
        P.s * S.card - (P.k - 1) ≤
          (Finset.univ.filter (fun ω : Ω =>
            Module.finrank F (jointKer (Fin.cons ω J)) = d - (a + 1))).card := by
      intro J hJ
      have hdimU : Module.finrank F (jointKer J) = d - a := (Finset.mem_filter.mp hJ).right
      have hpos : 0 < Module.finrank F (jointKer J) := by omega
      have hex_v : ∃ v : jointKer J, v ≠ 0 := by
        by_contra h
        push Not at h
        have hbot : (⊤ : Submodule F (jointKer J)) = ⊥ :=
          (Submodule.eq_bot_iff ⊤).mpr (fun x _ => h x)
        have h0 : Module.finrank F (jointKer J) = 0 := by
          rw [← finrank_top, hbot, finrank_bot]
        omega
      obtain ⟨vstar, hvstar_ne⟩ := hex_v
      have hv_ne0 : (vstar.val.val : F[X]) ≠ 0 := fun h0 => hvstar_ne (Subtype.ext (Subtype.ext h0))
      have hv_deg : vstar.val.val.natDegree ≤ P.k - 1 := by
        have hm := hV vstar.val.property
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hv_ne0] at hm
        have : vstar.val.val.natDegree < P.k := by exact_mod_cast hm
        omega
      let BadΩ := Finset.univ.filter (fun ω : Ω => vstar.val.val.eval (pt ω) = 0)
      have hBad_le : BadΩ.card ≤ P.k - 1 :=
        (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hv_ne0
          (Set.injOn_of_injective hpt_inj) fun _ hω => (Finset.mem_filter.mp hω).right).trans hv_deg
      have hGood_sub : Finset.univ \ BadΩ ⊆
          Finset.univ.filter (fun ω : Ω =>
            Module.finrank F (jointKer (Fin.cons ω J)) = d - (a + 1)) := by
        intro ω hω
        have hnotBad : vstar.val.val.eval (pt ω) ≠ 0 := by
          have h := (Finset.mem_sdiff.mp hω).right
          simpa [BadΩ] using h
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ ω, ?_⟩
        have hker_eq : evalKer ω ⊓ jointKer J = jointKer (Fin.cons ω J) := by
          apply le_antisymm
          · refine le_iInf fun i => ?_
            induction i using Fin.cases with
            | zero => exact inf_le_left
            | succ i' => exact inf_le_right.trans (iInf_le _ i')
          · refine le_inf (iInf_le _ 0) (le_iInf fun i' => iInf_le _ i'.succ)
        rw [← hker_eq]
        let W : Submodule F V := evalKer ω ⊓ jointKer J
        let L : Submodule F V := F ∙ vstar.val
        have hW_sup_L : W ⊔ L = jointKer J := by
          apply le_antisymm
          · exact sup_le inf_le_right
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr vstar.property))
          · intro x hx
            let lam : F := x.val.eval (pt ω) * (vstar.val.val.eval (pt ω))⁻¹
            have hxW : x - lam • vstar.val ∈ W := by
              refine ⟨?_, (jointKer J).sub_mem hx ((jointKer J).smul_mem lam vstar.property)⟩
              change (x.val - lam • vstar.val.val).eval (pt ω) = 0
              simp only [Polynomial.eval_sub, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
                Polynomial.eval_C, lam]
              field_simp [hnotBad]
              ring
            have hdecomp : x = (x - lam • vstar.val) + lam • vstar.val := by abel
            rw [hdecomp]
            exact Submodule.add_mem_sup hxW
              (Submodule.smul_mem L lam (Submodule.mem_span_singleton_self _))
        have hW_inf_L : W ⊓ L = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro x ⟨hxW, hxL⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
          have hev : (c • vstar.val).val.eval (pt ω) = 0 := hxW.left
          simp only [SetLike.val_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
            Polynomial.eval_C] at hev
          have hc0 : c = 0 := (mul_eq_zero.mp hev).resolve_right hnotBad
          simp [hc0]
        have hL_dim : Module.finrank F L = 1 :=
          finrank_span_singleton (fun h0 => hvstar_ne (Subtype.ext h0))
        have hrn := Submodule.finrank_sup_add_finrank_inf_eq W L
        rw [hW_sup_L, hW_inf_L, finrank_bot, add_zero, hdimU, hL_dim] at hrn
        change Module.finrank F W = d - (a + 1)
        omega
      have hsdiff_card : (Finset.univ \ BadΩ).card = P.s * S.card - BadΩ.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hΩ_card]
      calc P.s * S.card - (P.k - 1) ≤ P.s * S.card - BadΩ.card := Nat.sub_le_sub_left hBad_le _
        _ = (Finset.univ \ BadΩ).card := hsdiff_card.symm
        _ ≤ (Finset.univ.filter (fun ω : Ω =>
              Module.finrank F (jointKer (Fin.cons ω J)) = d - (a + 1))).card :=
            Finset.card_le_card hGood_sub
    let e := Fin.consEquiv (fun _ : Fin (a + 1) => Ω)
    have hcard_GoodA1 : GoodA1.card =
        ∑ J : Fin a → Ω,
          (Finset.univ.filter (fun ω : Ω =>
            Module.finrank F (jointKer (Fin.cons ω J)) = d - (a + 1))).card := by
      let Sprod := ((Finset.univ : Finset Ω) ×ˢ (Finset.univ : Finset (Fin a → Ω))).filter
        (fun p => Module.finrank F (jointKer (e p)) = d - (a + 1))
      have hGood_eq : GoodA1 = Sprod.map e.toEmbedding := by
        ext J
        simp only [GoodA1, Sprod, Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
          and_self, true_and, Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · intro hJ
          exact ⟨e.symm J, by rw [e.apply_symm_apply]; exact hJ, e.apply_symm_apply J⟩
        · rintro ⟨p, hp, rfl⟩
          exact hp
      rw [hGood_eq, Finset.card_map]
      exact card_filter_prod_eq_sum Finset.univ Finset.univ
        (fun p => Module.finrank F (jointKer (e p)) = d - (a + 1))
    calc (P.s * S.card - (P.k - 1)) ^ (a + 1)
        = (P.s * S.card - (P.k - 1)) ^ a * (P.s * S.card - (P.k - 1)) := pow_succ _ _
      _ ≤ GoodA.card * (P.s * S.card - (P.k - 1)) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = ∑ _J ∈ GoodA, (P.s * S.card - (P.k - 1)) := by simp
      _ ≤ ∑ J ∈ GoodA,
            (Finset.univ.filter (fun ω : Ω =>
              Module.finrank F (jointKer (Fin.cons ω J)) = d - (a + 1))).card :=
          Finset.sum_le_sum hext
      _ ≤ ∑ J : Fin a → Ω,
            (Finset.univ.filter (fun ω : Ω =>
              Module.finrank F (jointKer (Fin.cons ω J)) = d - (a + 1))).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = GoodA1.card := hcard_GoodA1.symm

end Cslib.Code.FoldedRSProximityGaps
