/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel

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
  refine sub_le_iff_le_add.2 ?_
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
  have := (degreeLT_finiteDimensional F P.k).1
  let Ω := S × Fin P.s
  let pt (ω : Ω) : F := P.γ ^ (ω.2 : ℕ) * (ω.1.val : F)
  have hpt_inj : Function.Injective pt := fun ω1 ω2 h =>
    let hinj := P.horb (a₁ := (ω1.1.val, ω1.2)) (a₂ := (ω2.1.val, ω2.2)) h
    Prod.ext (Subtype.ext (congrArg (fun p : P.D × Fin P.s => p.1) hinj))
      (congrArg (fun p : P.D × Fin P.s => p.2) hinj)
  let evalKer (ω : Ω) : Submodule F F[X] := LinearMap.ker (Polynomial.leval (pt ω))
  let jointKer {a : ℕ} (J : Fin a → Ω) : Submodule F F[X] := V ⊓ ⨅ i : Fin a, evalKer (J i)
  suffices ∀ a ≤ d, (P.s * S.card - (P.k - 1)) ^ a ≤
      (univ.filter fun J : Fin a → Ω => Module.finrank F (jointKer J) = d - a).card by
    refine (Nat.sub_self d ▸ this d le_rfl).trans (card_le_card fun J hJ => mem_filter.2
      ⟨mem_univ _, fun v hvV hv0 => by
        have : FiniteDimensional F (jointKer J) :=
          FiniteDimensional.of_injective (Submodule.inclusion (inf_le_left.trans hV))
            (Submodule.inclusion_injective _)
        exact (Submodule.mem_bot F).1 <|
          (Submodule.finrank_eq_zero.1 (mem_filter.1 hJ).2) ▸ ⟨hvV, (Submodule.mem_iInf _).2 hv0⟩⟩)
  intro a
  induction a with
  | zero =>
    exact fun _ => card_pos.2 ⟨Fin.elim0, mem_filter.2 ⟨mem_univ _, by
      rw [show jointKer Fin.elim0 = V by simp [jointKer], hd, Nat.sub_zero]⟩⟩
  | succ a ih =>
    intro ha
    let Good (m : ℕ) := univ.filter fun J : Fin m → Ω => Module.finrank F (jointKer J) = d - m
    have hext (J : Fin a → Ω) (hJ : J ∈ Good a) :
        P.s * S.card - (P.k - 1) ≤ (univ.filter fun ω : Ω =>
          Module.finrank F (jointKer (Fin.cons ω J)) = d - (a + 1)).card := by
      have hdimU : Module.finrank F (jointKer J) = d - a := (mem_filter.1 hJ).2
      have : FiniteDimensional F (jointKer J) := FiniteDimensional.of_finrank_pos (by omega)
      obtain ⟨vstar, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := jointKer J)
        fun h => Nat.sub_ne_zero_of_lt ha (by rw [← hdimU, h, finrank_bot])
      let BadΩ := univ.filter fun ω : Ω => vstar.eval (pt ω) = 0
      have hBad_le : BadΩ.card ≤ P.k - 1 :=
        (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hv_ne (Set.injOn_of_injective hpt_inj)
          fun _ hω => (mem_filter.1 hω).2).trans
          (Polynomial.natDegree_le_pred_of_degree_lt (Polynomial.mem_degreeLT.1 (hV hv_mem.1)))
      refine (Nat.sub_le_sub_left hBad_le _).trans <| (show P.s * S.card - BadΩ.card =
          (univ \ BadΩ).card by simp [Ω, card_sdiff, mul_comm]).trans_le <|
        card_le_card fun ω hω => mem_filter.2 ⟨mem_univ _, by
          have hnotBad : vstar.eval (pt ω) ≠ 0 := by simpa [BadΩ] using (mem_sdiff.1 hω).2
          let φ : jointKer J →ₗ[F] F := (Polynomial.leval (pt ω)).comp (jointKer J).subtype
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [show LinearMap.range φ = ⊤ from Submodule.eq_top_iff'.2 fun c =>
              ⟨(c * (vstar.eval (pt ω))⁻¹) • ⟨vstar, hv_mem⟩, by
                simp [φ, mul_assoc, inv_mul_cancel₀ hnotBad]⟩,
            finrank_top, Module.finrank_self, ← Submodule.finrank_map_subtype_eq (jointKer J),
            show (LinearMap.ker φ).map (jointKer J).subtype = jointKer (Fin.cons ω J) from
              Submodule.ext fun x => ⟨fun ⟨y, hy0, hy⟩ => hy ▸ ⟨y.property.1,
                (Submodule.mem_iInf _).2 fun i => i.cases hy0 fun i' =>
                  (Submodule.mem_iInf _).1 y.property.2 i'⟩,
                fun ⟨hxV, hxi⟩ => ⟨⟨x, hxV, (Submodule.mem_iInf _).2 fun i' =>
                  (Submodule.mem_iInf _).1 hxi i'.succ⟩, (Submodule.mem_iInf _).1 hxi 0, rfl⟩⟩,
            hdimU] at hrn
          omega⟩
    have hcard_Good : (Good (a + 1)).card = ∑ J : Fin a → Ω, (univ.filter fun ω : Ω =>
        Module.finrank F (jointKer (Fin.cons ω J)) = d - (a + 1)).card := by
      simp_rw [Good, card_filter]
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (a + 1) => Ω), Fintype.sum_prod_type_right]
      rfl
    exact (pow_succ ..).trans_le <| (Nat.mul_le_mul_right _ (ih (by omega))).trans <|
      (by simp : (Good a).card * _ = ∑ _ ∈ Good a, _).trans_le <|
        (sum_le_sum hext).trans (hcard_Good ▸ sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)

end Cslib.Code.FoldedRSProximityGaps
