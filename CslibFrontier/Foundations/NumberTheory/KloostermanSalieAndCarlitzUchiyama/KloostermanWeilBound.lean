/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.KloostermanMomentsAndSalie

import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.CarlitzFrobenius
import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.StepanovKloosterman

/-!
# Weil's (1948) Kloosterman Bound via Carlitz–Frobenius Eigenvalues

This module proves Weil's (1948) sharp `2 √|F|` bound for Kloosterman sums over every finite field
`F` (including characteristic `2`), by combining:

* Carlitz's (1969) `L`-function recurrence over `GaloisField p r` (`CarlitzFrobenius`),
* exact vanishing of the degree-`n` monic polynomial sums `M_seq n` for all `n ≥ 3`,
* the coarse Stepanov extension-tower bound (`StepanovKloosterman`), and
* finite geometric-sum pole-blowup amplification (`PoleBlowupAndNewton`).

## Main results

* `Cslib.NumberTheory.exists_kloosterman_frobenius_roots`: for every `a ≠ 0`, exhibits complex
  Frobenius eigenvalues `α, β` satisfying the Vieta equations
  `α + β = -K(1, a; traceAddChar p F)` and `α * β = |F|` together with the extension-field
  power-sum identity
  `K(1, algebraMap F E a; traceAddChar p E) = -(α ^ Module.finrank F E + β ^ Module.finrank F E)`
  for every finite field extension `E / F` ([Carlitz1969], §5, (5.2) and (5.5), p. 187), and
  additionally satisfying Weil's root-norm equalities `‖α‖ = ‖β‖ = √|F|`.
* `Cslib.NumberTheory.norm_kloostermanSum_le_two_mul_sqrt`: Weil's sharp bound
  `‖kloostermanSum ψ a b‖ ≤ 2 * √|F|` and `(kloostermanSum ψ a b).re ^ 2 ≤ 4 * |F|` for every
  nontrivial `ψ : AddChar F ℂ` and `(a, b) ≠ (0, 0)`.

## References

* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
* [L. Carlitz, *Kloosterman sums and finite field extensions*][Carlitz1969], Acta Arith. 16
  (1969), 179–194 (§5, (5.2) and (5.5), p. 187).
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

universe u

section KloostermanWeil

private theorem kloostermanSum_trace_algEquiv {p : ℕ} [Fact p.Prime]
    {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [DecidableEq F₁] [Algebra (ZMod p) F₁]
    [Field F₂] [Fintype F₂] [DecidableEq F₂] [Algebra (ZMod p) F₂]
    (e : F₁ ≃ₐ[ZMod p] F₂) (a : F₁) :
    kloostermanSum (traceAddChar p F₁) 1 a =
      kloostermanSum (traceAddChar p F₂) 1 (e a) := by
  dsimp only [kloostermanSum, traceAddChar]
  refine Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv) _ _ fun x => ?_
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
  congr 1
  rw [trace_algEquiv p e]
  congr 1
  rw [one_mul, one_mul, map_add, map_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
    map_inv₀]
  rfl

private theorem kloosterman_carlitz_monicDegSum_eq {p : ℕ} [Fact p.Prime]
    {F₀ : Type*} [Field F₀] [Fintype F₀] [DecidableEq F₀] [Algebra (ZMod p) F₀]
    (a₀ : F₀) (Φ : F₀[X] → ℂ)
    (hΦ_spec : ∀ g : F₀[X], g.Monic →
      (false = false ∧ g.coeff 0 = 0 → Φ g = 0) ∧
      ((false = true ∨ g.coeff 0 ≠ 0) →
        ∃ s_F : F₀,
          algebraMap F₀ (AlgebraicClosure F₀) s_F =
            ((g.map (algebraMap F₀ (AlgebraicClosure F₀))).roots.map
              (fun z => z + algebraMap F₀ (AlgebraicClosure F₀) a₀ * z⁻¹)).sum ∧
          Φ g = traceAddChar p F₀ s_F))
    {k : ℕ} (hk : 1 ≤ k) :
    monicDegSum Φ k = ∑ c : Fin k → F₀,
      if c ⟨0, hk⟩ = 0 then (0 : ℂ) else traceAddChar p F₀
        (-(monicOfTuple k c).coeff (k - 1) -
          a₀ * (monicOfTuple k c).coeff 1 * (c ⟨0, hk⟩)⁻¹) := by
  classical
  let ι₀ := algebraMap F₀ (AlgebraicClosure F₀)
  simp only [monicDegSum, monicDegFinset, sum_map, monicOfTupleEmb, Function.Embedding.coeFn_mk]
  refine sum_congr rfl fun c _ => ?_
  let g := monicOfTuple k c
  have hg_mon : g.Monic := monicOfTuple_monic k c
  have hc0_eq : g.coeff 0 = c ⟨0, hk⟩ := monicOfTuple_coeff_lt c hk
  split_ifs with hc0
  · exact (hΦ_spec g hg_mon).1 ⟨rfl, hc0_eq.trans hc0⟩
  · obtain ⟨s_F, hs_F, hΦ_g⟩ := (hΦ_spec g hg_mon).2 (Or.inr (hc0_eq.symm ▸ hc0))
    rw [hΦ_g, ← hc0_eq]
    congr 1
    apply ι₀.injective
    let Rg := (g.map ι₀).roots
    have hRg_card : Rg.card = k := by
      rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective ι₀.injective,
        monicOfTuple_natDegree]
    have hprod : (Rg.map fun z => X - C z).prod = g.map ι₀ :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hg_mon.map ι₀)
        IsAlgClosed.card_roots_eq_natDegree
    obtain ⟨hsum1, hsum_inv⟩ := multiset_prod_roots_sum_and_inv_sum Rg (hRg_card ▸ hk)
    rw [hprod, hRg_card, coeff_map] at hsum1
    rw [hprod, coeff_map, coeff_map] at hsum_inv
    have hRg_nz : ∀ z ∈ Rg, z ≠ 0 := fun z hz h0 => hc0 <| hc0_eq.symm.trans <| ι₀.injective <| by
      simpa only [IsRoot.def, h0, ← coeff_zero_eq_eval_zero, coeff_map, map_zero] using
        isRoot_of_mem_roots hz
    rw [hs_F]
    simp only [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.map_id']
    rw [← hsum_inv hRg_nz]
    simp only [ι₀.map_sub, ι₀.map_neg, ι₀.map_mul, map_inv₀]
    linear_combination hsum1

private theorem kloostermanSum_of_carlitz_S_seq {p r m : ℕ} [Fact p.Prime]
    {a₀ : GaloisField p r} {S_seq : ℕ → ℂ} {α_vec : Fin 2 → ℂ}
    (hS_ext : ∀ (m : ℕ), 1 ≤ m →
      ∀ [Fintype (GaloisField p (r * m))] [DecidableEq (GaloisField p (r * m))]
        (θ_m : GaloisField p (r * m) → GaloisField p (r * m)),
        (∀ x : GaloisField p (r * m), false = true ∨ x ≠ 0 →
          galoisFieldLift p r m (θ_m x) = galoisFieldLift p r m x +
            algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r)) a₀ *
              (galoisFieldLift p r m x)⁻¹) →
        S_seq m = ∑ x : GaloisField p (r * m),
          if false = false ∧ x = 0 then (0 : ℂ) else traceAddChar p (GaloisField p (r * m)) (θ_m x))
    (hpower_sum : ∀ m : ℕ, 1 ≤ m → S_seq m = -∑ i : Fin 2, α_vec i ^ m)
    (hm : 1 ≤ m) [Fintype (GaloisField p (r * m))] [DecidableEq (GaloisField p (r * m))]
    (a_m : GaloisField p (r * m))
    (ha_m : galoisFieldLift p r m a_m =
      algebraMap (GaloisField p r) (AlgebraicClosure (GaloisField p r)) a₀) :
    kloostermanSum (traceAddChar p (GaloisField p (r * m))) 1 a_m =
      -(α_vec 0 ^ m + α_vec 1 ^ m) := by
  rw [show α_vec 0 ^ m + α_vec 1 ^ m = ∑ i : Fin 2, α_vec i ^ m from
      (Fin.sum_univ_two fun i => α_vec i ^ m).symm, ← hpower_sum m hm,
    hS_ext m hm (fun x => x + a_m * x⁻¹) fun x _ => by
      simp only [map_add, map_mul, map_inv₀, ha_m]]
  simpa only [true_and] using (kloostermanSum_one_eq_sum_ite (traceAddChar p _) a_m).symm

private theorem kloostermanSum_ext_eq_galoisField_lift {p : ℕ} [Fact p.Prime]
    {F E : Type u} [Field F] [Fintype F] [Algebra (ZMod p) F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E] [Algebra F E]
    [IsScalarTower (ZMod p) F E]
    (hcard_F : Fintype.card F = p ^ Module.finrank (ZMod p) F)
    (e₀ : F ≃ₐ[ZMod p] GaloisField p (Module.finrank (ZMod p) F))
    {a : F} {a_m : GaloisField p (Module.finrank (ZMod p) F * Module.finrank F E)}
    [Fintype (GaloisField p (Module.finrank (ZMod p) F * Module.finrank F E))]
    [DecidableEq (GaloisField p (Module.finrank (ZMod p) F * Module.finrank F E))]
    (ha_m : galoisFieldLift p (Module.finrank (ZMod p) F) (Module.finrank F E) a_m =
      algebraMap (GaloisField p (Module.finrank (ZMod p) F))
        (AlgebraicClosure (GaloisField p (Module.finrank (ZMod p) F))) (e₀ a)) :
    kloostermanSum (traceAddChar p E) 1 (algebraMap F E a) =
      kloostermanSum (traceAddChar p _) 1 a_m := by
  let d := Module.finrank (ZMod p) F * Module.finrank F E
  let F₀ := GaloisField p (Module.finrank (ZMod p) F)
  let e₁ := GaloisField.algEquivGaloisFieldOfFintype p d
    (by rw [Module.card_eq_pow_finrank (K := F) (V := E), hcard_F, ← pow_mul])
  have hmin : minpoly (ZMod p) a_m = minpoly (ZMod p) (e₁ (algebraMap F E a)) := by
    rw [minpoly.algEquiv_eq, minpoly.algebraMap_eq (algebraMap F E).injective,
      ← minpoly.algEquiv_eq e₀,
      ← minpoly.algebraMap_eq (algebraMap F₀ (AlgebraicClosure F₀)).injective, ← ha_m,
      minpoly.algHom_eq (galoisFieldLift p _ _) (galoisFieldLift p _ _).injective]
  have : Normal (ZMod p) (GaloisField p d) := by
    change Normal (ZMod p) (X ^ p ^ d - X : (ZMod p)[X]).SplittingField
    exact Normal.of_isSplittingField (X ^ p ^ d - X : (ZMod p)[X])
  obtain ⟨ψ, (hψ : ψ _ = a_m)⟩ := (Normal.minpoly_eq_iff_mem_orbit (GaloisField p d)).mp hmin
  rw [kloostermanSum_trace_algEquiv (e₁.trans ψ) (algebraMap F E a), AlgEquiv.trans_apply, hψ]

variable (F : Type u) [Field F] [Fintype F] [DecidableEq F]

/-- Frobenius eigenvalue factorization of Kloosterman sums over finite field extensions:
for every `a ≠ 0`, there exist `α, β : ℂ` satisfying the Vieta equations
`α + β = -K(1, a; traceAddChar p F)` and `α * β = |F|` together with the degree-`n`
extension-field power-sum formula
`K(1, algebraMap F E a; traceAddChar p E) = -(α ^ Module.finrank F E + β ^ Module.finrank F E)`
for every finite field extension `E / F` ([Carlitz1969], §5, (5.2) and (5.5), p. 187), and
additionally satisfying Weil's root-norm equalities `‖α‖ = ‖β‖ = √|F|` (Weil 1948, deduced here
from the Stepanov extension-tower bound and pole blowup rather than from Carlitz's power-sum
recurrence alone). -/
theorem exists_kloosterman_frobenius_roots {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {a : F} (ha : a ≠ 0) :
    ∃ α β : ℂ, α + β = -kloostermanSum (traceAddChar p F) 1 a ∧
      α * β = (Fintype.card F : ℂ) ∧
      ‖α‖ = Real.sqrt (Fintype.card F) ∧ ‖β‖ = Real.sqrt (Fintype.card F) ∧
      ∀ (E : Type u) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
        [Algebra F E] [IsScalarTower (ZMod p) F E],
        kloostermanSum (traceAddChar p E) 1 (algebraMap F E a) =
          -(α ^ Module.finrank F E + β ^ Module.finrank F E) := by
  classical
  obtain ⟨hcard_F, hr_pos⟩ := card_eq_pow_finrank_and_pos p F
  let F₀ := GaloisField p (Module.finrank (ZMod p) F)
  let _ : Fintype F₀ := Fintype.ofFinite F₀
  let e₀ := GaloisField.algEquivGaloisFieldOfFintype p (Module.finrank (ZMod p) F) hcard_F
  rw [kloostermanSum_trace_algEquiv e₀ a, Fintype.card_congr e₀.toEquiv]
  set a₀ : F₀ := e₀ a
  have ha₀ : a₀ ≠ 0 := (map_ne_zero_iff e₀ e₀.injective).mpr ha
  let ι₀ := algebraMap F₀ (AlgebraicClosure F₀)
  have : ExpChar (AlgebraicClosure F₀) p := expChar_algebraicClosure_galoisField p _
  obtain ⟨Φ, S_seq, hΦ_one, hΦ_spec, _, hS_ext, hS_rec⟩ :=
    carlitz_frobenius_recurrence hr_pos false (fun z => z + ι₀ a₀ * z⁻¹) fun z => by
      rw [add_pow_char_pow, mul_pow, inv_pow, ← map_pow, ← hcard_F, Fintype.card_congr e₀.toEquiv,
        FiniteField.pow_card]
  have hM1 : monicDegSum Φ 1 = kloostermanSum (traceAddChar p F₀) 1 a₀ := by
    rw [kloosterman_carlitz_monicDegSum_eq a₀ Φ hΦ_spec le_rfl, ← kloostermanSum_one_eq_sum_ite]
    refine Fintype.sum_equiv ((Equiv.funUnique (Fin 1) F₀).trans (Equiv.neg F₀)) _ _ fun c => ?_
    change (if c 0 = 0 then (0 : ℂ) else _) = _
    simp [monicOfTuple_coeff_lt c (by decide : 0 < 1),
      monicOfTuple_natDegree 1 c ▸ (monicOfTuple_monic 1 c).coeff_natDegree, ← sub_eq_add_neg]
  have hM2 : monicDegSum Φ 2 = (Fintype.card F₀ : ℂ) := by
    rw [kloosterman_carlitz_monicDegSum_eq a₀ Φ hΦ_spec (by decide),
      Fintype.sum_equiv (finTwoArrowEquiv F₀) _
        (fun pq : F₀ × F₀ => if pq.1 = 0 then (0 : ℂ)
          else traceAddChar p F₀ (pq.2 * (-(1 + a₀ * pq.1⁻¹)))) fun c => by
          change (if c 0 = 0 then (0 : ℂ) else _) =
            if c 0 = 0 then 0 else traceAddChar p F₀ (c 1 * (-(1 + a₀ * (c 0)⁻¹)))
          rw [show 2 - 1 = 1 from rfl, monicOfTuple_coeff_lt c (by decide : 1 < 2),
            Fin.zero_eta, Fin.mk_one]
          exact if_congr Iff.rfl rfl (congrArg (traceAddChar p F₀) (by ring)),
      Fintype.sum_prod_type, sum_eq_single_of_mem (-a₀) (mem_univ _)]
    · rw [sum_congr rfl fun _ _ => ite_eq_right (neg_ne_zero.mpr ha₀)]
      simp [inv_neg, mul_inv_cancel₀ ha₀, (traceAddChar p F₀).map_zero_eq_one]
    · intro c₀ _ hne
      by_cases hc0 : c₀ = 0
      · simp [hc0]
      · simp only [hc0, ↓reduceIte, AddChar.sum_mulShift _
          (AddChar.IsPrimitive.of_ne_one (traceAddChar_ne_one p F₀)), Nat.cast_ite, Nat.cast_zero]
        exact ite_eq_right fun h0 => hne (by linear_combination -c₀ * h0 - a₀ * inv_mul_cancel₀ hc0)
  have hM_ge3 : ∀ n : ℕ, 2 < n → monicDegSum Φ n = 0 := fun n hn3 => by
    rw [kloosterman_carlitz_monicDegSum_eq a₀ Φ hΦ_spec (by omega),
      ← (Equiv.piSplitAt ⟨n - 1, by omega⟩ fun _ : Fin n => F₀).symm.sum_comp,
      Fintype.sum_prod_type, sum_comm]
    have h0_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := mt Fin.mk.inj (by omega)
    have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := mt Fin.mk.inj (by omega)
    refine sum_eq_zero fun cr _ => ?_
    by_cases hc0 : cr ⟨⟨0, by omega⟩, h0_ne⟩ = 0
    · exact sum_eq_zero fun _ _ => by simp [Equiv.piSplitAt, h0_ne, hc0]
    · rw [sum_congr rfl (g := fun ct : F₀ => traceAddChar p F₀
        (-a₀ * cr ⟨⟨1, by omega⟩, h1_ne⟩ * (cr ⟨⟨0, by omega⟩, h0_ne⟩)⁻¹) *
          traceAddChar p F₀ ((-1 : F₀) * ct)) fun ct _ => by
        rw [monicOfTuple_coeff_lt _ (by omega : 1 < n),
          monicOfTuple_coeff_lt _ (by omega : n - 1 < n)]
        simp only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk, h0_ne, h1_ne, ↓reduceDIte, hc0,
          ↓reduceIte, ← (traceAddChar p F₀).map_add_eq_mul]
        exact congrArg (traceAddChar p F₀) (by ring),
        ← mul_sum, sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F₀)
          (neg_ne_zero.mpr one_ne_zero), mul_zero]
  obtain ⟨α_vec, hPL_fac, hpower_sum⟩ := exists_frobenius_roots_of_finite_L_poly (D := 2)
    (monicDegSum Φ) S_seq (by simp [hΦ_one]) hM_ge3 hS_rec
  rw [show (Ico 1 (2 + 1) : Finset ℕ) = {1, 2} by decide, sum_pair (by decide), pow_one,
    Nat.sub_self, pow_zero, mul_one, ← add_assoc, Fin.prod_univ_two] at hPL_fac
  have hvieta_prod : α_vec 0 * α_vec 1 = monicDegSum Φ 2 := by
    simpa using (sub_eq_zero.mp (sub_eq_zero_of_eq (congrArg (eval 0) hPL_fac))).symm
  have hvieta_sum : α_vec 0 + α_vec 1 = -monicDegSum Φ 1 := by
    have hc1 := congrArg (eval 1) hPL_fac
    simp only [eval_add, eval_pow, eval_mul, eval_sub, eval_C, eval_X] at hc1
    linear_combination hvieta_prod + hc1
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card F₀) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hall_le := pole_blowup_norm_le α_vec hsqrt_pos (C := 62 * p)
    (m₀ := 2 * (32 * p ^ 2 + 1)) fun m hm => by
      let E_m := GaloisField p (Module.finrank (ZMod p) F * m)
      let _ : Fintype E_m := Fintype.ofFinite E_m
      obtain ⟨hcard_Em, hsub_Em⟩ := galoisField_ext_embed_props (p := p) hr_pos (m := m) (by omega)
      obtain ⟨a_m, ha_m⟩ := hsub_Em a₀
      rw [← norm_neg, Fin.sum_univ_two,
        ← kloostermanSum_of_carlitz_S_seq hS_ext hpower_sum (by omega) a_m ha_m,
        ← show Real.sqrt (Fintype.card E_m) = Real.sqrt (Fintype.card F₀) ^ m by
          rw [Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _),
            hcard_Em, Nat.cast_pow, ← pow_mul, mul_comm m, pow_mul,
            Real.sq_sqrt (Nat.cast_nonneg _)]]
      exact stepanov_kloosterman_trace_sum_le E_m
        (fun h0 => ha₀ (ι₀.injective (by simpa [h0] using ha_m.symm)))
        (hcard_Em ▸ le_sqrt_pow_of_two_mul_le (Fintype.one_lt_card (α := F₀)) (by omega))
  have hprod_norm : ‖α_vec 0‖ * ‖α_vec 1‖ = Real.sqrt (Fintype.card F₀) ^ 2 := by
    rw [← norm_mul, hvieta_prod, hM2, Complex.norm_natCast, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hα_eq : ‖α_vec 0‖ = Real.sqrt (Fintype.card F₀) := le_antisymm (hall_le 0) <|
    by_contra fun h => by nlinarith only [h, hall_le 1, norm_nonneg (α_vec 0), hprod_norm]
  refine ⟨α_vec 0, α_vec 1, hvieta_sum.trans (congrArg Neg.neg hM1), hvieta_prod.trans hM2,
    hα_eq, by nlinarith only [hα_eq, hprod_norm, hsqrt_pos], fun E _ _ _ _ _ _ => ?_⟩
  let _ : Fintype (GaloisField p (Module.finrank (ZMod p) F * Module.finrank F E)) :=
    Fintype.ofFinite _
  obtain ⟨a_m, ha_m⟩ := (galoisField_ext_embed_props (p := p) hr_pos
    (m := Module.finrank F E) Module.finrank_pos).2 a₀
  rw [kloostermanSum_ext_eq_galoisField_lift hcard_F e₀ ha_m]
  exact kloostermanSum_of_carlitz_S_seq hS_ext hpower_sum Module.finrank_pos a_m ha_m

/-- Weil's (1948) sharp Kloosterman sum bound `‖K(a, b; F)‖ ≤ 2 √|F|` and `(re K) ^ 2 ≤ 4 |F|`
over every finite field `F` (including characteristic `2`). -/
theorem norm_kloostermanSum_le_two_mul_sqrt
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖kloostermanSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) ∧
      (kloostermanSum ψ a b).re ^ 2 ≤ 4 * (Fintype.card F : ℝ) := by
  have hq1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
  have hnorm_le : ‖kloostermanSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
    by_cases ha0 : a = 0
    · subst ha0
      have hk0 : kloostermanSum ψ 0 b = -1 := by grind [kloostermanSum_zero_left]
      rw [hk0, norm_neg, norm_one]
      linarith only [hq1]
    · by_cases hb0 : b = 0
      · subst hb0
        have hk0 : kloostermanSum ψ 0 a = -1 := by grind [kloostermanSum_zero_left]
        rw [kloostermanSum_comm, hk0, norm_neg, norm_one]
        linarith only [hq1]
      · let p := ringChar F
        have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
        have : CharP F p := ringChar.charP F
        let _ : Algebra (ZMod p) F := ZMod.algebra F p
        obtain ⟨u, hu_ne, rfl⟩ := exists_mulShift_traceAddChar p F hψ
        have hua_ne : u * a ≠ 0 := mul_ne_zero hu_ne ha0
        have hc_ne : u ^ 2 * a * b ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu_ne) ha0) hb0
        have hscale : kloostermanSum ((traceAddChar p F).mulShift u) a b =
            kloostermanSum (traceAddChar p F) 1 (u ^ 2 * a * b) :=
          (Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 (u * a) hua_ne)⁻¹) _ _ fun y => by
            change traceAddChar p F (1 * (y : F) + (u ^ 2 * a * b) * ((y⁻¹ : Fˣ) : F)) =
              ((traceAddChar p F).mulShift u)
                (a * ((((Units.mk0 (u * a) hua_ne)⁻¹ * y : Fˣ) : F)) +
                  b * (((((Units.mk0 (u * a) hua_ne)⁻¹ * y)⁻¹ : Fˣ) : F)))
            rw [AddChar.mulShift_apply, Units.val_mul, mul_inv_rev, Units.val_mul,
              Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_inv, Units.val_mk0]
            exact congrArg (traceAddChar p F) (by field_simp [hu_ne, ha0])).symm
        obtain ⟨α, β, hsum, _, hα, hβ, _⟩ := exists_kloosterman_frobenius_roots F (p := p) hc_ne
        rw [hscale, show kloostermanSum (traceAddChar p F) 1 (u ^ 2 * a * b) = -(α + β) by
          linear_combination hsum, norm_neg]
        refine (norm_add_le α β).trans_eq ?_
        rw [hα, hβ]
        ring
  refine ⟨hnorm_le, ?_⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans hnorm_le) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  linarith

end KloostermanWeil

private example :
    kloostermanSum (traceAddChar 2 (ZMod 2)) 1 (1 : ZMod 2) = 1 ∧
      ∀ [Fintype (GaloisField 2 2)] [DecidableEq (GaloisField 2 2)],
        kloostermanSum (traceAddChar 2 (GaloisField 2 2)) 1
          (algebraMap (ZMod 2) (GaloisField 2 2) 1) = 3 := by
  have hK1 : kloostermanSum (traceAddChar 2 (ZMod 2)) 1 (1 : ZMod 2) = 1 := by
    have hunit : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    rw [kloostermanSum, Fintype.sum_eq_single (1 : (ZMod 2)ˣ) fun x hx =>
      absurd (Units.ext (hunit x x.ne_zero)) hx]
    have h0 : (1 : ZMod 2) * (1 : (ZMod 2)ˣ) + 1 * ((1⁻¹ : (ZMod 2)ˣ) : ZMod 2) = 0 := by decide
    rw [h0, (traceAddChar 2 (ZMod 2)).map_zero_eq_one]
  refine ⟨hK1, fun [Fintype (GaloisField 2 2)] [DecidableEq (GaloisField 2 2)] => ?_⟩
  obtain ⟨α, β, hsum, hprod, _, _, hext⟩ :=
    exists_kloosterman_frobenius_roots (ZMod 2) (p := 2) (one_ne_zero : (1 : ZMod 2) ≠ 0)
  have hK2 := hext (GaloisField 2 2)
  rw [GaloisField.finrank 2 two_ne_zero] at hK2
  rw [hK1] at hsum
  simp only [ZMod.card, Nat.cast_ofNat] at hprod
  linear_combination hK2 - (α + β - 1) * hsum + 2 * hprod

private example :
    kloostermanSum (traceAddChar 2 (ZMod 2)) 1 (0 : ZMod 2) = -1 ∧
      ∀ [Fintype (GaloisField 2 2)] [DecidableEq (GaloisField 2 2)],
        kloostermanSum (traceAddChar 2 (GaloisField 2 2)) 1
          (algebraMap (ZMod 2) (GaloisField 2 2) 0) = -1 ∧
        ¬ ∃ α β : ℂ,
          α + β = -kloostermanSum (traceAddChar 2 (ZMod 2)) 1 (0 : ZMod 2) ∧
          α * β = (Fintype.card (ZMod 2) : ℂ) ∧
          kloostermanSum (traceAddChar 2 (GaloisField 2 2)) 1
            (algebraMap (ZMod 2) (GaloisField 2 2) 0) =
            -(α ^ Module.finrank (ZMod 2) (GaloisField 2 2) +
              β ^ Module.finrank (ZMod 2) (GaloisField 2 2)) := by
  have hK1 : kloostermanSum (traceAddChar 2 (ZMod 2)) 1 (0 : ZMod 2) = -1 := by
    rw [kloostermanSum_comm]
    exact kloostermanSum_zero_left (ZMod 2) (traceAddChar_ne_one 2 (ZMod 2)) one_ne_zero
  refine ⟨hK1, fun [Fintype (GaloisField 2 2)] [DecidableEq (GaloisField 2 2)] => ?_⟩
  have hK2 : kloostermanSum (traceAddChar 2 (GaloisField 2 2)) 1
      (algebraMap (ZMod 2) (GaloisField 2 2) 0) = -1 := by
    rw [map_zero, kloostermanSum_comm]
    exact kloostermanSum_zero_left (GaloisField 2 2) (traceAddChar_ne_one 2 (GaloisField 2 2))
      one_ne_zero
  refine ⟨hK2, fun ⟨α, β, hsum, hprod, hext⟩ => ?_⟩
  rw [hK1] at hsum
  rw [hK2, GaloisField.finrank 2 two_ne_zero] at hext
  simp only [ZMod.card, Nat.cast_ofNat] at hprod
  have h4 : (-1 : ℂ) = 3 := by linear_combination hext - (α + β + 1) * hsum + 2 * hprod
  norm_num at h4

end Cslib.NumberTheory
