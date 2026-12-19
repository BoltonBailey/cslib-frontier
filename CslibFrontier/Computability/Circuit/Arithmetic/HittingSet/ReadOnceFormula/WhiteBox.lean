/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Defs
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Internal

/-!
# Structural white-box identity testing for read-once arithmetic formulas

Proves soundness and completeness of the bottom-up structural constant evaluator
`Formula.simplifyConst` and decidable zero test `Formula.isZero` on read-once arithmetic formulas
over any integral domain with decidable equality.

## Main results

* `Cslib.Circuits.Formula.simplifyConst_eq_some_iff`, `Cslib.Circuits.Formula.isZero_eq_true_iff`:
  soundness and completeness of `Formula.simplifyConst` and `Formula.isZero`.
-/

open MvPolynomial Cslib.Circuits.ReadOnceFormula.Internal

public section

namespace Cslib.Circuits

private theorem exists_arithPoly_eq_C_of_pderiv_eq_zero {F : Type*} [CommRing F] {n : ℕ}
    {Φ₀ Φ₁ : Formula (arithSignature F) n}
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO₀ : Φ₀.IsReadOnce)
    (hpd : ∀ j : Fin n, pderiv j Φ₁.arithPoly = 0 → pderiv j Φ₀.arithPoly = 0) :
    ∃ a : F, Φ₀.arithPoly = C a := by
  by_contra hnc
  push Not at hnc
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero_of_not_const
    (degreeOf_arithPoly_le_one hRO₀.isSyntacticallyMultilinear) hnc
  have hjmem : j ∈ Φ₀.varSupport := by
    by_contra hnot
    exact hj (pderiv_eq_zero_of_notMem_varSupport hnot)
  exact hj (hpd j (pderiv_eq_zero_of_disjoint hdisj hjmem))

private theorem simplifyConst_match_some {F : Type*} [CommRing F] {n : ℕ}
    {o₀ o₁ : Option F} {p₀ p₁ : MvPolynomial (Fin n) F}
    {opF : F → F → F}
    {opP : MvPolynomial (Fin n) F → MvPolynomial (Fin n) F → MvPolynomial (Fin n) F} {c : F}
    (h : (match o₀, o₁ with | some a₀, some a₁ => some (opF a₀ a₁) | _, _ => none) = some c)
    (hop : ∀ a b : F, C (opF a b) = opP (C a) (C b))
    (h0 : ∀ a, o₀ = some a → p₀ = C a) (h1 : ∀ a, o₁ = some a → p₁ = C a) :
    opP p₀ p₁ = C c := by
  cases o₀ <;> cases o₁ <;> cases h
  rw [h0 _ rfl, h1 _ rfl, ← hop]

private theorem simplifyConst_mul_step {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    {n : ℕ} {Φ₀ Φ₁ : Formula (arithSignature F) n}
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO0 : Φ₀.IsReadOnce) (hRO1 : Φ₁.IsReadOnce)
    (ih0 : ∀ a, Φ₀.simplifyConst = some a ↔ Φ₀.arithPoly = C a)
    (ih1 : ∀ a, Φ₁.simplifyConst = some a ↔ Φ₁.arithPoly = C a) (c : F) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₀ Φ₁).simplifyConst = some c ↔
      Φ₀.arithPoly * Φ₁.arithPoly = C c := by
  rw [Formula.simplifyConst_mul]
  constructor
  · intro h
    split_ifs at h with h0
    · rcases Option.some.inj h, h0 with ⟨rfl, hs0 | hs1⟩
      · rw [(ih0 0).mp hs0, map_zero, zero_mul]
      · rw [(ih1 0).mp hs1, map_zero, mul_zero]
    · exact simplifyConst_match_some h (map_mul C) (fun a => (ih0 a).mp) (fun a => (ih1 a).mp)
  · intro heq
    by_cases hz : Φ₀.arithPoly = 0 ∨ Φ₁.arithPoly = 0
    · rw [ite_eq_left (hz.imp (fun h => (ih0 0).mpr (by rwa [map_zero]))
        (fun h => (ih1 0).mpr (by rwa [map_zero])))]
      have hmul0 : Φ₀.arithPoly * Φ₁.arithPoly = 0 :=
        hz.elim (fun h => by rw [h, zero_mul]) (fun h => by rw [h, mul_zero])
      rw [hmul0, ← map_zero C] at heq
      exact congrArg some (MvPolynomial.C_injective _ _ heq)
    · push Not at hz
      have hconst (Ψ₀ Ψ₁ : Formula (arithSignature F) n) (hd : Disjoint Ψ₀.varSupport Ψ₁.varSupport)
          (hRO : Ψ₀.IsReadOnce) (hz₁ : Ψ₁.arithPoly ≠ 0) (hm : Ψ₀.arithPoly * Ψ₁.arithPoly = C c) :
          ∃ a : F, Ψ₀.arithPoly = C a :=
        exists_arithPoly_eq_C_of_pderiv_eq_zero hd hRO fun j hj1 => by
          have h := congrArg (MvPolynomial.pderiv j) hm
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, hj1, mul_zero, add_zero] at h
          exact (mul_eq_zero.mp h).resolve_right hz₁
      obtain ⟨a₀, ha₀⟩ := hconst Φ₀ Φ₁ hdisj hRO0 hz.2 heq
      obtain ⟨a₁, ha₁⟩ := hconst Φ₁ Φ₀ hdisj.symm hRO1 hz.1 (by rwa [mul_comm])
      have hs0 := (ih0 a₀).mpr ha₀
      have hs1 := (ih1 a₁).mpr ha₁
      have hne0 : ¬ (Φ₀.simplifyConst = some 0 ∨ Φ₁.simplifyConst = some 0) := by
        rw [hs0, hs1]
        rintro (h | h)
        · exact hz.1 (by rw [ha₀, Option.some.inj h, map_zero])
        · exact hz.2 (by rw [ha₁, Option.some.inj h, map_zero])
      rw [ite_eq_right hne0, hs0, hs1]
      rw [ha₀, ha₁, ← map_mul] at heq
      exact congrArg some (MvPolynomial.C_injective _ _ heq)

/-- Soundness and completeness of `Formula.simplifyConst`: on any read-once formula over an
integral domain, `Φ.simplifyConst = some c` holds if and only if `Φ.arithPoly = C c`. -/
theorem Formula.simplifyConst_eq_some_iff {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    {n : ℕ} {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) (c : F) :
    Φ.simplifyConst = some c ↔ Φ.arithPoly = C c := by
  induction Φ generalizing c with
  | input i =>
    refine ⟨fun h => by simp [Formula.simplifyConst_input] at h, fun h => False.elim ?_⟩
    have h1 := congrArg (MvPolynomial.degreeOf i) h
    rw [Formula.arithPoly_input, MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_C] at h1
    exact one_ne_zero h1
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.simplifyConst_const, Formula.arithPoly_const]
    | add =>
      rcases isReadOnce_gate_add_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [gate_add_eq_gate₂, Formula.simplifyConst_add, arithPoly_gate₂_add]
      constructor
      · exact fun h => simplifyConst_match_some h (map_add C) (fun a => (ih 0 hRO0 a).mp)
          (fun a => (ih 1 hRO1 a).mp)
      · intro heq
        have hconst (Ψ₀ Ψ₁ : Formula (arithSignature F) n)
            (hd : Disjoint Ψ₀.varSupport Ψ₁.varSupport) (hRO : Ψ₀.IsReadOnce)
            (hs : Ψ₀.arithPoly + Ψ₁.arithPoly = C c) : ∃ a : F, Ψ₀.arithPoly = C a :=
          exists_arithPoly_eq_C_of_pderiv_eq_zero hd hRO fun j hj1 => by
            have h := congrArg (MvPolynomial.pderiv j) hs
            rwa [map_add, MvPolynomial.pderiv_C, hj1, add_zero] at h
        obtain ⟨a₀, ha₀⟩ := hconst (args 0) (args 1) hdisj hRO0 heq
        obtain ⟨a₁, ha₁⟩ := hconst (args 1) (args 0) hdisj.symm hRO1 (by rwa [add_comm])
        rw [(ih 0 hRO0 a₀).mpr ha₀, (ih 1 hRO1 a₁).mpr ha₁]
        rw [ha₀, ha₁, ← map_add] at heq
        exact congrArg some (MvPolynomial.C_injective _ _ heq)
    | mul =>
      rcases isReadOnce_gate_mul_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [gate_mul_eq_gate₂, arithPoly_gate₂_mul]
      exact simplifyConst_mul_step hdisj hRO0 hRO1 (ih 0 hRO0) (ih 1 hRO1) c

/-- Soundness and completeness of the white-box identity test `Formula.isZero` on read-once
formulas over any integral domain with decidable equality. -/
theorem Formula.isZero_eq_true_iff {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    Φ.isZero = true ↔ Φ.arithPoly = 0 := by
  rw [Formula.isZero_eq, beq_iff_eq, Formula.simplifyConst_eq_some_iff hRO 0, map_zero]

end Cslib.Circuits
