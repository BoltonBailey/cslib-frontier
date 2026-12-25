/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TraceCode
import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.CarlitzUchiyama

/-!
# Weights in the duals of primitive alternant codes

Over `F = GF(p)`, the dual of a primitive alternant code is a trace code of a GRS code
(`Cslib.Code.orthogonal_alternantCode`). The Carlitz–Uchiyama bound on additive character sums then
confines the weights of its words to a window around `(p - 1)|E|/p` [Roth2006], Theorem 5.4 and
Corollary 5.5, in the Notes on Section 5.5, pp. 180–181.

## Main results

* `Cslib.Code.weight_mem_orthogonal_alternantCode`: Theorem 5.4, every dual word is constant or has
  weight within `(D - 1)(p - 1)√|E|/p` of `(p - 1)|E|/p`.
* `Cslib.Code.le_hammingNorm_of_mem_orthogonal_alternantCode`: its distance bound.
* `Cslib.Code.weight_mem_orthogonal_alternantCode_narrow`: Corollary 5.5, the narrow-sense case.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial

/-- Character orthogonality over `ZMod p`: `∑_{a ≠ 0} ω^{a c}` is `p - 1` for `c = 0` and `-1`
otherwise. -/
private theorem sum_ne_zero_stdAddChar_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    ∑ a ∈ univ.erase (0 : ZMod p), ZMod.stdAddChar (a * c) =
      if c = 0 then ((p - 1 : ℕ) : ℂ) else -1 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) c
    (ZMod.isPrimitive_stdAddChar p)
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), zero_mul, AddChar.map_zero_eq_one] at h
  split_ifs at h ⊢ with hc
  · rw [ZMod.card] at h
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    push_cast [hp]
    linear_combination h
  · linear_combination h

variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Fintype E] [Algebra (ZMod p) E]

/-- The dual of the singly-extended normalized primitive alternant code over `ZMod p` (locators all
of `E`, multipliers `1`) consists of the words `β ↦ Tr(u(β))` with `deg u < D - 1`
[Roth2006], Problem 5.27(4). -/
theorem mem_orthogonal_alternantCode_id_one {D : ℕ} {c : E → ZMod p} :
    c ∈ Cslib.BitString.orthogonal (alternantCode (ZMod p) (id : E → E) 1 D) ↔
      ∃ u : E[X], u.degree < (D - 1 : ℕ) ∧ (fun β => Algebra.trace (ZMod p) E (u.eval β)) = c := by
  rw [orthogonal_alternantCode, mem_traceCode]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_generalizedReedSolomon.1 hz
    obtain ⟨u, hu, rfl⟩ := mem_reedSolomon.1 hx
    exact ⟨u, hu, by simp⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun β => u.eval β, mem_generalizedReedSolomon.2 ⟨_, mem_reedSolomon.2 ⟨u, hu, rfl⟩,
      by simp⟩, rfl⟩

/-- For `u` not of Artin–Schreier form, of degree below `D - 1`, and `a ≠ 0` in `ZMod p`, the
character sum of `β ↦ a Tr(u(β))` has norm at most `(D - 1) √|E|`. -/
private theorem norm_sum_stdAddChar_mul_trace_le {D : ℕ} {u : E[X]} (hu : u.degree < (D - 1 : ℕ))
    (has : ∀ (h : E[X]) (b : E), u ≠ h ^ p - h + C b) {a : ZMod p} (ha0 : a ≠ 0) :
    ‖∑ β, ZMod.stdAddChar (a * Algebra.trace (ZMod p) E (u.eval β))‖ ≤
      (D - 1) * Real.sqrt (Fintype.card E) := by
  set a' := algebraMap (ZMod p) E a with ha'
  have hsum : ∑ β, ZMod.stdAddChar (a * Algebra.trace (ZMod p) E (u.eval β)) =
      ∑ β, Cslib.NumberTheory.traceAddChar p E ((C a' * u).eval β) := by
    refine sum_congr rfl fun β _ => ?_
    simp only [Cslib.NumberTheory.traceAddChar, AddChar.compAddMonoidHom_apply,
      LinearMap.toAddMonoidHom_coe, eval_mul, eval_C, ha', ← Algebra.smul_def,
      LinearMap.map_smul, smul_eq_mul]
  have hnot : ∀ (h : E[X]) (b : E), C a' * u ≠ h ^ p - h + C b := by
    intro h b heq
    have ha'0 : a' ≠ 0 := (_root_.map_ne_zero _).2 ha0
    have hfix : a'⁻¹ ^ p = a'⁻¹ := by
      rw [ha', ← map_inv₀, ← map_pow, ZMod.pow_card]
    refine has (C a'⁻¹ * h) (a'⁻¹ * b) ?_
    rw [mul_pow, ← C_pow, hfix]
    have : u = C a'⁻¹ * (C a' * u) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha'0, C_1, one_mul]
    rw [this, heq, C_mul]
    ring
  rw [hsum]
  refine ((Cslib.NumberTheory.norm_sum_traceAddChar_eval_dichotomy E (C a' * u)).1 hnot).trans ?_
  gcongr
  have hdeg : (C a' * u).natDegree ≤ D - 1 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    by_cases hu0 : u = 0
    · simp [hu0]
    · have := (degree_eq_natDegree hu0) ▸ hu
      exact_mod_cast this.le
  have hD1 : 1 ≤ D := by
    by_contra hD0
    have hu0 : u = 0 := by
      rw [show D - 1 = 0 by omega, Nat.cast_zero] at hu
      by_contra h
      exact absurd hu (not_lt.2 (zero_le_degree_iff.2 h))
    exact has 0 0 (by simp [hu0, zero_pow (Fact.out : p.Prime).ne_zero])
  have : ((C a' * u).natDegree - 1 : ℕ) ≤ D - 1 := by omega
  calc (((C a' * u).natDegree - 1 : ℕ) : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ = D - 1 := by push_cast [hD1]; ring

/-- **Weights in the dual of an alternant code** [Roth2006], Theorem 5.4. Let `C` be the
singly-extended normalized primitive alternant code over `ZMod p` with designed distance `D`
(locators all of `E`, multipliers `1`). Every word `c` of `C^⊥` is constant or satisfies
`|(p - 1)|E|/p - w(c)| ≤ (D - 1)(p - 1)√|E|/p`. Write `c = Tr(u(β))` with `deg u < D - 1`. If
`u = h^p - h + b` then `c` is the constant `Tr b`. Otherwise, summing the characters `ω^{a c_β}`
over `a ≠ 0` gives `(p - 1)|E| - p w(c)`, and each inner sum over `β` is a Carlitz–Uchiyama sum of
norm at most `(D - 1)√|E|`. -/
theorem weight_mem_orthogonal_alternantCode {D : ℕ} {c : E → ZMod p}
    (hc : c ∈ Cslib.BitString.orthogonal (alternantCode (ZMod p) (id : E → E) 1 D)) :
    (∃ b, c = fun _ => b) ∨
      |((p - 1) * Fintype.card E / p : ℝ) - hammingNorm c| ≤
        (D - 1) * (p - 1) * Real.sqrt (Fintype.card E) / p := by
  obtain ⟨u, hu, rfl⟩ := (mem_orthogonal_alternantCode_id_one p E).1 hc
  by_cases has : ∃ (h : E[X]) (b : E), u = h ^ p - h + C b
  · obtain ⟨h, b, rfl⟩ := has
    refine Or.inl ⟨Algebra.trace (ZMod p) E b, funext fun β => ?_⟩
    simp only [eval_add, eval_sub, eval_pow, eval_C, map_add,
      Cslib.NumberTheory.trace_pow_sub_self, zero_add]
  push Not at has
  refine Or.inr ?_
  set c := fun β => Algebra.trace (ZMod p) E (u.eval β) with hc_def
  have hbound : ∀ a ∈ univ.erase (0 : ZMod p),
      ‖∑ β, ZMod.stdAddChar (a * c β)‖ ≤ (D - 1) * Real.sqrt (Fintype.card E) :=
    fun a ha => norm_sum_stdAddChar_mul_trace_le p E hu has (mem_erase.1 ha).1
  have hS : ∑ a ∈ univ.erase (0 : ZMod p), ∑ β, ZMod.stdAddChar (a * c β) =
      (((p - 1) * Fintype.card E - p * hammingNorm c : ℝ) : ℂ) := by
    rw [sum_comm]
    simp_rw [sum_ne_zero_stdAddChar_mul, sum_ite, sum_const, nsmul_eq_mul]
    have hw : #{β | ¬c β = 0} = hammingNorm c := rfl
    have hadd := card_filter_add_card_filter_not (s := univ) (fun β => c β = 0)
    rw [card_univ, hw] at hadd
    rw [hw, ← hadd]
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    push_cast [hp]
    ring
  have hnorm : |((p - 1) * Fintype.card E - p * hammingNorm c : ℝ)| ≤
      (p - 1) * ((D - 1) * Real.sqrt (Fintype.card E)) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hS]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hbound).trans ?_
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul]
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    push_cast [hp]
    rfl
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [show ((p - 1) * Fintype.card E / p : ℝ) - hammingNorm c =
    ((p - 1) * Fintype.card E - p * hammingNorm c) / p by field_simp, abs_div,
    abs_of_pos hp0]
  rw [div_le_div_iff_of_pos_right hp0]
  linarith

/-- **Distance of the dual of an alternant code** [Roth2006], Theorem 5.4. Every nonzero word of
the dual of the singly-extended normalized primitive alternant code has weight at least
`(p - 1)/p · (|E| - (D - 1)√|E|)`. For `D = 0` the dual is zero, so there is nothing to prove. -/
theorem le_hammingNorm_of_mem_orthogonal_alternantCode {D : ℕ} {c : E → ZMod p}
    (hc : c ∈ Cslib.BitString.orthogonal (alternantCode (ZMod p) (id : E → E) 1 D))
    (hc0 : c ≠ 0) :
    ((p - 1) / p : ℝ) * (Fintype.card E - (D - 1) * Real.sqrt (Fintype.card E)) ≤
      hammingNorm c := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hD : 1 ≤ D := by
    refine Nat.one_le_iff_ne_zero.2 fun hD0 => hc0 ?_
    obtain ⟨u, hu, rfl⟩ := (mem_orthogonal_alternantCode_id_one p E).1 hc
    have hu0 : u = 0 := by
      rw [hD0, Nat.zero_sub, Nat.cast_zero] at hu
      by_contra h
      exact absurd hu (not_lt.2 (zero_le_degree_iff.2 h))
    funext β
    simp [hu0]
  have hD' : (0 : ℝ) ≤ D - 1 := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hsq := Real.sqrt_nonneg (Fintype.card E : ℝ)
  rcases weight_mem_orthogonal_alternantCode p E hc with ⟨b, rfl⟩ | h
  · have hb : b ≠ 0 := fun hb => hc0 (by funext; simp [hb])
    have hw : hammingNorm (fun _ : E => b) = Fintype.card E := by
      simp [hammingNorm, hb]
    rw [hw]
    have hfrac : (p - 1) / p ≤ (1 : ℝ) := by
      rw [div_le_one hp0]; linarith
    have hcard : (0 : ℝ) ≤ Fintype.card E := Nat.cast_nonneg _
    nlinarith [mul_nonneg hD' hsq, div_nonneg (by linarith : (0 : ℝ) ≤ p - 1) hp0.le]
  · have h2 := (abs_le.1 h).2
    have : ((p - 1) / p : ℝ) * (Fintype.card E - (D - 1) * Real.sqrt (Fintype.card E)) =
        (p - 1) * Fintype.card E / p - (D - 1) * (p - 1) * Real.sqrt (Fintype.card E) / p := by
      field_simp
    linarith

/-- **Narrow-sense primitive case** [Roth2006], Corollary 5.5. For the alternant code over
`ZMod p` whose locators and multipliers are the nonzero elements of `E`, every nonzero dual word
`c` satisfies `|(p - 1)|E|/p - w(c)| ≤ D(p - 1)√|E|/p`. A dual word `Tr(β u(β))` extends by `0`
at `β = 0` to a dual word of the singly-extended code of designed distance `D + 1`, which is not
constant because it vanishes at `0` and is nonzero. -/
theorem weight_mem_orthogonal_alternantCode_narrow [DecidableEq E] {D : ℕ}
    {c : {β : E // β ≠ 0} → ZMod p}
    (hc : c ∈ Cslib.BitString.orthogonal
      (alternantCode (ZMod p) (Subtype.val : {β : E // β ≠ 0} → E) Subtype.val D))
    (hc0 : c ≠ 0) :
    |((p - 1) * Fintype.card E / p : ℝ) - hammingNorm c| ≤
      D * (p - 1) * Real.sqrt (Fintype.card E) / p := by
  rw [orthogonal_alternantCode, mem_traceCode] at hc
  obtain ⟨z, hz, rfl⟩ := hc
  obtain ⟨x, hx, rfl⟩ := mem_generalizedReedSolomon.1 hz
  obtain ⟨u, hu, rfl⟩ := mem_reedSolomon.1 hx
  set c' : E → ZMod p := fun β => Algebra.trace (ZMod p) E ((X * u).eval β)
  have hc' : c' ∈ Cslib.BitString.orthogonal (alternantCode (ZMod p) (id : E → E) 1 (D + 1)) := by
    refine (mem_orthogonal_alternantCode_id_one p E).2 ⟨X * u, ?_, rfl⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    rw [degree_mul, degree_X, degree_eq_natDegree hu0] at *
    have h1 : u.natDegree < D - 1 := by exact_mod_cast hu
    rw [show D + 1 - 1 = D by omega]
    exact_mod_cast (by omega : 1 + u.natDegree < D)
  have hw : hammingNorm c' = hammingNorm (fun β : {β : E // β ≠ 0} =>
      Algebra.trace (ZMod p) E (β.val * u.eval β.val)) := by
    simp only [hammingNorm, c', eval_mul, eval_X]
    refine card_bij' (fun β hβ => ⟨β, fun h => (mem_filter.1 hβ).2 (by simp [h])⟩)
      (fun β _ => β.val) (by simp) (by simp) (by simp) (by simp)
  rcases weight_mem_orthogonal_alternantCode p E hc' with ⟨b, hb⟩ | h
  · refine absurd ?_ hc0
    have hb0 : b = 0 := by
      simpa [c'] using (congrFun hb 0).symm
    funext β
    have := congrFun hb β.val
    simp only [c', eval_mul, eval_X, hb0] at this
    simpa using this
  · rw [hw] at h
    push_cast at h
    convert h using 2
    ring

end Cslib.Code
