/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ReadOnceFormula.Internal

/-!
# Horton–Strahler rank bounds and syntactic partial differentiation

Proves the Horton–Strahler lower bound `2 ^ (Φ.svRank - 1) ≤ Φ.varSupport.card`, the logarithmic
upper bound `Φ.svRank ≤ Nat.log 2 n + 1`, and support, read-once preservation, rank monotonicity,
and semantic soundness of syntactic differentiation `Formula.deriv`.

## Main results

* `Cslib.Circuits.Formula.two_pow_sub_one_le_card_varSupport`,
  `Cslib.Circuits.Formula.svRank_le_log_add_one`: Horton–Strahler variable lower bound and
  logarithmic rank upper bound.
* `Cslib.Circuits.Formula.varSupport_deriv_subset`, `Cslib.Circuits.Formula.IsReadOnce.deriv`,
  `Cslib.Circuits.Formula.svRank_deriv_le`, `Cslib.Circuits.Formula.arithPoly_deriv`: support,
  read-once preservation, rank monotonicity, and semantic soundness of `Formula.deriv`.
-/

open Finset MvPolynomial Cslib.Circuits.ReadOnceFormula.Internal

public section

namespace Cslib.Circuits

/-- Horton–Strahler variable lower bound: every read-once formula with nonempty support
satisfies `2 ^ (Φ.svRank - 1) ≤ Φ.varSupport.card`. -/
theorem Formula.two_pow_sub_one_le_card_varSupport {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) (hne : Φ.varSupport.Nonempty) :
    2 ^ (Φ.svRank - 1) ≤ Φ.varSupport.card := by
  induction Φ with
  | input _ => simp [Formula.svRank_input]
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.varSupport, supportInterpretation] at hne
    | add | mul =>
      simp only [isReadOnce_gate_add_iff, isReadOnce_gate_mul_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      simp only [varSupport_gate_add, varSupport_gate_mul] at hne ⊢
      simp only [gate_add_eq_gate₂, gate_mul_eq_gate₂, Formula.svRank_add, Formula.svRank_mul]
      exact two_pow_sub_one_le_card_svRankBin hdisj hne (ih 0 hRO0) (ih 1 hRO1)
        one_le_svRank_of_nonempty

/-- Universal logarithmic upper bound on Horton–Strahler rank: every `n`-variable read-once
formula has `Φ.svRank ≤ Nat.log 2 n + 1`. -/
theorem Formula.svRank_le_log_add_one {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    Φ.svRank ≤ Nat.log 2 n + 1 := by
  by_cases hem : Φ.varSupport = ∅
  · rw [svRank_eq_zero_of_varSupport_eq_empty hem]
    exact Nat.zero_le _
  · have hpow := Formula.two_pow_sub_one_le_card_varSupport hRO
      (Finset.ne_empty_iff_nonempty.mp hem)
    have hcard : Φ.varSupport.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Φ.varSupport
    have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (hpow.trans hcard)
    omega

private theorem varSupport_gate {σ : Signature} {n : ℕ} (op : σ.Op)
    (args : Fin (σ.Arity op) → Formula σ n) :
    (Formula.gate op args).varSupport = Finset.univ.biUnion fun a => (args a).varSupport := rfl

private theorem subset_erase_union_of_disjoint {α : Type*} [DecidableEq α]
    {s₀ s₁ : Finset α} {j : α} (hdisj : Disjoint s₀ s₁) (hj : j ∈ s₀) :
    s₁ ⊆ (s₀ ∪ s₁).erase j := fun _ hx =>
  Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp hdisj hj (heq ▸ hx),
    Finset.mem_union_right _ hx⟩

/-- Syntactic differentiation removes `j` from the input support without adding other variables. -/
theorem Formula.varSupport_deriv_subset {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    (Φ.deriv j).varSupport ⊆ Φ.varSupport.erase j := by
  induction Φ with
  | input _ =>
    rw [Formula.deriv_input, varSupport_gate]
    simp
  | gate op args ih =>
    cases op with
    | const _ =>
      rw [Formula.deriv_const, varSupport_gate]
      simp
    | add =>
      rcases isReadOnce_gate_add_iff.mp hRO with ⟨_, hRO0, hRO1⟩
      rw [gate_add_eq_gate₂, Formula.deriv_add, Formula.varSupport_gate₂]
      split_ifs
      · exact (ih 0 hRO0).trans (Finset.erase_subset_erase j Finset.subset_union_left)
      · exact (ih 1 hRO1).trans (Finset.erase_subset_erase j Finset.subset_union_right)
    | mul =>
      rcases isReadOnce_gate_mul_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [gate_mul_eq_gate₂, Formula.deriv_mul, Formula.varSupport_gate₂]
      split_ifs with hj0 hj1
      · rw [Formula.varSupport_gate₂]
        exact Finset.union_subset
          ((ih 0 hRO0).trans (Finset.erase_subset_erase j Finset.subset_union_left))
          (subset_erase_union_of_disjoint hdisj hj0)
      · rw [Formula.varSupport_gate₂, Finset.union_comm (args 0).varSupport (args 1).varSupport]
        exact Finset.union_subset (subset_erase_union_of_disjoint hdisj.symm hj1)
          ((ih 1 hRO1).trans (Finset.erase_subset_erase j Finset.subset_union_left))
      · rw [varSupport_gate]
        simp

/-- Syntactic differentiation preserves read-once decomposability. -/
theorem Formula.IsReadOnce.deriv {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    (Φ.deriv j).IsReadOnce := by
  induction Φ with
  | input _ =>
    rw [Formula.deriv_input]
    exact Formula.isReadOnce_const _ _
  | gate op args ih =>
    cases op with
    | const _ =>
      rw [Formula.deriv_const]
      exact Formula.isReadOnce_const _ _
    | add =>
      rcases isReadOnce_gate_add_iff.mp hRO with ⟨_, hRO0, hRO1⟩
      rw [gate_add_eq_gate₂, Formula.deriv_add]
      split_ifs
      · exact ih 0 hRO0
      · exact ih 1 hRO1
    | mul =>
      rcases isReadOnce_gate_mul_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [gate_mul_eq_gate₂, Formula.deriv_mul]
      split_ifs
      · exact (Formula.isReadOnce_mul_iff _ _).mpr
          ⟨Finset.disjoint_of_subset_left
            ((Formula.varSupport_deriv_subset j hRO0).trans (Finset.erase_subset _ _)) hdisj,
            ih 0 hRO0, hRO1⟩
      · exact (Formula.isReadOnce_mul_iff _ _).mpr
          ⟨Finset.disjoint_of_subset_right
            ((Formula.varSupport_deriv_subset j hRO1).trans (Finset.erase_subset _ _)) hdisj,
            hRO0, ih 1 hRO1⟩
      · exact Formula.isReadOnce_const _ _

/-- Syntactic differentiation never increases Horton–Strahler rank. -/
theorem Formula.svRank_deriv_le {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    (Φ.deriv j).svRank ≤ Φ.svRank := by
  induction Φ with
  | input _ =>
    rw [Formula.deriv_input, Formula.svRank_const, Formula.svRank_input]
    exact Nat.zero_le 1
  | gate op args ih =>
    cases op with
    | const _ => rw [Formula.deriv_const, Formula.svRank_const, Formula.svRank_const]
    | add =>
      rcases isReadOnce_gate_add_iff.mp hRO with ⟨_, hRO0, hRO1⟩
      rw [gate_add_eq_gate₂, Formula.deriv_add]
      split_ifs
      · rw [Formula.svRank_add]
        exact (ih 0 hRO0).trans (le_svRankBin_left svRank_eq_zero_of_varSupport_eq_empty)
      · rw [Formula.svRank_add]
        exact (ih 1 hRO1).trans (le_svRankBin_right svRank_eq_zero_of_varSupport_eq_empty
          svRank_eq_zero_of_varSupport_eq_empty)
    | mul =>
      rcases isReadOnce_gate_mul_iff.mp hRO with ⟨_, hRO0, hRO1⟩
      rw [gate_mul_eq_gate₂, Formula.deriv_mul]
      split_ifs
      · rw [Formula.svRank_mul, Formula.svRank_mul]
        exact svRankBin_mono_left
          ((Formula.varSupport_deriv_subset j hRO0).trans (Finset.erase_subset _ _))
          (ih 0 hRO0) svRank_eq_zero_of_varSupport_eq_empty
      · rw [Formula.svRank_mul, Formula.svRank_mul]
        exact svRankBin_mono_right
          ((Formula.varSupport_deriv_subset j hRO1).trans (Finset.erase_subset _ _))
          (ih 1 hRO1) svRank_eq_zero_of_varSupport_eq_empty
          svRank_eq_zero_of_varSupport_eq_empty svRank_eq_zero_of_varSupport_eq_empty
      · rw [Formula.svRank_const]
        exact Nat.zero_le _

/-- Semantic soundness of syntactic differentiation: for every read-once arithmetic formula `Φ`,
`(Φ.deriv j).arithPoly = MvPolynomial.pderiv j Φ.arithPoly`. -/
theorem Formula.arithPoly_deriv {F : Type*} [CommSemiring F] {n : ℕ} (j : Fin n)
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    (Φ.deriv j).arithPoly = MvPolynomial.pderiv j Φ.arithPoly := by
  induction Φ with
  | input i =>
    rw [Formula.deriv_input, Formula.arithPoly_const, Formula.arithPoly_input]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.deriv_const]
    | add =>
      rcases isReadOnce_gate_add_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [gate_add_eq_gate₂, Formula.deriv_add, arithPoly_gate₂_add, map_add]
      split_ifs with hj0
      · rw [ih 0 hRO0, pderiv_eq_zero_of_disjoint hdisj hj0, add_zero]
      · rw [ih 1 hRO1, pderiv_eq_zero_of_notMem_varSupport hj0, zero_add]
    | mul =>
      rcases isReadOnce_gate_mul_iff.mp hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [gate_mul_eq_gate₂, Formula.deriv_mul, arithPoly_gate₂_mul, MvPolynomial.pderiv_mul]
      split_ifs with hj0 hj1
      · rw [arithPoly_gate₂_mul, ih 0 hRO0, pderiv_eq_zero_of_disjoint hdisj hj0, mul_zero,
          add_zero]
      · rw [arithPoly_gate₂_mul, ih 1 hRO1, pderiv_eq_zero_of_notMem_varSupport hj0, zero_mul,
          zero_add]
      · rw [Formula.arithPoly_const, pderiv_eq_zero_of_notMem_varSupport hj0,
          pderiv_eq_zero_of_notMem_varSupport hj1, zero_mul, mul_zero, add_zero, map_zero]

end Cslib.Circuits
