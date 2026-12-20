/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BoundaryMatrix
import CslibFrontier.Foundations.RingTheory.LaurentSeries.ResidueWitness
import Mathlib.FieldTheory.Finite.Basic

/-!
# Simultaneous prime-field pins on a local branch

Given branch adjunction and one polynomial witness with nonzero traced residue, a single
choice of Frobenius power and a single nonzero vector work for all regular sums in the
specified degree range. The power is bounded by the coefficient field size times the
maximum test pole order (or one). Bounding those orders from equations requires geometry.

## Main results

* `exists_common_pin_of_adjunction_of_witness` gives one common eigenvector for all the
  regular sums and bounds the power by `testPowerLimit`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18,
  Lemma 18.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow

open AddMonoidAlgebra
open scoped LaurentSeries Matrix

variable {k κ ι β : Type*} [Field k] [Field κ] [Fintype k] [Fintype ι] [DecidableEq ι]
  [Fintype β] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k] [ExpChar k p] [PerfectRing k p]
  [Algebra (ZMod p) κ] [ExpChar κ p] [PerfectRing κ p]

/-- Maximum pole order of the chosen finite family, with minimum bound one. -/
@[expose] noncomputable def poleBound {I : Type*} [Fintype I] (η : I → κ⸨X⸩) : ℕ :=
  max 1 (Finset.univ.sup fun i => (-(η i).order).toNat)

/-- The coefficient field size times the common test pole bound. This is the budget
for the Frobenius power used by the binary column. -/
@[expose] noncomputable def testPowerLimit [Finite β] (B : Module.Basis β (ZMod p) k)
    (e : BranchEvaluation k κ⸨X⸩ ι) (η : κ⸨X⸩) (H : ℕ) : ℕ :=
  letI := Fintype.ofFinite β
  Nat.card k * poleBound (fun i : Index ι β H => e.evaluate (testMonomial B i) * η)

omit [ExpChar k p] [PerfectRing k p] [Algebra (ZMod p) κ] [ExpChar κ p] [PerfectRing κ p] in
/-- A Frobenius power above every test pole order that fixes all coefficient-field
elements, with the explicit upper bound `|k| * poleBound η`. -/
private theorem exists_frobenius_over_poles {I : Type*} [Fintype I] (η : I → κ⸨X⸩) :
    ∃ u : ℕ, 2 ≤ p ^ u ∧ p ^ u ≤ Fintype.card k * poleBound η ∧
      (∀ x : k, x ^ p ^ u = x) ∧ ∀ i, -(p ^ u : ℕ) ≤ (η i).order := by
  have : CharP k p := (Algebra.charP_iff (ZMod p) k p).mp (ZMod.charP p)
  obtain ⟨d, _, hd⟩ := FiniteField.card k p
  let B := poleBound η
  let v := (Nat.log (Fintype.card k) B).succ
  have hB : 1 ≤ B := le_max_left ..
  have hq : B < Fintype.card k ^ v := Nat.lt_pow_succ_log_self Fintype.one_lt_card B
  refine ⟨d.val * v, ?_⟩
  rw [pow_mul, ← hd]
  refine ⟨by omega, ?_, FiniteField.pow_card_pow v, fun i => ?_⟩
  · change Fintype.card k ^ (Nat.log (Fintype.card k) B).succ ≤ Fintype.card k * B
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  · have hi : (-(η i).order).toNat ≤ B :=
      (Finset.le_sup (f := fun i => (-(η i).order).toNat) (Finset.mem_univ i)).trans
        (le_max_right ..)
    omega

omit [Fintype k] in
/-- From branch adjunction and an unrestricted residue witness, obtain one fixed Frobenius
power and a nonzero vector on which all regular sums of the computed matrices act by
their boundary values. The hypotheses on the branch carry no matrix or test-row data. -/
theorem exists_common_pin_of_adjunction_of_witness
    (B : Module.Basis β (ZMod p) k) (G P : AddMonoidAlgebra k (Option ι → ℤ)) (S L : ℕ)
    (e : BranchEvaluation k κ⸨X⸩ ι) (η₀ : κ⸨X⸩)
    (hG : ∀ m ∈ G.coeff.support, ∀ i, 0 ≤ m i ∧ m i ≤ S)
    (hP : Ordinary P)
    (hadj : ∀ u V, Ordinary V → e.evaluate (extract p u (V * G ^ (p ^ u - 1))) * η₀ =
      Cslib.ForMathlib.LaurentSeries.cartier p u (e.evaluate V * η₀))
    (hw : Cslib.ForMathlib.LaurentSeries.tracedResidue p (e.evaluate P * η₀) ≠ 0) :
    ∃ u : ℕ, (∀ x : k, x ^ p ^ u = x) ∧
      p ^ u ≤ testPowerLimit B e η₀ (4 * (L + S + 2)) ∧
      residueVector (H := 4 * (L + S + 2)) B e.evaluate η₀ ≠ 0 ∧
      ∀ {α : Type*} (s : Finset α) (a : α → k) (μ : α → Option ι → ℤ) (z : ZMod p),
        (∀ c ∈ s, ∀ i, 0 ≤ μ c i ∧ μ c i ≤ L) →
        (1 : WithTop ℤ) ≤ ((∑ c ∈ s, e.evaluate (single (μ c) (a c))) -
          HahnSeries.C (algebraMap (ZMod p) κ z)).orderTop →
        (∑ c ∈ s, transition B u (4 * (L + S + 2)) (a c) (μ c) G) *ᵥ
          residueVector B e.evaluate η₀ = z • residueVector B e.evaluate η₀ := by
  classical
  let _ : Fintype k := Fintype.ofEquiv (β → ZMod p) B.equivFun.symm.toEquiv
  obtain ⟨u, hq, hbound, hfix, hpole⟩ := exists_frobenius_over_poles (k := k) (p := p)
    (fun i : Index ι β (4 * (L + S + 2)) => e.evaluate (testMonomial B i) * η₀)
  refine ⟨u, hfix, ?_, ?_, ?_⟩
  · unfold testPowerLimit
    rw [Nat.card_eq_fintype_card,
      Subsingleton.elim (Fintype.ofFinite β) (inferInstance : Fintype β)]
    exact hbound
  · exact residueVector_ne_zero_of_witness B P G S (4 * (L + S + 2)) (by omega)
      (by omega) e.evaluate η₀ hP hG (fun v => hadj v P hP) hw
  · intro α s a μ z hμ hz
    exact sum_transition_mulVec_of_adjunction B u s a μ G S L e η₀ z hq hG hμ (hadj u) hpole hz

end Cslib.CartierRow
