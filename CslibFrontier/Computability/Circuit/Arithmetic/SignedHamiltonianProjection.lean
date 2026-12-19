/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SignedCountingPolynomial
public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
import CslibFrontier.Computability.Circuit.Arithmetic.SparseCompleteness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.UniformSignedReplay
import CslibFrontier.Computability.Circuit.Pi

/-!
# Hamiltonian-cycle projection of the signed universal polynomial

The signed projection step of [OpenAI2026HamiltonianPermanent, Section 19] starts
from a circuit that reads an input word and the replay bits. Its outputs test for
a nonzero verdict and for a negative verdict. We add two selectors per input bit,
give the negative flag weight minus one, and apply the Hamiltonian-cycle gadget.

## Main results

* `exists_hamiltonian_projection_of_verdict_circuit` gives a single labelled graph
  valid over every commutative ring. Each variable and the negative label appear
  on exactly one arc. The construction of the verdict circuit is separate (#8623).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Turing.MultiTapeTM.Universal.Signed

open Cslib.Circuits MvPolynomial

/-- Summing the signed replay weights and the selected input variables over one concatenated
Boolean input yields the whole polynomial, over every coefficient ring. -/
private theorem sum_signedWordVerdict_mul_variables (R : Type*) [CommRing R] (n : ℕ) :
    (∑ g : Fin (n + n ^ 100) → Bool,
      C ((signedWordVerdict (List.ofFn (g ∘ Fin.castAdd (n ^ 100)))
        (List.ofFn (g ∘ Fin.natAdd n)) : ℤ) : R) *
        ∏ i, (X (i, g (Fin.castAdd (n ^ 100) i)) : MvPolynomial (Fin n × Bool) R)) =
      MvPolynomial.map (Int.castRingHom R) (polynomial n) := by
  rw [map_polynomial_eq_sum_word_products,
    ← (Fin.appendEquiv (α := Bool) n (n ^ 100)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.appendEquiv_apply, Function.comp_def, Fin.append_left, Fin.append_right]
  rw [← Finset.sum_mul, ← map_sum, ← Int.cast_sum, sum_signedWordVerdict, universalCount,
    List.length_ofFn]

private def selector {n t : ℕ} (ib : Fin n × Bool) :
    Circuit (fullSignature 2 Bool) (n + t) 1 :=
  Circuit.oneGate (.fn (fun z => decide (z 0 = ib.2))) (fun _ => Fin.castAdd t ib.1)

private theorem prod_selected_variables {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → Bool) :
    (∏ v : Fin n × Bool, if x v.1 = v.2 then (X v : MvPolynomial (Fin n × Bool) R) else 1) =
      ∏ i, X (i, x i) := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  cases hi : x i <;> simp [hi]

/-- A Boolean circuit with acceptance and negative-verdict outputs yields a Hamiltonian-cycle
projection onto the signed universal polynomial. The extra selectors cost two gates per input
position. The same graph labels work over every commutative ring. -/
theorem exists_hamiltonian_projection_of_verdict_circuit {n : ℕ}
    (C₀ : Circuit (fullSignature 2 Bool) (n + n ^ 100) 2)
    (hC : ∀ g,
      let z := signedWordVerdict (List.ofFn (g ∘ Fin.castAdd (n ^ 100)))
        (List.ofFn (g ∘ Fin.natAdd n))
      C₀.eval fullInterpretation g 0 = decide (z ≠ .zero) ∧
      C₀.eval fullInterpretation g 1 = decide (z = .neg)) :
    ∃ m ≤ 148 * (C₀.size + 2 * n + (n + n ^ 100) + (2 * n + 1) + 1),
      ∃ lab : Fin m → Fin m → Option (Fin n × Bool) ⊕ Bool,
        (∀ j, ∃! pq : Fin m × Fin m, lab pq.1 pq.2 = .inl j) ∧
        ∀ (R : Type*) [CommRing R],
          (Matrix.of fun i j => Sum.elim (Option.elim' (-1) X)
            (fun b => if b then 1 else 0) (lab i j)).hamiltonianCycleSum =
            MvPolynomial.map (Int.castRingHom R) (polynomial n) := by
  classical
  let I := Fin n × Bool
  let k := Fintype.card I
  let e := Fintype.equivFin I
  let q := n ^ 100
  let bits : Circuit (fullSignature 2 Bool) (n + q) k :=
    Circuit.pi fun i => selector (e.symm i)
  let order : Fin (k + 1 + 1) → Fin (2 + k) :=
    Fin.cases (Fin.castAdd k 0) (Fin.cases (Fin.castAdd k 1) (Fin.natAdd 2))
  let D := (Circuit.wiring (fullSignature 2 Bool) order).comp (C₀.append bits)
  let key : Fin (k + 1) ≃ Option I :=
    (finSuccEquiv k).trans (Equiv.optionCongr e.symm)
  have hk : k = 2 * n := by simp [k, I, Nat.mul_comm]
  have hsel (i : Fin k) : (selector (t := q) (e.symm i)).size = 1 := rfl
  have hsize : D.size = C₀.size + k := by simp [D, bits, hsel]
  obtain ⟨m, hm, lab, hun, hval⟩ := D.exists_hamiltonianCycleSum_labels
  let relabel := Equiv.sumCongr key (Equiv.refl Bool)
  let labels (i j : Fin m) := relabel (lab i j)
  refine ⟨m, ?_, labels, ?_, fun R _ => ?_⟩
  · simpa only [hsize, hk, q] using hm
  · intro j
    simp only [labels, ← relabel.eq_symm_apply]
    exact hun (key.symm j)
  let weight (l : Fin (k + 1)) : MvPolynomial I R := Option.elim' (-1) X (key l)
  have hmat : (Matrix.of fun i j => Sum.elim (Option.elim' (-1) X)
      (fun b => if b then 1 else 0) (labels i j) : Matrix (Fin m) (Fin m) (MvPolynomial I R)) =
      Matrix.of fun i j => Sum.elim weight (fun b => if b then 1 else 0) (lab i j) := by
    ext i j : 1
    simp only [Matrix.of_apply, labels, relabel, Equiv.sumCongr_apply]
    cases lab i j <;> rfl
  rw [hmat, hval, ← sum_signedWordVerdict_mul_variables]
  apply Finset.sum_congr rfl
  intro g _
  let x := g ∘ Fin.castAdd q
  let z := signedWordVerdict (List.ofFn x) (List.ofFn (g ∘ Fin.natAdd n))
  obtain ⟨ha, hn⟩ := hC g
  have hac : D.eval fullInterpretation g 0 = decide (z ≠ .zero) := by
    simpa [D, order] using ha
  have hneg : D.eval fullInterpretation g (0 : Fin (k + 1)).succ = decide (z = .neg) := by
    simpa only [D, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, order,
      Fin.cases_succ, Fin.cases_zero, Circuit.eval_append, Fin.append_left] using hn
  have hbit (i : Fin k) : D.eval fullInterpretation g i.succ.succ =
      decide (x (e.symm i).1 = (e.symm i).2) := by
    simp only [D, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply, order,
      Fin.cases_succ, Circuit.eval_append, Fin.append_right, bits, Circuit.eval_pi]
    rfl
  rw [hac, Fin.prod_univ_succ, hneg]
  simp only [hbit, decide_eq_true_eq, weight, key, Equiv.trans_apply, finSuccEquiv_zero,
    finSuccEquiv_succ, Equiv.optionCongr_apply, Option.map_none, Option.map_some, Option.elim']
  rw [← e.prod_comp]
  simp only [Equiv.symm_apply_apply]
  rw [prod_selected_variables]
  change _ = C ((z : ℤ) : R) * ∏ i, X (i, x i)
  cases z <;> simp

end Turing.MultiTapeTM.Universal.Signed
