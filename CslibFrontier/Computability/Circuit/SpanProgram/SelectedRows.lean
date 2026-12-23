/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.BigOperators
import CslibFrontier.Computability.Circuit.LinearSolve
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# A circuit for span membership with input-selected rows

Fix a matrix, a target vector and a map assigning each row to an input.
A nonzero input enables every row assigned to it. Zero out the disabled rows
and prepend the negative target as a column of the transposed matrix. A kernel
vector with leading entry one gives a representation of the target. The
prescribed-entry elimination circuit tests whether such a vector exists.

`exists_full_selected_rows` counts gates of the full binary basis over the field.
The matrix and target are hardwired, and input ports may repeat.
-/

public section

namespace Cslib.Circuits

open Cslib.LinearAlgebra Synthesis
open scoped Matrix

variable {F : Type*} [Field F] [DecidableEq F] {n r d : ℕ}

/-- Column zero carries the negative target. Other columns are the selected rows. -/
private def augmented (A : Fin r → Fin d → F) (v : Fin d → F) (port : Fin r → Fin n)
    (x : Fin n → F) : Matrix (Fin d) (Fin (r + 1)) F :=
  fun j => Fin.cons (-v j) (fun i => if x (port i) ≠ 0 then A i j else 0)

private theorem selected_iff (A : Fin r → Fin d → F) (v : Fin d → F)
    (port : Fin r → Fin n) (x : Fin n → F) :
    kernelVecAt (augmented A v port x) 0 0 ≠ 0 ↔
      ∃ w : Fin r → F, (∀ i, w i ≠ 0 → x (port i) ≠ 0) ∧ ∑ i, w i • A i = v := by
  let B := augmented A v port x
  have normalized (z : Fin (r + 1) → F) (hz : z 0 = 1) :
      B *ᵥ z = 0 ↔ ∑ i, (if x (port i) ≠ 0 then z i.succ else 0) • A i = v := by
    simp only [funext_iff, B, augmented, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, hz, mul_one, Pi.zero_apply, neg_add_eq_sub, sub_eq_zero,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero, mul_comm]
  constructor
  · intro h
    have one := (kernelVecAt_apply_self_eq_one_iff B 0).mpr ⟨_, mulVec_kernelVecAt B 0, h⟩
    refine ⟨_, ?_, (normalized _ one).mp (mulVec_kernelVecAt B 0)⟩
    intro i hi
    by_contra off
    simp [off] at hi
  · rintro ⟨w, active, sum⟩
    have hk : B *ᵥ Fin.cons 1 w = 0 := by
      apply (normalized _ (by simp)).mpr
      rw [← sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.cons_succ]
      by_cases on : x (port i) ≠ 0
      · rw [ite_eq_left on]
      · rw [ite_eq_right on, not_ne_iff.mp (mt (active i) on)]
    exact ne_of_eq_of_ne ((kernelVecAt_apply_self_eq_one_iff B 0).mpr
      ⟨_, hk, by simp⟩) one_ne_zero

omit [DecidableEq F] in
/-- **Span membership for selected rows.** The circuit outputs a nonzero value exactly
when the fixed target is a linear combination of rows enabled by nonzero input values.
Its size counts full binary field gates, including constants. -/
theorem exists_full_selected_rows (A : Fin r → Fin d → F) (v : Fin d → F)
    (port : Fin r → Fin n) :
    ∃ c : Circuit (fullSignature 2 F) n 1, c.size ≤ 100 * (r + d + 1) ^ 3 ∧
      ∀ x : Fin n → F, c.eval fullInterpretation x 0 ≠ 0 ↔
        ∃ w : Fin r → F, (∀ i, w i ≠ 0 → x (port i) ≠ 0) ∧ ∑ i, w i • A i = v := by
  classical
  let B (j : Fin d) (k : Fin (r + 1)) (x : Fin n → F) := augmented A v port x j k
  have entries := family (I := fullInterpretation (k := 2)) (s := inputs n)
    (fun jk : Fin d × Fin (r + 1) => B jk.1 jk.2) (fun _ => 1) fun ⟨j, k⟩ => by
      refine Fin.cases ?_ (fun i => ?_) k
      · exact full_const (-v j)
      · exact full_unary (f := fun x => x (port i)) (fun a => if a ≠ 0 then A i j else 0)
          ⟨port i, rfl⟩
  have solve := entries.trans (full_kernelVecAt (s := inputs n ∪
    Set.range (fun jk : Fin d × Fin (r + 1) => B jk.1 jk.2)) B
    (fun j k => Set.mem_union_right _ ⟨(j, k), rfl⟩) 0)
  have out : Synthesis (fullInterpretation (k := 2)) (inputs n)
      {fun x => kernelVecAt (augmented A v port x) 0 0} (100 * (r + d + 1) ^ 3) := by
    refine solve.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨0, rfl⟩) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul, mul_one, kernelVecCost]
    linarith only [Nat.zero_le r, Nat.zero_le d, Nat.zero_le (r * d), Nat.zero_le (r ^ 2),
      Nat.zero_le (d ^ 2), Nat.zero_le (r ^ 3), Nat.zero_le (d ^ 3),
      Nat.zero_le (r ^ 2 * d), Nat.zero_le (r * d ^ 2)]
  obtain ⟨c, hc, size⟩ := out.exists_circuit
  refine ⟨c, size, fun x => ?_⟩
  rw [hc x, single_apply]
  exact selected_iff A v port x

end Cslib.Circuits
