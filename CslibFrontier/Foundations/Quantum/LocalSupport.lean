/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme

/-!
# Local operator support algebra on multi-qudit registers

This module collects shared algebraic properties of `Cslib.Quantum.ErrorCorrection.liftOp` and
`Cslib.Quantum.ErrorCorrection.IsSupportedOn` on `n`-qudit registers `QuditOp n q`:

* explicit entrywise multiplication of lifted operators on disjoint subsystems
  (`Cslib.Quantum.liftOp_mul_apply_of_disjoint`),
* commutativity and computational-basis diagonal factorization of disjoint-support operators
  (`Cslib.Quantum.isSupportedOn_comm_of_disjoint`,
  `Cslib.Quantum.isSupportedOn_mul_diag_of_disjoint`), and
* linear/algebraic closure and empty-support characterization of `IsSupportedOn`.

## Main results

* `Cslib.Quantum.liftOp_mul_apply_of_disjoint`: entrywise formula for
  `liftOp S A * liftOp T B` when `Disjoint S T`.
* `Cslib.Quantum.isSupportedOn_comm_of_disjoint`: operators supported on disjoint subsets commute.
* `Cslib.Quantum.isSupportedOn_mul_diag_of_disjoint`: `(A * B) x x = A x x * B x x` for
  disjoint-support operators.
* `Cslib.Quantum.isSupportedOn_zero`, `Cslib.Quantum.isSupportedOn_one`,
  `Cslib.Quantum.isSupportedOn_add`, `Cslib.Quantum.isSupportedOn_smul`,
  `Cslib.Quantum.isSupportedOn_neg`, `Cslib.Quantum.isSupportedOn_sum`: linear and unit closure of
  `IsSupportedOn S`.
* `Cslib.Quantum.isSupportedOn_empty_exists_smul`: operators supported on `∅` are scalar multiples
  of the identity.
-/

public section

namespace Cslib.Quantum

open Matrix Finset Cslib.Quantum.ErrorCorrection

variable {n q : ℕ}

/-- Explicit matrix entries of the product `liftOp S A * liftOp T B` on disjoint supports `S, T`. -/
theorem liftOp_mul_apply_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    (A : Matrix (S → Fin q) (S → Fin q) ℂ) (B : Matrix (T → Fin q) (T → Fin q) ℂ)
    (x y : QuditConfig n q) :
    (liftOp S A * liftOp T B) x y =
      if ∀ i, i ∉ S ∪ T → x i = y i then
        A (fun i => x i.val) (fun i => y i.val) * B (fun i => x i.val) (fun i => y i.val)
      else 0 := by
  simp only [Matrix.mul_apply, liftOp_apply]
  by_cases hout : ∀ i, i ∉ S ∪ T → x i = y i
  · rw [ite_eq_left hout]
    let z₀ : QuditConfig n q := fun i => if i ∈ S then y i else x i
    rw [Finset.sum_eq_single z₀ (fun z _ hne => by
      by_cases hS : ∀ i, i ∉ S → x i = z i
      · have hT : ¬ ∀ i, i ∉ T → z i = y i := fun hT => hne <| funext fun i => by
          by_cases hiS : i ∈ S
          · simpa [z₀, hiS] using hT i (Finset.disjoint_left.mp hST hiS)
          · simpa [z₀, hiS] using (hS i hiS).symm
        simp [hT]
      · simp [hS]) (by simp)]
    have hS : ∀ i, i ∉ S → x i = z₀ i := fun i hi => by simp [z₀, hi]
    have hT : ∀ i, i ∉ T → z₀ i = y i := fun i hiT => by
      by_cases hiS : i ∈ S
      · simp [z₀, hiS]
      · simp [z₀, hiS, hout i (by simp [hiS, hiT])]
    rw [ite_eq_left hS, ite_eq_left hT]
    exact congrArg₂ (· * ·)
      (congrArg (A _) (funext fun i => by simp [z₀, i.property]))
      (congrArg (fun f => B f _)
        (funext fun i => by simp [z₀, Finset.disjoint_right.mp hST i.property]))
  · rw [ite_eq_right hout]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hS : ∀ i, i ∉ S → x i = z i
    · have hT : ¬ ∀ i, i ∉ T → z i = y i := fun hT => hout fun i hiU =>
        (hS i fun h => hiU (mem_union_left T h)).trans (hT i fun h => hiU (mem_union_right S h))
      simp [hT]
    · simp [hS]

/-- Operators supported on disjoint subsets of qudits commute. -/
theorem isSupportedOn_comm_of_disjoint {S T : Finset (Fin n)} (hST : Disjoint S T)
    {A B : QuditOp n q} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) :
    A * B = B * A := by
  obtain ⟨A₀, rfl⟩ := hA
  obtain ⟨B₀, rfl⟩ := hB
  ext x y
  rw [liftOp_mul_apply_of_disjoint hST, liftOp_mul_apply_of_disjoint hST.symm,
    Finset.union_comm T S, mul_comm]

/-- Diagonal entries of products of disjoint-support qudit operators factorize on computational
basis states: `(A * B) x x = A x x * B x x`. -/
theorem isSupportedOn_mul_diag_of_disjoint {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    {A B : QuditOp n q} (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) (x : QuditConfig n q) :
    (A * B) x x = A x x * B x x := by
  obtain ⟨A₀, rfl⟩ := hA
  obtain ⟨B₀, rfl⟩ := hB
  simp only [liftOp_mul_apply_of_disjoint hdisj, liftOp_apply, implies_true, ↓reduceIte]

theorem isSupportedOn_zero (S : Finset (Fin n)) : IsSupportedOn S (0 : QuditOp n q) :=
  ⟨0, by ext x y; simp [liftOp_apply]⟩

theorem isSupportedOn_one (S : Finset (Fin n)) : IsSupportedOn S (1 : QuditOp n q) :=
  ⟨1, (liftOp_one S).symm⟩

theorem isSupportedOn_add {S : Finset (Fin n)} {A B : QuditOp n q}
    (hA : IsSupportedOn S A) (hB : IsSupportedOn S B) :
    IsSupportedOn S (A + B) :=
  match hA, hB with
  | ⟨A₀, hA⟩, ⟨B₀, hB⟩ => ⟨A₀ + B₀, by rw [liftOp_add, hA, hB]⟩

theorem isSupportedOn_smul {S : Finset (Fin n)} (c : ℂ) {A : QuditOp n q}
    (hA : IsSupportedOn S A) :
    IsSupportedOn S (c • A) :=
  match hA with
  | ⟨A₀, hA⟩ => ⟨c • A₀, by rw [liftOp_smul, hA]⟩

theorem isSupportedOn_neg {S : Finset (Fin n)} {A : QuditOp n q}
    (hA : IsSupportedOn S A) :
    IsSupportedOn S (-A) := by
  simpa only [neg_one_smul] using isSupportedOn_smul (-1 : ℂ) hA

theorem isSupportedOn_sum {α : Type*} (s : Finset α) (S : Finset (Fin n))
    (f : α → QuditOp n q) (hf : ∀ a ∈ s, IsSupportedOn S (f a)) :
    IsSupportedOn S (∑ a ∈ s, f a) :=
  Finset.sum_induction f (IsSupportedOn S) (fun _ _ => isSupportedOn_add) (isSupportedOn_zero S) hf

/-- An operator supported on the empty set of sites is a scalar multiple of the identity. -/
theorem isSupportedOn_empty_exists_smul {A : QuditOp n q}
    (hA : IsSupportedOn (∅ : Finset (Fin n)) A) :
    ∃ c : ℂ, A = c • (1 : QuditOp n q) := by
  obtain ⟨A₀, rfl⟩ := hA
  let emp : (∅ : Finset (Fin n)) → Fin q := fun i => (notMem_empty i.val i.property).elim
  refine ⟨A₀ emp emp, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [liftOp_apply, show (fun i : (∅ : Finset (Fin n)) => x i.val) = emp from funext fun i =>
      (notMem_empty i.val i.property).elim]
  · simp [liftOp_apply, hxy, show ¬ ∀ i, x i = y i from fun h => hxy (funext h)]

end Cslib.Quantum
