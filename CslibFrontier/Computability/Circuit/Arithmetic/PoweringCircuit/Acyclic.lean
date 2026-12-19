/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Structure
public import Mathlib.Data.Fin.Tuple.Sort

import CslibFrontier.Foundations.Data.List.FoldMax

/-!
# Topological compilation of rank-acyclic DAGs into `PoweringCircuit`

Compiles an arbitrary powering DAG on `Fin m` equipped with a strict topological ranking
`rank : Fin m → ℕ` (strictly decreasing along every incoming wire) into a topologically ordered
`Cslib.Circuits.Arithmetic.PoweringCircuit` via `Tuple.sort rank`, preserving wire count, gate
counts, effective fan-in, and exact polynomial semantics, while bounding circuit depth by `rank`.
-/

public section

namespace Cslib.Circuits.Arithmetic

namespace PoweringCircuit

universe u v w

variable {R : Type u} {σ : Type v}

/-- Under `Tuple.sort rank`, a strictly smaller rank maps to a strictly earlier index. -/
theorem sort_symm_lt_of_rank_lt {m : ℕ} (rank : Fin m → ℕ) {u k : Fin m}
    (h : rank u < rank (Tuple.sort rank k)) : ((Tuple.sort rank).symm u).val < k.val := by
  by_contra hle
  have hmono := Tuple.monotone_sort rank (Nat.not_lt.mp hle : k ≤ (Tuple.sort rank).symm u)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
  omega

/-- Compile an arbitrary powering DAG on `Fin m` with a strict topological ranking
`rank : Fin m → ℕ` (decreasing strictly along every incoming wire) into a topologically ordered
`PoweringCircuit` by sorting vertices along `Tuple.sort rank`. -/
@[expose] def ofAcyclic (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v) :
    PoweringCircuit R σ where
  numNodes := m
  gates k :=
    (gates (Tuple.sort rank k)).reindex (Tuple.sort rank).symm fun u hu =>
      sort_symm_lt_of_rank_lt rank (hacyclic (Tuple.sort rank k) u hu)
  output := (Tuple.sort rank).symm output

private theorem card_filter_sort_eq {m : ℕ} (rank : Fin m → ℕ) (p : Fin m → Bool) :
    (Finset.univ.filter fun k : Fin m => p (Tuple.sort rank k)).card =
      (Finset.univ.filter fun v : Fin m => p v).card := by
  simpa only [Finset.card_filter] using
    Equiv.sum_comp (Tuple.sort rank) fun v => if p v = true then 1 else 0

section Measures

variable (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
  (rank : Fin m → ℕ)
  (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v)

@[simp] theorem numNodes_ofAcyclic : (ofAcyclic m gates output rank hacyclic).numNodes = m := rfl

@[simp] theorem output_ofAcyclic :
    (ofAcyclic m gates output rank hacyclic).output = (Tuple.sort rank).symm output := rfl

theorem wireCount_ofAcyclic :
    (ofAcyclic m gates output rank hacyclic).wireCount = ∑ v : Fin m, (gates v).wireCount := by
  simp only [wireCount_eq, ofAcyclic, PoweringGate.wireCount_reindex]
  exact Equiv.sum_comp (Tuple.sort rank) fun v => (gates v).wireCount

theorem internalGateCount_ofAcyclic :
    (ofAcyclic m gates output rank hacyclic).internalGateCount =
      (Finset.univ.filter fun v : Fin m => (gates v).isInternal).card := by
  simp only [internalGateCount_eq, ofAcyclic, PoweringGate.isInternal_reindex]
  exact card_filter_sort_eq rank fun v => (gates v).isInternal

theorem nonSumGateCount_ofAcyclic :
    (ofAcyclic m gates output rank hacyclic).nonSumGateCount =
      (Finset.univ.filter fun v : Fin m => (gates v).isProdPow).card := by
  simp only [nonSumGateCount_eq, ofAcyclic, PoweringGate.isProdPow_reindex]
  exact card_filter_sort_eq rank fun v => (gates v).isProdPow

theorem nonAddSize_ofAcyclic :
    (ofAcyclic m gates output rank hacyclic).nonAddSize =
      (Finset.univ.filter fun v : Fin m => !(gates v).isSum).card := by
  simp only [nonAddSize_eq, ofAcyclic, PoweringGate.isSum_reindex]
  exact card_filter_sort_eq rank fun v => !(gates v).isSum

theorem altFanIn_ofAcyclic :
    (ofAcyclic m gates output rank hacyclic).altFanIn =
      Finset.univ.sup fun v : Fin m => (gates v).effFanIn := by
  simp only [altFanIn_eq, ofAcyclic, PoweringGate.effFanIn_reindex]
  conv_rhs => rw [← Finset.image_univ_of_surjective (Tuple.sort rank).surjective, Finset.sup_image]
  rfl

/-- If every internal gate has positive rank (`1 ≤ rank v`), then node depth in `ofAcyclic` is at
most `rank`. -/
theorem nodeDepth_ofAcyclic_le_rank
    (hpos : ∀ v : Fin m, (gates v).isInternal = true → 1 ≤ rank v) (k : Fin m) :
    (ofAcyclic m gates output rank hacyclic).nodeDepth k ≤ rank (Tuple.sort rank k) := by
  set C := ofAcyclic m gates output rank hacyclic
  change C.nodeDepth k ≤ rank (Tuple.sort rank k)
  induction k using C.node_induction with
  | step k ih =>
    have hw : ∀ j ∈ (C.gates k).wireTargets,
        C.nodeDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ ≤ rank (Tuple.sort rank k) - 1 := by
      intro j hj
      obtain ⟨u, hu, hju⟩ := PoweringGate.exists_mem_wireTargets_of_mem_reindex _ _ _ hj
      have hlt := hacyclic (Tuple.sort rank k) u hu
      have hih : C.nodeDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ ≤ rank u :=
        (ih j).trans_eq (congrArg rank
          ((congrArg (Tuple.sort rank) (Fin.ext hju.symm)).trans (Equiv.apply_symm_apply _ _)))
      omega
    have h1 : (C.gates k).isInternal = true → 1 ≤ rank (Tuple.sort rank k) :=
      fun h => hpos _ (by simpa [C, ofAcyclic] using h)
    cases hk : C.gates k with
    | const _ => simp [C.nodeDepth_const hk]
    | var _ => simp [C.nodeDepth_var hk]
    | sum _ _ =>
      rw [C.nodeDepth_sum hk]
      exact Nat.add_le_of_le_sub (h1 (by simp [hk])) <|
        (List.foldr_map_max_le_iff _).mpr fun p hp =>
          hw p.fst (by simp [hk, List.mem_map_of_mem hp])
    | prodPow _ _ =>
      rw [C.nodeDepth_prodPow hk]
      exact Nat.add_le_of_le_sub (h1 (by simp [hk])) <|
        (List.foldr_map_max_le_iff _).mpr fun p hp =>
          hw p.fst (by simp [hk, List.mem_map_of_mem hp])

/-- Circuit depth of `ofAcyclic` is bounded by `rank output` when internal gates have rank `≥ 1`. -/
theorem depth_ofAcyclic_le_rank
    (hpos : ∀ v : Fin m, (gates v).isInternal = true → 1 ≤ rank v) :
    (ofAcyclic m gates output rank hacyclic).depth ≤ rank output := by
  simpa [depth_eq, output_ofAcyclic] using
    nodeDepth_ofAcyclic_le_rank m gates output rank hacyclic hpos ((Tuple.sort rank).symm output)

end Measures

/-- Any valuation `val : Fin m → A` satisfying the local gate equations of an acyclic DAG agrees
with `evalNodeWith` on `ofAcyclic` at every sorted node. -/
theorem evalNodeWith_ofAcyclic_of_forall {A : Type w} [CommSemiring A] (constMap : R → A)
    (varMap : σ → A) (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
    (rank : Fin m → ℕ)
    (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v)
    (val : Fin m → A)
    (hval : ∀ v : Fin m, val v = (gates v).evalWith constMap varMap val) (k : Fin m) :
    (ofAcyclic m gates output rank hacyclic).evalNodeWith constMap varMap k =
      val (Tuple.sort rank k) := by
  induction k using (ofAcyclic m gates output rank hacyclic).node_induction with
  | step k ih =>
    rw [evalNodeWith_eq]
    change ((gates (Tuple.sort rank k)).reindex (Tuple.sort rank).symm _).evalWith
      constMap varMap _ = val (Tuple.sort rank k)
    rw [PoweringGate.evalWith_reindex _ constMap varMap _ _ _ val, ← hval]
    intro u hu
    have hlt := sort_symm_lt_of_rank_lt rank (hacyclic (Tuple.sort rank k) u hu)
    exact (ih ⟨((Tuple.sort rank).symm u).val, hlt⟩).trans
      (congrArg val
        ((congrArg (Tuple.sort rank) (Fin.ext rfl)).trans (Equiv.apply_symm_apply _ _)))

section Eval

variable [CommSemiring R] (m : ℕ) (gates : Fin m → PoweringGate R σ m) (output : Fin m)
  (rank : Fin m → ℕ)
  (hacyclic : ∀ v : Fin m, ∀ u ∈ (gates v).wireTargets, rank u < rank v)

/-- Any formal polynomial valuation satisfying the local gate equations of an acyclic DAG evaluates
at `output` to `(ofAcyclic ...).eval`. -/
theorem eval_ofAcyclic_of_forall (val : Fin m → MvPolynomial σ R)
    (hval : ∀ v : Fin m, val v = (gates v).evalWith MvPolynomial.C MvPolynomial.X val) :
    (ofAcyclic m gates output rank hacyclic).eval = val output := by
  rw [eval_eq, ← MvPolynomial.eval₂_eta ((ofAcyclic m gates output rank hacyclic).evalNode _),
    eval₂_evalNode, output_ofAcyclic,
    evalNodeWith_ofAcyclic_of_forall MvPolynomial.C MvPolynomial.X m gates output rank
      hacyclic val hval ((Tuple.sort rank).symm output),
    Equiv.apply_symm_apply]

/-- Conversely, evaluating `ofAcyclic` back through `(Tuple.sort rank).symm` satisfies every local
gate equation of the original acyclic DAG. -/
theorem evalNode_ofAcyclic_eq (v : Fin m) :
    (ofAcyclic m gates output rank hacyclic).evalNode ((Tuple.sort rank).symm v) =
      (gates v).evalWith MvPolynomial.C MvPolynomial.X
        (fun u =>
          (ofAcyclic m gates output rank hacyclic).evalNode ((Tuple.sort rank).symm u)) := by
  set C := ofAcyclic m gates output rank hacyclic
  set k := (Tuple.sort rank).symm v
  rw [C.evalNode_eq k]
  change ((gates (Tuple.sort rank k)).reindex (Tuple.sort rank).symm _).evalWith
      MvPolynomial.C MvPolynomial.X _ = _
  rw [PoweringGate.evalWith_reindex _ MvPolynomial.C MvPolynomial.X _ _ _
    (fun u => C.evalNode ((Tuple.sort rank).symm u)) (fun _ _ => rfl),
    Equiv.apply_symm_apply]

end Eval

end PoweringCircuit

end Cslib.Circuits.Arithmetic
