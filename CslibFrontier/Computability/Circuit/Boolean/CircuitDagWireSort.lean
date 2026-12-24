/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagRealizes
public import CslibFrontier.Computability.Circuit.Boolean.SortingTrace
public import CslibFrontier.Computability.Circuit.Boolean.WireExpr
import CslibFrontier.Computability.Circuit.Boolean.Sorting.StepEncoding

/-!
# Arithmetic wiring nodes for recursive bitonic stages

An arithmetic expression describes a wiring without listing each wire index.
The descriptions below agree with the same flat indices
used to generate the forward and reverse circuit codes.

## Main definitions

* The `DagWireMap WireExpr` instance evaluates an expression at the output wire number.
  The `DagSubstMap SubstExpr` instance does the same for substitution expressions.
* `DagSort.collectExpr` interleaves the control and payload segments of two circuits.
* `DagSort.selectExpr` selects two translated segments.

## Main results

* `Dag.realizes_collectWiring` and `Dag.realizes_select` certify the two segment maps.
* `DagSort.injective_eval_collectExpr`: interleaving the segments sends distinct positions to
  distinct wires.
* `DagSort.strictMono_selectExpr`: a selection whose control segment fits before the records
  preserves wire order. `DagSort.preimages_selectExpr_eq_nil_or`: the two selections of
  `bitonicSortTraceCircuit.unhalves` never read the same wire.
* `Dag.realizes_chainWiring`, `Dag.realizes_unchainWiring` and `Dag.realizes_unhalvesWiring`
  certify identity expressions at the different typed widths of these constructions.
-/

public section

namespace Cslib.Circuits.Boolean

open bitonicSortTraceCircuit WireExpr

/-- Use arithmetic wire expressions as the wire maps of a circuit DAG. -/
instance : DagWireMap WireExpr := ⟨WireExpr.eval⟩

/-- A wire expression maps a wire by evaluating it. -/
@[simp] theorem WireExpr.wire_eq_eval (f : WireExpr) (j : ℕ) :
    DagWireMap.wire f j = f.eval j := rfl

/-- Use arithmetic substitution expressions as the substitution maps of a circuit DAG. -/
instance : DagSubstMap SubstExpr := ⟨SubstExpr.eval⟩

/-- A substitution expression maps an output by evaluating it. -/
@[simp] theorem SubstExpr.subst_eq_eval (s : SubstExpr) (j : ℕ) :
    DagSubstMap.subst s j = s.eval j := rfl

namespace DagSort

/-- `collectWiring a b n m r`: left controls, right controls, left records, right records. -/
@[expose] def collectExpr (a b n r : ℕ) : WireExpr :=
  cond 0 (a * 2) idE (cond 0 (b * 2) (shiftE (a * 2 + n * r))
    (cond 0 (n * r) (shiftE (a * 2)) (shiftE (a * 2 + n * r + b * 2))))

/-- `select cs rs` for translations `cs c = α + c` and `rs e = β + e`. -/
@[expose] def selectExpr (a t r α β : ℕ) : WireExpr :=
  cond 0 (a * 2) (shiftE (α * 2)) (shiftE (t * 2 + β * r))

theorem nondeg_collectExpr (a b n r : ℕ) : (collectExpr a b n r).Nondeg := by
  simp [collectExpr, Nondeg]

theorem nondeg_selectExpr (a t r α β : ℕ) : (selectExpr a t r α β).Nondeg := by
  simp [selectExpr, Nondeg]

/-- Interleaving the two control and record segments sends distinct positions to distinct wires. -/
theorem injective_eval_collectExpr (a b n r : ℕ) :
    Function.Injective (collectExpr a b n r).eval := by
  intro x y hxy
  simp only [collectExpr, WireExpr.eval, Nat.mod_zero, one_mul] at hxy
  split_ifs at hxy <;> omega

/-- `selectExpr a t r α β` sends a control wire `i < a * 2` to `α * 2 + i` and a record wire to
`t * 2 + β * r + (i - a * 2)`. -/
theorem eval_selectExpr (a t r α β i : ℕ) :
    (selectExpr a t r α β).eval i =
      if i < a * 2 then α * 2 + i else t * 2 + β * r + (i - a * 2) := by
  simp only [selectExpr, WireExpr.eval, Nat.mod_zero, one_mul]
  split <;> omega

/-- A selection preserves wire order when its `a` controls, from control `α` on, lie among the
`t` controls (`α + a ≤ t`). -/
theorem strictMono_selectExpr {a t r α β : ℕ} (hle : α + a ≤ t) :
    StrictMono (selectExpr a t r α β).eval := by
  intro x y hxy
  rw [eval_selectExpr, eval_selectExpr]
  split_ifs <;> omega

/-- The two selections of `bitonicSortTraceCircuit.unhalves`, the first `a` controls with the
first `n` records and the last `b` controls with the last `n` records, never read the same wire:
one of them has no output reading `w`. -/
theorem preimages_selectExpr_eq_nil_or (a b n r w : ℕ) :
    (selectExpr a (a + b) r 0 0).preimages w (a * 2 + n * r) = [] ∨
      (selectExpr b (a + b) r a n).preimages w (b * 2 + n * r) = [] := by
  refine or_iff_not_imp_left.2 fun h => List.eq_nil_iff_forall_not_mem.2 fun j hj => ?_
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ h
  have h1 := WireExpr.mem_preimages.1 hi
  have h2 := WireExpr.mem_preimages.1 hj
  rw [eval_selectExpr] at h1 h2
  split_ifs at h1 h2 <;> omega

end DagSort

namespace Dag

open DagSort

variable {S F : Type*} [DagSubstMap S] [DagCodeFamily F] {D : Dag WireExpr S F} {i : ℕ}

/-- A translation node realizes a wiring that adds `b` to every wire number. -/
theorem realizes_wiring_shift {n m b : ℕ} (g : Fin m → Fin n) (hg : ∀ j, (g j).val = j.val + b)
    (h : D.nodes[i]? = some (.wire n m (shiftE b))) : D.Realizes i (Circuit.wiring signature g) :=
  realizes_wiring g h fun j => by
    change (shiftE b).eval _ = _
    simp [hg, Nat.add_comm]

/-- `chainWiring` is the identity on wire numbers. -/
theorem realizes_chainWiring {a b m r : ℕ}
    (h : D.nodes[i]? = some (.wire (a * 2 + (b * 2 + m * r)) ((a + b) * 2 + m * r) idE)) :
    D.Realizes i (Circuit.wiring signature (chainWiring a b m r)) :=
  realizes_wiring_shift (b := 0) _ (by simp [chain_val]) h

/-- `collectWiring` reorders controls and records by four translations. -/
theorem realizes_collectWiring {a b n m r : ℕ}
    (h : D.nodes[i]? = some (.wire (a * 2 + n * r + (b * 2 + m * r)) ((a + b) * 2 + (n + m) * r)
      (collectExpr a b n r))) :
    D.Realizes i (Circuit.wiring signature (collectWiring a b n m r)) := by
  refine realizes_wiring _ h fun j => ?_
  change (collectExpr a b n r).eval _ = _
  simp only [collect_val, collectExpr, WireExpr.eval, Nat.mod_zero, one_mul]
  split_ifs <;> omega

/-- `unchainWiring` is the identity on wire numbers. -/
theorem realizes_unchainWiring {a b n r : ℕ}
    (h : D.nodes[i]? = some (.wire ((a + b) * 2 + n * r) (a * 2) idE)) :
    D.Realizes i (Circuit.wiring signature (unchainWiring a b n r)) :=
  realizes_wiring_shift (b := 0) _ (by simp [unchain_val]) h

/-- `unhalvesWiring` is the identity on wire numbers. -/
theorem realizes_unhalvesWiring {n r : ℕ}
    (h : D.nodes[i]? = some (.wire (n * r + n * r) ((n + n) * r) idE)) :
    D.Realizes i (Circuit.wiring signature (unhalvesWiring n r)) :=
  realizes_wiring_shift (b := 0) _ (by simp [unhalves_val]) h

/-- `select cs rs` for translations `cs` and `rs` is a two-piece translation. -/
theorem realizes_select {a t n m r α β : ℕ} (cs : Fin a → Fin t) (rs : Fin n → Fin m)
    (hcs : ∀ c, (cs c).val = α + c.val) (hrs : ∀ e, (rs e).val = β + e.val)
    (h : D.nodes[i]? = some (.wire (t * 2 + m * r) (a * 2 + n * r) (selectExpr a t r α β))) :
    D.Realizes i (select (r := r) cs rs) := by
  unfold select Circuit.wiringOn
  refine realizes_wiring _ h fun j => ?_
  change (selectExpr a t r α β).eval _ = _
  simp only [Function.comp_apply, select_val hcs hrs, selectExpr, WireExpr.eval, Nat.mod_zero,
    one_mul]
  split <;> omega

end Dag

end Cslib.Circuits.Boolean
