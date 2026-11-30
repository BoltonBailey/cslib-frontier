/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Circuit.Rectifier.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Arithmetic Circuits over OR, SUM, and XOR

This module defines directed acyclic linear circuits (`LinearCircuit`) operating over three
standard linear gate models (`CircuitModel`: Boolean `OR`, nonnegative integer `SUM`, and modulo-2
`XOR`), exact directed path-count semantics (`LinearCircuit.numPaths`), algebraic gate evaluation
(`evalOR`, `evalSUM`, `evalXOR`), matrix computation (`Computes`), equivalence between DAG
`OR`-circuits and rectifier circuits (`Cslib.Circuits.RectifierCircuit`), and depth-1 direct
implementations.

## Main definitions

* `Cslib.Circuits.Linear.CircuitModel`: Boolean `OR`, integer `SUM`, and
  `GF(2)` `XOR` circuit models.
* `Cslib.Circuits.Linear.LinearCircuit`: finite DAG with disjoint injective
  zero-in-degree input poles, injective output poles, and a topological rank.
* `Cslib.Circuits.Linear.LinearCircuit.numPaths`: directed path counts.
* `Cslib.Circuits.Linear.LinearCircuit.evalOR`, `evalSUM`, `evalXOR`:
  algebraic gate evaluations.
* `Cslib.Circuits.Linear.LinearCircuit.Computes`: matrix computation in each
  model.
* `Cslib.Circuits.Linear.boolMul`, `xorMul`: Boolean and `GF(2)` matrix
  products.

## Main results

* `Cslib.Circuits.Linear.LinearCircuit.evalOR_eq`, `evalSUM_eq`, `evalXOR_eq`:
  gate evaluation equals the path-count linear transformation.
* `Cslib.Circuits.Linear.LinearCircuit.computes_or_iff_rectifier`:
  comparison of the `OR` path-count predicate and `Cslib.Circuits.RectifierCircuit.Computes` on
  the same underlying graph.
* `Cslib.Circuits.Linear.LinearCircuit.Computes.toOR`, `Computes.toXOR`:
  every `SUM`-circuit directly yields equivalent `OR`- and `XOR`-circuits of the same size.
* `Cslib.Circuits.Linear.LinearCircuit.computes_direct`: every Boolean
  matrix `A` has a depth-1 circuit of size `boolMatrixWeight A` in all three models.
-/

public section

namespace Cslib.Circuits.Linear

open Finset Function
open scoped Matrix
open Cslib (boolMatrixWeight)
open Cslib.Circuits (RectifierCircuit)

/-- The three linear circuit models for Boolean matrices: Boolean `OR`, nonnegative integer `SUM`,
and modulo-2 `XOR`. -/
inductive CircuitModel where
  /-- Monotone `OR`-circuits over the Boolean semiring `({0, 1}, ∨, ∧)`. -/
  | or
  /-- Monotone cancellation-free `SUM`-circuits over `(ℕ, +, ·)`. -/
  | sum
  /-- Non-monotone `XOR`-circuits over `GF(2)`. -/
  | xor
  deriving DecidableEq, Repr

/-- Boolean matrix product `(B ⊙ A) i j = ⋁_k (B i k ∧ A k j)`. -/
def boolMul {α β γ : Type*} [Fintype γ] (B : Matrix α γ Bool) (A : Matrix γ β Bool) :
    Matrix α β Bool :=
  Matrix.of fun i j => decide (∃ k : γ, B i k = true ∧ A k j = true)

theorem boolMul_apply {α β γ : Type*} [Fintype γ] (B : Matrix α γ Bool) (A : Matrix γ β Bool)
    (i : α) (j : β) :
    boolMul B A i j = true ↔ ∃ k : γ, B i k = true ∧ A k j = true := by
  simp only [boolMul, Matrix.of_apply, decide_eq_true_eq]

/-- Convert a Boolean matrix to a `ZMod 2` matrix. -/
def toZMod2 {α β : Type*} (A : Matrix α β Bool) : Matrix α β (ZMod 2) :=
  A.map fun b => if b then 1 else 0

/-- Convert a `ZMod 2` matrix back to a Boolean matrix (`1 ↦ true`, `0 ↦ false`). -/
def ofZMod2 {α β : Type*} (A : Matrix α β (ZMod 2)) : Matrix α β Bool :=
  A.map fun x => decide (x = 1)

@[simp] theorem toZMod2_apply {α β : Type*} (A : Matrix α β Bool) (i : α) (j : β) :
    toZMod2 A i j = if A i j then 1 else 0 := by
  simp only [toZMod2, Matrix.map_apply]

@[simp] theorem ofZMod2_apply {α β : Type*} (A : Matrix α β (ZMod 2)) (i : α) (j : β) :
    ofZMod2 A i j = decide (A i j = 1) := by
  simp only [ofZMod2, Matrix.map_apply]

@[simp] theorem ofZMod2_toZMod2 {α β : Type*} (A : Matrix α β Bool) :
    ofZMod2 (toZMod2 A) = A := by
  ext i j
  cases h : A i j <;> simp [h]

@[simp] theorem toZMod2_ofZMod2 {α β : Type*} (A : Matrix α β (ZMod 2)) :
    toZMod2 (ofZMod2 A) = A := by
  ext i j
  have h : A i j = 0 ∨ A i j = 1 := by
    have hv := ZMod.val_lt (A i j)
    have hval : (A i j).val = 0 ∨ (A i j).val = 1 := by omega
    rcases hval with h0 | h1
    · left; exact (ZMod.val_eq_zero (A i j)).mp h0
    · right
      have : ((A i j).val : ZMod 2) = 1 := by rw [h1]; rfl
      simpa using this
  rcases h with h0 | h0 <;> simp [h0]

/-- Matrix product of Boolean matrices over `GF(2)`. -/
def xorMul {α β γ : Type*} [Fintype γ] (B : Matrix α γ Bool) (A : Matrix γ β Bool) :
    Matrix α β Bool :=
  ofZMod2 (toZMod2 B * toZMod2 A)

theorem toZMod2_xorMul {α β γ : Type*} [Fintype γ] (B : Matrix α γ Bool) (A : Matrix γ β Bool) :
    toZMod2 (xorMul B A) = toZMod2 B * toZMod2 A := by
  simp only [xorMul, toZMod2_ofZMod2]

/-- A finite directed acyclic linear circuit extending `RectifierCircuit α β V` with inputs
indexed by `β`, outputs indexed by `α`, and vertices in `V`. Input gates have in-degree zero,
output gates are distinct from input gates, and `rank` certifies acyclicity. -/
structure LinearCircuit (α β V : Type*) extends RectifierCircuit α β V where
  /-- Input gates have in-degree zero (no incoming wires). -/
  inp_inDeg_zero : ∀ (j : β) (u : V), (u, inp j) ∉ edges
  /-- Topological rank certifying that the circuit is a DAG. -/
  rank : V → ℕ
  /-- Every wire strictly increases the topological rank. -/
  acyclic : ∀ ⦃u v : V⦄, (u, v) ∈ edges → rank u < rank v

namespace LinearCircuit

variable {α β γ α' β' V V' : Type*}

/-- The size `|C|` of a circuit is its number of wires (directed edges). -/
@[expose] def size (C : LinearCircuit α β V) : ℕ := C.toRectifierCircuit.size

@[simp] theorem size_toRectifierCircuit (C : LinearCircuit α β V) :
    C.toRectifierCircuit.size = C.size := rfl

theorem inp_ne_out (C : LinearCircuit α β V) (j : β) (i : α) : C.inp j ≠ C.out i :=
  C.toRectifierCircuit.inp_ne_out j i

theorem rank_lt_of_mem_edges {C : LinearCircuit α β V} {u v : V} (h : (u, v) ∈ C.edges) :
    C.rank u < C.rank v :=
  C.acyclic h

/-- Direct predecessors (incoming wire sources) of a vertex `v` in `C`. -/
@[expose] def preds [DecidableEq V] (C : LinearCircuit α β V) (v : V) : Finset V :=
  (C.edges.filter fun e => e.2 = v).image Prod.fst

theorem mem_preds [DecidableEq V] {C : LinearCircuit α β V} {u v : V} :
    u ∈ C.preds v ↔ (u, v) ∈ C.edges := by
  simp only [preds, mem_image, mem_filter, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, hb⟩, ha⟩ => ha ▸ hb ▸ hab, fun h => ⟨u, v, ⟨h, rfl⟩, rfl⟩⟩

theorem preds_inp [DecidableEq V] (C : LinearCircuit α β V) (j : β) :
    C.preds (C.inp j) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro u hu
  exact C.inp_inDeg_zero j u (mem_preds.mp hu)

theorem rank_lt_of_mem_preds [DecidableEq V] {C : LinearCircuit α β V} {u v : V}
    (hu : u ∈ C.preds v) : C.rank u < C.rank v :=
  C.acyclic (mem_preds.mp hu)

/-- Exact number of directed paths from `u` to `v` in the DAG `C`. -/
def numPaths [DecidableEq V] (C : LinearCircuit α β V) (u v : V) : ℕ :=
  (if u = v then 1 else 0) +
    ∑ w ∈ (C.preds v).attach, C.numPaths u w.val
termination_by C.rank v
decreasing_by exact C.rank_lt_of_mem_preds w.property

theorem numPaths_eq [DecidableEq V] (C : LinearCircuit α β V) (u v : V) :
    C.numPaths u v = (if u = v then 1 else 0) + ∑ w ∈ C.preds v, C.numPaths u w := by
  rw [numPaths]
  congr 1
  exact Finset.sum_attach (C.preds v) (fun w => C.numPaths u w)

theorem numPaths_eq_zero_of_rank_lt [DecidableEq V] (C : LinearCircuit α β V) {u v : V}
    (hlt : C.rank v < C.rank u) : C.numPaths u v = 0 := by
  have hgen : ∀ k v, C.rank v = k → C.rank v < C.rank u → C.numPaths u v = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk hltv
      have hne : u ≠ v := fun h => by subst h; omega
      rw [numPaths_eq]
      simp only [hne, ↓reduceIte, zero_add]
      exact Finset.sum_eq_zero fun x hx =>
        ih (C.rank x) (hvk ▸ C.rank_lt_of_mem_preds hx) x rfl
          ((C.rank_lt_of_mem_preds hx).trans hltv)
  exact hgen (C.rank v) v rfl hlt

theorem numPaths_self [DecidableEq V] (C : LinearCircuit α β V) (u : V) :
    C.numPaths u u = 1 := by
  rw [numPaths_eq]
  simp only [↓reduceIte]
  have hzero : ∀ w ∈ C.preds u, C.numPaths u w = 0 := fun w hw =>
    C.numPaths_eq_zero_of_rank_lt (C.rank_lt_of_mem_preds hw)
  rw [Finset.sum_eq_zero hzero, add_zero]

theorem numPaths_inp [DecidableEq V] (C : LinearCircuit α β V) (u : V) (j : β) :
    C.numPaths u (C.inp j) = if u = C.inp j then 1 else 0 := by
  rw [numPaths_eq, preds_inp, Finset.sum_empty, add_zero]

theorem numPaths_ne_eq [DecidableEq V] (C : LinearCircuit α β V) {u v : V} (hne : u ≠ v) :
    C.numPaths u v = ∑ w ∈ C.preds v, C.numPaths u w := by
  rw [numPaths_eq]
  simp only [hne, ↓reduceIte, zero_add]

theorem numPaths_le_of_mem_edges [DecidableEq V] {C : LinearCircuit α β V} {u w v : V}
    (he : (w, v) ∈ C.edges) : C.numPaths u w ≤ C.numPaths u v := by
  rw [numPaths_eq C u v]
  have hw : w ∈ C.preds v := mem_preds.mpr he
  exact (Finset.single_le_sum (f := fun x => C.numPaths u x)
    (fun _ _ => Nat.zero_le _) hw).trans (Nat.le_add_left _ _)

/-- A positive path count is equivalent to the existence of a directed walk in the underlying
rectifier circuit. -/
theorem numPaths_pos_iff_walk [DecidableEq V] (C : LinearCircuit α β V) (u v : V) :
    0 < C.numPaths u v ↔ Nonempty (C.toRectifierCircuit.Walk u v) := by
  have hgen : ∀ k v, C.rank v = k →
      (0 < C.numPaths u v ↔ Nonempty (C.toRectifierCircuit.Walk u v)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk
      rw [numPaths_eq]
      constructor
      · intro hpos
        by_cases huv : u = v
        · subst huv; exact ⟨.nil _⟩
        · simp only [huv, ↓reduceIte, zero_add] at hpos
          obtain ⟨w, hw, hwpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
          have hw' : 0 < C.numPaths u w := Nat.pos_of_ne_zero hwpos
          obtain ⟨p⟩ := (ih (C.rank w) (hvk ▸ C.rank_lt_of_mem_preds hw) w rfl).mp hw'
          exact ⟨p.append (.cons (mem_preds.mp hw) (.nil v))⟩
      · rintro ⟨p⟩
        have hstep : ∀ {a b : V} (q : C.toRectifierCircuit.Walk a b),
            a = b ∨ ∃ w ∈ C.preds b, Nonempty (C.toRectifierCircuit.Walk a w) := by
          intro a b q
          induction q with
          | nil x => exact Or.inl rfl
          | @cons x y z hxy q' ihq =>
            rcases ihq with rfl | ⟨w, hw, ⟨r⟩⟩
            · exact Or.inr ⟨x, mem_preds.mpr hxy, ⟨.nil x⟩⟩
            · exact Or.inr ⟨w, hw, ⟨.cons hxy r⟩⟩
        rcases hstep p with rfl | ⟨w, hw, hwalk⟩
        · simp
        · have hwpos : 0 < C.numPaths u w :=
            (ih (C.rank w) (hvk ▸ C.rank_lt_of_mem_preds hw) w rfl).mpr hwalk
          have hle : C.numPaths u w ≤ ∑ x ∈ C.preds v, C.numPaths u x :=
            Finset.single_le_sum (f := fun x => C.numPaths u x) (fun _ _ => Nat.zero_le _) hw
          omega
  exact hgen (C.rank v) v rfl

/-- Exact path-counting recurrence from the source end (`u` stepping along outgoing edges). -/
theorem numPaths_eq_sum_succ [DecidableEq V] (C : LinearCircuit α β V) (u v : V) :
    C.numPaths u v =
      (if u = v then 1 else 0) +
        ∑ w ∈ (C.edges.filter fun e => e.1 = u).image Prod.snd, C.numPaths w v := by
  have hgen : ∀ k v, C.rank v = k →
      C.numPaths u v =
        (if u = v then 1 else 0) +
          ∑ w ∈ (C.edges.filter fun e => e.1 = u).image Prod.snd, C.numPaths w v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk
      set succs := (C.edges.filter fun e => e.1 = u).image Prod.snd
      have hmem_succs : ∀ w, w ∈ succs ↔ (u, w) ∈ C.edges := fun w => by
        simp only [succs, mem_image, mem_filter, Prod.exists]
        exact ⟨fun ⟨a, b, ⟨hab, ha⟩, hb⟩ => ha ▸ hb ▸ hab, fun h => ⟨u, w, ⟨h, rfl⟩, rfl⟩⟩
      rw [numPaths_eq]
      have hih : ∑ x ∈ C.preds v, C.numPaths u x =
          ∑ x ∈ C.preds v, ((if u = x then 1 else 0) + ∑ w ∈ succs, C.numPaths w x) :=
        Finset.sum_congr rfl fun x hx => ih (C.rank x) (hvk ▸ C.rank_lt_of_mem_preds hx) x rfl
      rw [hih, Finset.sum_add_distrib, Finset.sum_comm]
      have h1 : ∑ x ∈ C.preds v, (if u = x then 1 else 0) =
          ∑ w ∈ succs, (if w = v then 1 else 0) := by
        by_cases huv : (u, v) ∈ C.edges
        · have hu : u ∈ C.preds v := mem_preds.mpr huv
          have hv : v ∈ succs := (hmem_succs v).mpr huv
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', hu, hv, ↓reduceIte]
        · have hu : u ∉ C.preds v := fun h => huv (mem_preds.mp h)
          have hv : v ∉ succs := fun h => huv ((hmem_succs v).mp h)
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', hu, hv, ↓reduceIte]
      have h2 : ∑ w ∈ succs, C.numPaths w v =
          ∑ w ∈ succs, (if w = v then 1 else 0) +
            ∑ w ∈ succs, ∑ x ∈ C.preds v, C.numPaths w x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => numPaths_eq C w v
      rw [h2, ← h1]
  exact hgen (C.rank v) v rfl

/-- Multiplicative path-count inequality along an intermediate vertex:
`numPaths u w * numPaths w v ≤ numPaths u v`. -/
theorem numPaths_mul_numPaths_le [DecidableEq V] (C : LinearCircuit α β V) (u w v : V) :
    C.numPaths u w * C.numPaths w v ≤ C.numPaths u v := by
  have hgen : ∀ k v, C.rank v = k → C.numPaths u w * C.numPaths w v ≤ C.numPaths u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk
      by_cases hwv : w = v
      · subst hwv
        rw [numPaths_self, mul_one]
      · rw [numPaths_ne_eq C hwv, Finset.mul_sum, numPaths_eq C u v]
        calc ∑ x ∈ C.preds v, C.numPaths u w * C.numPaths w x
            ≤ ∑ x ∈ C.preds v, C.numPaths u x :=
              Finset.sum_le_sum fun x hx =>
                ih (C.rank x) (hvk ▸ C.rank_lt_of_mem_preds hx) x rfl
          _ ≤ (if u = v then 1 else 0) + ∑ x ∈ C.preds v, C.numPaths u x :=
              Nat.le_add_left _ _
  exact hgen (C.rank v) v rfl

/-- Algebraic evaluation of a circuit over any `AddCommMonoid R` (instantiated for `ℕ` and
`ZMod 2`). Input gates evaluate to `x j`; all other gates evaluate to the sum of their
predecessors. -/
noncomputable def evalAdd {R : Type*} [AddCommMonoid R] [DecidableEq V]
    (C : LinearCircuit α β V) (x : β → R) (v : V) : R :=
  have := Classical.dec (∃ j, C.inp j = v)
  if h : ∃ j, C.inp j = v then x h.choose
  else ∑ w ∈ (C.preds v).attach, C.evalAdd x w.val
termination_by C.rank v
decreasing_by exact C.rank_lt_of_mem_preds w.property

theorem evalAdd_inp {R : Type*} [AddCommMonoid R] [DecidableEq V]
    (C : LinearCircuit α β V) (x : β → R) (j : β) :
    C.evalAdd x (C.inp j) = x j := by
  rw [evalAdd]
  have h : ∃ j', C.inp j' = C.inp j := ⟨j, rfl⟩
  simp only [h, ↓reduceDIte]
  exact congrArg x (C.inp.injective h.choose_spec)

theorem evalAdd_non_inp {R : Type*} [AddCommMonoid R] [DecidableEq V]
    (C : LinearCircuit α β V) (x : β → R) {v : V} (hv : v ∉ Set.range C.inp) :
    C.evalAdd x v = ∑ w ∈ C.preds v, C.evalAdd x w := by
  rw [evalAdd]
  have h : ¬ ∃ j, C.inp j = v := hv
  simp only [h, ↓reduceDIte]
  exact Finset.sum_attach (C.preds v) (fun w => C.evalAdd x w)

/-- Algebraic evaluation over any commutative monoid equals the path-weighted linear combination
of inputs: `evalAdd C x v = ∑ j, numPaths C (inp j) v • x j`. -/
theorem evalAdd_eq [Fintype β] {R : Type*} [AddCommMonoid R] [DecidableEq V]
    (C : LinearCircuit α β V) (x : β → R) (v : V) :
    C.evalAdd x v = ∑ j : β, C.numPaths (C.inp j) v • x j := by
  have hgen : ∀ k v, C.rank v = k →
      C.evalAdd x v = ∑ j : β, C.numPaths (C.inp j) v • x j := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk
      by_cases hv : v ∈ Set.range C.inp
      · obtain ⟨j₀, rfl⟩ := hv
        rw [evalAdd_inp]
        symm
        rw [Finset.sum_eq_single j₀]
        · rw [numPaths_self, one_nsmul]
        · intro j _ hj
          have hne : C.inp j ≠ C.inp j₀ := fun h => hj (C.inp.injective h)
          rw [numPaths_inp]
          simp only [hne, ↓reduceIte, zero_nsmul]
        · intro h; exact absurd (mem_univ j₀) h
      · rw [evalAdd_non_inp C x hv]
        calc ∑ w ∈ C.preds v, C.evalAdd x w
            = ∑ w ∈ C.preds v, ∑ j : β, C.numPaths (C.inp j) w • x j :=
              Finset.sum_congr rfl fun w hw =>
                ih (C.rank w) (hvk ▸ C.rank_lt_of_mem_preds hw) w rfl
          _ = ∑ j : β, ∑ w ∈ C.preds v, C.numPaths (C.inp j) w • x j :=
              Finset.sum_comm
          _ = ∑ j : β, (∑ w ∈ C.preds v, C.numPaths (C.inp j) w) • x j :=
              Finset.sum_congr rfl fun j _ => Finset.sum_nsmul_assoc _ _ _
          _ = ∑ j : β, C.numPaths (C.inp j) v • x j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne : C.inp j ≠ v := fun h => hv ⟨j, h⟩
              rw [numPaths_ne_eq C hne]
  exact hgen (C.rank v) v rfl

/-- Algebraic evaluation of a circuit in the `SUM` model `(ℕ, +)`. -/
noncomputable def evalSUM [DecidableEq V] (C : LinearCircuit α β V) (x : β → ℕ) (v : V) : ℕ :=
  C.evalAdd x v

/-- Algebraic evaluation of a circuit in the `XOR` model `(ZMod 2, +)`. -/
noncomputable def evalXOR [DecidableEq V] (C : LinearCircuit α β V) (x : β → ZMod 2)
    (v : V) : ZMod 2 :=
  C.evalAdd x v

/-- Algebraic evaluation of a circuit in the `OR` model `(Bool, ∨)`. -/
noncomputable def evalOR [DecidableEq V] (C : LinearCircuit α β V) (x : β → Bool) (v : V) : Bool :=
  have := Classical.dec (∃ j, C.inp j = v)
  if h : ∃ j, C.inp j = v then x h.choose
  else
    have := Classical.dec (∃ w : C.preds v, C.evalOR x w.val = true)
    if ∃ w : C.preds v, C.evalOR x w.val = true then true else false
termination_by C.rank v
decreasing_by all_goals exact C.rank_lt_of_mem_preds w.property

theorem evalOR_inp [DecidableEq V] (C : LinearCircuit α β V) (x : β → Bool) (j : β) :
    C.evalOR x (C.inp j) = x j := by
  rw [evalOR]
  have h : ∃ j', C.inp j' = C.inp j := ⟨j, rfl⟩
  simp only [h, ↓reduceDIte]
  exact congrArg x (C.inp.injective h.choose_spec)

theorem evalOR_non_inp [DecidableEq V] (C : LinearCircuit α β V) (x : β → Bool) {v : V}
    (hv : v ∉ Set.range C.inp) :
    C.evalOR x v = true ↔ ∃ w ∈ C.preds v, C.evalOR x w = true := by
  rw [evalOR]
  have h : ¬ ∃ j, C.inp j = v := hv
  simp only [h, ↓reduceDIte, ite_eq_left_iff, Bool.false_eq_true, imp_false, Classical.not_not,
    Subtype.exists, exists_prop]

/-- Algebraic `OR`-evaluation equals reachability from some `true` input. -/
theorem evalOR_eq [DecidableEq V] (C : LinearCircuit α β V) (x : β → Bool) (v : V) :
    C.evalOR x v = true ↔ ∃ j : β, x j = true ∧ 0 < C.numPaths (C.inp j) v := by
  have hgen : ∀ k v, C.rank v = k →
      (C.evalOR x v = true ↔ ∃ j : β, x j = true ∧ 0 < C.numPaths (C.inp j) v) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk
      by_cases hv : v ∈ Set.range C.inp
      · obtain ⟨j₀, rfl⟩ := hv
        rw [evalOR_inp]
        constructor
        · intro hx; exact ⟨j₀, hx, by rw [numPaths_self]; omega⟩
        · rintro ⟨j, hx, hpos⟩
          rw [numPaths_inp] at hpos
          split_ifs at hpos with heq
          · exact C.inp.injective heq ▸ hx
          · omega
      · rw [evalOR_non_inp C x hv]
        constructor
        · rintro ⟨w, hw, hweval⟩
          obtain ⟨j, hx, hpos⟩ := (ih (C.rank w) (hvk ▸ C.rank_lt_of_mem_preds hw) w rfl).mp hweval
          exact ⟨j, hx, hpos.trans_le (C.numPaths_le_of_mem_edges (mem_preds.mp hw))⟩
        · rintro ⟨j, hx, hpos⟩
          have hne : C.inp j ≠ v := fun h => hv ⟨j, h⟩
          rw [numPaths_ne_eq C hne] at hpos
          obtain ⟨w, hw, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
          refine ⟨w, hw, (ih (C.rank w) (hvk ▸ C.rank_lt_of_mem_preds hw) w rfl).mpr
            ⟨j, hx, Nat.pos_of_ne_zero hwne⟩⟩
  exact hgen (C.rank v) v rfl

theorem evalSUM_eq [Fintype β] [DecidableEq V] (C : LinearCircuit α β V) (x : β → ℕ) (v : V) :
    C.evalSUM x v = ∑ j : β, C.numPaths (C.inp j) v * x j := by
  simpa only [evalSUM, smul_eq_mul] using C.evalAdd_eq x v

theorem evalXOR_eq [Fintype β] [DecidableEq V] (C : LinearCircuit α β V) (x : β → ZMod 2)
    (v : V) :
    C.evalXOR x v = ∑ j : β, (C.numPaths (C.inp j) v : ZMod 2) * x j := by
  simpa only [evalXOR, nsmul_eq_mul] using C.evalAdd_eq x v

/-- `C` computes a Boolean matrix `A` in model `m ∈ {or, sum, xor}`:
* `or`: `A i j = true` iff there is at least one directed path from `inp j` to `out i`;
* `sum`: the number of directed paths from `inp j` to `out i` equals `(A i j).toNat`;
* `xor`: the parity of directed paths from `inp j` to `out i` equals `A i j`. -/
@[expose] def Computes [DecidableEq V] (m : CircuitModel) (C : LinearCircuit α β V)
    (A : Matrix α β Bool) : Prop :=
  match m with
  | .or => ∀ i j, A i j = true ↔ 0 < C.numPaths (C.inp j) (C.out i)
  | .sum => ∀ i j, C.numPaths (C.inp j) (C.out i) = (A i j).toNat
  | .xor => ∀ i j, (C.numPaths (C.inp j) (C.out i) : ZMod 2) = if A i j then 1 else 0

/-- Compares `C.Computes .or A` and `C.toRectifierCircuit.Computes A` on the same underlying
directed graph. -/
theorem computes_or_iff_rectifier [DecidableEq V] (C : LinearCircuit α β V)
    (A : Matrix α β Bool) :
    C.Computes .or A ↔ C.toRectifierCircuit.Computes A := by
  simp only [Computes, RectifierCircuit.Computes, numPaths_pos_iff_walk]

/-- Algebraic characterization of `Computes .or`: for every Boolean input `x`, output `i` equals
`⋁_j (A i j ∧ x j)`. -/
theorem computes_or_iff_evalOR [DecidableEq V] (C : LinearCircuit α β V) (A : Matrix α β Bool) :
    C.Computes .or A ↔
      ∀ (x : β → Bool) (i : α),
        C.evalOR x (C.out i) = true ↔ ∃ j, A i j = true ∧ x j = true := by
  classical
  constructor
  · intro hC x i
    rw [evalOR_eq]
    exact exists_congr fun j => by rw [hC i j, and_comm]
  · intro h i j
    have hj := h (fun j' => decide (j' = j)) i
    rw [evalOR_eq] at hj
    simpa only [decide_eq_true_eq, exists_eq_left, exists_eq_right] using hj.symm

/-- Algebraic characterization of `Computes .sum`: for every `x : β → ℕ`, output `i` equals
`∑ j, (A i j).toNat * x j`. -/
theorem computes_sum_iff_evalSUM [Fintype β] [DecidableEq V] (C : LinearCircuit α β V)
    (A : Matrix α β Bool) :
    C.Computes .sum A ↔
      ∀ (x : β → ℕ) (i : α), C.evalSUM x (C.out i) = ∑ j, (A i j).toNat * x j := by
  classical
  constructor
  · intro hC x i
    rw [evalSUM_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [hC i j]
  · intro h i j
    have hj := h (fun j' => if j' = j then 1 else 0) i
    rw [evalSUM_eq] at hj
    simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte] using hj

/-- Algebraic characterization of `Computes .xor`: for every `x : β → ZMod 2`, output `i` equals
`(toZMod2 A *ᵥ x) i`. -/
theorem computes_xor_iff_evalXOR [Fintype β] [DecidableEq V] (C : LinearCircuit α β V)
    (A : Matrix α β Bool) :
    C.Computes .xor A ↔
      ∀ (x : β → ZMod 2) (i : α), C.evalXOR x (C.out i) = (toZMod2 A *ᵥ x) i := by
  classical
  constructor
  · intro hC x i
    rw [evalXOR_eq, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [hC i j, toZMod2_apply]
  · intro h i j
    have hj := h (fun j' => if j' = j then 1 else 0) i
    rw [evalXOR_eq, Matrix.mulVec, dotProduct] at hj
    simpa only [toZMod2_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
      ↓reduceIte] using hj

/-- Every `SUM`-circuit computing `A` also computes `A` as an `OR`-circuit. -/
theorem Computes.toOR [DecidableEq V] {C : LinearCircuit α β V} {A : Matrix α β Bool}
    (h : C.Computes .sum A) : C.Computes .or A := by
  intro i j
  rw [h i j]
  cases A i j <;> simp

/-- Every `SUM`-circuit computing `A` also computes `A` as an `XOR`-circuit. -/
theorem Computes.toXOR [DecidableEq V] {C : LinearCircuit α β V} {A : Matrix α β Bool}
    (h : C.Computes .sum A) : C.Computes .xor A := by
  intro i j
  rw [h i j]
  cases A i j <;> simp

/-- Every `SUM`-circuit computing `A` computes `A` in any model `m`. -/
theorem Computes.ofSUM [DecidableEq V] {C : LinearCircuit α β V} {A : Matrix α β Bool}
    (h : C.Computes .sum A) (m : CircuitModel) : C.Computes m A := by
  cases m with
  | or => exact h.toOR
  | sum => exact h
  | xor => exact h.toXOR

/-- In any model, if `C` computes `A` and `A i j = true`, then `0 < numPaths (inp j) (out i)`. -/
theorem Computes.numPaths_pos [DecidableEq V] {m : CircuitModel} {C : LinearCircuit α β V}
    {A : Matrix α β Bool} (h : C.Computes m A) {i : α} {j : β} (hij : A i j = true) :
    0 < C.numPaths (C.inp j) (C.out i) := by
  cases m with
  | or => exact (h i j).mp hij
  | sum => rw [h i j, hij]; decide
  | xor =>
    have hx := h i j
    simp only [hij, ↓reduceIte] at hx
    by_contra h0
    have hz : C.numPaths (C.inp j) (C.out i) = 0 := by omega
    rw [hz, Nat.cast_zero] at hx
    exact zero_ne_one hx

/-- Every output gate for a nonzero row has at least one incoming wire. -/
theorem Computes.exists_pred_out [DecidableEq V] {m : CircuitModel} {C : LinearCircuit α β V}
    {A : Matrix α β Bool} (h : C.Computes m A) {i : α} {j : β} (hij : A i j = true) :
    ∃ u : V, (u, C.out i) ∈ C.edges := by
  have hpos := h.numPaths_pos hij
  rw [numPaths_ne_eq C (C.inp_ne_out j i)] at hpos
  obtain ⟨u, hu, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  exact ⟨u, mem_preds.mp hu⟩

/-- Every input gate for a nonzero column has at least one outgoing wire. -/
theorem Computes.exists_succ_inp [DecidableEq V] {m : CircuitModel} {C : LinearCircuit α β V}
    {A : Matrix α β Bool} (h : C.Computes m A) {i : α} {j : β} (hij : A i j = true) :
    ∃ v : V, (C.inp j, v) ∈ C.edges := by
  have hpos := h.numPaths_pos hij
  have hne := C.inp_ne_out j i
  rw [numPaths_eq_sum_succ] at hpos
  simp only [hne, ↓reduceIte, zero_add] at hpos
  obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨⟨a, b⟩, hmem, hb⟩ := mem_image.mp hv
  obtain ⟨hab, ha⟩ := mem_filter.mp hmem
  exact ⟨v, hb ▸ ha ▸ hab⟩

/-- Reindex the vertices of a linear circuit along an equivalence `e : V ≃ V'`. -/
def reindexVertices (C : LinearCircuit α β V) (e : V ≃ V') : LinearCircuit α β V' :=
  { C.toRectifierCircuit.reindexVertices e with
    inp_inDeg_zero := by
      intro j u hu
      obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_map.mp hu
      simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_apply,
        Prod.mk.injEq] at heq
      have hb : b = C.inp j := e.injective heq.2
      exact C.inp_inDeg_zero j a (hb ▸ hab)
    rank := fun v => C.rank (e.symm v)
    acyclic := by
      intro u v huv
      obtain ⟨⟨a, b⟩, hab, heq⟩ := mem_map.mp huv
      simp only [Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_apply,
        Prod.mk.injEq] at heq
      rw [← heq.1, ← heq.2, e.symm_apply_apply, e.symm_apply_apply]
      exact C.acyclic hab }

@[simp] theorem size_reindexVertices (C : LinearCircuit α β V) (e : V ≃ V') :
    (C.reindexVertices e).size = C.size :=
  C.toRectifierCircuit.size_reindexVertices e

theorem numPaths_reindexVertices [DecidableEq V] [DecidableEq V'] (C : LinearCircuit α β V)
    (e : V ≃ V') (u v : V) :
    (C.reindexVertices e).numPaths (e u) (e v) = C.numPaths u v := by
  have hgen : ∀ k v, C.rank v = k →
      (C.reindexVertices e).numPaths (e u) (e v) = C.numPaths u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk
      rw [numPaths_eq, numPaths_eq, if_congr e.apply_eq_iff_eq rfl rfl]
      congr 1
      have hpreds : (C.reindexVertices e).preds (e v) = (C.preds v).image e := by
        ext x
        simp only [mem_preds, reindexVertices, RectifierCircuit.reindexVertices, mem_map,
          Equiv.coe_toEmbedding, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq,
          mem_image, Prod.exists]
        constructor
        · rintro ⟨a, b, hab, rfl, hbv⟩
          exact ⟨a, (e.injective hbv) ▸ hab, rfl⟩
        · rintro ⟨a, hav, rfl⟩
          exact ⟨a, v, hav, rfl, rfl⟩
      rw [hpreds, Finset.sum_image (fun _ _ _ _ h => e.injective h)]
      exact Finset.sum_congr rfl fun w hw =>
        ih (C.rank w) (hvk ▸ C.rank_lt_of_mem_preds hw) w rfl
  exact hgen (C.rank v) v rfl

theorem Computes.reindexVertices [DecidableEq V] [DecidableEq V'] {m : CircuitModel}
    {C : LinearCircuit α β V} {A : Matrix α β Bool} (hC : C.Computes m A) (e : V ≃ V') :
    (C.reindexVertices e).Computes m A := by
  cases m <;>
  · intro i j
    have hp : (C.reindexVertices e).numPaths ((C.reindexVertices e).inp j)
        ((C.reindexVertices e).out i) = C.numPaths (C.inp j) (C.out i) :=
      C.numPaths_reindexVertices e (C.inp j) (C.out i)
    simpa only [Computes, hp] using hC i j

/-- Reindex the input and output pole types of a linear circuit along equivalences. -/
def reindexPoles (C : LinearCircuit α β V) (eα : α ≃ α') (eβ : β ≃ β') :
    LinearCircuit α' β' V :=
  { C.toRectifierCircuit.reindexPoles eα eβ with
    inp_inDeg_zero := fun j' u => C.inp_inDeg_zero (eβ.symm j') u
    rank := C.rank
    acyclic := C.acyclic }

@[simp] theorem size_reindexPoles (C : LinearCircuit α β V) (eα : α ≃ α') (eβ : β ≃ β') :
    (C.reindexPoles eα eβ).size = C.size :=
  C.toRectifierCircuit.size_reindexPoles eα eβ

theorem numPaths_reindexPoles [DecidableEq V] (C : LinearCircuit α β V)
    (eα : α ≃ α') (eβ : β ≃ β') (u v : V) :
    (C.reindexPoles eα eβ).numPaths u v = C.numPaths u v := by
  have hgen : ∀ k v, C.rank v = k →
      (C.reindexPoles eα eβ).numPaths u v = C.numPaths u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk
      rw [numPaths_eq, numPaths_eq]
      congr 1
      have hpreds : (C.reindexPoles eα eβ).preds v = C.preds v := rfl
      rw [hpreds]
      exact Finset.sum_congr rfl fun w hw =>
        ih (C.rank w) (hvk ▸ C.rank_lt_of_mem_preds hw) w rfl
  exact hgen (C.rank v) v rfl

theorem Computes.reindexPoles [DecidableEq V] {m : CircuitModel}
    {C : LinearCircuit α β V} {A : Matrix α β Bool} (hC : C.Computes m A)
    (eα : α ≃ α') (eβ : β ≃ β') :
    (C.reindexPoles eα eβ).Computes m (Matrix.reindex eα eβ A) := by
  cases m with
  | or =>
    intro i' j'
    have hp := C.numPaths_reindexPoles eα eβ (C.inp (eβ.symm j')) (C.out (eα.symm i'))
    change (Matrix.reindex eα eβ A) i' j' = true ↔
      0 < (C.reindexPoles eα eβ).numPaths (C.inp (eβ.symm j')) (C.out (eα.symm i'))
    rw [hp, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hC (eα.symm i') (eβ.symm j')
  | sum =>
    intro i' j'
    have hp := C.numPaths_reindexPoles eα eβ (C.inp (eβ.symm j')) (C.out (eα.symm i'))
    change (C.reindexPoles eα eβ).numPaths (C.inp (eβ.symm j')) (C.out (eα.symm i')) =
      ((Matrix.reindex eα eβ A) i' j').toNat
    rw [hp, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hC (eα.symm i') (eβ.symm j')
  | xor =>
    intro i' j'
    have hp := C.numPaths_reindexPoles eα eβ (C.inp (eβ.symm j')) (C.out (eα.symm i'))
    change ((C.reindexPoles eα eβ).numPaths (C.inp (eβ.symm j')) (C.out (eα.symm i')) : ZMod 2) =
      if (Matrix.reindex eα eβ A) i' j' then 1 else 0
    rw [hp]
    have hA : (Matrix.reindex eα eβ A) i' j' = A (eα.symm i') (eβ.symm j') := rfl
    rw [hA]
    exact hC (eα.symm i') (eβ.symm j')

/-- The trivial depth-`1` circuit computing `A` in all three models, with size `|A|`. -/
def direct [Fintype α] [Fintype β] (A : Matrix α β Bool) : LinearCircuit α β (β ⊕ α) :=
  { RectifierCircuit.direct A with
    inp_inDeg_zero := by
      intro j u hu
      obtain ⟨_, -, heq⟩ := mem_map.mp hu
      exact nomatch (Prod.mk.inj heq).2
    rank := Sum.elim (fun _ => 0) (fun _ => 1)
    acyclic := by
      intro u v huv
      obtain ⟨_, -, heq⟩ := mem_map.mp huv
      rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
      simp }

@[simp] theorem size_direct [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    (direct A).size = boolMatrixWeight A :=
  RectifierCircuit.size_direct A

theorem computes_direct_sum [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β Bool) : (direct A).Computes .sum A := by
  intro i j
  have hne : (direct A).inp j ≠ (direct A).out i := (direct A).inp_ne_out j i
  rw [numPaths_ne_eq _ hne]
  have hpreds : (direct A).preds (Sum.inr i) =
      ((univ : Finset β).filter fun j' => A i j' = true).image Sum.inl := by
    ext v
    simp only [mem_preds, direct, RectifierCircuit.direct, mem_map, mem_filter, mem_univ,
      true_and, mem_image, Prod.exists]
    constructor
    · rintro ⟨i', j', hij', heq⟩
      have h1 : Sum.inl j' = v := (Prod.mk.inj heq).1
      have h2 : i' = i := Sum.inr.inj (Prod.mk.inj heq).2
      subst h2
      exact ⟨j', hij', h1⟩
    · rintro ⟨j', hij', rfl⟩
      exact ⟨i, j', hij', rfl⟩
  change ∑ w ∈ (direct A).preds (Sum.inr i), (direct A).numPaths (Sum.inl j) w = (A i j).toNat
  rw [hpreds, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  have hterm : ∀ j' : β, (direct A).numPaths (Sum.inl j) (Sum.inl j') = if j = j' then 1 else 0 :=
    fun j' => by
      simpa only [direct, RectifierCircuit.direct, Embedding.inl_apply, Sum.inl.injEq] using
        (direct A).numPaths_inp (Sum.inl j) j'
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, mem_filter, mem_univ, true_and]
  cases A i j <;> rfl

theorem computes_direct [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (m : CircuitModel) (A : Matrix α β Bool) : (direct A).Computes m A :=
  (computes_direct_sum A).ofSUM m

end LinearCircuit

end Cslib.Circuits.Linear
