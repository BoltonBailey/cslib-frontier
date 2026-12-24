/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Local
public import CslibFrontier.Computability.Circuit.Topology

/-!
# Materialized wire-labelling tables

Given a circuit topology `τ : Circuit.Topology n m s`, a wire-labelling step
`step : (Wire n s → α) → Wire n s → α`, and a fallback value `init : α`,
`Cslib.Circuits.wireTable` builds a `Vector α (n + s)` indexed by `Cslib.Circuits.Wire.toNat` via
a single forward pass in wire-number order when `τ.IsOrdered` holds and via `n + s` synchronous
`Vector` rounds from `init` otherwise. Indexing the resulting vector at `w.toNat` agrees with
`step^[n + s] (fun _ => init) w` whenever `τ.IsOrdered → IsLocal step`
(`Cslib.Circuits.getElem_wireTable`); on an ordered topology, a non-local `step` reading a wire at
or above the current index observes `init` rather than values updated across synchronous rounds.

At the source level, `wireTable` decides `τ.IsOrdered` via
`Cslib.Circuits.Circuit.Topology.instDecidableIsOrdered` using at most `∑ g, τ.arity g`
gate-argument wire-number comparisons `(τ.wires g k).toNat < n + g.val` across the `s` gates
(along with the `Fin` loop-bound comparisons, short-circuiting on the first out-of-order argument
wire). On the ordered branch, starting from `Array.emptyWithCapacity (n + s)`, it makes `n + s`
calls to `step` and `n + s` calls to `Vector.push`, passing a lookup callback that performs one
index comparison `w.toNat < i` and at most one indexed `Vector` read per lookup call; under
Lean's reference-counted array implementation, `Vector.push` updates the buffer in place only while
the prefix array remains uniquely referenced, whereas a `step` result that retains the lookup
callback (such as a function-valued label closing over it) keeps each prefix shared and makes the
next `Vector.push` copy that prefix even with spare capacity and zero lookup calls while filling
the table. On the unordered branch, it constructs `Vector.replicate (n + s) init` and `n + s`
round vectors via `Vector.ofFn` of length `n + s` (making `(n + s) ^ 2` calls to `step`, with
`n + s` pushes per `Vector.ofFn`), passing a lookup callback that performs one indexed `Vector`
read from the previous round's vector per lookup call. In both branches, `τ.arity` bounds only the
`τ.IsOrdered` check, while the number of lookup callback calls and indexed reads made during
tabulation is determined by `step`.

## Main definitions

* `Cslib.Circuits.wireTable`: wire-indexed `Vector` built by a single forward pass of `step` when
  `τ.IsOrdered` holds and by `n + s` synchronous `Vector` rounds from `init` otherwise.

## Main results

* `Cslib.Circuits.getElem_wireTable`: indexing `wireTable` at `w.toNat` equals
  `step^[n + s] (fun _ => init) w` whenever `τ.IsOrdered → IsLocal step`.
-/

public section

namespace Cslib.Circuits

private def topoTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) (init : α) :
    (rem i : ℕ) → i + rem = n + s → Vector α i → Vector α (n + s)
  | 0, _, hi, acc => acc.cast hi
  | rem + 1, i, hi, acc =>
    let read : Wire n s → α := fun w =>
      let idx := w.toNat
      if h : idx < i then acc[idx] else init
    let val := step read (Wire.ofNat i (by omega))
    topoTable step init rem (i + 1) (by omega) (acc.push val)

private theorem getElem_topoTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) (init : α)
    (hLoc : IsLocal step) {A : Wire n s → α} (hA : step A = A) :
    ∀ (rem i : ℕ) (hi : i + rem = n + s) (acc : Vector α i),
      (∀ j (hj : j < i), acc[j] = A (Wire.ofNat j (by omega))) →
      ∀ j (hj : j < n + s),
        (topoTable step init rem i hi acc)[j] = A (Wire.ofNat j hj)
  | 0, i, hi, acc, hacc, j, hj => by
    simpa [topoTable] using hacc j (by omega)
  | rem + 1, i, hi, acc, hacc, j, hj => by
    dsimp only [topoTable]
    refine getElem_topoTable step init hLoc hA rem (i + 1) (by omega) _ (fun k hk => ?_) j hj
    by_cases hlt : k < i
    · rw [Vector.getElem_push_lt hlt]
      exact hacc k hlt
    · have hkeq : k = i := by omega
      subst hkeq
      rw [Vector.getElem_push_eq, ← congrFun hA]
      refine hLoc _ A (Wire.ofNat k (by omega)) fun v hv => ?_
      have hlt' : v.toNat < k := by
        simpa only [Wire.toNat_ofNat] using hv
      simp only [hlt', ↓reduceDIte, hacc v.toNat hlt', Wire.ofNat_toNat]

private def roundsTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) :
    ℕ → Vector α (n + s) → Vector α (n + s)
  | 0, cur => cur
  | r + 1, cur =>
    let read : Wire n s → α := fun w => cur[w.toNat]'w.toNat_lt
    roundsTable step r
      (Vector.ofFn fun idx : Fin (n + s) => step read (Wire.ofNat idx.val idx.isLt))

private theorem getElem_roundsTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) :
    ∀ (r : ℕ) (cur : Vector α (n + s)) (w : Wire n s),
      (roundsTable step r cur)[w.toNat]'w.toNat_lt =
        step^[r] (fun v => cur[v.toNat]'v.toNat_lt) w
  | 0, cur, w => rfl
  | r + 1, cur, w => by
    rw [roundsTable, getElem_roundsTable step r, Function.iterate_succ_apply]
    exact congrFun (congrArg (step^[r]) (funext fun v => by
      simp only [Vector.getElem_ofFn, Wire.ofNat_toNat])) w

/-- Build a `Vector α (n + s)` indexed by `Wire.toNat` by running a single forward pass of `step`
in wire-number order when `τ.IsOrdered` holds and `n + s` synchronous `Vector` rounds from `init`
otherwise.

* **Ordering check (`τ.IsOrdered`):** decides whether every gate's argument wire numbers lie below
  `n + g.val` via `Circuit.Topology.instDecidableIsOrdered`. At the source level, this evaluates at
  most `∑ g, τ.arity g` wire-number comparisons `(τ.wires g k).toNat < n + g.val` across the `s`
  gates (along with the `Fin` loop-bound comparisons, short-circuiting on the first out-of-order
  argument wire).
* **Ordered branch (`τ.IsOrdered`):** tabulates wires in increasing `Wire.toNat` order (`0` to
  `n + s - 1`), passing `step` a lookup callback that reads already-computed prefix entries below
  the current index and returns `init` at or above it; this agrees with
  `step^[n + s] (fun _ => init)` when `IsLocal step` (`getElem_wireTable`), whereas a non-local
  step reading a wire at or above the current index observes `init` rather than values updated
  across synchronous rounds. At the source level, starting from `Array.emptyWithCapacity (n + s)`,
  this branch makes `n + s` calls to `step` and `n + s` calls to `Vector.push`, and each lookup
  callback call performs one index comparison `w.toNat < i` and at most one indexed `Vector` read.
  Under Lean's reference-counted array implementation, `Vector.push` avoids copying the prefix only
  while the prefix array remains uniquely referenced: if `step` retains the lookup callback (for
  example by returning a function-valued label closing over it), each retained closure holds a
  reference to that prefix and makes the next `Vector.push` copy it even with spare capacity and
  zero lookup calls while filling the table.
* **Unordered branch (`¬ τ.IsOrdered`):** iterates `n + s` synchronous rounds starting from
  `Vector.replicate (n + s) init`, tabulating `step` at all `n + s` wires each round against a
  lookup callback reading the previous round's vector, matching `step^[n + s] (fun _ => init)`
  without a locality hypothesis. At the source level, this branch constructs one
  `Vector.replicate (n + s) init` and `n + s` round vectors via `Vector.ofFn` of length `n + s`
  (making `(n + s) ^ 2` calls to `step`, with `n + s` pushes per `Vector.ofFn`), and each lookup
  callback call performs one indexed `Vector` read from the previous round's vector.

In both branches, the topology arities `τ.arity` bound only the `τ.IsOrdered` check above, not the
lookup callback calls made by `step`; total lookup callback calls and indexed `Vector` reads depend
on how many times `step` invokes its lookup callback. -/
def wireTable {α : Type*} {n m s : ℕ} (τ : Circuit.Topology n m s)
    (step : (Wire n s → α) → Wire n s → α) (init : α) : Vector α (n + s) :=
  if τ.IsOrdered then
    topoTable step init (n + s) 0 (Nat.zero_add _) ⟨Array.emptyWithCapacity (n + s), rfl⟩
  else
    roundsTable step (n + s) (Vector.replicate (n + s) init)

/-- Reading `wireTable τ step init` at `w.toNat` agrees with `step^[n + s] (fun _ => init) w`
whenever `τ.IsOrdered → IsLocal step` (requiring `IsLocal step` on the ordered single-pass branch
and holding unconditionally on the unordered synchronous-round branch). -/
theorem getElem_wireTable {α : Type*} {n m s : ℕ} (τ : Circuit.Topology n m s)
    (step : (Wire n s → α) → Wire n s → α) (init : α)
    (hLocal : τ.IsOrdered → IsLocal step) (w : Wire n s) :
    (wireTable τ step init)[w.toNat]'w.toNat_lt = step^[n + s] (fun _ => init) w := by
  unfold wireTable
  split_ifs with h
  · have hLoc := hLocal h
    have hfix := hLoc.isFixed_iterate (fun _ => init)
    simpa only [Wire.ofNat_toNat] using
      getElem_topoTable step init hLoc hfix (n + s) 0 (Nat.zero_add _)
        ⟨Array.emptyWithCapacity (n + s), rfl⟩ (fun _ hj => absurd hj (Nat.not_lt_zero _))
        w.toNat w.toNat_lt
  · simpa only [Vector.getElem_replicate] using
      getElem_roundsTable step (n + s) (Vector.replicate (n + s) init) w

end Cslib.Circuits
