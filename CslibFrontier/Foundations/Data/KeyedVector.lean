/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Key-indexed `Vector` lookup tables with fallback

Materialized compiler implementations over arbitrary `[DecidableEq V]` vertex or literal types
tabulate active keys in a `keys : List V` alongside a `Vector α keys.length`, falling back to a
default function outside `keys`. `Cslib.lookupKeyVec` binds `keys.idxOf z` once so hits scan `keys`
only once, and `Cslib.prependKeyVec` extends a table by prepending a fresh key.

## Main definitions

* `Cslib.lookupKeyVec`: look up a key in a `keys`-indexed `Vector` with fallback `d0`.
* `Cslib.prependKeyVec`: prepend an entry to a `keys`-indexed `Vector`.

## Main results

* `Cslib.lookupKeyVec_of_lt`: in-bounds lookup reads `vals[keys.idxOf z]`.
* `Cslib.lookupKeyVec_set`: updating `vals` at `keys.idxOf v` corresponds to `Function.update`.
* `Cslib.lookupKeyVec_replicate`: a constant `Vector.replicate` table evaluates to the constant.
* `Cslib.lookupKeyVec_prepend`: prepending `(x, d0 x)` for `x` outside `keys` preserves lookup.
* `Cslib.lookupKeyVec_ofFn_update`: pointwise `Vector.ofFn` updates commute with lookup.
* `Cslib.lookupKeyVec_init`: tabulating `f` over `keys` with fallback `f` equals `f`.
-/

public section

namespace Cslib

/-- Look up `z` in a materialized `Vector` indexed by `keys`, falling back to `d0 z` when `z` does
not occur in `keys`. Binds `keys.idxOf z` once so hits scan `keys` only once. -/
@[inline] def lookupKeyVec {V α : Type*} [DecidableEq V] (keys : List V)
    (vals : Vector α keys.length) (d0 : V → α) (z : V) : α :=
  let idx := keys.idxOf z
  if h : idx < keys.length then vals[idx] else d0 z

/-- Prepend key `x` with value `vx` to a materialized `Vector` indexed by `keys`. -/
def prependKeyVec {V α : Type*} (keys : List V) (vals : Vector α keys.length)
    (x : V) (vx : α) : Vector α (x :: keys).length :=
  Vector.ofFn fun i : Fin (x :: keys).length =>
    if _ : i.val = 0 then vx
    else vals[i.val - 1]'(by have hi := i.isLt; simp only [List.length_cons] at hi; omega)

/-- On a key `z` whose first index lies within `keys`, `lookupKeyVec` reads `vals[keys.idxOf z]`. -/
theorem lookupKeyVec_of_lt {V α : Type*} [DecidableEq V] (keys : List V)
    (vals : Vector α keys.length) (d0 : V → α) {z : V} (hz : keys.idxOf z < keys.length) :
    lookupKeyVec keys vals d0 z = vals[keys.idxOf z] := by
  simp only [lookupKeyVec, hz, ↓reduceDIte]

/-- Writing `val` at `keys.idxOf v` in `vals` updates the represented function at `v`. -/
theorem lookupKeyVec_set {V α : Type*} [DecidableEq V] (keys : List V)
    (vals : Vector α keys.length) (d0 : V → α) {v : V} (hv : keys.idxOf v < keys.length)
    (val : α) :
    lookupKeyVec keys (vals.set (keys.idxOf v) val) d0 =
      Function.update (lookupKeyVec keys vals d0) v val := by
  funext x
  by_cases hxv : x = v
  · subst hxv
    simp only [lookupKeyVec, hv, ↓reduceDIte, Vector.getElem_set_self, Function.update_self]
  · simp only [lookupKeyVec, Function.update_of_ne hxv]
    split_ifs with hx
    · exact Vector.getElem_set_ne hv hx fun heq =>
        hxv ((List.idxOf_inj (List.idxOf_lt_length_iff.1 hx)).1 heq.symm)
    · rfl

/-- A `Vector.replicate` table with matching constant fallback evaluates everywhere to `c`. -/
theorem lookupKeyVec_replicate {V α : Type*} [DecidableEq V] (keys : List V) (c : α) :
    lookupKeyVec keys (Vector.replicate keys.length c) (fun _ => c) = fun _ => c := by
  funext x
  simp only [lookupKeyVec, Vector.getElem_replicate, dite_eq_ite, ite_self]

/-- Prepending a key `x` absent from `keys` initialized to `d0 x` preserves `lookupKeyVec`. -/
theorem lookupKeyVec_prepend {V α : Type*} [DecidableEq V] (keys : List V)
    (vals : Vector α keys.length) (d0 : V → α) {x : V} (hx : ¬ keys.idxOf x < keys.length) :
    lookupKeyVec (x :: keys) (prependKeyVec keys vals x (d0 x)) d0 =
      lookupKeyVec keys vals d0 := by
  funext z
  by_cases hxz : x = z
  · subst hxz
    simp only [lookupKeyVec, prependKeyVec, List.idxOf_cons_self, List.length_cons,
      Nat.zero_lt_succ, ↓reduceDIte, Vector.getElem_ofFn, hx]
  · have hbeq : (x == z) = false := beq_eq_false_iff_ne.mpr hxz
    have hidx : (x :: keys).idxOf z = keys.idxOf z + 1 := by
      simp only [List.idxOf_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
    simp only [lookupKeyVec, prependKeyVec, hidx, List.length_cons, Nat.add_lt_add_iff_right]
    split_ifs with hz
    · rw [Vector.getElem_ofFn (Nat.succ_lt_succ hz)]
      simp only [Nat.succ_ne_zero, ↓reduceDIte]
      rfl
    · rfl

/-- Applying `f` entrywise across `keys` and `vals` while updating the fallback from `d0` to `d1`
commutes with `lookupKeyVec` whenever `d1 z = f z (d0 z)` outside `keys`. -/
theorem lookupKeyVec_ofFn_update {V α : Type*} [DecidableEq V] (keys : List V)
    (vals : Vector α keys.length) (d0 d1 : V → α) (f : V → α → α)
    (hout : ∀ z, z ∉ keys → d1 z = f z (d0 z)) :
    lookupKeyVec keys
      (Vector.ofFn fun i : Fin keys.length =>
        f (⟨keys.toArray, by simp only [List.size_toArray]⟩ : Vector V keys.length)[i]
          vals[i.val])
      d1 = fun z => f z (lookupKeyVec keys vals d0 z) := by
  funext z
  unfold lookupKeyVec
  by_cases hz : keys.idxOf z < keys.length
  · simp only [hz, ↓reduceDIte]
    rw [Vector.getElem_ofFn hz]
    exact congrArg (f · vals[keys.idxOf z]) (List.getElem_idxOf hz)
  · simp only [hz, ↓reduceDIte]
    exact hout z (mt List.idxOf_lt_length_iff.mpr hz)

/-- Tabulating `f` across `keys` with fallback `f` represents `f` everywhere. -/
theorem lookupKeyVec_init {V α : Type*} [DecidableEq V] (keys : List V) (f : V → α) :
    lookupKeyVec keys
      (Vector.ofFn fun i : Fin keys.length =>
        f (⟨keys.toArray, by simp only [List.size_toArray]⟩ : Vector V keys.length)[i]) f = f := by
  funext z
  simp only [lookupKeyVec]
  split_ifs with hz
  · rw [Vector.getElem_ofFn hz]
    exact congrArg f (List.getElem_idxOf hz)
  · rfl

end Cslib
