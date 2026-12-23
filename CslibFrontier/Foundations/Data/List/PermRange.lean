/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/NodupEquivFin.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.List.NodupEquivFin

/-!
# The bijection listed by a permutation of `[0, …, m - 1]`

A list `l` that is a permutation of `List.range m` lists the values of a bijection onto `Fin m`:
position `k` is sent to `l[k]`. Certificates give renumberings of nodes, rows or unknowns in this
form.

## Main definitions

* `Cslib.ForMathlib.List.Perm.finEquiv`: the bijection `Fin n ≃ Fin m` of a list of length `n`.

## Main results

* `Cslib.ForMathlib.List.Perm.coe_finEquiv`: its values are the entries of the list.
-/

public section

namespace Cslib.ForMathlib.List.Perm

/-- The bijection `Fin n ≃ Fin m` read from a permutation of `[0, …, m - 1]` of length `n`. -/
def finEquiv {l : List ℕ} {n m : ℕ} (h : l.Perm (List.range m)) (hn : l.length = n) :
    Fin n ≃ Fin m :=
  ((finCongr hn.symm).trans ((h.nodup_iff.2 List.nodup_range).getEquiv l)).trans
    ((Equiv.subtypeEquivRight fun _ => h.mem_iff.trans List.mem_range).trans Fin.equivSubtype.symm)

/-- The bijection sends position `k` to the entry at `k`. -/
theorem coe_finEquiv {l : List ℕ} {n m : ℕ} (h : l.Perm (List.range m)) (hn : l.length = n)
    (k : Fin n) : (finEquiv h hn k : ℕ) = l[k.val]'(hn ▸ k.isLt) := by
  rfl

end Cslib.ForMathlib.List.Perm
