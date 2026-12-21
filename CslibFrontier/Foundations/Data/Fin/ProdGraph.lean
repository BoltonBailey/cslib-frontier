/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Graph of a function embedded in a flattened finite product

The graph `Cslib.ForMathlib.Fin.prodGraph f` of a function `f : Fin b → Fin m` is the `b`-element
subset of `Fin (b * m)` selecting one coordinate `(j, f j)` in each block `j : Fin b` under
`finProdFinEquiv`.

## Main definitions

* `Cslib.ForMathlib.Fin.prodGraph`: the graph `{finProdFinEquiv (j, f j) | j : Fin b}` in
  `Fin (b * m)`.

## Main results

* `Cslib.ForMathlib.Fin.mem_prodGraph_iff`: membership characterization via `finProdFinEquiv.symm`.
* `Cslib.ForMathlib.Fin.card_prodGraph`: `prodGraph f` has cardinality `b`.
* `Cslib.ForMathlib.Fin.card_inter_prodGraph`: the intersection of two graphs counts the
  coordinates where the two functions agree.
-/

public section

namespace Cslib.ForMathlib.Fin

open Finset

/-- The graph of `f : Fin b → Fin m` embedded in `Fin (b * m)` via `finProdFinEquiv`:
`{finProdFinEquiv (j, f j) | j : Fin b}`. -/
@[expose] def prodGraph {b m : ℕ} (f : Fin b → Fin m) : Finset (Fin (b * m)) :=
  univ.map ⟨fun j : Fin b => finProdFinEquiv (j, f j),
    fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩

/-- A coordinate `u : Fin (b * m)` lies in `prodGraph f` iff its second product coordinate
equals `f` of its first product coordinate. -/
theorem mem_prodGraph_iff {b m : ℕ} (f : Fin b → Fin m) (u : Fin (b * m)) :
    u ∈ prodGraph f ↔ (finProdFinEquiv.symm u).2 = f (finProdFinEquiv.symm u).1 := by
  simp only [prodGraph, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    change (finProdFinEquiv.symm (finProdFinEquiv (j, f j))).2 =
      f (finProdFinEquiv.symm (finProdFinEquiv (j, f j))).1
    simp
  · intro h
    refine ⟨(finProdFinEquiv.symm u).1, ?_⟩
    change finProdFinEquiv ((finProdFinEquiv.symm u).1, f (finProdFinEquiv.symm u).1) = u
    rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The graph of `f : Fin b → Fin m` in `Fin (b * m)` has cardinality `b`. -/
theorem card_prodGraph {b m : ℕ} (f : Fin b → Fin m) : #(prodGraph f) = b := by
  rw [prodGraph, card_map, card_univ, Fintype.card_fin]

/-- The intersection of `prodGraph f` and `prodGraph g` has cardinality equal to the
number of coordinates `j : Fin b` where `f j = g j`. -/
theorem card_inter_prodGraph {b m : ℕ} (f g : Fin b → Fin m) :
    #(prodGraph f ∩ prodGraph g) = #{j : Fin b | f j = g j} := by
  have heq : prodGraph f ∩ prodGraph g =
      ({j : Fin b | f j = g j} : Finset (Fin b)).map
        ⟨fun j : Fin b => finProdFinEquiv (j, f j),
          fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩ := by
    ext u
    simp only [prodGraph, mem_inter, mem_map, mem_univ, mem_filter, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
      change finProdFinEquiv (j, f j) = u at hj
      change finProdFinEquiv (k, g k) = u at hk
      obtain ⟨rfl, hfg⟩ := Prod.ext_iff.mp (finProdFinEquiv.injective (hj.trans hk.symm))
      exact ⟨j, hfg, hj⟩
    · rintro ⟨j, hfg, hj⟩
      change finProdFinEquiv (j, f j) = u at hj
      refine ⟨⟨j, hj⟩, ⟨j, ?_⟩⟩
      change finProdFinEquiv (j, g j) = u
      rw [← hfg, hj]
  rw [heq, card_map]

end Cslib.ForMathlib.Fin
