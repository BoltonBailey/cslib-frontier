/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform list shuffling

Defines uniform index-permutation shuffling of a finite list (`permuteList`, `shuffleListComp`,
`shuffleList`) together with length, membership, and permutation-invariance laws.

## Main definitions

* `Cslib.Probability.permuteList`: permute a list `xs` by `π : Equiv.Perm (Fin xs.length)`.
* `Cslib.Probability.shuffleListComp`, `Cslib.Probability.shuffleList`: uniformly shuffle a list
  in `ProbComp` and as a `PMF`.

## Main results

* `Cslib.Probability.shuffleList_perm`: `shuffleList` is invariant under `List.Perm`.
* `Cslib.Probability.shuffleList_mem_support`: every supported shuffled list is a permutation of
  `xs`.
-/

public section

namespace Cslib.Probability

open Cslib

/-- Permute a list `xs` by a permutation `π` of its indices. -/
@[expose] def permuteList.{u} {α : Type u} (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) : List α :=
  List.ofFn fun i : Fin xs.length => xs[π i]

/-- Uniformly shuffle a list `xs` in `ProbComp`. -/
@[expose] noncomputable def shuffleListComp {α : Type} (xs : List α) : ProbComp (List α) := do
  let π ← ProbComp.uniform (Equiv.Perm (Fin xs.length))
  return permuteList xs π

/-- Uniformly shuffle a list `xs` as a `PMF`. -/
@[expose] noncomputable def shuffleList.{u} {α : Type u} (xs : List α) : PMF (List α) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin xs.length))).map (permuteList xs)

/-- `permuteList xs π` is a permutation of `xs`. -/
theorem permuteList_perm.{u} {α : Type u} (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) :
    (permuteList xs π).Perm xs := by
  simpa [permuteList, Function.comp_def, List.get_eq_getElem] using π.ofFn_comp_perm xs.get

/-- `permuteList` preserves list length. -/
@[simp] theorem permuteList_length.{u} {α : Type u} (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) :
    (permuteList xs π).length = xs.length :=
  (permuteList_perm xs π).length_eq

/-- Element membership is invariant under `permuteList`. -/
@[simp] theorem mem_permuteList_iff.{u} {α : Type u} (xs : List α)
    (π : Equiv.Perm (Fin xs.length)) (a : α) :
    a ∈ permuteList xs π ↔ a ∈ xs :=
  (permuteList_perm xs π).mem_iff

/-- `shuffleListComp xs` evaluates to `shuffleList xs`. -/
@[simp] theorem eval_shuffleListComp {α : Type} (xs : List α) :
    ProbComp.eval (shuffleListComp xs) = shuffleList xs := by
  simp only [shuffleList, shuffleListComp, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  rfl

/-- Uniformly shuffling two permutations of the same list yields the same `PMF`. -/
theorem shuffleList_perm.{u} {α : Type u} {xs ys : List α} (h : xs.Perm ys) :
    shuffleList xs = shuffleList ys := by
  classical
  let e : Fin xs.length ≃ Fin ys.length :=
    ⟨h.idxBij, h.symm.idxBij, fun _ => h.idxBij_symm_idxBij, fun _ => h.idxBij_idxBij_symm⟩
  have hlen : xs.length = ys.length := h.length_eq
  let f : Fin xs.length ≃ Fin ys.length := finCongr hlen
  let σe : Equiv.Perm (Fin ys.length) ≃ Equiv.Perm (Fin xs.length) :=
    { toFun := fun π => f.trans (π.trans e.symm)
      invFun := fun σ => f.symm.trans (σ.trans e)
      left_inv := fun π => by ext i; simp
      right_inv := fun σ => by ext i; simp }
  unfold shuffleList
  symm
  relabel_uniform σe with π
  refine List.ext_getElem (by simp [permuteList, hlen]) fun i hi₁ hi₂ => ?_
  simp only [permuteList, List.getElem_ofFn, σe, f, Equiv.coe_fn_mk, Equiv.trans_apply,
    finCongr_apply]
  have hi' : i < ys.length := by
    rw [permuteList_length] at hi₁
    exact hi₁
  have h1 : ys[e (e.symm (π ⟨i, hi'⟩))] = xs[e.symm (π ⟨i, hi'⟩)] :=
    h.getElem_idxBij_eq_getElem (e.symm (π ⟨i, hi'⟩))
  simpa only [Equiv.apply_symm_apply, Fin.cast_mk] using h1

/-- Every list in the support of `shuffleList xs` is a permutation of `xs`. -/
theorem shuffleList_mem_support.{u} {α : Type u} {xs ys : List α}
    (h : ys ∈ (shuffleList xs).support) :
    ys.Perm xs := by
  rw [shuffleList, PMF.mem_support_map_iff] at h
  obtain ⟨π, -, rfl⟩ := h
  exact permuteList_perm xs π

end Cslib.Probability
