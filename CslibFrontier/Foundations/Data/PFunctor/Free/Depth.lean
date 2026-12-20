/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.PFunctor.Free
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic

/-!
# Worst-case query depth and leaf sets for `PFunctor.FreeM`

For a polynomial functor `P` with finite response alphabets `[∀ a : P.A, Fintype (P.B a)]` (in
particular `PFunctor.monomial Q R` with `[Fintype R]`), this module defines the worst-case query
depth `Cslib.ForMathlib.PFunctor.FreeM.depth` and the finite set of syntactic leaf outputs
`Cslib.ForMathlib.PFunctor.FreeM.leaves` on `P.FreeM α`, together with their `pure`, `liftBind`,
`map`, and `bind` laws.

## Main definitions

* `Cslib.ForMathlib.PFunctor.FreeM.depth`: worst-case query depth of a `P.FreeM α` tree over finite
  response alphabets.
* `Cslib.ForMathlib.PFunctor.FreeM.leaves`: finite set of leaf outputs occurring in a `P.FreeM α`
  tree over finite response alphabets.

## Main results

* `Cslib.ForMathlib.PFunctor.FreeM.depth_liftBind_le`,
  `Cslib.ForMathlib.PFunctor.FreeM.depth_cont_lt`,
  `Cslib.ForMathlib.PFunctor.FreeM.depth_freeMMap`, `Cslib.ForMathlib.PFunctor.FreeM.depth_map`,
  `Cslib.ForMathlib.PFunctor.FreeM.depth_freeMBind_le`,
  `Cslib.ForMathlib.PFunctor.FreeM.depth_bind_le`: depth laws and bounds.
-/

public section

universe uA uB u v

namespace Cslib.ForMathlib.PFunctor.FreeM

open _root_.PFunctor.FreeM (liftBind)

variable {P : PFunctor.{uA, uB}} [∀ a : P.A, Fintype (P.B a)] {α : Type u} {β : Type v}

/-- Worst-case query depth of a `PFunctor.FreeM` tree with finite response alphabets. -/
@[expose] def depth : P.FreeM α → ℕ
  | .pure _ => 0
  | .liftBind _ cont => 1 + Finset.univ.sup fun r => depth (cont r)

/-- The finite set of leaf outputs occurring in a `PFunctor.FreeM` tree with finite response
alphabets. -/
@[expose] def leaves [DecidableEq α] : P.FreeM α → Finset α
  | .pure a => {a}
  | .liftBind _ cont => Finset.univ.biUnion fun r => leaves (cont r)

@[simp] theorem depth_pure (a : α) : depth (pure a : P.FreeM α) = 0 := rfl

theorem depth_liftBind_le {q : P.A} {cont : P.B q → P.FreeM α} {d : ℕ}
    (h : ∀ r, depth (cont r) ≤ d) : depth (liftBind q cont) ≤ d + 1 := by
  have hsup : Finset.univ.sup (fun r => depth (cont r)) ≤ d := Finset.sup_le fun r _ => h r
  simp only [depth]
  omega

theorem depth_cont_lt (q : P.A) (cont : P.B q → P.FreeM α) (r : P.B q) :
    depth (cont r) < depth (liftBind q cont) := by
  have hle : depth (cont r) ≤ Finset.univ.sup fun r' => depth (cont r') :=
    Finset.le_sup (f := fun r' => depth (cont r')) (Finset.mem_univ r)
  simp only [depth]
  omega

@[simp] theorem depth_freeMMap (g : α → β) (t : P.FreeM α) :
    depth (PFunctor.FreeM.map g t) = depth t := by
  induction t using PFunctor.FreeM.recOn with
  | pure _ => rfl
  | liftBind _ cont ih =>
    simp only [PFunctor.FreeM.map, depth]
    congr 1
    exact Finset.sup_congr rfl fun r _ => ih r

@[simp] theorem depth_map {γ : Type u} (g : α → γ) (t : P.FreeM α) :
    depth (g <$> t) = depth t := by
  simpa only [PFunctor.FreeM.map_eq_map] using depth_freeMMap g t

theorem depth_freeMBind_le (t : P.FreeM α) (k : α → P.FreeM β) {d₂ : ℕ}
    (hk : ∀ a, depth (k a) ≤ d₂) :
    depth (PFunctor.FreeM.bind t k) ≤ depth t + d₂ := by
  induction t using PFunctor.FreeM.recOn with
  | pure a =>
    simp only [PFunctor.FreeM.bind, depth, zero_add]
    exact hk a
  | liftBind _ cont ih =>
    simp only [PFunctor.FreeM.bind, depth]
    have hsup : Finset.univ.sup (fun r => depth (PFunctor.FreeM.bind (cont r) k)) ≤
        Finset.univ.sup (fun r => depth (cont r)) + d₂ :=
      Finset.sup_le fun r _ =>
        (ih r).trans (Nat.add_le_add_right
          (Finset.le_sup (f := fun r' => depth (cont r')) (Finset.mem_univ r)) d₂)
    omega

theorem depth_bind_le {γ : Type u} (t : P.FreeM α) (k : α → P.FreeM γ) {d₂ : ℕ}
    (hk : ∀ a, depth (k a) ≤ d₂) :
    depth (t >>= k) ≤ depth t + d₂ := by
  simpa only [PFunctor.FreeM.bind_eq_bind] using depth_freeMBind_le t k hk

@[simp] theorem leaves_pure [DecidableEq α] (a : α) :
    leaves (pure a : P.FreeM α) = {a} := rfl

theorem leaves_liftBind [DecidableEq α] (q : P.A) (cont : P.B q → P.FreeM α) :
    leaves (liftBind q cont) = Finset.univ.biUnion fun r => leaves (cont r) := rfl

end Cslib.ForMathlib.PFunctor.FreeM
