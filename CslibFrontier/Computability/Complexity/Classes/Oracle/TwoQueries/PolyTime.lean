/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Hypothesis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.PolyTime

/-!
# The walk and the search of Lemma 6 run in polynomial time

The walk `Decomp.walk` of the self-reduction tree descends one node per step, so it is an
iteration of one step on a state recording the node, whether the walk has stopped and its output.
The search `Decomp.assign` fixes one variable per step. Both are
iterations of polynomial-time steps whose state grows by at most one bit, so they are polynomial
time when `p`, `q` and the tree are [Fortnow2026, Lemma 6].

## Main results

* `Cslib.Complexity.TwoQueries.Decomp.D_polyTime`: the walk `D (u, z)` is polynomial time.
* `Cslib.Complexity.TwoQueries.Decomp.V_polyTime`: the search `V (u, z)` is polynomial time.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The state of the walk: the current node, whether the walk has stopped, and its output. -/
private structure WalkState where
  /-- The current node. -/
  y : Str
  /-- Whether the walk has stopped. -/
  done : Bool
  /-- The output of the walk, once it has stopped. -/
  val : Bool

/-- The encoding of a state of the walk. -/
private enc_structure encWalk : WalkState where
  y : encBits, done : encBool, val : encBool

namespace TreeSystem.IsPoly

variable {T : TreeSystem}

/-- The node with computed arguments. -/
@[fun_prop]
theorem sub_pt' (hT : T.IsPoly) {γ : Type} {enc : γ ↪ List Bool} {fu fy : γ → Str}
    (hu : ComputableInPolyTime fu enc encBits) (hy : ComputableInPolyTime fy enc encBits) :
    ComputableInPolyTime (fun c => T.sub (fu c) (fy c)) enc encBits :=
  hT.sub_pt.comp (hu.prod hy)

/-- The leaf with computed arguments. -/
@[fun_prop]
theorem leaf_pt' (hT : T.IsPoly) {γ : Type} {enc : γ ↪ List Bool} {fu fy : γ → Str}
    (hu : ComputableInPolyTime fu enc encBits) (hy : ComputableInPolyTime fy enc encBits) :
    ComputableInPolyTime (fun c => T.leaf (fu c) (fy c)) enc encBool :=
  hT.leaf_pt.comp (hu.prod hy)

end TreeSystem.IsPoly

namespace Decomp

variable {T : TreeSystem} (d : Decomp T)

/-- **One step of the walk** of Lemma 6 from a node, for the pair `(u, z)`. -/
private def walkStep (uz : Str × Str) (st : WalkState) : WalkState :=
  if st.done then st
  else if d.agr uz.1 uz.2 st.y then ⟨st.y, true, d.p uz.1 uz.2 st.y false⟩
  else if !d.prd uz.1 uz.2 st.y then ⟨st.y, true, false⟩
  else if d.agr uz.1 uz.2 (st.y ++ [false]) then
    ⟨st.y, true, d.p uz.1 uz.2 (st.y ++ [false]) false⟩
  else if d.agr uz.1 uz.2 (st.y ++ [true]) then
    ⟨st.y, true, d.p uz.1 uz.2 (st.y ++ [true]) false⟩
  else if d.prd uz.1 uz.2 (st.y ++ [false]) then ⟨st.y ++ [false], false, false⟩
  else if d.prd uz.1 uz.2 (st.y ++ [true]) then ⟨st.y ++ [true], false, false⟩
  else ⟨st.y, true, false⟩

/-- The output of the walk read off its state after the last step. -/
private def walkResult (uz : Str × Str) (st : WalkState) : Bool :=
  if st.done then st.val else if d.agr uz.1 uz.2 st.y then d.p uz.1 uz.2 st.y false else false

private theorem walkStep_done (uz : Str × Str) (y : Str) (v : Bool) :
    d.walkStep uz ⟨y, true, v⟩ = ⟨y, true, v⟩ := by
  simp [walkStep]

private theorem walkStep_iterate_done (uz : Str × Str) (n : ℕ) (y : Str) (v : Bool) :
    (d.walkStep uz)^[n] ⟨y, true, v⟩ = ⟨y, true, v⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, walkStep_done, ih]

/-- **The walk is the iteration of its step.** -/
private theorem walk_eq_iterate (u z : Str) : ∀ (n : ℕ) (y : Str),
    d.walk u z n y = d.walkResult (u, z) ((d.walkStep (u, z))^[n] ⟨y, false, false⟩) := by
  intro n
  induction n with
  | zero =>
    intro y
    simp only [walk, walkResult, Function.iterate_zero, id_eq, Bool.false_eq_true, ↓reduceIte]
    rfl
  | succ n ih =>
    intro y
    rw [Function.iterate_succ_apply]
    by_cases h1 : d.agr u z y = true
    · simp [walk, walkStep, h1, walkStep_iterate_done, walkResult]
    by_cases h2 : d.prd u z y = false
    · simp [walk, walkStep, h1, h2, walkStep_iterate_done, walkResult]
    by_cases h3 : d.agr u z (y ++ [false]) = true
    · simp [walk, walkStep, h1, h2, h3, walkStep_iterate_done, walkResult]
    by_cases h4 : d.agr u z (y ++ [true]) = true
    · simp [walk, walkStep, h1, h2, h3, h4, walkStep_iterate_done, walkResult]
    by_cases h5 : d.prd u z (y ++ [false]) = true
    · simp [walk, walkStep, h1, h2, h3, h4, h5, ih]
    by_cases h6 : d.prd u z (y ++ [true]) = true
    · simp [walk, walkStep, h1, h2, h3, h4, h5, h6, ih]
    · simp [walk, walkStep, h1, h2, h3, h4, h5, h6, walkStep_iterate_done, walkResult]

/-- The walk from the root is the result of `depth` steps from the root. -/
private theorem D_eq_iterate (u z : Str) :
    d.D u z = d.walkResult (u, z) ((d.walkStep (u, z))^[T.depth u] ⟨[], false, false⟩) :=
  d.walk_eq_iterate u z _ _

/-- `V u z` is the leaf test of the assignment found. -/
private theorem V_eq_leaf (u z : Str) : d.V u z = T.leaf z (d.assign u z (T.depth z)) := by
  unfold V Vs
  split_ifs with h <;> simp [h]

/-- **One step of the search**: fix the next variable. -/
private def assignStep (uz : Str × Str) (a : Str) : Str :=
  a ++ [d.D uz.1 (T.sub uz.2 (a ++ [true]))]

/-- The search is the iteration of its step. -/
private theorem assign_eq_iterate (u z : Str) (n : ℕ) :
    d.assign u z n = (d.assignStep (u, z))^[n] [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

private theorem agr_eq_decide (u z y : Str) :
    d.agr u z y = decide (d.p u z y false = d.p u z y true) := by
  unfold agr
  cases d.p u z y false <;> cases d.p u z y true <;> rfl

private theorem prd_eq_not (u z y : Str) : d.prd u z y = !d.p u z y false := rfl

section PolyTime

variable {d}

/-- `agr` with computed arguments. -/
@[fun_prop]
theorem IsPoly.agr_pt' (hd : d.IsPoly) {γ : Type} {enc : γ ↪ List Bool} {fu fz fy : γ → Str}
    (hu : ComputableInPolyTime fu enc encBits) (hz : ComputableInPolyTime fz enc encBits)
    (hy : ComputableInPolyTime fy enc encBits) :
    ComputableInPolyTime (fun c => d.agr (fu c) (fz c) (fy c)) enc encBool := by
  simp only [agr_eq_decide]
  exact (hd.p_pt' hu hz hy (ComputableInPolyTime.const false)).decide_eq'
    (hd.p_pt' hu hz hy (ComputableInPolyTime.const true))

/-- `prd` with computed arguments. -/
@[fun_prop]
theorem IsPoly.prd_pt' (hd : d.IsPoly) {γ : Type} {enc : γ ↪ List Bool} {fu fz fy : γ → Str}
    (hu : ComputableInPolyTime fu enc encBits) (hz : ComputableInPolyTime fz enc encBits)
    (hy : ComputableInPolyTime fy enc encBits) :
    ComputableInPolyTime (fun c => d.prd (fu c) (fz c) (fy c)) enc encBool := by
  simp only [prd_eq_not]
  have := hd.p_pt' hu hz hy (ComputableInPolyTime.const false)
  fun_prop

/-- One step of the walk is polynomial time. -/
private theorem walkStep_pt (hd : d.IsPoly) :
    ComputableInPolyTime (fun x : (Str × Str) × WalkState => d.walkStep x.1 x.2)
      (encProd (encProd encBits encBits) encWalk) encWalk := by
  have _ := hd
  polytime [walkStep]

/-- The output of the walk is polynomial time in the state. -/
private theorem walkResult_pt (hd : d.IsPoly) :
    ComputableInPolyTime (fun x : (Str × Str) × WalkState => d.walkResult x.1 x.2)
      (encProd (encProd encBits encBits) encWalk) encBool := by
  have _ := hd
  polytime [walkResult]

/-- **The walk `D (u, z)` is computable in polynomial time.** -/
theorem D_polyTime (hT : T.IsPoly) (hd : d.IsPoly) :
    ComputableInPolyTime (fun x : Str × Str => d.D x.1 x.2) (encProd encBits encBits) encBool := by
  have hit : ComputableInPolyTime
      (fun x : Str × Str => (d.walkStep x)^[T.depth x.1] ⟨[], false, false⟩)
      (encProd encBits encBits) encWalk :=
    iterateWith_of_bounded_growth (encPar := encProd encBits encBits) (par := fun x => x)
      (count := fun x : Str × Str => T.depth x.1) (init := fun _ => ⟨[], false, false⟩)
      (step := fun uz st => d.walkStep uz st) (by polytime) (hT.depth_pt.comp (.fst _ _))
      (by polytime) (walkStep_pt hd) (growth := fun _ => 2)
      (PolyBounded.of_forall_le 2 0 fun x => by simp)
      fun x st => by
        obtain ⟨y, dn, v⟩ := st
        simp only [walkStep]
        split_ifs <;> simp <;> omega
  have hres := (walkResult_pt hd).comp (ComputableInPolyTime.id'.prod hit)
  have : (fun x : Str × Str => d.D x.1 x.2) =
      fun x => d.walkResult x ((d.walkStep x)^[T.depth x.1] ⟨[], false, false⟩) :=
    funext fun x => d.D_eq_iterate x.1 x.2
  rw [this]
  exact hres

/-- `D` with computed arguments. -/
@[fun_prop]
theorem D_pt' (hT : T.IsPoly) (hd : d.IsPoly) {γ : Type} {enc : γ ↪ List Bool}
    {fu fz : γ → Str} (hu : ComputableInPolyTime fu enc encBits)
    (hz : ComputableInPolyTime fz enc encBits) :
    ComputableInPolyTime (fun c => d.D (fu c) (fz c)) enc encBool :=
  (D_polyTime hT hd).comp (hu.prod hz)

/-- One step of the search is polynomial time. -/
private theorem assignStep_pt (hT : T.IsPoly) (hd : d.IsPoly) :
    ComputableInPolyTime (fun x : (Str × Str) × Str => d.assignStep x.1 x.2)
      (encProd (encProd encBits encBits) encBits) encBits := by
  have _ := hd
  have _ := hT
  polytime [assignStep]

/-- **The search `assign (u, z)` is computable in polynomial time.** -/
private theorem assign_polyTime (hT : T.IsPoly) (hd : d.IsPoly) :
    ComputableInPolyTime (fun x : Str × Str => d.assign x.1 x.2 (T.depth x.2))
      (encProd encBits encBits) encBits := by
  have hit : ComputableInPolyTime
      (fun x : Str × Str => (d.assignStep x)^[T.depth x.2] [])
      (encProd encBits encBits) encBits :=
    iterateWith_of_bounded_growth (encPar := encProd encBits encBits) (par := fun x => x)
      (count := fun x : Str × Str => T.depth x.2) (init := fun _ => ([] : Str))
      (step := fun uz a => d.assignStep uz a) (by polytime) (hT.depth_pt.comp (.snd _ _))
      (by polytime) (assignStep_pt hT hd) (growth := fun _ => 1)
      (PolyBounded.of_forall_le 1 0 fun x => by simp)
      fun x a => by simp [assignStep]
  have : (fun x : Str × Str => d.assign x.1 x.2 (T.depth x.2)) =
      fun x => (d.assignStep x)^[T.depth x.2] [] :=
    funext fun x => d.assign_eq_iterate x.1 x.2 _
  rw [this]
  exact hit

/-- **The search `V (u, z)` is computable in polynomial time.** -/
theorem V_polyTime (hT : T.IsPoly) (hd : d.IsPoly) :
    ComputableInPolyTime (fun x : Str × Str => d.V x.1 x.2) (encProd encBits encBits) encBool := by
  have _ := hT
  have _ := assign_polyTime hT hd
  have : (fun x : Str × Str => d.V x.1 x.2) =
      fun x => T.leaf x.2 (d.assign x.1 x.2 (T.depth x.2)) :=
    funext fun x => d.V_eq_leaf x.1 x.2
  rw [this]
  polytime

end PolyTime

end Decomp

end Cslib.Complexity.TwoQueries
