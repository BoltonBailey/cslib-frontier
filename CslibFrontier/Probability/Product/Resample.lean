/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Expect

/-!
# Resampling one coordinate of a product distribution

Holding one coordinate of an independent product fixed is overwriting it after sampling
(`pi_update_pure`). Consequently an average over the product may first draw the whole tuple and
then redraw one coordinate independently (`sum_pi_mul_update`). This is the step that fixes all
coordinates but one in coordinate-wise averaging arguments.

## Main results

* `Cslib.Probability.PMF.pi_pure`: an independent product of point masses is a point mass.
* `Cslib.Probability.PMF.pi_update_pure`: fixing a coordinate is overwriting it.
* `Cslib.Probability.PMF.sum_pi_mul_update`: an average over a product equals the average with one
  coordinate redrawn independently.
* `Cslib.Probability.PMF.bind_pi_function_update`: drawing a coordinate from `q` and updating an
  independent product draw equals binding over `pi (Function.update p i q)`.
* `Cslib.Probability.PMF.pi_bind_update_coord`: applying a kernel to one coordinate
  replaces only that coordinate’s marginal.
* `Cslib.Probability.PMF.bind_map_pi_eq_map_eval`: a fresh draw from coordinate `j`'s law may be
  replaced by coordinate `j` of the product draw when the map ignores that coordinate.
* `Cslib.Probability.PMF.bind_pi_const_update_swap`: single-point involutive swap between an i.i.d.
  product table `pi (fun _ => d)` and an independent draw `v ← d`.
* `Cslib.Probability.PMF.uniformOfFintype_bind_entry`: exchanging a single `(i₀, j₀)` coordinate
  of a uniform two-dimensional table with an independent uniform draw when the continuation ignores
  updates at `(i₀, j₀)`.
-/

public section

namespace Cslib.Probability.PMF

/-- An independent product of point masses is the point mass at the tuple. -/
theorem pi_pure {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)] (x : ∀ i, α i) :
    pi (fun i => PMF.pure (x i)) = PMF.pure x := by
  classical
  ext y
  simp only [pi_apply, PMF.pure_apply]
  by_cases h : y = x
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by simpa [funext_iff] using h
    simpa [h] using Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}

/-- Fixing a coordinate of an independent product to `v` is the same as overwriting it with `v`
after sampling. -/
theorem pi_update_pure [∀ i, Finite (α i)] (p : ∀ i, PMF (α i)) (i : ι) (v : α i) :
    pi (Function.update p i (PMF.pure v)) = (pi p).map fun y => Function.update y i v := by
  let overwrite : ∀ j, α j → α j := Function.update (fun j => id) i fun _ => v
  have hlaw : (fun j => (p j).map (overwrite j)) = Function.update p i (PMF.pure v) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [overwrite, Function.update_self]
      exact PMF.map_const (p j) v
    · simp [overwrite, hj, PMF.map_id]
  have hmap : (fun (y : ∀ j, α j) j => overwrite j (y j)) = fun y => Function.update y i v := by
    funext y j
    by_cases hj : j = i
    · subst hj
      simp [overwrite]
    · simp [overwrite, hj]
  rw [← hlaw, pi_map, hmap]

/-- **Resampling a coordinate.** Averaging `F` over an independent product is the same as drawing
a tuple and then redrawing coordinate `i` independently from its own law. -/
theorem sum_pi_mul_update [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (i : ι)
    (F : (∀ j, α j) → ℝ) :
    ∑ y, (pi p y).toReal * F y =
      ∑ y, (pi p y).toReal * ∑ v, (p i v).toReal * F (Function.update y i v) := by
  conv_lhs => rw [← pi_bind_update p i]
  rw [sum_bind_mul]
  simp only [pi_update_pure, sum_map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Drawing coordinate `i` from `q` and overwriting `i` in a draw from `pi p` is the same as
drawing from `pi (Function.update p i q)`. -/
theorem bind_pi_function_update [∀ i, Finite (α i)] {γ : Type*}
    (p : ∀ j, PMF (α j)) (i : ι) (q : PMF (α i)) (F : (∀ j, α j) → PMF γ) :
    q.bind (fun r => (pi p).bind fun rest => F (Function.update rest i r)) =
      (pi (Function.update p i q)).bind F := by
  rw [← pi_bind_update (Function.update p i q) i, PMF.bind_bind, Function.update_self]
  congr 1 with r : 1
  simp only [Function.update_idem]
  rw [pi_update_pure, PMF.bind_map]
  rfl

/-- Applying a kernel to one coordinate of a product law replaces that coordinate's marginal. -/
theorem pi_bind_update_coord [∀ i, Finite (α i)] (p : ∀ j, PMF (α j)) (i : ι)
    (K : α i → PMF (α i)) :
    (pi p).bind (fun x => (K (x i)).map (Function.update x i)) =
      pi (Function.update p i ((p i).bind K)) := by
  rw [← bind_pi_update p i (fun v x => (K v).map (Function.update x i))]
  conv_rhs =>
    rw [← PMF.bind_pure (pi (Function.update p i ((p i).bind K))),
      ← bind_pi_function_update, PMF.bind_bind]
  congr 1 with v : 1
  rw [pi_update_pure, PMF.bind_map]
  simp only [Function.comp_def, ← PMF.bind_pure_comp, Function.update_idem]
  rw [PMF.bind_comm (pi p) (K v)]

omit [DecidableEq ι] in
/-- **Resampling an ignored coordinate.** If `g v y` does not depend on coordinate `j` of `y`, then
feeding `g` a fresh draw `v` from `p j` and an independent product draw `y` is the same as feeding
it coordinate `j` of `y` itself. -/
theorem bind_map_pi_eq_map_eval [∀ i, Finite (α i)] {γ : Type*} (p : ∀ i, PMF (α i)) (j : ι)
    (g : α j → (∀ i, α i) → γ)
    (hg : ∀ v y₁ y₂, (∀ i, i ≠ j → y₁ i = y₂ i) → g v y₁ = g v y₂) :
    (p j).bind (fun v => (pi p).map (g v)) = (pi p).map fun y => g (y j) y := by
  classical
  have hfn (v : α j) (rest : ∀ i, α i) :
      g v rest = g ((Function.update rest j v) j) (Function.update rest j v) := by
    rw [Function.update_self]
    exact hg v rest _ fun i hi => (Function.update_of_ne hi v rest).symm
  have hbind := bind_pi_function_update p j (p j) fun z => PMF.pure (g (z j) z)
  rw [Function.update_eq_self] at hbind
  simpa [PMF.map, Function.comp_def, hfn] using hbind

/-- Single-point involutive swap between an i.i.d. product table `f ← pi (fun _ => d)` and an
independent draw `v ← d`: swapping `f x₀` with `v` preserves the joint law. -/
theorem bind_pi_const_update_swap {α γ : Type*} [Finite α]
    (d : PMF α) (x₀ : ι) (F : (ι → α) → α → PMF γ) :
    (pi (fun _ : ι => d)).bind (fun f => d.bind fun v => F f v) =
      (pi (fun _ : ι => d)).bind fun f => d.bind fun v =>
        F (Function.update f x₀ v) (f x₀) := by
  have step (G : α → (ι → α) → PMF γ) :
      (pi (fun _ : ι => d)).bind (fun f => G (f x₀) f) =
        d.bind fun w => (pi (fun _ : ι => d)).bind fun f => G w (Function.update f x₀ w) := by
    rw [← bind_pi_update (fun _ : ι => d) x₀ G]
    congr 1 with w : 1
    rw [pi_update_pure, PMF.bind_map]
    rfl
  rw [step (fun w f => d.bind fun v => F f v),
    step (fun w f => d.bind fun v => F (Function.update f x₀ v) w)]
  conv_lhs => enter [2, w]; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg d.bind (funext fun v => ?_)
  conv_rhs => enter [2, f]; simp only [Function.update_idem]
  exact PMF.bind_comm _ _ _

/-- Exchanging a single `(i₀, j₀)` coordinate of a uniform table `ι → κ → α` with an independent
uniform draw `a : α` when the continuation ignores updates at `(i₀, j₀)`. -/
theorem uniformOfFintype_bind_entry {ι κ α ε : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype α] [Nonempty α]
    (i₀ : ι) (j₀ : κ) (f : (ι → κ → α) → α → PMF ε)
    (hignore : ∀ g a, f (Function.update g i₀ (Function.update (g i₀) j₀ a)) = f g) :
    ((PMF.uniformOfFintype (ι → κ → α)).bind fun g => f g (g i₀ j₀)) =
      (PMF.uniformOfFintype (ι → κ → α)).bind fun g =>
        (PMF.uniformOfFintype α).bind fun a => f g a := by
  rw [bind_uniformOfFintype_update i₀ (fun g => f g (g i₀ j₀))]
  simp only [Function.update_self]
  rw [PMF.bind_comm]
  have hrow (g : ι → κ → α) :
      ((PMF.uniformOfFintype (κ → α)).bind fun row => f (Function.update g i₀ row) (row j₀)) =
        (PMF.uniformOfFintype α).bind fun a =>
          (PMF.uniformOfFintype (κ → α)).bind fun row => f (Function.update g i₀ row) a := by
    rw [bind_uniformOfFintype_update j₀ (fun row => f (Function.update g i₀ row) (row j₀))]
    refine congrArg _ (funext fun a => congrArg _ (funext fun row => ?_))
    simp only [Function.update_self]
    simpa only [Function.update_idem, Function.update_self] using
      congrFun (hignore (Function.update g i₀ row) a) a
  simp only [hrow]
  rw [PMF.bind_comm]
  have hcol (a : α) :
      ((PMF.uniformOfFintype (ι → κ → α)).bind fun g =>
        (PMF.uniformOfFintype (κ → α)).bind fun row => f (Function.update g i₀ row) a) =
        (PMF.uniformOfFintype (ι → κ → α)).bind fun g => f g a := by
    rw [PMF.bind_comm]
    exact (bind_uniformOfFintype_update i₀ (fun g => f g a)).symm
  simp only [hcol]
  exact PMF.bind_comm _ _ _

end Cslib.Probability.PMF
