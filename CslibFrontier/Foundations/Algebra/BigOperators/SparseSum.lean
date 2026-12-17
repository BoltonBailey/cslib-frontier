/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Functions as finite sums of terms with endpoints

A function on a large set is often a sum of few terms, each of which contributes a value at one
point, its *endpoint*, or nowhere. Such presentations are closed under sums, scaling, restriction,
composition along kernels and change of variables. A program that enumerates the terms, compares
endpoints and knows the values can evaluate the function without its domain.

## Main definitions

* `Cslib.SparseSum`: a family of terms presents a function.

## Main results

* `Cslib.SparseSum.sum`, `Cslib.SparseSum.const_mul`, `Cslib.SparseSum.sub_bool`,
  `Cslib.SparseSum.filter`, `Cslib.SparseSum.comp`, `Cslib.SparseSum.map`,
  `Cslib.SparseSum.reindex`: the operations.
* `Cslib.SparseSum.eq_zero`: a function vanishes where no term ends.
-/

public section

open scoped BigOperators

namespace Cslib

/-- The terms `c : C`, with the endpoints `pt c` and the values `val c`, present the function
`f`. -/
@[expose] def SparseSum {ι C : Type*} [Fintype C] [DecidableEq ι] (pt : C → Option ι) (val : C → ℝ)
    (f : ι → ℝ) : Prop :=
  ∀ y, f y = ∑ c, if pt c = some y then val c else 0

namespace SparseSum

variable {ι κ C D : Type*} [Fintype C] [Fintype D] [DecidableEq ι] [DecidableEq κ]
  {pt : C → Option ι} {val : C → ℝ} {f : ι → ℝ}

/-- The zero function. -/
theorem zero : SparseSum (fun _ : C => (none : Option ι)) (fun _ => 0) 0 := fun y => by simp

/-- A function with an injective list of points that covers its support. -/
theorem of_ports {pt : C → Option ι} (hinj : ∀ c c' y, pt c = some y → pt c' = some y → c = c')
    (hcov : ∀ y, f y ≠ 0 → ∃ c, pt c = some y) :
    SparseSum pt (fun c => (pt c).elim 0 f) f := fun y => by
  by_cases hy : ∃ c, pt c = some y
  · obtain ⟨c, hc⟩ := hy
    rw [Finset.sum_eq_single c]
    · simp [hc]
    · intro c' _ hne
      rw [ite_eq_right]
      exact fun hc' => hne (hinj _ _ _ hc' hc)
    · exact fun h => absurd (Finset.mem_univ c) h
  · have h0 : f y = 0 := by
      by_contra h
      exact hy (hcov y h)
    rw [h0]
    refine (Finset.sum_eq_zero fun c _ => ite_eq_right fun hc => hy ⟨c, hc⟩).symm

/-- A sum of functions. -/
theorem sum {C : D → Type*} [∀ d, Fintype (C d)] {pt : ∀ d, C d → Option ι} {val : ∀ d, C d → ℝ}
    {f : D → ι → ℝ} (h : ∀ d, SparseSum (pt d) (val d) (f d)) :
    SparseSum (C := Σ d, C d) (fun c => pt c.1 c.2) (fun c => val c.1 c.2)
      fun y => ∑ d, f d y := fun y => by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun d _ => h d y

/-- A sum of functions with the same type of terms. -/
theorem sum_prod {pt : D → C → Option ι} {val : D → C → ℝ} {f : D → ι → ℝ}
    (h : ∀ d, SparseSum (pt d) (val d) (f d)) :
    SparseSum (C := D × C) (fun c => pt c.1 c.2) (fun c => val c.1 c.2)
      fun y => ∑ d, f d y := fun y => by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun d _ => h d y

/-- A multiple of a function. -/
theorem const_mul (h : SparseSum pt val f) (a : ℝ) :
    SparseSum pt (fun c => a * val c) fun y => a * f y := fun y => by
  dsimp only
  rw [h y, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

/-- A difference of two functions: a term is a sign and a term of one of them. -/
theorem sub_bool {pt : Bool → C → Option ι} {val : Bool → C → ℝ} {f : Bool → ι → ℝ}
    (h : ∀ b, SparseSum (pt b) (val b) (f b)) :
    SparseSum (C := Bool × C) (fun c => pt c.1 c.2) (fun c => (if c.1 then 1 else -1) * val c.1 c.2)
      fun y => f true y - f false y := fun y => by
  refine Eq.trans ?_ (sum_prod (fun b => (h b).const_mul (if b then 1 else -1)) y)
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg]

/-- The restriction of a function to a set. -/
theorem filter (h : SparseSum pt val f) (Q : ι → Prop) [DecidablePred Q] :
    SparseSum (fun c => (pt c).filter fun y => decide (Q y)) val fun y => if Q y then f y else 0 :=
  fun y => by
  dsimp only
  split_ifs with hy
  · rw [h y]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : (pt c).filter (fun y => decide (Q y)) = some y ↔ pt c = some y := by
      rw [Option.filter_eq_some_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, by simpa using hy⟩⟩
    simp only [this]
  · refine (Finset.sum_eq_zero fun c _ => ite_eq_right ?_).symm
    rw [Option.filter_eq_some_iff]
    exact fun h => hy (by simpa using h.2)

/-- A condition that does not depend on the point. -/
theorem ite (h : SparseSum pt val f) (p : Prop) [Decidable p] :
    SparseSum (fun c => if p then pt c else none) val fun y => if p then f y else 0 := fun y => by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using h y
  · simp [hp]

/-- A change of the terms along a bijection. -/
theorem reindex (h : SparseSum pt val f) (e : D ≃ C) :
    SparseSum (fun c => pt (e c)) (fun c => val (e c)) f := fun y =>
  (h y).trans (e.sum_comp fun c => if pt c = some y then val c else 0).symm

/-- A function vanishes at points that are not the endpoint of a term. -/
theorem eq_zero (h : SparseSum pt val f) {y : ι} (hy : ∀ c, pt c ≠ some y) : f y = 0 :=
  (h y).trans (Finset.sum_eq_zero fun c _ => ite_eq_right (hy c))

/-- **The composition with a kernel.** -/
theorem comp [Fintype κ] {pt : C → Option κ} {val : C → ℝ} {f : κ → ℝ} (h : SparseSum pt val f)
    {pt' : κ → D → Option ι} {val' : κ → D → ℝ} {g : κ → ι → ℝ}
    (hg : ∀ z, SparseSum (pt' z) (val' z) (g z)) :
    SparseSum (C := C × D) (fun c => (pt c.1).bind fun z => pt' z c.2)
      (fun c => (pt c.1).elim 0 fun z => val c.1 * val' z c.2)
      fun y => ∑ z, f z * g z y := fun y => by
  have hpt (c : C) : (∑ d, if (pt c).bind (fun z => pt' z d) = some y then
      (pt c).elim 0 fun z => val c * val' z d else 0) =
        ∑ z, (if pt c = some z then val c else 0) * g z y := by
    rcases hc : pt c with _ | z
    · simp
    · simp only [Option.bind_some, Option.elim_some, Option.some.injEq]
      rw [Finset.sum_eq_single z (fun z' _ hz => by rw [ite_eq_right (Ne.symm hz), zero_mul])
        (fun h => absurd (Finset.mem_univ z) h), ite_eq_left rfl, hg z y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [Fintype.sum_prod_type]
  simp only [hpt]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by rw [h z, Finset.sum_mul]

/-- A change of variables along a partial injection `e` with the partial inverse `r`. -/
theorem map (h : SparseSum pt val f) {e : ι → Option κ} {r : κ → Option ι}
    (her : ∀ x y, e x = some y ↔ r y = some x) :
    SparseSum (fun c => (pt c).bind e) val fun y => (r y).elim 0 f := fun y => by
  dsimp only
  rcases hr : r y with _ | x
  · refine (Finset.sum_eq_zero fun c _ => ite_eq_right fun hc => ?_).symm
    obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 hc
    rw [(her x y).1 hx] at hr
    simp at hr
  · rw [Option.elim_some, h x]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : (pt c).bind e = some y ↔ pt c = some x := by
      rw [Option.bind_eq_some_iff]
      refine ⟨fun ⟨x', h', hx'⟩ => ?_, fun h => ⟨x, h, (her x y).2 hr⟩⟩
      rw [(her x' y).1 hx'] at hr
      rw [h', Option.some.inj hr]
    simp only [this]

end SparseSum

end Cslib
