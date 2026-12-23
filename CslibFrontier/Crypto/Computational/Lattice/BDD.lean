/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum

/-!
# Bounded distance decoding and closest vector predicates

This module defines encoding-free lattice problem predicates in the same single-lattice style as
`CslibFrontier/Crypto/Computational/Lattice/ShortestVector.lean` and
`CslibFrontier/Crypto/Computational/Lattice/GIVP.lean`:

* `Cslib.Crypto.CVP.IsSolution`: closest vector problem (`CVP`) solutions, `x ∈ L` minimizing
  `‖t - x‖` over `L` (general background: [MicciancioGoldwasser2002], [Peikert2016]).
* `Cslib.Crypto.BDD.IsValidInstance`, `Cslib.Crypto.BDD.IsSolution`: bounded distance decoding
  (`BDD_d`) promise instances (`∃ x ∈ L, ‖t - x‖ ≤ d`) and solutions (`x ∈ L ∧ ‖t - x‖ ≤ d`)
  (general background: [Peikert2016], [Regev2009]).

These are predicates on a single `ℤ`-submodule `L` of a real normed space `E`. They fix no
encoding of lattices or targets and no running-time bound; the structured Turing-machine input
`BDDInput` lives alongside its consumer in
`CslibFrontier/Crypto/Computational/Lattice/GapSVPFromBDD.lean`, and `GapSVPInput` in
`CslibFrontier/Crypto/Computational/Lattice/GapSVPHard.lean`.

## Main definitions

* `Cslib.Crypto.CVP.IsSolution`: solutions of exact `CVP`.
* `Cslib.Crypto.BDD.IsValidInstance`, `Cslib.Crypto.BDD.IsSolution`: valid instances and solutions
  of `BDD`.

## Main results

* `Cslib.Crypto.BDD.unique_of_lt_half_minimum`: below half the first minimum (`2 * d < λ₁(L)`),
  any two `BDD` solutions for `(L, d, t)` coincide.
* `Cslib.Crypto.BDD.IsSolution.cvp_of_le_half_minimum`: up to half the first minimum
  (`2 * d ≤ λ₁(L)`), every `BDD` solution is an exact `CVP` solution.
* `Cslib.Crypto.BDD.isSolution_smul_iff`, `Cslib.Crypto.BDD.isValidInstance_smul_iff`: scaling
  invariance of `BDD` solutions and valid instances under nonzero real scalars.

## References

Cited as general background for the lattice problem interfaces (exact section, page, and
definition locators were not locally inspected against the primary PDFs):

* [D. Micciancio and S. Goldwasser, *Complexity of Lattice Problems: A Cryptographic
  Perspective*][MicciancioGoldwasser2002]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016]
-/

public section

namespace Cslib.Crypto

open ZLattice

section Predicates

variable {E : Type*} [NormedAddCommGroup E]

/-- `x` solves the closest vector problem (`CVP`) on `(L, t)`: `x ∈ L` and `x` minimizes
`‖t - y‖` over all `y ∈ L`. -/
structure CVP.IsSolution (L : Submodule ℤ E) (t x : E) : Prop where
  /-- The solution is a vector of `L`. -/
  mem : x ∈ L
  /-- No lattice vector is strictly closer to `t` than `x`. -/
  dist_le : ∀ y ∈ L, ‖t - x‖ ≤ ‖t - y‖

/-- `(L, d, t)` is a valid bounded distance decoding (`BDD`) instance: some lattice vector lies
within distance `d` of the target `t`. -/
@[expose] def BDD.IsValidInstance (L : Submodule ℤ E) (d : ℝ) (t : E) : Prop :=
  ∃ x ∈ L, ‖t - x‖ ≤ d

/-- `x` solves bounded distance decoding (`BDD`) on `(L, d, t)`: `x ∈ L` and `‖t - x‖ ≤ d`. -/
structure BDD.IsSolution (L : Submodule ℤ E) (d : ℝ) (t x : E) : Prop where
  /-- The solution is a vector of `L`. -/
  mem : x ∈ L
  /-- The solution lies within distance `d` of `t`. -/
  dist_le : ‖t - x‖ ≤ d

/-- Below half the first minimum (`2 * d < λ₁(L)`), any two `BDD` solutions for `(L, d, t)` are
equal. Holds in any real normed group without requiring discreteness or properness: if `x ≠ y`,
then `λ₁(L) ≤ ‖x - y‖ ≤ ‖t - x‖ + ‖t - y‖ ≤ 2 * d`. -/
theorem BDD.unique_of_lt_half_minimum {L : Submodule ℤ E} {d : ℝ} {t x y : E}
    (hd : 2 * d < minimum L) (hx : BDD.IsSolution L d t x) (hy : BDD.IsSolution L d t y) :
    x = y := by
  by_contra hxy
  have hmin : minimum L ≤ ‖x - y‖ := minimum_le_norm_sub hx.mem hy.mem hxy
  have htri : ‖x - y‖ ≤ ‖t - y‖ + ‖t - x‖ := by
    have heq : x - y = (t - y) - (t - x) := by abel
    rw [heq]
    exact norm_sub_le (t - y) (t - x)
  linarith [hx.dist_le, hy.dist_le]

/-- Up to half the first minimum (`2 * d ≤ λ₁(L)`), every `BDD` solution is an exact `CVP`
solution (at `2 * d = λ₁(L)` solutions need not be unique, yet every solution still attains the
minimum distance to `t`). -/
theorem BDD.IsSolution.cvp_of_le_half_minimum {L : Submodule ℤ E} {d : ℝ} {t x : E}
    (hd : 2 * d ≤ minimum L) (hx : BDD.IsSolution L d t x) : CVP.IsSolution L t x := by
  refine ⟨hx.mem, fun y hy => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]
  · have hmin : minimum L ≤ ‖x - y‖ := minimum_le_norm_sub hx.mem hy hxy
    have htri : ‖x - y‖ ≤ ‖t - y‖ + ‖t - x‖ := by
      have heq : x - y = (t - y) - (t - x) := by abel
      rw [heq]
      exact norm_sub_le (t - y) (t - x)
    linarith [hx.dist_le]

end Predicates

section Scaling

open scoped Pointwise

/-- Scaling a lattice, target, and candidate vector by a nonzero real scalar `a` and the radius by
`|a|` preserves `BDD.IsSolution`. -/
theorem BDD.isSolution_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {a : ℝ} (ha : a ≠ 0) (d : ℝ) (t w : E) :
    BDD.IsSolution (a • L) (|a| * d) (a • t) (a • w) ↔ BDD.IsSolution L d t w := by
  have hmem : a • w ∈ a • L ↔ w ∈ L := by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨u, hu, huw⟩ => smul_right_injective E ha huw ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩
  have hdist : ‖a • t - a • w‖ ≤ |a| * d ↔ ‖t - w‖ ≤ d := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_le_mul_iff_right₀ (abs_pos.mpr ha)]
  exact ⟨fun h => ⟨hmem.mp h.mem, hdist.mp h.dist_le⟩,
    fun h => ⟨hmem.mpr h.mem, hdist.mpr h.dist_le⟩⟩

/-- Scaling a lattice and target by a nonzero real scalar `a` and the radius by `|a|` preserves
`BDD.IsValidInstance`. -/
theorem BDD.isValidInstance_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {a : ℝ} (ha : a ≠ 0) (d : ℝ) (t : E) :
    BDD.IsValidInstance (a • L) (|a| * d) (a • t) ↔ BDD.IsValidInstance L d t := by
  constructor
  · rintro ⟨x, hx, hdist⟩
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact ⟨w, hw, ((BDD.isSolution_smul_iff L ha d t w).mp ⟨hx, hdist⟩).dist_le⟩
  · rintro ⟨w, hw, hdist⟩
    have h := (BDD.isSolution_smul_iff L ha d t w).mpr ⟨hw, hdist⟩
    exact ⟨a • w, h.mem, h.dist_le⟩

end Scaling

/-! ### Checked boundary and non-vacuity examples -/

section Examples

private lemma mem_span_one_iff (x : ℝ) :
    x ∈ Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) ↔ ∃ k : ℤ, (k : ℝ) = x := by
  rw [Submodule.mem_span_singleton]
  exact exists_congr fun k => by simp

private lemma minimum_span_one :
    minimum (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) = 1 := by
  set Z := Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)
  have h1 : (1 : ℝ) ∈ Z := Submodule.subset_span rfl
  have hZ : Z ≠ ⊥ := (Submodule.ne_bot_iff Z).mpr ⟨1, h1, one_ne_zero⟩
  refine le_antisymm ?_ ((le_minimum_iff hZ).mpr fun v hv hv0 => ?_)
  · simpa only [norm_one] using minimum_le_norm h1 one_ne_zero
  · obtain ⟨k, rfl⟩ := (mem_span_one_iff v).mp hv
    have hk : k ≠ 0 := by
      intro h0
      exact hv0 (by simp [h0])
    rw [Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hk

private example : BDD.IsValidInstance (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) :=
  ⟨0, Submodule.zero_mem _, by norm_num⟩

private example :
    ¬ BDD.IsValidInstance (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 2) := by
  rintro ⟨x, hx, hdist⟩
  obtain ⟨k, rfl⟩ := (mem_span_one_iff x).mp hx
  rw [Real.norm_eq_abs, abs_le] at hdist
  have h1 : (k : ℝ) < 1 := by linarith
  have h2 : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : k < 1 := by exact_mod_cast h1
  have hk0 : 0 < k := by exact_mod_cast h2
  omega

private example : BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) 0 :=
  ⟨Submodule.zero_mem _, by norm_num⟩

private example : ¬ BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) 1 := by
  intro h
  have hd := h.dist_le
  norm_num at hd

private example : CVP.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 4) 0 := by
  have hx : BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) 0 :=
    ⟨Submodule.zero_mem _, by norm_num⟩
  have hmin : 2 * (1 / 3 : ℝ) ≤ minimum (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) := by
    rw [minimum_span_one]
    norm_num
  exact hx.cvp_of_le_half_minimum hmin

private example : ¬ CVP.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 4) 1 := by
  intro h
  have hd := h.dist_le 0 (Submodule.zero_mem _)
  norm_num at hd

private example :
    BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 2) (1 / 2) 0 ∧
    BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 2) (1 / 2) 1 ∧
    CVP.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 2) 0 ∧
    CVP.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 2) 1 ∧
    (0 : ℝ) ≠ 1 := by
  have h0 : BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 2) (1 / 2) 0 :=
    ⟨Submodule.zero_mem _, by norm_num⟩
  have h1 : BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 2) (1 / 2) 1 :=
    ⟨Submodule.subset_span rfl, by norm_num⟩
  have hmin : 2 * (1 / 2 : ℝ) ≤ minimum (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) := by
    rw [minimum_span_one]
    norm_num
  exact ⟨h0, h1, h0.cvp_of_le_half_minimum hmin, h1.cvp_of_le_half_minimum hmin, zero_ne_one⟩

private example :
    ∀ x y, BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) x →
      BDD.IsSolution (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) (1 / 3) (1 / 4) y → x = y := by
  have hmin : 2 * (1 / 3 : ℝ) < minimum (Submodule.span ℤ ({(1 : ℝ)} : Set ℝ)) := by
    rw [minimum_span_one]
    norm_num
  exact fun _ _ hx hy => BDD.unique_of_lt_half_minimum hmin hx hy

end Examples

end Cslib.Crypto
