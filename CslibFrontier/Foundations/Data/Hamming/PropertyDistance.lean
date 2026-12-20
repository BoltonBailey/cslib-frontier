/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Relative Hamming distance and distance to a property

Defines relative Hamming distance `Cslib.Hamming.relDist`, absolute and relative Hamming distance
to a nonempty property `Cslib.Hamming.distToProperty` and `Cslib.Hamming.relDistToProperty`, and
the `ε`-closeness and `ε`-farness predicates `Cslib.Hamming.IsEpsClose` and
`Cslib.Hamming.IsEpsFar` for functions on any finite domain
[O'Donnell, Definition 1.29][ODonnell2014].

For functions `f, g : ∀ a : α, β a` on a finite domain `α`, the relative Hamming distance is
`relDist f g = hammingDist f g / Fintype.card α`, which specializes to
`hammingDist f g / 2 ^ Fintype.card ι` on the Boolean cube `ι → Bool`
(`relDist_bitString_eq`). For a nonempty property `P : Set (∀ a, β a)` with witness
`hP : P.Nonempty`:

* `distToProperty f P hP` is the minimum Hamming distance from `f` to a member of `P`, constructed
  via `Nat.find` from `hP` so empty properties are excluded rather than returning a junk `0`;
* `relDistToProperty f P hP = distToProperty f P hP / Fintype.card α` is the relative distance
  `dist(f, P)`;
* `IsEpsClose f P ε` holds when `∃ g ∈ P, relDist f g ≤ ε`, equivalent to
  `relDistToProperty f P hP ≤ ε` (`isEpsClose_iff_relDistToProperty_le`);
* `IsEpsFar f P ε` is `∀ g ∈ P, ε < relDist f g`, the negation of `IsEpsClose f P ε` matching
  O'Donnell's Definition 1.29 ("otherwise we say they are `ε`-far"), equivalent to
  `ε < relDistToProperty f P hP` (`isEpsFar_iff_lt_relDistToProperty`).

## Main definitions

* `Cslib.Hamming.relDist`: relative Hamming distance between two functions on a finite domain.
* `Cslib.Hamming.distToProperty`, `Cslib.Hamming.relDistToProperty`: absolute and relative Hamming
  distance from a function to a nonempty set of functions.
* `Cslib.Hamming.IsEpsClose`, `Cslib.Hamming.IsEpsFar`: `ε`-closeness and `ε`-farness to a property.

## Main results

* `Cslib.Hamming.relDist_triangle`, `Cslib.Hamming.relDist_eq_zero_iff`: metric properties of
  relative Hamming distance.
* `Cslib.Hamming.exists_mem_hammingDist_eq_distToProperty`,
  `Cslib.Hamming.exists_mem_relDist_eq_relDistToProperty`: attainment on nonempty properties.
* `Cslib.Hamming.distToProperty_eq_zero_iff`, `Cslib.Hamming.relDistToProperty_eq_zero_iff`:
  vanishing characterization.
* `Cslib.Hamming.isEpsClose_iff_relDistToProperty_le`,
  `Cslib.Hamming.isEpsFar_iff_lt_relDistToProperty`,
  `Cslib.Hamming.isEpsFar_iff_not_isEpsClose`: characterizations of `ε`-closeness and `ε`-farness.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Hamming

variable {α : Type*} [Fintype α] {β : α → Type*} [∀ a, DecidableEq (β a)]

/-! ### Pairwise relative Hamming distance -/

/-- The **relative Hamming distance** between two functions on a finite domain `α`:
`hammingDist f g / Fintype.card α` [O'Donnell, Definition 1.10][ODonnell2014]. -/
noncomputable def relDist (f g : ∀ a, β a) : ℝ :=
  (hammingDist f g : ℝ) / Fintype.card α

/-- Formula for `relDist`. -/
theorem relDist_eq (f g : ∀ a, β a) : relDist f g = (hammingDist f g : ℝ) / Fintype.card α := by
  rfl

/-- On the Boolean cube `ι → Bool`, `relDist f g = hammingDist f g / 2 ^ Fintype.card ι`. -/
theorem relDist_bitString_eq {ι γ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq γ]
    (f g : (ι → Bool) → γ) :
    relDist f g = (hammingDist f g : ℝ) / 2 ^ Fintype.card ι := by
  simp [relDist_eq, Fintype.card_bool]

@[simp] theorem relDist_self (f : ∀ a, β a) : relDist f f = 0 := by
  simp [relDist_eq]

theorem relDist_comm (f g : ∀ a, β a) : relDist f g = relDist g f := by
  rw [relDist_eq, relDist_eq, hammingDist_comm]

theorem relDist_nonneg (f g : ∀ a, β a) : 0 ≤ relDist f g := by
  rw [relDist_eq]
  positivity

theorem relDist_le_one (f g : ∀ a, β a) : relDist f g ≤ 1 := by
  rw [relDist_eq]
  rcases eq_or_ne (Fintype.card α) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (by positivity : (0 : ℝ) < Fintype.card α)]
    exact_mod_cast hammingDist_le_card_fintype (x := f) (y := g)

theorem relDist_triangle (f g h : ∀ a, β a) : relDist f h ≤ relDist f g + relDist g h := by
  rw [relDist_eq, relDist_eq, relDist_eq, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast hammingDist_triangle f g h

theorem relDist_eq_zero_iff {f g : ∀ a, β a} : relDist f g = 0 ↔ f = g := by
  rcases isEmpty_or_nonempty α with hemp | hne
  · simp [Subsingleton.elim f g]
  · rw [relDist_eq, div_eq_zero_iff]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hpos, hammingDist_eq_zero]

/-! ### Distance to a nonempty property -/

/-- The **Hamming distance to a nonempty property** `P`: the least Hamming distance from `f` to a
member of `P`, constructed via `Nat.find` from the nonemptiness witness `hP`. -/
noncomputable def distToProperty (f : ∀ a, β a) (P : Set (∀ a, β a)) (hP : P.Nonempty) : ℕ :=
  open scoped Classical in
  Nat.find (show ∃ k, ∃ g ∈ P, hammingDist f g = k from
    let ⟨g, hg⟩ := hP; ⟨hammingDist f g, g, hg, rfl⟩)

/-- `distToProperty f P hP` is at most the Hamming distance to any member of `P`. -/
theorem distToProperty_le {f g : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty) (hg : g ∈ P) :
    distToProperty f P hP ≤ hammingDist f g := by
  classical
  exact Nat.find_min' _ ⟨g, hg, rfl⟩

/-- `distToProperty f P hP` is attained by some `g ∈ P`. -/
theorem exists_mem_hammingDist_eq_distToProperty (f : ∀ a, β a) {P : Set (∀ a, β a)}
    (hP : P.Nonempty) : ∃ g ∈ P, hammingDist f g = distToProperty f P hP := by
  classical
  exact Nat.find_spec (show ∃ k, ∃ g ∈ P, hammingDist f g = k from
    let ⟨g, hg⟩ := hP; ⟨hammingDist f g, g, hg, rfl⟩)

/-- `distToProperty f P hP = 0` iff `f ∈ P`. -/
theorem distToProperty_eq_zero_iff {f : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty) :
    distToProperty f P hP = 0 ↔ f ∈ P := by
  refine ⟨fun h => ?_,
    fun hf => Nat.le_zero.mp ((distToProperty_le hP hf).trans (hammingDist_self f).le)⟩
  obtain ⟨g, hg, hfg⟩ := exists_mem_hammingDist_eq_distToProperty f hP
  rwa [hammingDist_eq_zero.mp (hfg.trans h)]

theorem distToProperty_le_card (f : ∀ a, β a) {P : Set (∀ a, β a)} (hP : P.Nonempty) :
    distToProperty f P hP ≤ Fintype.card α := by
  have ⟨g, hg⟩ := hP
  exact (distToProperty_le hP hg).trans hammingDist_le_card_fintype

/-- The **relative Hamming distance to a nonempty property** `P`:
`dist(f, P) = min_{g ∈ P} dist(f, g)` [O'Donnell, Definition 1.29][ODonnell2014]. -/
noncomputable def relDistToProperty (f : ∀ a, β a) (P : Set (∀ a, β a)) (hP : P.Nonempty) : ℝ :=
  (distToProperty f P hP : ℝ) / Fintype.card α

/-- Formula for `relDistToProperty`. -/
theorem relDistToProperty_eq (f : ∀ a, β a) (P : Set (∀ a, β a)) (hP : P.Nonempty) :
    relDistToProperty f P hP = (distToProperty f P hP : ℝ) / Fintype.card α := by
  rfl

/-- On the Boolean cube `ι → Bool`, `relDistToProperty f P hP = distToProperty f P hP / 2 ^ |ι|`. -/
theorem relDistToProperty_bitString_eq {ι γ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq γ]
    (f : (ι → Bool) → γ) (P : Set ((ι → Bool) → γ)) (hP : P.Nonempty) :
    relDistToProperty f P hP = (distToProperty f P hP : ℝ) / 2 ^ Fintype.card ι := by
  simp [relDistToProperty_eq, Fintype.card_bool]

theorem relDistToProperty_nonneg (f : ∀ a, β a) (P : Set (∀ a, β a)) (hP : P.Nonempty) :
    0 ≤ relDistToProperty f P hP := by
  rw [relDistToProperty_eq]
  positivity

theorem relDistToProperty_le_one (f : ∀ a, β a) {P : Set (∀ a, β a)} (hP : P.Nonempty) :
    relDistToProperty f P hP ≤ 1 := by
  rw [relDistToProperty_eq]
  rcases eq_or_ne (Fintype.card α) 0 with h0 | hne
  · simp [h0]
  · rw [div_le_one (by positivity : (0 : ℝ) < Fintype.card α)]
    exact_mod_cast distToProperty_le_card f hP

theorem relDistToProperty_le {f g : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty)
    (hg : g ∈ P) : relDistToProperty f P hP ≤ relDist f g := by
  rw [relDistToProperty_eq, relDist_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (distToProperty_le hP hg)) (Nat.cast_nonneg _)

/-- `relDistToProperty f P hP` is attained by some `g ∈ P`. -/
theorem exists_mem_relDist_eq_relDistToProperty (f : ∀ a, β a) {P : Set (∀ a, β a)}
    (hP : P.Nonempty) : ∃ g ∈ P, relDist f g = relDistToProperty f P hP := by
  obtain ⟨g, hg, hfg⟩ := exists_mem_hammingDist_eq_distToProperty f hP
  exact ⟨g, hg, by rw [relDist_eq, relDistToProperty_eq, hfg]⟩

/-- `relDistToProperty f P hP = 0` iff `f ∈ P`. -/
theorem relDistToProperty_eq_zero_iff {f : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty) :
    relDistToProperty f P hP = 0 ↔ f ∈ P := by
  rw [relDistToProperty_eq]
  rcases isEmpty_or_nonempty α with hemp | hne
  · obtain ⟨g, hg⟩ := hP
    have hf : f ∈ P := Subsingleton.elim g f ▸ hg
    simp [Fintype.card_eq_zero, hf]
  · rw [div_eq_zero_iff]
    have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hpos, distToProperty_eq_zero_iff hP]

theorem relDistToProperty_of_mem {f : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty)
    (hf : f ∈ P) : relDistToProperty f P hP = 0 :=
  (relDistToProperty_eq_zero_iff hP).mpr hf

theorem le_relDistToProperty_iff {f : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty) {ε : ℝ} :
    ε ≤ relDistToProperty f P hP ↔ ∀ g ∈ P, ε ≤ relDist f g := by
  refine ⟨fun h g hg => h.trans (relDistToProperty_le hP hg), fun h => ?_⟩
  obtain ⟨g, hg, hfg⟩ := exists_mem_relDist_eq_relDistToProperty f hP
  simpa [hfg] using h g hg

theorem relDistToProperty_le_iff {f : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty) {ε : ℝ} :
    relDistToProperty f P hP ≤ ε ↔ ∃ g ∈ P, relDist f g ≤ ε := by
  refine ⟨fun h => ?_, fun ⟨g, hg, hfg⟩ => (relDistToProperty_le hP hg).trans hfg⟩
  obtain ⟨g, hg, hfg⟩ := exists_mem_relDist_eq_relDistToProperty f hP
  exact ⟨g, hg, hfg.le.trans h⟩

theorem lt_relDistToProperty_iff {f : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty) {ε : ℝ} :
    ε < relDistToProperty f P hP ↔ ∀ g ∈ P, ε < relDist f g := by
  refine ⟨fun h g hg => h.trans_le (relDistToProperty_le hP hg), fun h => ?_⟩
  obtain ⟨g, hg, hfg⟩ := exists_mem_relDist_eq_relDistToProperty f hP
  simpa [hfg] using h g hg

/-! ### `ε`-closeness and `ε`-farness -/

/-- `f` is **`ε`-close** to a property `P` when `relDist f g ≤ ε` for some `g ∈ P`
[O'Donnell, Definition 1.29][ODonnell2014]. -/
def IsEpsClose (f : ∀ a, β a) (P : Set (∀ a, β a)) (ε : ℝ) : Prop :=
  ∃ g ∈ P, relDist f g ≤ ε

/-- `f` is **`ε`-far** from a property `P` when `ε < relDist f g` for every `g ∈ P`, i.e., `f` is
not `ε`-close to `P` [O'Donnell, Definition 1.29][ODonnell2014]. -/
def IsEpsFar (f : ∀ a, β a) (P : Set (∀ a, β a)) (ε : ℝ) : Prop :=
  ∀ g ∈ P, ε < relDist f g

theorem isEpsClose_iff (f : ∀ a, β a) (P : Set (∀ a, β a)) (ε : ℝ) :
    IsEpsClose f P ε ↔ ∃ g ∈ P, relDist f g ≤ ε := by
  rfl

theorem isEpsFar_iff (f : ∀ a, β a) (P : Set (∀ a, β a)) (ε : ℝ) :
    IsEpsFar f P ε ↔ ∀ g ∈ P, ε < relDist f g := by
  rfl

/-- `f` is `ε`-far from `P` iff `f` is not `ε`-close to `P`. -/
theorem isEpsFar_iff_not_isEpsClose (f : ∀ a, β a) (P : Set (∀ a, β a)) (ε : ℝ) :
    IsEpsFar f P ε ↔ ¬ IsEpsClose f P ε := by
  simp only [isEpsFar_iff, isEpsClose_iff, not_exists, not_and, not_le]

/-- On a nonempty property `P`, `f` is `ε`-close to `P` iff `dist(f, P) ≤ ε`. -/
theorem isEpsClose_iff_relDistToProperty_le {f : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty)
    (ε : ℝ) : IsEpsClose f P ε ↔ relDistToProperty f P hP ≤ ε :=
  (relDistToProperty_le_iff hP).symm

/-- On a nonempty property `P`, `f` is `ε`-far from `P` iff `ε < dist(f, P)`. -/
theorem isEpsFar_iff_lt_relDistToProperty {f : ∀ a, β a} {P : Set (∀ a, β a)} (hP : P.Nonempty)
    (ε : ℝ) : IsEpsFar f P ε ↔ ε < relDistToProperty f P hP :=
  (lt_relDistToProperty_iff hP).symm

@[simp] theorem isEpsClose_singleton_iff (f g : ∀ a, β a) (ε : ℝ) :
    IsEpsClose f {g} ε ↔ relDist f g ≤ ε := by
  simp [isEpsClose_iff]

@[simp] theorem isEpsFar_singleton_iff (f g : ∀ a, β a) (ε : ℝ) :
    IsEpsFar f {g} ε ↔ ε < relDist f g := by
  simp [isEpsFar_iff]

/-! ### Boundary witnesses (`≤` vs `<` at exact distance) -/

private example :
    IsEpsClose (fun x : Fin 1 → Bool => x 0) {fun _ => false} (1 / 2) ∧
      ¬ IsEpsFar (fun x : Fin 1 → Bool => x 0) {fun _ => false} (1 / 2) := by
  have hd : relDist (fun x : Fin 1 → Bool => x 0) (fun _ => false) = 1 / 2 := by
    rw [relDist_bitString_eq]
    have h : hammingDist (fun x : Fin 1 → Bool => x 0) (fun _ => false) = 1 := by decide
    simp [h]
  simp [hd]

private example :
    IsEpsFar (fun x : Fin 1 → Bool => x 0) {fun _ => false} (1 / 4) ∧
      ¬ IsEpsClose (fun x : Fin 1 → Bool => x 0) {fun _ => false} (1 / 4) := by
  have hd : relDist (fun x : Fin 1 → Bool => x 0) (fun _ => false) = 1 / 2 := by
    rw [relDist_bitString_eq]
    have h : hammingDist (fun x : Fin 1 → Bool => x 0) (fun _ => false) = 1 := by decide
    simp [h]
  simp [hd]
  norm_num

end Cslib.Hamming
