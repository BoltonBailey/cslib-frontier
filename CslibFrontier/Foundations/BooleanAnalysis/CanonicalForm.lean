/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Fourier canonical forms under coordinate and signed permutations

Formalizes Golomb's Fourier-lexicographic canonical form algorithm
[O'Donnell, Exercise 1.30(b), (c), (e)][ODonnell2014] for real (in particular `±1`-valued Boolean)
functions on the cube `ι → Bool` over a finite linearly ordered coordinate type `ι`:

1. Start with `P₀` equal to the whole symmetry group (coordinate permutations `π ∈ Equiv.Perm ι`
   for parts (b)–(c), or signed coordinate permutations `(π, s) ∈ Equiv.Perm ι × (ι → Bool)` for
   part (e)).
2. For each `k = 1, …, n`, define `P_k` to be the subset of `P_{k-1}` maximizing the degree-`k`
   Fourier coefficient vector `(f^g)^(S)` (`|S| = k`, listed in lexicographic order of `S`) in
   lexicographic order on `ℝ^{C(n, k)}`.
3. Define `can(f) = f^g` for any `g ∈ P_n`.

Because every symmetry acts by a bijection on the cube, `f̂(∅) = 𝔼[f]` is invariant, and membership
in `P_n` fixes all remaining Fourier coefficients `f̂(S)` for `1 ≤ |S| ≤ n`, so `can(f)` is
independent of the choice of `g ∈ P_n` (`BitString.eq_of_mem_canonicalSet`, part (b)). Moreover,
`can(f)` is isomorphic to `f` and invariant across each isomorphism class
(`BitString.exists_permAct_eq_canonicalForm`, `BitString.canonicalForm_eq_of_permAct`, part (c);
and `BitString.exists_signedPermAct_eq_signedCanonicalForm`,
`BitString.signedCanonicalForm_eq_of_signedPermAct`, part (e)).

Part (d) of Exercise 1.30 (an `Õ(2ⁿ)` running-time bound when degree-`1` coefficients are distinct)
is not formalized here.

## Main definitions

* `Cslib.BitString.permAct`: coordinate permutation action `f^π(x) = f(x ∘ π)`.
* `Cslib.BitString.signedPermAct`: signed coordinate permutation action
  `f^{π, s}(x) = f(i ↦ x (π i) ^^ s i)`.
* `Cslib.BitString.levelSets`: the `k`-subsets of `ι` in lexicographic order.
* `Cslib.BitString.levelFourierProfile`: the degree-`k` Fourier coefficients in that order.
* `Cslib.BitString.canonicalSet`, `Cslib.BitString.canonicalForm`: the sets `P_k` and canonical
  form under coordinate permutations.
* `Cslib.BitString.signedCanonicalSet`, `Cslib.BitString.signedCanonicalForm`: the sets `P_k` and
  canonical form under signed coordinate permutations.

## Main results

* `Cslib.BitString.canonicalSet_nonempty`, `Cslib.BitString.eq_of_mem_canonicalSet`:
  well-definedness of `canonicalForm` (Exercise 1.30(b)).
* `Cslib.BitString.exists_permAct_eq_canonicalForm`, `Cslib.BitString.canonicalForm_eq_of_permAct`:
  `canonicalForm` is a canonical form under coordinate permutations (Exercise 1.30(c)).
* `Cslib.BitString.signedCanonicalSet_nonempty`, `Cslib.BitString.eq_of_mem_signedCanonicalSet`,
  `Cslib.BitString.exists_signedPermAct_eq_signedCanonicalForm`,
  `Cslib.BitString.signedCanonicalForm_eq_of_signedPermAct`: well-definedness and canonical-form
  properties under signed coordinate permutations (Exercise 1.30(e)).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*}

/-! ### Symmetry actions and degree-`k` Fourier profiles -/

/-- Action of a coordinate permutation `π` on a function: `f^π(x) = f(x ∘ π)`
[O'Donnell, Exercise 1.30][ODonnell2014]. -/
def permAct {β : Type*} (π : Equiv.Perm ι) (f : (ι → Bool) → β) (x : ι → Bool) : β :=
  f fun i => x (π i)

/-- Evaluation formula for `permAct`. -/
theorem permAct_apply {β : Type*} (π : Equiv.Perm ι) (f : (ι → Bool) → β) (x : ι → Bool) :
    permAct π f x = f fun i => x (π i) := by
  rfl

/-- Action of a signed coordinate permutation `(π, s)` on a function:
`f^{π, s}(x) = f(i ↦ x (π i) ^^ s i)`, corresponding to `f(± x_{π(1)}, …, ± x_{π(n)})` in
`±1` notation [O'Donnell, Exercise 1.30(e)][ODonnell2014]. -/
def signedPermAct {β : Type*} (g : Equiv.Perm ι × (ι → Bool)) (f : (ι → Bool) → β)
    (x : ι → Bool) : β :=
  f fun i => x (g.1 i) ^^ g.2 i

/-- Evaluation formula for `signedPermAct`. -/
theorem signedPermAct_apply {β : Type*} (g : Equiv.Perm ι × (ι → Bool)) (f : (ι → Bool) → β)
    (x : ι → Bool) : signedPermAct g f x = f fun i => x (g.1 i) ^^ g.2 i := by
  rfl

variable [Fintype ι] [LinearOrder ι]

/-- The list of all `k`-element subsets of `ι`, ordered lexicographically by their sorted element
lists [O'Donnell, Exercise 1.30][ODonnell2014]. -/
noncomputable def levelSets (ι : Type*) [Fintype ι] [LinearOrder ι] (k : ℕ) : List (Finset ι) :=
  let r : Finset ι → Finset ι → Prop := fun S T => S.sort (· ≤ ·) ≤ T.sort (· ≤ ·)
  haveI : DecidableRel r := fun S T => inferInstanceAs (Decidable (_ ≤ _))
  haveI : IsTrans (Finset ι) r := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
  haveI : Std.Antisymm r := ⟨fun S T h₁ h₂ => by
    have hsort : S.sort (· ≤ ·) = T.sort (· ≤ ·) := le_antisymm h₁ h₂
    ext i
    rw [← mem_sort (r := (· ≤ ·)), hsort, mem_sort]⟩
  haveI : Std.Total r := ⟨fun S T => le_total _ _⟩
  (univ.filter fun S : Finset ι => #S = k).sort r

/-- A subset `S` belongs to `levelSets ι k` if and only if its cardinality is `k`. -/
theorem mem_levelSets_iff (k : ℕ) (S : Finset ι) :
    S ∈ levelSets ι k ↔ #S = k := by
  simp [levelSets]

/-- The sequence of degree-`k` Fourier coefficients of `f`, listed in lexicographic order of the
`k`-sets `S` [O'Donnell, Exercise 1.30][ODonnell2014]. -/
noncomputable def levelFourierProfile (f : (ι → Bool) → ℝ) (k : ℕ) : List ℝ :=
  (levelSets ι k).map (fourierCoeff f)

/-- Evaluation formula for `levelFourierProfile`. -/
theorem levelFourierProfile_eq_map (f : (ι → Bool) → ℝ) (k : ℕ) :
    levelFourierProfile f k = (levelSets ι k).map (fourierCoeff f) := by
  rfl

/-! ### Generic iterative lexicographic maximization over a finite symmetry family -/

section Generic

variable {G : Type*} [Fintype G]

/-- Iterative filtering `P_k`: at step `k + 1`, retain all `g ∈ P_k` that maximize the degree
`k + 1` Fourier profile in lexicographic order. -/
private noncomputable def filterProfile (act : G → ((ι → Bool) → ℝ) → ((ι → Bool) → ℝ))
    (f : (ι → Bool) → ℝ) : ℕ → Finset G
  | 0 => univ
  | k + 1 =>
      let prev := filterProfile act f k
      open scoped Classical in
      prev.filter fun g =>
        ∀ h ∈ prev, levelFourierProfile (act h f) (k + 1) ≤
          levelFourierProfile (act g f) (k + 1)

private theorem filterProfile_subset (act : G → ((ι → Bool) → ℝ) → ((ι → Bool) → ℝ))
    (f : (ι → Bool) → ℝ) (k : ℕ) :
    filterProfile act f (k + 1) ⊆ filterProfile act f k := by
  classical
  exact filter_subset _ _

private theorem filterProfile_subset_of_le (act : G → ((ι → Bool) → ℝ) → ((ι → Bool) → ℝ))
    (f : (ι → Bool) → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    filterProfile act f k ⊆ filterProfile act f j := by
  induction hjk with
  | refl => exact Subset.rfl
  | step _ ih => exact (filterProfile_subset act f _).trans ih

private theorem filterProfile_nonempty [Nonempty G]
    (act : G → ((ι → Bool) → ℝ) → ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) :
    ∀ k, (filterProfile act f k).Nonempty
  | 0 => univ_nonempty
  | k + 1 => by
      classical
      have hne := filterProfile_nonempty act f k
      obtain ⟨g, hg, hmax⟩ := exists_max_image (filterProfile act f k)
        (fun x => levelFourierProfile (act x f) (k + 1)) hne
      exact ⟨g, mem_filter.mpr ⟨hg, hmax⟩⟩

private theorem levelFourierProfile_eq_of_mem_filterProfile
    (act : G → ((ι → Bool) → ℝ) → ((ι → Bool) → ℝ)) (f : (ι → Bool) → ℝ) {k j : ℕ}
    (hj1 : 1 ≤ j) (hjk : j ≤ k) {g₁ g₂ : G}
    (hg₁ : g₁ ∈ filterProfile act f k) (hg₂ : g₂ ∈ filterProfile act f k) :
    levelFourierProfile (act g₁ f) j = levelFourierProfile (act g₂ f) j := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  have hm₁ : g₁ ∈ filterProfile act f (m + 1) := filterProfile_subset_of_le act f hjk hg₁
  have hm₂ : g₂ ∈ filterProfile act f (m + 1) := filterProfile_subset_of_le act f hjk hg₂
  have h12 := (mem_filter.mp hm₂).2 g₁ (mem_filter.mp hm₁).1
  have h21 := (mem_filter.mp hm₁).2 g₂ (mem_filter.mp hm₂).1
  exact le_antisymm h12 h21

private theorem eq_of_mem_filterProfile_card
    (act : G → ((ι → Bool) → ℝ) → ((ι → Bool) → ℝ))
    (hmean : ∀ g f, fourierCoeff (act g f) ∅ = fourierCoeff f ∅)
    (f : (ι → Bool) → ℝ) {g₁ g₂ : G}
    (hg₁ : g₁ ∈ filterProfile act f (Fintype.card ι))
    (hg₂ : g₂ ∈ filterProfile act f (Fintype.card ι)) :
    act g₁ f = act g₂ f := by
  refine fourierCoeff_injective (funext fun S => ?_)
  by_cases hS : S = ∅
  · subst hS
    rw [hmean g₁ f, hmean g₂ f]
  · have hpos : 1 ≤ #S := card_pos.mpr (ne_empty_iff_nonempty.mp hS)
    have hle : #S ≤ Fintype.card ι := card_le_univ S
    have hprof := levelFourierProfile_eq_of_mem_filterProfile act f hpos hle hg₁ hg₂
    have hmem : S ∈ levelSets ι #S := (mem_levelSets_iff #S S).mpr rfl
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    have heq := congrArg (fun l => l[idx]?) hprof
    simp only [levelFourierProfile_eq_map, List.getElem?_map,
      List.getElem?_eq_getElem hidx, hget, Option.map_some, Option.some.injEq] at heq
    exact heq

private theorem image_filterProfile_eq_of_orbit_eq
    (act : G → ((ι → Bool) → ℝ) → ((ι → Bool) → ℝ)) {f₁ f₂ : (ι → Bool) → ℝ}
    (horb : (univ.image fun g => act g f₁) = (univ.image fun g => act g f₂)) :
    ∀ k, (filterProfile act f₁ k).image (fun g => act g f₁) =
      (filterProfile act f₂ k).image (fun g => act g f₂)
  | 0 => horb
  | k + 1 => by
      classical
      have ih := image_filterProfile_eq_of_orbit_eq act horb k
      ext u
      simp only [filterProfile, mem_image, mem_filter]
      constructor
      · rintro ⟨g, ⟨hg, hmax⟩, rfl⟩
        have hu : act g f₁ ∈ (filterProfile act f₂ k).image (fun h => act h f₂) := by
          rw [← ih]
          exact mem_image_of_mem _ hg
        obtain ⟨g', hg', hgg'⟩ := mem_image.mp hu
        refine ⟨g', ⟨hg', fun h hh => ?_⟩, hgg'⟩
        have hh1 : act h f₂ ∈ (filterProfile act f₁ k).image (fun x => act x f₁) := by
          rw [ih]
          exact mem_image_of_mem _ hh
        obtain ⟨h', hh', hh'eq⟩ := mem_image.mp hh1
        rw [← hh'eq, hgg']
        exact hmax h' hh'
      · rintro ⟨g, ⟨hg, hmax⟩, rfl⟩
        have hu : act g f₂ ∈ (filterProfile act f₁ k).image (fun h => act h f₁) := by
          rw [ih]
          exact mem_image_of_mem _ hg
        obtain ⟨g', hg', hgg'⟩ := mem_image.mp hu
        refine ⟨g', ⟨hg', fun h hh => ?_⟩, hgg'⟩
        have hh2 : act h f₁ ∈ (filterProfile act f₂ k).image (fun x => act x f₂) := by
          rw [← ih]
          exact mem_image_of_mem _ hh
        obtain ⟨h', hh', hh'eq⟩ := mem_image.mp hh2
        rw [← hh'eq, hgg']
        exact hmax h' hh'

end Generic

/-! ### Canonical form under coordinate permutations (Exercise 1.30(b)–(c)) -/

private theorem fourierCoeff_empty_permAct (π : Equiv.Perm ι) (f : (ι → Bool) → ℝ) :
    fourierCoeff (permAct π f) ∅ = fourierCoeff f ∅ := by
  simpa [permAct, Equiv.arrowCongr] using fourierCoeff_comp_arrowCongr π.symm f ∅

/-- The set `P_k` of coordinate permutations surviving step `k` of O'Donnell's canonical form
algorithm [O'Donnell, Exercise 1.30][ODonnell2014]. -/
noncomputable def canonicalSet (f : (ι → Bool) → ℝ) (k : ℕ) : Finset (Equiv.Perm ι) :=
  filterProfile permAct f k

/-- At step `0`, every coordinate permutation belongs to `P_0`. -/
@[simp]
theorem mem_canonicalSet_zero (f : (ι → Bool) → ℝ) (π : Equiv.Perm ι) :
    π ∈ canonicalSet f 0 :=
  mem_univ π

/-- At step `k + 1`, `P_{k+1}` retains the permutations in `P_k` maximizing the degree-`k + 1`
Fourier profile in lexicographic order. -/
theorem mem_canonicalSet_succ_iff (f : (ι → Bool) → ℝ) (k : ℕ) (π : Equiv.Perm ι) :
    π ∈ canonicalSet f (k + 1) ↔
      π ∈ canonicalSet f k ∧
        ∀ σ ∈ canonicalSet f k,
          levelFourierProfile (permAct σ f) (k + 1) ≤
            levelFourierProfile (permAct π f) (k + 1) := by
  classical
  simp only [canonicalSet, filterProfile, mem_filter]

/-- The set `P_k` is nonempty at every step `k`. -/
theorem canonicalSet_nonempty (f : (ι → Bool) → ℝ) (k : ℕ) : (canonicalSet f k).Nonempty :=
  filterProfile_nonempty permAct f k

/-- **Well-definedness of `can(f)`** [O'Donnell, Exercise 1.30(b)][ODonnell2014]: any two
permutations in `P_n` produce the exact same function `f^π`. -/
theorem eq_of_mem_canonicalSet (f : (ι → Bool) → ℝ) {π₁ π₂ : Equiv.Perm ι}
    (h₁ : π₁ ∈ canonicalSet f (Fintype.card ι))
    (h₂ : π₂ ∈ canonicalSet f (Fintype.card ι)) :
    permAct π₁ f = permAct π₂ f :=
  eq_of_mem_filterProfile_card permAct fourierCoeff_empty_permAct f h₁ h₂

/-- The canonical form `can(f)` of `f` under coordinate permutations: `f^π` for any `π ∈ P_n`
[O'Donnell, Exercise 1.30][ODonnell2014]. -/
noncomputable def canonicalForm (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  permAct (canonicalSet_nonempty f (Fintype.card ι)).choose f

/-- `can(f) = f^π` for every `π ∈ P_n`. -/
theorem canonicalForm_eq_of_mem_canonicalSet (f : (ι → Bool) → ℝ) {π : Equiv.Perm ι}
    (hπ : π ∈ canonicalSet f (Fintype.card ι)) :
    canonicalForm f = permAct π f :=
  eq_of_mem_canonicalSet f (canonicalSet_nonempty f (Fintype.card ι)).choose_spec hπ

/-- **Canonical form property (i)** [O'Donnell, Exercise 1.30(c)][ODonnell2014]: `can(f)` is
permutation-isomorphic to `f`. -/
theorem exists_permAct_eq_canonicalForm (f : (ι → Bool) → ℝ) :
    ∃ π : Equiv.Perm ι, permAct π f = canonicalForm f :=
  ⟨(canonicalSet_nonempty f (Fintype.card ι)).choose, rfl⟩

/-- **Canonical form property (ii)** [O'Donnell, Exercise 1.30(c)][ODonnell2014]: permutation-
isomorphic functions have the same canonical form. -/
theorem canonicalForm_eq_of_permAct {f g : (ι → Bool) → ℝ} {σ : Equiv.Perm ι}
    (hfg : g = permAct σ f) : canonicalForm g = canonicalForm f := by
  have horb : (univ.image fun π => permAct π g) = (univ.image fun π => permAct π f) := by
    ext u
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨π, rfl⟩
      refine ⟨π * σ, funext fun x => ?_⟩
      simp [hfg, permAct_apply, Equiv.Perm.mul_apply]
    · rintro ⟨π, rfl⟩
      refine ⟨π * σ⁻¹, funext fun x => ?_⟩
      simp [hfg, permAct_apply, Equiv.Perm.mul_apply]
  have himg := image_filterProfile_eq_of_orbit_eq permAct horb (Fintype.card ι)
  have hmem : canonicalForm g ∈ (canonicalSet f (Fintype.card ι)).image (fun π => permAct π f) := by
    rw [canonicalSet, ← himg]
    exact mem_image_of_mem _ (canonicalSet_nonempty g (Fintype.card ι)).choose_spec
  obtain ⟨π, hπ, hpeq⟩ := mem_image.mp hmem
  rw [← hpeq, canonicalForm_eq_of_mem_canonicalSet f hπ]

/-! ### Extension to signed coordinate permutations (Exercise 1.30(e)) -/

private theorem fourierCoeff_empty_signedPermAct (g : Equiv.Perm ι × (ι → Bool))
    (f : (ι → Bool) → ℝ) : fourierCoeff (signedPermAct g f) ∅ = fourierCoeff f ∅ := by
  let e : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x i => x (g.1 i) ^^ g.2 i
      invFun := fun y i => y (g.1.symm i) ^^ g.2 (g.1.symm i)
      left_inv := fun x => funext fun i => by simp
      right_inv := fun y => funext fun i => by simp }
  simp only [fourierCoeff_empty]
  exact Fintype.expect_equiv e (fun x => signedPermAct g f x) f fun _ => rfl

/-- The set `P_k` of signed coordinate permutations surviving step `k` of the extended canonical
form algorithm [O'Donnell, Exercise 1.30(e)][ODonnell2014]. -/
noncomputable def signedCanonicalSet (f : (ι → Bool) → ℝ) (k : ℕ) :
    Finset (Equiv.Perm ι × (ι → Bool)) :=
  filterProfile signedPermAct f k

/-- At step `0`, every signed coordinate permutation belongs to `P_0`. -/
@[simp]
theorem mem_signedCanonicalSet_zero (f : (ι → Bool) → ℝ) (g : Equiv.Perm ι × (ι → Bool)) :
    g ∈ signedCanonicalSet f 0 :=
  mem_univ g

/-- At step `k + 1`, `P_{k+1}` retains the signed permutations in `P_k` maximizing the
degree-`k + 1` Fourier profile in lexicographic order. -/
theorem mem_signedCanonicalSet_succ_iff (f : (ι → Bool) → ℝ) (k : ℕ)
    (g : Equiv.Perm ι × (ι → Bool)) :
    g ∈ signedCanonicalSet f (k + 1) ↔
      g ∈ signedCanonicalSet f k ∧
        ∀ h ∈ signedCanonicalSet f k,
          levelFourierProfile (signedPermAct h f) (k + 1) ≤
            levelFourierProfile (signedPermAct g f) (k + 1) := by
  classical
  simp only [signedCanonicalSet, filterProfile, mem_filter]

/-- The signed canonical set `P_k` is nonempty at every step `k`. -/
theorem signedCanonicalSet_nonempty (f : (ι → Bool) → ℝ) (k : ℕ) :
    (signedCanonicalSet f k).Nonempty :=
  filterProfile_nonempty signedPermAct f k

/-- **Well-definedness for signed coordinate permutations**
[O'Donnell, Exercise 1.30(e)][ODonnell2014]: any two signed permutations in `P_n` yield the same
function. -/
theorem eq_of_mem_signedCanonicalSet (f : (ι → Bool) → ℝ)
    {g₁ g₂ : Equiv.Perm ι × (ι → Bool)}
    (h₁ : g₁ ∈ signedCanonicalSet f (Fintype.card ι))
    (h₂ : g₂ ∈ signedCanonicalSet f (Fintype.card ι)) :
    signedPermAct g₁ f = signedPermAct g₂ f :=
  eq_of_mem_filterProfile_card signedPermAct fourierCoeff_empty_signedPermAct f h₁ h₂

/-- The canonical form of `f` under signed coordinate permutations
[O'Donnell, Exercise 1.30(e)][ODonnell2014]. -/
noncomputable def signedCanonicalForm (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  signedPermAct (signedCanonicalSet_nonempty f (Fintype.card ι)).choose f

/-- `signedCanonicalForm f = f^g` for every `g ∈ P_n`. -/
theorem signedCanonicalForm_eq_of_mem_signedCanonicalSet (f : (ι → Bool) → ℝ)
    {g : Equiv.Perm ι × (ι → Bool)} (hg : g ∈ signedCanonicalSet f (Fintype.card ι)) :
    signedCanonicalForm f = signedPermAct g f :=
  eq_of_mem_signedCanonicalSet f (signedCanonicalSet_nonempty f (Fintype.card ι)).choose_spec hg

/-- **Signed canonical form property (i)** [O'Donnell, Exercise 1.30(e)][ODonnell2014]:
`signedCanonicalForm f` is isomorphic to `f` under a signed coordinate permutation. -/
theorem exists_signedPermAct_eq_signedCanonicalForm (f : (ι → Bool) → ℝ) :
    ∃ g : Equiv.Perm ι × (ι → Bool), signedPermAct g f = signedCanonicalForm f :=
  ⟨(signedCanonicalSet_nonempty f (Fintype.card ι)).choose, rfl⟩

/-- **Signed canonical form property (ii)** [O'Donnell, Exercise 1.30(e)][ODonnell2014]: functions
isomorphic under a signed coordinate permutation have the same signed canonical form. -/
theorem signedCanonicalForm_eq_of_signedPermAct {f h : (ι → Bool) → ℝ}
    {σ : Equiv.Perm ι × (ι → Bool)} (hfh : h = signedPermAct σ f) :
    signedCanonicalForm h = signedCanonicalForm f := by
  have horb :
      (univ.image fun g => signedPermAct g h) = (univ.image fun g => signedPermAct g f) := by
    ext u
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨π, s⟩, rfl⟩
      refine ⟨(π * σ.1, fun i => s (σ.1 i) ^^ σ.2 i), funext fun x => ?_⟩
      simp [hfh, signedPermAct_apply, Equiv.Perm.mul_apply]
    · rintro ⟨⟨π, s⟩, rfl⟩
      refine ⟨(π * σ.1⁻¹, fun i => s (σ.1.symm i) ^^ σ.2 (σ.1.symm i)), funext fun x => ?_⟩
      simp only [hfh, signedPermAct_apply, Equiv.Perm.mul_apply]
      congr 1
      funext i
      simp
  have himg := image_filterProfile_eq_of_orbit_eq signedPermAct horb (Fintype.card ι)
  have hmem : signedCanonicalForm h ∈
      (signedCanonicalSet f (Fintype.card ι)).image (fun g => signedPermAct g f) := by
    rw [signedCanonicalSet, ← himg]
    exact mem_image_of_mem _ (signedCanonicalSet_nonempty h (Fintype.card ι)).choose_spec
  obtain ⟨g, hg, hgeq⟩ := mem_image.mp hmem
  rw [← hgeq, signedCanonicalForm_eq_of_mem_signedCanonicalSet f hg]

end Cslib.BitString
