/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GreedyColoring
public import CslibFrontier.Probability.StatisticalDistance

/-!
# Low-Density Conflict Coloring and Non-Disjointness Failure Modes for Fuzzy PSI

Original combinatorial conflict-coloring foundations and non-disjointness failure counterexamples
for bounded-radius fuzzy PSI, motivated by Singh, Jia, and Kate ([SinghJiaKate2026], IACR ePrint
2026/441):

1. **Pseudometric distances, conflict graphs, and `ρ`-low density (`SymmDist`, `SymmDist.intAbs`,
   `conflictGraph`, `IsLowDensity`, `IsSeparated`, `IsSeparatedColoring`)**: `ℕ`-valued
   pseudometrics satisfying reflexivity (`d a a = 0`), symmetry (`d a b = d b a`), and the triangle
   inequality (`d a c ≤ d a b + d b c`). On `IsSeparated d δ S` (`∀ i ≠ j, 2 * δ < d (S i) (S j)`),
   the triangle inequality ensures closed `δ`-balls are pairwise disjoint.
2. **Computable greedy `(ρ + 1)`-coloring and clique lower bound (`lowDensityColoring`,
   `lowDensityColoring_separated`, `colorable_of_lowDensity`, `chromatic_lower_bound_clique`)**:
   delegates computable vertex coloring on `SimpleGraph (Fin n)` to
   `Cslib.ForMathlib.SimpleGraph.greedyColoring`, proving `ρ`-low-density inputs decompose into
   `ρ + 1`
   `2δ`-separated classes while any `(ρ + 1)`-clique forbids a `ρ`-coloring.
3. **Non-disjointness failure counterexamples (`IsSoundCellEncoder`, `IsCorrectOn`,
   `nonDisjoint_cellCollision_falseNegative`, `nonDisjoint_multiplicity_leakage_eq_one`)**:
   when `2δ`-separation fails (`{0, 1}` at `δ = 1`), any sound one-per-cell `gridCell` encoder
   that works on `∅`, `{0}`, and `{1}` suffers a concrete false negative
   (`dec (enc {0, 1}) y = false` for some `y` within distance `1`), and any view recovering
   `matchCount` on `![0, 1]` and `![0, 10]` distinguishes them with statistical distance `1`.

## Model scope vs. Singh–Jia–Kate (ePrint 2026/441)

* Internal locators of `[SinghJiaKate2026]` are not claimed here. Compared with the paper's open
  abstract, this module formalizes closed `≤ δ` receiver-side membership (`fuzzyInter`) and
  sender-side conflict coloring over discrete `ℕ`-valued pseudometrics `SymmDist` rather than
  strict `< δ` matching or higher-dimensional lifting.

## Main definitions

* `Cslib.Crypto.Protocols.LowDensityFPSI.SymmDist`: reflexive, symmetric, `ℕ`-valued pseudometric
  satisfying the triangle inequality, with `SymmDist.intAbs` on `ℤ`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.conflictGraph`: `2δ`-conflict graph on `Fin n` where
  distinct centers are adjacent iff `d (X i) (X j) ≤ 2 * δ`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.IsLowDensity`: predicate that every vertex in
  `conflictGraph d δ X` has degree at most `ρ`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.IsSeparated`: generalizes `StructureAwarePSI.IsSeparated`
  from `Fin d → ℤ` (`distLinf`) to an arbitrary `SymmDist α`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.IsSeparatedColoring`: coloring whose classes are
  `2δ`-separated.
* `Cslib.Crypto.Protocols.LowDensityFPSI.lowDensityColoring`: computable greedy
  `(ρ + 1)`-coloring delegating to `Cslib.ForMathlib.SimpleGraph.greedyColoring`.
* `Cslib.Crypto.Protocols.LowDensityFPSI.fuzzyBit`, `fuzzyInter`, `matchCount`: boolean fuzzy
  membership bit, ideal closed-`δ` receiver intersection, and match multiplicity.
* `Cslib.Crypto.Protocols.LowDensityFPSI.IsSoundCellEncoder`, `IsCorrectOn`: one-per-cell
  `StructureAwarePSI.gridCell` encoder soundness and exact fuzzy membership correctness.

## Main results

* `isLowDensity_iff`, `isSeparatedColoring_iff`, `not_close_both_of_isSeparated`: conflict-graph
  characterizations and `δ`-ball disjointness on `IsSeparated` families.
* `lowDensityColoring_separated`, `colorable_of_lowDensity`, `chromatic_lower_bound_clique`:
  `(ρ + 1)`-coloring under `ρ`-low density and `(ρ + 1)`-clique lower bound.
* `nonDisjoint_cellCollision_falseNegative`, `nonDisjoint_multiplicity_leakage_eq_one`:
  non-disjointness cell-collision false negative and TV-distance `1` multiplicity-leakage bound.

## References

* S. Singh, Y. Jia, and A. Kate, *Fuzzy Private Set Intersection for Real-World Datasets*,
  Cryptology ePrint Archive, Paper 2026/441, 2026 [SinghJiaKate2026].
-/

public section

namespace Cslib.Crypto.Protocols.LowDensityFPSI

open Cslib.Crypto.Protocols.StructureAwarePSI
open Cslib.ForMathlib.SimpleGraph (greedyColoring greedyColoring_ne_of_adj)
open scoped Cslib.Probability.PMF

/-! ### 1. Pseudometric distances, conflict graphs, and `ρ`-low density -/

/-- A reflexive, symmetric, `ℕ`-valued pseudometric on `α` satisfying the triangle inequality
(without requiring `toFun a b = 0 → a = b`). -/
structure SymmDist (α : Type*) where
  /-- The underlying distance function. -/
  toFun : α → α → ℕ
  /-- Zero distance on identical points. -/
  self_zero' : ∀ a, toFun a a = 0
  /-- Symmetry of the distance. -/
  symm' : ∀ a b, toFun a b = toFun b a
  /-- Triangle inequality. -/
  triangle' : ∀ a b c, toFun a c ≤ toFun a b + toFun b c

namespace SymmDist

variable {α : Type*}

instance : CoeFun (SymmDist α) (fun _ ↦ α → α → ℕ) := ⟨SymmDist.toFun⟩

/-- Reflexivity of a `SymmDist`. -/
@[simp] theorem self_zero (d : SymmDist α) (a : α) : d a a = 0 := d.self_zero' a

/-- Symmetry of a `SymmDist`. -/
theorem symm (d : SymmDist α) (a b : α) : d a b = d b a := d.symm' a b

/-- Triangle inequality of a `SymmDist`. -/
theorem triangle (d : SymmDist α) (a b c : α) : d a c ≤ d a b + d b c := d.triangle' a b c

/-- The absolute-difference distance `|a - b|` on `ℤ`. -/
@[expose] def intAbs : SymmDist ℤ where
  toFun a b := (a - b).natAbs
  self_zero' a := by simp
  symm' a b := by rw [← Int.natAbs_neg, neg_sub]
  triangle' a b c := by
    have h : a - c = (a - b) + (b - c) := by omega
    rw [h]
    exact Int.natAbs_add_le _ _

/-- Evaluation of `SymmDist.intAbs`. -/
@[simp] theorem intAbs_apply (a b : ℤ) : intAbs a b = (a - b).natAbs := rfl

end SymmDist

section ConflictGraph

variable {α : Type*} {n : ℕ}

/-- The `2δ`-conflict graph of centers `X`: distinct indices are adjacent iff their centers lie
within distance `2 * δ` (so their closed `δ`-balls may overlap). -/
@[expose] def conflictGraph (d : SymmDist α) (δ : ℕ) (X : Fin n → α) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ d (X i) (X j) ≤ 2 * δ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, d.symm (X _) (X _) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance (d : SymmDist α) (δ : ℕ) (X : Fin n → α) : DecidableRel (conflictGraph d δ X).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ d (X i) (X j) ≤ 2 * δ))

/-- `X` is `ρ`-low-density at radius `δ`: every center conflicts with at most `ρ` others. -/
@[expose] def IsLowDensity (d : SymmDist α) (δ ρ : ℕ) (X : Fin n → α) : Prop :=
  ∀ i, (conflictGraph d δ X).degree i ≤ ρ

/-- Characterization of `ρ`-low density by filtered conflict counts. -/
theorem isLowDensity_iff {d : SymmDist α} {δ ρ : ℕ} {X : Fin n → α} :
    IsLowDensity d δ ρ X ↔
      ∀ i, (Finset.univ.filter fun j ↦ (conflictGraph d δ X).Adj i j).card ≤ ρ := by
  simp only [IsLowDensity, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

/-- A family `S` of centers is `2δ`-separated: distinct centers have distance strictly exceeding
`2 * δ` (so their closed `δ`-balls are pairwise disjoint by the triangle inequality). Generalizes
`StructureAwarePSI.IsSeparated` from `Fin d → ℤ` (`distLinf`) to an arbitrary `SymmDist α`. -/
@[expose] def IsSeparated (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) : Prop :=
  ∀ i j, i ≠ j → 2 * δ < d (S i) (S j)

/-- A coloring `c` of `X` is `2δ`-separated: every color class is `2δ`-separated. -/
@[expose] def IsSeparatedColoring (d : SymmDist α) (δ : ℕ) (X : Fin n → α) {k : ℕ}
    (c : Fin n → Fin k) : Prop :=
  ∀ i j, i ≠ j → c i = c j → 2 * δ < d (X i) (X j)

/-- Separated colorings are exactly proper colorings of the `2δ`-conflict graph. -/
theorem isSeparatedColoring_iff {d : SymmDist α} {δ : ℕ} {X : Fin n → α} {k : ℕ}
    {c : Fin n → Fin k} :
    IsSeparatedColoring d δ X c ↔ ∀ i j, (conflictGraph d δ X).Adj i j → c i ≠ c j := by
  refine ⟨fun h i j hij hc ↦ absurd (h i j hij.1 hc) (not_lt.2 hij.2), fun h i j hij hc ↦ ?_⟩
  by_contra hle
  exact h i j ⟨hij, not_lt.1 hle⟩ hc

/-- **Disjointness of closed `δ`-balls**: on a `2δ`-separated family `S`, no point `y` lies within
closed radius `δ` of two distinct centers (by the triangle inequality). -/
theorem not_close_both_of_isSeparated {α : Type*} {d : SymmDist α} {δ m : ℕ} {S : Fin m → α}
    (hS : IsSeparated d δ S) {i j : Fin m} (hij : i ≠ j) {y : α} (hi : d y (S i) ≤ δ) :
    ¬ d y (S j) ≤ δ := fun hj ↦ by
  have htri := d.triangle (S i) y (S j)
  rw [d.symm (S i) y] at htri
  have hsep := hS i j hij
  omega

end ConflictGraph

/-! ### 2. Separated colorings under `ρ`-low density and clique tightness -/

section LowDensity

variable {α : Type*} {n : ℕ} {d : SymmDist α} {δ ρ : ℕ} {X : Fin n → α}

/-- Computable greedy `(ρ + 1)`-coloring of the `2δ`-conflict graph of `X` (clamped at `ρ` when
`IsLowDensity` fails). -/
@[expose] def lowDensityColoring (d : SymmDist α) (δ ρ : ℕ) (X : Fin n → α) :
    Fin n → Fin (ρ + 1) :=
  greedyColoring (conflictGraph d δ X) ρ

/-- On a `ρ`-low-density input, `lowDensityColoring` produces `2δ`-separated classes. -/
theorem lowDensityColoring_separated (h : IsLowDensity d δ ρ X) :
    IsSeparatedColoring d δ X (lowDensityColoring d δ ρ X) :=
  isSeparatedColoring_iff.2 fun _ _ hadj ↦ greedyColoring_ne_of_adj _ h hadj

/-- The `2δ`-conflict graph of a `ρ`-low-density input is `(ρ + 1)`-colorable. -/
theorem colorable_of_lowDensity (h : IsLowDensity d δ ρ X) :
    (conflictGraph d δ X).Colorable (ρ + 1) :=
  ⟨SimpleGraph.Coloring.mk (lowDensityColoring d δ ρ X) fun hadj ↦
    isSeparatedColoring_iff.1 (lowDensityColoring_separated h) _ _ hadj⟩

/-- A `(ρ + 1)`-clique of pairwise `≤ 2δ`-close centers forbids any `2δ`-separated `ρ`-coloring.
-/
theorem chromatic_lower_bound_clique {s : Finset (Fin n)}
    (hs : (conflictGraph d δ X).IsNClique (ρ + 1) s) :
    ¬ ∃ c : Fin n → Fin ρ, IsSeparatedColoring d δ X c := by
  rintro ⟨c, hc⟩
  have hcol : (conflictGraph d δ X).Colorable ρ :=
    ⟨SimpleGraph.Coloring.mk c fun hadj ↦ isSeparatedColoring_iff.1 hc _ _ hadj⟩
  have hle := hs.isClique.card_le_of_colorable hcol
  rw [hs.card_eq] at hle
  omega

end LowDensity

/-! ### 3. Fuzzy matching and non-disjointness failure modes -/

section FuzzyMatching

variable {α : Type*}

/-- Boolean fuzzy membership indicator `[∃ k, d y (S k) ≤ δ]`. -/
@[expose] def fuzzyBit (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) (y : α) : Bool :=
  decide (∃ k, d y (S k) ≤ δ)

/-- Characterization of `fuzzyBit d δ S y = true`. -/
@[simp] theorem fuzzyBit_eq_true {d : SymmDist α} {δ m : ℕ} {S : Fin m → α} {y : α} :
    fuzzyBit d δ S y = true ↔ ∃ k, d y (S k) ≤ δ := decide_eq_true_iff

/-- The ideal fuzzy intersection `{y ∈ Y | ∃ k, d y (S k) ≤ δ}`. -/
@[expose] def fuzzyInter (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) (Y : Finset α) :
    Finset α :=
  Y.filter fun y ↦ ∃ k, d y (S k) ≤ δ

/-- Number of sender centers within distance `δ` of `y`. -/
@[expose] def matchCount (d : SymmDist α) (δ : ℕ) {m : ℕ} (S : Fin m → α) (y : α) : ℕ :=
  (Finset.univ.filter fun k ↦ d y (S k) ≤ δ).card

end FuzzyMatching

section FailureModes

/-- Sound one-per-cell encoder over `StructureAwarePSI.gridCell δ` (specialized to 1D vectors
`![c] : Fin 1 → ℤ`): each cell holds at most one center from `X` belonging to that cell. -/
@[expose] def IsSoundCellEncoder (δ : ℕ) (enc : Finset ℤ → (Fin 1 → ℤ) → Option ℤ) : Prop :=
  ∀ X cell c, enc X cell = some c → c ∈ X ∧ gridCell δ ![c] = cell

/-- Exact fuzzy membership decoding at radius `δ` on `ℤ` from a one-per-cell table. -/
@[expose] def IsCorrectOn (enc : Finset ℤ → (Fin 1 → ℤ) → Option ℤ)
    (dec : ((Fin 1 → ℤ) → Option ℤ) → ℤ → Bool) (δ : ℕ) (X : Finset ℤ) : Prop :=
  ∀ y, dec (enc X) y = true ↔ ∃ x ∈ X, (y - x).natAbs ≤ δ

private theorem cellEnc_eq_none {enc : Finset ℤ → (Fin 1 → ℤ) → Option ℤ}
    (hsound : IsSoundCellEncoder 1 enc) {X : Finset ℤ} (hsub : X ⊆ {0, 1})
    {cell : Fin 1 → ℤ} (hne : cell ≠ ![0]) : enc X cell = none := by
  by_contra h
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨hcX, hcell⟩ := hsound X cell c hc
  have h01 : c = 0 ∨ c = 1 := by simpa using hsub hcX
  rcases h01 with rfl | rfl <;> exact hne (hcell.symm.trans (by decide))

private theorem cellEnc_ext {enc : Finset ℤ → (Fin 1 → ℤ) → Option ℤ}
    (hsound : IsSoundCellEncoder 1 enc) {X₁ X₂ : Finset ℤ} (h₁ : X₁ ⊆ {0, 1}) (h₂ : X₂ ⊆ {0, 1})
    (h0 : enc X₁ ![0] = enc X₂ ![0]) : enc X₁ = enc X₂ := by
  funext cell
  by_cases h : cell = ![0]
  · exact h ▸ h0
  · rw [cellEnc_eq_none hsound h₁ h, cellEnc_eq_none hsound h₂ h]

private theorem cellEnc_zero_eq_none_empty {enc : Finset ℤ → (Fin 1 → ℤ) → Option ℤ}
    (hsound : IsSoundCellEncoder 1 enc) : enc ∅ ![0] = none := by
  by_contra h
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h
  exact (Finset.notMem_empty c) (hsound ∅ ![0] c hc).1

/-- **Failure Mode A (cell collision false negative)**: on non-separated `{0, 1}` (`δ = 1`, where
`gridCell 1 ![0] = gridCell 1 ![1] = ![0]`), any sound one-per-cell encoder that works on separated
sets `{0}`, `{1}`, `∅` necessarily produces a false negative on `{0, 1}`: there exists `y` within
distance `1` of `{0, 1}` with `dec (enc {0, 1}) y = false`. -/
theorem nonDisjoint_cellCollision_falseNegative (enc : Finset ℤ → (Fin 1 → ℤ) → Option ℤ)
    (dec : ((Fin 1 → ℤ) → Option ℤ) → ℤ → Bool) (hsound : IsSoundCellEncoder 1 enc)
    (h0 : IsCorrectOn enc dec 1 ∅) (h0s : IsCorrectOn enc dec 1 {0})
    (h1s : IsCorrectOn enc dec 1 {1}) :
    ∃ y : ℤ, (∃ x ∈ ({0, 1} : Finset ℤ), (y - x).natAbs ≤ 1) ∧ dec (enc {0, 1}) y = false := by
  by_contra hno
  push Not at hno
  have hdec0 : dec (enc {0, 1}) 0 = true :=
    Bool.eq_true_of_not_eq_false (hno 0 ⟨0, by simp, by decide⟩)
  have hdec2 : dec (enc {0, 1}) 2 = true :=
    Bool.eq_true_of_not_eq_false (hno 2 ⟨1, by simp, by decide⟩)
  have hdecm1 : dec (enc {0, 1}) (-1) = true :=
    Bool.eq_true_of_not_eq_false (hno (-1) ⟨0, by simp, by decide⟩)
  have hE := cellEnc_zero_eq_none_empty hsound
  have hitEmpty : enc {0, 1} ![0] ≠ none := fun hnone ↦ by
    have heq := cellEnc_ext hsound (subset_rfl : ({0, 1} : Finset ℤ) ⊆ {0, 1})
      (Finset.empty_subset _) (hnone.trans hE.symm)
    have hempty := (h0 0).1 (heq ▸ hdec0)
    simp at hempty
  have hitSingle : ∀ (x y : ℤ), ({x} : Finset ℤ) ⊆ {0, 1} → IsCorrectOn enc dec 1 {x} →
      enc {0, 1} ![0] = some x → dec (enc {0, 1}) y = true → ¬ (y - x).natAbs ≤ 1 → False :=
    fun x y hxS hcx hx0 hdy hfar ↦ by
      have hne : enc {x} ![0] ≠ none := fun hnone ↦ by
        have heq := cellEnc_ext hsound hxS (Finset.empty_subset _) (hnone.trans hE.symm)
        have hx0' := (h0 x).1 (heq ▸ (hcx x).2 ⟨x, Finset.mem_singleton_self x, by simp⟩)
        simp at hx0'
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hne
      have hcx' : c = x := Finset.mem_singleton.1 (hsound {x} ![0] c hc).1
      subst hcx'
      have heq := cellEnc_ext hsound (subset_rfl : ({0, 1} : Finset ℤ) ⊆ {0, 1}) hxS
        (hx0.trans hc.symm)
      obtain ⟨z, hz, hzy⟩ := (hcx y).1 (heq ▸ hdy)
      rw [Finset.mem_singleton.1 hz] at hzy
      exact hfar hzy
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hitEmpty
  have hx01 : x = 0 ∨ x = 1 := by simpa using (hsound {0, 1} ![0] x hx).1
  rcases hx01 with rfl | rfl
  · exact hitSingle 0 2 (by simp) h0s hx hdec2 (by decide)
  · exact hitSingle 1 (-1) (by simp) h1s hx hdecm1 (by decide)

private theorem dist_eq_one_of_reveals {V β : Type*} [Fintype V] {p q : PMF V} (f : V → β)
    {a b : β} (hab : a ≠ b) (hp : ∀ v ∈ p.support, f v = a) (hq : ∀ v ∈ q.support, f v = b) :
    dist p q = 1 :=
  Cslib.Probability.PMF.dist_eq_one_of_disjoint_support
    (Set.disjoint_left.2 fun v hvp hvq ↦ hab ((hp v hvp).symm.trans (hq v hvq)))

/-- **Failure Mode B (elementary multiplicity-leakage distance bound)**: `[0, 1]` and `[0, 10]`
share ideal intersection `{0}` with `Y = {0}` at `δ = 1`, yet any view revealing exact `matchCount`
on `![0, 1]` and `![0, 10]` distinguishes them with statistical distance `1` (so no simulator beats
error `1 / 2`). This is an elementary TV-distance consequence of assuming exact multiplicity
recovery on those two inputs. -/
theorem nonDisjoint_multiplicity_leakage_eq_one {V : Type*} [Fintype V]
    (view : (Fin 2 → ℤ) → PMF V) (reveal : V → ℕ)
    (hview1 : ∀ v ∈ (view ![0, 1]).support, reveal v = matchCount SymmDist.intAbs 1 ![0, 1] 0)
    (hview2 : ∀ v ∈ (view ![0, 10]).support, reveal v = matchCount SymmDist.intAbs 1 ![0, 10] 0) :
    fuzzyInter SymmDist.intAbs 1 ![0, 1] {0} = {0} ∧
      fuzzyInter SymmDist.intAbs 1 ![0, 10] {0} = {0} ∧
      matchCount SymmDist.intAbs 1 ![0, 1] 0 = 2 ∧ matchCount SymmDist.intAbs 1 ![0, 10] 0 = 1 ∧
      (view ![0, 1]).toOuterMeasure {v | reveal v = 2} -
        (view ![0, 10]).toOuterMeasure {v | reveal v = 2} = 1 ∧
      dist (view ![0, 1]) (view ![0, 10]) = 1 ∧
      ∀ (sim : PMF V) (ε : ℝ), dist (view ![0, 1]) sim ≤ ε → dist (view ![0, 10]) sim ≤ ε →
        1 / 2 ≤ ε := by
  have h1 : matchCount SymmDist.intAbs 1 ![(0 : ℤ), 1] 0 = 2 := by decide
  have h2 : matchCount SymmDist.intAbs 1 ![(0 : ℤ), 10] 0 = 1 := by decide
  have hp : ∀ v ∈ (view ![0, 1]).support, reveal v = 2 := fun v hv ↦ (hview1 v hv).trans h1
  have hq : ∀ v ∈ (view ![0, 10]).support, reveal v = 1 := fun v hv ↦ (hview2 v hv).trans h2
  have hdist := dist_eq_one_of_reveals reveal (by decide : (2 : ℕ) ≠ 1) hp hq
  refine ⟨by decide, by decide, h1, h2, ?_, hdist, fun sim ε hs1 hs2 ↦ ?_⟩
  · rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun v hv ↦ (hp v hv :),
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2
        (Set.disjoint_left.2 fun v hv (hv' : reveal v = 2) ↦
          absurd ((hq v hv).symm.trans hv') (by decide)),
      tsub_zero]
  · have htri : (1 : ℝ) ≤ ε + ε :=
      hdist ▸ (dist_triangle_right (view ![0, 1]) (view ![0, 10]) sim).trans (add_le_add hs1 hs2)
    have hdiv : (1 : ℝ) / 2 ≤ (ε + ε) / 2 := div_le_div_of_nonneg_right htri (by norm_num)
    rw [add_div, add_halves] at hdiv
    exact hdiv

end FailureModes

/- Concrete boundary witness: greedy `3`-coloring on `[0, 1, 2, 10]`, `3`-clique infeasibility
with `2` colors, `StructureAwarePSI.gridCell` negative `Int.ediv` boundary, and checked
satisfiability witnesses for both non-disjointness failure-mode theorems. -/
private example :
    let X : Fin 4 → ℤ := ![0, 1, 2, 10]
    let enc : Finset ℤ → (Fin 1 → ℤ) → Option ℤ := fun S cell ↦
      ((S.sort (· ≤ ·)).find? fun c ↦ decide (gridCell 1 ![c] = cell))
    let dec : ((Fin 1 → ℤ) → Option ℤ) → ℤ → Bool := fun tab y ↦
      ([(-1 : ℤ), 0, 1]).any fun d ↦
        match tab (gridCell 1 ![y + d]) with
        | some c => decide ((y - c).natAbs ≤ 1)
        | none => false
    let view : (Fin 2 → ℤ) → PMF Bool := fun S ↦
      PMF.pure (decide (matchCount SymmDist.intAbs 1 S 0 = 2))
    IsLowDensity SymmDist.intAbs 1 2 X ∧
    (conflictGraph SymmDist.intAbs 1 X).IsNClique 3 {0, 1, 2} ∧
    lowDensityColoring SymmDist.intAbs 1 2 X = ![0, 1, 2, 0] ∧
    (conflictGraph SymmDist.intAbs 1 X).Colorable 3 ∧
    (¬ ∃ c : Fin 4 → Fin 2, IsSeparatedColoring SymmDist.intAbs 1 X c) ∧
    gridCell 1 ![-1] = ![-1] ∧
    (∃ y : ℤ, (∃ x ∈ ({0, 1} : Finset ℤ), (y - x).natAbs ≤ 1) ∧ dec (enc {0, 1}) y = false) ∧
    dist (view ![0, 1]) (view ![0, 10]) = 1 := by
  intro X enc dec view
  have hlow : IsLowDensity SymmDist.intAbs 1 2 X := isLowDensity_iff.2 (by decide)
  have hclq : (conflictGraph SymmDist.intAbs 1 X).IsNClique 3 {0, 1, 2} := by decide
  have hsound : IsSoundCellEncoder 1 enc := by
    intro S cell c hc
    have hc' := List.find?_some (p := fun z ↦ decide (gridCell 1 ![z] = cell)) hc
    exact ⟨(S.mem_sort (· ≤ ·)).1 (List.mem_of_find?_eq_some hc), of_decide_eq_true hc'⟩
  have hdecCorrect : ∀ S : Finset ℤ, (∀ c ∈ S, enc S (gridCell 1 ![c]) = some c) →
      IsCorrectOn enc dec 1 S := fun S hS y ↦ by
    refine ⟨fun hdec ↦ ?_, fun ⟨c, hcS, hyc⟩ ↦ ?_⟩
    · obtain ⟨d, -, hd⟩ := List.any_eq_true.1 hdec
      cases htab : enc S (gridCell 1 ![y + d]) with
      | none => simp [htab] at hd
      | some c =>
        simp only [htab] at hd
        exact ⟨c, (hsound S _ c htab).1, of_decide_eq_true hd⟩
    · refine List.any_eq_true.2 ⟨c - y, ?_, ?_⟩
      · have hle : -1 ≤ c - y ∧ c - y ≤ 1 := by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · rw [show y + (c - y) = c by omega, hS c hcS]
        simpa using hyc
  have h0 : IsCorrectOn enc dec 1 ∅ := hdecCorrect ∅ (by simp)
  have h0s : IsCorrectOn enc dec 1 {0} := hdecCorrect {0} (by simp [enc])
  have h1s : IsCorrectOn enc dec 1 {1} := hdecCorrect {1} (by simp [enc])
  have hfn := nonDisjoint_cellCollision_falseNegative enc dec hsound h0 h0s h1s
  let reveal : Bool → ℕ := fun b ↦ if b then 2 else 1
  have hv : ∀ (S : Fin 2 → ℤ),
      matchCount SymmDist.intAbs 1 S 0 = 2 ∨ matchCount SymmDist.intAbs 1 S 0 = 1 →
        ∀ v ∈ (view S).support, reveal v = matchCount SymmDist.intAbs 1 S 0 := by
    intro S hS v hv
    simp only [view, PMF.support_pure, Set.mem_singleton_iff] at hv
    subst hv
    rcases hS with hS | hS <;> simp [reveal, hS]
  obtain ⟨_, _, _, _, _, hdist, _⟩ := nonDisjoint_multiplicity_leakage_eq_one view reveal
    (hv ![0, 1] (.inl (by decide))) (hv ![0, 10] (.inr (by decide)))
  exact ⟨hlow, hclq, by decide, colorable_of_lowDensity hlow, chromatic_lower_bound_clique hclq,
    by decide, hfn, hdist⟩

end Cslib.Crypto.Protocols.LowDensityFPSI
