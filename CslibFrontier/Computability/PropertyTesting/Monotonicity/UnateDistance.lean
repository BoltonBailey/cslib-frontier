/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic
import CslibFrontier.Foundations.Data.BitString.Hamming
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unateness Distance, Sparse Relative Distance, and Violated-Edge Lower Bounds

Provides general Boolean-function property-testing distance measures and matching lower bounds on
finite Boolean hypercubes `ι → Bool`:

* **Unateness via XOR-reorientation**: a Boolean function `f : (ι → Bool) → Bool` is unate iff
  there exists an orientation vector `a : ι → Bool` such that `x ↦ f (x ⊕ a)` is monotone
  (`isUnate_iff_exists_xor_monotone`).
* **Distance to unateness and sparse relative distance**: the Hamming distance `distUnate f` to
  unate functions and the relative-error (sparse) distance
  `sparseRelDist f g = |f⁻¹(1) △ g⁻¹(1)| / |f⁻¹(1)|`, along with the induced distances
  `sparseRelDistMonotone` and `sparseRelDistUnate` to monotone and unate functions.
* **Disjoint violating-pair lower bound**: any finite set of pairwise vertex-disjoint violating
  pairs `(x, y)` with `x ≤ y`, `f x = true`, and `f y = false` lower-bounds `relDistMonotone f`
  by `|S| / 2 ^ |ι|` (`disjoint_violating_pairs_le_relDistMonotone`).
* **Directed-edge lower bound for unateness**: for every coordinate `i`, the minimum of the counts
  of strictly monotone and strictly anti-monotone `i`-edges, normalized by `|f⁻¹(1)|`, lower-bounds
  `sparseRelDistUnate f` (`min_directed_edges_le_sparseRelDistUnate`).

## Main definitions

* `bitXor`, `supportFinset`, `distUnate`: bitwise XOR, Boolean support, and Hamming distance to
  unate functions.
* `sparseRelDist`, `sparseRelDistMonotone`, `sparseRelDistUnate`: relative-error distance
  normalized by support size.
* `Cslib.BitString.violatedEdges` (from `Basic`): decreasing edges `violatedEdges f i` and
  increasing edges `violatedEdges (fun x => !(f x)) i` via Boolean complement.

## Main results

* `isUnate_iff_exists_xor_monotone`: equivalence of coordinatewise unateness with monotonicity
  after bitwise XOR.
* `disjoint_violating_pairs_le_relDistMonotone`: disjoint violating-pair lower bound on distance
  to monotonicity.
* `min_directed_edges_le_sparseRelDistUnate`: directed-edge lower bound on sparse relative
  distance to unateness.
-/

public section

namespace Cslib.BitString

open Finset Function Cslib Cslib.BitString

/-- Bitwise XOR of two Boolean vectors on `ι`. -/
def bitXor {ι : Type*} (x a : ι → Bool) : ι → Bool :=
  fun i => xor (x i) (a i)

@[simp] theorem bitXor_apply {ι : Type*} (x a : ι → Bool) (i : ι) :
    bitXor x a i = xor (x i) (a i) := by
  rw [bitXor]

@[simp] theorem bitXor_self_right {ι : Type*} (x a : ι → Bool) :
    bitXor (bitXor x a) a = x := by
  funext i
  rw [bitXor_apply, bitXor_apply]
  cases x i <;> cases a i <;> rfl

/-- Updating coordinate `i` commutes with bitwise XOR by flipping the written bit when
`a i = true`. -/
theorem bitXor_update {ι : Type*} [DecidableEq ι] (x a : ι → Bool) (i : ι) (b : Bool) :
    bitXor (Function.update x i b) a = Function.update (bitXor x a) i (xor b (a i)) := by
  funext j
  by_cases h : j = i
  · subst h; simp [bitXor_apply]
  · simp [bitXor_apply, h]

/-- A Boolean function on a finite cube is unate iff there exists an orientation vector `a` such
that `x ↦ f (bitXor x a)` is monotone. -/
theorem isUnate_iff_exists_xor_monotone {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} :
    IsUnate f ↔ ∃ a : ι → Bool, Monotone (fun x => f (bitXor x a)) := by
  classical
  constructor
  · intro hf
    let a : ι → Bool := fun i =>
      if ∀ x, f (Function.update x i false) ≤ f (Function.update x i true) then false else true
    refine ⟨a, monotone_iff_forall_update_le.2 fun x i => ?_⟩
    rw [bitXor_update, bitXor_update]
    by_cases h : ∀ y, f (Function.update y i false) ≤ f (Function.update y i true)
    · have ha : a i = false := by simp [a, h]
      simpa [ha] using h (bitXor x a)
    · have ha : a i = true := by simp [a, h]
      have hanti : ∀ y, f (Function.update y i true) ≤ f (Function.update y i false) :=
        (hf i).resolve_left h
      simpa [ha] using hanti (bitXor x a)
  · rintro ⟨a, ha⟩ i
    have hstep := monotone_iff_forall_update_le.1 ha
    cases hai : a i
    · left
      intro x
      have hx := hstep (bitXor x a) i
      rw [bitXor_update, bitXor_update, bitXor_self_right, hai] at hx
      simpa using hx
    · right
      intro x
      have hx := hstep (bitXor x a) i
      rw [bitXor_update, bitXor_update, bitXor_self_right, hai] at hx
      simpa using hx

/-- The support `{x | f x = true}` of a Boolean function on `ι → Bool`. -/
def supportFinset {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    Finset (ι → Bool) :=
  Finset.univ.filter fun x => f x = true

@[simp] theorem mem_supportFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {x : ι → Bool} : x ∈ supportFinset f ↔ f x = true := by
  simp [supportFinset]

/-- The symmetric difference of supports of `f` and `g` has cardinality equal to their Hamming
distance. -/
theorem card_symmDiff_supportFinset_eq_hammingDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → Bool) :
    #(symmDiff (supportFinset f) (supportFinset g)) = hammingDist f g := by
  rw [hammingDist]
  congr 1
  ext x
  simp only [mem_symmDiff, mem_supportFinset, mem_filter, mem_univ, true_and]
  cases f x <;> cases g x <;> simp

/-- Absolute Hamming distance from `f` to the class of unate Boolean functions. -/
noncomputable def distUnate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ :=
  sInf ((fun g => hammingDist f g) '' {g | IsUnate g})

theorem distUnate_le {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : (ι → Bool) → Bool}
    (hg : IsUnate g) : distUnate f ≤ hammingDist f g :=
  Nat.sInf_le ⟨g, hg, rfl⟩

theorem exists_isUnate_hammingDist_eq_distUnate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ∃ g : (ι → Bool) → Bool, IsUnate g ∧ hammingDist f g = distUnate f :=
  Nat.sInf_mem (s := (hammingDist f ·) '' {g | IsUnate g})
    ⟨_, fun _ => false, monotone_const.isUnate, rfl⟩

theorem distUnate_le_distMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : distUnate f ≤ distMonotone f := by
  obtain ⟨g, hg, hfg⟩ := exists_monotone_hammingDist_eq_distMonotone f
  exact hfg ▸ distUnate_le hg.isUnate

/-- Sparse relative distance `|f⁻¹(1) △ g⁻¹(1)| / |f⁻¹(1)|`. -/
noncomputable def sparseRelDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → Bool) : ℝ :=
  (#(symmDiff (supportFinset f) (supportFinset g)) : ℝ) / (#(supportFinset f) : ℝ)

theorem sparseRelDist_eq_hammingDist_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → Bool) :
    sparseRelDist f g = (hammingDist f g : ℝ) / (#(supportFinset f) : ℝ) := by
  rw [sparseRelDist, card_symmDiff_supportFinset_eq_hammingDist]

/-- Sparse relative distance from `f` to monotone functions. -/
noncomputable def sparseRelDistMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℝ :=
  (distMonotone f : ℝ) / (#(supportFinset f) : ℝ)

/-- Sparse relative distance from `f` to unate functions. -/
noncomputable def sparseRelDistUnate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℝ :=
  (distUnate f : ℝ) / (#(supportFinset f) : ℝ)

theorem sparseRelDistUnate_le_sparseRelDistMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : sparseRelDistUnate f ≤ sparseRelDistMonotone f := by
  rw [sparseRelDistUnate, sparseRelDistMonotone]
  gcongr
  exact distUnate_le_distMonotone f

theorem le_sparseRelDistMonotone_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {ε : ℝ} :
    ε ≤ sparseRelDistMonotone f ↔
      ∀ g : (ι → Bool) → Bool, Monotone g → ε ≤ sparseRelDist f g := by
  constructor
  · intro h g hg
    rw [sparseRelDist_eq_hammingDist_div]
    refine h.trans ?_
    rw [sparseRelDistMonotone]
    gcongr
    exact distMonotone_le hg
  · intro h
    obtain ⟨g, hg, hfg⟩ := exists_monotone_hammingDist_eq_distMonotone f
    simpa [sparseRelDistMonotone, sparseRelDist_eq_hammingDist_div, hfg] using h g hg

theorem le_sparseRelDistUnate_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {ε : ℝ} :
    ε ≤ sparseRelDistUnate f ↔
      ∀ g : (ι → Bool) → Bool, IsUnate g → ε ≤ sparseRelDist f g := by
  constructor
  · intro h g hg
    rw [sparseRelDist_eq_hammingDist_div]
    refine h.trans ?_
    rw [sparseRelDistUnate]
    gcongr
    exact distUnate_le hg
  · intro h
    obtain ⟨g, hg, hfg⟩ := exists_isUnate_hammingDist_eq_distUnate f
    simpa [sparseRelDistUnate, sparseRelDist_eq_hammingDist_div, hfg] using h g hg

/-- If `S` is a finite set of pairwise vertex-disjoint pairs `(x, y)` violating monotonicity of `f`
(`x ≤ y`, `f x = true`, and `f y = false`), then `|S| / 2^|ι| ≤ relDistMonotone f`. -/
theorem disjoint_violating_pairs_le_relDistMonotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ((ι → Bool) × (ι → Bool)))
    (hviol : ∀ p ∈ S, p.1 ≤ p.2 ∧ f p.1 = true ∧ f p.2 = false)
    (hdisj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    (#S : ℝ) / (2 : ℝ) ^ Fintype.card ι ≤ relDistMonotone f := by
  rw [relDistMonotone_eq]
  gcongr
  obtain ⟨g, hg, hfg⟩ := exists_monotone_hammingDist_eq_distMonotone f
  rw [← hfg, hammingDist]
  have hcard : #S ≤ #(Finset.univ.filter fun z => f z ≠ g z) := by
    refine Finset.card_le_card_of_injOn
      (fun p => if f p.1 ≠ g p.1 then p.1 else p.2) ?_ ?_
    · intro p hp
      obtain ⟨hle, hf1, hf2⟩ := hviol p (mem_coe.1 hp)
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      split_ifs with h1
      · exact h1
      · intro h2
        have hg1 : g p.1 = true := by rw [← not_ne_iff.1 h1, hf1]
        have hg2 : g p.2 = false := by rw [← h2, hf2]
        have hle' := hg hle
        rw [hg1, hg2] at hle'
        exact absurd hle' (by decide)
    · intro p hp q hq heq
      by_contra hne
      obtain ⟨h11, h12, h21, h22⟩ := hdisj p (mem_coe.1 hp) q (mem_coe.1 hq) hne
      dsimp only at heq
      split_ifs at heq
      · exact h11 heq
      · exact h12 heq
      · exact h21 heq
      · exact h22 heq
  exact_mod_cast hcard

/-- For any coordinate `i`, the minimum of the numbers of strictly increasing
(`violatedEdges (!f) i`) and strictly decreasing (`violatedEdges f i`) `i`-edges, divided by
`|f⁻¹(1)|`, lower-bounds `sparseRelDistUnate f`. -/
theorem min_directed_edges_le_sparseRelDistUnate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (i : ι) :
    (min #(violatedEdges (fun x => !(f x)) i) #(violatedEdges f i) : ℝ) /
      (#(supportFinset f) : ℝ) ≤ sparseRelDistUnate f := by
  rw [sparseRelDistUnate]
  gcongr
  obtain ⟨g, hg, hfg⟩ := exists_isUnate_hammingDist_eq_distUnate f
  rw [← hfg]
  have hle : min #(violatedEdges (fun x => !(f x)) i) #(violatedEdges f i) ≤ hammingDist f g := by
    rcases hg i with hinc | hdec
    · exact (Nat.min_le_right _ _).trans
        (card_violatedEdges_le_hammingDist_of_forall_update_le hinc)
    · refine (Nat.min_le_left _ _).trans ?_
      rw [← BitString.hammingDist_not f g]
      exact card_violatedEdges_le_hammingDist_of_forall_update_le fun x => by
        have h := hdec x
        cases h1 : g (Function.update x i false) <;> cases h2 : g (Function.update x i true) <;>
          simp_all
  exact_mod_cast hle

end Cslib.BitString
