/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Fusion.Semifilter
public import CslibFrontier.Computability.Circuit.Fusion.DeMorgan
public import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigdersonLeafSize
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Tactic.NatLog

/-!
# Tree-like fusion, Karchmer–Wigderson duality, and grill collapse barriers

A *bipartite tree-like fusion derivation* (`RelFusionTree R A B`) proves that a relation
`R : X → Y → Z → Prop` is solvable on `A × B` by recursively covering `A ⊆ A₀ ∪ A₁`
(`leftSplit`, OR-fusion / Alice's move) or `B ⊆ B₀ ∪ B₁` (`rightSplit`, AND-fusion / Bob's move)
until reaching `z`-monochromatic leaves. Allowing overlapping covers yields no advantage over
deterministic partitions: converting between `RelFusionTree` and `Communication.Protocol`
preserves both `depth` and `leafCount` exactly, unifying tree-like fusion with Karchmer–Wigderson
communication games, De Morgan formulas, monotone formulas, and KRW universal-relation games
[KarchmerWigderson1990], [KarchmerRazWigderson1995], [Jukna2012], [KushilevitzNisan1997].

Directly extracting the Bob-split pairs from a `RelFusionTree` produces a semifilter
`PairCover` (`RelFusionTree.toPairCover`) of length equal to `rightSplitCount` with no
circuit intermediary. Pairing a tree with its player-swapped dual (`RelFusionTree.swap`) yields a
two-sided fusion lower bound on De Morgan formula size and monotone formula leaf size
(`pairCoverComplexity_add_compl_add_one_le_formulaSize`,
`pairCoverComplexity_add_monotoneDual_add_one_le_monotoneLeafSize`), which is tight on `AND_n`.

Two structural barriers delimit flat semifilter fusion
(`CslibFrontier.Computability.Circuit.Fusion.Semifilter`) relative to tree-like fusion and
formulas:

1. **One-sided OR-collapse:** for `OR_n`, flat `pairCoverComplexity` vanishes for every `n`
   (`pairCoverComplexity_or_eq_zero`), whereas `relFusionLeafSize = n` and
   `relFusionDepth = Nat.clog 2 n` (`relFusionLeafSize_or_eq`, `relFusionDepth_or_eq_clog`).
2. **Universal linear grill collapse and exponential `AND_n` gap:** a semifilter is a *grill*
   (`Semifilter.IsGrill`) if `F (s ∪ t) → F s ∨ F t`. Every grill is a semi-ultrafilter
   (`Semifilter.IsGrill.isUltra`), yet for every `n`-bit Boolean function (monotone or
   non-monotone), restricting `PairCover` witnesses to grills collapses `pairCoverComplexity` to
   at most `n` (`pairCoverComplexity_isGrill_le_literals`,
   `pairCoverComplexity_isGrill_le_monotone`). On `AND_n`, unrestricted cover complexity is
   exactly `n - 1` (`pairCoverComplexity_and_eq`, via a connected-component `PairDerivation`
   invariant), while grill cover complexity is at most `Nat.clog 2 n`
   (`pairCoverComplexity_and_isGrill_le_clog`). Thus any superlinear circuit or formula lower
   bound via `pairCoverComplexity` requires non-grill semifilters.

The direct tree-to-`PairCover` extraction, two-sided formula bounds, universal linear grill
collapse, and `AND_n` unrestricted-vs-grill separation are original formalizations.

## Main definitions

* `Cslib.Circuits.Fusion.RelFusionTree`: bipartite tree-like fusion derivations for `R` on `A × B`.
* `Cslib.Circuits.Fusion.RelFusionTree.depth`, `Cslib.Circuits.Fusion.RelFusionTree.leafCount`,
  `Cslib.Circuits.Fusion.RelFusionTree.leftSplitCount`,
  `Cslib.Circuits.Fusion.RelFusionTree.rightSplitCount`: structural measures.
* `Cslib.Circuits.Fusion.RelFusionTree.toProtocol`,
  `Cslib.Circuits.Fusion.RelFusionTree.ofProtocol`: exact conversions with deterministic
  protocols.
* `Cslib.Circuits.Fusion.relFusionDepth`, `Cslib.Circuits.Fusion.relFusionLeafSize`: minimum
  tree-like fusion depth and leaf count.
* `Cslib.Circuits.Fusion.RelFusionTree.toPairCover`: direct semifilter `PairCover` extraction.
* `Cslib.Circuits.Fusion.Semifilter.IsGrill`: union-splitting semifilters (grills).

## Main results

* `Cslib.Circuits.Fusion.relFusionDepth_eq_ecomplexity`,
  `Cslib.Circuits.Fusion.relFusionLeafSize_eq_minLeafCount`: exact 3-way duality with
  `Communication.Protocol`.
* `Cslib.Circuits.Fusion.relFusionDepth_differsAt_eq_formulaDepth`,
  `Cslib.Circuits.Fusion.relFusionLeafSize_differsAt_eq_formulaSize`,
  `Cslib.Circuits.Fusion.relFusionDepth_exceedsAt_eq_eformulaDepth`: specializations to De Morgan
  and monotone formulas.
* `Cslib.Circuits.Fusion.pairCoverComplexity_add_compl_add_one_le_formulaSize`,
  `Cslib.Circuits.Fusion.pairCoverComplexity_add_monotoneDual_add_one_le_monotoneLeafSize`:
  two-sided fusion lower bounds on formula size.
* `Cslib.Circuits.Fusion.pairCoverComplexity_or_eq_zero`,
  `Cslib.Circuits.Fusion.relFusionLeafSize_or_eq`,
  `Cslib.Circuits.Fusion.relFusionDepth_or_eq_clog`: one-sided OR-collapse barrier.
* `Cslib.Circuits.Fusion.Semifilter.IsGrill.isUltra`,
  `Cslib.Circuits.Fusion.Semifilter.exists_nonempty_support_of_isGrill`: structure of grills.
* `Cslib.Circuits.Fusion.pairCoverComplexity_isGrill_le_literals`,
  `Cslib.Circuits.Fusion.pairCoverComplexity_isGrill_le_monotone`: universal linear grill ceiling
  `≤ n`.
* `Cslib.Circuits.Fusion.pairCoverComplexity_and_eq`,
  `Cslib.Circuits.Fusion.pairCoverComplexity_and_isGrill_le_clog`: exact exponential
  unrestricted-vs-grill separation (`n - 1` vs `Nat.clog 2 n`) on `AND_n`.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct
  Sum in Communication Complexity*][KarchmerRazWigderson1995]
* [A. A. Razborov, *On the method of approximations*][Razborov1989]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [I. C. Oliveira, *Notes on the Method of Approximations and the Emergence of the Fusion
  Method*][Oliveira2018Approximation]
* [B. P. Cavalar and I. C. Oliveira, *Boolean Circuit Complexity and Two-Dimensional Cover
  Problems*][CavalarOliveira2025]
-/

public section

namespace Cslib.Circuits.Fusion

universe u v w

/-! ### Tree-like bipartite fusion derivations -/

/-- A bipartite tree-like fusion derivation for `R : X → Y → Z → Prop` on `A × B`. Leaves certify
`z`-monochromatic rectangles; `leftSplit` covers `A ⊆ A₀ ∪ A₁` (OR-fusion / Alice's move) and
`rightSplit` covers `B ⊆ B₀ ∪ B₁` (AND-fusion / Bob's move), allowing overlapping covers. -/
inductive RelFusionTree {X : Type u} {Y : Type v} {Z : Type w}
    (R : X → Y → Z → Prop) : Set X → Set Y → Type (max u v w)
  /-- Base rectangle `A × B` monochromatic for output `z`. -/
  | leaf {A : Set X} {B : Set Y} (z : Z) (h : ∀ x ∈ A, ∀ y ∈ B, R x y z) :
      RelFusionTree R A B
  /-- Alice split (OR-fusion): cover `A ⊆ A₀ ∪ A₁` with `B` unchanged. -/
  | leftSplit {A A₀ A₁ : Set X} {B : Set Y} (hcov : A ⊆ A₀ ∪ A₁)
      (t₀ : RelFusionTree R A₀ B) (t₁ : RelFusionTree R A₁ B) :
      RelFusionTree R A B
  /-- Bob split (AND-fusion): cover `B ⊆ B₀ ∪ B₁` with `A` unchanged. -/
  | rightSplit {A : Set X} {B B₀ B₁ : Set Y} (hcov : B ⊆ B₀ ∪ B₁)
      (t₀ : RelFusionTree R A B₀) (t₁ : RelFusionTree R A B₁) :
      RelFusionTree R A B

namespace RelFusionTree

variable {X : Type u} {Y : Type v} {Z : Type w} {R : X → Y → Z → Prop}
variable {A A' : Set X} {B B' : Set Y}

/-- Tree depth (maximum number of splits along a root-to-leaf path). -/
@[expose] def depth : {A : Set X} → {B : Set Y} → RelFusionTree R A B → ℕ
  | _, _, .leaf _ _ => 0
  | _, _, .leftSplit _ t₀ t₁ => max t₀.depth t₁.depth + 1
  | _, _, .rightSplit _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- Number of leaves of the fusion tree. -/
@[expose] def leafCount : {A : Set X} → {B : Set Y} → RelFusionTree R A B → ℕ
  | _, _, .leaf _ _ => 1
  | _, _, .leftSplit _ t₀ t₁ => t₀.leafCount + t₁.leafCount
  | _, _, .rightSplit _ t₀ t₁ => t₀.leafCount + t₁.leafCount

/-- Number of `leftSplit` (OR-fusion / Alice) nodes. -/
@[expose] def leftSplitCount : {A : Set X} → {B : Set Y} → RelFusionTree R A B → ℕ
  | _, _, .leaf _ _ => 0
  | _, _, .leftSplit _ t₀ t₁ => t₀.leftSplitCount + t₁.leftSplitCount + 1
  | _, _, .rightSplit _ t₀ t₁ => t₀.leftSplitCount + t₁.leftSplitCount

/-- Number of `rightSplit` (AND-fusion / Bob) nodes. -/
@[expose] def rightSplitCount : {A : Set X} → {B : Set Y} → RelFusionTree R A B → ℕ
  | _, _, .leaf _ _ => 0
  | _, _, .leftSplit _ t₀ t₁ => t₀.rightSplitCount + t₁.rightSplitCount
  | _, _, .rightSplit _ t₀ t₁ => t₀.rightSplitCount + t₁.rightSplitCount + 1

@[simp] theorem depth_leaf (z : Z) (h : ∀ x ∈ A, ∀ y ∈ B, R x y z) : (leaf z h).depth = 0 := rfl
@[simp] theorem depth_leftSplit {A₀ A₁ : Set X} (hcov : A ⊆ A₀ ∪ A₁)
    (t₀ : RelFusionTree R A₀ B) (t₁ : RelFusionTree R A₁ B) :
    (leftSplit hcov t₀ t₁).depth = max t₀.depth t₁.depth + 1 := rfl
@[simp] theorem depth_rightSplit {B₀ B₁ : Set Y} (hcov : B ⊆ B₀ ∪ B₁)
    (t₀ : RelFusionTree R A B₀) (t₁ : RelFusionTree R A B₁) :
    (rightSplit hcov t₀ t₁).depth = max t₀.depth t₁.depth + 1 := rfl
@[simp] theorem leafCount_leaf (z : Z) (h : ∀ x ∈ A, ∀ y ∈ B, R x y z) :
    (leaf z h).leafCount = 1 := rfl
@[simp] theorem leafCount_leftSplit {A₀ A₁ : Set X} (hcov : A ⊆ A₀ ∪ A₁)
    (t₀ : RelFusionTree R A₀ B) (t₁ : RelFusionTree R A₁ B) :
    (leftSplit hcov t₀ t₁).leafCount = t₀.leafCount + t₁.leafCount := rfl
@[simp] theorem leafCount_rightSplit {B₀ B₁ : Set Y} (hcov : B ⊆ B₀ ∪ B₁)
    (t₀ : RelFusionTree R A B₀) (t₁ : RelFusionTree R A B₁) :
    (rightSplit hcov t₀ t₁).leafCount = t₀.leafCount + t₁.leafCount := rfl
@[simp] theorem leftSplitCount_leaf (z : Z) (h : ∀ x ∈ A, ∀ y ∈ B, R x y z) :
    (leaf z h).leftSplitCount = 0 := rfl
@[simp] theorem leftSplitCount_leftSplit {A₀ A₁ : Set X} (hcov : A ⊆ A₀ ∪ A₁)
    (t₀ : RelFusionTree R A₀ B) (t₁ : RelFusionTree R A₁ B) :
    (leftSplit hcov t₀ t₁).leftSplitCount = t₀.leftSplitCount + t₁.leftSplitCount + 1 := rfl
@[simp] theorem leftSplitCount_rightSplit {B₀ B₁ : Set Y} (hcov : B ⊆ B₀ ∪ B₁)
    (t₀ : RelFusionTree R A B₀) (t₁ : RelFusionTree R A B₁) :
    (rightSplit hcov t₀ t₁).leftSplitCount = t₀.leftSplitCount + t₁.leftSplitCount := rfl
@[simp] theorem rightSplitCount_leaf (z : Z) (h : ∀ x ∈ A, ∀ y ∈ B, R x y z) :
    (leaf z h).rightSplitCount = 0 := rfl
@[simp] theorem rightSplitCount_leftSplit {A₀ A₁ : Set X} (hcov : A ⊆ A₀ ∪ A₁)
    (t₀ : RelFusionTree R A₀ B) (t₁ : RelFusionTree R A₁ B) :
    (leftSplit hcov t₀ t₁).rightSplitCount = t₀.rightSplitCount + t₁.rightSplitCount := rfl
@[simp] theorem rightSplitCount_rightSplit {B₀ B₁ : Set Y} (hcov : B ⊆ B₀ ∪ B₁)
    (t₀ : RelFusionTree R A B₀) (t₁ : RelFusionTree R A B₁) :
    (rightSplit hcov t₀ t₁).rightSplitCount = t₀.rightSplitCount + t₁.rightSplitCount + 1 := rfl

/-- Binary-tree identity: `leftSplitCount + rightSplitCount + 1 = leafCount`. -/
theorem splitCount_add_one_eq_leafCount (t : RelFusionTree R A B) :
    t.leftSplitCount + t.rightSplitCount + 1 = t.leafCount := by
  induction t <;> simp only [leftSplitCount, rightSplitCount, leafCount] at * <;> omega

/-- Every fusion tree has at least one leaf. -/
theorem leafCount_pos (t : RelFusionTree R A B) : 0 < t.leafCount :=
  t.splitCount_add_one_eq_leafCount ▸ Nat.succ_pos _

/-- A fusion tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (t : RelFusionTree R A B) : t.leafCount ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ _ => simp
  | leftSplit _ _ _ ih₀ ih₁ | rightSplit _ _ _ ih₀ ih₁ =>
    simp only [leafCount, depth]
    nat_log

/-! ### Functorial combinators -/

/-- Downward restriction of a fusion tree to a sub-rectangle `A' × B' ⊆ A × B`. -/
def mono : {A A' : Set X} → {B B' : Set Y} → A' ⊆ A → B' ⊆ B →
    RelFusionTree R A B → RelFusionTree R A' B'
  | _, _, _, _, hA, hB, .leaf z h => .leaf z fun x hx y hy => h x (hA hx) y (hB hy)
  | _, _, _, _, hA, hB, .leftSplit hcov t₀ t₁ =>
      .leftSplit (hA.trans hcov) (t₀.mono Set.Subset.rfl hB) (t₁.mono Set.Subset.rfl hB)
  | _, _, _, _, hA, hB, .rightSplit hcov t₀ t₁ =>
      .rightSplit (hB.trans hcov) (t₀.mono hA Set.Subset.rfl) (t₁.mono hA Set.Subset.rfl)

private theorem measures_mono (hA : A' ⊆ A) (hB : B' ⊆ B) (t : RelFusionTree R A B) :
    (t.mono hA hB).depth = t.depth ∧ (t.mono hA hB).leafCount = t.leafCount ∧
      (t.mono hA hB).leftSplitCount = t.leftSplitCount ∧
      (t.mono hA hB).rightSplitCount = t.rightSplitCount := by
  induction t generalizing A' B' with
  | leaf _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | leftSplit _ _ _ ih₀ ih₁ => simp [mono, ih₀ Set.Subset.rfl hB, ih₁ Set.Subset.rfl hB]
  | rightSplit _ _ _ ih₀ ih₁ => simp [mono, ih₀ hA Set.Subset.rfl, ih₁ hA Set.Subset.rfl]

@[simp] theorem depth_mono (hA : A' ⊆ A) (hB : B' ⊆ B) (t : RelFusionTree R A B) :
    (t.mono hA hB).depth = t.depth := (t.measures_mono hA hB).left
@[simp] theorem leafCount_mono (hA : A' ⊆ A) (hB : B' ⊆ B) (t : RelFusionTree R A B) :
    (t.mono hA hB).leafCount = t.leafCount := (t.measures_mono hA hB).right.left
@[simp] theorem leftSplitCount_mono (hA : A' ⊆ A) (hB : B' ⊆ B) (t : RelFusionTree R A B) :
    (t.mono hA hB).leftSplitCount = t.leftSplitCount := (t.measures_mono hA hB).right.right.left
@[simp] theorem rightSplitCount_mono (hA : A' ⊆ A) (hB : B' ⊆ B) (t : RelFusionTree R A B) :
    (t.mono hA hB).rightSplitCount = t.rightSplitCount := (t.measures_mono hA hB).right.right.right

/-- Exchange Alice and Bob, swapping `leftSplit` and `rightSplit`. -/
def swap : {A : Set X} → {B : Set Y} →
    RelFusionTree R A B → RelFusionTree (fun y x z => R x y z) B A
  | _, _, .leaf z h => .leaf z fun y hy x hx => h x hx y hy
  | _, _, .leftSplit hcov t₀ t₁ => .rightSplit hcov t₀.swap t₁.swap
  | _, _, .rightSplit hcov t₀ t₁ => .leftSplit hcov t₀.swap t₁.swap

private theorem measures_swap (t : RelFusionTree R A B) :
    t.swap.depth = t.depth ∧ t.swap.leafCount = t.leafCount ∧
      t.swap.leftSplitCount = t.rightSplitCount ∧ t.swap.rightSplitCount = t.leftSplitCount := by
  induction t <;> simp [swap, *]

@[simp] theorem depth_swap (t : RelFusionTree R A B) : t.swap.depth = t.depth :=
  t.measures_swap.left
@[simp] theorem leafCount_swap (t : RelFusionTree R A B) : t.swap.leafCount = t.leafCount :=
  t.measures_swap.right.left
@[simp] theorem leftSplitCount_swap (t : RelFusionTree R A B) :
    t.swap.leftSplitCount = t.rightSplitCount := t.measures_swap.right.right.left
@[simp] theorem rightSplitCount_swap (t : RelFusionTree R A B) :
    t.swap.rightSplitCount = t.leftSplitCount := t.measures_swap.right.right.right

/-- Transport a fusion tree along a relation implication `R → R'`. -/
def ofImp {R' : X → Y → Z → Prop} (hR : ∀ x y z, R x y z → R' x y z) :
    {A : Set X} → {B : Set Y} → RelFusionTree R A B → RelFusionTree R' A B
  | _, _, .leaf z h => .leaf z fun x hx y hy => hR x y z (h x hx y hy)
  | _, _, .leftSplit hcov t₀ t₁ => .leftSplit hcov (t₀.ofImp hR) (t₁.ofImp hR)
  | _, _, .rightSplit hcov t₀ t₁ => .rightSplit hcov (t₀.ofImp hR) (t₁.ofImp hR)

@[simp] theorem rightSplitCount_ofImp {R' : X → Y → Z → Prop}
    (hR : ∀ x y z, R x y z → R' x y z) (t : RelFusionTree R A B) :
    (t.ofImp hR).rightSplitCount = t.rightSplitCount := by
  induction t <;> simp [ofImp, *]

/-- Push a fusion tree forward along maps `f : X → X'` and `g : Y → Y'`. -/
private def mapSides {X' : Type*} {Y' : Type*} {R' : X' → Y' → Z → Prop}
    (f : X → X') (g : Y → Y') (hfg : ∀ x y z, R x y z → R' (f x) (g y) z) :
    {A : Set X} → {B : Set Y} → RelFusionTree R A B → RelFusionTree R' (f '' A) (g '' B)
  | _, _, .leaf z h => .leaf z fun _ ⟨x, hx, hfx⟩ _ ⟨y, hy, hgy⟩ =>
      hfx ▸ hgy ▸ hfg x y z (h x hx y hy)
  | _, _, .leftSplit hcov t₀ t₁ =>
      .leftSplit (by
        rw [← Set.image_union]
        exact Set.image_mono hcov)
        (t₀.mapSides f g hfg) (t₁.mapSides f g hfg)
  | _, _, .rightSplit hcov t₀ t₁ =>
      .rightSplit (by
        rw [← Set.image_union]
        exact Set.image_mono hcov)
        (t₀.mapSides f g hfg) (t₁.mapSides f g hfg)

private theorem measures_mapSides {X' : Type*} {Y' : Type*} {R' : X' → Y' → Z → Prop}
    (f : X → X') (g : Y → Y') (hfg : ∀ x y z, R x y z → R' (f x) (g y) z)
    (t : RelFusionTree R A B) :
    (t.mapSides f g hfg).depth = t.depth ∧
      (t.mapSides f g hfg).leafCount = t.leafCount ∧
      (t.mapSides f g hfg).leftSplitCount = t.leftSplitCount ∧
      (t.mapSides f g hfg).rightSplitCount = t.rightSplitCount := by
  induction t <;> simp [mapSides, *]

/-! ### Exact equivalence with deterministic communication protocols -/

/-- Cover-to-partition tightening: compile any fusion tree (even with overlapping covers) into a
deterministic `Communication.Protocol` of the exact same depth and leaf count. -/
noncomputable def toProtocol :
    {A : Set X} → {B : Set Y} → RelFusionTree R A B → Communication.Protocol X Y Z
  | _, _, .leaf z _ => .output z
  | _, _, .leftSplit (A₀ := A₀) _ t₀ t₁ =>
      .alice (fun x => @decide (x ∈ A₀) (Classical.propDecidable _)) t₁.toProtocol t₀.toProtocol
  | _, _, .rightSplit (B₀ := B₀) _ t₀ t₁ =>
      .bob (fun y => @decide (y ∈ B₀) (Classical.propDecidable _)) t₁.toProtocol t₀.toProtocol

/-- The compiled protocol solves `R` on `A × B`. -/
theorem solves_toProtocol (t : RelFusionTree R A B) : t.toProtocol.Solves R A B := by
  induction t with
  | leaf z h => exact h
  | @leftSplit A A₀ A₁ B hcov _ _ ih₀ ih₁ =>
    intro x hx y hy
    by_cases hx₀ : x ∈ A₀
    · simpa [toProtocol, hx₀] using ih₀ x hx₀ y hy
    · simpa [toProtocol, hx₀] using ih₁ x ((hcov hx).resolve_left hx₀) y hy
  | @rightSplit A B B₀ B₁ hcov _ _ ih₀ ih₁ =>
    intro x hx y hy
    by_cases hy₀ : y ∈ B₀
    · simpa [toProtocol, hy₀] using ih₀ x hx y hy₀
    · simpa [toProtocol, hy₀] using ih₁ x hx y ((hcov hy).resolve_left hy₀)

/-- Compiling to a protocol preserves depth exactly. -/
@[simp] theorem depth_toProtocol (t : RelFusionTree R A B) : t.toProtocol.depth = t.depth := by
  induction t <;> simp [toProtocol, Nat.max_comm, *]

/-- Compiling to a protocol preserves leaf count exactly. -/
@[simp] theorem leafCount_toProtocol (t : RelFusionTree R A B) :
    t.toProtocol.leafCount = t.leafCount := by
  induction t <;> simp [toProtocol, Nat.add_comm, *]

/-- Lift any deterministic protocol solving `R` on `A × B` to a `RelFusionTree` with exact depth
and leaf count. -/
def ofProtocol : (p : Communication.Protocol X Y Z) → {A : Set X} → {B : Set Y} →
    p.Solves R A B → RelFusionTree R A B
  | .output z, _, _, hp => .leaf z hp
  | .alice send p₀ p₁, A, B, hp =>
      have hcov : A ⊆ {x ∈ A | send x = false} ∪ {x ∈ A | send x = true} := fun x hx => by
        cases h : send x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      have hp₀ : p₀.Solves R {x ∈ A | send x = false} B := fun x hx y hy => by
        simpa only [Communication.Protocol.run_alice, hx.right, Bool.cond_false] using
          hp x hx.left y hy
      have hp₁ : p₁.Solves R {x ∈ A | send x = true} B := fun x hx y hy => by
        simpa only [Communication.Protocol.run_alice, hx.right, Bool.cond_true] using
          hp x hx.left y hy
      .leftSplit hcov (ofProtocol p₀ hp₀) (ofProtocol p₁ hp₁)
  | .bob send p₀ p₁, A, B, hp =>
      have hcov : B ⊆ {y ∈ B | send y = false} ∪ {y ∈ B | send y = true} := fun y hy => by
        cases h : send y
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      have hp₀ : p₀.Solves R A {y ∈ B | send y = false} := fun x hx y hy => by
        simpa only [Communication.Protocol.run_bob, hy.right, Bool.cond_false] using
          hp x hx y hy.left
      have hp₁ : p₁.Solves R A {y ∈ B | send y = true} := fun x hx y hy => by
        simpa only [Communication.Protocol.run_bob, hy.right, Bool.cond_true] using
          hp x hx y hy.left
      .rightSplit hcov (ofProtocol p₀ hp₀) (ofProtocol p₁ hp₁)

/-- Lifting a protocol preserves depth exactly. -/
@[simp] theorem depth_ofProtocol {p : Communication.Protocol X Y Z} (hp : p.Solves R A B) :
    (ofProtocol p hp).depth = p.depth := by
  induction p generalizing A B with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    exact congrArg (· + 1) (congrArg₂ max (ih₀ _) (ih₁ _))

/-- Lifting a protocol preserves leaf count exactly. -/
@[simp] theorem leafCount_ofProtocol {p : Communication.Protocol X Y Z} (hp : p.Solves R A B) :
    (ofProtocol p hp).leafCount = p.leafCount := by
  induction p generalizing A B with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ =>
    exact congrArg₂ (· + ·) (ih₀ _) (ih₁ _)

end RelFusionTree

/-! ### Tree-like fusion complexity measures and exact dualities -/

section Duality

variable {X : Type u} {Y : Type v} {Z : Type w} {R : X → Y → Z → Prop} {A : Set X} {B : Set Y}

/-- Minimum depth of a bipartite fusion tree solving `R` on `A × B`, or `⊤` if none exists. -/
noncomputable def relFusionDepth (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ t : RelFusionTree R A B, (t.depth : ℕ∞)

/-- Minimum leaf count of a bipartite fusion tree solving `R` on `A × B`, or `⊤` if none
exists. -/
noncomputable def relFusionLeafSize (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) : ℕ∞ :=
  ⨅ t : RelFusionTree R A B, (t.leafCount : ℕ∞)

theorem relFusionDepth_le (t : RelFusionTree R A B) : relFusionDepth R A B ≤ t.depth := iInf_le _ t
theorem le_relFusionDepth_iff {k : ℕ∞} :
    k ≤ relFusionDepth R A B ↔ ∀ t : RelFusionTree R A B, k ≤ t.depth := le_iInf_iff
theorem relFusionDepth_le_iff {k : ℕ} :
    relFusionDepth R A B ≤ k ↔ ∃ t : RelFusionTree R A B, t.depth ≤ k :=
  ENat.iInf_natCast_le_natCast_iff
theorem relFusionLeafSize_le (t : RelFusionTree R A B) :
    relFusionLeafSize R A B ≤ t.leafCount := iInf_le _ t
theorem le_relFusionLeafSize_iff {k : ℕ∞} :
    k ≤ relFusionLeafSize R A B ↔ ∀ t : RelFusionTree R A B, k ≤ t.leafCount := le_iInf_iff
theorem relFusionLeafSize_le_iff {k : ℕ} :
    relFusionLeafSize R A B ≤ k ↔ ∃ t : RelFusionTree R A B, t.leafCount ≤ k :=
  ENat.iInf_natCast_le_natCast_iff

/-- **Exact depth duality (`RelFusionTree ↔ Protocol`).** Minimum tree-like fusion depth equals
deterministic communication complexity `Protocol.ecomplexity R A B`. -/
theorem relFusionDepth_eq_ecomplexity (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) :
    relFusionDepth R A B = Communication.Protocol.ecomplexity R A B :=
  le_antisymm
    (Communication.Protocol.le_ecomplexity_iff.mpr fun p hp =>
      (relFusionDepth_le (RelFusionTree.ofProtocol p hp)).trans_eq (by simp))
    (le_relFusionDepth_iff.mpr fun t =>
      (Communication.Protocol.ecomplexity_le_depth t.solves_toProtocol).trans_eq (by simp))

/-- **Exact leaf-size duality (`RelFusionTree ↔ Protocol`).** Minimum tree-like fusion leaf count
equals `Protocol.minLeafCount R A B`. -/
theorem relFusionLeafSize_eq_minLeafCount (R : X → Y → Z → Prop) (A : Set X) (B : Set Y) :
    relFusionLeafSize R A B = Communication.Protocol.minLeafCount R A B :=
  le_antisymm
    (Communication.Protocol.le_minLeafCount_iff.mpr fun p hp =>
      (relFusionLeafSize_le (RelFusionTree.ofProtocol p hp)).trans_eq (by simp))
    (le_relFusionLeafSize_iff.mpr fun t =>
      (Communication.Protocol.minLeafCount_le_leafCount t.solves_toProtocol).trans_eq (by simp))

/-- **De Morgan formula depth duality:** tree-like fusion depth of `DiffersAt` equals De Morgan
formula depth. -/
theorem relFusionDepth_differsAt_eq_formulaDepth {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    relFusionDepth Communication.DiffersAt {x | f x = true} {y | f y = false} =
      (Boolean.formulaDepth f : ℕ∞) := by
  rw [relFusionDepth_eq_ecomplexity, Boolean.formulaDepth_eq_ecomplexity]

/-- **De Morgan formula leaf-size duality (all functions):** tree-like fusion leaf size of
`DiffersAt` equals `max 1 (Boolean.formulaSize f)`. -/
theorem relFusionLeafSize_differsAt_eq_max_one_formulaSize {n : ℕ} [NeZero n]
    (f : BooleanFunction n) :
    relFusionLeafSize Communication.DiffersAt {x | f x = true} {y | f y = false} =
      max 1 (Boolean.formulaSize f : ℕ∞) := by
  rw [relFusionLeafSize_eq_minLeafCount, Boolean.max_one_formulaSize_eq_minLeafCount]

/-- **De Morgan formula leaf-size duality (non-constant functions):** for every surjective
`f : BooleanFunction n` (`[NeZero n]`), tree-like fusion leaf size of `DiffersAt` equals
`Boolean.formulaSize f`. -/
theorem relFusionLeafSize_differsAt_eq_formulaSize {n : ℕ} [NeZero n]
    {f : BooleanFunction n} (hf : Function.Surjective f) :
    relFusionLeafSize Communication.DiffersAt {x | f x = true} {y | f y = false} =
      (Boolean.formulaSize f : ℕ∞) := by
  rw [relFusionLeafSize_eq_minLeafCount, Boolean.formulaSize_eq_minLeafCount hf]

/-- **Monotone formula depth duality:** tree-like fusion depth of `ExceedsAt` equals monotone
formula depth `Monotone.eformulaDepth f`. -/
theorem relFusionDepth_exceedsAt_eq_eformulaDepth {n : ℕ} [NeZero n] (f : BooleanFunction n) :
    relFusionDepth Communication.ExceedsAt {x | f x = true} {y | f y = false} =
      Monotone.eformulaDepth f := by
  rw [relFusionDepth_eq_ecomplexity, Monotone.eformulaDepth_eq_ecomplexity]

end Duality

/-! ### Direct tree-to-`PairCover` extraction and two-sided formula lower bounds -/

section TreeToPairCover

variable {U : Type u} {k : ℕ} {target : Set U} {input : Fin k → Set U}

/-- Collect the complement-restricted Bob-split pairs `(Subtype.val ⁻¹' B₀ᶜ, Subtype.val ⁻¹' B₁ᶜ)`
from every `rightSplit` node of a source-relation fusion tree. -/
def RelFusionTree.rightSplitPairs :
    {A B : Set U} →
      RelFusionTree (fun x y (i : Fin k) => x ∈ input i ∧ y ∉ input i) A B →
      List (Set ↥(targetᶜ) × Set ↥(targetᶜ))
  | _, _, .leaf _ _ => []
  | _, _, .leftSplit _ t₀ t₁ => t₀.rightSplitPairs ++ t₁.rightSplitPairs
  | _, _, .rightSplit (B₀ := B₀) (B₁ := B₁) _ t₀ t₁ =>
      (Subtype.val ⁻¹' B₀ᶜ, Subtype.val ⁻¹' B₁ᶜ) :: (t₀.rightSplitPairs ++ t₁.rightSplitPairs)

/-- The collected pair list has length exactly `t.rightSplitCount`. -/
@[simp] theorem RelFusionTree.length_rightSplitPairs {A B : Set U}
    (t : RelFusionTree (fun x y (i : Fin k) => x ∈ input i ∧ y ∉ input i) A B) :
    (t.rightSplitPairs (target := target)).length = t.rightSplitCount := by
  induction t <;> simp [rightSplitPairs, *]

/-- Semifilter-invariant induction for `RelFusionTree.toPairCover`. -/
private theorem RelFusionTree.rightSplitPairs_not_preserves
    {admissible : Semifilter ↥(targetᶜ) → Prop} {A B : Set U}
    (t : RelFusionTree (fun x y (i : Fin k) => x ∈ input i ∧ y ∉ input i) A B)
    (w : SemifilterWitness target input admissible)
    (hx : w.point.val ∈ A) (hB : ¬ w.filter (Subtype.val ⁻¹' Bᶜ)) :
    ¬ ∀ p ∈ t.rightSplitPairs (target := target), w.filter.PreservesPair p := by
  induction t with
  | @leaf A' B' i h =>
    intro _
    rcases B'.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · exact hB (by simp [w.filter.apply_univ])
    · exact hB (w.filter.monotone (fun y hy hyB => (h _ hx _ hyB).2 hy)
        (w.above i (h _ hx y₀ hy₀).1))
  | leftSplit hcov _ _ ih₀ ih₁ =>
    rw [rightSplitPairs, List.forall_mem_append]
    rintro ⟨hp₀, hp₁⟩
    rcases hcov hx with hx₀ | hx₁
    · exact ih₀ hx₀ hB hp₀
    · exact ih₁ hx₁ hB hp₁
  | @rightSplit A' B' B₀ B₁ hcov _ _ ih₀ ih₁ =>
    rw [rightSplitPairs, List.forall_mem_cons, List.forall_mem_append]
    rintro ⟨hpres, hp₀, hp₁⟩
    by_cases h0 : w.filter (Subtype.val ⁻¹' B₀ᶜ)
    · exact ih₁ hx (fun h1 => hB (w.filter.monotone
        (a := (Subtype.val ⁻¹' B₀ᶜ) ∩ (Subtype.val ⁻¹' B₁ᶜ))
        (fun y hy hyB => (hcov hyB).elim hy.1 hy.2) (hpres h0 h1))) hp₁
    · exact ih₀ hx h0 hp₀

/-- Direct extraction of a flat semifilter `PairCover` from a tree-like fusion derivation,
avoiding any circuit intermediary. Its pair count is exactly `t.rightSplitCount`. -/
def RelFusionTree.toPairCover
    (t : RelFusionTree (fun x y (i : Fin k) => x ∈ input i ∧ y ∉ input i) target (targetᶜ))
    (admissible : Semifilter ↥(targetᶜ) → Prop := fun _ => True) :
    PairCover target input admissible where
  pairs := t.rightSplitPairs (target := target)
  isCover w := by
    have hempty : (Subtype.val : ↥(targetᶜ) → U) ⁻¹' (targetᶜ)ᶜ = ∅ := by
      ext y
      simp only [Set.mem_preimage, compl_compl, Set.mem_empty_iff_false, iff_false]
      exact y.property
    exact t.rightSplitPairs_not_preserves w w.point.property
      (hempty ▸ w.filter.not_apply_empty)

/-- Direct tree-to-`PairCover` extraction preserves `rightSplitCount` exactly. -/
@[simp] theorem RelFusionTree.length_toPairCover
    (t : RelFusionTree (fun x y (i : Fin k) => x ∈ input i ∧ y ∉ input i) target (targetᶜ))
    (admissible : Semifilter ↥(targetᶜ) → Prop := fun _ => True) :
    (t.toPairCover admissible).pairs.length = t.rightSplitCount :=
  t.length_rightSplitPairs

/-- Compile a `DiffersAt` fusion tree into a literal-separation fusion tree over
`Boolean.AltFormula.literals` by choosing polarity at each monochromatic leaf. -/
private noncomputable def RelFusionTree.toLiteralTree {n : ℕ} :
    {A B : Set (BitString n)} →
      RelFusionTree Communication.DiffersAt A B →
      RelFusionTree
        (fun x y (j : Fin (n + n)) =>
          Boolean.AltFormula.literals x j = true ∧ Boolean.AltFormula.literals y j ≠ true) A B
  | A, B, .leaf i h =>
      @dite _ (∃ x ∈ A, x i = true) (Classical.propDecidable _)
        (fun hpos => .leaf (Fin.castAdd n i) fun x hx y hy => by
          obtain ⟨x₀, hx₀A, hx₀i⟩ := hpos
          have hyi : y i = false := by
            cases hy_val : y i
            · rfl
            · exact (h x₀ hx₀A y hy (hx₀i.trans hy_val.symm)).elim
          have hxi : x i = true := by
            cases hx_val : x i
            · exact (h x hx y hy (hx_val.trans hyi.symm)).elim
            · rfl
          refine ⟨by simp only [Boolean.AltFormula.literals, Fin.append_left, hxi],
            by simp only [Boolean.AltFormula.literals, Fin.append_left, hyi, ne_eq,
              Bool.false_eq_true, not_false_eq_true]⟩)
        (fun hpos => .leaf (Fin.natAdd n i) fun x hx y hy => by
          have hxi : x i = false := by
            cases hx_val : x i
            · rfl
            · exact (hpos ⟨x, hx, hx_val⟩).elim
          have hyi : y i = true := by
            cases hy_val : y i
            · exact (h x hx y hy (hxi.trans hy_val.symm)).elim
            · rfl
          refine ⟨by simp only [Boolean.AltFormula.literals, Fin.append_right, hxi, Bool.not_false],
            by simp only [Boolean.AltFormula.literals, Fin.append_right, hyi, Bool.not_true, ne_eq,
              Bool.false_eq_true, not_false_eq_true]⟩)
  | _, _, .leftSplit hcov t₀ t₁ => .leftSplit hcov t₀.toLiteralTree t₁.toLiteralTree
  | _, _, .rightSplit hcov t₀ t₁ => .rightSplit hcov t₀.toLiteralTree t₁.toLiteralTree

private theorem RelFusionTree.rightSplitCount_toLiteralTree {n : ℕ} {A B : Set (BitString n)}
    (t : RelFusionTree Communication.DiffersAt A B) :
    t.toLiteralTree.rightSplitCount = t.rightSplitCount := by
  induction t with
  | leaf _ _ =>
    simp only [toLiteralTree]
    split_ifs <;> rfl
  | leftSplit _ _ _ ih₀ ih₁ | rightSplit _ _ _ ih₀ ih₁ => simp [toLiteralTree, ih₀, ih₁]

/-- Dualize an `ExceedsAt` fusion tree by swapping players and complementing every bit. -/
private def RelFusionTree.dualExceedsAt {n : ℕ} {A B A' B' : Set (BitString n)}
    (hA : A' ⊆ (fun x i => !x i) '' B) (hB : B' ⊆ (fun x i => !x i) '' A)
    (t : RelFusionTree Communication.ExceedsAt A B) :
    RelFusionTree Communication.ExceedsAt A' B' :=
  (t.swap.mapSides (R' := Communication.ExceedsAt) (fun x i => !x i) (fun x i => !x i)
    fun _ _ _ ⟨hx, hy⟩ =>
      ⟨by simp only [hy, Bool.not_false], by simp only [hx, Bool.not_true]⟩).mono hA hB

private theorem RelFusionTree.measures_dualExceedsAt {n : ℕ} {A B A' B' : Set (BitString n)}
    (hA : A' ⊆ (fun x i => !x i) '' B) (hB : B' ⊆ (fun x i => !x i) '' A)
    (t : RelFusionTree Communication.ExceedsAt A B) :
    (t.dualExceedsAt hA hB).depth = t.depth ∧
      (t.dualExceedsAt hA hB).leafCount = t.leafCount ∧
      (t.dualExceedsAt hA hB).leftSplitCount = t.rightSplitCount ∧
      (t.dualExceedsAt hA hB).rightSplitCount = t.leftSplitCount := by
  simp [dualExceedsAt, measures_mapSides]

/-- **Two-sided fusion bound on De Morgan tree-like leaf size:** for every `f : BooleanFunction n`
and arbitrary semifilter admissibility classes,
`ρ(f) + ρ(¬f) + 1 ≤ relFusionLeafSize DiffersAt f⁻¹(1) f⁻¹(0)`. -/
theorem pairCoverComplexity_add_compl_add_one_le_relFusionLeafSize {n : ℕ}
    (f : BooleanFunction n)
    (adm₁ : Semifilter ↥({x | f x = true}ᶜ) → Prop := fun _ => True)
    (adm₀ : Semifilter ↥({x | f x = false}ᶜ) → Prop := fun _ => True) :
    pairCoverComplexity {x | f x = true}
        (fun i => {x | Boolean.AltFormula.literals x i = true}) adm₁ +
      pairCoverComplexity {x | f x = false}
        (fun i => {x | Boolean.AltFormula.literals x i = true}) adm₀ + 1 ≤
      relFusionLeafSize Communication.DiffersAt {x | f x = true} {y | f y = false} := by
  refine le_relFusionLeafSize_iff.mpr fun t => ?_
  have h1 : pairCoverComplexity {x | f x = true}
      (fun i => {x | Boolean.AltFormula.literals x i = true}) adm₁ ≤ t.rightSplitCount :=
    (pairCoverComplexity_le ((t.mono Set.Subset.rfl
      (show ({x | f x = true}ᶜ : Set (BitString n)) ⊆ {y | f y = false} from
        fun _ hy => Bool.eq_false_iff.mpr hy)).toLiteralTree.toPairCover adm₁)).trans_eq
      (by simp [RelFusionTree.rightSplitCount_toLiteralTree])
  have h0 : pairCoverComplexity {x | f x = false}
      (fun i => {x | Boolean.AltFormula.literals x i = true}) adm₀ ≤ t.leftSplitCount :=
    (pairCoverComplexity_le (((t.swap.ofImp fun _ _ _ h => h.symm).mono Set.Subset.rfl
      (show ({x | f x = false}ᶜ : Set (BitString n)) ⊆ {x | f x = true} from
        fun _ hx => Bool.eq_true_of_not_eq_false hx)).toLiteralTree.toPairCover adm₀)).trans_eq
      (by simp [RelFusionTree.rightSplitCount_toLiteralTree])
  exact (add_le_add (add_le_add h1 h0) le_rfl).trans_eq <| by
    exact_mod_cast
      Nat.add_comm t.rightSplitCount t.leftSplitCount ▸ t.splitCount_add_one_eq_leafCount

/-- **Two-sided fusion lower bound on De Morgan formula size:** for every non-constant
`f : BooleanFunction n` (`[NeZero n]`),
`ρ_{adm₁}(f) + ρ_{adm₀}(¬f) + 1 ≤ Boolean.formulaSize f`. -/
theorem pairCoverComplexity_add_compl_add_one_le_formulaSize {n : ℕ} [NeZero n]
    {f : BooleanFunction n} (hf : Function.Surjective f)
    (adm₁ : Semifilter ↥({x | f x = true}ᶜ) → Prop := fun _ => True)
    (adm₀ : Semifilter ↥({x | f x = false}ᶜ) → Prop := fun _ => True) :
    pairCoverComplexity {x | f x = true}
        (fun i => {x | Boolean.AltFormula.literals x i = true}) adm₁ +
      pairCoverComplexity {x | f x = false}
        (fun i => {x | Boolean.AltFormula.literals x i = true}) adm₀ + 1 ≤
      (Boolean.formulaSize f : ℕ∞) := by
  rw [← relFusionLeafSize_differsAt_eq_formulaSize hf]
  exact pairCoverComplexity_add_compl_add_one_le_relFusionLeafSize f adm₁ adm₀

/-- **Two-sided monotone fusion bound on monotone tree-like leaf size:** pairing `f` with its
monotone dual `f*(x) = !(f (!x))` (`f*(x) = true ↔ f (!x) = false`) yields
`ρ_mon(f) + ρ_mon(f*) + 1 ≤ relFusionLeafSize ExceedsAt`. -/
theorem pairCoverComplexity_add_monotoneDual_add_one_le_relFusionLeafSize {n : ℕ}
    (f : BooleanFunction n)
    (adm₁ : Semifilter ↥({x : BitString n | f x = true}ᶜ) → Prop := fun _ => True)
    (adm₀ : Semifilter ↥({x : BitString n | f (fun i => !x i) = false}ᶜ) → Prop :=
      fun _ => True) :
    pairCoverComplexity {x : BitString n | f x = true}
        (fun i => {x : BitString n | x i = true}) adm₁ +
      pairCoverComplexity {x : BitString n | f (fun i => !x i) = false}
        (fun i => {x : BitString n | x i = true}) adm₀ + 1 ≤
      relFusionLeafSize Communication.ExceedsAt {x | f x = true} {y | f y = false} := by
  refine le_relFusionLeafSize_iff.mpr fun t => ?_
  have hR : ∀ x y (i : Fin n), Communication.ExceedsAt x y i →
      x ∈ {z : BitString n | z i = true} ∧ y ∉ {z : BitString n | z i = true} :=
    fun _ _ _ ⟨hx, hy⟩ => ⟨hx, by simp [hy]⟩
  have h1 : pairCoverComplexity {x : BitString n | f x = true}
      (fun i => {x : BitString n | x i = true}) adm₁ ≤ t.rightSplitCount :=
    (pairCoverComplexity_le (((t.mono Set.Subset.rfl
      (show ({x : BitString n | f x = true}ᶜ : Set (BitString n)) ⊆ {y | f y = false} from
        fun _ hy => Bool.eq_false_iff.mpr hy)).ofImp hR).toPairCover adm₁)).trans_eq (by simp)
  have hA₀ : {x : BitString n | f (fun i => !x i) = false} ⊆
      (fun x i => !x i) '' {y | f y = false} :=
    fun x hx => ⟨fun i => !x i, hx, funext fun i => Bool.not_not _⟩
  have hB₀ : ({x : BitString n | f (fun i => !x i) = false}ᶜ : Set (BitString n)) ⊆
      (fun x i => !x i) '' {x | f x = true} :=
    fun y hy => ⟨fun i => !y i, Bool.eq_true_of_not_eq_false hy, funext fun i => Bool.not_not _⟩
  have h0 : pairCoverComplexity {x : BitString n | f (fun i => !x i) = false}
      (fun i => {x : BitString n | x i = true}) adm₀ ≤ t.leftSplitCount :=
    (pairCoverComplexity_le (((t.dualExceedsAt hA₀ hB₀).ofImp hR).toPairCover adm₀)).trans_eq
      (by simp [(t.measures_dualExceedsAt hA₀ hB₀).2.2.2])
  exact (add_le_add (add_le_add h1 h0) le_rfl).trans_eq <| by
    exact_mod_cast
      Nat.add_comm t.rightSplitCount t.leftSplitCount ▸ t.splitCount_add_one_eq_leafCount

/-- **Two-sided monotone fusion bound on constant-free monotone formulas:** every constant-free
monotone formula `F` computing `f` has at least `ρ_mon(f) + ρ_mon(f*) + 1` leaves. -/
theorem pairCoverComplexity_add_monotoneDual_add_one_le_monotoneLeafSize {n : ℕ} [NeZero n]
    {f : BooleanFunction n} {F : Formula Monotone.signature n}
    (hF : F.Computes Monotone.interpretation f) (hnn : F.NoNullary)
    (adm₁ : Semifilter ↥({x : BitString n | f x = true}ᶜ) → Prop := fun _ => True)
    (adm₀ : Semifilter ↥({x : BitString n | f (fun i => !x i) = false}ᶜ) → Prop :=
      fun _ => True) :
    pairCoverComplexity {x : BitString n | f x = true}
        (fun i => {x : BitString n | x i = true}) adm₁ +
      pairCoverComplexity {x : BitString n | f (fun i => !x i) = false}
        (fun i => {x : BitString n | x i = true}) adm₀ + 1 ≤
      (F.leafSize : ℕ∞) := by
  have hp : F.monotoneKWProtocol.Solves Communication.ExceedsAt
      {x | f x = true} {y | f y = false} :=
    fun x hx y hy => F.exceedsAt_run_monotoneKWProtocol ((hF x).trans hx) ((hF y).trans hy)
  refine (pairCoverComplexity_add_monotoneDual_add_one_le_relFusionLeafSize f adm₁ adm₀).trans ?_
  rw [relFusionLeafSize_eq_minLeafCount]
  exact (Communication.Protocol.minLeafCount_le_leafCount hp).trans_eq
    (by rw [Formula.leafCount_monotoneKWProtocol_eq_of_noNullary hnn])

end TreeToPairCover

/-! ### Barrier B1: One-sided OR-collapse vs. exact tree-like depth and leaf size -/

section OrBarrier

/-- **One-sided OR-collapse barrier:** flat semifilter `pairCoverComplexity` of `OR_n` is `0` for
every `n` and every admissibility predicate, because no `SemifilterWitness` exists. -/
theorem pairCoverComplexity_or_eq_zero {n : ℕ}
    (admissible : Semifilter ↥({x : BitString n | ∃ i, x i = true}ᶜ) → Prop := fun _ => True) :
    pairCoverComplexity {x : BitString n | ∃ i, x i = true}
      (fun i => {x : BitString n | x i = true}) admissible = 0 := by
  refine le_antisymm (pairCoverComplexity_le ⟨[], fun w _ => ?_⟩) zero_le
  obtain ⟨i, hi⟩ := w.point.property
  refine w.filter.not_apply_empty ?_
  convert w.above i hi
  ext y
  simp only [Set.mem_empty_iff_false, Set.mem_preimage, Set.mem_ofPred_eq, false_iff]
  exact fun hyi => y.property ⟨i, hyi⟩

/-- Balanced `leftSplit`-only fusion tree on `[lo, lo + len)` with exact structural measures. -/
private theorem exists_balancedOrTree {n : ℕ} :
    ∀ (len lo : ℕ), 1 ≤ len → lo + len ≤ n →
      ∃ t : RelFusionTree Communication.ExceedsAt
          {x : BitString n | ∃ i : Fin n, lo ≤ i.val ∧ i.val < lo + len ∧ x i = true}
          {y : BitString n | ∀ i : Fin n, y i = false},
        t.leafCount = len ∧ t.depth = Nat.clog 2 len ∧ t.rightSplitCount = 0 := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro lo hpos hhi
    match len with
    | 0 => omega
    | 1 =>
      refine ⟨.leaf ⟨lo, by omega⟩ ?_, ?_, ?_, ?_⟩
      · rintro x ⟨i, hlo, hlt, hxi⟩ y hy
        exact ⟨(Fin.ext (show i.val = lo by omega) : i = ⟨lo, by omega⟩) ▸ hxi, hy _⟩
      · rfl
      · simp
      · rfl
    | len + 2 =>
      set m := len + 2
      let m₀ := m / 2
      let m₁ := m - m₀
      obtain ⟨t₀, hl₀, hd₀, hrs₀⟩ := ih m₀ (by omega) lo (by omega) (by omega)
      obtain ⟨t₁, hl₁, hd₁, hrs₁⟩ := ih m₁ (by omega) (lo + m₀) (by omega) (by omega)
      have hcov : {x : BitString n | ∃ i : Fin n, lo ≤ i.val ∧ i.val < lo + m ∧ x i = true} ⊆
          {x : BitString n | ∃ i : Fin n, lo ≤ i.val ∧ i.val < lo + m₀ ∧ x i = true} ∪
          {x : BitString n |
            ∃ i : Fin n, lo + m₀ ≤ i.val ∧ i.val < lo + m₀ + m₁ ∧ x i = true} :=
        fun x ⟨i, hlo, hlt, hxi⟩ =>
          if hmid : i.val < lo + m₀ then Or.inl ⟨i, hlo, hmid, hxi⟩
          else Or.inr ⟨i, by omega, by omega, hxi⟩
      refine ⟨.leftSplit hcov t₀ t₁, ?_, ?_, by simp [hrs₀, hrs₁]⟩
      · simp only [RelFusionTree.leafCount_leftSplit, hl₀, hl₁]
        omega
      · rw [RelFusionTree.depth_leftSplit, hd₀, hd₁,
          Nat.max_eq_right (Nat.clog_mono_right 2 (by omega)),
          Nat.clog_of_two_le Nat.one_lt_two (by omega : 2 ≤ m), show (m + 2 - 1) / 2 = m₁ by omega]

/-- Unit vector `e_i` with a single `true` at coordinate `i`. -/
private def unitVec {n : ℕ} (i : Fin n) : BitString n := fun j => decide (j = i)

/-- Any `ExceedsAt` tree with `0^n ∈ B` has at least `|S|` leaves when `{e_i | i ∈ S} ⊆ A`. -/
private theorem card_le_leafCount_of_unitVec {n : ℕ} {A B : Set (BitString n)}
    (t : RelFusionTree Communication.ExceedsAt A B) (hy0 : (fun _ => false) ∈ B)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, unitVec i ∈ A) : S.card ≤ t.leafCount := by
  classical
  induction t generalizing S with
  | leaf k h =>
    refine Finset.card_le_one.mpr fun i hi j hj =>
      ((by simpa [unitVec] using (h _ (hS i hi) _ hy0).1 : k = i).symm.trans
        (by simpa [unitVec] using (h _ (hS j hj) _ hy0).1))
  | @leftSplit A' A₀ A₁ B' hcov _ _ ih₀ ih₁ =>
    let S₀ := S.filter fun i => unitVec i ∈ A₀
    let S₁ := S.filter fun i => unitVec i ∈ A₁
    have hsub : S ⊆ S₀ ∪ S₁ := fun i hi =>
      (hcov (hS i hi)).elim (fun h0 => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h0⟩))
        fun h1 => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le S₀ S₁)).trans
      (Nat.add_le_add (ih₀ hy0 S₀ fun i hi => (Finset.mem_filter.mp hi).2)
        (ih₁ hy0 S₁ fun i hi => (Finset.mem_filter.mp hi).2))
  | rightSplit hcov _ _ ih₀ ih₁ =>
    exact (hcov hy0).elim (fun hy₀ => (ih₀ hy₀ S hS).trans (Nat.le_add_right _ _))
      fun hy₁ => (ih₁ hy₁ S hS).trans (Nat.le_add_left _ _)

/-- Balanced `leftSplit`-only fusion tree for `OR_n` with exact structural measures. -/
private theorem exists_balancedOrTree_full {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : RelFusionTree Communication.ExceedsAt
        {x : BitString n | ∃ i, x i = true} {y : BitString n | ∀ i, y i = false},
      t.leafCount = n ∧ t.depth = Nat.clog 2 n ∧
        t.leftSplitCount = n - 1 ∧ t.rightSplitCount = 0 := by
  obtain ⟨t0, hl, hd, hrs⟩ := exists_balancedOrTree (n := n) n 0 hn (by omega)
  have hsub : {x : BitString n | ∃ i, x i = true} ⊆
      {x : BitString n | ∃ i : Fin n, 0 ≤ i.val ∧ i.val < 0 + n ∧ x i = true} :=
    fun x ⟨i, hi⟩ => ⟨i, Nat.zero_le _, by simp, hi⟩
  have hsum := t0.splitCount_add_one_eq_leafCount
  refine ⟨t0.mono hsub Set.Subset.rfl, by simp [hl], by simp [hd], ?_, by simp [hrs]⟩
  simp only [RelFusionTree.leftSplitCount_mono]
  omega

/-- Lower-bound `Nat.clog 2 n` on fusion tree depth from leaf-size lower bound `n`. -/
private theorem clog_le_relFusionDepth_of_le_leafSize {X Y Z : Type*}
    {R : X → Y → Z → Prop} {A : Set X} {B : Set Y} {n : ℕ}
    (hle : (n : ℕ∞) ≤ relFusionLeafSize R A B) :
    (Nat.clog 2 n : ℕ∞) ≤ relFusionDepth R A B :=
  le_relFusionDepth_iff.mpr fun t => by
    have hleaf : n ≤ t.leafCount := Nat.cast_le.mp (hle.trans (relFusionLeafSize_le t))
    exact_mod_cast (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
      (hleaf.trans t.leafCount_le_two_pow_depth)

/-- Exact tree-like fusion leaf size of `OR_n` is `n` (for `n ≥ 1`), contrasting with
`pairCoverComplexity_or_eq_zero`. -/
theorem relFusionLeafSize_or_eq {n : ℕ} (hn : 1 ≤ n) :
    relFusionLeafSize Communication.ExceedsAt
      {x : BitString n | ∃ i, x i = true} {y : BitString n | ∀ i, y i = false} = (n : ℕ∞) := by
  refine le_antisymm ?_ (le_relFusionLeafSize_iff.mpr fun t => ?_)
  · obtain ⟨t, hl, -, -, -⟩ := exists_balancedOrTree_full hn
    exact (relFusionLeafSize_le t).trans_eq (by exact_mod_cast hl)
  · have hcard := card_le_leafCount_of_unitVec t (fun _ => rfl) Finset.univ
      fun i _ => ⟨i, by simp [unitVec]⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using (Nat.cast_le (α := ℕ∞).mpr hcard)

/-- Exact tree-like fusion depth of `OR_n` is `Nat.clog 2 n` (for `n ≥ 1`). -/
theorem relFusionDepth_or_eq_clog {n : ℕ} (hn : 1 ≤ n) :
    relFusionDepth Communication.ExceedsAt
      {x : BitString n | ∃ i, x i = true} {y : BitString n | ∀ i, y i = false} =
      (Nat.clog 2 n : ℕ∞) := by
  refine le_antisymm ?_ (clog_le_relFusionDepth_of_le_leafSize (relFusionLeafSize_or_eq hn).ge)
  obtain ⟨t, -, hd, -, -⟩ := exists_balancedOrTree_full hn
  exact (relFusionDepth_le t).trans_eq (by exact_mod_cast hd)

/-- Balanced `rightSplit`-only fusion tree for `AND_n` with exact measures. -/
private theorem exists_balancedAndTree {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : RelFusionTree Communication.ExceedsAt
        {x : BitString n | ∀ i, x i = true} {y : BitString n | ∃ i, y i = false},
      t.leafCount = n ∧ t.depth = Nat.clog 2 n ∧ t.rightSplitCount = n - 1 := by
  obtain ⟨tOr, hl, hd, hls, -⟩ := exists_balancedOrTree_full hn
  have hA : {x : BitString n | ∀ i, x i = true} ⊆
      (fun x i => !x i) '' {y : BitString n | ∀ i, y i = false} :=
    fun x hx => ⟨fun i => !x i, fun i => by simp [hx i], funext fun i => Bool.not_not _⟩
  have hB : {y : BitString n | ∃ i, y i = false} ⊆
      (fun x i => !x i) '' {x : BitString n | ∃ i, x i = true} :=
    fun y ⟨i, hy⟩ => ⟨fun j => !y j, ⟨i, by simp [hy]⟩, funext fun j => Bool.not_not _⟩
  have hm := tOr.measures_dualExceedsAt hA hB
  exact ⟨tOr.dualExceedsAt hA hB, hm.2.1.trans hl, hm.1.trans hd, hm.2.2.2.trans hls⟩

/-- Exact tree-like fusion leaf size of `AND_n` is `n` (for `n ≥ 1`). -/
theorem relFusionLeafSize_and_eq {n : ℕ} (hn : 1 ≤ n) :
    relFusionLeafSize Communication.ExceedsAt
      {x : BitString n | ∀ i, x i = true} {y : BitString n | ∃ i, y i = false} = (n : ℕ∞) := by
  refine le_antisymm ?_ (le_relFusionLeafSize_iff.mpr fun t => ?_)
  · obtain ⟨t, hl, -, -⟩ := exists_balancedAndTree hn
    exact (relFusionLeafSize_le t).trans_eq (by exact_mod_cast hl)
  · have hA : {x : BitString n | ∃ i, x i = true} ⊆
        (fun x i => !x i) '' {y : BitString n | ∃ i, y i = false} :=
      fun x ⟨i, hx⟩ => ⟨fun j => !x j, ⟨i, by simp [hx]⟩, funext fun j => Bool.not_not _⟩
    have hB : {y : BitString n | ∀ i, y i = false} ⊆
        (fun x i => !x i) '' {x : BitString n | ∀ i, x i = true} :=
      fun y hy => ⟨fun i => !y i, fun i => by simp [hy i], funext fun j => Bool.not_not _⟩
    simpa only [relFusionLeafSize_or_eq hn, (t.measures_dualExceedsAt hA hB).2.1] using
      relFusionLeafSize_le (t.dualExceedsAt hA hB)

/-- Exact tree-like fusion depth of `AND_n` is `Nat.clog 2 n` (for `n ≥ 1`). -/
theorem relFusionDepth_and_eq_clog {n : ℕ} (hn : 1 ≤ n) :
    relFusionDepth Communication.ExceedsAt
      {x : BitString n | ∀ i, x i = true} {y : BitString n | ∃ i, y i = false} =
      (Nat.clog 2 n : ℕ∞) := by
  refine le_antisymm ?_ (clog_le_relFusionDepth_of_le_leafSize (relFusionLeafSize_and_eq hn).ge)
  obtain ⟨t, -, hd, -⟩ := exists_balancedAndTree hn
  exact (relFusionDepth_le t).trans_eq (by exact_mod_cast hd)

end OrBarrier

/-! ### Barrier B2: Universal linear grill collapse and exponential `AND_n` gap -/

section GrillBarrier

/-- A semifilter is a *grill* (prime / union-splitting semifilter) when accepting a union
implies accepting at least one component. -/
@[expose] def Semifilter.IsGrill {U : Type u} (F : Semifilter U) : Prop :=
  ∀ s t : Set U, F (s ∪ t) → F s ∨ F t

/-- Every grill is a semi-ultrafilter (`Semifilter.IsUltra`). -/
theorem Semifilter.IsGrill.isUltra {U : Type u} {F : Semifilter U} (h : F.IsGrill) : F.IsUltra :=
  fun s => h s sᶜ (by rw [Set.union_compl_self]; exact F.apply_univ)

/-- On a finite carrier, a grill accepts a finite set iff it accepts one of its singletons. -/
private theorem Semifilter.apply_finset_iff_of_isGrill {U : Type u}
    {F : Semifilter U} (h : F.IsGrill) (S : Finset U) :
    F (S : Set U) ↔ ∃ u ∈ S, F {u} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [F.not_apply_empty]
  | @insert a S _ ih =>
    simp only [Finset.coe_insert, Set.insert_eq, Finset.mem_insert, exists_eq_or_imp, ← ih]
    exact ⟨h {a} _, fun h' => h'.elim (F.monotone Set.subset_union_left)
      (F.monotone Set.subset_union_right)⟩

/-- **Finite grill representation theorem:** every grill on a finite carrier `U` is completely
determined by its nonempty support `Y = {u | F {u}}`, via `F s ↔ (s ∩ Y).Nonempty`. -/
theorem Semifilter.exists_nonempty_support_of_isGrill {U : Type u} [Finite U]
    {F : Semifilter U} (h : F.IsGrill) :
    ∃ Y : Set U, Y.Nonempty ∧ ∀ s : Set U, F s ↔ (s ∩ Y).Nonempty := by
  classical
  have : Fintype U := Fintype.ofFinite U
  refine ⟨{u | F {u}}, ?_, fun s => ?_⟩
  · obtain ⟨u, _, hFu⟩ := (Semifilter.apply_finset_iff_of_isGrill h Finset.univ).mp
      (by simp [F.apply_univ])
    exact ⟨u, hFu⟩
  · simpa [Set.Nonempty] using Semifilter.apply_finset_iff_of_isGrill h s.toFinset

/-- On the support `Y` of a finite grill `F`, any Boolean predicate whose `(b, !b)` partition
fibers cannot both be accepted by `F` is constant on `Y`. -/
private theorem Semifilter.IsGrill.eq_on_support_of_preserves_partition {U : Type*}
    {F : Semifilter U} {Y : Set U} (hY : ∀ s : Set U, F s ↔ (s ∩ Y).Nonempty)
    (p : U → Bool) (b : Bool)
    (hpres : F {u | p u = b} → F {u | p u = !b} → F ({u | p u = b} ∩ {u | p u = !b}))
    {y₁ y₂ : U} (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) : p y₁ = p y₂ := by
  by_contra hne
  have hmem (c : Bool) : F {u | p u = c} := (hY _).mpr <|
    if hc : p y₁ = c then ⟨y₁, hc, hy₁⟩
    else ⟨y₂, by cases p y₁ <;> cases p y₂ <;> cases c <;> simp_all, hy₂⟩
  refine F.not_apply_empty ?_
  convert hpres (hmem b) (hmem !b)
  ext u
  cases b <;> simp

/-- **General universal linear grill ceiling:** for any target set and separating source family on
`BitString n`, restricting `PairCover` witnesses to grills collapses `pairCoverComplexity` to at
most `n`. -/
theorem pairCoverComplexity_isGrill_le_of_sep {n k : ℕ} {target : Set (BitString n)}
    {input : Fin k → Set (BitString n)}
    (hsep : ∀ x ∈ target, ∀ y ∉ target, ∃ i : Fin k, x ∈ input i ∧ y ∉ input i) :
    pairCoverComplexity target input Semifilter.IsGrill ≤ (n : ℕ∞) := by
  let c : PairCover target input Semifilter.IsGrill :=
    { pairs := List.ofFn fun i : Fin n =>
        ({y : ↥(targetᶜ) | y.val i = true}, {y : ↥(targetᶜ) | y.val i = false})
      isCover := fun w hp => by
        obtain ⟨Y, ⟨y₁, hy₁⟩, hY⟩ :=
          Semifilter.exists_nonempty_support_of_isGrill w.admissible_filter
        obtain ⟨j, hxj, hyj⟩ := hsep w.point.val w.point.property y₁.val y₁.property
        obtain ⟨y₂, hy₂in, hy₂Y⟩ := (hY _).mp (w.above j hxj)
        have heq : y₂ = y₁ := Subtype.ext (funext fun i =>
          Semifilter.IsGrill.eq_on_support_of_preserves_partition hY (fun y => y.val i) true
            (hp _ (List.mem_ofFn.mpr ⟨i, rfl⟩)) hy₂Y hy₁)
        exact hyj (heq ▸ hy₂in) }
  exact (pairCoverComplexity_le c).trans_eq (by simp [c])

/-- **Universal linear grill collapse barrier (De Morgan literals):** for every Boolean function
`f : BooleanFunction n`, grill pair-cover complexity from literals is at most `n`. -/
theorem pairCoverComplexity_isGrill_le_literals {n : ℕ} (f : BooleanFunction n) :
    pairCoverComplexity {x | f x = true}
      (fun i => {x | Boolean.AltFormula.literals x i = true}) Semifilter.IsGrill ≤ (n : ℕ∞) := by
  refine pairCoverComplexity_isGrill_le_of_sep fun x hx y hy => ?_
  obtain ⟨j, hj⟩ := Classical.not_forall.mp fun hall => hy ((funext hall : x = y) ▸ hx)
  cases hxj : x j <;> cases hyj : y j <;> try exact (hj (hxj.trans hyj.symm)).elim
  · exact ⟨Fin.natAdd n j,
      by simp only [Set.mem_ofPred_eq, Boolean.AltFormula.literals, Fin.append_right, hxj,
        Bool.not_false],
      by simp only [Set.mem_ofPred_eq, Boolean.AltFormula.literals, Fin.append_right, hyj,
        Bool.not_true, Bool.false_eq_true, not_false_eq_true]⟩
  · exact ⟨Fin.castAdd n j,
      by simp only [Set.mem_ofPred_eq, Boolean.AltFormula.literals, Fin.append_left, hxj],
      by simp only [Set.mem_ofPred_eq, Boolean.AltFormula.literals, Fin.append_left, hyj,
        Bool.false_eq_true, not_false_eq_true]⟩

/-- **Universal linear grill collapse barrier (monotone basis):** for every monotone Boolean
function `f : BooleanFunction n`, monotone grill pair-cover complexity is at most `n`. -/
theorem pairCoverComplexity_isGrill_le_monotone {n : ℕ} {f : BooleanFunction n} (hf : Monotone f) :
    pairCoverComplexity {x | f x = true} (fun i => {x | x i = true}) Semifilter.IsGrill ≤
      (n : ℕ∞) := by
  refine pairCoverComplexity_isGrill_le_of_sep fun x hx y hy => ?_
  obtain ⟨i, hi⟩ := Classical.not_forall.mp fun hall =>
    hy (Bool.eq_true_of_true_le (hx ▸ hf hall))
  refine ⟨i, ?_, ?_⟩
  all_goals cases hxi : x i <;> cases hyi : y i <;> simp_all

/-- **Exact unrestricted pair-cover complexity of `AND_n`:** for every `n`,
`pairCoverComplexity (AND_n) = n - 1` (proved from below via a connected-component
`SemifilterWitness` cut invariant and from above via `exists_balancedAndTree` + `toPairCover`). -/
theorem pairCoverComplexity_and_eq {n : ℕ} :
    pairCoverComplexity {x : BitString n | ∀ i, x i = true}
      (fun i => {x : BitString n | x i = true}) = ((n - 1 : ℕ) : ℕ∞) := by
  classical
  let target : Set (BitString n) := {x : BitString n | ∀ i, x i = true}
  let input : Fin n → Set (BitString n) := fun i => {x : BitString n | x i = true}
  refine le_antisymm ?_ (le_pairCoverComplexity_iff.mpr fun c => ?_)
  · rcases eq_or_ne n 0 with rfl | hn
    · exact (pairCoverComplexity_le (⟨[], fun w _ => w.filter.not_apply_empty
        ((Set.univ_eq_empty_iff.mpr ⟨fun y : ↥(targetᶜ) => y.property fun i => i.elim0⟩) ▸
          w.filter.apply_univ)⟩ : PairCover target input)).trans_eq (by simp)
    · obtain ⟨t0, -, -, hrs⟩ := exists_balancedAndTree (Nat.pos_of_ne_zero hn)
      exact (pairCoverComplexity_le (((t0.mono Set.Subset.rfl
        (show targetᶜ ⊆ {y : BitString n | ∃ i, y i = false} from fun y hy =>
          let ⟨i, hi⟩ := Classical.not_forall.mp hy; ⟨i, Bool.eq_false_iff.mpr hi⟩)).ofImp
        (show ∀ x y (i : Fin n), Communication.ExceedsAt x y i → x ∈ input i ∧ y ∉ input i from
          fun _ _ _ ⟨hx, hy⟩ => ⟨hx, by simp [input, hy]⟩)).toPairCover)).trans_eq (by simp [hrs])
  · norm_cast
    by_contra hlt
    let flipAt (i : Fin n) : ↥(targetᶜ) :=
      ⟨fun j => decide (j ≠ i), fun hall => by simpa using hall i⟩
    let M (S : Set ↥(targetᶜ)) : Set (Fin n) := {i : Fin n | flipAt i ∉ S}
    have ⟨f, hfE, hcard⟩ : ∃ f : Fin n → Fin n,
        (∀ p ∈ c.pairs, (M p.1).Nonempty → (M p.2).Nonempty → ∃ a ∈ M p.1, ∃ b ∈ M p.2, f a = f b) ∧
          n ≤ (Finset.univ.image f).card + c.pairs.length := by
      induction c.pairs with
      | nil => exact ⟨id, by simp, by simp⟩
      | cons p L ih =>
        obtain ⟨f, hfL, hcard⟩ := ih
        by_cases h : (M p.1).Nonempty ∧ (M p.2).Nonempty
        · let f' x := if f x = f h.1.some then f h.2.some else f x
          exact ⟨f', fun q hq h1 h2 => (List.mem_cons.mp hq).elim
            (fun hqp => hqp ▸ ⟨h.1.some, h.1.some_mem, h.2.some, h.2.some_mem, by simp [f']⟩)
            (fun hqL =>
              let ⟨a, ha, b, hb, hab⟩ := hfL q hqL h1 h2; ⟨a, ha, b, hb, by simp [f', hab]⟩),
            hcard.trans (Nat.add_right_comm _ 1 L.length ▸ Nat.add_le_add_right
              ((Finset.card_le_card (Finset.image_subset_iff.mpr fun x _ =>
                if hx : f x = f h.1.some then Finset.mem_insert.mpr (Or.inl hx)
                else Finset.mem_insert_of_mem (Finset.mem_image.mpr
                  ⟨x, Finset.mem_univ _, by simp [f', hx]⟩))).trans (Finset.card_insert_le _ _))
              L.length)⟩
        · exact ⟨f, fun q hq h1 h2 => (List.mem_cons.mp hq).elim
            (fun hqp => (h ⟨hqp ▸ h1, hqp ▸ h2⟩).elim) (fun hqL => hfL q hqL h1 h2),
            Nat.le_succ_of_le hcard⟩
    obtain ⟨_, hi_img, _, hj_img, hne_ij⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.image f).card)
    rcases Finset.mem_image.mp hi_img, Finset.mem_image.mp hj_img with ⟨⟨i₀, -, rfl⟩, ⟨j₀, -, rfl⟩⟩
    let A (r : Fin n) : Bool := decide (f r = f i₀)
    let w : SemifilterWitness target input (fun _ => True) :=
      ⟨⟨fun _ => true, fun _ => rfl⟩,
        { toFun S := ∃ b : Bool, ∀ r, A r = b → flipAt r ∈ S
          monotone' _ _ hST := fun ⟨b, h⟩ => ⟨b, fun r hr => hST (h r hr)⟩
          map_bot' := eq_false fun
            | ⟨false, h⟩ => h j₀ (decide_eq_false (Ne.symm hne_ij))
            | ⟨true, h⟩ => h i₀ (decide_eq_true rfl)
          map_top' := eq_true ⟨true, fun _ _ => trivial⟩ },
        trivial, fun k _ => ⟨!A k, fun r hr => by
          simpa [input, flipAt] using fun (h : k = r) => (Bool.not_eq_self (A r)).mp (h ▸ hr).symm⟩⟩
    exact c.isCover w fun p hp ⟨b₁, h₁⟩ ⟨b₂, h₂⟩ =>
      if hbeq : b₁ = b₂ then ⟨b₁, fun r hr => ⟨h₁ r hr, h₂ r (hbeq ▸ hr)⟩⟩
      else by_contra fun hnot => by
        obtain ⟨a, ha, b, hb, hfab⟩ := hfE p hp
          (by_contra fun hem => hnot ⟨b₂, fun r hr => ⟨by_contra fun h => hem ⟨r, h⟩, h₂ r hr⟩⟩)
          (by_contra fun hem => hnot ⟨b₁, fun r hr => ⟨h₁ r hr, by_contra fun h => hem ⟨r, h⟩⟩⟩)
        have hAeq : A a = A b := by simp [A, hfab]
        cases b₁ <;> cases b₂ <;> cases hAa : A a <;> simp_all [M]

/-- **Exponential grill collapse on `AND_n`:** whereas unrestricted `pairCoverComplexity (AND_n)`
equals `n - 1`, restricting to grills reduces it to at most `Nat.clog 2 n`. -/
theorem pairCoverComplexity_and_isGrill_le_clog {n : ℕ} :
    pairCoverComplexity {x : BitString n | ∀ i, x i = true}
      (fun i => {x : BitString n | x i = true}) Semifilter.IsGrill ≤ (Nat.clog 2 n : ℕ∞) := by
  classical
  let target : Set (BitString n) := {x : BitString n | ∀ i, x i = true}
  choose zeroIdx hzeroIdx using (show ∀ y : ↥(targetᶜ), ∃ i : Fin n, y.val i = false from
    fun y => let ⟨i, hi⟩ := Classical.not_forall.mp y.property; ⟨i, Bool.eq_false_iff.mpr hi⟩)
  refine (pairCoverComplexity_le (⟨List.ofFn fun b : Fin (Nat.clog 2 n) =>
      ({y : ↥(targetᶜ) | (zeroIdx y).val.testBit b.val = false},
       {y : ↥(targetᶜ) | (zeroIdx y).val.testBit b.val = true}), fun w hp => ?_⟩ :
    PairCover target (fun i => {x : BitString n | x i = true}) Semifilter.IsGrill)).trans_eq
    (by simp)
  obtain ⟨Y, ⟨y₀, hy₀⟩, hY⟩ := Semifilter.exists_nonempty_support_of_isGrill w.admissible_filter
  obtain ⟨y, hy_in, hy_Y⟩ := (hY _).mp (w.above (zeroIdx y₀) (w.point.property _))
  have hconst : zeroIdx y = zeroIdx y₀ := Fin.ext <| Nat.eq_of_testBit_eq fun b => by
    by_cases hb : b < Nat.clog 2 n
    · exact Semifilter.IsGrill.eq_on_support_of_preserves_partition hY
        (fun z => (zeroIdx z).val.testBit b) false
        (hp _ (List.mem_ofFn.mpr ⟨⟨b, hb⟩, rfl⟩)) hy_Y hy₀
    · have hlt (z : ↥(targetᶜ)) : (zeroIdx z).val < 2 ^ b :=
        (zeroIdx z).isLt.trans_le ((Nat.le_pow_clog Nat.one_lt_two n).trans
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)))
      rw [Nat.testBit_lt_two_pow (hlt y), Nat.testBit_lt_two_pow (hlt y₀)]
  exact Bool.noConfusion (hy_in.symm.trans (hconst ▸ hzeroIdx y))

end GrillBarrier

end Cslib.Circuits.Fusion
