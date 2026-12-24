/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset

/-!
# Client tests for `CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset`

Exercises the uncolored spine-anchored multipede algebra, `STS(9)` (`AG(2, 3)`) 89-vertex rigid
obstruction bundle, `IsTwinAffineResolved` classification, and concrete `twinAffineGIDecide`
execution on positive, negative, and completeness-boundary instances (explicitly verifying
nontrivial `1`-WL twin pairs, affine parity gadgets, and nonzero XOR coset rows).
-/

public section

namespace CslibFrontierTests.Algorithms.GraphIsomorphism.TwinAffineCoset

open Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset
open Cslib.Complexity

/-! ## Concrete `twinAffineGIDecide` positive, negative, and boundary tests -/

/-- `7`-vertex twin-affine gadget graph with twist bit `twist ∈ {false, true}`:
* anchor `0` attached to twin clique `{1, 2}`;
* two non-adjacent `K₂` twin pairs `{1, 2}` (degree `3`) and `{3, 4}` (degree `2`);
* an independent `2`-element `𝔽₂`-affine parity gadget `{5, 6}` selecting even (`twist = false`) or
  odd (`twist = true`) parity across `{1, 2} × {3, 4}`. -/
def miniTwinGraph (twist : Bool) : Graph where
  vertices := [0, 1, 2, 3, 4, 5, 6]
  edges :=
    [(0, 1), (0, 2), (1, 2), (3, 4)] ++
    if twist then
      [(5, 2), (5, 3), (6, 1), (6, 4)]
    else
      [(5, 1), (5, 3), (6, 2), (6, 4)]

/-- Scrambled relabeling of `miniTwinGraph true` under `v ↦ 10 + v` listed in reverse vertex order,
isomorphic to `miniTwinGraph false` via the hidden twin flip `1 ↔ 2` coupled with a nontrivial
`𝔽₂`-affine shift inside the parity gadget `{5, 6}`. -/
def miniTwinGraphFlippedRelabeled : Graph where
  vertices := [16, 15, 14, 13, 12, 11, 10]
  edges :=
    [(10, 11), (10, 12), (11, 12), (13, 14),
     (15, 12), (15, 13), (16, 11), (16, 14)]

/-- Concrete positive twin-affine Graph Isomorphism test instance. -/
def miniTwinInstance : GraphIsomorphismInstance :=
  ⟨miniTwinGraph false, miniTwinGraphFlippedRelabeled⟩

-- Verify that `miniTwinInstance` genuinely triggers 2 `K₂` twin pairs, 1 non-twin affine gadget
-- class of size 2, and 2 nonzero XOR coset equations with a nonzero right-hand side.
example : (twinColors miniTwinInstance.first 7 (jointWL1Final miniTwinInstance).colorsG).length =
    2 := by decide

example :
    let st := jointWL1Final miniTwinInstance
    let gCols := gadgetColors miniTwinInstance.first 7 st.colorsG
    gCols.length = 1 ∧ (classVerts 7 st.colorsG (gCols.headD 0)).length = 2 := by decide

example :
    let sys := twinAffineSystem miniTwinInstance
    sys.rows.length = 2 ∧
      sys.rows.all (fun r => r.coeffs.any id) = true ∧
      sys.rows.any (fun r => r.rhs) = true := by decide

/-- `twinAffineGIDecide` accepts `miniTwinInstance` after solving its `𝔽₂` coset system, matching
affine gadget vertices via `CH.find?`, and verifying isomorphism under scrambled vertex labels. -/
theorem twinAffineGIDecide_miniTwinInstance :
    twinAffineGIDecide miniTwinInstance = true := by decide +kernel

example : miniTwinInstance ∈ GraphIsomorphism :=
  twinAffineGIDecide_sound twinAffineGIDecide_miniTwinInstance

-- The isolated twin pair admits both orientations; short assignments zero-pad and decode to
-- distinct verified permutations, while a non-solution on `miniTwinInstance` is rejected.
example :
    let g : Graph := ⟨[0, 1], [(0, 1)]⟩
    let x : GraphIsomorphismInstance := ⟨g, g⟩
    (twinAffineSystem x).rows = [] ∧ (twinAffineSystem x).width = 4 ∧
      twinAffineCandidatePerm x [] = [0, 1] ∧ twinAffineCandidatePerm x [true] = [1, 0] ∧
      verifyPermIdx g g (twinAffineCandidatePerm x []) = true ∧
      verifyPermIdx g g (twinAffineCandidatePerm x [true]) = true ∧
      verifyPermIdx miniTwinInstance.first miniTwinInstance.second
        (twinAffineCandidatePerm miniTwinInstance []) = false := by decide

/-- `8`-cycle graph `C_8` used for negative and completeness-boundary checks. -/
def cycle8Graph : Graph where
  vertices := [0, 1, 2, 3, 4, 5, 6, 7]
  edges := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0)]

/-- Disjoint union `C_4 ⊔ C_4` of two `4`-cycles. -/
def twoC4Graph : Graph where
  vertices := [0, 1, 2, 3, 4, 5, 6, 7]
  edges := [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4)]

example : twinAffineGIDecide ⟨cycle8Graph, twoC4Graph⟩ = false := by decide

-- Completeness-boundary check outside `TwinAffineResolvedGI`: reflexive `C_8` forms a single
-- 8-vertex 2-regular 1-WL class (neither a `K₂` twin nor an independent gadget), so
-- `twinAffineGIDecide` soundly returns `false`.
example : twinAffineGIDecide ⟨cycle8Graph, cycle8Graph⟩ = false := by decide

-- Unequal-order and dangling-edge regression checks: `jointWL1Final` preserves each graph's own
-- vertex count without label-0 cloning, dangling-edge leakage, or truncation, and
-- `twinAffineSystem` / `twinAffineCandidatePerm` / `twinAffineGIDecide` stay clean.
example :
    let p3 : Graph := ⟨[0, 1, 2], [(0, 1), (0, 2)]⟩
    let k2 : Graph := ⟨[0, 1], [(0, 1)]⟩
    let x : GraphIsomorphismInstance := ⟨p3, k2⟩
    let st := jointWL1Final x
    st.colorsG.length = 3 ∧ st.colorsH.length = 2 ∧
      (twinAffineSystem x).rows = [] ∧ twinAffineCandidatePerm x [] = [] ∧
      twinAffineGIDecide x = false := by decide

example :
    let k2 : Graph := ⟨[0, 1], [(0, 1)]⟩
    let danglingK1 : Graph := ⟨[1], [(0, 1)]⟩
    let x : GraphIsomorphismInstance := ⟨k2, danglingK1⟩
    let st := jointWL1Final x
    st.colorsG.length = 2 ∧ st.colorsH.length = 1 ∧
      st.colorsH.all (fun c => !st.colorsG.contains c) = true ∧
      twinAffineGIDecide x = false := by decide

example :
    let twoK1 : Graph := ⟨[0, 1], []⟩
    let p3 : Graph := ⟨[0, 1, 2], [(0, 2), (1, 2)]⟩
    let x : GraphIsomorphismInstance := ⟨twoK1, p3⟩
    let st := jointWL1Final x
    st.colorsG.length = 2 ∧ st.colorsH.length = 3 ∧
      st.colorsH.all (fun c => !st.colorsG.contains c) = true ∧
      twinAffineGIDecide x = false := by decide

/-! ## Closed 89-vertex rigid `STS(9)` (`AG(2, 3)`) multipede witnesses -/

/-- Canonical `Fin 89` enumeration of the vertices of the `STS(9)` multipede at twist `b`. -/
noncomputable def sts9Enum (b : Fin 12 → ZMod 2) :
    Fin 89 ≃ MultipedeVertex 12 9 sts9Matrix b :=
  (Fintype.equivFinOfCardEq
    (card_multipedeVertex_of_isThreeUniform sts9Matrix isLinearThreeUniform_sts9Matrix.1 b)).symm

-- `sts9Matrix` multipedes are twin-affine resolved for every twist `b`.
example (b : Fin 12 → ZMod 2) : IsTwinAffineResolved (multipedeGraph sts9Matrix b) :=
  isTwinAffineResolved_multipedeGraph sts9Matrix (by decide)
    (fun j => by rw [isLinearThreeUniform_sts9Matrix.1 j]; decide) b

-- Closed positive 89-vertex witness: concrete twist `sts9Matrix * e₀` and concrete swap
-- permutation `Equiv.swap 0 88`, with zero open binders.
example :
    let γ : Fin 9 → ZMod 2 := Pi.single 0 1
    let b₁ := sts9Matrix.mulVec γ
    twinAffineGIDecide
      ⟨encodeSimpleGraph (sts9Enum 0) (multipedeGraph sts9Matrix 0),
       encodeSimpleGraph ((Equiv.swap (0 : Fin 89) ⟨88, by decide⟩).trans (sts9Enum b₁))
         (multipedeGraph sts9Matrix b₁)⟩ = true := by
  have hrow : ∀ j : Fin 12, 2 ≤ (Finset.univ.filter fun i : Fin 9 => sts9Matrix j i ≠ 0).card :=
    fun j => by rw [isLinearThreeUniform_sts9Matrix.1 j]; decide
  dsimp only
  rw [twinAffineGIDecide_multipedeInstance_eq_true_iff sts9Matrix (by decide) hrow]
  refine ⟨-Pi.single 0 1, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, zero_sub]

-- Parametric positive 89-vertex family over closed `sts9Enum` enumerations: for every `γ` and `π`,
-- `twinAffineGIDecide` accepts `(G_0, π(G_{sts9Matrix * γ}))`.
example (γ : Fin 9 → ZMod 2) (π : Equiv.Perm (Fin 89)) :
    twinAffineGIDecide
      ⟨encodeSimpleGraph (sts9Enum 0) (multipedeGraph sts9Matrix 0),
       encodeSimpleGraph (π.trans (sts9Enum (sts9Matrix.mulVec γ)))
         (multipedeGraph sts9Matrix (sts9Matrix.mulVec γ))⟩ = true := by
  have hrow : ∀ j : Fin 12, 2 ≤ (Finset.univ.filter fun i : Fin 9 => sts9Matrix j i ≠ 0).card :=
    fun j => by rw [isLinearThreeUniform_sts9Matrix.1 j]; decide
  rw [twinAffineGIDecide_multipedeInstance_eq_true_iff sts9Matrix (by decide) hrow]
  refine ⟨-γ, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, zero_sub]

-- Closed negative 89-vertex rigid multipede obstruction: `twinAffineGIDecide` rejects
-- `(G_0, G_{e_0})` with zero open binders, despite `|Aut| = 1`, `IsFractionalIso`, and 2-WL
-- equivalence.
example :
    twinAffineGIDecide
      ⟨encodeSimpleGraph (sts9Enum 0) (multipedeGraph sts9Matrix 0),
       encodeSimpleGraph (sts9Enum (Pi.single 0 1))
         (multipedeGraph sts9Matrix (Pi.single 0 1))⟩ = false := by
  have hrow : ∀ j : Fin 12, 2 ≤ (Finset.univ.filter fun i : Fin 9 => sts9Matrix j i ≠ 0).card :=
    fun j => by rw [isLinearThreeUniform_sts9Matrix.1 j]; decide
  apply Bool.eq_false_iff.2
  intro h
  rw [twinAffineGIDecide_multipedeInstance_eq_true_iff sts9Matrix (by decide) hrow,
    zero_sub, Submodule.neg_mem_iff] at h
  exact single_zero_notMem_range_sts9Matrix h

-- Concrete check on the `STS(9)` obstruction bundle.
example :
    IsEmpty (multipedeGraph sts9Matrix 0 ≃g multipedeGraph sts9Matrix (Pi.single 0 1)) ∧
    (multipedeGraph sts9Matrix 0).wlHistogram 2 5 =
      (multipedeGraph sts9Matrix (Pi.single 0 1)).wlHistogram 2 5 :=
  ⟨sts9_multipede_obstruction.2.2.2.1, sts9_multipede_obstruction.2.2.2.2.2.1 5⟩

end CslibFrontierTests.Algorithms.GraphIsomorphism.TwinAffineCoset
