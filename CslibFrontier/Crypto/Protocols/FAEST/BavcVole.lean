/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.Challenge
public import CslibFrontier.Crypto.Protocols.FAEST.Conversion
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Multi-Tree FAEST v2.0 BAVC, OneTree Co-Path Counting, and BAVC-to-VOLE Conversion

Formalizes the multi-tree FAEST v2.0 Batched All-but-One Vector Commitment (BAVC) in OneTree
representation, its challenge-splitting and leaf-count arithmetic (`n_Δ = λ - w`, `τ` trees,
`L = ∑ 2^{d_i}`, `T_open` sibling cap), OneTree co-path counting (`|copath| + 2 * τ = |M| + 1`),
co-path localization and seed-reconstruction completeness, and multi-tree BAVC-to-VOLE correlation
preservation (composing `Cslib.Crypto.FAEST.conversionCorrelation` and `conversionCorrelation_valid`
with `VOLECorrelation.commitWitness` from `CslibFrontier.Crypto.Protocols.VOLE.Basic`).

This module provides intermediate deterministic and algebraic building blocks toward #4987;
deterministic sequential-fold collision extraction, OneTree opening consistency, computational
PRG/RO hiding, concrete AES/QuickSilver circuits, and full FAEST signature reductions remain open
under #4987.

## Main definitions

* `Cslib.Crypto.FAEST.FaestBavcParams`: FAEST v2.0 multi-tree BAVC parameter record wrapping
  `ChallengeParams` with OneTree sibling cap `tOpen`.
* `Cslib.Crypto.FAEST.posInTree`, `Cslib.Crypto.FAEST.posInTreeFin`: OneTree leaf placement into
  `[L - 1, 2 * L - 1)`.
* `Cslib.Crypto.FAEST.IsMarkedClosure`, `Cslib.Crypto.FAEST.markOneTree`,
  `Cslib.Crypto.FAEST.markedSet`, `Cslib.Crypto.FAEST.copathSiblings`,
  `Cslib.Crypto.FAEST.challengedLeafSet`, `Cslib.Crypto.FAEST.tOpenAccepted`: OneTree
  ancestor-marking, co-path sibling set, and `T_open` acceptance predicate.
* `Cslib.Crypto.FAEST.oneTreeSeed`, `Cslib.Crypto.FAEST.reconstructOneTreeSeed`: OneTree seed
  expansion and verifier reconstruction from co-path siblings.
* `Cslib.Crypto.FAEST.multiTreeU0`, `Cslib.Crypto.FAEST.multiTreeConversionCorrelation`,
  `Cslib.Crypto.FAEST.grindingTailCorrelation`: multi-tree BAVC-to-VOLE conversion and zero-padded
  grinding-tail rows.

## Main results

* `Cslib.Crypto.FAEST.sum_treeDepth_eq_nDelta`, `Cslib.Crypto.FAEST.sum_treeLeaves_eq_totalLeavesL`:
  challenge bit-width (`∑ d_i = λ - w`) and total leaf count (`∑ 2^{d_i} = L`) identities.
* `Cslib.Crypto.FAEST.posInTree_bounds`, `Cslib.Crypto.FAEST.posInTree_injective`,
  `Cslib.Crypto.FAEST.posInTreeFin_not_mem_markedSet`: disjoint leaf embedding of all `τ` trees
  into `[L - 1, 2L - 1)` and unmarkedness of non-challenged leaves.
* `Cslib.Crypto.FAEST.card_copathSiblings_eq`, `Cslib.Crypto.FAEST.tOpenAccepted_iff_nh_le`:
  OneTree co-path size identity `|copath| + 2 * τ = |M| + 1` and `T_open` threshold check.
* `Cslib.Crypto.FAEST.reconstructOneTreeSeed_eq_of_copath_agree`,
  `Cslib.Crypto.FAEST.reconstructOneTreeSeed_eq_oneTreeSeed`: OneTree co-path localization and
  completeness at every unmarked node.
* `Cslib.Crypto.FAEST.multiTreeVole_from_decodeAllChall3_valid`: end-to-end `decodeAllChallenge`
  + multi-tree BAVC-to-VOLE `VOLECorrelation.Valid` preservation across all `τ` trees and
  grinding-tail positions.

## References

* [C. Baum et al., *FAEST v2: Algorithm Specifications*][BaumEtAl2025FAEST], Version 2.0 (2025),
  Section 3.1 (`param := (λ, τ, w_grind, T_open, ...)`, printed/PDF pp. 13-14) and Sections
  5.1-5.5 (`BAVC.PosInTree`, Figure 5.2, `BAVC.Open` threshold `n_h - 2τ + 1 > T_open`,
  Figure 5.4, Proposition 5.1, Seed Expansion and Conversion to VOLE, Challenge Decomposition,
  printed/PDF pp. 26-36).
* `CslibFrontier.Crypto.Protocols.FAEST.Challenge`,
  `CslibFrontier.Crypto.Protocols.FAEST.Conversion`,
  `CslibFrontier.Crypto.Protocols.VOLE.Basic`.
-/

public section

namespace Cslib.Crypto.FAEST

open Finset Cslib Cslib.Crypto.Protocols.VOLE

/-! ### 1. Multi-Tree FAEST v2.0 Parameters and Exact `n_Δ = λ - w` Arithmetic -/

/-- FAEST v2.0 multi-tree BAVC parameter record wrapping `ChallengeParams`. -/
structure FaestBavcParams where
  /-- Core challenge-splitting parameters `(λ, τ, w)` enforcing `n_Δ = λ - w`. -/
  chal : ChallengeParams
  /-- Maximum allowed OneTree co-path sibling count `T_open`. -/
  tOpen : ℕ

namespace FaestBavcParams

/-- Computational security parameter `λ` in bits. -/
abbrev lambdaBits (p : FaestBavcParams) : ℕ := p.chal.securityBits

/-- Number of VOLE / BAVC repetitions `τ`. -/
abbrev tau (p : FaestBavcParams) : ℕ := p.chal.repetitions

/-- Grinding zero-bit count `w`. -/
abbrev wGrind (p : FaestBavcParams) : ℕ := p.chal.grindingBits

/-- Exact non-grinding challenge width `n_Δ = λ - w`. -/
abbrev nDelta (p : FaestBavcParams) : ℕ := p.chal.nonGrindingBits

/-- Number of larger trees `τ₁ = n_Δ mod τ`. -/
abbrev tau1 (p : FaestBavcParams) : ℕ := p.chal.largeCount

/-- Number of smaller trees `τ₀ = τ - τ₁`. -/
abbrev tau0 (p : FaestBavcParams) : ℕ := p.chal.smallCount

/-- Depth `k = floor(n_Δ / τ) + 1` of the first `τ₁` larger trees. -/
abbrev largeDepth (p : FaestBavcParams) : ℕ := p.chal.largeWidth

/-- Depth `d_i` of tree `i` (`k` for `i < τ₁`, `k - 1` otherwise). -/
abbrev treeDepth (p : FaestBavcParams) (i : ℕ) : ℕ := p.chal.blockWidth i

/-- Total OneTree leaf count `L = τ₁ · 2^k + τ₀ · 2^{k-1}`. -/
@[expose] def totalLeavesL (p : FaestBavcParams) : ℕ :=
  p.tau1 * 2 ^ p.largeDepth + p.tau0 * 2 ^ (p.largeDepth - 1)

/-- Every `FaestBavcParams` has at least one total leaf (`1 ≤ L`). -/
theorem totalLeavesL_pos (p : FaestBavcParams) : 1 ≤ p.totalLeavesL :=
  Nat.le_trans (Nat.succ_le_of_lt p.chal.repetitions_pos) <| by
    rw [← p.chal.smallCount_add_largeCount, Nat.add_comm]
    simpa only [totalLeavesL, tau0, tau1, mul_one] using Nat.add_le_add
      (Nat.mul_le_mul_left p.chal.largeCount (Nat.one_le_two_pow (n := p.largeDepth)))
      (Nat.mul_le_mul_left p.chal.smallCount (Nat.one_le_two_pow (n := p.largeDepth - 1)))

end FaestBavcParams

/-- **Exact challenge bit-width identity**: the `τ` tree depths sum to exactly `n_Δ = λ - w`. -/
theorem sum_treeDepth_eq_nDelta (p : FaestBavcParams) :
    ∑ i : Fin p.tau, p.treeDepth i.val = p.nDelta := by
  suffices ∀ n, ∑ i : Fin n, p.treeDepth i.val = p.chal.blockOffset n from
    (this p.tau).trans p.chal.blockOffset_repetitions
  intro n
  induction n with
  | zero => simp [ChallengeParams.blockOffset_zero]
  | succ m ih => simp [Fin.sum_univ_castSucc, ih, ChallengeParams.blockOffset_succ]

/-- **Exact total leaf-count identity**: `∑_{i < τ} 2 ^ d_i = L = τ₁ · 2^k + τ₀ · 2^{k-1}`. -/
theorem sum_treeLeaves_eq_totalLeavesL (p : FaestBavcParams) :
    ∑ i : Fin p.tau, 2 ^ p.treeDepth i.val = p.totalLeavesL := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ p.treeDepth i),
    show p.tau = p.tau1 + p.tau0 from
      ((Nat.add_comm ..).trans p.chal.smallCount_add_largeCount).symm,
    Finset.sum_range_add, Finset.sum_congr rfl (g := fun _ => 2 ^ p.largeDepth) fun i hi => by
      simp [ChallengeParams.blockWidth, Finset.mem_range.mp hi]]
  simp [ChallengeParams.blockWidth, FaestBavcParams.totalLeavesL]

/-! ### 2. OneTree Leaf Placement (`posInTree`), Marking, and Co-Path Counting -/

/-- OneTree leaf placement mapping tree `i < τ` and leaf `j < 2 ^ d_i` into the leaf band
`[L - 1, 2 * L - 1)`. -/
@[expose] def posInTree (p : FaestBavcParams) (i : Fin p.tau)
    (j : Fin (2 ^ p.treeDepth i.val)) : ℕ :=
  let half := 2 ^ (p.largeDepth - 1)
  if j.val < half then
    (p.totalLeavesL - 1) + p.tau * j.val + i.val
  else
    (p.totalLeavesL - 1) + p.tau * half + p.tau1 * (j.val - half) + i.val

private theorem largeIndex_of_ge_half (p : FaestBavcParams) (i : Fin p.tau)
    (j : Fin (2 ^ p.treeDepth i.val)) (hge : ¬ j.val < 2 ^ (p.largeDepth - 1)) :
    i.val < p.tau1 :=
  Decidable.byContradiction fun h =>
    hge (by simpa only [ChallengeParams.blockWidth, h, ↓reduceIte] using j.isLt)

/-- Every `posInTree p i j` lies strictly inside the OneTree leaf band `[L - 1, 2 * L - 1)`. -/
theorem posInTree_bounds (p : FaestBavcParams) (i : Fin p.tau)
    (j : Fin (2 ^ p.treeDepth i.val)) :
    p.totalLeavesL - 1 ≤ posInTree p i j ∧ posInTree p i j < 2 * p.totalLeavesL - 1 := by
  have hL := p.totalLeavesL_pos
  have h2 : 2 ^ p.largeDepth = 2 * 2 ^ (p.largeDepth - 1) :=
    (congrArg (2 ^ ·) (Nat.sub_add_cancel p.chal.largeWidth_pos).symm).trans
      ((Nat.pow_succ ..).trans (Nat.mul_comm ..))
  have htot :
      p.tau * 2 ^ (p.largeDepth - 1) + p.tau1 * 2 ^ (p.largeDepth - 1) = p.totalLeavesL := by
    have hsum : p.tau0 + p.tau1 = p.tau := p.chal.smallCount_add_largeCount
    rw [FaestBavcParams.totalLeavesL, ← hsum, h2]
    ring
  dsimp only [posInTree]
  split_ifs with hlt
  · have := Nat.mul_succ p.tau j.val ▸ Nat.mul_le_mul_left p.tau hlt
    omega
  · have hi1 := largeIndex_of_ge_half p i j hlt
    have hj : j.val < 2 ^ p.largeDepth := by
      simpa only [ChallengeParams.blockWidth, hi1, ↓reduceIte] using j.isLt
    have := Nat.mul_succ p.tau1 (j.val - 2 ^ (p.largeDepth - 1)) ▸
      Nat.mul_le_mul_left p.tau1
        (show j.val - 2 ^ (p.largeDepth - 1) + 1 ≤ 2 ^ (p.largeDepth - 1) by omega)
    omega

/-- Typed OneTree leaf index in `Fin (2 * L - 1)` produced by `posInTree`. -/
@[expose] def posInTreeFin (p : FaestBavcParams) (i : Fin p.tau)
    (j : Fin (2 ^ p.treeDepth i.val)) : Fin (2 * p.totalLeavesL - 1) :=
  ⟨posInTree p i j, (posInTree_bounds p i j).2⟩

/-- **Injectivity of `posInTree`**: distinct `(i₁, j₁) ≠ (i₂, j₂)` map to distinct OneTree leaf
indices in `Fin (2 * L - 1)`. -/
theorem posInTree_injective (p : FaestBavcParams) :
    Function.Injective (fun q : Σ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) =>
      posInTree p q.1 q.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp only [posInTree] at heq
  split_ifs at heq with h1 h2 h2
  · obtain ⟨hj, hi⟩ := Nat.mul_add_inj_right (a₁ := j₁.val) (a₂ := j₂.val) i₁.isLt i₂.isLt (by
      rw [Nat.mul_comm j₁.val, Nat.mul_comm j₂.val]
      omega)
    cases Fin.ext hi
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj))
  · have := Nat.mul_succ p.tau j₁.val ▸ Nat.mul_le_mul_left p.tau h1
    omega
  · have := Nat.mul_succ p.tau j₂.val ▸ Nat.mul_le_mul_left p.tau h2
    omega
  · obtain ⟨hj, hi⟩ := Nat.mul_add_inj_right
      (a₁ := j₁.val - 2 ^ (p.largeDepth - 1)) (a₂ := j₂.val - 2 ^ (p.largeDepth - 1))
      (largeIndex_of_ge_half p i₁ j₁ h1) (largeIndex_of_ge_half p i₂ j₂ h2) (by
        rw [Nat.mul_comm (j₁.val - _), Nat.mul_comm (j₂.val - _)]
        omega)
    have hjeq : j₁.val = j₂.val := by omega
    cases Fin.ext hi
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hjeq))

/-- Heap parent index `(α - 1) / 2` of a non-root OneTree node `α > 0`. -/
@[expose] def oneTreeParent {L : ℕ} (α : Fin (2 * L - 1)) : Fin (2 * L - 1) :=
  ⟨(α.val - 1) / 2, by
    have h := α.isLt
    omega⟩

@[simp] theorem oneTreeParent_val {L : ℕ} (α : Fin (2 * L - 1)) :
    (oneTreeParent α).val = (α.val - 1) / 2 := rfl

/-- Bottom-up marking predicate characterizing the exact ancestor closure `M` of a leaf set `S`
in a `2 * L - 1`-node OneTree. -/
structure IsMarkedClosure (L : ℕ) (S M : Finset (Fin (2 * L - 1))) : Prop where
  /-- Every target node in `S` is a leaf (`L - 1 ≤ x`). -/
  leavesOnly : ∀ x ∈ S, L - 1 ≤ x.val
  /-- A leaf is marked iff it belongs to `S`. -/
  leafMem : ∀ x : Fin (2 * L - 1), L - 1 ≤ x.val → (x ∈ M ↔ x ∈ S)
  /-- An internal node `x < L - 1` is marked iff its left or right child is marked. -/
  internalMem : ∀ x : Fin (2 * L - 1), (hx : x.val < L - 1) →
    (x ∈ M ↔
      (⟨2 * x.val + 1, by omega⟩ : Fin (2 * L - 1)) ∈ M ∨
      (⟨2 * x.val + 2, by omega⟩ : Fin (2 * L - 1)) ∈ M)

/-- Bottom-up computable marking function on a `2 * L - 1`-node OneTree. -/
@[expose] def markOneTree (L : ℕ) (S : Finset (Fin (2 * L - 1))) (x : Fin (2 * L - 1)) : Bool :=
  if h : x.val < L - 1 then
    markOneTree L S ⟨2 * x.val + 1, by omega⟩ || markOneTree L S ⟨2 * x.val + 2, by omega⟩
  else
    decide (x ∈ S)
termination_by 2 * L - 1 - x.val

/-- Marked node set induced by `markOneTree L S`. -/
@[expose] def markedSet (L : ℕ) (S : Finset (Fin (2 * L - 1))) : Finset (Fin (2 * L - 1)) :=
  Finset.univ.filter fun x => markOneTree L S x = true

/-- `markedSet L S` satisfies `IsMarkedClosure L S` whenever all elements of `S` are leaves. -/
theorem isMarkedClosure_markedSet {L : ℕ} {S : Finset (Fin (2 * L - 1))}
    (hS : ∀ x ∈ S, L - 1 ≤ x.val) :
    IsMarkedClosure L S (markedSet L S) where
  leavesOnly := hS
  leafMem x hx := by
    rw [markedSet, Finset.mem_filter, markOneTree]
    simp [Nat.not_lt.mpr hx]
  internalMem x hx := by
    conv_lhs => rw [markedSet, Finset.mem_filter, markOneTree]
    simp [markedSet, hx]

/-- Co-path sibling set: all non-root unmarked nodes whose parent is marked. -/
@[expose] def copathSiblings (L : ℕ) (M : Finset (Fin (2 * L - 1))) : Finset (Fin (2 * L - 1)) :=
  Finset.univ.filter fun x => 0 < x.val ∧ x ∉ M ∧ oneTreeParent x ∈ M

private theorem parent_mem_of_mem_isMarkedClosure {L : ℕ}
    {S M : Finset (Fin (2 * L - 1))} (hM : IsMarkedClosure L S M)
    {x : Fin (2 * L - 1)} (hx0 : 0 < x.val) (hxm : x ∈ M) :
    oneTreeParent x ∈ M := by
  have hp := oneTreeParent_val x
  rw [hM.internalMem (oneTreeParent x) (by omega)]
  by_cases hpar : x.val % 2 = 1
  · exact Or.inl
      ((congrArg (· ∈ M) (Fin.ext (show 2 * (oneTreeParent x).val + 1 = x.val by omega))).mpr hxm)
  · exact Or.inr
      ((congrArg (· ∈ M) (Fin.ext (show 2 * (oneTreeParent x).val + 2 = x.val by omega))).mpr hxm)

/-- The root `0` belongs to any marked ancestor closure `M` of a nonempty leaf set `S`. -/
theorem root_mem_of_isMarkedClosure {L : ℕ}
    {S M : Finset (Fin (2 * L - 1))} (hM : IsMarkedClosure L S M) (hne : S.Nonempty) :
    (⟨0, by
      have := hne.choose.isLt
      omega⟩ : Fin (2 * L - 1)) ∈ M := by
  obtain ⟨s, hs⟩ := hne
  refine (measure Fin.val).wf.induction (C := fun x => x ∈ M → _) s (fun x ih hxm => ?_)
    ((hM.leafMem s (hM.leavesOnly s hs)).mpr hs)
  have hp := oneTreeParent_val x
  by_cases hx0 : x.val = 0
  · exact (Fin.ext hx0 : x = ⟨0, Nat.zero_lt_of_lt x.isLt⟩) ▸ hxm
  · exact ih (oneTreeParent x) (show (oneTreeParent x).val < x.val by omega)
      (parent_mem_of_mem_isMarkedClosure hM (by omega) hxm)

/-- **Exact OneTree co-path sibling counting identity**:
for any nonempty set of marked leaves `S` and ancestor closure `M`,
`copathSiblings.card + 2 * S.card = M.card + 1` (equivalently `|copath| = nh - 2τ + 1`). -/
theorem card_copathSiblings_eq {L : ℕ}
    {S M : Finset (Fin (2 * L - 1))} (hM : IsMarkedClosure L S M) (hne : S.Nonempty) :
    (copathSiblings L M).card + 2 * S.card = M.card + 1 := by
  let I := M.filter fun p => p.val < L - 1
  let C := Finset.univ.filter fun x : Fin (2 * L - 1) => 0 < x.val ∧ oneTreeParent x ∈ M
  have hC_card : C.card = I.card * 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := oneTreeParent) (t := I) fun x hx => by
      simp only [C, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        oneTreeParent_val] at hx ⊢
      exact ⟨hx.2, by omega⟩, Finset.sum_congr rfl fun p hp => ?_, Finset.sum_const, smul_eq_mul]
    obtain ⟨hpm, hlt⟩ := Finset.mem_filter.mp hp
    rw [show (C.filter fun x => oneTreeParent x = p) =
        {⟨2 * p.val + 1, by omega⟩, ⟨2 * p.val + 2, by omega⟩} from Finset.ext fun x => by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [show ((0 < x.val ∧ oneTreeParent x ∈ M) ∧ oneTreeParent x = p) ↔
          0 < x.val ∧ oneTreeParent x = p from
        ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hpm⟩, h.2⟩⟩]
      simp only [Fin.ext_iff, oneTreeParent_val]
      omega, Finset.card_pair (by simp [Fin.ext_iff])]
  have hC_split := Finset.card_filter_add_card_filter_not (s := C) (p := (· ∈ M))
  rw [show C.filter (· ∈ M) = M.erase ⟨0, by have := hne.choose.isLt; omega⟩ from
      Finset.ext fun x => by
      simp only [C, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff]
      exact ⟨fun h => ⟨Nat.ne_of_gt h.1.1, h.2⟩, fun h => ⟨⟨Nat.pos_of_ne_zero h.1,
        parent_mem_of_mem_isMarkedClosure hM (Nat.pos_of_ne_zero h.1) h.2⟩, h.2⟩⟩,
    show C.filter (· ∉ M) = copathSiblings L M from Finset.ext fun x => by
      simp [C, copathSiblings, and_left_comm, and_comm]] at hC_split
  have hM0 := Finset.card_erase_add_one (root_mem_of_isMarkedClosure hM hne)
  have hMsplit := Finset.card_filter_add_card_filter_not (s := M) (p := fun x => x.val < L - 1)
  rw [show (M.filter fun x => ¬ x.val < L - 1) = S from Finset.ext fun x => by
    simp only [Finset.mem_filter, Nat.not_lt]
    exact ⟨fun h => (hM.leafMem x h.2).mp h.1,
      fun hx => ⟨(hM.leafMem x (hM.leavesOnly x hx)).mpr hx, hM.leavesOnly x hx⟩⟩] at hMsplit
  dsimp only [I] at hC_card
  omega

/-- Target leaf set `S(iDelta) ⊆ Fin (2 * L - 1)` of a decoded `DecodeAllChall3` vector. -/
@[expose] def challengedLeafSet (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    Finset (Fin (2 * p.totalLeavesL - 1)) :=
  Finset.univ.image fun i : Fin p.tau => posInTreeFin p i (iDelta i)

/-- Every element of `challengedLeafSet` lies in the OneTree leaf band `[L - 1, 2L - 1)`. -/
theorem challengedLeafSet_leaves (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    ∀ x ∈ challengedLeafSet p iDelta, p.totalLeavesL - 1 ≤ x.val := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact (posInTree_bounds p i (iDelta i)).1

/-- Exact cardinality of `challengedLeafSet` is `τ` (all `τ` trees have disjoint leaves). -/
theorem card_challengedLeafSet (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    (challengedLeafSet p iDelta).card = p.tau := by
  rw [challengedLeafSet, Finset.card_image_of_injective _ fun i₁ i₂ heq =>
    congrArg Sigma.fst (posInTree_injective p (a₁ := ⟨i₁, _⟩) (a₂ := ⟨i₂, _⟩)
      (congrArg Fin.val heq))]
  simp

/-- `challengedLeafSet` is always nonempty (`0 < τ`). -/
theorem challengedLeafSet_nonempty (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    (challengedLeafSet p iDelta).Nonempty :=
  Finset.card_pos.mp (by rw [card_challengedLeafSet]; exact p.chal.repetitions_pos)

/-- `T_open` sibling-cap acceptance predicate for a decoded challenge `iDelta`. -/
@[expose] def tOpenAccepted (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) : Bool :=
  decide ((copathSiblings p.totalLeavesL
    (markedSet p.totalLeavesL (challengedLeafSet p iDelta))).card ≤ p.tOpen)

/-- Exact equivalence between `tOpenAccepted = true` and `nh - 2τ + 1 ≤ T_open`. -/
theorem tOpenAccepted_iff_nh_le (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val)) :
    let M := markedSet p.totalLeavesL (challengedLeafSet p iDelta)
    tOpenAccepted p iDelta = true ↔ M.card + 1 ≤ p.tOpen + 2 * p.tau := by
  have hid := card_challengedLeafSet p iDelta ▸ card_copathSiblings_eq
    (isMarkedClosure_markedSet (challengedLeafSet_leaves p iDelta))
    (challengedLeafSet_nonempty p iDelta)
  simp only [tOpenAccepted, decide_eq_true_eq]
  omega

/-- Every non-challenged leaf `(i, j)` (`j ≠ iDelta i`) lies outside the marked ancestor closure
`markedSet L (challengedLeafSet p iDelta)`. -/
theorem posInTreeFin_not_mem_markedSet (p : FaestBavcParams)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    {i : Fin p.tau} {j : Fin (2 ^ p.treeDepth i.val)} (hji : j ≠ iDelta i) :
    posInTreeFin p i j ∉ markedSet p.totalLeavesL (challengedLeafSet p iDelta) := by
  rw [(isMarkedClosure_markedSet (challengedLeafSet_leaves p iDelta)).leafMem _
    (posInTree_bounds p i j).1, challengedLeafSet, Finset.mem_image]
  rintro ⟨i', _, heq⟩
  obtain ⟨rfl, hj⟩ := Sigma.ext_iff.mp
    (posInTree_injective p (a₁ := ⟨i', iDelta i'⟩) (a₂ := ⟨i, j⟩) (congrArg Fin.val heq))
  exact hji (eq_of_heq hj).symm

/-! ### 3. OneTree Seed Expansion, Co-Path Localization, and Reconstruction Completeness -/

/-- Honest top-down OneTree PRG seed at node `α : Fin (2 * L - 1)` from `rootSeed`. -/
@[expose] def oneTreeSeed {Seed : Type*} {L : ℕ} (expand : Seed → ℕ → Seed × Seed)
    (rootSeed : Seed) (α : Fin (2 * L - 1)) : Seed :=
  if α.val = 0 then rootSeed
  else
    let p : Fin (2 * L - 1) := oneTreeParent α
    let pair := expand (oneTreeSeed expand rootSeed p) p.val
    if α.val % 2 == 1 then pair.1 else pair.2
termination_by α.val
decreasing_by
  rw [oneTreeParent_val]
  omega

/-- Verifier OneTree seed reconstruction from co-path seeds `copathVal` for any unmarked node `α`.
-/
@[expose] def reconstructOneTreeSeed {Seed : Type*} {L : ℕ} (expand : Seed → ℕ → Seed × Seed)
    (M : Finset (Fin (2 * L - 1))) (copathVal : Fin (2 * L - 1) → Seed)
    (α : Fin (2 * L - 1)) : Seed :=
  if α.val = 0 then copathVal α
  else if oneTreeParent α ∈ M then copathVal α
  else
    let p : Fin (2 * L - 1) := oneTreeParent α
    let pair := expand (reconstructOneTreeSeed expand M copathVal p) p.val
    if α.val % 2 == 1 then pair.1 else pair.2
termination_by α.val
decreasing_by
  rw [oneTreeParent_val]
  omega

/-- **OneTree co-path localization**: for any marked node set `M` containing the root `0`,
`reconstructOneTreeSeed` at every unmarked node `α ∉ M` depends only on `copathVal` at
`copathSiblings L M` (and is independent of values at marked/challenged nodes in `M`). -/
theorem reconstructOneTreeSeed_eq_of_copath_agree {Seed : Type*} {L : ℕ}
    (expand : Seed → ℕ → Seed × Seed)
    {M : Finset (Fin (2 * L - 1))}
    (hroot : ∀ h : 0 < 2 * L - 1, (⟨0, h⟩ : Fin (2 * L - 1)) ∈ M)
    (c₁ c₂ : Fin (2 * L - 1) → Seed)
    (hcop : ∀ x ∈ copathSiblings L M, c₁ x = c₂ x) :
    ∀ α : Fin (2 * L - 1), α ∉ M →
      reconstructOneTreeSeed expand M c₁ α = reconstructOneTreeSeed expand M c₂ α := fun α₀ =>
  (measure Fin.val).wf.induction
    (C := fun α => α ∉ M → reconstructOneTreeSeed expand M c₁ α =
      reconstructOneTreeSeed expand M c₂ α) α₀ fun α ih hnm => by
    have hp := oneTreeParent_val α
    rw [reconstructOneTreeSeed, reconstructOneTreeSeed]
    by_cases h0 : α.val = 0
    · exact False.elim (hnm ((Fin.ext h0 : α = ⟨0, Nat.zero_lt_of_lt α.isLt⟩) ▸ hroot _))
    · by_cases hpm : oneTreeParent α ∈ M
      · simpa only [h0, hpm, ↓reduceIte] using
          hcop α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hnm, hpm⟩)
      · simp only [h0, hpm, ↓reduceIte,
          ih (oneTreeParent α) (show (oneTreeParent α).val < α.val by omega) hpm]

/-- **OneTree BAVC seed-reconstruction completeness**: whenever `M` contains the root `0` and
`copathVal` agrees with `oneTreeSeed` on every node in `copathSiblings L M`,
`reconstructOneTreeSeed` recovers the exact `oneTreeSeed` at every unmarked node `α ∉ M`
(in particular every non-challenged leaf). -/
theorem reconstructOneTreeSeed_eq_oneTreeSeed {Seed : Type*} {L : ℕ}
    (expand : Seed → ℕ → Seed × Seed) (rootSeed : Seed)
    {M : Finset (Fin (2 * L - 1))}
    (hroot : ∀ h : 0 < 2 * L - 1, (⟨0, h⟩ : Fin (2 * L - 1)) ∈ M)
    (copathVal : Fin (2 * L - 1) → Seed)
    (hcop : ∀ x ∈ copathSiblings L M, copathVal x = oneTreeSeed expand rootSeed x) :
    ∀ α : Fin (2 * L - 1), α ∉ M →
      reconstructOneTreeSeed expand M copathVal α = oneTreeSeed expand rootSeed α := fun α₀ =>
  (measure Fin.val).wf.induction
    (C := fun α => α ∉ M → reconstructOneTreeSeed expand M copathVal α =
      oneTreeSeed expand rootSeed α) α₀ fun α ih hnm => by
    have hp := oneTreeParent_val α
    rw [reconstructOneTreeSeed]
    by_cases h0 : α.val = 0
    · exact False.elim (hnm ((Fin.ext h0 : α = ⟨0, Nat.zero_lt_of_lt α.isLt⟩) ▸ hroot _))
    · by_cases hpm : oneTreeParent α ∈ M
      · simpa only [h0, hpm, ↓reduceIte] using
          hcop α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hnm, hpm⟩)
      · rw [oneTreeSeed]
        simp only [h0, hpm, ↓reduceIte,
          ih (oneTreeParent α) (show (oneTreeParent α).val < α.val by omega) hpm]

/-! ### 4. Multi-Tree BAVC-to-VOLE Conversion -/

/-- Global prover witness vector `u₀` extracted from tree `0`. -/
@[expose] def multiTreeU0 (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen) :
    BitString outLen :=
  (convertExpandedRows (p.treeDepth 0) (rows ⟨0, p.chal.repetitions_pos⟩)).u

/-- Honest multi-tree VOLE correlation for repetition `i < τ` and tree level `j < d_i`, committing
`conversionCorrelation` to the shared global prover vector `multiTreeU0 p rows` via
`VOLECorrelation.commitWitness`. -/
@[expose] def multiTreeConversionCorrelation (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (i : Fin p.tau) (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    VOLECorrelation Bool outLen :=
  (conversionCorrelation (rows i) delta j).commitWitness (multiTreeU0 p rows)

/-- Interface validity lemma for `multiTreeConversionCorrelation`. -/
theorem multiTreeConversionCorrelation_valid (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (i : Fin p.tau) (delta : Fin (2 ^ p.treeDepth i.val)) (j : Fin (p.treeDepth i.val)) :
    (multiTreeConversionCorrelation p rows i delta j).Valid :=
  (conversionCorrelation_valid (rows i) delta j).commitWitness (multiTreeU0 p rows)

/-- Zero-padded grinding-tail VOLE row for `r ∈ [n_Δ, λ)`. -/
@[expose] def grindingTailCorrelation {outLen : ℕ} (u : BitString outLen) (deltaBit : Bool) :
    VOLECorrelation Bool outLen :=
  { u := u, v := 0, delta := deltaBit, w := 0 }

/-- **Full `decodeAllChallenge` + multi-tree BAVC-to-VOLE consistency**: for any challenge
`chall3 : BitString λ` with `decodeAllChallenge p.chal chall3 = some iDelta`:
1. Every tree `i : Fin τ` and level `j : Fin d_i` uses the exact challenge bit
   `chall3[blockOffset i + j]` and satisfies `VOLECorrelation.Valid` against `u₀`.
2. Every grinding-tail position `r ∈ [n_Δ, λ)` has `chall3 r = false` and satisfies
   `VOLECorrelation.Valid` on the zero-padded tail row. -/
theorem multiTreeVole_from_decodeAllChall3_valid (p : FaestBavcParams) {outLen : ℕ}
    (rows : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val) → BitString outLen)
    (chall3 : BitString p.lambdaBits)
    (iDelta : ∀ i : Fin p.tau, Fin (2 ^ p.treeDepth i.val))
    (hdec : decodeAllChallenge p.chal chall3 = some iDelta) :
    (∀ (i : Fin p.tau) (j : Fin (p.treeDepth i.val)),
      (multiTreeConversionCorrelation p rows i (iDelta i) j).Valid ∧
      (multiTreeConversionCorrelation p rows i (iDelta i) j).delta =
        chall3 ⟨p.chal.blockOffset i.val + j.val, by
          have hp := p.chal.blockOffset_add_width_le i.isLt
          have hn : p.chal.nonGrindingBits ≤ p.chal.securityBits := Nat.sub_le _ _
          have hj := j.isLt
          dsimp only [FaestBavcParams.treeDepth] at hj
          dsimp only [FaestBavcParams.lambdaBits]
          omega⟩) ∧
    (∀ g : Fin p.wGrind,
      let idx : Fin p.lambdaBits := ⟨p.nDelta + g.val, by
        have hg := g.isLt
        have hle := p.chal.grindingBits_le
        dsimp only [FaestBavcParams.nDelta, FaestBavcParams.lambdaBits,
          FaestBavcParams.wGrind, ChallengeParams.nonGrindingBits] at hg ⊢
        omega⟩
      chall3 idx = false ∧ (grindingTailCorrelation (multiTreeU0 p rows) (chall3 idx)).Valid) := by
  have hgrind : grindingAccepted p.chal chall3 = true := by
    simpa only [hdec, Option.isSome_some] using (decodeAllChallenge_isSome_iff p.chal chall3).symm
  have hiDelta := Option.some.inj
    (hdec.symm.trans (decodeAllChallenge_eq_some p.chal chall3 hgrind))
  refine ⟨fun i j => ⟨multiTreeConversionCorrelation_valid p rows i (iDelta i) j, ?_⟩, fun g => ?_⟩
  · simpa only [multiTreeConversionCorrelation, VOLECorrelation.commitWitness,
      conversionCorrelation, hiDelta, challengeBlock_apply] using
      congrFun (Equiv.symm_apply_apply (BitString.equivFin (p.chal.blockWidth i.val))
        (challengeBlock p.chal chall3 i)) j
  · have hbit := (grindingAccepted_eq_true_iff p.chal chall3).mp hgrind g
    refine ⟨hbit, fun k => ?_⟩
    simp only [grindingTailCorrelation, hbit]
    cases multiTreeU0 p rows k <;> rfl

-- Concrete `L = 4` OneTree witness: `S = {3, 6}`, ancestor closure `M = {0, 1, 2, 3, 6}`,
-- `copathSiblings = {4, 5}`, and `|copath| + 2 * |S| = 2 + 4 = 5 + 1 = |M| + 1`.
private example :
    let S : Finset (Fin (2 * 4 - 1)) := {⟨3, by decide⟩, ⟨6, by decide⟩}
    let M : Finset (Fin (2 * 4 - 1)) :=
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩}
    IsMarkedClosure 4 S M ∧
    (copathSiblings 4 M).card = 2 ∧
    (copathSiblings 4 M).card + 2 * S.card = M.card + 1 := by
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

end Cslib.Crypto.FAEST
