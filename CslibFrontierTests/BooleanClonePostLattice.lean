/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.BooleanClone.Affine
import CslibFrontier.Logics.BooleanClone.ConstantsLattice
import CslibFrontier.Logics.BooleanClone.PostSeparation

/-!
# Client tests for affine clones, the constants sublattice, and Post six-class separation

Exercises the public module interfaces of `BooleanClone.Basic` (`ext_pos`, `dualFun`, `dualClone`),
`BooleanClone.Affine`, `BooleanClone.ConstantsLattice`, and `BooleanClone.PostSeparation` via
ordinary `import` (without `import all`), covering positive/negative witnesses and nullary
boundaries.
-/

namespace CslibFrontierTests.BooleanClonePostLattice

open Cslib Cslib.Logic Cslib.Logic.BooleanClone

/-! ## `Basic`: duality and positive-arity extensionality -/

example : dualFun andOp = orOp := by
  funext a
  simp [dualFun, andOp, orOp]

example : dualFun (dualFun andOp) = andOp :=
  dualFun_dualFun andOp

example : dualClone (dualClone cloneP6) = cloneP6 :=
  BooleanClone.ext_pos fun {_} _ f ↦ by
    simp [dualClone, dualFun_dualFun]

/-! ## `Affine`: `evenParity4` and the affine clone bridge -/

-- Positive witness: parity of any arity `n` (including `n = 3` and `n = 0`) preserves
-- `evenParity4`.
example (n : ℕ) : IsPolymorphism (Cslib.parity n) evenParity4 :=
  (isPolymorphism_evenParity4_iff_isAffine (Cslib.parity n)).mpr (fun x y z ↦ by
    simp only [Cslib.parity, Cslib.parityOn_add, Bool.add_eq_xor])

-- Boundary case `n = 0`: `isPolymorphism_evenParity4_iff_isAffine` holds for nullary constants.
example : IsPolymorphism (fun _ : Fin 0 → Bool ↦ true) evenParity4 :=
  (isPolymorphism_evenParity4_iff_isAffine (fun _ : Fin 0 → Bool ↦ true)).mpr
    (BitString.isAffine_const (by decide) true)

-- Negative witness: binary conjunction is neither affine nor an `evenParity4` polymorphism.
example : ¬ IsPolymorphism andOp evenParity4 := by
  intro h
  have haff : BitString.IsAffine andOp :=
    (isPolymorphism_evenParity4_iff_isAffine andOp).mp h
  have h0 := haff ![false, false] ![true, false] ![false, true]
  have hsum : (![false, false] + ![true, false] + ![false, true] : Fin 2 → Bool) = ![true, true] :=
    by decide
  rw [hsum] at h0
  revert h0
  decide

-- Non-vacuous clone client: `cloneL1` satisfies the hypotheses of
-- `isPolymorphism_evenParity4_of_parity_clone` without needing a separate `0 < n` argument.
example {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : f ∈ cloneL1.operations n) :
    IsPolymorphism f evenParity4 := by
  refine isPolymorphism_evenParity4_of_parity_clone cloneL1 ?_ ?_ ?_ hf
  · change BitString.IsAffine (Cslib.parity 3)
    intro x y z
    simp only [Cslib.parity, Cslib.parityOn_add, Bool.add_eq_xor]
  · intro hor
    have h0 := hor ![false, false] ![true, false] ![false, true]
    have hsum : (![false, false] + ![true, false] + ![false, true] : Fin 2 → Bool) =
        ![true, true] := by decide
    rw [hsum] at h0
    revert h0
    decide
  · intro hmaj
    have h0 := hmaj ![false, false, false] ![true, false, false] ![false, true, false]
    have hsum : (![false, false, false] + ![true, false, false] + ![false, true, false] :
        Fin 3 → Bool) = ![true, true, false] := by decide
    rw [hsum] at h0
    revert h0
    decide

/-! ## `ConstantsLattice`: concrete classification, inclusions, and nullary exclusion -/

-- `cloneL1` contains both unary constants and is uniquely classified as
-- `ConstantsCloneClass.affine`.
example : ContainsConstants cloneL1 ∧
    cloneL1 = ConstantsCloneClass.affine.toClone ∧
    ∀ P : ConstantsCloneClass, cloneL1 = P.toClone → P = .affine := by
  have hconst : ContainsConstants cloneL1 :=
    ⟨BitString.isAffine_const (by decide) false, BitString.isAffine_const (by decide) true⟩
  have heq : cloneL1 = ConstantsCloneClass.affine.toClone :=
    BooleanClone.ext_pos fun {n} hn f ↦ by
      rw [constantsClone_mem_iff_invariants .affine hn f]
      have hn0 : n ≠ 0 := Nat.ne_of_gt hn
      simp [cloneL1, hn0, ConstantsCloneClass.Invariants]
  obtain ⟨P, hP, huniq⟩ := classify_containsConstants cloneL1 hconst
  have hPaff : P = .affine := (huniq .affine heq).symm
  exact ⟨hconst, heq, fun Q hQ ↦ (huniq Q hQ).trans hPaff⟩

-- Boundary case: self-dual monotone clone `cloneD2` omits the unary constants.
example : ¬ ContainsConstants cloneD2 := by
  rintro ⟨⟨_, hsd⟩, _⟩
  have h0 := hsd (fun _ ↦ false)
  revert h0
  decide

-- Nullary exclusion: even the top clone `ConstantsCloneClass.all.toClone` has no arity-0
-- operations.
example : (fun _ : Fin 0 → Bool ↦ false) ∉ ConstantsCloneClass.all.toClone.operations 0 := by
  rw [ConstantsCloneClass.all.toClone.nullary]
  exact Set.notMem_empty _

-- Distinctness and covering inclusions across the constants sublattice.
example : ConstantsCloneClass.trivial.toClone ≠ ConstantsCloneClass.affine.toClone :=
  fun h ↦ by cases constantsClone_injective h

example : andOp ∈ ConstantsCloneClass.monotone.toClone.operations 2 := by
  have hand : andOp ∈ ConstantsCloneClass.andClass.toClone.operations 2 :=
    (constantsClone_mem_iff_invariants .andClass (by decide) andOp).mpr
      (Or.inr ⟨Finset.univ, fun a ↦ by
        simp only [andOp, Finset.mem_univ, forall_true_left, Fin.forall_fin_two]
        cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp⟩)
  obtain ⟨_, _, _, hand_mono, _, _, _, _⟩ := constantsClone_inclusions
  exact hand_mono 2 hand

/-! ## `PostSeparation`: upward/downward witnesses and semantic normal form -/

-- Downward witness: `cloneL1` contains none of `cloneD2`, `cloneF6Inf`, or `cloneF2Inf`.
example : ¬ ((∀ n, cloneD2.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneF6Inf.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneF2Inf.operations n ⊆ cloneL1.operations n)) :=
  (post_six_class_partition cloneL1).mp (Or.inl fun _ _ hf ↦ hf)

-- Upward witnesses: `cloneD2`, `cloneF6Inf`, and `cloneF2Inf` lie outside all three downward
-- clones.
example : ¬ ((∀ n, cloneD2.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneD2.operations n ⊆ cloneP6.operations n) ∨
    (∀ n, cloneD2.operations n ⊆ cloneS6.operations n)) :=
  fun h ↦ (post_six_class_partition cloneD2).mp h (Or.inl fun _ _ hf ↦ hf)

example : ¬ ((∀ n, cloneF6Inf.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneF6Inf.operations n ⊆ cloneP6.operations n) ∨
    (∀ n, cloneF6Inf.operations n ⊆ cloneS6.operations n)) :=
  fun h ↦ (post_six_class_partition cloneF6Inf).mp h (Or.inr (Or.inl fun _ _ hf ↦ hf))

example : ¬ ((∀ n, cloneF2Inf.operations n ⊆ cloneL1.operations n) ∨
    (∀ n, cloneF2Inf.operations n ⊆ cloneP6.operations n) ∨
    (∀ n, cloneF2Inf.operations n ⊆ cloneS6.operations n)) :=
  fun h ↦ (post_six_class_partition cloneF2Inf).mp h (Or.inr (Or.inr fun _ _ hf ↦ hf))

-- Semantic normal form for `cloneP6` on a positive witness and a negative witness (`orOp`).
example : (fun a : Fin 3 → Bool ↦ a 0 && a 2) ∈ cloneP6.operations 3 :=
  (mem_cloneP6_iff_conj (by decide) _).mpr
    (Or.inr ⟨{0, 2}, fun a ↦ by
      cases ha0 : a 0 <;> cases ha2 : a 2 <;> simp [ha0, ha2]⟩)

example : orOp ∉ cloneP6.operations 2 := by
  intro hor
  have h := hor ![true, false] ![false, true]
  revert h
  decide

-- Nullary exclusion on the boundary clones.
example : (fun _ : Fin 0 → Bool ↦ false) ∉ cloneL1.operations 0 := by
  rw [cloneL1.nullary]
  exact Set.notMem_empty _

end CslibFrontierTests.BooleanClonePostLattice
