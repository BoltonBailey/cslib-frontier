/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Complexity.Classes.CeqP.Collapse
import CslibFrontier.Computability.Complexity.Classes.CeqP.Robustness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Ordinary-import client and boundary regression tests for `CeqP.Robustness` and `CeqP.Collapse`,
exercising the empty input encoding, negative binary targets, and 1-based target indexing. -/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.CeqPRobustness

open Cslib.Complexity Turing.MultiTapeTM

/-- A nonconstant language containing the empty word `[]` (encoding length `0`). -/
private def emptyOrHeadTrue : Set (List Bool) := {w | w.headD true = true}

example : ([] : List Bool) ∈ emptyOrHeadTrue ∧
    [true] ∈ emptyOrHeadTrue ∧
    [false] ∉ emptyOrHeadTrue ∧
    (encBits ([] : List Bool)).length = 0 := by
  simp [emptyOrHeadTrue]

private def negGap (w : List Bool) : ℤ :=
  if w.headD true then -1 else 0

private theorem negGap_mem : negGap ∈ GapP encBits :=
  mem_GapP_of_polyTime (by unfold negGap; fun_prop)

private theorem emptyOrHeadTrue_mem_coCeqP : emptyOrHeadTrue ∈ coCeqP encBits := by
  refine mem_coCeqP_iff_exists_GapP.mpr ⟨negGap, negGap_mem, fun w => ?_⟩
  change (w.headD true = true) ↔ negGap w ≠ 0
  unfold negGap
  cases w.headD true <;> simp

/-- Applying the exported equivalence `coCeqP_eq_expLWPP` to a language containing the empty word
yields a valid 1-based exponential-target witness at encoding length `0`, while rejecting `[false]`
with gap `0`. -/
example :
    emptyOrHeadTrue ∈ ExpLWPP encBits ∧
    ∃ c : ℕ, 0 < c ∧ ∃ g ∈ GapP encBits, ∃ f : ℕ × ℕ → ℤ,
      (∀ n i, f (n, i) ≠ 0) ∧
      (∃ i, 1 ≤ i ∧ i ≤ 2 ^ (0 ^ c + c) ∧ g [] = f (0, i)) ∧
      g [false] = 0 := by
  have hExp : emptyOrHeadTrue ∈ ExpLWPP encBits :=
    coCeqP_eq_expLWPP encBits ▸ emptyOrHeadTrue_mem_coCeqP
  obtain ⟨c, hc, g, hg, f, -, hfn, hyes, hno⟩ := Set.mem_iUnion₂.mp hExp
  obtain ⟨i, hi1, hir, hgi⟩ := hyes [] (by simp [emptyOrHeadTrue])
  have hzero : g [false] = 0 := hno [false] (by simp [emptyOrHeadTrue])
  exact ⟨hExp, c, hc, g, hg, f, hfn, ⟨i, hi1, by simpa using hir, by simpa using hgi⟩, hzero⟩

private def negBinaryTarget (ni : ℕ × ℕ) : ℤ :=
  -((ni.2 : ℤ) + 1)

private theorem negBinaryTarget_poly :
    ComputableInPolyTime negBinaryTarget (encPair encUnary encNat) encIntBin := by
  have h2 : ComputableInPolyTime (fun ni : ℕ × ℕ => ni.2) (encPair encUnary encNat) encNat :=
    .snd encUnary encNat
  have hadd : ComputableInPolyTime (fun ni : ℕ × ℕ => ni.2 + 1)
      (encPair encUnary encNat) encNat :=
    ComputableInPolyTime.binary_add' h2 (.const 1)
  exact (ComputableInPolyTime.intBin_neg.comp
    (ComputableInPolyTime.intBin_natCast.comp hadd)).of_enc_eq fun ni =>
      congrArg encIntBin (by simp [negBinaryTarget])

/-- Direct negative binary target witness in `IndexedLWPP` hitting `-2` at index `i = 1` on the
empty encoding `[]`, transported back to `coCeqP` via `coCeqP_eq_expLWPP`. -/
example :
    negBinaryTarget (0, 1) = -2 ∧
    emptyOrHeadTrue ∈ IndexedLWPP (fun n => 2 ^ (n ^ 1 + 1)) encBits ∧
    emptyOrHeadTrue ∈ coCeqP encBits := by
  have hgap : (fun w : List Bool => if w.headD true then (-2 : ℤ) else 0) ∈ GapP encBits :=
    mem_GapP_of_polyTime (by fun_prop)
  have hIdx : emptyOrHeadTrue ∈ IndexedLWPP (fun n => 2 ^ (n ^ 1 + 1)) encBits := by
    refine ⟨fun w => if w.headD true then -2 else 0, hgap, negBinaryTarget,
      negBinaryTarget_poly, fun _ i => by unfold negBinaryTarget; omega, fun w hw => ?_,
      fun w hw => ?_⟩
    · have ht : w.headD true = true := hw
      refine ⟨1, le_rfl, ?_, ?_⟩
      · have hpos : 1 ≤ (encBits w).length ^ 1 + 1 := by omega
        exact Nat.le_trans (by decide : 1 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hpos)
      · simp only [ht, ↓reduceIte, negBinaryTarget]
        norm_num
    · have hf : w.headD true = false := Bool.eq_false_iff.mpr hw
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
  have hExp : emptyOrHeadTrue ∈ ExpLWPP encBits :=
    Set.mem_iUnion₂.mpr ⟨1, Nat.zero_lt_one, hIdx⟩
  exact ⟨rfl, hIdx, (coCeqP_eq_expLWPP encBits).symm ▸ hExp⟩

/-- Index `0` is excluded from the accepted range `1 ≤ i ≤ r n`, even at encoding length `0`. -/
example :
    let f : ℕ × ℕ → ℤ := fun ni => if ni.2 = 0 then -1 else 1
    f (0, 0) = -1 ∧ ¬ ∃ i, 1 ≤ i ∧ i ≤ 2 ^ (0 ^ 1 + 1) ∧ (-1 : ℤ) = f (0, i) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨i, hi1, -, hEq⟩
  have h0 : i ≠ 0 := by omega
  simp [h0] at hEq

private def signedPolyTargets (p : List Bool × ℕ) : ℤ :=
  if p.1.headD true then (p.2 : ℤ) else -(p.2 : ℤ)

private theorem signedPolyTargets_poly :
    ComputableInPolyTime signedPolyTargets (encPair encBits encNat) encIntBin := by
  have h1 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.headD true)
      (encPair encBits encNat) encBool :=
    (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) true).comp
      (.fst encBits encNat)
  have hpos : ComputableInPolyTime (fun p : List Bool × ℕ => (p.2 : ℤ))
      (encPair encBits encNat) encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp (.snd encBits encNat)
  have hneg : ComputableInPolyTime (fun p : List Bool × ℕ => -(p.2 : ℤ))
      (encPair encBits encNat) encIntBin :=
    ComputableInPolyTime.intBin_neg.comp hpos
  exact (h1.ite' hpos hneg).of_enc_eq fun p => congrArg encIntBin (by simp [signedPolyTargets])

/-- Negative binary targets and empty-word membership through `PolyCeqP`, `polyCeqP_eq_ceqp`,
and `mem_CeqP_iff_exists_SharpP_eq`. -/
example :
    signedPolyTargets ([], 1) = 1 ∧
    signedPolyTargets ([false], 1) = -1 ∧
    emptyOrHeadTrue ∈ PolyCeqP encBits ∧
    emptyOrHeadTrue ∈ CeqP encBits := by
  have hPoly : emptyOrHeadTrue ∈ PolyCeqP encBits := by
    refine Set.mem_iUnion₂.mpr ⟨1, Nat.zero_lt_one, fun _ => 1, SharpP.one_mem,
      signedPolyTargets, signedPolyTargets_poly, fun w => ?_⟩
    change (w.headD true = true) ↔ _
    constructor
    · intro hw
      refine ⟨1, le_rfl, by simp, ?_⟩
      simp only [signedPolyTargets, hw, ↓reduceIte, Nat.cast_one]
    · rintro ⟨i, hi1, -, hEq⟩
      cases hw : w.headD true
      · simp only [signedPolyTargets, hw, Bool.false_eq_true, ↓reduceIte, Nat.cast_one] at hEq
        omega
      · rfl
  have hCeq : emptyOrHeadTrue ∈ CeqP encBits :=
    polyCeqP_eq_ceqp encBits ▸ hPoly
  exact ⟨rfl, rfl, hPoly, hCeq⟩

/-- Accepting-count threshold characterization with a negative binary target on nonmembers. -/
example : emptyOrHeadTrue ∈ CeqP encBits := by
  refine (mem_CeqP_iff_exists_SharpP_eq encBits emptyOrHeadTrue).mpr
    ⟨fun _ => 1, SharpP.one_mem, fun w => if w.headD true then 1 else -1, by fun_prop, fun w => ?_⟩
  change (w.headD true = true) ↔ _
  cases h : w.headD true <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> decide

/-- `NP ⊆ Exp-LWPP` applied to a language containing the empty word. -/
example : emptyOrHeadTrue ∈ ExpLWPP encBits :=
  np_subset_expLWPP encBits (P_subset_NP ⟨fun w => w.headD true, by fun_prop, fun _ => Iff.rfl⟩)

/-- Ordinary-import client check of the `CeqP.Collapse` conditional theorems on `encBits`. -/
example (hsq : ∀ {β : Type} (encB : β ↪ List Bool) (f g : β → ℕ),
    f ∈ SharpP encB → g ∈ SharpP encB →
    ∃ h ∈ SharpP encB, ∀ b, h b = 0 ↔ f b = g b) :
    CeqP encBits = coNP encBits ∧ PH encBits = SigmaP 2 encBits :=
  let ⟨h1, h2⟩ := CeqP_eq_coNP_and_PH_eq_SigmaP_two_of_sharpP_eq_zero_test hsq
  ⟨h1 encBits, h2 encBits⟩

end CslibFrontierTests.CeqPRobustness
