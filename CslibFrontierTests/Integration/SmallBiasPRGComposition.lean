/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.BranchingProgram.ForbesKelleyPRG.WidthTwo
import CslibFrontier.Probability.SmallBias.Fooling
import CslibFrontier.Probability.SmallBias.Powering
import Mathlib.Tactic.NormNum

/-!
# Cross-area stress test: Small-bias Powering PRG → Width-2 ROBPs & PRG advantage

Composes the non-uniform Alon–Goldreich–Håstad–Peralta powering small-bias generator
(`Probability.SmallBias.Powering`) with order-invariant width-2 read-once branching program
fooling (`Computability.BranchingProgram.ForbesKelleyPRG.WidthTwo`) and deterministic PRG
advantage (`Probability.SmallBias.Fooling` / `Crypto.PRG.Generator`), instantiated on a strictly
stretching (`18 → 19` bits) non-uniform generator with concrete bound `0 < 171 / 256 < 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Integration.SmallBiasPRGComposition

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Probability Finset

theorem outputDist_ne_uniformOfFintype_of_lt {s L : ℕ} (hsL : s < L)
    (G : Crypto.PRG.Generator (BitString s) (BitString L)) :
    G.outputDist ≠ PMF.uniformOfFintype (BitString L) ∧ #(univ.image G) ≤ 2 ^ s := by
  refine ⟨fun heq => ?_, (card_image_le (f := G)).trans_eq (by rw [card_univ, BitString.card])⟩
  have hsurj : Function.Surjective G := fun y => by
    have hy : y ∈ G.outputDist.support := by
      rw [heq]
      simp
    rw [Crypto.PRG.Generator.outputDist, PMF.support_map] at hy
    obtain ⟨x, _, hx⟩ := hy
    exact ⟨x, hx⟩
  have hle := Fintype.card_le_of_surjective G hsurj
  simp only [BitString.card] at hle
  exact not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hsL) hle

theorem poweringBits_fools_and_advantage_widthTwo_evalPerm {F : Type*} [Field F] {m : ℕ}
    (bits : F ≃+ BitString m) (L : ℕ) {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ 2) (P : ReadOnceProgram L State Bool)
    (π : Equiv.Perm (Fin L)) :
    let G : Crypto.PRG.Generator (BitString (2 * m)) (BitString L) := ⟨poweringBits bits L⟩
    Fools G.outputDist ((L : ℝ) * (((L - 1 : ℕ) : ℝ) / 2 ^ m))
        (fun x => bitVal ℝ (P.evalPerm π x)) ∧
      G.advantage (fun x => PMF.pure (P.evalPerm π x)) ≤
        (L : ℝ) * (((L - 1 : ℕ) : ℝ) / 2 ^ m) := by
  intro G
  have hfools : Fools G.outputDist ((L : ℝ) * (((L - 1 : ℕ) : ℝ) / 2 ^ m))
      (fun x => bitVal ℝ (P.evalPerm π x)) :=
    isSmallBias_fools_widthTwo_evalPerm (by positivity) (isSmallBias_poweringBits bits L)
      hState P π
  exact ⟨hfools, (advantage_pure_le_iff_fools G (P.evalPerm π) _).mpr hfools⟩

/-- Concrete strictly stretching (`18 → 19` bits) non-uniform small-bias powering PRG fooling a
non-constant width-2 parity ROBP under a nontrivial coordinate permutation `Equiv.swap 0 18` with
explicit non-trivial bound `0 < 171 / 256 < 1`. -/
example :
    ∃ g : BitString 18 → BitString 19,
      let G : Crypto.PRG.Generator (BitString 18) (BitString 19) := ⟨g⟩
      let P : ReadOnceProgram 19 (Fin 2) Bool :=
        { start := 0
          step := fun _ st b => if b then 1 - st else st
          accept := fun st => decide (st = 1) }
      let π : Equiv.Perm (Fin 19) := Equiv.swap 0 ⟨18, by decide⟩
      G.outputDist ≠ PMF.uniformOfFintype (BitString 19) ∧
        #(univ.image G) ≤ 2 ^ 18 ∧
        P.evalPerm π (fun _ => false) ≠ P.evalPerm π (fun i => decide (i = 0)) ∧
        Fools G.outputDist (171 / 256) (fun x => bitVal ℝ (P.evalPerm π x)) ∧
        G.advantage (fun x => PMF.pure (P.evalPerm π x)) ≤ 171 / 256 := by
  obtain ⟨g, hg⟩ := exists_isSmallBias_uniformOfFintype_map 19 (m := 9) (by decide)
  refine ⟨g, ?_⟩
  intro G P π
  have hnonunif := outputDist_ne_uniformOfFintype_of_lt (by decide : 18 < 19) G
  have hnonconst : P.evalPerm π (fun _ => false) ≠ P.evalPerm π (fun i => decide (i = 0)) := by
    decide
  have hfools : Fools G.outputDist (171 / 256) (fun x => bitVal ℝ (P.evalPerm π x)) := by
    have h := isSmallBias_fools_widthTwo_evalPerm (State := Fin 2)
      (by positivity) hg (by decide) P π
    exact h.mono (by norm_num)
  exact ⟨hnonunif.1, hnonunif.2, hnonconst, hfools,
    (advantage_pure_le_iff_fools G (P.evalPerm π) (171 / 256)).mpr hfools⟩

end CslibFrontierTests.Integration.SmallBiasPRGComposition
