/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FAEST.Challenge
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Algebra
import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Check
import CslibFrontier.Probability.PMF.Uniform

/-!
# Single-shot QuickSilver soundness over FAEST grinding challenges

This module equips `FAEST.Challenge` grinding-accepted `λ`-bit challenges with their exact
bijection `grindingAcceptedEquiv` to `BitString (λ - w_grind)` and proves single-shot
QuickSilver polynomial-check soundness over both accepted challenges (`d / 2 ^ (λ - w_grind)`)
and raw `λ`-bit challenges with grinding rejection (`d / 2 ^ λ`). These single-shot bounds do
not model Fiat–Shamir grinding amplification or state-restoration soundness.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.grindingAcceptedEquiv`: bijection for `FAEST.Challenge` zero suffix.
* `Cslib.Crypto.Protocols.VOLE.instNonemptyGrindingAccepted`: nonemptiness of grinding-accepted
  challenges.

## Main results

* `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_qsCheck_grinding_accepted_le`,
  `Cslib.Crypto.Protocols.VOLE.toOuterMeasure_qsCheck_grinding_raw_le`: single-shot FAEST
  grinding soundness bounds.

## References

* [BaumEtAl2026FAEST]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Probability Cslib.Crypto.FAEST
open scoped ENNReal

section Grinding

/-- Exact bijection between grinding-accepted `λ`-bit challenges
(`FAEST.Challenge.grindingAccepted`) and `BitString (λ - w_grind)`. -/
@[expose] def grindingAcceptedEquiv (p : ChallengeParams) :
    {c : BitString p.securityBits // grindingAccepted p c = true} ≃
      BitString p.nonGrindingBits where
  toFun c j := c.val ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩
  invFun x :=
    ⟨fun idx => if h : idx.val < p.nonGrindingBits then x ⟨idx.val, h⟩ else false, by
      rw [grindingAccepted_eq_true_iff]
      intro j
      have hnot : ¬ p.nonGrindingBits + j.val < p.nonGrindingBits := by omega
      simp [hnot]⟩
  left_inv c := by
    ext idx
    by_cases h : idx.val < p.nonGrindingBits
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hgrind := p.grindingBits_le
      have hidx_lt := idx.isLt
      have hlt : idx.val - p.nonGrindingBits < p.grindingBits := by
        simp only [ChallengeParams.nonGrindingBits] at *
        omega
      have hgc := (grindingAccepted_eq_true_iff p c.val).mp c.property ⟨_, hlt⟩
      have hidx : (⟨p.nonGrindingBits + (idx.val - p.nonGrindingBits), by
          simp only [ChallengeParams.nonGrindingBits] at *
          omega⟩ : Fin p.securityBits) = idx :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
      rw [hidx] at hgc
      exact hgc.symm
  right_inv x := by
    ext j
    simp [j.isLt]

/-- The subset of grinding-accepted `λ`-bit FAEST challenges is nonempty (witnessed by `0`). -/
instance instNonemptyGrindingAccepted (p : ChallengeParams) :
    Nonempty {c : BitString p.securityBits // grindingAccepted p c = true} :=
  ⟨(grindingAcceptedEquiv p).symm (fun _ => false)⟩

variable {F : Type} [Field F]

/-- Single-shot soundness conditioned on uniform accepted FAEST grinding challenges: for any
embedding `ι : BitString (λ - w_grind) ↪ F`, acceptance over uniform accepted challenges has
probability at most `d / 2 ^ (λ - w_grind)`. This is a single-shot uniform-challenge bound, not
Fiat–Shamir grinding amplification. -/
theorem toOuterMeasure_qsCheck_grinding_accepted_le (p : ChallengeParams) {d : ℕ}
    (ι : BitString p.nonGrindingBits ↪ F) {P : Polynomial F} (hdeg : P.natDegree ≤ d)
    (hne : P.coeff d ≠ 0) (a : Fin d → F) :
    (PMF.uniformOfFintype
        {c : BitString p.securityBits // grindingAccepted p c = true}).toOuterMeasure
        {c | P.eval (ι (grindingAcceptedEquiv p c)) =
          qsPolySum d a (ι (grindingAcceptedEquiv p c))} ≤
      (d : ℝ≥0∞) / (2 ^ p.nonGrindingBits : ℝ≥0∞) := by
  have hcard : Fintype.card {c : BitString p.securityBits // grindingAccepted p c = true} =
      2 ^ p.nonGrindingBits := by
    rw [Fintype.card_congr (grindingAcceptedEquiv p), BitString.card]
  simpa only [Equiv.toEmbedding_apply, Function.Embedding.trans_apply, hcard,
    Nat.cast_pow, Nat.cast_ofNat] using
    toOuterMeasure_qsCheck_le_of_embedding ((grindingAcceptedEquiv p).toEmbedding.trans ι)
      hdeg hne a

/-- Single-shot soundness over raw uniform `λ`-bit FAEST challenges (including the trailing
`w_grind` zero-bit check): acceptance has probability at most `d / 2 ^ λ` ([BaumEtAl2026FAEST],
Section 5.5, Figure 5.7; cf. Lemma 10.40 for RBR soundness under FAEST parameters). This models
single-shot verifier rejection, not Fiat–Shamir grinding amplification. -/
theorem toOuterMeasure_qsCheck_grinding_raw_le (p : ChallengeParams) {d : ℕ}
    (ι : BitString p.nonGrindingBits ↪ F) {P : Polynomial F} (hdeg : P.natDegree ≤ d)
    (hne : P.coeff d ≠ 0) (a : Fin d → F) :
    (PMF.uniformOfFintype (BitString p.securityBits)).toOuterMeasure
        {c | ∃ h : grindingAccepted p c = true,
          P.eval (ι (grindingAcceptedEquiv p ⟨c, h⟩)) =
            qsPolySum d a (ι (grindingAcceptedEquiv p ⟨c, h⟩))} ≤
      (d : ℝ≥0∞) / (2 ^ p.securityBits : ℝ≥0∞) := by
  classical
  let proj : BitString p.securityBits → BitString p.nonGrindingBits := fun c j =>
    c ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩
  have hcard_le : (Finset.univ.filter fun c : BitString p.securityBits =>
      ∃ h : grindingAccepted p c = true,
        P.eval (ι (grindingAcceptedEquiv p ⟨c, h⟩)) =
          qsPolySum d a (ι (grindingAcceptedEquiv p ⟨c, h⟩))).card ≤ d := by
    refine (Finset.card_le_card_of_injOn proj (fun c hc => ?_) (fun c₁ hc₁ c₂ hc₂ heq => ?_)).trans
      (card_filter_qsCheck_le ι hdeg hne a)
    · obtain ⟨_, heval⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heval⟩
    · obtain ⟨h₁, _⟩ := (Finset.mem_filter.mp hc₁).2
      obtain ⟨h₂, _⟩ := (Finset.mem_filter.mp hc₂).2
      exact congrArg Subtype.val <| (grindingAcceptedEquiv p).injective (a₁ := ⟨c₁, h₁⟩)
        (a₂ := ⟨c₂, h₂⟩) heq
  rw [PMF.toOuterMeasure_uniformOfFintype, BitString.card, div_eq_mul_inv]
  gcongr
  · exact_mod_cast hcard_le
  · norm_num [Nat.cast_pow]

end Grinding

end Cslib.Crypto.Protocols.VOLE
