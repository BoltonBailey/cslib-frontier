/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Computational
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Verifier
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Guessing
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.ProofOfKnowledge
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security, soundness, and sharpness for efficient Sigma protocols

This module develops concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds,
concrete-to-asymptotic recovery, and tight impossibility/separation attacks for word-encoded and
uniform strict PPT Sigma protocols (`CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient` and
`CslibFrontier.Crypto.Protocols.SigmaProtocol.Computational`):

1. **Word-level transcript indistinguishability (`Game.IndistinguishableWithin`):**
   - `wordTranscriptRealGame`, `wordTranscriptSimGame`: concrete distinguishing games between an
     encoded honest transcript `(P i).transcript x y c` and a word simulator program
     `program (i, enc.statement i y, enc.challenge i c)`.
   - `wordTranscript_advantage_le`, `wordTranscript_indistinguishableWithin`,
     `wordTranscript_indistinguishableWithin_of_simulator`: concrete advantage and
     `Game.IndistinguishableWithin` bounds over arbitrary `{Within}` (with `program` independent
     of witness, statement, challenge, `Within`, and `ε`).
2. **Concrete Attack Game 20.4 (`chvzkRealGame`, `chvzkSimGame`) and asymptotic recovery:**
   - `chvzk_indistinguishableWithin`, `EfficientSpecialHVZK.exists_chvzk_indistinguishableWithin`:
     concrete Attack Game 20.4 `IndistinguishableWithin` bounds over arbitrary `{Within}` (with
     `sim` independent of adversary state type `σ`, `setup`, `Within`, and `ε`).
   - `chvzk_computationalSpecialHVZK_of_indistinguishableWithin`: generic concrete-to-asymptotic
     recovery of `ComputationalSpecialHVZK` ([BonehShoup2023], Definition 20.6) from
     `IndistinguishableWithin` along polynomial resource schedules. For computational
     (non-statistical) bounds, any concrete `Within` instantiated here must also bound encoded
     machine description size (control-state count and work-tape / transition-table size, `#5285`).
3. **Guessing sharpness and certified PPT word-prover soundness (`Game.SuccWithin`):**
   - `impersonationDirectGame`, `familyGuessingImpersonator`,
     `inv_card_le_succProbability_impersonationDirectGame`,
     `not_impersonationDirectGame_succWithin_lt_inv_card`: concrete `(M : ℝ≥0)⁻¹` guessing
     soundness lower bound and refutation over arbitrary `{Within}`.
   - `wordGuessingProver`, `isPPT_wordGuessingProver`, `wordAcceptanceGame`,
     `one_sub_div_card_le_wordAcceptanceGame`, `one_sub_div_card_le_bind_wordAcceptanceGame`,
     `not_wordAcceptanceGame_succWithin_lt_one_sub_div_card`,
     `wordAcceptanceGame_wordGuessingProver_eq_inv_card`,
     `succWithin_wordAcceptanceGame_of_not_exists`: certified `MaliciousProver.IsPPT`
     word-level guessing sharpness lower bounds, `(1 - errBound) / |C i|` refutations, exact
     equality sharpness, and direct special-soundness witnessless statistical upper bounds.
4. **Broken-simulator and witness-leakage separations (with PPT predicate adversary):**
   - `not_wordTranscript_indistinguishableWithin_of_eq`: `1`-advantage word-transcript
     distinguishing separations over arbitrary `{Within}` admitting a point-equality distinguisher.
   - `conversationPredAdversary`, `isPPT_conversationPredAdversary`,
     `advantage_chvzk_conversationPred_eq_one`: uniform strict PPT Attack Game 20.4 separation
     adversary running a deterministic polynomial-time word predicate on `(i, tWord, cWord, zWord)`.
   - `not_chvzk_indistinguishableWithin_of_conversationPred`,
     `not_chvzk_indistinguishableWithin_of_rejecting_sim`,
     `advantage_chvzk_witnessLeak_sum_ge_one`, `not_chvzk_indistinguishableWithin_of_witnessLeak`:
     `1`-advantage conversation-predicate / rejecting-simulator and `≥ 1/2` witness-leakage
     separations over arbitrary `setup : ℕ → PMF I` and `{Within}` admitting
     `conversationPredAdversary`.

## Main definitions

* `Cslib.Crypto.Protocols.SigmaProtocol.wordTranscriptRealGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.wordTranscriptSimGame`: concrete word-transcript
  indistinguishability games.
* `Cslib.Crypto.Protocols.SigmaProtocol.impersonationDirectGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.familyGuessingImpersonator`,
  `Cslib.Crypto.Protocols.SigmaProtocol.wordAcceptanceGame`: concrete direct-impersonation and
  word-acceptance games.
* `Cslib.Crypto.Protocols.SigmaProtocol.wordGuessingProver`: certified strict PPT `MaliciousProver`
  built from a uniform strict PPT word simulator and challenge sampler.
* `Cslib.Crypto.Protocols.SigmaProtocol.conversationPredAdversary`: certified strict PPT Attack
  Game 20.4 predicate separation adversary on encoded conversations.

## Main results

* `Cslib.Crypto.Protocols.SigmaProtocol.wordTranscript_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SigmaProtocol.wordTranscript_indistinguishableWithin_of_simulator`:
  concrete word-level transcript indistinguishability over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.SigmaProtocol.chvzk_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SigmaProtocol.EfficientSpecialHVZK.exists_chvzk_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SigmaProtocol.chvzk_computationalSpecialHVZK_of_indistinguishableWithin`:
  concrete Attack Game 20.4 bounds and asymptotic `ComputationalSpecialHVZK` recovery.
* `Cslib.Crypto.Protocols.SigmaProtocol.not_impersonationDirectGame_succWithin_lt_inv_card`,
  `Cslib.Crypto.Protocols.SigmaProtocol.one_sub_div_card_le_wordAcceptanceGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.one_sub_div_card_le_bind_wordAcceptanceGame`,
  `Cslib.Crypto.Protocols.SigmaProtocol.wordAcceptanceGame_wordGuessingProver_eq_inv_card`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_wordAcceptanceGame_succWithin_lt_one_sub_div_card`,
  `Cslib.Crypto.Protocols.SigmaProtocol.succWithin_wordAcceptanceGame_of_not_exists`:
  concrete guessing sharpness lower bounds (`(1 - errBound) / |C i|`), exactness identities,
  and witnessless statistical `Game.SuccWithin` soundness bounds from `SpecialSoundness`.
* `Cslib.Crypto.Protocols.SigmaProtocol.not_wordTranscript_indistinguishableWithin_of_eq`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_chvzk_indistinguishableWithin_of_conversationPred`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_chvzk_indistinguishableWithin_of_rejecting_sim`,
  `Cslib.Crypto.Protocols.SigmaProtocol.not_chvzk_indistinguishableWithin_of_witnessLeak`:
  concrete broken-simulator and witness-leakage separations (`conversationPredAdversary`
  certified strict PPT).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Definitions 2.8, 2.9, 19.5, 20.6 and Exercise 19.7.
-/

public section

namespace Cslib.Crypto.Protocols.SigmaProtocol

open Probability Turing.MultiTapeTM Interactive
open scoped ENNReal NNReal

section WordTranscript

variable {I : Type} {X Y T C Z : I → Type}

/-- Concrete word-level honest-transcript game: sample `(t, z) ← (P i).transcript x y c` and run
`D n` on the framed bit encoding `encProd encBits encBits (enc.commitment i t, enc.response i z)` of
the commitment and response words. -/
@[expose] noncomputable def wordTranscriptRealGame
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)) (enc : Encoding I Y T C Z)
    (i : I) (x : X i) (y : Y i) (c : C i) (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    Game := do
  let tz ← (P i).transcript x y c
  ProbComp.eval (D n (encProd encBits encBits (enc.commitment i tz.1, enc.response i tz.2)))

/-- Concrete word-level simulated-transcript game: run `program (i, enc.statement i y,
enc.challenge i c)` and pass the framed encoded word `encProd encBits encBits w` to `D n`. -/
@[expose] noncomputable def wordTranscriptSimGame
    (program : I × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (enc : Encoding I Y T C Z) (i : I) (y : Y i) (c : C i)
    (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game := do
  let w ← ProbComp.eval (program (i, enc.statement i y, enc.challenge i c))
  ProbComp.eval (D n (encProd encBits encBits w))

/-- Statistical distance between `(P i).transcript x y c` and `program` transfers directly to
word-transcript distinguishing advantage against any (possibly unbounded) distinguisher `D`. -/
theorem wordTranscript_advantage_le {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {program : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (hS : (P i).SpecialHVZK (R i) (simulate i))
    (hword : WordSimulatorRealizedBy enc simulate program δ)
    {x : X i} {y : Y i} (hxy : R i x y) (c : C i)
    {ε : ℝ≥0} (hδ : δ i ≤ ε) (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) :
    Game.advantage (wordTranscriptRealGame P enc i x y c D n)
      (wordTranscriptSimGame program enc i y c D n) ≤ ε := by
  have hreal : wordTranscriptRealGame P enc i x y c D n =
      ((simulate i y c).map (Prod.map (enc.commitment i) (enc.response i))).bind
        fun w => ProbComp.eval (D n (encProd encBits encBits w)) := by
    simp only [pmf_norm, wordTranscriptRealGame, hS.transcript_eq x y hxy c]
    rfl
  rw [hreal]
  exact Game.advantage_bind_le_of_closeTo ((hword i y c).mono hδ) _

/-- Concrete word-transcript `Game.IndistinguishableWithin` over arbitrary `{Within}`. -/
theorem wordTranscript_indistinguishableWithin {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {program : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (hS : (P i).SpecialHVZK (R i) (simulate i))
    (hword : WordSimulatorRealizedBy enc simulate program δ)
    {x : X i} {y : Y i} (hxy : R i x y) (c : C i)
    (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (hδ : ∀ n r, δ i ≤ ε n r) :
    Game.IndistinguishableWithin (wordTranscriptRealGame P enc i x y c)
      (wordTranscriptSimGame program enc i y c) Within ε :=
  fun n r D _ => wordTranscript_advantage_le hS hword hxy c (hδ n r) D n

/-- Every uniform strict PPT typed simulator `sim` realizing `simulate` up to `δ` yields a uniform
strict PPT word program realizing `(P i).transcript` in `Game.IndistinguishableWithin` for all
valid `(x, y)`, challenges `c`, resource predicates `Within`, and `ε ≥ δ i`. -/
theorem wordTranscript_indistinguishableWithin_of_simulator {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)} {sim : Simulator I Y T C Z} {δ : I → ℝ≥0∞}
    {i : I} (hS : (P i).SpecialHVZK (R i) (simulate i))
    (hppt : Simulator.IsPPT enc sim) (hreal : SimulatorRealizedBy simulate sim δ) :
    ∃ program : I × List Bool × List Bool → ProbComp (List Bool × List Bool),
      IsPPTOn (encSimulatorWordInput enc.index) (encProd encBits encBits) program ∧
      ∀ {x : X i} {y : Y i}, R i x y → ∀ (c : C i)
        (Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop)
        (ε : ℕ → Resource → ℝ≥0), (∀ n r, δ i ≤ ε n r) →
        Game.IndistinguishableWithin (wordTranscriptRealGame P enc i x y c)
          (wordTranscriptSimGame program enc i y c) Within ε := by
  obtain ⟨program, hprog, hword⟩ := hreal.exists_word hppt
  exact ⟨program, hprog, fun hxy c Within ε hδ =>
    wordTranscript_indistinguishableWithin hS hword hxy c Within ε hδ⟩

end WordTranscript

section ConcreteCHVZK

variable {I : Type} {X Y T C Z : I → Type}

/-- Concrete Attack Game 20.4 `IndistinguishableWithin` over arbitrary `{Within}` from a
statistical simulator realization `SimulatorRealizedBy simulate sim δ`. -/
theorem chvzk_indistinguishableWithin {σ : Type} {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {setup : ℕ → PMF I}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)} {sim : Simulator I Y T C Z} {δ : I → ℝ≥0∞}
    (hS : ∀ i, (P i).SpecialHVZK (R i) (simulate i))
    (hreal : SimulatorRealizedBy simulate sim δ)
    (Within : ℕ → Resource → CHVZKAdversary I X Y T C Z σ → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hδ : ∀ n r, ∀ i ∈ (setup n).support, δ i ≤ ε n r) :
    Game.IndistinguishableWithin (chvzkRealGame P R setup (σ := σ))
      (chvzkSimGame R setup sim (σ := σ)) Within ε :=
  fun n r A _ => hreal.advantage_chvzkGame_le hS (hδ n r) A

/-- Every `EfficientSpecialHVZK` protocol yields a strict PPT simulator with concrete
`Game.IndistinguishableWithin` security in Attack Game 20.4 uniformly across all adversary state
types `σ`, setup distributions `setup`, resource predicates `Within`, and `ε ≥ δ i`. -/
theorem EfficientSpecialHVZK.exists_chvzk_indistinguishableWithin {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)} {δ : I → ℝ≥0∞}
    (h : EfficientSpecialHVZK P R enc simulate δ) :
    ∃ sim : Simulator I Y T C Z, Simulator.IsPPT enc sim ∧
      (∀ i y c, 1 - δ i ≤
        (ProbComp.eval (sim i y c)).toOuterMeasure {tz | (P i).Accepts y tz.1 c tz.2}) ∧
      ∀ {σ : Type} (setup : ℕ → PMF I)
        (Within : ℕ → Resource → CHVZKAdversary I X Y T C Z σ → Prop)
        (ε : ℕ → Resource → ℝ≥0), (∀ n r, ∀ i ∈ (setup n).support, δ i ≤ ε n r) →
        Game.IndistinguishableWithin (chvzkRealGame P R setup (σ := σ))
          (chvzkSimGame R setup sim (σ := σ)) Within ε := by
  obtain ⟨sim, hppt, hreal⟩ := h.realized
  exact ⟨sim, hppt, hreal.one_sub_le_accepts h.specialHVZK, fun setup Within ε hδ =>
    chvzk_indistinguishableWithin h.specialHVZK hreal Within ε hδ⟩

/-- **Concrete-to-asymptotic recovery of `ComputationalSpecialHVZK`** ([BonehShoup2023],
Definition 20.6): concrete `Game.IndistinguishableWithin` security in Attack Game 20.4 across
polynomial resource schedules recovers asymptotic `ComputationalSpecialHVZK`. To avoid statistical
collapse in non-statistical regimes, a concrete computational `Within` must bound encoded machine
description size (control-state count and work-tape / transition-table size, `#5285`). -/
theorem chvzk_computationalSpecialHVZK_of_indistinguishableWithin
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z} {encW : ∀ i, X i ↪ List Bool}
    {setup : ℕ → PMF I} {sim : Simulator I Y T C Z} {δ : I → ℝ≥0∞}
    (hppt : Simulator.IsPPT enc sim)
    (hacc : ∀ i y c, 1 - δ i ≤
      (ProbComp.eval (sim i y c)).toOuterMeasure {tz | (P i).Accepts y tz.1 c tz.2})
    {Resource : Type*}
    (Within : ∀ {τ : Type}, (τ ↪ List Bool) → ℕ → Resource → CHVZKAdversary I X Y T C Z τ → Prop)
    (PolyResource : (ℕ → Resource) → Prop)
    (ε : ℕ → Resource → ℝ≥0)
    (hbound : ∀ {τ : Type} (encτ : τ ↪ List Bool),
      Game.IndistinguishableWithin (chvzkRealGame P R setup (σ := τ))
        (chvzkSimGame R setup sim (σ := τ)) (Within encτ) ε)
    (hsched : ∀ {τ : Type} (encτ : τ ↪ List Bool) (A : CHVZKAdversary I X Y T C Z τ),
      CHVZKAdversary.IsPPT enc encW encτ A →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within encτ n (r n) A)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    ComputationalSpecialHVZK P R enc encW setup sim δ where
  ppt := hppt
  accepts := hacc
  indistinguishable encτ :=
    (hbound encτ).indistinguishable PolyResource
      (fun A hA =>
        let ⟨r, hr, hw⟩ := hsched encτ A hA
        ⟨r, hr, Filter.Eventually.of_forall hw⟩)
      hneg

end ConcreteCHVZK

section Guessing

variable {I : Type} {X Y T C Z : I → Type}

/-- Indexed family direct-impersonation experiment: sample `i ← setup n` and run `(P i).directAttack
(keyGen i) (A n i)`. -/
@[expose] noncomputable def impersonationDirectGame
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (keyGen : ∀ i, PMF (X i × Y i)) (setup : ℕ → PMF I)
    (A : ℕ → (i : I) → Impersonator (Y i) (T i) (C i) (Z i)) (n : ℕ) : Game := do
  let i ← setup n
  (P i).directAttack (keyGen i) (A n i)

/-- Family wrapper lifting a per-index accepting simulator `simulate i` to the direct guessing
impersonator `guessingImpersonator (simulate i)`. -/
@[expose] noncomputable def familyGuessingImpersonator
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (simulate : ∀ i, Y i → C i → PMF (T i × Z i)) :
    ℕ → (i : I) → Impersonator (Y i) (T i) (C i) (Z i) :=
  fun _ i => guessingImpersonator (simulate i)

/-- **Uniform `(M : ℝ≥0)⁻¹` guessing lower bound** across `setup n` whenever every index `i` in
`(setup n).support` has challenge space cardinality at most `M`. -/
theorem inv_card_le_succProbability_impersonationDirectGame
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (keyGen : ∀ i, PMF (X i × Y i)) (setup : ℕ → PMF I)
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {n M : ℕ}
    (hsim : ∀ i ∈ (setup n).support, ∀ y c, ∀ tz ∈ (simulate i y c).support,
      (P i).Accepts y tz.1 c tz.2)
    (hM : ∀ i ∈ (setup n).support, Fintype.card (C i) ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability
      (impersonationDirectGame P keyGen setup (familyGuessingImpersonator simulate) n) := by
  obtain ⟨i₀, hi₀⟩ := (setup n).support_nonempty
  have hMpos : 0 < M := lt_of_lt_of_le Fintype.card_pos (hM i₀ hi₀)
  have hpos : ∀ i ∈ (setup n).support, (M : ℝ≥0∞)⁻¹ ≤
      (P i).directAttack (keyGen i) (guessingImpersonator (simulate i)) true := by
    intro i hi
    have hcard := inv_card_le_succProbability_directAttack_guessingImpersonator (P i)
      (hsim i hi) (keyGen i)
    have hcoe : (Fintype.card (C i) : ℝ≥0∞)⁻¹ ≤
        (P i).directAttack (keyGen i) (guessingImpersonator (simulate i)) true := by
      ennreal_to_nnreal [Game.succProbability] using hcard
    refine le_trans ?_ hcoe
    rw [ENNReal.inv_le_inv]
    exact_mod_cast hM i hi
  have hbind : (M : ℝ≥0∞)⁻¹ ≤
      (impersonationDirectGame P keyGen setup (familyGuessingImpersonator simulate) n) true := by
    simp only [impersonationDirectGame, familyGuessingImpersonator, PMF.monad_bind_eq_bind]
    exact Probability.PMF.le_bind_apply_on_support _ hpos
  ennreal_to_nnreal [Game.succProbability] using hbind

/-- Concrete **`(M : ℝ≥0)⁻¹` guessing soundness sharpness refutation** over arbitrary `{Within}`:
no `SuccWithin` bound strictly below `(M : ℝ≥0)⁻¹` can hold when `Within` admits
`familyGuessingImpersonator simulate`. -/
theorem not_impersonationDirectGame_succWithin_lt_inv_card {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (keyGen : ∀ i, PMF (X i × Y i)) (setup : ℕ → PMF I)
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {Within : ℕ → Resource → (ℕ → (i : I) → Impersonator (Y i) (T i) (C i) (Z i)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ M : ℕ} {r : Resource}
    (hsim : ∀ i ∈ (setup κ).support, ∀ y c, ∀ tz ∈ (simulate i y c).support,
      (P i).Accepts y tz.1 c tz.2)
    (hM : ∀ i ∈ (setup κ).support, Fintype.card (C i) ≤ M)
    (hA : Within κ r (familyGuessingImpersonator simulate)) (hlt : ε κ r < (M : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (impersonationDirectGame P keyGen setup) Within ε := fun h =>
  not_lt_of_ge ((inv_card_le_succProbability_impersonationDirectGame keyGen setup hsim hM).trans
    (h κ r _ hA)) hlt

/-- Certified word-level guessing prover (`MaliciousProver I`): samples an encoded challenge
word `c ← enc.challenge i <$> sampleChallenge i` and runs the word simulator `wordSim (i, y, c)`
without using any witness; responds with the simulated response regardless of the verifier's
challenge. -/
@[expose] def wordGuessingProver (enc : Encoding I Y T C Z)
    (sampleChallenge : ∀ i, ProbComp (C i))
    (wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    MaliciousProver I where
  commit i y := do
    let c ← enc.challenge i <$> sampleChallenge i
    wordSim (i, y, c)
  respond _ z _ := pure z

/-- **`wordGuessingProver` is uniform strict PPT** whenever `sampleChallenge` writes encoded
challenges in uniform strict PPT and `wordSim` is uniform strict PPT on
`encSimulatorWordInput enc.index`. -/
theorem isPPT_wordGuessingProver {enc : Encoding I Y T C Z}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)}
    (hchall : IsPPTOn enc.index encBits fun i => enc.challenge i <$> sampleChallenge i)
    (hsim : IsPPTOn (encSimulatorWordInput enc.index) (encProd encBits encBits) wordSim) :
    (wordGuessingProver enc sampleChallenge wordSim).IsPPT enc.index where
  commit := by realize_ppt [wordGuessingProver]
  respond := by realize_ppt [wordGuessingProver]

/-- Concrete word-acceptance experiment against the honest uniform verifier at `(i, y)`. -/
@[expose] noncomputable def wordAcceptanceGame
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i))
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] (enc : Encoding I Y T C Z)
    (i : I) (y : Y i) (A : MaliciousProver I) (_ : ℕ) : Game :=
  acceptanceGame P enc A i y (PMF.uniformOfFintype (C i))

private theorem wordAcceptanceGame_wordGuessingProver_eq [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)) (enc : Encoding I Y T C Z)
    (sampleChallenge : ∀ i, ProbComp (C i))
    (wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (i : I) (y : Y i) (n : ℕ) :
    wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n =
      open Classical in
      (ProbComp.eval (sampleChallenge i)).bind fun c₀ =>
        (ProbComp.eval (wordSim (i, enc.statement i y, enc.challenge i c₀))).bind fun tz =>
          (PMF.uniformOfFintype (C i)).bind fun c =>
            PMF.pure (decide (AcceptsWord P enc i y tz.1 c tz.2)) := by
  classical
  simp only [pmf_norm, wordAcceptanceGame, acceptanceGame, wordGuessingProver]

private theorem one_sub_div_card_le_wordAcceptanceGame_true
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (y : Y i)
    (hsim : ∀ c ∈ (ProbComp.eval (sampleChallenge i)).support,
      ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {errBound : ℝ≥0} (hδ : δ i ≤ errBound) (n : ℕ) :
    ((1 - errBound : ℝ≥0) : ℝ≥0∞) / (Fintype.card (C i) : ℝ≥0∞) ≤
      wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n true := by
  classical
  simp only [wordAcceptanceGame, acceptanceGame, wordGuessingProver, pmf_norm]
  refine Probability.PMF.le_bind_apply_on_support _ fun c₀ hc₀ => ?_
  rw [PMF.bind_comm]
  have hsingle : ((1 - errBound : ℝ≥0) : ℝ≥0∞) ≤
      ((ProbComp.eval (wordSim (i, enc.statement i y, enc.challenge i c₀))).bind fun tz =>
        PMF.pure (decide (AcceptsWord P enc i y tz.1 c₀ tz.2))) true := by
    let event : List Bool × List Bool → Game := fun tz =>
      PMF.pure (decide (AcceptsWord P enc i y tz.1 c₀ tz.2))
    have hideal_eq : ((simulate i y c₀).map
        (Prod.map (enc.commitment i) (enc.response i))).bind event = PMF.pure true := by
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun tz htz => ?_
      obtain ⟨⟨t, z⟩, htz₀, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp htz
      simp [event, show AcceptsWord P enc i y (enc.commitment i t) c₀ (enc.response i z) from
        ⟨t, z, rfl, rfl, hsim c₀ hc₀ (t, z) htz₀⟩]
    have h1 := (((hword i y c₀).mono hδ).bind_left event) {true}
    simp only [PMF.toOuterMeasure_apply_singleton, hideal_eq, PMF.pure_apply_self] at h1
    rw [ENNReal.coe_sub]
    exact tsub_le_iff_right.mpr h1
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ c₀)
  rw [PMF.uniformOfFintype_apply, div_eq_mul_inv, mul_comm]
  exact mul_le_mul' le_rfl hsingle

/-- Sharper fixed-statement guessing lower bound: under `WordSimulatorRealizedBy` with bound
`errBound` and simulator acceptance on `sampleChallenge i`'s support, `wordGuessingProver`
succeeds in `wordAcceptanceGame` with probability at least
`(1 - errBound) / Fintype.card (C i)`. -/
theorem one_sub_div_card_le_wordAcceptanceGame
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (y : Y i)
    (hsim : ∀ c ∈ (ProbComp.eval (sampleChallenge i)).support,
      ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {errBound : ℝ≥0} (hδ : δ i ≤ errBound) (n : ℕ) :
    (1 - errBound) / Fintype.card (C i) ≤ Game.succProbability
      (wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n) := by
  ennreal_to_nnreal [Game.succProbability] using
    one_sub_div_card_le_wordAcceptanceGame_true y hsim hword hδ n

/-- Statement-distribution averaged `(1 - errBound) / Fintype.card (C i)` guessing lower bound
over `μ : PMF (Y i)` for `wordGuessingProver`. -/
theorem one_sub_div_card_le_bind_wordAcceptanceGame
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (μ : PMF (Y i))
    (hsim : ∀ y ∈ μ.support, ∀ c ∈ (ProbComp.eval (sampleChallenge i)).support,
      ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {errBound : ℝ≥0} (hδ : δ i ≤ errBound) (n : ℕ) :
    (1 - errBound) / Fintype.card (C i) ≤ Game.succProbability
      (μ.bind fun y =>
        wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n) := by
  ennreal_to_nnreal [Game.succProbability] using
    Probability.PMF.le_bind_apply_on_support _ fun y hy =>
      one_sub_div_card_le_wordAcceptanceGame_true y (hsim y hy) hword hδ n

/-- Concrete `Game.SuccWithin` refutation strictly below `(1 - errBound) / Fintype.card (C i)`
using the certified strict PPT `wordGuessingProver` over arbitrary `{Within}`. -/
theorem not_wordAcceptanceGame_succWithin_lt_one_sub_div_card {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {δ : I → ℝ≥0∞}
    {i : I} (y : Y i)
    (hsim : ∀ c ∈ (ProbComp.eval (sampleChallenge i)).support,
      ∀ tz ∈ (simulate i y c).support, (P i).Accepts y tz.1 c tz.2)
    (hword : WordSimulatorRealizedBy enc simulate wordSim δ)
    {errBound : ℝ≥0} (hδ : δ i ≤ errBound)
    {Within : ℕ → Resource → MaliciousProver I → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hA : Within κ r (wordGuessingProver enc sampleChallenge wordSim))
    (hlt : ε κ r < (1 - errBound) / Fintype.card (C i)) :
    ¬ Game.SuccWithin (wordAcceptanceGame P enc i y) Within ε := fun h =>
  not_lt_of_ge ((one_sub_div_card_le_wordAcceptanceGame y hsim hword hδ κ).trans
    (h κ r _ hA)) hlt

/-- Witnessless statistical soundness upper bound for arbitrary provers: when `y` has no witness
under `R`, `(P i).SpecialSoundness R extract` ensures that every `MaliciousProver` succeeds in
`wordAcceptanceGame P enc i y` with probability at most `(Fintype.card (C i) : ℝ≥0)⁻¹`. -/
theorem succWithin_wordAcceptanceGame_of_not_exists {Resource : Type*} {W : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z} {i : I}
    {R : W → Y i → Prop} {extract : Y i → T i → C i → Z i → C i → Z i → W}
    (hsound : (P i).SpecialSoundness R extract) (y : Y i) (hno : ∀ x, ¬ R x y)
    (Within : ℕ → Resource → MaliciousProver I → Prop) :
    Game.SuccWithin (wordAcceptanceGame P enc i y) Within
      (fun _ _ => (Fintype.card (C i) : ℝ≥0)⁻¹) := by
  classical
  intro _ _ A _
  have hne : (Fintype.card (C i) : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, ENNReal.coe_inv hne,
    ENNReal.coe_natCast]
  simp only [wordAcceptanceGame, acceptanceGame, pmf_norm]
  refine Probability.PMF.bind_apply_le_on_support _ fun ⟨t, s⟩ _ => ?_
  rw [PMF.bind_apply, tsum_fintype]
  let E : Finset (C i) :=
    Finset.univ.filter fun c => ∃ t' z', enc.commitment i t' = t ∧ (P i).Accepts y t' c z'
  have hterm : ∀ c : C i,
      (PMF.uniformOfFintype (C i)) c *
        ((ProbComp.eval (A.respond i s (enc.challenge i c))).bind fun z =>
          PMF.pure (decide (AcceptsWord P enc i y t c z))) true ≤
        if c ∈ E then (Fintype.card (C i) : ℝ≥0∞)⁻¹ else 0 := by
    intro c
    rw [PMF.uniformOfFintype_apply]
    by_cases hc : c ∈ E
    · simp only [hc, ↓reduceIte]
      exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
    · simp only [hc, ↓reduceIte]
      have hzero : ∀ z, ¬ AcceptsWord P enc i y t c z := fun z ⟨t', z', ht', _, ha'⟩ =>
        hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, t', z', ht', ha'⟩)
      have hinner : ((ProbComp.eval (A.respond i s (enc.challenge i c))).bind fun z =>
          PMF.pure (decide (AcceptsWord P enc i y t c z))) true ≤ 0 :=
        Probability.PMF.bind_apply_le_on_support _ fun z _ => by simp [hzero z]
      exact (mul_le_mul' le_rfl hinner).trans_eq (mul_zero _)
  have hcard : E.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
    by_contra hcne
    obtain ⟨t₁, z₁, ht₁, ha₁⟩ := (Finset.mem_filter.mp hc₁).2
    obtain ⟨t₂, z₂, ht₂, ha₂⟩ := (Finset.mem_filter.mp hc₂).2
    have hteq : t₁ = t₂ := (enc.commitment i).injective (ht₁.trans ht₂.symm)
    obtain ⟨x, hx⟩ := hsound.exists_witness hcne (hteq ▸ ha₁) ha₂
    exact hno x hx
  calc ∑ c : C i, (PMF.uniformOfFintype (C i)) c *
        ((ProbComp.eval (A.respond i s (enc.challenge i c))).bind fun z =>
          PMF.pure (decide (AcceptsWord P enc i y t c z))) true
    _ ≤ ∑ c : C i, if c ∈ E then (Fintype.card (C i) : ℝ≥0∞)⁻¹ else 0 :=
        Finset.sum_le_sum fun c _ => hterm c
    _ = (E.card : ℝ≥0∞) * (Fintype.card (C i) : ℝ≥0∞)⁻¹ := by
        simp [Finset.sum_ite_mem]
    _ ≤ (1 : ℕ) * (Fintype.card (C i) : ℝ≥0∞)⁻¹ := by gcongr
    _ = (Fintype.card (C i) : ℝ≥0∞)⁻¹ := by simp

/-- **Exact `(Fintype.card (C i) : ℝ≥0)⁻¹` sharpness equality** on the certified strict PPT prover
`wordGuessingProver`: when `wordSim` matches `simulate` on
`(ProbComp.eval (sampleChallenge i)).support` and `simulate i y c₀` only generates `(t, z)` accepted
at challenge `c₀`, `wordAcceptanceGame` succeeds with probability *equal* to
`(Fintype.card (C i) : ℝ≥0)⁻¹`. -/
theorem wordAcceptanceGame_wordGuessingProver_eq_inv_card
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)] {enc : Encoding I Y T C Z}
    {simulate : ∀ i, Y i → C i → PMF (T i × Z i)}
    {sampleChallenge : ∀ i, ProbComp (C i)}
    {wordSim : I × List Bool × List Bool → ProbComp (List Bool × List Bool)} {i : I} {y : Y i}
    (hexact : ∀ c₀ ∈ (ProbComp.eval (sampleChallenge i)).support,
      ProbComp.eval (wordSim (i, enc.statement i y, enc.challenge i c₀)) =
        (simulate i y c₀).map (Prod.map (enc.commitment i) (enc.response i)))
    (huniq : ∀ c₀ ∈ (ProbComp.eval (sampleChallenge i)).support,
      ∀ tz ∈ (simulate i y c₀).support, ∀ c, (P i).Accepts y tz.1 c tz.2 ↔ c = c₀) (n : ℕ) :
    Game.succProbability
        (wordAcceptanceGame P enc i y (wordGuessingProver enc sampleChallenge wordSim) n) =
      (Fintype.card (C i) : ℝ≥0)⁻¹ := by
  classical
  rw [wordAcceptanceGame_wordGuessingProver_eq P enc sampleChallenge wordSim i y]
  refine Game.succProbability_bind_eq_of_support _ fun c₀ hc₀ => ?_
  rw [hexact c₀ hc₀]
  refine Game.succProbability_bind_eq_of_support _ fun w hw => ?_
  obtain ⟨⟨t, z⟩, htz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
  have hiff : ∀ c, AcceptsWord P enc i y (enc.commitment i t) c (enc.response i z) ↔
      c₀ = c := fun c => by
    constructor
    · rintro ⟨t', z', ht', hz', hacc'⟩
      rw [(enc.commitment i).injective ht', (enc.response i).injective hz'] at hacc'
      exact ((huniq c₀ hc₀ (t, z) htz c).mp hacc').symm
    · rintro rfl
      exact ⟨t, z, rfl, rfl, (huniq c₀ hc₀ (t, z) htz c₀).mpr rfl⟩
  rw [Game.succProbability_eq_iff_apply_true_eq,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
  simpa only [Prod.map, decide_eq_true_iff, hiff] using
    Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true c₀

end Guessing

section Attacks

variable {I : Type} {X Y T C Z : I → Type}

/-- When `(P i).transcript x y c` puts probability `1` on `(t₀, z₀)` and `program` puts
probability `0` on the corresponding word pair, a point-equality word distinguisher achieves exact
advantage `1`, refuting `Game.IndistinguishableWithin` over arbitrary `{Within}`. -/
theorem not_wordTranscript_indistinguishableWithin_of_eq {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)} {enc : Encoding I Y T C Z}
    {program : I × List Bool × List Bool → ProbComp (List Bool × List Bool)}
    {i : I} {x : X i} {y : Y i} {c : C i} {t₀ : T i} {z₀ : Z i}
    (hreal : (P i).transcript x y c = PMF.pure (t₀, z₀))
    (hsim : (enc.commitment i t₀, enc.response i z₀) ∉
      (ProbComp.eval (program (i, enc.statement i y, enc.challenge i c))).support)
    {Within : ℕ → Resource → (ℕ → List Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hD : Within κ r (fun _ w =>
      pure (decide (w = encProd encBits encBits (enc.commitment i t₀, enc.response i z₀)))))
    (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (wordTranscriptRealGame P enc i x y c)
        (wordTranscriptSimGame program enc i y c) Within ε := by
  let target := encProd encBits encBits (enc.commitment i t₀, enc.response i z₀)
  let D : ℕ → List Bool → ProbComp Bool := fun _ w => pure (decide (w = target))
  have h1 : wordTranscriptRealGame P enc i x y c D κ = PMF.pure true := by
    simp [wordTranscriptRealGame, hreal, D, target]
  have h0 : wordTranscriptSimGame program enc i y c D κ = PMF.pure false := by
    simp only [pmf_norm, wordTranscriptSimGame, D]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun w hw => ?_
    have hne : encProd encBits encBits w ≠ target :=
      (encProd encBits encBits).injective.ne fun heq => hsim (heq ▸ hw)
    exact congrArg PMF.pure (decide_eq_false hne)
  intro h
  exact not_lt_of_ge ((by rw [h1, h0, Game.advantage_pure_of_ne Bool.false_ne_true.symm] :
    Game.advantage (wordTranscriptRealGame P enc i x y c D κ)
      (wordTranscriptSimGame program enc i y c D κ) = 1) ▸ h κ r D hD) hlt

/-- Certified Attack Game 20.4 adversary submitting `(x₀, y₀)` and running a polynomial-time
word predicate `predWord` on `(i, enc.commitment i t, enc.challenge i c, enc.response i z)`. -/
@[expose] def conversationPredAdversary (enc : Encoding I Y T C Z)
    (predWord : I × List Bool × List Bool × List Bool → Bool)
    (x₀ : ∀ i, X i) (y₀ : ∀ i, Y i) :
    CHVZKAdversary I X Y T C Z Unit :=
  fun _ i =>
    { choose := fun _ => pure (some (x₀ i, y₀ i), ())
      guess := fun _ ⟨t, c, z⟩ =>
        pure (predWord (i, enc.commitment i t, enc.challenge i c, enc.response i z)) }

/-- Whenever `(x₀, y₀)` and `predWord` are computable in polynomial time on encoded indices and
conversation words, `conversationPredAdversary` satisfies `CHVZKAdversary.IsPPT`. -/
theorem isPPT_conversationPredAdversary {enc : Encoding I Y T C Z} {encW : ∀ i, X i ↪ List Bool}
    {predWord : I × List Bool × List Bool × List Bool → Bool}
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i}
    (hx₀ : ComputableInPolyTime (fun i : I => encW i (x₀ i)) enc.index encBits)
    (hy₀ : ComputableInPolyTime (fun i : I => enc.statement i (y₀ i)) enc.index encBits)
    (hpred : ComputableInPolyTime predWord
      (encProd enc.index (encProd encBits (encProd encBits encBits))) encBool) :
    CHVZKAdversary.IsPPT enc encW encUnit
      (conversationPredAdversary enc predWord x₀ y₀) where
  choose := by
    simp only [conversationPredAdversary, map_pure, Prod.map_apply, Option.map_some, id_eq]
    realize_ppt
  guess := by realize_ppt [conversationPredAdversary]

private theorem eval_chvzkReal_conversationPred
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {predWord : I × List Bool × List Bool × List Bool → Bool} {setup : ℕ → PMF I}
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i} {n : ℕ}
    (hxy₀ : ∀ i ∈ (setup n).support, R i (x₀ i) (y₀ i)) {b : Bool}
    (hb : ∀ i ∈ (setup n).support, ∀ t c z, (t, c, z) ∈ ((P i).conversation (x₀ i) (y₀ i)).support →
      predWord (i, enc.commitment i t, enc.challenge i c, enc.response i z) = b) :
    chvzkRealGame P R setup (conversationPredAdversary enc predWord x₀ y₀) n =
      PMF.pure b := by
  simp only [pmf_norm, chvzkRealGame, chvzkExperiment, conversationPredAdversary]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun i hi => ?_
  simp only [hxy₀ i hi, ↓reduceIte]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨t, c, z⟩ hconv => ?_
  simp [hb i hi t c z hconv]

private theorem eval_chvzkSim_conversationPred
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {predWord : I × List Bool × List Bool × List Bool → Bool} {setup : ℕ → PMF I}
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i} {n : ℕ}
    (hxy₀ : ∀ i ∈ (setup n).support, R i (x₀ i) (y₀ i)) {sim : Simulator I Y T C Z} {b : Bool}
    (hb : ∀ i ∈ (setup n).support, ∀ c, ∀ tz ∈ (ProbComp.eval (sim i (y₀ i) c)).support,
      predWord (i, enc.commitment i tz.1, enc.challenge i c, enc.response i tz.2) = b) :
    chvzkSimGame R setup sim (conversationPredAdversary enc predWord x₀ y₀) n =
      PMF.pure b := by
  simp only [pmf_norm, chvzkSimGame, chvzkExperiment, simulatedConversation,
    conversationPredAdversary]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun i hi => ?_
  simp only [hxy₀ i hi, ↓reduceIte]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun c _ => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun tz htz => ?_
  simp [hb i hi c tz htz]

/-- Whenever honest conversations on `(x₀ i, y₀ i)` for all `i ∈ (setup n).support` set
`predWord = true` with probability `1` and `sim` sets `predWord = false` with probability `1`,
`conversationPredAdversary` achieves exact advantage `1` in Attack Game 20.4. -/
theorem advantage_chvzk_conversationPred_eq_one
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {predWord : I × List Bool × List Bool × List Bool → Bool} {setup : ℕ → PMF I}
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i} {n : ℕ}
    (hxy₀ : ∀ i ∈ (setup n).support, R i (x₀ i) (y₀ i))
    (h0 : ∀ i ∈ (setup n).support, ∀ t c z, (t, c, z) ∈ ((P i).conversation (x₀ i) (y₀ i)).support →
      predWord (i, enc.commitment i t, enc.challenge i c, enc.response i z) = true)
    {sim : Simulator I Y T C Z}
    (hs : ∀ i ∈ (setup n).support, ∀ c, ∀ tz ∈ (ProbComp.eval (sim i (y₀ i) c)).support,
      predWord (i, enc.commitment i tz.1, enc.challenge i c, enc.response i tz.2) = false) :
    Game.advantage
      (chvzkRealGame P R setup (conversationPredAdversary enc predWord x₀ y₀) n)
      (chvzkSimGame R setup sim (conversationPredAdversary enc predWord x₀ y₀) n) = 1 := by
  rw [eval_chvzkReal_conversationPred hxy₀ h0, eval_chvzkSim_conversationPred hxy₀ hs,
    Game.advantage_pure_of_ne Bool.false_ne_true.symm]

/-- Single-adversary `= 1` conversation-predicate separation: separates real Attack Game 20.4
from `sim` over arbitrary `{Within}` admitting `conversationPredAdversary` whenever `predWord`
evaluates to `true` on honest conversations (`x₀`) and `false` on `sim` conversations across
`(setup κ).support`. -/
theorem not_chvzk_indistinguishableWithin_of_conversationPred {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {predWord : I × List Bool × List Bool × List Bool → Bool} {setup : ℕ → PMF I}
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i}
    {Within : ℕ → Resource → CHVZKAdversary I X Y T C Z Unit → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hxy₀ : ∀ i ∈ (setup κ).support, R i (x₀ i) (y₀ i))
    (h0 : ∀ i ∈ (setup κ).support, ∀ t c z, (t, c, z) ∈ ((P i).conversation (x₀ i) (y₀ i)).support →
      predWord (i, enc.commitment i t, enc.challenge i c, enc.response i z) = true)
    {sim : Simulator I Y T C Z}
    (hs : ∀ i ∈ (setup κ).support, ∀ c, ∀ tz ∈ (ProbComp.eval (sim i (y₀ i) c)).support,
      predWord (i, enc.commitment i tz.1, enc.challenge i c, enc.response i tz.2) = false)
    (hA : Within κ r (conversationPredAdversary enc predWord x₀ y₀)) (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (chvzkRealGame P R setup)
        (chvzkSimGame R setup sim) Within ε := fun h =>
  not_lt_of_ge ((advantage_chvzk_conversationPred_eq_one hxy₀ h0 hs) ▸ h κ r _ hA) hlt

/-- Rejecting simulators fail concrete `Game.IndistinguishableWithin` in Attack Game 20.4 for any
`ε κ r < 1` over arbitrary `{Within}` admitting the `verWord`-checking adversary. -/
theorem not_chvzk_indistinguishableWithin_of_rejecting_sim {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {verWord : I × List Bool × List Bool × List Bool × List Bool → Bool}
    (hver : VerifierRealizedBy P enc verWord) {setup : ℕ → PMF I}
    {x₀ : ∀ i, X i} {y₀ : ∀ i, Y i}
    {Within : ℕ → Resource → CHVZKAdversary I X Y T C Z Unit → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hcomp : ∀ i ∈ (setup κ).support, (P i).Complete (R i))
    (hxy : ∀ i ∈ (setup κ).support, R i (x₀ i) (y₀ i))
    {sim : Simulator I Y T C Z}
    (hrej : ∀ i ∈ (setup κ).support, ∀ c, ∀ tz ∈ (ProbComp.eval (sim i (y₀ i) c)).support,
      ¬ (P i).Accepts (y₀ i) tz.1 c tz.2)
    (hA : Within κ r (conversationPredAdversary enc
      (fun (i, tW, cW, zW) => verWord (i, enc.statement i (y₀ i), tW, cW, zW)) x₀ y₀))
    (hlt : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin (chvzkRealGame P R setup)
        (chvzkSimGame R setup sim) Within ε :=
  not_chvzk_indistinguishableWithin_of_conversationPred hxy
    (fun i hi t c z hconv => by
      simpa only [SigmaProtocol.Accepts, hver i (y₀ i) t c z] using
        (hcomp i hi).accepts_of_mem_support_conversation (hxy i hi) hconv)
    (fun i hi c tz htz => by
      simpa only [SigmaProtocol.Accepts, hver i (y₀ i) tz.1 c tz.2] using
        Bool.eq_false_iff.mpr (hrej i hi c tz htz))
    hA hlt

/-- **Universal witness-leakage separation against every simulator**: if on valid witness pairs
`(x₀ i, y₀ i)` and `(x₁ i, y₀ i)` for the *same* statement `y₀ i` across `i ∈ (setup n).support`,
honest conversations satisfy `predWord = true` and `predWord = false` respectively with probability
`1`, then for *every* simulator `sim`, the two `conversationPredAdversary` attacks sum to at
least `1`. -/
theorem advantage_chvzk_witnessLeak_sum_ge_one
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {predWord : I × List Bool × List Bool × List Bool → Bool} {setup : ℕ → PMF I}
    {x₀ x₁ : ∀ i, X i} {y₀ : ∀ i, Y i} {n : ℕ}
    (hxy₀ : ∀ i ∈ (setup n).support, R i (x₀ i) (y₀ i))
    (hxy₁ : ∀ i ∈ (setup n).support, R i (x₁ i) (y₀ i))
    (h0 : ∀ i ∈ (setup n).support, ∀ t c z, (t, c, z) ∈ ((P i).conversation (x₀ i) (y₀ i)).support →
      predWord (i, enc.commitment i t, enc.challenge i c, enc.response i z) = true)
    (h1 : ∀ i ∈ (setup n).support, ∀ t c z, (t, c, z) ∈ ((P i).conversation (x₁ i) (y₀ i)).support →
      predWord (i, enc.commitment i t, enc.challenge i c, enc.response i z) = false)
    (sim : Simulator I Y T C Z) :
    1 ≤
      Game.advantage
        (chvzkRealGame P R setup (conversationPredAdversary enc predWord x₀ y₀) n)
        (chvzkSimGame R setup sim (conversationPredAdversary enc predWord x₀ y₀) n) +
      Game.advantage
        (chvzkRealGame P R setup (conversationPredAdversary enc predWord x₁ y₀) n)
        (chvzkSimGame R setup sim (conversationPredAdversary enc predWord x₁ y₀) n) := by
  have hr₀ := eval_chvzkReal_conversationPred hxy₀ h0
  have hr₁ := eval_chvzkReal_conversationPred hxy₁ h1
  have hsim :
      chvzkSimGame R setup sim (conversationPredAdversary enc predWord x₁ y₀) n =
      chvzkSimGame R setup sim (conversationPredAdversary enc predWord x₀ y₀) n := by
    simp only [pmf_norm, chvzkSimGame, chvzkExperiment, simulatedConversation,
      conversationPredAdversary]
    peel_binds i
    simp only [hxy₀ i i_mem, hxy₁ i i_mem, ↓reduceIte]
  rw [hr₀, hr₁, hsim, ← Game.advantage_pure_of_ne Bool.false_ne_true.symm]
  game_trans [chvzkSimGame R setup sim (conversationPredAdversary enc predWord x₀ y₀) n]
    using [le_rfl, le_rfl]

/-- Any protocol whose conversations allow distinguishing two witnesses `x₀, x₁` of `y₀` across
`(setup κ).support` fails `Game.IndistinguishableWithin` below `1 / 2` for *every* simulator
`sim` over arbitrary `{Within}` admitting the two `conversationPredAdversary` distinguishers. -/
theorem not_chvzk_indistinguishableWithin_of_witnessLeak {Resource : Type*}
    {P : ∀ i, SigmaProtocol (X i) (Y i) (T i) (C i) (Z i)}
    [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {R : ∀ i, X i → Y i → Prop} {enc : Encoding I Y T C Z}
    {predWord : I × List Bool × List Bool × List Bool → Bool} {setup : ℕ → PMF I}
    {x₀ x₁ : ∀ i, X i} {y₀ : ∀ i, Y i}
    {Within : ℕ → Resource → CHVZKAdversary I X Y T C Z Unit → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource}
    (hxy₀ : ∀ i ∈ (setup κ).support, R i (x₀ i) (y₀ i))
    (hxy₁ : ∀ i ∈ (setup κ).support, R i (x₁ i) (y₀ i))
    (h0 : ∀ i ∈ (setup κ).support, ∀ t c z, (t, c, z) ∈ ((P i).conversation (x₀ i) (y₀ i)).support →
      predWord (i, enc.commitment i t, enc.challenge i c, enc.response i z) = true)
    (h1 : ∀ i ∈ (setup κ).support, ∀ t c z, (t, c, z) ∈ ((P i).conversation (x₁ i) (y₀ i)).support →
      predWord (i, enc.commitment i t, enc.challenge i c, enc.response i z) = false)
    (sim : Simulator I Y T C Z)
    (hA0 : Within κ r (conversationPredAdversary enc predWord x₀ y₀))
    (hA1 : Within κ r (conversationPredAdversary enc predWord x₁ y₀))
    (hlt : ε κ r < 1 / 2) :
    ¬ Game.IndistinguishableWithin (chvzkRealGame P R setup)
        (chvzkSimGame R setup sim) Within ε := by
  intro h
  have hsum := advantage_chvzk_witnessLeak_sum_ge_one hxy₀ hxy₁ h0 h1 sim
  have hle : (1 : ℝ≥0) ≤ ε κ r + ε κ r :=
    hsum.trans (add_le_add (h κ r _ hA0) (h κ r _ hA1))
  have hhalf : (1 / 2 : ℝ≥0) + 1 / 2 = 1 := add_halves 1
  have h2 : (1 : ℝ≥0) < 1 := calc
    (1 : ℝ≥0) ≤ ε κ r + ε κ r := hle
    _ < 1 / 2 + 1 / 2 := add_lt_add hlt hlt
    _ = 1 := hhalf
  exact lt_irrefl 1 h2

end Attacks

end Cslib.Crypto.Protocols.SigmaProtocol
