/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.MPC.ICPAuthenticatedShamir.Concrete
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Concrete Witnesses for Honest-Dealer ICP-Authenticated Robust Shamir Sharing

Non-redundant finite witnesses for
`CslibFrontier/Crypto/Protocols/MPC/ICPAuthenticatedShamir.lean` and
`CslibFrontier/Crypto/Protocols/MPC/ICPAuthenticatedShamir/Concrete.lean`:

1. **`icAuthWitness5_forgery_satisfiability_and_rejection` (`ZMod 5`, `n = 3, t = 1`, `C = {0}`):**
   - Honest party acceptance (`icAuthAccepted ... 1 = true` and `2 = true`) alongside a concrete
     failing forgery when `b (0, 1) = 2` (rejected by verifier `1`, recovering exact `s = 0`).
   - Concrete **cheating-event satisfiability witness**: when unit keys satisfy `b (0, 1) = 1`
     and `b (0, 2) = 1`, party `0` shifts its share from `0` to `1` with mask `-1`, passing both
     honest verifiers and forcing `icAuthReconstruct` to output a nonzero secret (`≠ 0`) on a
     supported outcome of `icAuthProbAuthRun`.
2. **`icAuthWitness13_sound_lt_one` (`ZMod 13`, `n = 5, t = 2`, `2 * t + 1 ≤ n < 3 * t + 1`):**
   - Evaluates `icAuthProb_reconstruct_sound_le` to a concrete `< 1` regime
     (`≤ 6 / 12 = 1 / 2 < 1`).
3. **Concrete-security amplification, single-forger success probability, threshold breaks, and
   asymptotics:**
   - Single-corrupt honest-verifier threshold amplification (`1 / 24` over `ZMod 13`, `n = 5, t = 2`
     with `C = {0}` vs `1 / 2` worst-case bound) and exact `0` failure for `C = ∅`.
   - Exact `7 / 16` reconstruction failure probability for `icAuthActiveShiftForgeAdv` over `ZMod 5`
     (`n = 3, t = 1`), refuting any `Game.SuccWithin` bound `1 / 3` via `Game.SuccWithin.not_of_lt`.
   - Probability-`1` / advantage-`1` threshold breaks for `t + 1 ≤ |C|` and `n ≤ 2 * t`
     (`n = 2, t = 1`).
   - Asymptotic `Game.Indistinguishable` instantiation over `GaloisField 2 (κ + 3)` with
     `n κ = 2 * κ + 3` and `t κ = κ + 1`.
4. **Round-2-rushing separation (`icAuthWitness13_round2Rushing_wins_all_three`,
   `icAuthWitness13_oblivious_cannot_win_all_three`) and stateful randomized (`ProbComp`)
   soundness (`icAuthWitness13_probRound2Rushing_sound`):**
   - Over `icAuthParams13` (`ZMod 13`, `n = 5, t = 2`, `C = {0, 1}`), party `0` shifts by `+2` and
     party `1` shifts by `+1`, whose Lagrange shifts cancel (`2 * 5 + 1 * (-10) = 0`) on
     `Finset.univ` (`bAB`) while shifting the reconstructed secret on `{0, 2, 3, 4}` (`bA`) and
     `{1, 2, 3, 4}` (`bB`). A round-2-rushing adversary inspects honest verifier `2`'s round-2 vote
     to drop party `1` on `bAB` and break reconstruction on all three of `bA, bB, bAB`, whereas
     every round-2-oblivious voting rule with those openings must reconstruct `s` on at least one.
   - Instantiates `icAuthProb_reconstruct_sound_le` and `icAuthReconstruct_succWithin` (`≤ 1 / 2`)
     on a stateful coin-flipping round-2-rushing `ICAuthProbAdversary` with strictly positive
     cheating probability (`0 < Game.succProbability ...`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCICPAuthenticatedShamir

open Cslib.Crypto.Protocols.MPC.ICSignature
open Cslib.Crypto.Protocols.MPC.ICPAuthenticatedShamir
open Cslib.Crypto.Protocols.SecretSharing

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Explicit 3-party, threshold-1 Shamir parameters over `ZMod 5` (`2 * 1 + 1 ≤ 3 < 3 * 1 + 1`). -/
def icAuthParams5 : Shamir.Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- Explicit 5-party, threshold-2 Shamir parameters over `ZMod 13` (`2 * 2 + 1 ≤ 5 < 3 * 2 + 1`). -/
def icAuthParams13 : Shamir.Params (ZMod 13) (Fin 5) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 13)
  point_injective := by decide
  point_nonzero := by decide

/-- Concrete cheating-event satisfiability and rejection boundary witness over `ZMod 5`
(`n = 3, t = 1`, corrupt coalition `C = {0}`, secret `s = 0`):
- With `bBad (0, 1) = 2`, party `0`'s shift forgery fails honest verifier `1`
  (`icAuthAccepted = false`) and `icAuthReconstruct` recovers the exact secret `0`.
- With `bGood _ = 1`, party `0`'s shift forgery fools both honest verifiers `1, 2`
  (`icAuthAccepted = true`) and yields a supported output of `icAuthProbAuthRun` strictly different
  from the dealt secret `0`. -/
theorem icAuthWitness5_forgery_satisfiability_and_rejection :
    let C : Finset (Fin 3) := {0}
    let sh : Fin 3 → ZMod 5 := Shamir.share icAuthParams5 0 0
    let y : Fin 3 → Fin 3 → ZMod 5 := 0
    let bGood : Fin 3 × Fin 3 → (ZMod 5)ˣ := fun _ => 1
    let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    let bBad : Fin 3 × Fin 3 → (ZMod 5)ˣ := fun ij => if ij.1 = 0 ∧ ij.2 = 1 then u2 else 1
    let adv : ICAuthAdversary (ZMod 5) 3 C :=
      { forgeSigs := fun _ _ _ => ⟨1, fun _ => -1⟩
        forgeVotes := fun _ _ _ _ _ => false }
    let stGood := icAuthStateOf sh y bGood
    let stBad := icAuthStateOf sh y bBad
    icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 1 = true ∧
      icAuthAccepted icAuthParams5 (icAuthVotes C adv stBad) 0 = false ∧
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stBad) (icAuthOpenSigs C adv stBad) = 0 ∧
      icAuthAccepted icAuthParams5 (icAuthVotes C adv stGood) 0 = true ∧
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stGood) (icAuthOpenSigs C adv stGood) ≠ 0 ∧
      ∃ s' ∈ (icAuthProbAuthRun icAuthParams5 C adv.toProbAdversary 0 0).support, s' ≠ 0 := by
  intro C sh y bGood u2 bBad adv stGood stBad
  have hsh : sh = 0 := funext fun i => Shamir.share_zero icAuthParams5 i
  have hstBad : stBad = icAuthStateOf 0 y bBad := by simp only [stBad, hsh]
  have hstGood : stGood = icAuthStateOf 0 y bGood := by simp only [stGood, hsh]
  have hBadSet : icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stBad) = {1, 2} :=
    hstBad ▸ by decide
  have hRecBad :
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stBad)
        (icAuthOpenSigs C adv stBad) = 0 := by
    rw [icAuthReconstruct, hBadSet]
    have hauth : Shamir.authorized icAuthParams5 ({1, 2} : Finset (Fin 3)) :=
      show 1 + 1 ≤ ({1, 2} : Finset (Fin 3)).card by decide
    have hopen :
        (fun i : ({1, 2} : Finset (Fin 3)) => (icAuthOpenSigs C adv stBad i.val).val) =
          fun i => Shamir.share icAuthParams5 0 0 i.val := by
      ext ⟨i, hi⟩
      have hi0 : i ∉ C := by
        revert hi
        fin_cases i <;> decide
      simp [icAuthOpenSigs, icAuthOpenSigsWith, stBad, icAuthStateOf, sh, hi0]
    rw [hopen]
    exact Shamir.reconstruct_share_eq_secret icAuthParams5 0 0 hauth
  have hGoodSet : icAuthAcceptedSet icAuthParams5 (icAuthVotes C adv stGood) = Finset.univ :=
    hstGood ▸ by decide
  have hRecGood :
      icAuthReconstruct icAuthParams5 (icAuthVotes C adv stGood)
        (icAuthOpenSigs C adv stGood) ≠ 0 := by
    rw [icAuthReconstruct, hGoodSet]
    let i0 : (Finset.univ : Finset (Fin 3)) := ⟨0, Finset.mem_univ 0⟩
    have hopen :
        (fun i : (Finset.univ : Finset (Fin 3)) => (icAuthOpenSigs C adv stGood i.val).val) =
          Pi.single i0 (1 : ZMod 5) := by
      ext ⟨i, hi⟩
      rw [hstGood]
      revert hi
      fin_cases i <;> decide
    change Shamir.reconstruct icAuthParams5 Finset.univ
      (fun i : (Finset.univ : Finset (Fin 3)) => (icAuthOpenSigs C adv stGood i.val).val) ≠ 0
    rw [hopen, Shamir.reconstruct, Shamir.Polynomial.reconstruct_single, one_mul]
    exact Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
      (fun a b hab => Subtype.ext (icAuthParams5.point_injective hab))
      (fun a => icAuthParams5.point_nonzero a.val) i0
  refine ⟨hstBad ▸ by decide, hstBad ▸ by decide, hRecBad, hstGood ▸ by decide, hRecGood,
    icAuthReconstruct icAuthParams5 (icAuthVotes C adv stGood) (icAuthOpenSigs C adv stGood), ?_,
    hRecGood⟩
  rw [icAuthProbAuthRun, icAuthVectors, PMF.bind_map, PMF.mem_support_bind_iff]
  refine ⟨(y, bGood), Cslib.Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [Function.comp_apply, eval_icAuthProbTranscript_toProbAdversary, PMF.pure_map,
    PMF.mem_support_pure_iff]

/-- Concrete `n = 5, t = 2` soundness bound evaluation over `ZMod 13` (`|Fˣ| = 12`):
failure probability is `≤ 6 / 12 = 1 / 2 < 1` (strictly in the non-vacuous `< 1` regime). -/
theorem icAuthWitness13_sound_lt_one (C : Finset (Fin 5)) (hC : C.card ≤ 2)
    (adv : ICAuthProbAdversary (ZMod 13) 5 C) (s : ZMod 13) :
    ((icAuthProbRun icAuthParams13 C adv s).toOuterMeasure
      {s' | s' ≠ s}).toReal ≤ (1 : ℝ) / 2 := by
  have h := icAuthProb_reconstruct_sound_le icAuthParams13 (by decide) C hC adv s
  rw [ZMod.card 13] at h
  change _ ≤ ((2 * (5 - 2) : ℕ) : ℝ) / ((13 : ℝ) - 1) at h
  exact h.trans (by norm_num)

section ConcreteWitnesses

open Cslib Cslib.Crypto
open scoped NNReal

private def icAuthParamsNoHM : Shamir.Params (ZMod 5) (Fin 2) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

/-- Concrete coalition-size amplification (`n = 5, t = 2` over `ZMod 13`, `|C| = 1`): failure
probability drops by `12x` from `1 / 2` to `1 * 6 / 12 ^ 2 = 1 / 24`. -/
example :
    ((icAuthProbRun icAuthParams13 ({0} : Finset (Fin 5))
        (icAuthShiftForgeAdv ({0} : Finset (Fin 5)) 0).toProbAdversary 0).toOuterMeasure
        {s' | s' ≠ 0}).toReal ≤ (1 : ℝ) / 24 := by
  have h := icAuthProb_reconstruct_sound_choose_le icAuthParams13 (by decide)
    ({0} : Finset (Fin 5)) (by decide)
    (icAuthShiftForgeAdv ({0} : Finset (Fin 5)) 0).toProbAdversary 0
  rw [ZMod.card 13] at h
  have hcard : ({0} : Finset (Fin 5)).card = 1 := by decide
  rw [hcard] at h
  change _ ≤ ((1 * (5 - 1).choose (2 + 1 - 1) : ℕ) : ℝ) / ((13 : ℝ) - 1) ^ (2 + 1 - 1) at h
  rw [show (5 - 1 : ℕ).choose (2 + 1 - 1) = 6 by decide] at h
  exact h.trans (by norm_num)

/-- Concrete empty-coalition soundness (`C = ∅`, `n = 3, t = 1` over `ZMod 5`):
`icAuthReconstruct_succWithin_of_card` at `c = 0` gives exact `0` failure probability. -/
example :
    Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
      (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card = 0)
      (fun _ _ => 0) ∧
      Game.succProbability (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5))
        (icAuthAbstainAdv (fun _ => ∅)) 0) = 0 := by
  have hs := icAuthReconstruct_succWithin_of_card
    (F := fun _ => ZMod 5) (n := fun _ => 3) (fun _ => icAuthParams5)
    (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card = 0)
    (fun _ => by decide) (fun _ => 0) (fun _ => by decide) (fun _ _ _ hw => hw _)
    (fun _ => (0 : ZMod 5))
  have h0 : Game.SuccWithin
      (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
      (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card = 0)
      (fun _ _ => 0) :=
    hs.mono fun _ _ => by simp
  have hp : Game.succProbability (icAuthReconstructGame (fun _ => icAuthParams5)
      (fun _ => (0 : ZMod 5)) (icAuthAbstainAdv (fun _ => ∅)) 0) = 0 :=
    le_antisymm (h0 0 () _ fun _ => by simp [icAuthAbstainAdv]) bot_le
  exact ⟨h0, hp⟩

/-- Single-forger witness over `ZMod 5` (`n = 3, t = 1`, `C = {0}`): `icAuthActiveShiftForgeAdv`
wins `icAuthReconstructGame` with exact probability `1 - (1 - 1 / 4) ^ 2 = 7 / 16 < 1 / 2`,
refuting any `Game.SuccWithin` bound `1 / 3` via `Game.SuccWithin.not_of_lt`. -/
example :
    Game.succProbability (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5))
        (icAuthActiveShiftForgeAdv (fun _ => {0}) (fun _ => 0)) 0) = (7 : ℝ≥0) / 16 ∧
      ¬ Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
        (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card ≤ 1) (fun _ _ => (1 : ℝ≥0) / 3) := by
  have heq := succProbability_icAuthReconstructGame_shiftForgeAdv
    (F := fun _ => ZMod 5) (n := fun _ => 3) (fun _ => icAuthParams5)
    (fun _ => ({0} : Finset (Fin 3))) (fun _ => 0) (fun _ => (0 : ZMod 5)) 0
    (by decide) (by decide) (by decide)
  rw [ZMod.card 5] at heq
  change Game.succProbability _ = 1 - (1 - ((5 : ℝ≥0) - 1)⁻¹) ^ (3 - 1) at heq
  have h5_4 : (5 : ℝ≥0) - 1 = 4 := NNReal.coe_inj.mp (by norm_num)
  have h1_4 : (1 : ℝ≥0) - (4 : ℝ≥0)⁻¹ = 3 / 4 :=
    NNReal.coe_inj.mp (by
      rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num)
  have hval : (1 : ℝ≥0) - (1 - ((5 : ℝ≥0) - 1)⁻¹) ^ (3 - 1) = 7 / 16 := by
    rw [h5_4, h1_4]
    exact NNReal.coe_inj.mp (by
      rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num)
  have hexact : Game.succProbability (icAuthReconstructGame (fun _ => icAuthParams5)
      (fun _ => (0 : ZMod 5)) (icAuthActiveShiftForgeAdv (fun _ => {0}) (fun _ => 0)) 0) =
      (7 : ℝ≥0) / 16 :=
    heq.trans hval
  exact ⟨hexact, Game.SuccWithin.not_of_lt 0 ()
    (icAuthActiveShiftForgeAdv (fun _ => {0}) (fun _ => 0))
    (fun _ => by dsimp [icAuthActiveShiftForgeAdv]; decide)
    (by rw [hexact]; norm_num)⟩

/-- Threshold sharpness breaks (`ZMod 5`):
- `t + 1 = 2` corrupt parties `{0, 1}` break reconstruction (`= 1`) and privacy (`advantage = 1`).
- Non-honest-majority `n = 2, t = 1` with `|C| = 1 ≤ t` breaks reconstruction (`= 1`) under
  `icAuthAbstainAdv` on nonzero secret `s = 1`. -/
example :
    ¬ Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
        (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card ≤ 2) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.IndistinguishableWithin
        (icAuthPrivacyGame (fun _ => icAuthParams5) (fun _ => (0 : ZMod 5)))
        (icAuthPrivacyGame (fun _ => icAuthParams5) (fun _ => (1 : ZMod 5)))
        (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card ≤ 2) (fun _ _ => (1 : ℝ≥0) / 2) ∧
      ¬ Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParamsNoHM) (fun _ => (1 : ZMod 5)))
        (fun _ (_ : Unit) adv => ∀ κ, (adv.corrupt κ).card ≤ 1) (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Game.SuccWithin.not_of_lt 0 ()
      (icAuthActiveShiftForgeAdv (fun _ => {0, 1}) (fun _ => 0))
      (fun _ => by dsimp [icAuthActiveShiftForgeAdv]; decide) ?_
    rw [succProbability_icAuthReconstructGame_shiftForgeAdv_above_threshold
      (F := fun _ => ZMod 5) (n := fun _ => 3) (fun _ => icAuthParams5)
      _ _ _ 0 (by decide) (by decide)]
    norm_num
  · refine Game.IndistinguishableWithin.not_of_lt 0 ()
      (icAuthPrivacyReconstructAdv (fun _ => icAuthParams5) (fun _ => {0, 1}) (fun _ => 0))
      (fun _ => by dsimp [icAuthPrivacyReconstructAdv]; decide) ?_
    rw [advantage_icAuthPrivacyGame_reconstructAdv
      (F := fun _ => ZMod 5) (n := fun _ => 3) (fun _ => icAuthParams5)
      _ _ _ 0 (by decide) (by decide)]
    norm_num
  · refine Game.SuccWithin.not_of_lt 0 ()
      (icAuthAbstainAdv (fun _ => {0}))
      (fun _ => by dsimp [icAuthAbstainAdv]; decide) ?_
    rw [succProbability_icAuthReconstructGame_abstainAdv
      (F := fun _ => ZMod 5) (n := fun _ => 2) (fun _ => icAuthParamsNoHM)
      _ _ 0 (by decide) (by decide)]
    norm_num

private noncomputable instance (κ : ℕ) : Fintype (GaloisField 2 (κ + 3)) :=
  Fintype.ofFinite _

private noncomputable instance (κ : ℕ) : DecidableEq (GaloisField 2 (κ + 3)) :=
  Classical.decEq _

private lemma two_mul_add_three_lt_two_pow (κ : ℕ) : 2 * κ + 3 ≤ 2 ^ (κ + 3) - 1 := by
  induction κ with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ']
    have hge : 1 ≤ 2 ^ (k + 3) := Nat.one_le_two_pow
    omega

private noncomputable def icAuthGFParams (κ : ℕ) :
    Shamir.Params (GaloisField 2 (κ + 3)) (Fin (2 * κ + 3)) where
  threshold := κ + 1
  threshold_lt_card := by
    rw [Fintype.card_fin]
    omega
  point i :=
    ((Fintype.equivFin {x : GaloisField 2 (κ + 3) // x ≠ 0}).symm
      ⟨i.val, by
        have hcard : Fintype.card {x : GaloisField 2 (κ + 3) // x ≠ 0} = 2 ^ (κ + 3) - 1 := by
          rw [Fintype.card_subtype_compl (fun x : GaloisField 2 (κ + 3) => x = 0),
            Fintype.card_eq_nat_card, GaloisField.card 2 (κ + 3) (by omega),
            Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩]
        rw [hcard]
        exact Nat.lt_of_lt_of_le i.isLt (two_mul_add_three_lt_two_pow κ)⟩).val
  point_injective := by
    intro a b hab
    have hsub := ((Fintype.equivFin {x : GaloisField 2 (κ + 3) // x ≠ 0}).symm.injective
      (Subtype.ext hab))
    exact Fin.ext (Fin.mk.inj hsub)
  point_nonzero := fun i =>
    ((Fintype.equivFin {x : GaloisField 2 (κ + 3) // x ≠ 0}).symm _).property

/-- Zero-free-parameter asymptotic reconstruction soundness over `GaloisField 2 (κ + 3)` with
`n κ = 2 * κ + 3` parties and threshold `t κ = κ + 1`. -/
example :
    ∀ s : (∀ κ, GaloisField 2 (κ + 3)),
      Game.Indistinguishable (icAuthReconstructGame icAuthGFParams s) (fun _ _ => PMF.pure false)
        (fun adv => ∀ᶠ κ in Filter.atTop, (adv.corrupt κ).card ≤ κ + 1) := by
  intro s
  refine icAuthReconstruct_indistinguishable_of_poly icAuthGFParams
    (fun κ => by simp [icAuthGFParams]; omega)
    ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id |>.add (.const 3)) ?_ s
  refine negligible_of_le (negligible_geometric (by norm_num : ((2 : ℝ≥0)⁻¹) < 1)) fun κ => ?_
  have hcard : Fintype.card (GaloisField 2 (κ + 3)) = 2 ^ (κ + 3) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 (κ + 3) (by omega)]
  have hpow : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have hle : 2 ^ κ + 1 ≤ Fintype.card (GaloisField 2 (κ + 3)) := by
    rw [hcard]
    have hmul : 2 ^ (κ + 3) = 8 * 2 ^ κ := by ring
    omega
  rw [inv_pow]
  exact inv_anti₀ (by positivity) (le_tsub_of_add_le_right (by exact_mod_cast hle))

/-! ### Round-2-rushing separation and stateful `ProbComp` soundness witnesses (`ZMod 13`) -/

private def icAuthC13 : Finset (Fin 5) := {0, 1}

private def icAuthUnit2_13 : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩

private def icAuthKeyA13 (ij : Fin 5 × Fin 5) : (ZMod 13)ˣ :=
  if ij = (0, 2) then 1 else icAuthUnit2_13

private def icAuthKeyB13 (ij : Fin 5 × Fin 5) : (ZMod 13)ˣ :=
  if ij = (1, 3) then 1 else icAuthUnit2_13

private def icAuthKeyAB13 (ij : Fin 5 × Fin 5) : (ZMod 13)ˣ :=
  if ij = (0, 2) ∨ ij = (1, 3) then 1 else icAuthUnit2_13

private def icAuthShift13 (i : Fin 5) : ZMod 13 :=
  if i = 0 then 2 else if i = 1 then 1 else 0

private def icAuthForgeSigs13
    (view : ICAuthCoalitionView (ZMod 13) 5 icAuthC13)
    (_ : (k : {k : Fin 5 // k ∉ icAuthC13}) → BatchSignature (ZMod 13) 5)
    (i : icAuthC13) : BatchSignature (ZMod 13) 5 :=
  ⟨(view.sigs i).val + icAuthShift13 i.val,
    fun j => (view.sigs i).masks j - icAuthShift13 i.val⟩

/-- Deterministic round-2-rushing adversary over `icAuthParams13` (`C = {0, 1}`): corrupt verifiers
always vote `true` for party `0`, and vote `true` for party `1` iff honest verifier `2` rejected
party `0`'s opening in round 2. -/
def icAuthRound2RushAdv13 : ICAuthAdversary (ZMod 13) 5 icAuthC13 where
  forgeSigs := icAuthForgeSigs13
  forgeVotes _ _ hV _ i :=
    if i = 0 then true else if i = 1 then !hV ⟨2, by decide⟩ 0 else false

/-- Stateful randomized (`ProbComp`) two-round rushing adversary over `icAuthParams13`
(`C = {0, 1}`): flips a coin in round 1 to choose between the `(2, 1)` two-party shift and a
single-party shift on `0`, passes that coin as state to round 2, rushes on honest verifier `2`'s
round-2 vote, and flips a second coin for honest-party votes. -/
noncomputable def icAuthProbRushAdv13 : ICAuthProbAdversary (ZMod 13) 5 icAuthC13 :=
  ICAuthProbAdversary.ofStateful (State := Bool)
    (fun view hS => do
      let coin ← ProbComp.uniform Bool
      let cSigs : (i : icAuthC13) → BatchSignature (ZMod 13) 5 :=
        if coin then icAuthForgeSigs13 view hS
        else (icAuthShiftForgeAdv icAuthC13 0).forgeSigs view hS
      return (cSigs, coin))
    (fun coin _ _ hV => do
      let coin2 ← ProbComp.uniform Bool
      return fun _ i =>
        if coin then
          if i = 0 then true else if i = 1 then !hV ⟨2, by decide⟩ 0 else coin2
        else true)

private lemma icAuthOpenSigsWith_forgeSigs13_val (sh : Fin 5 → ZMod 13)
    (y : Fin 5 → Fin 5 → ZMod 13) (b : Fin 5 × Fin 5 → (ZMod 13)ˣ) (k : Fin 5) :
    (icAuthOpenSigsWith icAuthC13 (icAuthStateOf sh y b)
      (icAuthForgeSigs13 (icAuthViewOf icAuthC13 (icAuthStateOf sh y b))
        (fun m => (icAuthStateOf sh y b).sigs m.val)) k).val =
      sh k + icAuthShift13 k := by
  fin_cases k <;>
    simp [icAuthOpenSigsWith, icAuthForgeSigs13, icAuthShift13, icAuthViewOf, icAuthStateOf,
      icAuthC13]

private lemma icAuthHonestVotes_forgeSigs13 (sh : Fin 5 → ZMod 13)
    (y : Fin 5 → Fin 5 → ZMod 13) (b : Fin 5 × Fin 5 → (ZMod 13)ˣ)
    (k : {k : Fin 5 // k ∉ icAuthC13}) (i : Fin 5)
    (hb : ∀ p : Fin 5, p ∈ icAuthC13 → b (p, k.val) = 1 ∨ b (p, k.val) = icAuthUnit2_13) :
    icAuthHonestVotes icAuthC13 (icAuthStateOf sh y b)
      (icAuthOpenSigsWith icAuthC13 (icAuthStateOf sh y b)
        (icAuthForgeSigs13 (icAuthViewOf icAuthC13 (icAuthStateOf sh y b))
          (fun m => (icAuthStateOf sh y b).sigs m.val))) k i =
      decide (i ∉ icAuthC13 ∨ b (i, k.val) = 1) := by
  by_cases hi : i ∈ icAuthC13
  · have hδ : icAuthShift13 i ≠ 0 := by
      revert hi
      fin_cases i <;> decide
    rcases hb i hi with hb1 | hb2
    · simp only [icAuthHonestVotes, icAuthOpenSigsWith, icAuthForgeSigs13, icAuthViewOf,
        icAuthStateOf, CheckVec.Verify, hi, ↓reduceDIte, hb1, Units.val_one, not_true_eq_false,
        false_or, decide_true]
      exact decide_eq_true (by ring)
    · simp only [icAuthHonestVotes, icAuthOpenSigsWith, icAuthForgeSigs13, icAuthViewOf,
        icAuthStateOf, CheckVec.Verify, hi, ↓reduceDIte, hb2, not_true_eq_false, false_or]
      have hne1 : icAuthUnit2_13 ≠ 1 := by decide
      rw [decide_eq_false hne1]
      refine decide_eq_false fun heq => hδ ?_
      have hlin : icAuthShift13 i * ((icAuthUnit2_13 : ZMod 13) - 1) = 0 := by
        linear_combination -heq
      have h21 : ((icAuthUnit2_13 : ZMod 13) - 1) = 1 := rfl
      simpa [h21] using hlin
  · simp [icAuthHonestVotes, icAuthOpenSigsWith, icAuthStateOf, CheckVec.Verify, hi]

private lemma icAuthReconstruct_forgeSigs13_eq (r : Shamir.Randomness icAuthParams13)
    (s : ZMod 13) (S : Finset (Fin 5)) (hS : icAuthParams13.threshold + 1 ≤ S.card)
    (y : Fin 5 → Fin 5 → ZMod 13) (b : Fin 5 × Fin 5 → (ZMod 13)ˣ) :
    Shamir.reconstruct icAuthParams13 S
      (fun x : S =>
        (icAuthOpenSigsWith icAuthC13 (icAuthStateOf (Shamir.share icAuthParams13 r s) y b)
          (icAuthForgeSigs13
            (icAuthViewOf icAuthC13 (icAuthStateOf (Shamir.share icAuthParams13 r s) y b))
            (fun m => (icAuthStateOf (Shamir.share icAuthParams13 r s) y b).sigs m.val))
          x.val).val) =
      s + Shamir.reconstruct icAuthParams13 S (fun x : S => icAuthShift13 x.val) := by
  have hfun :
      (fun x : S =>
        (icAuthOpenSigsWith icAuthC13 (icAuthStateOf (Shamir.share icAuthParams13 r s) y b)
          (icAuthForgeSigs13
            (icAuthViewOf icAuthC13 (icAuthStateOf (Shamir.share icAuthParams13 r s) y b))
            (fun m => (icAuthStateOf (Shamir.share icAuthParams13 r s) y b).sigs m.val))
          x.val).val) =
      (fun x : S => Shamir.share icAuthParams13 r s x.val) +
        fun x : S => icAuthShift13 x.val :=
    funext fun x => icAuthOpenSigsWith_forgeSigs13_val _ y b x.val
  rw [hfun, Shamir.reconstruct_add, Shamir.reconstruct_share_eq_secret icAuthParams13 r s hS]

private def icAuthParams13Deg4 : Shamir.Params (ZMod 13) (Fin 5) where
  threshold := 4
  threshold_lt_card := by decide
  point := icAuthParams13.point
  point_injective := icAuthParams13.point_injective
  point_nonzero := icAuthParams13.point_nonzero

private lemma icAuthReconstruct_shift13_cases :
    Shamir.reconstruct icAuthParams13 ({0, 2, 3, 4} : Finset (Fin 5))
        (fun x => icAuthShift13 x.val) ≠ 0 ∧
      Shamir.reconstruct icAuthParams13 ({1, 2, 3, 4} : Finset (Fin 5))
        (fun x => icAuthShift13 x.val) ≠ 0 ∧
      Shamir.reconstruct icAuthParams13 Finset.univ
        (fun x => icAuthShift13 x.val) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · let S0 : Finset (Fin 5) := {0, 2, 3, 4}
    let i0 : S0 := ⟨0, by decide⟩
    have hf0 : (fun x : S0 => icAuthShift13 x.val) = Pi.single i0 (2 : ZMod 13) := by
      ext ⟨x, hx⟩
      revert hx
      fin_cases x <;> decide
    rw [Shamir.reconstruct, hf0, Shamir.Polynomial.reconstruct_single]
    exact mul_ne_zero (by decide) (Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
      (fun a b h => Subtype.ext (icAuthParams13.point_injective h))
      (fun a => icAuthParams13.point_nonzero a.val) i0)
  · let S1 : Finset (Fin 5) := {1, 2, 3, 4}
    let i1 : S1 := ⟨1, by decide⟩
    have hf1 : (fun x : S1 => icAuthShift13 x.val) = Pi.single i1 (1 : ZMod 13) := by
      ext ⟨x, hx⟩
      revert hx
      fin_cases x <;> decide
    rw [Shamir.reconstruct, hf1, Shamir.Polynomial.reconstruct_single]
    exact mul_ne_zero (by decide) (Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
      (fun a b h => Subtype.ext (icAuthParams13.point_injective h))
      (fun a => icAuthParams13.point_nonzero a.val) i1)
  · let r4 : Fin 4 → ZMod 13 := ![5, 8, 1, 1]
    have hsh : (fun x : (Finset.univ : Finset (Fin 5)) => icAuthShift13 x.val) =
        fun x => Shamir.share icAuthParams13Deg4 r4 0 x.val := by
      ext ⟨x, _⟩
      simp only [Shamir.share, Shamir.Polynomial.sharingPolynomial, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, zero_add]
      dsimp only [icAuthParams13Deg4]
      rw [Shamir.Polynomial.eval_tailPolynomial, Fin.sum_univ_four]
      fin_cases x <;> decide
    have hauth : Shamir.authorized icAuthParams13Deg4 Finset.univ :=
      show 4 + 1 ≤ (Finset.univ : Finset (Fin 5)).card by decide
    change Shamir.reconstruct icAuthParams13Deg4 Finset.univ
      (fun x => icAuthShift13 x.val) = 0
    rw [hsh]
    exact Shamir.reconstruct_share_eq_secret icAuthParams13Deg4 r4 0 hauth

private lemma mem0_C13 : (0 : Fin 5) ∈ icAuthC13 := by decide
private lemma mem1_C13 : (1 : Fin 5) ∈ icAuthC13 := by decide

private lemma icAuthAcceptedSet_forgeSigs13 (sh : Fin 5 → ZMod 13)
    (y : Fin 5 → Fin 5 → ZMod 13) (b : Fin 5 × Fin 5 → (ZMod 13)ˣ)
    (hb : ∀ p ∈ icAuthC13, ∀ k ∉ icAuthC13, b (p, k) = 1 ∨ b (p, k) = icAuthUnit2_13)
    (cVotes : (j : icAuthC13) → Fin 5 → Bool) :
    icAuthAcceptedSet icAuthParams13
      (icAuthVotesWith icAuthC13 (icAuthStateOf sh y b)
        (icAuthOpenSigsWith icAuthC13 (icAuthStateOf sh y b)
          (icAuthForgeSigs13 (icAuthViewOf icAuthC13 (icAuthStateOf sh y b))
            (fun m => (icAuthStateOf sh y b).sigs m.val))) cVotes) =
      Finset.univ.filter fun i : Fin 5 =>
        i ∉ icAuthC13 ∨
          3 ≤ (if cVotes ⟨0, mem0_C13⟩ i then 1 else 0) +
            (if cVotes ⟨1, mem1_C13⟩ i then 1 else 0) +
            (if b (i, 2) = 1 then 1 else 0) +
            (if b (i, 3) = 1 then 1 else 0) +
            (if b (i, 4) = 1 then 1 else 0) := by
  ext i
  rw [icAuthAcceptedSet, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  by_cases hi : i ∉ icAuthC13
  · have hacc : icAuthAccepted icAuthParams13
        (icAuthVotesWith icAuthC13 (icAuthStateOf sh y b)
          (icAuthOpenSigsWith icAuthC13 (icAuthStateOf sh y b)
            (icAuthForgeSigs13 (icAuthViewOf icAuthC13 (icAuthStateOf sh y b))
              (fun m => (icAuthStateOf sh y b).sigs m.val))) cVotes) i = true :=
      icAuth_honest_always_accepted icAuthParams13 (by decide) icAuthC13 (by decide)
        { forgeSigs := icAuthForgeSigs13, forgeVotes := fun _ _ _ => cVotes } sh y b hi
    exact ⟨fun _ => Or.inl hi, fun _ => hacc⟩
  · rw [not_not] at hi
    rw [icAuthAccepted, decide_eq_true_eq, Finset.card_filter, Fin.sum_univ_five]
    have hv2 := icAuthHonestVotes_forgeSigs13 sh y b ⟨2, by decide⟩ i
      fun p hp => hb p hp 2 (by decide)
    have hv3 := icAuthHonestVotes_forgeSigs13 sh y b ⟨3, by decide⟩ i
      fun p hp => hb p hp 3 (by decide)
    have hv4 := icAuthHonestVotes_forgeSigs13 sh y b ⟨4, by decide⟩ i
      fun p hp => hb p hp 4 (by decide)
    have h2C : (2 : Fin 5) ∉ icAuthC13 := by decide
    have h3C : (3 : Fin 5) ∉ icAuthC13 := by decide
    have h4C : (4 : Fin 5) ∉ icAuthC13 := by decide
    simp only [icAuthVotesWith, mem0_C13, mem1_C13, h2C, h3C, h4C, ↓reduceDIte, hv2, hv3, hv4, hi,
      not_true_eq_false, false_or, decide_eq_true_eq]
    rfl

private lemma icAuthKey13_cases :
    (∀ p ∈ icAuthC13, ∀ k ∉ icAuthC13,
        icAuthKeyA13 (p, k) = 1 ∨ icAuthKeyA13 (p, k) = icAuthUnit2_13) ∧
      (∀ p ∈ icAuthC13, ∀ k ∉ icAuthC13,
        icAuthKeyB13 (p, k) = 1 ∨ icAuthKeyB13 (p, k) = icAuthUnit2_13) ∧
      (∀ p ∈ icAuthC13, ∀ k ∉ icAuthC13,
        icAuthKeyAB13 (p, k) = 1 ∨ icAuthKeyAB13 (p, k) = icAuthUnit2_13) := by
  refine ⟨fun p _ k _ => ?_, fun p _ k _ => ?_, fun p _ k _ => ?_⟩
  · simp only [icAuthKeyA13]
    split_ifs <;> simp
  · simp only [icAuthKeyB13]
    split_ifs <;> simp
  · simp only [icAuthKeyAB13]
    split_ifs <;> simp

/-- **Round-2-rushing positive witness (`ZMod 13`, `n = 5, t = 2`, `C = {0, 1}`):**
with party `0` shifting by `+2` and party `1` shifting by `+1` (`icAuthForgeSigs13`), the
round-2-rushing adversary `icAuthRound2RushAdv13` causes active reconstruction to fail (`≠ s`) on
all three unit-key assignments `icAuthKeyA13`, `icAuthKeyB13`, and `icAuthKeyAB13` (voting `false`
on party `1` when honest verifier `2` accepts party `0`, thereby avoiding the
`2 * 5 + 1 * (-10) = 0` Lagrange cancellation on `Finset.univ`). -/
theorem icAuthWitness13_round2Rushing_wins_all_three
    (r : Shamir.Randomness icAuthParams13) (s : ZMod 13) (y : Fin 5 → Fin 5 → ZMod 13) :
    let sh := Shamir.share icAuthParams13 r s
    let stA := icAuthStateOf sh y icAuthKeyA13
    let stB := icAuthStateOf sh y icAuthKeyB13
    let stAB := icAuthStateOf sh y icAuthKeyAB13
    icAuthReconstruct icAuthParams13 (icAuthVotes icAuthC13 icAuthRound2RushAdv13 stA)
        (icAuthOpenSigs icAuthC13 icAuthRound2RushAdv13 stA) ≠ s ∧
      icAuthReconstruct icAuthParams13 (icAuthVotes icAuthC13 icAuthRound2RushAdv13 stB)
        (icAuthOpenSigs icAuthC13 icAuthRound2RushAdv13 stB) ≠ s ∧
      icAuthReconstruct icAuthParams13 (icAuthVotes icAuthC13 icAuthRound2RushAdv13 stAB)
        (icAuthOpenSigs icAuthC13 icAuthRound2RushAdv13 stAB) ≠ s := by
  intro sh stA stB stAB
  rcases icAuthReconstruct_shift13_cases with ⟨hS0, hS1, _⟩
  rcases icAuthKey13_cases with ⟨hbA, hbB, hbAB⟩
  refine ⟨?_, ?_, ?_⟩
  · have h2A := icAuthHonestVotes_forgeSigs13 sh y icAuthKeyA13 ⟨2, by decide⟩ 0
      (fun p hp => hbA p hp 2 (by decide))
    have hset : icAuthAcceptedSet icAuthParams13
        (icAuthVotes icAuthC13 icAuthRound2RushAdv13 stA) = {0, 2, 3, 4} := by
      dsimp only [icAuthVotes, icAuthOpenSigs, icAuthRound2RushAdv13, stA, sh]
      rw [icAuthAcceptedSet_forgeSigs13 (Shamir.share icAuthParams13 r s) y icAuthKeyA13 hbA]
      dsimp only [sh] at h2A
      rw [h2A]
      decide
    rw [icAuthReconstruct, hset]
    dsimp only [icAuthOpenSigs, icAuthRound2RushAdv13, stA, sh]
    rw [icAuthReconstruct_forgeSigs13_eq r s {0, 2, 3, 4} (by decide) y icAuthKeyA13]
    exact add_ne_left.mpr hS0
  · have h2B := icAuthHonestVotes_forgeSigs13 sh y icAuthKeyB13 ⟨2, by decide⟩ 0
      (fun p hp => hbB p hp 2 (by decide))
    have hset : icAuthAcceptedSet icAuthParams13
        (icAuthVotes icAuthC13 icAuthRound2RushAdv13 stB) = {1, 2, 3, 4} := by
      dsimp only [icAuthVotes, icAuthOpenSigs, icAuthRound2RushAdv13, stB, sh]
      rw [icAuthAcceptedSet_forgeSigs13 (Shamir.share icAuthParams13 r s) y icAuthKeyB13 hbB]
      dsimp only [sh] at h2B
      rw [h2B]
      decide
    rw [icAuthReconstruct, hset]
    dsimp only [icAuthOpenSigs, icAuthRound2RushAdv13, stB, sh]
    rw [icAuthReconstruct_forgeSigs13_eq r s {1, 2, 3, 4} (by decide) y icAuthKeyB13]
    exact add_ne_left.mpr hS1
  · have h2AB := icAuthHonestVotes_forgeSigs13 sh y icAuthKeyAB13 ⟨2, by decide⟩ 0
      (fun p hp => hbAB p hp 2 (by decide))
    have hset : icAuthAcceptedSet icAuthParams13
        (icAuthVotes icAuthC13 icAuthRound2RushAdv13 stAB) = {0, 2, 3, 4} := by
      dsimp only [icAuthVotes, icAuthOpenSigs, icAuthRound2RushAdv13, stAB, sh]
      rw [icAuthAcceptedSet_forgeSigs13 (Shamir.share icAuthParams13 r s) y icAuthKeyAB13 hbAB]
      dsimp only [sh] at h2AB
      rw [h2AB]
      decide
    rw [icAuthReconstruct, hset]
    dsimp only [icAuthOpenSigs, icAuthRound2RushAdv13, stAB, sh]
    rw [icAuthReconstruct_forgeSigs13_eq r s {0, 2, 3, 4} (by decide) y icAuthKeyAB13]
    exact add_ne_left.mpr hS0

private lemma icAuthVotes_oblivious13_eq (sh : Fin 5 → ZMod 13)
    (y : Fin 5 → Fin 5 → ZMod 13)
    (oblivVotes :
      ICAuthCoalitionView (ZMod 13) 5 icAuthC13 →
        (Fin 5 → BatchSignature (ZMod 13) 5) → (j : icAuthC13) → Fin 5 → Bool)
    {b : Fin 5 × Fin 5 → (ZMod 13)ˣ}
    (hb : ∀ k, b (k, 0) = icAuthUnit2_13 ∧ b (k, 1) = icAuthUnit2_13) :
    let adv : ICAuthAdversary (ZMod 13) 5 icAuthC13 :=
      { forgeSigs := icAuthForgeSigs13, forgeVotes := fun view oS _ => oblivVotes view oS }
    let stA := icAuthStateOf sh y icAuthKeyA13
    let st := icAuthStateOf sh y b
    icAuthVotes icAuthC13 adv st =
      icAuthVotesWith icAuthC13 st (icAuthOpenSigs icAuthC13 adv st)
        (oblivVotes (icAuthViewOf icAuthC13 stA) (icAuthOpenSigs icAuthC13 adv stA)) := by
  intro adv stA st
  have hv : icAuthViewOf icAuthC13 st = icAuthViewOf icAuthC13 stA := by
    refine ICAuthCoalitionView.ext rfl (funext fun k => funext fun ⟨j, hj⟩ => ?_)
    have hj01 : j = 0 ∨ j = 1 := by simpa [icAuthC13] using hj
    rcases hj01 with rfl | rfl
    · simp [st, stA, icAuthViewOf, icAuthStateOf, icAuthKeyA13, (hb k).1]
    · simp [st, stA, icAuthViewOf, icAuthStateOf, icAuthKeyA13, (hb k).2]
  have ho : icAuthOpenSigs icAuthC13 adv st = icAuthOpenSigs icAuthC13 adv stA :=
    funext fun _ => by
      dsimp only [icAuthOpenSigs, icAuthOpenSigsWith, st, stA]
      rw [hv]
      rfl
  simp only [icAuthVotes, adv, hv, ho]

private lemma icAuthAccepted_forgeSigs13_corruptVotes (r : Shamir.Randomness icAuthParams13)
    (s : ZMod 13) (y : Fin 5 → Fin 5 → ZMod 13) (b : Fin 5 × Fin 5 → (ZMod 13)ˣ)
    (hb : ∀ p ∈ icAuthC13, ∀ k ∉ icAuthC13, b (p, k) = 1 ∨ b (p, k) = icAuthUnit2_13)
    (adv : ICAuthAdversary (ZMod 13) 5 icAuthC13) (hadv : adv.forgeSigs = icAuthForgeSigs13)
    (cV : (j : icAuthC13) → Fin 5 → Bool)
    (hvotes : icAuthVotes icAuthC13 adv (icAuthStateOf (Shamir.share icAuthParams13 r s) y b) =
      icAuthVotesWith icAuthC13 (icAuthStateOf (Shamir.share icAuthParams13 r s) y b)
        (icAuthOpenSigs icAuthC13 adv (icAuthStateOf (Shamir.share icAuthParams13 r s) y b)) cV)
    (hne : icAuthReconstruct icAuthParams13
      (icAuthVotes icAuthC13 adv (icAuthStateOf (Shamir.share icAuthParams13 r s) y b))
      (icAuthOpenSigs icAuthC13 adv (icAuthStateOf (Shamir.share icAuthParams13 r s) y b)) ≠ s) :
    ∃ i ∈ icAuthC13,
      3 ≤ (if cV ⟨0, mem0_C13⟩ i then 1 else 0) +
        (if cV ⟨1, mem1_C13⟩ i then 1 else 0) +
        (if b (i, 2) = 1 then 1 else 0) +
        (if b (i, 3) = 1 then 1 else 0) +
        (if b (i, 4) = 1 then 1 else 0) := by
  rw [hvotes] at hne
  obtain ⟨i, hiAcc, hiC, _⟩ :=
    icAuth_accepted_forgery_with_of_ne icAuthParams13 (by decide) icAuthC13 (by decide) r s y b
      _ cV hne
  rw [hadv, icAuthAcceptedSet_forgeSigs13 _ y b hb cV, Finset.mem_filter] at hiAcc
  exact ⟨i, hiC, hiAcc.2.resolve_left (not_not.mpr hiC)⟩

/-- **Round-2-oblivious impossibility witness (`ZMod 13`, `n = 5, t = 2`, `C = {0, 1}`):**
no round-2-oblivious voting rule `oblivVotes` (ignoring honest round-2 votes) paired with
`icAuthForgeSigs13` can fail reconstruction on all three of `icAuthKeyA13`, `icAuthKeyB13`, and
`icAuthKeyAB13`, because `icAuthViewOf` and `icAuthOpenSigs` coincide across all three states and
requiring both corrupt parties to vote `true` on `0` (for `A`) and on `1` (for `B`) forces
`icAuthAcceptedSet = Finset.univ` and exact Lagrange cancellation back to `s` on `AB`. -/
theorem icAuthWitness13_oblivious_cannot_win_all_three
    (r : Shamir.Randomness icAuthParams13) (s : ZMod 13) (y : Fin 5 → Fin 5 → ZMod 13)
    (oblivVotes :
      ICAuthCoalitionView (ZMod 13) 5 icAuthC13 →
        (Fin 5 → BatchSignature (ZMod 13) 5) → (j : icAuthC13) → Fin 5 → Bool) :
    let sh := Shamir.share icAuthParams13 r s
    let stA := icAuthStateOf sh y icAuthKeyA13
    let stB := icAuthStateOf sh y icAuthKeyB13
    let stAB := icAuthStateOf sh y icAuthKeyAB13
    let adv : ICAuthAdversary (ZMod 13) 5 icAuthC13 :=
      { forgeSigs := icAuthForgeSigs13
        forgeVotes := fun view oS _ => oblivVotes view oS }
    ¬ (icAuthReconstruct icAuthParams13 (icAuthVotes icAuthC13 adv stA)
          (icAuthOpenSigs icAuthC13 adv stA) ≠ s ∧
        icAuthReconstruct icAuthParams13 (icAuthVotes icAuthC13 adv stB)
          (icAuthOpenSigs icAuthC13 adv stB) ≠ s ∧
        icAuthReconstruct icAuthParams13 (icAuthVotes icAuthC13 adv stAB)
          (icAuthOpenSigs icAuthC13 adv stAB) ≠ s) := by
  intro sh stA stB stAB adv ⟨hA, hB, hAB⟩
  rcases icAuthKey13_cases with ⟨hbA, hbB, hbAB⟩
  let cV := oblivVotes (icAuthViewOf icAuthC13 stA) (icAuthOpenSigs icAuthC13 adv stA)
  obtain ⟨iA, hiAC, hcntA⟩ := icAuthAccepted_forgeSigs13_corruptVotes r s y icAuthKeyA13 hbA
    adv rfl cV rfl hA
  obtain ⟨iB, hiBC, hcntB⟩ := icAuthAccepted_forgeSigs13_corruptVotes r s y icAuthKeyB13 hbB
    adv rfl cV (icAuthVotes_oblivious13_eq sh y oblivVotes fun k => by fin_cases k <;> decide) hB
  have hc0 : cV ⟨0, mem0_C13⟩ 0 = true ∧ cV ⟨1, mem1_C13⟩ 0 = true := by
    have hiA01 : iA = 0 ∨ iA = 1 := by
      revert hiAC
      fin_cases iA <;> decide
    generalize cV = f at hcntA ⊢
    rcases hiA01 with rfl | rfl <;> revert hcntA <;>
      cases f ⟨0, mem0_C13⟩ 0 <;> cases f ⟨1, mem1_C13⟩ 0 <;>
        cases f ⟨0, mem0_C13⟩ 1 <;> cases f ⟨1, mem1_C13⟩ 1 <;> decide
  have hc1 : cV ⟨0, mem0_C13⟩ 1 = true ∧ cV ⟨1, mem1_C13⟩ 1 = true := by
    have hiB01 : iB = 0 ∨ iB = 1 := by
      revert hiBC
      fin_cases iB <;> decide
    generalize cV = f at hcntB ⊢
    rcases hiB01 with rfl | rfl <;> revert hcntB <;>
      cases f ⟨0, mem0_C13⟩ 0 <;> cases f ⟨1, mem1_C13⟩ 0 <;>
        cases f ⟨0, mem0_C13⟩ 1 <;> cases f ⟨1, mem1_C13⟩ 1 <;> decide
  have hsetAB : icAuthAcceptedSet icAuthParams13 (icAuthVotes icAuthC13 adv stAB) =
      Finset.univ := by
    have hcAB : icAuthVotes icAuthC13 adv stAB =
        icAuthVotesWith icAuthC13 stAB (icAuthOpenSigs icAuthC13 adv stAB) cV :=
      icAuthVotes_oblivious13_eq sh y oblivVotes fun k => by fin_cases k <;> decide
    refine (congrArg (icAuthAcceptedSet icAuthParams13) hcAB).trans
      ((icAuthAcceptedSet_forgeSigs13 sh y icAuthKeyAB13 hbAB cV).trans
        (Finset.eq_univ_iff_forall.mpr fun i => ?_))
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    fin_cases i
    · dsimp only
      rw [show (⟨0, by decide⟩ : Fin 5) = 0 from rfl, hc0.1, hc0.2]
      exact Or.inr (by decide)
    · dsimp only
      rw [show (⟨1, by decide⟩ : Fin 5) = 1 from rfl, hc1.1, hc1.2]
      exact Or.inr (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  refine hAB ?_
  rw [icAuthReconstruct, hsetAB]
  dsimp only [icAuthOpenSigs, adv, stAB, sh]
  rw [icAuthReconstruct_forgeSigs13_eq r s Finset.univ (by decide) y icAuthKeyAB13,
    icAuthReconstruct_shift13_cases.2.2, add_zero]

/-- **Positive & non-vacuous stateful `ProbComp` round-2-rushing soundness witness (`ZMod 13`,
`n = 5, t = 2`, `C = {0, 1}`):** `icAuthProb_reconstruct_sound_le` and
`icAuthReconstruct_succWithin` bound the stateful coin-flipping round-2-rushing adversary
`icAuthProbRushAdv13` by `≤ 1 / 2`, while `icAuthProbRushAdv13` achieves strictly positive
reconstruction-failure probability (`0 < Game.succProbability ...`). -/
theorem icAuthWitness13_probRound2Rushing_sound (s : ZMod 13) :
    let actAdv : ICAuthActiveAdversary (fun _ => ZMod 13) (fun _ => 5) :=
      { corrupt := fun _ => icAuthC13
        adv := fun _ => icAuthProbRushAdv13 }
    ((icAuthProbRun icAuthParams13 icAuthC13 icAuthProbRushAdv13 s).toOuterMeasure
        {s' | s' ≠ s}).toReal ≤ (1 : ℝ) / 2 ∧
      Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParams13) (fun _ => s))
        (fun κ (_ : Unit) adv => (adv.corrupt κ).card ≤ 2)
        (fun _ _ => (1 : ℝ≥0) / 2) ∧
      0 < Game.succProbability
        (icAuthReconstructGame (fun _ => icAuthParams13) (fun _ => s) actAdv 0) := by
  intro actAdv
  have hreal : ((icAuthProbRun icAuthParams13 icAuthC13 icAuthProbRushAdv13 s).toOuterMeasure
      {s' | s' ≠ s}).toReal ≤ (1 : ℝ) / 2 := by
    have h := icAuthProb_reconstruct_sound_le icAuthParams13 (by decide) icAuthC13 (by decide)
      icAuthProbRushAdv13 s
    rw [ZMod.card 13] at h
    change _ ≤ ((2 * (5 - 2) : ℕ) : ℝ) / ((13 : ℝ) - 1) at h
    exact h.trans (by norm_num)
  have hwithin : Game.SuccWithin (icAuthReconstructGame (fun _ => icAuthParams13) (fun _ => s))
      (fun κ (_ : Unit) adv => (adv.corrupt κ).card ≤ 2) (fun _ _ => (1 : ℝ≥0) / 2) := by
    refine (icAuthReconstruct_succWithin (F := fun _ => ZMod 13) (n := fun _ => 5)
      (fun _ => icAuthParams13) (fun κ (_ : Unit) adv => (adv.corrupt κ).card ≤ 2)
      (fun _ => by decide) (fun _ _ _ hw => hw) (fun _ => s)).mono fun _ _ => ?_
    rw [ZMod.card 13]
    change (((2 * (5 - 2) : ℕ) : ℝ≥0) / ((13 : ℝ≥0) - 1)) ≤ (1 : ℝ≥0) / 2
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  refine ⟨hreal, hwithin, ?_⟩
  rw [pos_iff_ne_zero]
  intro hzero
  have hpure := Game.succProbability_eq_zero_iff.mp hzero
  have hsupp : true ∈ (icAuthReconstructGame (fun _ => icAuthParams13) (fun _ => s) actAdv
      0).support := by
    let stA := icAuthStateOf (Shamir.share icAuthParams13 0 s) 0 icAuthKeyA13
    have hA_ne :=
      (icAuthWitness13_round2Rushing_wins_all_three 0 s 0).1
    rw [icAuthReconstructGame, PMF.mem_support_map_iff]
    refine ⟨icAuthReconstruct icAuthParams13
      (icAuthVotes icAuthC13 icAuthRound2RushAdv13 stA)
      (icAuthOpenSigs icAuthC13 icAuthRound2RushAdv13 stA), ?_, decide_eq_true hA_ne⟩
    rw [icAuthProbRun, icAuthShare, PMF.mem_support_bind_iff]
    refine ⟨stA, (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨0, Cslib.Probability.PMF.mem_support_uniformOfFintype _, ?_⟩, ?_⟩
    · rw [icAuthVectors, PMF.mem_support_map_iff]
      exact ⟨(0, icAuthKeyA13), Cslib.Probability.PMF.mem_support_uniformOfFintype _, rfl⟩
    · rw [PMF.mem_support_map_iff]
      refine ⟨(icAuthOpenSigs icAuthC13 icAuthRound2RushAdv13 stA,
        icAuthVotes icAuthC13 icAuthRound2RushAdv13 stA), ?_, rfl⟩
      rw [show actAdv.adv 0 = icAuthProbRushAdv13 from rfl, icAuthProbTranscript,
        icAuthProbRushAdv13, ICAuthProbAdversary.ofStateful]
      simp only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      refine ⟨true, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
        false, Cslib.Probability.PMF.mem_support_uniformOfFintype _, ?_⟩
      ext <;> rfl
  rw [hpure, PMF.support_pure, Set.mem_singleton_iff] at hsupp
  exact Bool.false_ne_true.symm hsupp

end ConcreteWitnesses

end CslibFrontierTests.Crypto.MPCICPAuthenticatedShamir
