/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb
public import CslibFrontier.Languages.Probabilistic.UniformNat

import CslibFrontier.Crypto.Game.DyadicHybrid
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Static Round Indexing and Setup-Averaged Fair-Coin DDH-OT Composition Bounds

Tracks static 2-party oracle sub-coalitions across `seqBatchOTSchedule 1` compositions and
reflexive-oracle 2-party schedules (`AllReflOracleRounds`), and establishes setup-averaged concrete
hybrid reductions composing any `otSpec (F.Carrier d)`-hybrid protocol family `P d` with
`F.ddhOTProbProtocol nSec d` (`CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb`) in
`noOracleWorld`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.senderOracleRounds`, `Cslib.Crypto.Protocols.MPC.AllReflOracleRounds`,
  `Cslib.Crypto.Protocols.MPC.seqOT1Schedule`, `Cslib.Crypto.Protocols.MPC.DDHOTComposedView`,
  `Cslib.Crypto.Protocols.MPC.DDHOTComposedDist`,
  `Cslib.Crypto.Protocols.MPC.ddhOTProbRoundEnvProg`,
  `Cslib.Crypto.Protocols.MPC.ddhOTProbHybridDistinguisher`.

## Main results

* `Cslib.Crypto.Protocols.MPC.receiverOracleRounds_compose_one`,
  `Cslib.Crypto.Protocols.MPC.receiverOracleRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.senderOracleRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.allReflOracleRounds_replicate_refl`,
  `Cslib.Crypto.Protocols.MPC.allReflOracleRounds_compose`,
  `Cslib.Crypto.Protocols.MPC.nthOracleSubCoalition_of_allReflOracleRounds`,
  `Cslib.Crypto.Protocols.MPC.receiverOracleRounds_of_allReflOracleRounds`,
  `Cslib.Crypto.Protocols.MPC.senderOracleRounds_of_allReflOracleRounds`,
  `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_le`,
  `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_le_mul_hybrid`,
  `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_refl_le_add`,
  `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_refl_le`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### Static Sender/Receiver Round Indexing -/

/-- Oracle round indices `j < sc.oracleRounds` whose sub-coalition is `{0}` (corrupted sender). -/
@[expose] def senderOracleRounds {m : ℕ} {G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec G)) : Finset ℕ :=
  (Finset.range sc.oracleRounds).filter fun j => nthOracleSubCoalition I sc j = some {0}

/-- Single-round sequential batch-OT lift of an `otSpec M` schedule to `otSpec G`. -/
abbrev seqOT1Schedule (G : Type) {m : ℕ} {M : Type} (sc₀ : Schedule m (otSpec M)) :
    Schedule m (otSpec G) :=
  Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc₀

/-- Party view after composing an `otSpec G` schedule with `ddhOTSchedule G`. -/
abbrev DDHOTComposedView (G : Type) {m : ℕ} (In Coins : Fin m → Type)
    (sc : Schedule m (otSpec G)) (i : Fin m) : Type :=
  PartyView In
    (Schedule.ComposedCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool)) Coins sc)
    (Schedule.compose (fun _ => ddhOTSchedule G) sc) i

/-- Distinguisher family for an `otSpec (F.Carrier d)`-hybrid protocol composed with
`F.ddhOTProbProtocol`. -/
abbrev DDHOTComposedDist (F : PrimeOrderGroupFamily) {m : ℕ}
    (sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d)))
    (In Coins₁ Out : F.Desc → Fin m → Type) (I : Finset (Fin m)) : Type :=
  (n : ℕ) → (d : F.Desc) →
    ((i : I) → DDHOTComposedView (F.Carrier d) (In d) (Coins₁ d) (sc₁ d) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool

private theorem oracleRounds_seqOT1Schedule {m : ℕ} {M : Type} (sc₀ : Schedule m (otSpec M))
    (G : Type) : (seqOT1Schedule G sc₀).oracleRounds = sc₀.oracleRounds := by
  simpa only [one_mul] using Schedule.oracleRounds_compose_const sc₀ _ 1
    fun _ => oracleRounds_seqBatchOTSchedule 1 G

private theorem nthOracleSubCoalition_seqOT1Schedule {m : ℕ} {M G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec M)) (j : ℕ) :
    nthOracleSubCoalition I (seqOT1Schedule G sc) j = nthOracleSubCoalition I sc j := by
  induction sc generalizing j with
  | nil => rfl
  | cons step _ ih =>
    cases step with
    | message _ _ _ => exact ih j
    | oracle _ _ => cases j with
      | zero => rfl
      | succ j' => exact ih j'

/-- Single-round `seqBatchOTSchedule 1 G` composition preserves `receiverOracleRounds`. -/
theorem receiverOracleRounds_compose_one {m : ℕ} {M G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec M)) :
    receiverOracleRounds I (seqOT1Schedule G sc) = receiverOracleRounds I sc := by
  ext j
  simp only [receiverOracleRounds, Finset.mem_filter, Finset.mem_range,
    oracleRounds_seqOT1Schedule, nthOracleSubCoalition_seqOT1Schedule]

private theorem nthOracleSubCoalition_empty_ne_singleton {m : ℕ} {G : Type}
    (sc : Schedule m (otSpec G)) (j : ℕ) (p : Fin 2) :
    nthOracleSubCoalition (∅ : Finset (Fin m)) sc j ≠ some {p} := by
  induction sc generalizing j with
  | nil => rintro ⟨⟩
  | cons step _ ih =>
    cases step with
    | message _ _ _ => exact ih j
    | oracle _ parties => cases j with
      | zero =>
        intro h
        exact absurd (Option.some.inj h ▸ Finset.mem_singleton_self p) (by simp [subCoalition])
      | succ j' => exact ih j'

/-- When `I = ∅`, no oracle round has corrupted receiver `{1}`. -/
@[simp]
theorem receiverOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    receiverOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  simp [receiverOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-- When `I = ∅`, no oracle round has corrupted sender `{0}`. -/
@[simp]
theorem senderOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    senderOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  simp [senderOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-- A schedule whose oracle rounds all preserve slot indices (`(parties s).val = s.val`). -/
@[expose] def AllReflOracleRounds {m : ℕ} {spec : MultiOracleSpec} (sc : Schedule m spec) : Prop :=
  ∀ r ∈ sc, ∀ (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m),
    r = .oracle op parties → ∀ s : Fin (spec.arity op), (parties s).val = s.val

/-- `AllReflOracleRounds` holds for `List.replicate k (.oracle op parties)` when `parties`
preserves slot indices. -/
theorem allReflOracleRounds_replicate_refl {m : ℕ} {spec : MultiOracleSpec} (k : ℕ) (op : spec.Op)
    (parties : Fin (spec.arity op) ↪ Fin m) (hp : ∀ s, (parties s).val = s.val) :
    AllReflOracleRounds (List.replicate k (Round.oracle op parties)) := by
  intro r hr _ _ heq s
  rw [List.eq_of_mem_replicate hr] at heq
  cases heq
  exact hp s

/-- `AllReflOracleRounds` is preserved by `Schedule.compose`. -/
theorem allReflOracleRounds_compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (h₁ : AllReflOracleRounds sc₁) (h₂ : ∀ op, AllReflOracleRounds (sc₂ op)) :
    AllReflOracleRounds (Schedule.compose sc₂ sc₁) := by
  induction sc₁ with
  | nil =>
    intro _ hr
    cases hr
  | cons r _ ih =>
    have hrest : AllReflOracleRounds _ := fun r' hr' => h₁ r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message _ _ _ =>
      intro r' hr' _ _ heq
      rcases List.mem_cons.mp hr' with rfl | hmem
      · cases heq
      · exact ih hrest r' hmem _ _ heq
    | oracle op parties =>
      intro r' hr' _ _ heq s
      rcases List.mem_append.mp hr' with hmem | hmem
      · rcases List.mem_map.mp hmem with ⟨r₀, hr₀, rfl⟩
        cases r₀ with
        | message _ _ _ => cases heq
        | oracle op₀ parties₀ =>
          cases heq
          exact (h₁ _ List.mem_cons_self op parties rfl (parties₀ s)).trans
            (h₂ op _ hr₀ _ _ rfl s)
      · exact ih hrest r' hmem _ _ heq s

/-- Under `AllReflOracleRounds`, every `otSpec G` oracle round `j < sc.oracleRounds` has static
sub-coalition `some I`. -/
@[scoped grind =]
theorem nthOracleSubCoalition_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) (j : ℕ) :
    nthOracleSubCoalition I sc j = if j < sc.oracleRounds then some I else none := by
  induction sc generalizing j with
  | nil => rfl
  | cons r rs ih =>
    have hrest : AllReflOracleRounds rs := fun r' hr' => hrefl r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message _ _ _ => exact ih hrest j
    | oracle op parties =>
      obtain rfl : parties = Function.Embedding.refl (Fin 2) :=
        Function.Embedding.ext fun s => Fin.ext (hrefl _ List.mem_cons_self op parties rfl s)
      cases j with
      | zero =>
        change some (subCoalition (Function.Embedding.refl (Fin 2)) I) =
          if 0 < Schedule.oracleRounds rs + 1 then some I else none
        simp [subCoalition]
      | succ j =>
        change nthOracleSubCoalition I rs j =
          if j + 1 < Schedule.oracleRounds rs + 1 then some I else none
        simpa only [Nat.succ_lt_succ_iff] using ih hrest j

private theorem filter_nthOracleSubCoalition_of_allReflOracleRounds {G : Type}
    {sc : Schedule 2 (otSpec G)} (hrefl : AllReflOracleRounds sc) (I J : Finset (Fin 2)) :
    (Finset.range sc.oracleRounds).filter (fun j => nthOracleSubCoalition I sc j = some J) =
      if I = J then Finset.range sc.oracleRounds else ∅ := by
  ext j
  split_ifs <;>
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false] <;>
    grind

/-- Under `AllReflOracleRounds`, `receiverOracleRounds I sc` is `Finset.range sc.oracleRounds` when
`I = {1}` and `∅` otherwise. -/
theorem receiverOracleRounds_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) :
    receiverOracleRounds I sc = if I = {1} then Finset.range sc.oracleRounds else ∅ :=
  filter_nthOracleSubCoalition_of_allReflOracleRounds hrefl I {1}

/-- Under `AllReflOracleRounds`, `senderOracleRounds I sc` is `Finset.range sc.oracleRounds` when
`I = {0}` and `∅` otherwise. -/
theorem senderOracleRounds_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) :
    senderOracleRounds I sc = if I = {0} then Finset.range sc.oracleRounds else ∅ :=
  filter_nthOracleSubCoalition_of_allReflOracleRounds hrefl I {0}

/-! ### Round Environment and Hybrid Distinguisher -/

/-- Programmatic `j`-th hybrid round environment for composing a family `P` of
`otSpec (F.Carrier d)`-hybrid protocols with `F.ddhOTProbProtocol`. -/
@[expose] noncomputable def ddhOTProbRoundEnvProg (F : PrimeOrderGroupFamily)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (D : DDHOTComposedDist F sc₁ In Coins₁ Out I) (j n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))) :=
  composeRoundEnvProg (P d) (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
    (fun _ => F.ddhOTProbSimAll n d) I (x n d) (D n d) j

/-- Single dyadic-index hybrid DDH distinguisher for composing a family `P` of
`otSpec (F.Carrier d)`-hybrid protocols with `F.ddhOTProbProtocol`: draws `j` uniformly from
`0, ..., dyadicSize R - 1` via `ProbComp.sampleDyadicIndex R`, runs
`F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)` when `j < R`, and returns
`false` otherwise. -/
@[expose] noncomputable def ddhOTProbHybridDistinguisher (F : PrimeOrderGroupFamily) (R : ℕ)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (D : DDHOTComposedDist F sc₁ In Coins₁ Out I) : F.DDHDistinguisher :=
  fun n d u v w => do
    let j ← ProbComp.sampleDyadicIndex R
    if j < R then
      F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j) n d u v w
    else pure false

/-! ### Shared Hybrid-Game Plumbing -/

section HybridHelpers

private abbrev DDHOTRoundOutcome (F : PrimeOrderGroupFamily) (d : F.Desc) : Type :=
  Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d)) (fun _ => ddhOTSchedule (F.Carrier d))
    (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))

variable (F : PrimeOrderGroupFamily)

private noncomputable abbrev ddhOTProbIdealRoundGame (nSec : ℕ) (d : F.Desc) :
    DDHOTRoundOutcome F d → Game :=
  roundGame fun op J q =>
    ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll nSec d J) q)

private noncomputable abbrev ddhOTProbRealRoundGame (nSec : ℕ) (d : F.Desc) :
    DDHOTRoundOutcome F d → Game :=
  roundGame fun _ J q => (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q

private theorem advantage_ddhOTProb_roundGame_ne_receiver_le (setup : PMF F.Desc) (nSec : ℕ)
    (subJ : Option (Finset (Fin 2))) (hrecv : subJ ≠ some {1})
    (env : (d : F.Desc) → PMF (DDHOTRoundOutcome F d))
    (hcoal : ∀ d c, Sum.inr c ∈ (env d).support → subJ = some c.coalition) :
    Game.advantage
      (setup.bind fun d => (env d).bind (ddhOTProbIdealRoundGame F nSec d))
      (setup.bind fun d => (env d).bind (ddhOTProbRealRoundGame F nSec d)) ≤
      if subJ = some {0} then (2 / 2 ^ nSec : ℝ≥0) else 0 := by
  peel_binds d r
  cases r with
  | inl b => simp [ddhOTProbIdealRoundGame, ddhOTProbRealRoundGame, roundGame]
  | inr c =>
    by_cases hsend : subJ = some {0}
    · rcases c with ⟨op, J, query, guess⟩
      obtain rfl : J = {0} := Option.some.inj ((hcoal d _ r_mem).symm.trans hsend)
      simpa only [hsend, ↓reduceIte, ddhOTProbIdealRoundGame, ddhOTProbRealRoundGame, roundGame,
        Sum.elim_inr, otWorld, semiHonestAdvantage, ProbComp.eval_bind,
        F.ddhOTProbSimAll_sender] using
        F.semiHonestAdvantage_ddhOTProb_sender_le nSec d query guess
    · simpa only [hsend, ↓reduceIte, ddhOTProbIdealRoundGame, ddhOTProbRealRoundGame, roundGame,
        Sum.elim_inr, otWorld,
        F.idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne nSec d
          (fun h1 => hrecv ((hcoal d c r_mem).trans (congrArg some h1)))
          (fun h0 => hsend ((hcoal d c r_mem).trans (congrArg some h0))) c.query] using
        (Game.advantage_self _).le

private theorem sum_receiver_sender_eq_range_static (R : ℕ)
    (sub : ℕ → Option (Finset (Fin 2))) (ddh : ℕ → ℝ≥0) (cS cR : ℝ≥0) :
    (∑ j ∈ (Finset.range R).filter (fun j => sub j = some {1}), ddh j) +
        (((Finset.range R).filter (fun j => sub j = some {0})).card : ℝ≥0) * cS +
        (((Finset.range R).filter (fun j => sub j = some {1})).card : ℝ≥0) * cR =
      ∑ j ∈ Finset.range R,
        (if sub j = some {1} then ddh j + cR else if sub j = some {0} then cS else 0) := by
  have hdisj : ∀ j ∈ Finset.range R,
      (if sub j = some {1} then ddh j + cR else if sub j = some {0} then cS else 0) =
      (if sub j = some {1} then ddh j else 0) + (if sub j = some {0} then cS else 0) +
      (if sub j = some {1} then cR else 0) := fun j _ => by
    by_cases h1 : sub j = some {1} <;> by_cases h0 : sub j = some {0} <;> simp [h1, h0]
  rw [Finset.sum_congr rfl hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem bind_sampleDyadicIndex_comm {α : Type} (R : ℕ) (μ : PMF α) (f : ℕ → α → PMF Bool) :
    (μ.bind fun a => (ProbComp.eval (ProbComp.sampleDyadicIndex R)).bind fun j =>
      if j < R then f j a else PMF.pure false) =
    (ProbComp.eval (ProbComp.sampleDyadicIndex R)).bind fun j =>
      if j < R then μ.bind (f j) else PMF.pure false := by
  pmf_swap
  split_ifs <;> simp [PMF.bind_const]

private theorem abs_sub_sub_le_advantage_add {H₀ H₁ G₀ G₁ : Game} {a b : ℝ≥0}
    (h₁ : Game.advantage H₀ G₁ ≤ a) (h₂ : Game.advantage G₀ H₁ ≤ b) :
    |((Game.succProbability H₀ : ℝ) - Game.succProbability H₁) -
      ((Game.succProbability G₁ : ℝ) - Game.succProbability G₀)| ≤ ((a + b : ℝ≥0) : ℝ) := by
  rw [show ((Game.succProbability H₀ : ℝ) - Game.succProbability H₁) -
        ((Game.succProbability G₁ : ℝ) - Game.succProbability G₀) =
      ((Game.succProbability H₀ : ℝ) - Game.succProbability G₁) +
      ((Game.succProbability G₀ : ℝ) - Game.succProbability H₁) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [← Game.coe_advantage, ← Game.coe_advantage, NNReal.coe_add]
  exact add_le_add (NNReal.coe_le_coe.mpr h₁) (NNReal.coe_le_coe.mpr h₂)

private theorem advantage_hybrid_telescope_le (R : ℕ) (H realG randG : ℕ → Game)
    (hybReal hybRand : Game) (err : ℕ → ℝ≥0)
    (hreal : (dyadicSize R : ℝ) * (Game.succProbability hybReal : ℝ) =
      ∑ j ∈ Finset.range R, (Game.succProbability (realG j) : ℝ))
    (hrand : (dyadicSize R : ℝ) * (Game.succProbability hybRand : ℝ) =
      ∑ j ∈ Finset.range R, (Game.succProbability (randG j) : ℝ))
    (herr : ∀ j ∈ Finset.range R,
      |((Game.succProbability (H j) : ℝ) - (Game.succProbability (H (j + 1)) : ℝ)) -
        ((Game.succProbability (randG j) : ℝ) - (Game.succProbability (realG j) : ℝ))| ≤
      (err j : ℝ)) :
    Game.advantage (H 0) (H R) ≤
      (dyadicSize R : ℝ≥0) * Game.advantage hybReal hybRand + ∑ j ∈ Finset.range R, err j := by
  let Δhyb : ℝ := (dyadicSize R : ℝ) *
    ((Game.succProbability hybRand : ℝ) - (Game.succProbability hybReal : ℝ))
  have hhyb : Δhyb = ∑ j ∈ Finset.range R,
      ((Game.succProbability (randG j) : ℝ) - (Game.succProbability (realG j) : ℝ)) := by
    dsimp only [Δhyb]
    rw [mul_sub, hrand, hreal, Finset.sum_sub_distrib]
  rw [← NNReal.coe_le_coe, Game.coe_advantage,
    show (Game.succProbability (H 0) : ℝ) - (Game.succProbability (H R) : ℝ) =
      Δhyb + (((Game.succProbability (H 0) : ℝ) - (Game.succProbability (H R) : ℝ)) - Δhyb) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sum]
  refine add_le_add ?_ ?_
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm, ← Game.coe_advantage]
  · rw [(Finset.sum_range_sub' (fun j => (Game.succProbability (H j) : ℝ)) R).symm,
      hhyb, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum herr)

private theorem succProbability_ddhHybrid_eq_sum (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    (dist : ℕ → F.DDHDistinguisher) (isReal : Bool) :
    let hyb : F.DDHDistinguisher := fun n d u v w => do
      let j ← ProbComp.sampleDyadicIndex R
      if j < R then dist j n d u v w else pure false
    let G := if isReal then F.ddhRealGame setup else F.ddhRandomGame setup
    (dyadicSize R : ℝ) * (Game.succProbability (G hyb nSec) : ℝ) =
      ∑ j ∈ Finset.range R, (Game.succProbability (G (dist j) nSec) : ℝ) := by
  intro hyb G
  cases isReal <;>
    simpa only [G, hyb, Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRandomGame_eq,
      PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, eval_ddhRandomExperiment,
      eval_ddhRealExperiment, ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure,
      bind_sampleDyadicIndex_comm] using
      Game.succProbability_bind_sampleDyadicIndex_ite_lt R _

section ProtocolHybrid

variable {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
  {In Coins₁ Out : F.Desc → Fin m → Type}
  (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))

private theorem setupSemiHonestAdvantage_eq_zero_of_support (setup : PMF F.Desc)
    (f : (d : F.Desc) → Functionality m (In d) (Out d)) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (d : F.Desc) → (i : Fin m) → In d i)
    (hP : ∀ d ∈ setup.support, ProbComp.eval (idealJoint (f d) I (S₁ d) (x d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x d))
    (D : (d : F.Desc) → ((i : I) → PartyView (In d) (Coins₁ d) (sc₁ d) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage setup P (fun d => otWorld (F.Carrier d)) f I S₁ x D = 0 := by
  unfold setupSemiHonestAdvantage
  rw [PMF.bind_congr_on_support setup _ _ fun d hd => by rw [hP d hd], Game.advantage_self]

variable (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
  (D : DDHOTComposedDist F sc₁ In Coins₁ Out I)

private noncomputable abbrev composedAdv (setup : PMF F.Desc) (nSec : ℕ)
    (f : (d : F.Desc) → Functionality m (In d) (Out d))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I) : ℝ≥0 :=
  setupSemiHonestAdvantage setup (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d)
    (fun _ => noOracleWorld) f I
    (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec) (D nSec)

private noncomputable abbrev outerAdv (setup : PMF F.Desc) (nSec : ℕ)
    (f : (d : F.Desc) → Functionality m (In d) (Out d))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I) : ℝ≥0 :=
  setupSemiHonestAdvantage setup P (fun d => otWorld (F.Carrier d)) f I S₁ (x nSec)
    (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d)
      (D nSec d))

private noncomputable def ddhOTProbHybridGame (setup : PMF F.Desc) (nSec j : ℕ) : Game :=
  setup.bind fun d =>
    (ProbComp.eval (ddhOTProbRoundEnvProg F P I x D j nSec d)).bind
      (ddhOTProbIdealRoundGame F nSec d)

private theorem eval_ddhOTProbRoundEnvProg (j nSec : ℕ) (d : F.Desc) :
    ProbComp.eval (ddhOTProbRoundEnvProg F P I x D j nSec d) =
      composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
        (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
        I (x nSec d) (D nSec d) j :=
  eval_composeRoundEnvProg _ _ _ _
    (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg _ J q) _ _ _ _ _

private theorem mem_support_ddhOTProbRoundEnvProg_coalition {j nSec : ℕ} {d : F.Desc}
    {c : RoundChallenge (spec₁ := otSpec (F.Carrier d)) (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))}
    (hc : Sum.inr c ∈ (ProbComp.eval (ddhOTProbRoundEnvProg F P I x D j nSec d)).support) :
    nthOracleSubCoalition I (sc₁ d) j = some c.coalition :=
  mem_support_composeRoundEnv_coalition_eq _ _ _ _ _ _ _ _ _
    (eval_ddhOTProbRoundEnvProg F P I x D j nSec d ▸ hc)

private theorem ddhOTProbHybridGame_succ (setup : PMF F.Desc) (nSec j : ℕ) :
    ddhOTProbHybridGame F P I x D setup nSec (j + 1) =
      setup.bind fun d =>
        (ProbComp.eval (ddhOTProbRoundEnvProg F P I x D j nSec d)).bind
          (ddhOTProbRealRoundGame F nSec d) :=
  congrArg setup.bind (funext fun d => by
    simp only [ddhOTProbIdealRoundGame, ddhOTProbRealRoundGame, eval_ddhOTProbRoundEnvProg]
    exact composeRoundEnv_succ_bind_roundGame _ _ _ _ _ _ _ _ _)

private theorem setupSemiHonestAdvantage_compose_ddhOTProb_le_add_hybrid
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    (f : (d : F.Desc) → Functionality m (In d) (Out d))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R) :
    composedAdv F P I x D (setup nSec) nSec f S₁ ≤
      outerAdv F P I x D (setup nSec) nSec f S₁ +
        Game.advantage (ddhOTProbHybridGame F P I x D (setup nSec) nSec 0)
          (ddhOTProbHybridGame F P I x D (setup nSec) nSec R) := by
  let H := ddhOTProbHybridGame F P I x D (setup nSec) nSec
  have houter : Game.advantage ((setup nSec).bind fun d => (ProbComp.eval (idealJoint (f d) I
        (composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec d))).bind
        fun r => ProbComp.eval (D nSec d r)) (H 0) = outerAdv F P I x D (setup nSec) nSec f S₁ := by
    unfold outerAdv setupSemiHonestAdvantage H ddhOTProbHybridGame ddhOTProbIdealRoundGame
    exact congrArg₂ Game.advantage
      (congrArg _ (funext fun d => by
        rw [← ProbComp.eval_bind, eval_idealJoint_composeSim_bind, ProbComp.eval_bind]))
      (congrArg _ (funext fun d => by
        rw [eval_ddhOTProbRoundEnvProg]
        exact composeRoundEnv_zero_bind_roundGame _ _ _ _ _ _ _ _))
  have hreal : ((setup nSec).bind fun d =>
        (((P d).compose fun _ => F.ddhOTProbProtocol nSec d).realJoint
          noOracleWorld I (x nSec d)).bind fun r => ProbComp.eval (D nSec d r)) = H R :=
    congrArg _ (funext fun d => by
      simp only [ddhOTProbIdealRoundGame, eval_ddhOTProbRoundEnvProg]
      exact (composeRoundEnv_bind_roundGame_of_oracleRounds_le _ _ _ _ _ _ _ _ _ (hR d)).symm)
  rw [composedAdv, setupSemiHonestAdvantage, hreal]
  game_trans (H 0) using [houter.le, le_rfl]

private theorem advantage_bind_compose_ddhOTProb_static_le (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    (f : (d : F.Desc) → Functionality m (In d) (Out d))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R) (sub : ℕ → Option (Finset (Fin 2)))
    (hsub : ∀ d j J, nthOracleSubCoalition I (sc₁ d) j = some J → sub j = some J) :
    composedAdv F P I x D (setup nSec) nSec f S₁ ≤
      outerAdv F P I x D (setup nSec) nSec f S₁ +
        ((∑ j ∈ (Finset.range R).filter (fun j => sub j = some {1}),
          Game.advantage
            (F.ddhRealGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
            (F.ddhRandomGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
          (((Finset.range R).filter (fun j => sub j = some {0})).card : ℝ≥0) * (2 / 2 ^ nSec) +
          (((Finset.range R).filter (fun j => sub j = some {1})).card : ℝ≥0) *
            (14 / 2 ^ nSec)) := by
  let E := ddhOTProbRoundEnvProg F P I x D
  let H := ddhOTProbHybridGame F P I x D (setup nSec) nSec
  refine (setupSemiHonestAdvantage_compose_ddhOTProb_le_add_hybrid F P I x D setup nSec R f S₁ hR
    ).trans (add_le_add le_rfl ((Game.advantage_hybrid_le_sum H R).trans ?_))
  rw [sum_receiver_sender_eq_range_static]
  refine Finset.sum_le_sum fun j _ => ?_
  dsimp only [H]
  rw [ddhOTProbHybridGame_succ]
  have hcoal (d : F.Desc) (c) (hc : Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support) :
      sub j = some c.coalition :=
    hsub d j c.coalition (mem_support_ddhOTProbRoundEnvProg_coalition F P I x D hc)
  by_cases hrecv : sub j = some {1}
  · simp only [hrecv, ↓reduceIte]
    exact F.advantage_bind_roundGame_ddhOTProb_le setup nSec (fun d => F.ddhOTProbSimAll nSec d)
      (fun d => F.ddhOTProbSimAll_receiver nSec d) (E j)
      fun d c hc => Option.some.inj ((hcoal d c hc).symm.trans hrecv)
  · rw [ite_eq_right hrecv]
    exact advantage_ddhOTProb_roundGame_ne_receiver_le F (setup nSec) nSec (sub j) hrecv
      (fun d => ProbComp.eval (E j nSec d)) hcoal

end ProtocolHybrid

end HybridHelpers

/-! ### Public Setup-Averaged Composition Theorems -/

section SeqBatchBounds

variable (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (nSec : ℕ)
  {m : ℕ} {M : Type} {sc₀ : Schedule m (otSpec M)}
  {In : Fin m → Type} {Coins₁ : F.Desc → Fin m → Type} {Out : Fin m → Type}
  (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (seqOT1Schedule (F.Carrier d) sc₀)
    In (Coins₁ d) Out)
  (f : Functionality m In Out) (I : Finset (Fin m))
  (S₁ : (d : F.Desc) → CoalitionSimulator (seqOT1Schedule (F.Carrier d) sc₀) In (Coins₁ d) Out I)
  (x : (n : ℕ) → F.Desc → (i : Fin m) → In i)
  (hP : ∀ d, ProbComp.eval (idealJoint f I (S₁ d) (x nSec d)) =
    (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
  (D : DDHOTComposedDist F (fun d => seqOT1Schedule (F.Carrier d) sc₀) (fun _ => In) Coins₁
    (fun _ => Out) I)

include hP

/-- General setup-averaged concrete bound for composing any family of `otSpec (F.Carrier d)`-hybrid
protocols `P d` over `Schedule.compose (fun _ => seqBatchOTSchedule 1 _) sc₀` with
`F.ddhOTProbProtocol nSec d`. -/
theorem advantage_bind_compose_ddhOTProb_le :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld)
        (fun _ => f) I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) := by
  have h := advantage_bind_compose_ddhOTProb_static_le F P I x D setup nSec sc₀.oracleRounds
    (fun _ => f) S₁ (fun d => (oracleRounds_seqOT1Schedule sc₀ (F.Carrier d)).le)
    (nthOracleSubCoalition I sc₀)
    (fun _ j _ h => (nthOracleSubCoalition_seqOT1Schedule I sc₀ j).symm.trans h)
  rw [outerAdv, setupSemiHonestAdvantage_eq_zero_of_support F P (setup nSec) (fun _ => f) I S₁
    (x nSec) (fun d _ => hP d), zero_add] at h
  exact h

/-- Single-distinguisher setup-averaged concrete bound for composing any family of
`otSpec (F.Carrier d)`-hybrid protocols `P d` over `Schedule.compose (fun _ => seqBatchOTSchedule
1 _) sc₀` with `F.ddhOTProbProtocol nSec d`, reducing to the single dyadic-index hybrid
distinguisher `ddhOTProbHybridDistinguisher F sc₀.oracleRounds P I x D`. -/
theorem advantage_bind_compose_ddhOTProb_le_mul_hybrid :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld)
        (fun _ => f) I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      (dyadicSize sc₀.oracleRounds : ℝ≥0) *
          Game.advantage
            (F.ddhRealGame setup
              (ddhOTProbHybridDistinguisher F sc₀.oracleRounds P I x D) nSec)
            (F.ddhRandomGame setup
              (ddhOTProbHybridDistinguisher F sc₀.oracleRounds P I x D) nSec) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) := by
  let R := sc₀.oracleRounds
  let E := ddhOTProbRoundEnvProg F P I x D
  let dist (j : ℕ) := F.roundEnvToDDHDistinguisher (E j)
  let H := ddhOTProbHybridGame F P I x D (setup nSec) nSec
  let err (j : ℕ) : ℝ≥0 :=
    if nthOracleSubCoalition I sc₀ j = some {1} then 14 / 2 ^ nSec
    else if nthOracleSubCoalition I sc₀ j = some {0} then 2 / 2 ^ nSec else 0
  refine (setupSemiHonestAdvantage_compose_ddhOTProb_le_add_hybrid F P I x D setup nSec R
    (fun _ => f) S₁ (fun d => (oracleRounds_seqOT1Schedule sc₀ (F.Carrier d)).le)).trans ?_
  rw [outerAdv, setupSemiHonestAdvantage_eq_zero_of_support F P (setup nSec) (fun _ => f) I S₁
    (x nSec) (fun d _ => hP d), zero_add]
  have htele := advantage_hybrid_telescope_le R H
    (fun j => F.ddhRealGame setup (dist j) nSec) (fun j => F.ddhRandomGame setup (dist j) nSec)
    (F.ddhRealGame setup (ddhOTProbHybridDistinguisher F R P I x D) nSec)
    (F.ddhRandomGame setup (ddhOTProbHybridDistinguisher F R P I x D) nSec) err
    (succProbability_ddhHybrid_eq_sum F setup nSec R dist true)
    (succProbability_ddhHybrid_eq_sum F setup nSec R dist false)
    fun j _ => by
      have hcoal (d : F.Desc) (c) (hc : Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support) :
          nthOracleSubCoalition I sc₀ j = some c.coalition :=
        (nthOracleSubCoalition_seqOT1Schedule I sc₀ j).symm.trans
          (mem_support_ddhOTProbRoundEnvProg_coalition F P I x D hc)
      dsimp only [H]
      rw [ddhOTProbHybridGame_succ]
      by_cases hrecv : nthOracleSubCoalition I sc₀ j = some {1}
      · simp only [err, hrecv, ↓reduceIte]
        have hEc : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support → c.coalition = {1} :=
          fun d c hc => Option.some.inj ((hcoal d c hc).symm.trans hrecv)
        rw [show (14 : ℝ≥0) = 7 + 7 by norm_num, add_div]
        exact abs_sub_sub_le_advantage_add
          (F.advantage_bind_roundGame_ddhOTProb_ideal_le setup nSec
            (fun d => F.ddhOTProbSimAll nSec d) (fun d => F.ddhOTProbSimAll_receiver nSec d)
            (E j) hEc)
          (F.advantage_bind_roundGame_ddhOTProb_real_le setup nSec (E j) hEc)
      · simp only [err, hrecv, ↓reduceIte]
        rw [F.ddhRealGame_roundEnvToDDHDistinguisher_eq_ddhRandomGame setup nSec (E j)
            (fun d c hc h1 => hrecv ((hcoal d c hc).trans (congrArg some h1))),
          sub_self, sub_zero, ← Game.coe_advantage]
        exact NNReal.coe_le_coe.mpr (advantage_ddhOTProb_roundGame_ne_receiver_le F (setup nSec)
          nSec (nthOracleSubCoalition I sc₀ j) hrecv (fun d => ProbComp.eval (E j nSec d)) hcoal)
  have hsum := sum_receiver_sender_eq_range_static R (nthOracleSubCoalition I sc₀) (fun _ => 0)
    (2 / 2 ^ nSec) (14 / 2 ^ nSec)
  simp only [Finset.sum_const_zero, zero_add] at hsum
  simpa only [R, err, senderOracleRounds, receiverOracleRounds, ← hsum, ← add_assoc] using htele

end SeqBatchBounds

section ReflBounds

variable (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
  {sc₁ : (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
  {In Coins₁ Out : F.Desc → Fin 2 → Type}
  (P : (d : F.Desc) → Protocol 2 (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
  (f : (d : F.Desc) → Functionality 2 (In d) (Out d)) (I : Finset (Fin 2))
  (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
  (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → In d i)

/-- General setup-averaged concrete bound for composing any 2-party `otSpec (F.Carrier d)`-hybrid
protocol family `P d` with `AllReflOracleRounds` and at most `R` oracle rounds with fair-coin
`F.ddhOTProbProtocol nSec d`, retaining the outer `setupSemiHonestAdvantage` term (unrestricted
`ProbComp` simulators, no `IsPPTOn` certificate; tracked under #1212 and #5293). -/
theorem advantage_bind_compose_ddhOTProb_refl_le_add
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R) (hrefl : ∀ d, AllReflOracleRounds (sc₁ d))
    (D : DDHOTComposedDist F sc₁ In Coins₁ Out I) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      setupSemiHonestAdvantage (setup nSec) P (fun d => otWorld (F.Carrier d)) f I S₁ (x nSec)
          (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d)
            (D nSec d)) +
        if I = {1} then
          (∑ j ∈ Finset.range R,
            Game.advantage
              (F.ddhRealGame setup
                (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
              (F.ddhRandomGame setup
                (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
            (R : ℝ≥0) * (14 / 2 ^ nSec)
        else if I = {0} then (R : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have h := advantage_bind_compose_ddhOTProb_static_le F P I x D setup nSec R f S₁ hR
    (fun _ => some I) (fun d j J hJ => by
      have := hrefl d
      grind)
  refine h.trans_eq (congrArg _ ?_)
  by_cases h1 : I = {1}
  · subst h1
    simp [show ({1} : Finset (Fin 2)) ≠ {0} by decide]
  · by_cases h0 : I = {0}
    · subst h0
      simp [show ({0} : Finset (Fin 2)) ≠ {1} by decide]
    · simp [h1, h0]

/-- General setup-averaged concrete bound for composing any 2-party `otSpec (F.Carrier d)`-hybrid
protocol family `P d` with `AllReflOracleRounds`, at most `R` oracle rounds, and exact outer
privacy on `(setup nSec).support` with `F.ddhOTProbProtocol nSec d`. -/
theorem advantage_bind_compose_ddhOTProb_refl_le
    (hP : ∀ d ∈ (setup nSec).support, ProbComp.eval (idealJoint (f d) I (S₁ d) (x nSec d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R) (hrefl : ∀ d, AllReflOracleRounds (sc₁ d))
    (D : DDHOTComposedDist F sc₁ In Coins₁ Out I) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      if I = {1} then
        (∑ j ∈ Finset.range R,
          Game.advantage
            (F.ddhRealGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
            (F.ddhRandomGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
          (R : ℝ≥0) * (14 / 2 ^ nSec)
      else if I = {0} then (R : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have h := advantage_bind_compose_ddhOTProb_refl_le_add F setup nSec R P f I S₁ x hR hrefl D
  rw [setupSemiHonestAdvantage_eq_zero_of_support F P (setup nSec) f I S₁ (x nSec) hP,
    zero_add] at h
  exact h

end ReflBounds

end Cslib.Crypto.Protocols.MPC
