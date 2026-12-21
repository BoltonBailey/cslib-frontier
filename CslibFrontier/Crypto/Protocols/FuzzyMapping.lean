/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPRF.DiffieHellman
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Positivity

/-!
# Black-Box Fuzzy Mapping and Statistical Fuzzy PSI Compiler

Original statistical two-message `FuzzyMapping` abstraction, black-box Fuzzy Private Set
Intersection (PSI) compiler steps, and an exact-equality Diffie–Hellman `OPRF2` instantiation
motivated by van Baarsen and Pu ([vanBaarsenPu2024]), tracked under `#14000`:

1. **Two-message `FuzzyMapping`:** unified execution distribution `FuzzyMapping.exec` over named
   `ExecTrace`, driving `FuzzyMapping.IsConsistent` (`ε_corr`), multi-query
   `FuzzyMapping.IsOutOfBallUniform` (`ε_out`, retaining `msg1` in `OutOfBallSample`), and
   `FuzzyMapping.IsReceiverPrivate` (`ε_hide`).
2. **Black-box `FuzzyMapping` → Fuzzy PSI compiler steps:** proves failure probability
   `≤ nS * ε_corr + (nS * nR : ℝ) / |Y| + nS * ε_out` (`fuzzyPSI_of_fuzzyMapping_correct`),
   receiver privacy `≤ ε_hide` (`fuzzyPSI_of_fuzzyMapping_receiver_private`,
   `fuzzyPSI_of_fuzzyMapping_receiver_private_adv`), and `matchIdx`-parameterized receiver-view
   simulation `≤ nS * ε_corr + nS * ε_out + (nS * nR : ℝ) / |Y|`
   (`fuzzyPSI_of_fuzzyMapping_receiverView_private_of_matchIdx`,
   `fuzzyPSI_of_fuzzyMapping_sender_private_of_matchIdx`).
3. **Diffie–Hellman `OPRF2` exact-equality instantiation (`dhOPRF2ExactFuzzyMapping`):** built on
   `Cslib.Crypto.Protocols.OPRF.maskedBlind` / `maskedUnblind` ([BonehShoup2023]), proving exact
   consistency (`ε_corr = 0`) and exact receiver privacy (`ε_hide = 0`).

## Scope and assumption boundary

* **Original statistical compiler steps (not verified [vanBaarsenPu2024] theorem endpoints):**
  All compiler bounds are proved directly over `PMF` with zero computational assumptions, framed
  as original statistical abstractions motivated by `[vanBaarsenPu2024]`.
* **`matchIdx` leakage:** `psiSimReceiverView` and `psiIdealReceiverJoint` explicitly parameterize
  the simulated view by `matchIdx : Fin nS → Fin nR` (recording which receiver item matched each
  sender slot), which is strictly finer than `fuzzyInter` because `ReceiverView.senderTags` is
  unshuffled (see the inline `S₁`/`S₂` counterexample).
* **Two-message statistical trade-off (`msg1` retained):** `OutOfBallSample` and `ReceiverView`
  retain the receiver's first message `msg1 : Msg1` so semi-honest receivers cannot erase it from
  state `st`. In any plain 2-message protocol over `|Y| ≥ 2` tags with valid sets `R₀, R₁`
  admitting `x₁ ∈ ball (R₁ j₀) \ ⋃ j, ball (R₀ j)`, statistical consistency, out-of-ball
  uniformity, and receiver privacy satisfy the two-message OT lower-bound trade-off
  `ε_corr + ε_out + ε_hide ≥ 1 - 1 / |Y|`. Accordingly, `dhOPRF2ExactFuzzyMapping` instantiates
  `IsConsistent 0` + `IsReceiverPrivate 0` while `exactTableFM` (and downstream
  `FuzzyMapping.LpThreshold.vbp24LpFuzzyMapping`) instantiates `IsConsistent 0` +
  `IsOutOfBallUniform 0`; simultaneous two-sided security requires correlated randomness or
  computational assumptions outside this unconditional `PMF` model.
* **`OPRF2` out-of-ball boundary:** In `dhOPRF2ExactFuzzyMapping`, `msg2.1 = k • g` uniquely
  determines `k • H x` whenever `g` generates `G`, so statistical `IsOutOfBallUniform` fails with
  distance `1 - 1 / |G|` even at `q = 0`; OPRF pseudorandomness requires a computational hardness
  assumption together with an outer hash `H'` rather than the statistical `dist` predicate here.
* **Bibliographic note:** Metadata for [vanBaarsenPu2024] comes from Springer LNCS 14655 / IACR
  ePrint 2024/330; the full proceedings PDF was not directly inspected, so internal PDF theorem
  numbering is omitted.

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyPSI.FuzzyMapping`,
  `Cslib.Crypto.Protocols.FuzzyPSI.ExecTrace`,
  `Cslib.Crypto.Protocols.FuzzyPSI.OutOfBallSample`: two-message fuzzy mapping interface and
  structured execution / out-of-ball query traces.
* `Cslib.Crypto.Protocols.FuzzyPSI.FuzzyMapping.exec`,
  `Cslib.Crypto.Protocols.FuzzyPSI.FuzzyMapping.IsConsistent`,
  `Cslib.Crypto.Protocols.FuzzyPSI.FuzzyMapping.outOfBallReal`,
  `Cslib.Crypto.Protocols.FuzzyPSI.FuzzyMapping.outOfBallIdeal`,
  `Cslib.Crypto.Protocols.FuzzyPSI.FuzzyMapping.IsOutOfBallUniform`,
  `Cslib.Crypto.Protocols.FuzzyPSI.FuzzyMapping.IsReceiverPrivate`: unified execution and
  statistical security properties.
* `Cslib.Crypto.Protocols.FuzzyPSI.SenderView`,
  `Cslib.Crypto.Protocols.FuzzyPSI.ReceiverView`,
  `Cslib.Crypto.Protocols.FuzzyPSI.ReceiverJoint`,
  `Cslib.Crypto.Protocols.FuzzyPSI.fuzzyInter`,
  `Cslib.Crypto.Protocols.FuzzyPSI.psiOutput`,
  `Cslib.Crypto.Protocols.FuzzyPSI.psiOutputDist`,
  `Cslib.Crypto.Protocols.FuzzyPSI.psiSenderView`,
  `Cslib.Crypto.Protocols.FuzzyPSI.psiRealReceiverView`,
  `Cslib.Crypto.Protocols.FuzzyPSI.psiRealReceiverJoint`,
  `Cslib.Crypto.Protocols.FuzzyPSI.psiSimReceiverView`,
  `Cslib.Crypto.Protocols.FuzzyPSI.psiIdealReceiverJoint`: Fuzzy PSI views, real/ideal joint
  distributions, and `matchIdx`-parameterized simulator.
* `Cslib.Crypto.Protocols.FuzzyPSI.dhOPRF2ExactFuzzyMapping`: exact-equality `OPRF2`
  instantiation.

## Main results

* `Cslib.Crypto.Protocols.FuzzyPSI.fuzzyPSI_of_fuzzyMapping_correct`: correctness bound
  `≤ nS * ε_corr + (nS * nR : ℝ) / |Y| + nS * ε_out`.
* `Cslib.Crypto.Protocols.FuzzyPSI.fuzzyPSI_of_fuzzyMapping_receiver_private`,
  `Cslib.Crypto.Protocols.FuzzyPSI.fuzzyPSI_of_fuzzyMapping_receiver_private_adv`: receiver
  privacy against full sender view and randomized distinguishers.
* `Cslib.Crypto.Protocols.FuzzyPSI.fuzzyPSI_of_fuzzyMapping_receiverView_private_of_matchIdx`,
  `Cslib.Crypto.Protocols.FuzzyPSI.psiSimReceiverView_joint_dist_ideal_le`,
  `Cslib.Crypto.Protocols.FuzzyPSI.fuzzyPSI_of_fuzzyMapping_sender_private_of_matchIdx`:
  `matchIdx`-parameterized receiver-view simulation and joint sender-privacy bounds.
* `Cslib.Crypto.Protocols.FuzzyPSI.dhOPRF2ExactFuzzyMapping_consistent`,
  `Cslib.Crypto.Protocols.FuzzyPSI.dhOPRF2ExactFuzzyMapping_receiver_private`: exact
  consistency and receiver privacy of `dhOPRF2ExactFuzzyMapping`.

## References

* A. van Baarsen and S. Pu, *Fuzzy Private Set Intersection with Large Hyperballs*, EUROCRYPT
  2024, LNCS 14655, pp. 340–369, Springer, 2024 / IACR ePrint 2024/330 [vanBaarsenPu2024].
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, §11.6.3 [BonehShoup2023].
-/

public section

noncomputable section

open scoped ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF (uniformOfFintype)

namespace Cslib.Crypto.Protocols.FuzzyPSI

/-- Two-message fuzzy mapping interface (motivated by [vanBaarsenPu2024]). -/
structure FuzzyMapping (nR : ℕ) (X Y Msg1 Msg2 St K : Type*) where
  /-- Receiver first-message and state generator on `nR` centers. -/
  fmGen : (Fin nR → X) → PMF (St × Msg1)
  /-- Sender key and reply generator on `Msg1`. -/
  fmEval : Msg1 → PMF (K × Msg2)
  /-- Sender evaluation on any point `x : X` under key `k : K`. -/
  fmSenderMap : K → X → Y
  /-- Receiver output derivation on all `nR` centers from `(st, msg2)`. -/
  fmReceiverDerive : St → Msg2 → Fin nR → Y

/-- Execution trace of a two-message `FuzzyMapping`. -/
@[ext]
structure ExecTrace (Msg1 Msg2 St K : Type*) where
  /-- Receiver secret state from `fmGen`. -/
  st : St
  /-- First-round receiver-to-sender message from `fmGen`. -/
  msg1 : Msg1
  /-- Sender secret key/coin state from `fmEval`. -/
  key : K
  /-- Second-round sender-to-receiver message from `fmEval`. -/
  msg2 : Msg2

/-- Sample produced by the real or ideal multi-query out-of-ball experiment (retaining `msg1`). -/
@[ext]
structure OutOfBallSample (Y Msg1 Msg2 St : Type*) (q : ℕ) where
  /-- Receiver secret state. -/
  st : St
  /-- Receiver first-round message retained in the semi-honest view. -/
  msg1 : Msg1
  /-- Sender second-round reply. -/
  msg2 : Msg2
  /-- Sender tags at the `q` auxiliary query points. -/
  auxTags : Fin q → Y
  /-- Challenge tag at an out-of-ball point (real) or uniform `Y` (ideal). -/
  targetTag : Y

instance {Y Msg1 Msg2 St : Type*} {q : ℕ}
    [Fintype St] [Fintype Msg1] [Fintype Msg2] [Fintype Y] :
    Fintype (OutOfBallSample Y Msg1 Msg2 St q) :=
  Fintype.ofEquiv (St × Msg1 × Msg2 × (Fin q → Y) × Y)
    ⟨fun (st, msg1, msg2, auxTags, targetTag) ↦ ⟨st, msg1, msg2, auxTags, targetTag⟩,
     fun o ↦ (o.st, o.msg1, o.msg2, o.auxTags, o.targetTag), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### Internal PMF helpers -/

section Helpers

private theorem uniform_hit_range_le {nR : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y]
    (rTags : Fin nR → Y) :
    ((uniformOfFintype Y).toOuterMeasure {u | ∃ j : Fin nR, u = rTags j}).toReal ≤
      (nR : ℝ) / (Fintype.card Y : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
    show Finset.univ.filter (· ∈ {u : Y | ∃ j : Fin nR, u = rTags j}) = Finset.univ.image rTags from
      Finset.ext fun _ ↦ by simp [eq_comm]]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))) (Nat.cast_nonneg _)

end Helpers

/-! ### `FuzzyMapping` execution and statistical security definitions -/

namespace FuzzyMapping

variable {nR : ℕ} {X Y Msg1 Msg2 St K : Type*}

/-- Unified execution distribution of a `FuzzyMapping` on receiver set `R`. -/
@[expose] def exec (fm : FuzzyMapping nR X Y Msg1 Msg2 St K) (R : Fin nR → X) :
    PMF (ExecTrace Msg1 Msg2 St K) :=
  (fm.fmGen R).bind fun (st, msg1) ↦
    (fm.fmEval msg1).map fun (key, msg2) ↦ ⟨st, msg1, key, msg2⟩

/-- Marginalizing `FuzzyMapping.exec R` to `msg1` recovers `(fm.fmGen R).map Prod.snd`. -/
theorem exec_map_msg1 (fm : FuzzyMapping nR X Y Msg1 Msg2 St K) (R : Fin nR → X) :
    (fm.exec R).map ExecTrace.msg1 = (fm.fmGen R).map Prod.snd := by
  simp only [exec, pmf_norm]
  exact (congrArg _ <| funext fun _ ↦ PMF.map_const _ _).trans (PMF.bind_pure_comp _ _)

/-- `ε_corr`-consistency of a `FuzzyMapping` over `fm.exec`. -/
@[expose] def IsConsistent (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) (ε_corr : ℝ) : Prop :=
  ∀ R, ValidR R → ∀ j : Fin nR, ∀ x : X, x ∈ ball (R j) →
    ((fm.exec R).toOuterMeasure
      {t | fm.fmSenderMap t.key x ≠ fm.fmReceiverDerive t.st t.msg2 j}).toReal ≤ ε_corr

/-- Real joint distribution of semi-honest receiver view (`st, msg1, msg2`), `q` auxiliary
queries, and target query on `x`. -/
@[expose] def outOfBallReal (fm : FuzzyMapping nR X Y Msg1 Msg2 St K) (R : Fin nR → X) {q : ℕ}
    (qs : Fin q → X) (x : X) : PMF (OutOfBallSample Y Msg1 Msg2 St q) :=
  (fm.exec R).map fun t ↦
    ⟨t.st, t.msg1, t.msg2, fun i ↦ fm.fmSenderMap t.key (qs i), fm.fmSenderMap t.key x⟩

/-- Ideal out-of-ball distribution pairing semi-honest receiver view (`st, msg1, msg2`) and
auxiliary queries with uniform `Y`. -/
@[expose] def outOfBallIdeal [Fintype Y] [Nonempty Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) {q : ℕ} (qs : Fin q → X) : PMF (OutOfBallSample Y Msg1 Msg2 St q) :=
  (fm.exec R).bind fun t ↦
    (uniformOfFintype Y).map fun u ↦
      ⟨t.st, t.msg1, t.msg2, fun i ↦ fm.fmSenderMap t.key (qs i), u⟩

/-- Multi-query `ε_out`-out-of-ball uniformity of a `FuzzyMapping` over `fm.exec`. -/
@[expose] def IsOutOfBallUniform [Fintype St] [Fintype Msg1] [Fintype Msg2]
    [Fintype Y] [Nonempty Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) (ε_out : ℝ) : Prop :=
  ∀ R, ValidR R → ∀ x : X, (∀ j : Fin nR, x ∉ ball (R j)) →
    ∀ (q : ℕ) (qs : Fin q → X), (∀ i : Fin q, qs i ≠ x) →
      dist (fm.outOfBallReal R qs x) (fm.outOfBallIdeal R qs) ≤ ε_out

/-- Statistical `ε_hide`-receiver privacy of a `FuzzyMapping` over `fm.exec`. -/
@[expose] def IsReceiverPrivate [Fintype Msg1] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ValidR : (Fin nR → X) → Prop) (ε_hide : ℝ) : Prop :=
  ∀ R₁ R₂, ValidR R₁ → ValidR R₂ →
    dist ((fm.exec R₁).map ExecTrace.msg1) ((fm.exec R₂).map ExecTrace.msg1) ≤ ε_hide

end FuzzyMapping

/-! ### Black-Box Compiler Step: `FuzzyMapping` → Fuzzy PSI -/

section FuzzyPSICompiler

variable {nR nS : ℕ} {X Y Msg1 Msg2 St K : Type*}

/-- Semi-honest sender view in the compiled Fuzzy PSI protocol. -/
@[ext]
structure SenderView (Y Msg1 Msg2 K : Type*) (nS : ℕ) where
  /-- First-round receiver message. -/
  msg1 : Msg1
  /-- Sender secret key/coin state. -/
  key : K
  /-- Second-round sender reply. -/
  msg2 : Msg2
  /-- Sender tags evaluated on all `nS` sender inputs. -/
  senderTags : Fin nS → Y

instance {Y Msg1 Msg2 K : Type*} {nS : ℕ}
    [Fintype Msg1] [Fintype K] [Fintype Msg2] [Fintype Y] :
    Fintype (SenderView Y Msg1 Msg2 K nS) :=
  Fintype.ofEquiv (Msg1 × K × Msg2 × (Fin nS → Y))
    ⟨fun (msg1, key, msg2, senderTags) ↦ ⟨msg1, key, msg2, senderTags⟩,
     fun v ↦ (v.msg1, v.key, v.msg2, v.senderTags), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Semi-honest receiver view in the compiled Fuzzy PSI protocol (retaining `msg1`). -/
@[ext]
structure ReceiverView (Y Msg1 Msg2 St : Type*) (nS : ℕ) where
  /-- Receiver secret state. -/
  st : St
  /-- First-round receiver message retained in the semi-honest view. -/
  msg1 : Msg1
  /-- Second-round sender reply. -/
  msg2 : Msg2
  /-- Unshuffled vector of sender tags. -/
  senderTags : Fin nS → Y

instance {Y Msg1 Msg2 St : Type*} {nS : ℕ}
    [Fintype St] [Fintype Msg1] [Fintype Msg2] [Fintype Y] :
    Fintype (ReceiverView Y Msg1 Msg2 St nS) :=
  Fintype.ofEquiv (St × Msg1 × Msg2 × (Fin nS → Y))
    ⟨fun (st, msg1, msg2, senderTags) ↦ ⟨st, msg1, msg2, senderTags⟩,
     fun v ↦ (v.st, v.msg1, v.msg2, v.senderTags), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Joint `(view, output)` pair for the Fuzzy PSI receiver. -/
@[ext]
structure ReceiverJoint (Y Msg1 Msg2 St : Type*) (nS : ℕ) where
  /-- Receiver's view (`st`, `msg1`, `msg2`, `senderTags`). -/
  view : ReceiverView Y Msg1 Msg2 St nS
  /-- Receiver's output subset of sender indices. -/
  output : Finset (Fin nS)

instance {Y Msg1 Msg2 St : Type*} {nS : ℕ}
    [Fintype St] [Fintype Msg1] [Fintype Msg2] [Fintype Y] :
    Fintype (ReceiverJoint Y Msg1 Msg2 St nS) :=
  Fintype.ofEquiv (ReceiverView Y Msg1 Msg2 St nS × Finset (Fin nS))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun j ↦ (j.view, j.output), fun _ ↦ rfl, fun _ ↦ rfl⟩

open Classical in
/-- Ideal fuzzy intersection (sender-index form): indices `i` with `∃ j, S i ∈ ball (R j)`. -/
@[expose] def fuzzyInter (ball : X → Set X) (R : Fin nR → X) (S : Fin nS → X) :
    Finset (Fin nS) :=
  Finset.univ.filter fun i ↦ ∃ j : Fin nR, S i ∈ ball (R j)

/-- Receiver's Fuzzy PSI output extracted from receiver tags `rTags` and sender tags `sTags`. -/
@[expose] def psiOutput [DecidableEq Y] (rTags : Fin nR → Y) (sTags : Fin nS → Y) :
    Finset (Fin nS) :=
  Finset.univ.filter fun i ↦ ∃ j : Fin nR, sTags i = rTags j

/-- Output distribution of the Fuzzy PSI protocol compiled from `fm` via `fm.exec R`. -/
@[expose] def psiOutputDist [DecidableEq Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) : PMF (Finset (Fin nS)) :=
  (fm.exec R).map fun t ↦ psiOutput (fm.fmReceiverDerive t.st t.msg2) (fm.fmSenderMap t.key ∘ S)

/-- Full semi-honest sender view `(msg1, key, msg2, senderTags)` in the compiled protocol. -/
@[expose] def psiSenderView (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) : PMF (SenderView Y Msg1 Msg2 K nS) :=
  (fm.exec R).map fun t ↦ ⟨t.msg1, t.key, t.msg2, fun i ↦ fm.fmSenderMap t.key (S i)⟩

/-- Real semi-honest receiver view `(st, msg1, msg2, senderTags)` in the compiled protocol. -/
@[expose] def psiRealReceiverView (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) : PMF (ReceiverView Y Msg1 Msg2 St nS) :=
  (fm.exec R).map fun t ↦ ⟨t.st, t.msg1, t.msg2, fun i ↦ fm.fmSenderMap t.key (S i)⟩

/-- Real receiver joint `(view, output)` distribution in the compiled Fuzzy PSI protocol. -/
@[expose] def psiRealReceiverJoint [DecidableEq Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) : PMF (ReceiverJoint Y Msg1 Msg2 St nS) :=
  (psiRealReceiverView fm R S).map fun v ↦
    ⟨v, psiOutput (fm.fmReceiverDerive v.st v.msg2) v.senderTags⟩

/-- Receiver-view simulator parameterized by matching-center map `matchIdx`: keeps
`rTags (matchIdx i)` on `i ∈ inter` and samples fresh uniform tags in `Y` outside `inter`. -/
@[expose] def psiSimReceiverView [Fintype Y] [Nonempty Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (inter : Finset (Fin nS)) (matchIdx : Fin nS → Fin nR) :
    PMF (ReceiverView Y Msg1 Msg2 St nS) :=
  (fm.exec R).bind fun t ↦
    (uniformOfFintype (Fin nS → Y)).map fun u ↦
      ⟨t.st, t.msg1, t.msg2,
        fun i ↦ if i ∈ inter then fm.fmReceiverDerive t.st t.msg2 (matchIdx i) else u i⟩

/-- Ideal receiver joint `(simulated view, ideal intersection)` distribution parameterized by
`matchIdx`. -/
@[expose] def psiIdealReceiverJoint [Fintype Y] [Nonempty Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (inter : Finset (Fin nS)) (matchIdx : Fin nS → Fin nR) :
    PMF (ReceiverJoint Y Msg1 Msg2 St nS) :=
  (psiSimReceiverView fm R inter matchIdx).map fun v ↦ ⟨v, inter⟩

private theorem psiOutput_ne_inter_subset [DecidableEq Y]
    (rTags : Fin nR → Y) (sTags : Fin nS → Y) (inter : Finset (Fin nS))
    (hne : psiOutput rTags sTags ≠ inter) :
    ∃ i : Fin nS, (i ∈ inter ∧ ∀ j : Fin nR, sTags i ≠ rTags j) ∨
      (i ∉ inter ∧ ∃ j : Fin nR, sTags i = rTags j) := by
  by_contra hall
  refine hne <| Finset.ext fun i ↦ ?_
  by_cases hmi : i ∈ inter <;> simp_all [psiOutput]

/-- Correctness of the black-box Fuzzy PSI compiler step (motivated by [vanBaarsenPu2024]):
`Pr[output ≠ fuzzyInter] ≤ nS * ε_corr + (nS * nR : ℝ) / |Y| + nS * ε_out`. -/
theorem fuzzyPSI_of_fuzzyMapping_correct
    [Fintype St] [Fintype Msg1] [Fintype Msg2] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop)
    {ε_corr ε_out : ℝ} (hεc : 0 ≤ ε_corr) (hεo : 0 ≤ ε_out)
    (hcorr : fm.IsConsistent ball ValidR ε_corr)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) (S : Fin nS → X) :
    ((psiOutputDist fm R S).toOuterMeasure {out | out ≠ fuzzyInter ball R S}).toReal ≤
      (nS : ℝ) * ε_corr + ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ) +
        (nS : ℝ) * ε_out := by
  classical
  let bad (i : Fin nS) : Set (ExecTrace Msg1 Msg2 St K) :=
    {t | (i ∈ fuzzyInter ball R S ∧
        ∀ j : Fin nR, fm.fmSenderMap t.key (S i) ≠ fm.fmReceiverDerive t.st t.msg2 j) ∨
      (i ∉ fuzzyInter ball R S ∧
        ∃ j : Fin nR, fm.fmSenderMap t.key (S i) = fm.fmReceiverDerive t.st t.msg2 j)}
  rw [psiOutputDist, PMF.toOuterMeasure_map_apply]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul (fm.exec R) Finset.univ bad
    (c := ε_corr + (nR : ℝ) / (Fintype.card Y : ℝ) + ε_out)
    (fun _ ht ↦ (psiOutput_ne_inter_subset _ _ _ ht).imp fun i hi ↦ ⟨Finset.mem_univ i, hi⟩)
    fun i _ ↦ ?_).trans_eq (by simp [mul_add, mul_div_assoc])
  by_cases hmi : i ∈ fuzzyInter ball R S
  · rcases (by simpa [fuzzyInter] using hmi : ∃ j : Fin nR, S i ∈ ball (R j)) with ⟨j, hj⟩
    have h1 := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (fm.exec R)
      (s := bad i) fun _ ht ↦ ht.elim (·.2 j) (absurd hmi ·.1)).trans (hcorr R hR j (S i) hj)
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) nR) (Nat.cast_nonneg (α := ℝ) (Fintype.card Y))]
  · let E : Set (OutOfBallSample Y Msg1 Msg2 St 0) :=
      {z | ∃ j : Fin nR, z.targetTag = fm.fmReceiverDerive z.st z.msg2 j}
    have hideal : ((fm.outOfBallIdeal R Fin.elim0).toOuterMeasure E).toReal ≤
        (nR : ℝ) / (Fintype.card Y : ℝ) :=
      (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le (fm.exec R) _
        Set.univ E (error := (nR : ℝ) / (Fintype.card Y : ℝ)) (by positivity) fun t _ _ ↦ by
          rw [PMF.toOuterMeasure_map_apply]
          exact uniform_hit_range_le (fm.fmReceiverDerive t.st t.msg2)).trans_eq (by simp)
    have htv := (abs_le.mp <| Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist
      (fm.outOfBallReal R Fin.elim0 (S i)) (fm.outOfBallIdeal R Fin.elim0) E).2
    rw [show (fm.outOfBallReal R Fin.elim0 (S i)).toOuterMeasure E = (fm.exec R).toOuterMeasure
      {t | ∃ j, fm.fmSenderMap t.key (S i) = fm.fmReceiverDerive t.st t.msg2 j} from
      PMF.toOuterMeasure_map_apply _ _ _] at htv
    have h1 := Cslib.Probability.PMF.toOuterMeasure_toReal_mono (fm.exec R) (s := bad i)
      (t := {t | ∃ j, fm.fmSenderMap t.key (S i) = fm.fmReceiverDerive t.st t.msg2 j})
      fun _ ht ↦ ht.elim (absurd ·.1 hmi) (·.2)
    linarith [hout R hR (S i) (by simpa [fuzzyInter] using hmi) 0 Fin.elim0 fun j ↦ j.elim0]

private theorem psiSenderView_eq_bind_msg1 (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (S : Fin nS → X) :
    psiSenderView fm R S =
      ((fm.exec R).map ExecTrace.msg1).bind fun m1 ↦
        (fm.fmEval m1).map fun q ↦ ⟨m1, q.1, q.2, fun i ↦ fm.fmSenderMap q.1 (S i)⟩ := by
  rw [FuzzyMapping.exec_map_msg1]
  simp only [psiSenderView, FuzzyMapping.exec, pmf_norm]

/-- Receiver privacy of the black-box Fuzzy PSI compiler step (motivated by [vanBaarsenPu2024]):
full semi-honest sender view hides the valid receiver set up to statistical distance `ε_hide`. -/
theorem fuzzyPSI_of_fuzzyMapping_receiver_private
    [Fintype Msg1] [Fintype K] [Fintype Msg2] [Fintype Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ValidR : (Fin nR → X) → Prop) {ε_hide : ℝ}
    (hpriv : fm.IsReceiverPrivate ValidR ε_hide)
    {R₁ R₂ : Fin nR → X} (hR₁ : ValidR R₁) (hR₂ : ValidR R₂) (S : Fin nS → X) :
    dist (psiSenderView fm R₁ S) (psiSenderView fm R₂ S) ≤ ε_hide := by
  rw [psiSenderView_eq_bind_msg1 fm R₁ S, psiSenderView_eq_bind_msg1 fm R₂ S]
  exact (Cslib.Probability.PMF.dist_bind_le _ _ _).trans (hpriv R₁ R₂ hR₁ hR₂)

/-- Distinguisher-advantage form of Fuzzy PSI receiver privacy (`≤ ε_hide`). -/
theorem fuzzyPSI_of_fuzzyMapping_receiver_private_adv [Fintype Msg1]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ValidR : (Fin nR → X) → Prop) {ε_hide : ℝ}
    (hpriv : fm.IsReceiverPrivate ValidR ε_hide)
    {R₁ R₂ : Fin nR → X} (hR₁ : ValidR R₁) (hR₂ : ValidR R₂)
    (S : Fin nS → X) (D : SenderView Y Msg1 Msg2 K nS → PMF Bool) :
    |(((psiSenderView fm R₁ S).bind D) true).toReal -
      (((psiSenderView fm R₂ S).bind D) true).toReal| ≤ ε_hide := by
  rw [psiSenderView_eq_bind_msg1, psiSenderView_eq_bind_msg1, PMF.bind_bind, PMF.bind_bind]
  exact (Cslib.Probability.PMF.abs_bind_apply_toReal_sub_le_dist _ _ _ true).trans
    (hpriv R₁ R₂ hR₁ hR₂)

private def psiHybridView [Fintype Y] [Nonempty Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (R : Fin nR → X) (S : Fin nS → X) (r : ℕ) :
    PMF (ReceiverView Y Msg1 Msg2 St nS) :=
  (fm.exec R).bind fun t ↦
    (uniformOfFintype (Fin nS → Y)).map fun u ↦
      ⟨t.st, t.msg1, t.msg2,
        fun i ↦ if i ∉ fuzzyInter ball R S ∧ i.val < r then u i else fm.fmSenderMap t.key (S i)⟩

private theorem psiHybridView_step [Fintype St] [Fintype Msg1] [Fintype Msg2]
    [Fintype Y] [Nonempty Y] (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop) {ε_out : ℝ} (hεo : 0 ≤ ε_out)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) {S : Fin nS → X} (hS : Function.Injective S)
    {r : ℕ} (hr : r < nS) :
    dist (psiHybridView fm ball R S r) (psiHybridView fm ball R S (r + 1)) ≤ ε_out := by
  cases nS with
  | zero => omega
  | succ m =>
    let idx : Fin (m + 1) := ⟨r, hr⟩
    by_cases hmem : idx ∈ fuzzyInter ball R S
    · suffices psiHybridView fm ball R S r = psiHybridView fm ball R S (r + 1) by
        simpa [this] using hεo
      refine congrArg (fm.exec R).bind <| funext fun t ↦ congrArg (uniformOfFintype _).map <|
        funext fun u ↦ ReceiverView.ext rfl rfl rfl <| funext fun i ↦ ?_
      by_cases hi : i = idx
      · simp [hi, hmem]
      · have : i.val ≠ r := Fin.val_ne_of_ne hi
        simp [show (i.val < r) ↔ (i.val < r + 1) by omega]
    · let qs : Fin m → X := fun j ↦ S (idx.succAbove j)
      let combine (z : OutOfBallSample Y Msg1 Msg2 St m) :
          PMF (ReceiverView Y Msg1 Msg2 St (m + 1)) :=
        (uniformOfFintype (Fin (m + 1) → Y)).map fun u ↦ ⟨z.st, z.msg1, z.msg2, fun i ↦
          if hne : i = idx then z.targetTag
          else if i ∉ fuzzyInter ball R S ∧ i.val < r then u i
          else z.auxTags (Classical.choose (Fin.exists_succAbove_eq hne))⟩
      rw [show psiHybridView fm ball R S r = (fm.outOfBallReal R qs (S idx)).bind combine by
          simp only [psiHybridView, FuzzyMapping.outOfBallReal, combine, pmf_norm]
          refine congrArg (fm.exec R).bind <| funext fun t ↦ congrArg (uniformOfFintype _).map <|
            funext fun u ↦ ReceiverView.ext rfl rfl rfl <| funext fun i ↦ ?_
          by_cases hne : i = idx
          · simp [hne, hmem, idx]
          · simp [hne, qs, Classical.choose_spec (Fin.exists_succAbove_eq hne)],
        show psiHybridView fm ball R S (r + 1) = (fm.outOfBallIdeal R qs).bind combine by
          simp only [psiHybridView, FuzzyMapping.outOfBallIdeal, combine, pmf_norm]
          refine congrArg _ <| funext fun t ↦ ?_
          simp_rw [← PMF.bind_pure_comp, Function.comp_def]
          rw [PMF.bind_comm, ← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate
            (fun _ ↦ idx) (fun _ _ ↦ rfl)]
          refine congrArg _ <| funext fun u ↦ congrArg _ <| funext fun y ↦ congrArg PMF.pure <|
            ReceiverView.ext rfl rfl rfl <| funext fun i ↦ ?_
          by_cases hne : i = idx
          · simp [hne, hmem, idx]
          · have : i.val ≠ r := Fin.val_ne_of_ne hne
            simp [hne, qs, Classical.choose_spec (Fin.exists_succAbove_eq hne),
              show (i.val ≤ r) ↔ (i.val < r) by omega]]
      exact (Cslib.Probability.PMF.dist_bind_le _ _ _).trans <|
        hout R hR (S idx) (by simpa [fuzzyInter, idx] using hmem) m qs
          (fun j h ↦ Fin.succAbove_ne idx j (hS h))

/-- `matchIdx`-parameterized receiver-view simulation bound for the Fuzzy PSI compiler step: real
semi-honest receiver view (including `msg1`) is within statistical distance
`nS * ε_corr + nS * ε_out` of `psiSimReceiverView`. -/
theorem fuzzyPSI_of_fuzzyMapping_receiverView_private_of_matchIdx
    [Fintype St] [Fintype Msg1] [Fintype Msg2] [Fintype Y] [Nonempty Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop)
    {ε_corr ε_out : ℝ} (hεc : 0 ≤ ε_corr) (hεo : 0 ≤ ε_out)
    (hcorr : fm.IsConsistent ball ValidR ε_corr)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) {S : Fin nS → X} (hS : Function.Injective S)
    (matchIdx : Fin nS → Fin nR)
    (hmatch : ∀ i, i ∈ fuzzyInter ball R S → S i ∈ ball (R (matchIdx i))) :
    dist (psiRealReceiverView fm R S)
      (psiSimReceiverView fm R (fuzzyInter ball R S) matchIdx) ≤
      (nS : ℝ) * ε_corr + (nS : ℝ) * ε_out := by
  let inter := fuzzyInter ball R S
  let bad (i : Fin nS) : Set (ExecTrace Msg1 Msg2 St K) :=
    {t | i ∈ inter ∧ fm.fmSenderMap t.key (S i) ≠ fm.fmReceiverDerive t.st t.msg2 (matchIdx i)}
  have h1 :
      dist (psiRealReceiverView fm R S) (psiHybridView fm ball R S nS) ≤ (nS : ℝ) * ε_out := by
    rw [show psiRealReceiverView fm R S = psiHybridView fm ball R S 0 by
      simp only [psiRealReceiverView, psiHybridView, Nat.not_lt_zero, and_false, ↓reduceIte]
      exact ((congrArg _ <| funext fun _ ↦ PMF.map_const _ _).trans (PMF.bind_pure_comp _ _)).symm]
    exact (dist_le_range_sum_dist (psiHybridView fm ball R S) nS).trans <|
      (Finset.sum_le_card_nsmul _ _ _ fun r hr ↦
        psiHybridView_step fm ball ValidR hεo hout hR hS (Finset.mem_range.mp hr)).trans_eq
        (by simp)
  have h2 : dist (psiHybridView fm ball R S nS) (psiSimReceiverView fm R inter matchIdx) ≤
      (nS : ℝ) * ε_corr :=
    ((show Cslib.Probability.CloseTo _ _ ((fm.exec R).toOuterMeasure (⋃ i, bad i)) from fun E ↦ by
      simpa only [psiHybridView, psiSimReceiverView, add_zero] using
        Cslib.Probability.PMF.toOuterMeasure_bind_le_add_of_le (fm.exec R) _ _
          E E (⋃ i, bad i) 0 fun t _ ht ↦ by
          rw [add_zero]
          refine le_of_eq <| congrArg (PMF.toOuterMeasure · E) <|
            congrArg (uniformOfFintype (Fin nS → Y)).map <| funext fun u ↦
              ReceiverView.ext rfl rfl rfl <| funext fun i ↦ ?_
          by_cases hmi : i ∈ inter
          · simp only [inter, hmi, not_true_eq_false, false_and, ↓reduceIte]
            exact not_ne_iff.mp fun hne ↦ ht <| Set.mem_iUnion.mpr ⟨i, hmi, hne⟩
          · simp [inter, hmi, i.isLt]).coupledWithin.dist_le
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).trans <|
      (Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul (fm.exec R) Finset.univ bad
        (fun _ ht ↦ (Set.mem_iUnion.mp ht).imp fun i hi ↦ ⟨Finset.mem_univ i, hi⟩) fun i _ ↦ by
          by_cases hmi : i ∈ inter
          · simpa [bad, hmi] using hcorr R hR (matchIdx i) (S i) (hmatch i hmi)
          · simp [bad, hmi, hεc]).trans_eq (by simp)
  linarith [dist_triangle (psiRealReceiverView fm R S) (psiHybridView fm ball R S nS)
    (psiSimReceiverView fm R inter matchIdx)]

/-- False-positive simulation gap when pairing `psiSimReceiverView` with computed `psiOutput` vs.
the ideal intersection `inter`: at most `(nS * nR : ℝ) / |Y|`. -/
theorem psiSimReceiverView_joint_dist_ideal_le
    [Fintype St] [Fintype Msg1] [Fintype Msg2] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (R : Fin nR → X) (inter : Finset (Fin nS)) (matchIdx : Fin nS → Fin nR) :
    dist ((psiSimReceiverView fm R inter matchIdx).map fun v ↦
        (⟨v, psiOutput (fm.fmReceiverDerive v.st v.msg2) v.senderTags⟩ :
          ReceiverJoint Y Msg1 Msg2 St nS))
      (psiIdealReceiverJoint fm R inter matchIdx) ≤
      ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ) := by
  refine (Cslib.Probability.PMF.dist_map_map_le _ _ _).trans ?_
  rw [psiSimReceiverView]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le (fm.exec R) _ Set.univ _
    (error := ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ))
    (by positivity) fun t _ _ ↦ ?_).trans_eq (by simp)
  rw [PMF.toOuterMeasure_map_apply]
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_le_card_mul
    (uniformOfFintype (Fin nS → Y)) Finset.univ
    (fun i ↦ {u | ∃ j : Fin nR, u i = fm.fmReceiverDerive t.st t.msg2 j})
    (c := (nR : ℝ) / (Fintype.card Y : ℝ))
    (fun u hu ↦ ?_) fun i _ ↦ ?_).trans_eq (by simp [mul_div_assoc])
  · rcases psiOutput_ne_inter_subset (fm.fmReceiverDerive t.st t.msg2) _ inter
      (fun h ↦ hu (congrArg _ h)) with ⟨i, ⟨hmi, hall⟩ | ⟨hmi, hex⟩⟩
    · exact absurd (by simp [hmi]) (hall (matchIdx i))
    · exact ⟨i, Finset.mem_univ i, by simpa [hmi] using hex⟩
  · rw [show {u : Fin nS → Y | ∃ j : Fin nR, u i = fm.fmReceiverDerive t.st t.msg2 j} =
        (fun u : Fin nS → Y ↦ u i) ⁻¹' {y | ∃ j : Fin nR, y = fm.fmReceiverDerive t.st t.msg2 j}
        from rfl,
      ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.uniformOfFintype_pi_map_eval]
    exact uniform_hit_range_le _

/-- `matchIdx`-parameterized sender privacy of the black-box Fuzzy PSI compiler step (motivated by
[vanBaarsenPu2024]): statistical distance between real and ideal receiver joint `(view, output)`
distributions (with `msg1` retained) is at most `nS * ε_corr + nS * ε_out + (nS * nR : ℝ) / |Y|`. -/
theorem fuzzyPSI_of_fuzzyMapping_sender_private_of_matchIdx
    [Fintype St] [Fintype Msg1] [Fintype Msg2] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (fm : FuzzyMapping nR X Y Msg1 Msg2 St K)
    (ball : X → Set X) (ValidR : (Fin nR → X) → Prop)
    {ε_corr ε_out : ℝ} (hεc : 0 ≤ ε_corr) (hεo : 0 ≤ ε_out)
    (hcorr : fm.IsConsistent ball ValidR ε_corr)
    (hout : fm.IsOutOfBallUniform ball ValidR ε_out)
    {R : Fin nR → X} (hR : ValidR R) {S : Fin nS → X} (hS : Function.Injective S)
    (matchIdx : Fin nS → Fin nR)
    (hmatch : ∀ i, i ∈ fuzzyInter ball R S → S i ∈ ball (R (matchIdx i))) :
    dist (psiRealReceiverJoint fm R S)
      (psiIdealReceiverJoint fm R (fuzzyInter ball R S) matchIdx) ≤
      (nS : ℝ) * ε_corr + (nS : ℝ) * ε_out +
        ((nS : ℝ) * (nR : ℝ)) / (Fintype.card Y : ℝ) :=
  (dist_triangle _ _ _).trans <| add_le_add
    ((Cslib.Probability.PMF.dist_map_le _ _ _).trans <|
      fuzzyPSI_of_fuzzyMapping_receiverView_private_of_matchIdx fm ball ValidR hεc hεo hcorr hout
        hR hS matchIdx hmatch)
    (psiSimReceiverView_joint_dist_ideal_le fm R (fuzzyInter ball R S) matchIdx)

end FuzzyPSICompiler

/-! ### Exact-Equality Diffie–Hellman `OPRF2` Instantiation -/

section DHOPRF2

variable {nR : ℕ} {X : Type}

/-- Exact-equality (`δ = 0`) Diffie–Hellman `OPRF2` instantiation of `FuzzyMapping` built on
`Cslib.Crypto.Protocols.OPRF.maskedBlind` and `maskedUnblind` ([BonehShoup2023]). -/
@[expose] def dhOPRF2ExactFuzzyMapping {q : ℕ} {G : Type} [AddCommGroup G] [NeZero q]
    [Module (ZMod q) G] (g : G) (H : X → G) :
    FuzzyMapping nR X G (Fin nR → G) (G × (Fin nR → G))
      ((Fin nR → (ZMod q)ˣ) × (Fin nR → ZMod q)) (ZMod q) where
  fmGen R :=
    (uniformOfFintype ((Fin nR → (ZMod q)ˣ) × (Fin nR → ZMod q))).map fun p ↦
      (p, fun j ↦ Cslib.Crypto.Protocols.OPRF.maskedBlind g (p.1 j) (p.2 j) (H (R j)))
  fmEval m1 :=
    (uniformOfFintype (ZMod q)).map fun k ↦ (k, (k • g, fun j ↦ k • m1 j))
  fmSenderMap k x := k • H x
  fmReceiverDerive st m2 j :=
    Cslib.Crypto.Protocols.OPRF.maskedUnblind m2.1 (st.1 j) (st.2 j) (m2.2 j)

/-- Exact consistency (`ε_corr = 0`) of `dhOPRF2ExactFuzzyMapping` for singleton balls `{x}`. -/
theorem dhOPRF2ExactFuzzyMapping_consistent {q : ℕ} {G : Type}
    [AddCommGroup G] [NeZero q] [Module (ZMod q) G] (g : G) (H : X → G) :
    (dhOPRF2ExactFuzzyMapping (nR := nR) (q := q) g H).IsConsistent
      (fun c ↦ {c}) (fun _ ↦ True) 0 := by
  intro R _ j _ rfl
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun t ht ↦ by
    simp only [FuzzyMapping.exec, dhOPRF2ExactFuzzyMapping] at ht
    supp_cases ht
    simp [dhOPRF2ExactFuzzyMapping, Cslib.Crypto.Protocols.OPRF.maskedUnblind_smul_maskedBlind]]
  simp

/-- Exact statistical receiver privacy (`ε_hide = 0`) of `dhOPRF2ExactFuzzyMapping` when `g`
generates `G`. -/
theorem dhOPRF2ExactFuzzyMapping_receiver_private {q : ℕ} {G : Type}
    [AddCommGroup G] [Fintype G] [NeZero q] [Module (ZMod q) G]
    {g : G} (hg : Function.Surjective fun c : ZMod q ↦ c • g) (H : X → G) :
    (dhOPRF2ExactFuzzyMapping (nR := nR) (q := q) g H).IsReceiverPrivate (fun _ ↦ True) 0 := by
  have hlaw (R : Fin nR → X) :
      ((dhOPRF2ExactFuzzyMapping (nR := nR) (q := q) g H).exec R).map ExecTrace.msg1 =
        (uniformOfFintype (Fin nR → ZMod q)).map fun τ j ↦ τ j • g := by
    rw [FuzzyMapping.exec_map_msg1]
    simp only [dhOPRF2ExactFuzzyMapping, pmf_norm]
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [pmf_norm]
    refine (congrArg _ <| funext fun ρ ↦ ?_).trans (PMF.bind_const _ _)
    relabel_uniform (Equiv.addRight fun j ↦ Classical.choose (hg (ρ j • H (R j)))) with τ
    funext j
    simp [Cslib.Crypto.Protocols.OPRF.maskedBlind, add_smul, add_comm,
      Classical.choose_spec (hg (ρ j • H (R j)))]
  intro R₁ R₂ _ _
  rw [hlaw R₁, hlaw R₂, dist_self]

end DHOPRF2

/-! ### Non-Vacuity and Boundary Witnesses -/

section Witnesses

private noncomputable def exactTableFM :
    FuzzyMapping 2 (Fin 4) (ZMod 17) (Fin 2 → Fin 4) (Fin 2 → ZMod 17) Unit
      ((Fin 2 → Fin 4) × (Fin 2 → ZMod 17) × (Fin 4 → ZMod 17)) where
  fmGen R := PMF.pure ((), R)
  fmEval R := (uniformOfFintype ((Fin 2 → ZMod 17) × (Fin 4 → ZMod 17))).map
    fun q ↦ ((R, q.1, q.2), q.1)
  fmSenderMap := fun (rTbl, tags, outFn) x ↦ Function.extend rTbl tags outFn x
  fmReceiverDerive _ m2 j := m2 j

private theorem exactTableFM_consistent :
    exactTableFM.IsConsistent (fun c ↦ {c}) Function.Injective 0 := by
  intro R hR j _ rfl
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun t ht ↦ by
    simp only [FuzzyMapping.exec, exactTableFM] at ht
    supp_cases ht
    simp [exactTableFM, hR.extend_apply]]
  simp

private theorem exactTableFM_outOfBallUniform :
    exactTableFM.IsOutOfBallUniform (fun c ↦ {c}) Function.Injective 0 := by
  intro R _ x hx q qs hqs
  have hxnot : ¬ ∃ j : Fin 2, R j = x := fun ⟨j, hj⟩ ↦ hx j hj.symm
  suffices exactTableFM.outOfBallReal R qs x = exactTableFM.outOfBallIdeal R qs by
    rw [this, dist_self]
  simp only [FuzzyMapping.outOfBallReal, FuzzyMapping.outOfBallIdeal, FuzzyMapping.exec,
    exactTableFM, pmf_norm]
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [pmf_norm]
  refine congrArg _ <| funext fun tag ↦ ?_
  simp_rw [← PMF.bind_pure_comp, Function.comp_def]
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ ↦ x) (fun _ _ ↦ rfl)]
  refine congrArg _ <| funext fun f ↦ congrArg _ <| funext fun u ↦ congrArg PMF.pure <|
    OutOfBallSample.ext rfl rfl rfl (funext fun i ↦ ?_)
      (by simp [Function.extend_apply' _ _ _ hxnot])
  by_cases hq : ∃ j, R j = qs i
  · simp [Function.extend_def, hq]
  · simp only [Function.extend_apply' _ _ _ hq]
    update_simp [hqs i]

/-- Non-vacuity and out-of-ball boundary witness for `dhOPRF2ExactFuzzyMapping` over `ZMod 17`:
receiver privacy holds with distance `0` while statistical out-of-ball distance is `≥ 16 / 17`
at `q = 0` because `msg2.1` determines `k • H x`. -/
private example :
    let R_oprf : Fin 2 → Fin 4 := ![1, 3]
    let S_oprf : Fin 2 → Fin 4 := ![3, 0]
    let dh := dhOPRF2ExactFuzzyMapping (nR := 2) (q := 17) (X := Fin 4)
      (1 : ZMod 17) (fun v ↦ (v.val : ZMod 17))
    dist (psiSenderView dh R_oprf S_oprf) (psiSenderView dh S_oprf S_oprf) = 0 ∧
    (∀ D, |(((psiSenderView dh R_oprf S_oprf).bind D) true).toReal -
      (((psiSenderView dh S_oprf S_oprf).bind D) true).toReal| = 0) ∧
    (16 : ℝ) / 17 ≤ dist (dh.outOfBallReal R_oprf Fin.elim0 2)
      (dh.outOfBallIdeal R_oprf Fin.elim0) := by
  intro R_oprf S_oprf dh
  have hdh_p := dhOPRF2ExactFuzzyMapping_receiver_private (nR := 2) (q := 17) (X := Fin 4)
    (g := (1 : ZMod 17)) (fun z ↦ ⟨z, by simp⟩) (fun v ↦ (v.val : ZMod 17))
  let E_dh : Set (OutOfBallSample (ZMod 17) (Fin 2 → ZMod 17)
      (ZMod 17 × (Fin 2 → ZMod 17)) ((Fin 2 → (ZMod 17)ˣ) × (Fin 2 → ZMod 17)) 0) :=
    {z | z.targetTag = (2 : ZMod 17) • z.msg2.1}
  have hreal_compl : (dh.outOfBallReal R_oprf Fin.elim0 2).toOuterMeasure E_dhᶜ = 0 := by
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun z hz ↦ ?_
    simp only [FuzzyMapping.outOfBallReal, FuzzyMapping.exec, dh, dhOPRF2ExactFuzzyMapping] at hz
    supp_cases hz
    simp [E_dh]
    ring
  have hreal : ((dh.outOfBallReal R_oprf Fin.elim0 2).toOuterMeasure E_dh).toReal = 1 := by
    simpa [hreal_compl] using
      Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (dh.outOfBallReal R_oprf Fin.elim0 2) E_dh
  have hideal : ((dh.outOfBallIdeal R_oprf Fin.elim0).toOuterMeasure E_dh).toReal ≤
      (1 : ℝ) / 17 := by
    rw [FuzzyMapping.outOfBallIdeal]
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le (dh.exec R_oprf) _
      Set.univ E_dh (error := (1 : ℝ) / 17) (by positivity) fun t _ _ ↦ ?_).trans_eq (by simp)
    rw [PMF.toOuterMeasure_map_apply]
    simpa only [E_dh, Set.preimage_ofPred_eq, exists_const] using
      (uniform_hit_range_le (fun _ : Fin 1 ↦ (2 : ZMod 17) • t.msg2.1)).trans_eq
        (by simp [ZMod.card])
  have htv := (abs_le.mp (Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist
    (dh.outOfBallReal R_oprf Fin.elim0 2) (dh.outOfBallIdeal R_oprf Fin.elim0) E_dh)).2
  exact ⟨le_antisymm (fuzzyPSI_of_fuzzyMapping_receiver_private dh _ hdh_p trivial trivial S_oprf)
      dist_nonneg,
    fun D ↦ le_antisymm
      (fuzzyPSI_of_fuzzyMapping_receiver_private_adv dh _ hdh_p trivial trivial S_oprf D)
      (abs_nonneg _),
    by linarith⟩

/-- Non-vacuity witness for `exactTableFM` over `ZMod 17`: correctness and `matchIdx`-parameterized
sender privacy hold with statistical error `≤ 4 / 17 < 1`. -/
private example :
    let R_tbl : Fin 2 → Fin 4 := ![0, 2]
    let S_tbl : Fin 2 → Fin 4 := ![2, 1]
    let inter := fuzzyInter (fun c : Fin 4 ↦ {c}) R_tbl S_tbl
    let matchIdx : Fin 2 → Fin 2 := fun _ ↦ 1
    inter = {0} ∧
    ((psiOutputDist exactTableFM R_tbl S_tbl).toOuterMeasure {out | out ≠ inter}).toReal ≤
      (4 : ℝ) / 17 ∧
    dist (psiRealReceiverJoint exactTableFM R_tbl S_tbl)
      (psiIdealReceiverJoint exactTableFM R_tbl inter matchIdx) ≤ (4 : ℝ) / 17 ∧
    ((4 : ℝ) / 17 < 1) := by
  intro R_tbl S_tbl inter matchIdx
  have hinter : inter = {0} := by
    rw [Finset.ext_iff, Fin.forall_fin_two]
    simp [inter, fuzzyInter, R_tbl, S_tbl]
  have hR_inj : Function.Injective R_tbl := by decide
  have hS_inj : Function.Injective S_tbl := by decide
  have hmatch : ∀ i, i ∈ inter → S_tbl i ∈ ({R_tbl (matchIdx i)} : Set (Fin 4)) :=
    fun _ hi ↦ (Finset.mem_singleton.mp (hinter ▸ hi)) ▸ by decide
  exact ⟨hinter,
    (fuzzyPSI_of_fuzzyMapping_correct exactTableFM (fun c ↦ {c}) Function.Injective
      (le_refl 0) (le_refl 0) exactTableFM_consistent exactTableFM_outOfBallUniform
      hR_inj S_tbl).trans_eq (by norm_num [ZMod.card]),
    (fuzzyPSI_of_fuzzyMapping_sender_private_of_matchIdx exactTableFM (fun c ↦ {c})
      Function.Injective (le_refl 0) (le_refl 0) exactTableFM_consistent
      exactTableFM_outOfBallUniform hR_inj hS_inj matchIdx hmatch).trans_eq
      (by norm_num [ZMod.card]),
    by norm_num⟩

/-- `matchIdx`-separation witness for `exactTableFM` over `ZMod 17`: `S₁ = ![0, 1]` and
`S₂ = ![2, 1]` share the exact same `fuzzyInter = {0}` against `R = ![0, 2]` while remaining
distinguishable in `psiRealReceiverView` with statistical distance `≥ 16 / 17`. -/
private example :
    let R_tbl : Fin 2 → Fin 4 := ![0, 2]
    fuzzyInter (fun c : Fin 4 ↦ {c}) R_tbl ![0, 1] =
      fuzzyInter (fun c : Fin 4 ↦ {c}) R_tbl ![2, 1] ∧
    (16 : ℝ) / 17 ≤ dist (psiRealReceiverView exactTableFM R_tbl ![0, 1])
      (psiRealReceiverView exactTableFM R_tbl ![2, 1]) := by
  intro R_tbl
  have hR_inj : Function.Injective R_tbl := by decide
  have hinter_sep : fuzzyInter (fun c : Fin 4 ↦ {c}) R_tbl ![0, 1] =
      fuzzyInter (fun c : Fin 4 ↦ {c}) R_tbl ![2, 1] := by
    rw [Finset.ext_iff, Fin.forall_fin_two]
    simp [fuzzyInter, R_tbl]
  let E_sep : Set (ReceiverView (ZMod 17) (Fin 2 → Fin 4) (Fin 2 → ZMod 17) Unit 2) :=
    {v | v.senderTags 0 = exactTableFM.fmReceiverDerive v.st v.msg2 0}
  have h1_compl : (psiRealReceiverView exactTableFM R_tbl ![0, 1]).toOuterMeasure E_sepᶜ = 0 := by
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun v hv ↦ ?_
    simp only [psiRealReceiverView, FuzzyMapping.exec, exactTableFM] at hv
    supp_cases hv
    simpa [E_sep, exactTableFM, R_tbl] using hR_inj.extend_apply _ _ 0
  have h1 : ((psiRealReceiverView exactTableFM R_tbl ![0, 1]).toOuterMeasure E_sep).toReal = 1 := by
    simpa [h1_compl] using Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (psiRealReceiverView exactTableFM R_tbl ![0, 1]) E_sep
  have h2 : ((psiRealReceiverView exactTableFM R_tbl ![2, 1]).toOuterMeasure E_sep).toReal ≤
      (1 : ℝ) / 17 := by
    simp only [psiRealReceiverView, FuzzyMapping.exec, exactTableFM, pmf_norm,
      PMF.toOuterMeasure_map_apply]
    rw [show (fun p : (Fin 2 → ZMod 17) × (Fin 4 → ZMod 17) ↦
          (⟨(), R_tbl, p.1, fun i ↦ Function.extend R_tbl p.1 p.2 (![2, 1] i)⟩ :
            ReceiverView _ _ _ _ 2)) ⁻¹' E_sep =
          Prod.fst ⁻¹' {tag : Fin 2 → ZMod 17 | tag 1 = tag 0} from by
        ext p
        simpa [E_sep, exactTableFM, R_tbl] using
          congrArg (· = p.1 0) (hR_inj.extend_apply p.1 p.2 1),
      ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.uniformOfFintype_prod_map_fst,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcard : (Finset.univ.filter (· ∈ {tag : Fin 2 → ZMod 17 | tag 1 = tag 0})).card = 17 :=
      (Finset.card_bij (fun tag _ ↦ tag 0) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ funext fun i ↦ by fin_cases i <;> simp_all)
        fun x _ ↦ ⟨fun _ ↦ x, by simp, rfl⟩).trans (by simp [ZMod.card])
    rw [hcard, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  have htv := (abs_le.mp (Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist
    (psiRealReceiverView exactTableFM R_tbl ![0, 1])
    (psiRealReceiverView exactTableFM R_tbl ![2, 1]) E_sep)).2
  exact ⟨hinter_sep, by linarith⟩

end Witnesses

end Cslib.Crypto.Protocols.FuzzyPSI
