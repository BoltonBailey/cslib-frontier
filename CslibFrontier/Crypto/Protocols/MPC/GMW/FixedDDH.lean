/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridProg
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT
public import CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap

/-!
# Plain-Model Fixed-Group DDH-OT Composition for GMW

Composes the group-OT-hybrid GMW protocols in `CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge`
(`gmwGroupOTProtocol`, `gmwGroupOTRandomizedProtocol`) with the fixed-group Decisional
Diffie–Hellman oblivious transfer protocol `ddhOTProtocol g q`
(`CslibFrontier.Crypto.Protocols.MPC.DDHOT`, motivated by [NaorPinkas2001] and [BonehShoup2023],
Section 23.5.7) to obtain plain-model (`noOracleWorld`) semi-honest `m`-party Boolean-circuit
evaluation (relates to #1212):

1. **Static round coalition tracking** (`nthOracleSubCoalition`, `receiverOracleRounds`,
   `mem_support_roundEnv_coalition_eq`, `mem_support_composeRoundEnv_coalition_eq`): statically
   determines the 2-party sub-coalition `J ⊆ Fin 2` of each OT round in a schedule and proves that
   every hybrid challenge emitted by `composeRoundEnv` at hop `j` carries that exact sub-coalition.
2. **All-4-coalition DDH-OT simulator dispatcher** (`ddhOTSimAll`,
   `idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver`): combines `ddhOTReceiverSim`,
   `ddhOTSenderSim`, full-coalition honest replay, and empty-coalition simulation, with exact
   real-vs-ideal equality for all three non-receiver coalitions `J ≠ {1}`.
3. **Plain-model fixed-group DDH-GMW** (`gmwDDHOTProtocol`, `gmwDDHOTRandomizedProtocol`,
   `fixedDDHOTHybridDistinguisher`, `semiHonestAdvantage_compose_ddhOT_le_of_receiverRounds_empty`,
   `semiHonestAdvantage_compose_ddhOT_eq_zero_of_receiverRounds_empty`,
   `semiHonestAdvantage_compose_ddhOT_le_add_sum`, `semiHonestAdvantage_compose_ddhOT_le_sum`,
   `semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage`,
   `semiHonestAdvantage_gmwDDHOT_eq_mul_ddhAdvantage`,
   `semiHonestAdvantage_gmwDDHOTRandomized_eq_mul_ddhAdvantage`): additive and exact per-round sum
   bounds over `receiverOracleRounds` and exact single uniform-hop hybrid equality
   `semiHonestAdvantage = R * ddhAdvantage` for arbitrary distinguishers `D`.

## Scope and modeling boundaries

These are concrete, fixed-group black-box reduction steps (`noOracleWorld`) holding unconditionally
for every distinguisher `D`, with unrestricted `ProbComp` simulators and no `IsPPTOn` efficiency
certificates (tracked under #1212 and #5293; randomized circuits quantify over proper static
coalitions `I ≠ Finset.univ`). Fair-coin `PrimeOrderGroupFamily` setup-averaged reductions and
asymptotic `F.DDH` / `ProtocolFamily.SemiHonestSecure` theorems follow in subsequent modules
(#1212).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.nthOracleSubCoalition`,
  `Cslib.Crypto.Protocols.MPC.receiverOracleRounds`
* `Cslib.Crypto.Protocols.MPC.ddhOTSimAllWith`, `Cslib.Crypto.Protocols.MPC.ddhOTSimAll`
* `Cslib.Crypto.Protocols.MPC.roundEnvToFixedDDHDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.fixedDDHOTRoundEnvProg`,
  `Cslib.Crypto.Protocols.MPC.fixedDDHOTHybridDistinguisher`
* `Cslib.Crypto.Protocols.MPC.gmwDDHOTProtocol`, `Cslib.Crypto.Protocols.MPC.gmwDDHOTSim`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTRandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTRandomizedSim`

## Main results

* `Cslib.Crypto.Protocols.MPC.mem_support_roundEnv_coalition_eq`,
  `Cslib.Crypto.Protocols.MPC.mem_support_composeRoundEnv_coalition_eq`
* `Cslib.Crypto.Protocols.MPC.idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver`
* `Cslib.Crypto.Protocols.MPC.advantage_roundGame_ddhOT_receiver_eq`
* `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_compose_ddhOT_le_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_compose_ddhOT_eq_zero_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_compose_ddhOT_le_add_sum`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_compose_ddhOT_le_sum`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage`
* `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_gmwDDHOT_le_sum`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_gmwDDHOT_eq_mul_ddhAdvantage`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_gmwDDHOTRandomized_eq_mul_ddhAdvantage`

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004, Chapters 7.3 and 7.5.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 23.5.7 (for the semi-honest fixed-group DDH oblivious transfer in
  `CslibFrontier.Crypto.Protocols.MPC.DDHOT`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### Static Round Coalition Tracking -/

/-- Statically compute the 2-party sub-coalition `subCoalition parties I ⊆ Fin 2` of the `j`-th
oracle round of a schedule `sc : Schedule m (otSpec G)`, or `none` if `sc.oracleRounds ≤ j`. -/
@[expose] def nthOracleSubCoalition {m : ℕ} {G : Type} (I : Finset (Fin m)) :
    Schedule m (otSpec G) → ℕ → Option (Finset (Fin 2))
  | [], _ => none
  | .message _ _ _ :: rest, j => nthOracleSubCoalition I rest j
  | .oracle _ parties :: _, 0 => some (subCoalition parties I)
  | .oracle _ _ :: rest, j + 1 => nthOracleSubCoalition I rest j

/-- Every challenge `Sum.inr c` in the support of `Composition.roundEnv` at hop `j` has
`nthOracleSubCoalition I sc₁ j = some c.coalition`. -/
theorem mem_support_roundEnv_coalition_eq {m : ℕ} {G : Type} {spec₂ : MultiOracleSpec}
    {sc₂ : Unit → Schedule 2 spec₂} {Coins₂ : Unit → Fin 2 → Type}
    (W₁ : MultiOracleWorld (otSpec G))
    (S₂ : (op : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ op) (OTIn G) (Coins₂ op) (OTOut G) J)
    (ν : (op : Unit) → (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn G s) →
      PMF (((s : J) → PartyView (OTIn G) (Coins₂ op) (sc₂ op) s) × ((s : Fin 2) → OTOut G s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m (otSpec G)}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.val) × ((i : Fin m) → Out i) → ProbComp Bool)
    {c : RoundChallenge (spec₁ := otSpec G) sc₂ Coins₂}
    (hc : Sum.inr c ∈ (roundEnv W₁ S₂ ν I steps j st D).support) :
    nthOracleSubCoalition I sc₁ j = some c.coalition := by
  induction steps generalizing j with
  | done _ =>
    simp only [roundEnv, PMF.mem_support_map_iff] at hc
    rcases hc with ⟨_, _, h⟩
    cases h
  | message _ _ ih => exact ih j _ _ hc
  | oracle _ _ ih =>
    cases j with
    | zero =>
      simp only [roundEnv, PMF.support_pure, Set.mem_singleton_iff, Sum.inr.injEq] at hc
      subst hc
      rfl
    | succ j' =>
      simp only [roundEnv, PMF.mem_support_bind_iff] at hc
      rcases hc with ⟨_, _, hr⟩
      exact ih j' _ _ hr

/-- Every challenge `Sum.inr c` in the support of `composeRoundEnv` at hop `j` has
`nthOracleSubCoalition I sc₁ j = some c.coalition`. -/
theorem mem_support_composeRoundEnv_coalition_eq {m : ℕ} {G : Type} {spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m (otSpec G)} {sc₂ : Unit → Schedule 2 spec₂}
    {In Coins₁ Out : Fin m → Type} {Coins₂ : Unit → Fin 2 → Type}
    (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (W₁ : MultiOracleWorld (otSpec G)) (W₂ : MultiOracleWorld spec₂)
    (Sub : (op : Unit) → Protocol 2 spec₂ (sc₂ op) (OTIn G) (Coins₂ op) (OTOut G))
    (S₂ : (op : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator (sc₂ op) (OTIn G) (Coins₂ op) (OTOut G) J)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
        (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool)
    (j : ℕ) {c : RoundChallenge (spec₁ := otSpec G) sc₂ Coins₂}
    (hc : Sum.inr c ∈ (composeRoundEnv P W₁ W₂ Sub S₂ I x D j).support) :
    nthOracleSubCoalition I sc₁ j = some c.coalition := by
  simp only [composeRoundEnv, PMF.mem_support_bind_iff] at hc
  rcases hc with ⟨_, _, hc₁⟩
  exact mem_support_roundEnv_coalition_eq W₁ S₂ _ I P.steps j _ _ hc₁

/-- Oracle round indices `j < sc.oracleRounds` whose sub-coalition is `{1}` (corrupted receiver). -/
@[expose] def receiverOracleRounds {m : ℕ} {G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec G)) : Finset ℕ :=
  (Finset.range sc.oracleRounds).filter fun j => nthOracleSubCoalition I sc j = some {1}

/-! ### All-4-Coalition Fixed-Group DDH-OT Simulator Dispatcher -/

private theorem fin2_eq_empty_of_ne {J : Finset (Fin 2)}
    (h1 : J ≠ {1}) (h0 : J ≠ {0}) (hu : J ≠ Finset.univ) : J = ∅ := by
  revert J
  decide

/-- Full-coalition simulator parameterized by exponent sampler `sampleExp`. -/
private noncomputable def ddhOTFullSimWith {G : Type} [AddCommGroup G] (g : G) (q : ℕ)
    [Module (ZMod q) G] (sampleExp : ProbComp (ZMod q)) :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) Finset.univ :=
  fun xI _ => do
    let raw₀ ← sampleDDHOTSenderCoinsWith sampleExp
    let raw₁ ← sampleExp
    return Finset.univ.restrict
      (ddhOTViewsWith g id id (fun i => xI ⟨i, Finset.mem_univ i⟩) raw₀ raw₁)

private noncomputable def ddhOTFullSim {G : Type} [AddCommGroup G] (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) Finset.univ :=
  ddhOTFullSimWith g q (ProbComp.uniform (ZMod q))

private noncomputable def ddhOTSenderSimWith {G : Type} [AddCommGroup G] (g : G) (q : ℕ)
    [Module (ZMod q) G] (sampleExp : ProbComp (ZMod q)) :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) {0} :=
  fun xI _ => do
    let c₀ ← sampleDDHOTSenderCoinsWith sampleExp
    let b ← sampleExp
    return ddhOTSenderSimWithCoins g c₀ b xI

private noncomputable def ddhOTReceiverSimWith {G : Type} [AddCommGroup G] (g : G) (q : ℕ)
    [Module (ZMod q) G] (sampleExp : ProbComp (ZMod q)) :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) {1} :=
  fun xI yI => do
    let a ← sampleExp
    let b ← sampleExp
    let r ← sampleExp
    let s ← sampleExp
    let k ← sampleExp
    let c ← sampleExp
    return ddhOTReceiverSimWithCoins g a b r s k c xI yI

private def ddhOTEmptySim {G : Type} {q : ℕ} :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) ∅ :=
  fun _ _ => pure fun i => False.elim (Finset.notMem_empty i.val i.property)

private theorem idealJoint_ddhOT_empty {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ)
    [NeZero q] [Module (ZMod q) G] (x : (i : Fin 2) → OTIn G i) :
    ProbComp.eval (idealJoint (otFunctionality G) ∅ (ddhOTEmptySim (q := q)) x) =
      (ddhOTProtocol g q).realJoint noOracleWorld ∅ x := by
  rw [eval_idealJoint, Protocol.realJoint, ddhOTProtocol, evalWith_ddhOTProtocolWith]
  have hconst : ∀ a b, Prod.map (∅ : Finset (Fin 2)).restrict id
        (ddhOTViewsWith (q := q) g id id x a b, otOutputs x) =
      (fun i : (∅ : Finset (Fin 2)) => False.elim (Finset.notMem_empty i.val i.property),
        otOutputs x) :=
    fun _ _ => Prod.ext (funext fun i => False.elim (Finset.notMem_empty i.val i.property)) rfl
  simp only [otFunctionality, Functionality.ofDeterministic, ddhOTEmptySim, pmf_norm, hconst,
    PMF.bind_const]

private theorem idealJoint_ddhOT_univ {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ)
    [NeZero q] [Module (ZMod q) G] (x : (i : Fin 2) → OTIn G i) :
    ProbComp.eval (idealJoint (otFunctionality G) Finset.univ (ddhOTFullSim g q) x) =
      (ddhOTProtocol g q).realJoint noOracleWorld Finset.univ x := by
  rw [eval_idealJoint, Protocol.realJoint, ddhOTProtocol, evalWith_ddhOTProtocolWith]
  simp only [otFunctionality, Functionality.ofDeterministic, ddhOTFullSim, ddhOTFullSimWith,
    sampleDDHOTSenderCoins, sampleDDHOTSenderCoinsWith, pmf_norm]
  rfl

/-- All-4-coalition simulator dispatcher for fixed-group DDH-OT drawing exponents from
`sampleExp`. -/
noncomputable def ddhOTSimAllWith {G : Type} [AddCommGroup G] (g : G) (q : ℕ)
    [Module (ZMod q) G] (sampleExp : ProbComp (ZMod q)) (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) J :=
  if h1 : J = {1} then h1 ▸ ddhOTReceiverSimWith g q sampleExp
  else if h0 : J = {0} then h0 ▸ ddhOTSenderSimWith g q sampleExp
  else if hu : J = Finset.univ then hu ▸ ddhOTFullSimWith g q sampleExp
  else (fin2_eq_empty_of_ne h1 h0 hu) ▸ ddhOTEmptySim

/-- Receiver-coalition branch of `ddhOTSimAllWith`. -/
@[simp] theorem ddhOTSimAllWith_receiver {G : Type} [AddCommGroup G] (g : G) (q : ℕ)
    [Module (ZMod q) G] (sampleExp : ProbComp (ZMod q)) :
    ddhOTSimAllWith g q sampleExp {1} = fun xI yI => do
      let a ← sampleExp
      let b ← sampleExp
      let r ← sampleExp
      let s ← sampleExp
      let k ← sampleExp
      let c ← sampleExp
      return ddhOTReceiverSimWithCoins g a b r s k c xI yI := by
  simp only [ddhOTSimAllWith, ↓reduceDIte]
  rfl

/-- Sender-coalition branch of `ddhOTSimAllWith`. -/
@[simp] theorem ddhOTSimAllWith_sender {G : Type} [AddCommGroup G] (g : G) (q : ℕ)
    [Module (ZMod q) G] (sampleExp : ProbComp (ZMod q)) :
    ddhOTSimAllWith g q sampleExp {0} = fun xI _ => do
      let c₀ ← sampleDDHOTSenderCoinsWith sampleExp
      let b ← sampleExp
      return ddhOTSenderSimWithCoins g c₀ b xI := by
  simp only [ddhOTSimAllWith, show ({0} : Finset (Fin 2)) ≠ {1} by decide, ↓reduceDIte]
  rfl

/-- Full-coalition branch of `ddhOTSimAllWith`. -/
@[simp] theorem ddhOTSimAllWith_univ {G : Type} [AddCommGroup G] (g : G) (q : ℕ)
    [Module (ZMod q) G] (sampleExp : ProbComp (ZMod q)) :
    ddhOTSimAllWith g q sampleExp Finset.univ = fun xI _ => do
      let raw₀ ← sampleDDHOTSenderCoinsWith sampleExp
      let raw₁ ← sampleExp
      return Finset.univ.restrict
        (ddhOTViewsWith g id id (fun i => xI ⟨i, Finset.mem_univ i⟩) raw₀ raw₁) := by
  simp only [ddhOTSimAllWith, show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide, ↓reduceDIte]
  rfl

/-- Empty-coalition branch of `ddhOTSimAllWith`. -/
@[simp] theorem ddhOTSimAllWith_empty {G : Type} [AddCommGroup G] (g : G) (q : ℕ)
    [Module (ZMod q) G] (sampleExp : ProbComp (ZMod q)) :
    ddhOTSimAllWith g q sampleExp ∅ =
      fun _ _ => pure fun i => False.elim (Finset.notMem_empty i.val i.property) := by
  simp only [ddhOTSimAllWith, show (∅ : Finset (Fin 2)) ≠ {1} by decide,
    show (∅ : Finset (Fin 2)) ≠ {0} by decide,
    show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide, ↓reduceDIte]
  rfl

/-- All-4-coalition simulator dispatcher for fixed-group `ddhOTProtocol g q`. -/
noncomputable def ddhOTSimAll {G : Type} [AddCommGroup G] (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule G) (OTIn G) (DDHOTCoins q) (OTOut G) J :=
  ddhOTSimAllWith g q (ProbComp.uniform (ZMod q)) J

/-- Receiver-coalition branch of `ddhOTSimAll`. -/
@[simp] theorem ddhOTSimAll_receiver {G : Type} [AddCommGroup G] (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] : ddhOTSimAll g q {1} = ddhOTReceiverSim g q := by
  simp only [ddhOTSimAll, ddhOTSimAllWith_receiver]
  rfl

/-- Sender-coalition branch of `ddhOTSimAll`. -/
@[simp] theorem ddhOTSimAll_sender {G : Type} [AddCommGroup G] (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] : ddhOTSimAll g q {0} = ddhOTSenderSim g q := by
  simp only [ddhOTSimAll, ddhOTSimAllWith_sender]
  rfl

/-- Full-coalition branch of `ddhOTSimAll`. -/
@[simp] theorem ddhOTSimAll_univ {G : Type} [AddCommGroup G] (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] :
    ddhOTSimAll g q Finset.univ = fun xI _ => do
      let raw₀ ← sampleDDHOTSenderCoins q
      let raw₁ ← ProbComp.uniform (ZMod q)
      return Finset.univ.restrict
        (ddhOTViewsWith g id id (fun i => xI ⟨i, Finset.mem_univ i⟩) raw₀ raw₁) := by
  simp only [ddhOTSimAll, ddhOTSimAllWith_univ]
  rfl

/-- Empty-coalition branch of `ddhOTSimAll`. -/
@[simp] theorem ddhOTSimAll_empty {G : Type} [AddCommGroup G] (g : G) (q : ℕ) [NeZero q]
    [Module (ZMod q) G] :
    ddhOTSimAll g q ∅ =
      fun _ _ => pure fun i => False.elim (Finset.notMem_empty i.val i.property) := by
  simp only [ddhOTSimAll, ddhOTSimAllWith_empty]

/-- For every non-receiver coalition `J ≠ {1}`, `ddhOTSimAll g q J` reproduces the real joint
distribution of `ddhOTProtocol g q` identically. -/
theorem idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver {G : Type} [AddCommGroup G]
    [DecidableEq G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G] {J : Finset (Fin 2)}
    (hJ : J ≠ {1}) (x : (i : Fin 2) → OTIn G i) :
    ProbComp.eval (idealJoint (otFunctionality G) J (ddhOTSimAll g q J) x) =
      (ddhOTProtocol g q).realJoint noOracleWorld J x := by
  by_cases h0 : J = {0}
  · subst h0
    rw [ddhOTSimAll_sender]
    exact idealJoint_ddhOT_sender g q x
  · by_cases hu : J = Finset.univ
    · subst hu
      rw [ddhOTSimAll_univ]
      exact idealJoint_ddhOT_univ g q x
    · have hempty := fin2_eq_empty_of_ne hJ h0 hu
      subst hempty
      rw [ddhOTSimAll_empty]
      exact idealJoint_ddhOT_empty g q x

/-! ### Plain-Model Fixed-Group DDH-GMW Composition -/

section FixedDDH

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]

/-- Turn a round environment `E` for `ddhOTProtocol g q` into a fixed-group DDH distinguisher,
parameterized by exponent sampler `sampleExp` (defaulting to exact uniform on `ZMod q`). -/
@[expose] noncomputable def roundEnvToFixedDDHDistinguisher
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q)))
    (sampleExp : ProbComp (ZMod q) := ProbComp.uniform (ZMod q)) : G → G → G → ProbComp Bool :=
  fun u v w => do
    match ← E with
    | .inl b => pure b
    | .inr c =>
      if h : c.coalition = {1} then
        ddhOTReduction g q c.query (fun r => c.guess (fun s => r.1 ⟨s.val, h ▸ s.property⟩, r.2))
          sampleExp u v w
      else pure false

omit [DecidableEq G] in
private theorem eval_bind_triple_roundEnvToFixed (μ : PMF (G × G × G))
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q)))
    (f : ((s : Fin 2) → OTIn G s) →
      (((s : ({1} : Finset (Fin 2))) → PartyView (OTIn G) (DDHOTCoins q) (ddhOTSchedule G) s) ×
        ((s : Fin 2) → OTOut G s) → ProbComp Bool) → PMF Bool)
    (hf : ∀ query guess, μ.bind (fun t => ProbComp.eval
        ((ddhOTReduction g q query guess) t.1 t.2.1 t.2.2)) = f query guess) :
    μ.bind (fun t => ProbComp.eval ((roundEnvToFixedDDHDistinguisher g q E) t.1 t.2.1 t.2.2)) =
      (ProbComp.eval E).bind fun r => match r with
        | .inl b => PMF.pure b
        | .inr c => if h : c.coalition = {1} then
            f c.query fun res => c.guess (fun s => res.1 ⟨s.val, h ▸ s.property⟩, res.2)
          else PMF.pure false := by
  have hswap : μ.bind (fun t => ProbComp.eval
        ((roundEnvToFixedDDHDistinguisher g q E) t.1 t.2.1 t.2.2)) =
      (ProbComp.eval E).bind fun r => μ.bind fun t => ProbComp.eval (match r with
        | .inl b => pure b
        | .inr c => if h : c.coalition = {1} then (ddhOTReduction g q c.query
            (fun res => c.guess (fun s => res.1 ⟨s.val, h ▸ s.property⟩, res.2))) t.1 t.2.1 t.2.2
          else pure false) := by
    simp only [roundEnvToFixedDDHDistinguisher, ProbComp.eval_bind]
    pmf_swap
  rw [hswap]
  refine congrArg (ProbComp.eval E).bind (funext fun r => ?_)
  cases r with
  | inl b => simp only [ProbComp.eval_pure, PMF.bind_const]
  | inr c =>
    dsimp only
    by_cases h : c.coalition = {1}
    · simp only [h, ↓reduceDIte]
      exact hf _ _
    · simp only [h, ↓reduceDIte, ProbComp.eval_pure, PMF.bind_const]

omit [DecidableEq G] in
private theorem eval_ddhRealExperiment_eq_bind (D : G → G → G → ProbComp Bool) :
    ProbComp.eval (ddhRealExperiment q g D) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).map fun b => (a • g, b • g, (a * b) • g)).bind
        fun t => ProbComp.eval (D t.1 t.2.1 t.2.2) := by
  simp only [ddhRealExperiment, pmf_norm, ProbComp.eval_uniform]

omit [DecidableEq G] in
private theorem eval_ddhRandomExperiment_eq_bind (D : G → G → G → ProbComp Bool) :
    ProbComp.eval (ddhRandomExperiment q g D) =
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          (PMF.uniformOfFintype (ZMod q)).map fun c => (a • g, b • g, c • g)).bind
        fun t => ProbComp.eval (D t.1 t.2.1 t.2.2) := by
  simp only [ddhRandomExperiment, pmf_norm, ProbComp.eval_uniform]

private theorem eval_ddhRealExperiment_roundEnvToFixed
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q))) :
    ProbComp.eval (ddhRealExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) =
      (ProbComp.eval E).bind fun r => match r with
        | .inl b => PMF.pure b
        | .inr c => if c.coalition = {1} then
            ((ddhOTProtocol g q).realJoint noOracleWorld c.coalition c.query).bind
              fun res => ProbComp.eval (c.guess res)
          else PMF.pure false := by
  rw [eval_ddhRealExperiment_eq_bind, eval_bind_triple_roundEnvToFixed g q _ E
    (fun query guess => ((ddhOTProtocol g q).realJoint noOracleWorld {1} query).bind
      fun res => ProbComp.eval (guess res))
    (fun query guess => by
      rw [← eval_ddhRealExperiment_eq_bind]
      simpa using (real_receiver_eq_ddhRealExperiment g q query guess).symm)]
  refine congrArg (ProbComp.eval E).bind (funext fun r => ?_)
  cases r with
  | inl b => rfl
  | inr c =>
    rcases c with ⟨op, coalition, query, guess⟩
    dsimp only
    by_cases h : coalition = {1}
    · subst h; simp only [↓reduceDIte, ↓reduceIte]
    · simp only [h, ↓reduceDIte, ↓reduceIte]

omit [DecidableEq G] in
private theorem eval_ddhRandomExperiment_roundEnvToFixed
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q))) :
    ProbComp.eval (ddhRandomExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) =
      (ProbComp.eval E).bind fun r => match r with
        | .inl b => PMF.pure b
        | .inr c => if c.coalition = {1} then
            (ProbComp.eval (idealJoint (otFunctionality G) c.coalition
              (ddhOTSimAll g q c.coalition) c.query)).bind fun res => ProbComp.eval (c.guess res)
          else PMF.pure false := by
  rw [eval_ddhRandomExperiment_eq_bind, eval_bind_triple_roundEnvToFixed g q _ E
    (fun query guess => (ProbComp.eval (idealJoint (otFunctionality G) {1}
      (ddhOTReceiverSim g q) query)).bind fun res => ProbComp.eval (guess res))
    (fun query guess => by
      rw [← eval_ddhRandomExperiment_eq_bind]
      simpa [ProbComp.eval_bind] using
        (ideal_receiver_eq_ddhRandomExperiment g q hgen query guess).symm)]
  refine congrArg (ProbComp.eval E).bind (funext fun r => ?_)
  cases r with
  | inl b => rfl
  | inr c =>
    rcases c with ⟨op, coalition, query, guess⟩
    dsimp only
    by_cases h : coalition = {1}
    · subst h; simp only [ddhOTSimAll_receiver, ↓reduceDIte, ↓reduceIte]
    · simp only [h, ↓reduceDIte, ↓reduceIte]

private theorem eval_ddhReal_roundEnvToFixed_of_receiver
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q)))
    (hE : ∀ c, Sum.inr c ∈ (ProbComp.eval E).support → c.coalition = {1}) :
    ProbComp.eval (ddhRealExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) =
      (ProbComp.eval E).bind
        (roundGame fun _ J q' => (ddhOTProtocol g q).realJoint noOracleWorld J q') := by
  rw [eval_ddhRealExperiment_roundEnvToFixed g q E]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => by
    cases r with | inl b => rfl | inr c => simp [roundGame, hE c hr]

omit [DecidableEq G] in
private theorem eval_ddhRandom_roundEnvToFixed_of_receiver
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q)))
    (hE : ∀ c, Sum.inr c ∈ (ProbComp.eval E).support → c.coalition = {1}) :
    ProbComp.eval (ddhRandomExperiment q g (roundEnvToFixedDDHDistinguisher g q E)) =
      (ProbComp.eval E).bind (roundGame fun op J q' =>
        ProbComp.eval (idealJoint (otWorld G op) J (ddhOTSimAll g q J) q')) := by
  rw [eval_ddhRandomExperiment_roundEnvToFixed g q hgen E]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => by
    cases r with | inl b => rfl | inr c => simp [roundGame, otWorld, hE c hr]

private theorem roundGame_ddhOT_eq_of_ne_receiver
    (μ : PMF (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q)))
    (hne : ∀ c, Sum.inr c ∈ μ.support → c.coalition ≠ {1}) :
    μ.bind (roundGame fun op J q' =>
        ProbComp.eval (idealJoint (otWorld G op) J (ddhOTSimAll g q J) q')) =
      μ.bind (roundGame fun _ J q' => (ddhOTProtocol g q).realJoint noOracleWorld J q') :=
  Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => by
    cases r with
    | inl b => rfl
    | inr c =>
      simp only [roundGame, Sum.elim_inr, otWorld]
      rw [idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver g q (hne c hr) c.query]

/-- For a round environment `E` whose challenged rounds all have coalition `{1}`, the distinguishing
advantage between its ideal and real `ddhOTProtocol g q` round games equals `ddhAdvantage q g
(roundEnvToFixedDDHDistinguisher g q E)`. -/
theorem advantage_roundGame_ddhOT_receiver_eq (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (E : ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q)))
    (hE : ∀ c, Sum.inr c ∈ (ProbComp.eval E).support → c.coalition = {1}) :
    Game.advantage
        ((ProbComp.eval E).bind (roundGame fun op J q' =>
          ProbComp.eval (idealJoint (otWorld G op) J (ddhOTSimAll g q J) q')))
        ((ProbComp.eval E).bind (roundGame fun _ J q' =>
          (ddhOTProtocol g q).realJoint noOracleWorld J q')) =
      ddhAdvantage q g (roundEnvToFixedDDHDistinguisher g q E) := by
  rw [← eval_ddhRandom_roundEnvToFixed_of_receiver g q hgen E hE,
    ← eval_ddhReal_roundEnvToFixed_of_receiver g q E hE, Game.advantage_comm]
  rfl

/-- Programmatic `j`-th round environment for composing an `otSpec G`-hybrid protocol `P` with
fixed-group DDH-OT, parameterized by exponent sampler `sampleExp` (defaulting to exact uniform
`ProbComp.uniform (ZMod q)`). -/
@[expose] noncomputable def fixedDDHOTRoundEnvProg {m : ℕ} {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool)
    (j : ℕ)
    (sampleExp : ProbComp (ZMod q) := ProbComp.uniform (ZMod q)) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec G)
      (fun _ => ddhOTSchedule G) (fun _ => DDHOTCoins q)) :=
  composeRoundEnvProg P (otWorld G)
    (fun _ J q' => (ddhOTProtocolWith g q (sampleDDHOTSenderCoinsWith sampleExp) sampleExp id id
      ).realJointProg noOracleWorld J q')
    (fun _ => ddhOTSimAllWith g q sampleExp) I x D j

/-- Single uniform-hop hybrid DDH distinguisher for composing `P` with fixed-group DDH-OT,
parameterized by exponent sampler `sampleExp` (defaulting to exact uniform on `ZMod q`). -/
@[expose] noncomputable def fixedDDHOTHybridDistinguisher {m : ℕ} {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool)
    (sampleExp : ProbComp (ZMod q) := ProbComp.uniform (ZMod q)) :
    G → G → G → ProbComp Bool :=
  fun u v w =>
    if hR : 0 < sc₁.oracleRounds then
      haveI : NeZero sc₁.oracleRounds := ⟨Nat.ne_of_gt hR⟩
      do let j ← ProbComp.uniform (Fin sc₁.oracleRounds)
         roundEnvToFixedDDHDistinguisher g q
           (fixedDDHOTRoundEnvProg g q P I x D j.val sampleExp) sampleExp u v w
    else pure false

private theorem eval_fixedDDHOTRoundEnvProg {m : ℕ} {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool)
    (j : ℕ) :
    ProbComp.eval (fixedDDHOTRoundEnvProg g q P I x D j) =
      composeRoundEnv P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
        (fun _ => ddhOTSimAll g q) I x D j :=
  eval_composeRoundEnvProg P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
    (fun _ J q' => (ddhOTProtocol g q).eval_realJointProg noOracleWorld J q')
    (fun _ => ddhOTSimAll g q) I x D j

private theorem mem_support_fixedDDHOTRoundEnvProg_coalition_eq {m : ℕ}
    {sc₁ : Schedule m (otSpec G)} {In Coins₁ Out : Fin m → Type}
    (P : Protocol m (otSpec G) sc₁ In Coins₁ Out) (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool)
    (j : ℕ) {c : RoundChallenge (spec₁ := otSpec G) (fun _ => ddhOTSchedule G)
      (fun _ => DDHOTCoins q)}
    (hc : Sum.inr c ∈ (ProbComp.eval (fixedDDHOTRoundEnvProg g q P I x D j)).support) :
    nthOracleSubCoalition I sc₁ j = some c.coalition :=
  mem_support_composeRoundEnv_coalition_eq P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
    (fun _ => ddhOTSimAll g q) I x D j (eval_fixedDDHOTRoundEnvProg g q P I x D j ▸ hc)

/-- When no OT round has corrupted receiver `{1}`, composing any `otSpec G`-hybrid protocol `P`
with fixed-group `ddhOTProtocol g q` adds zero error beyond the outer `semiHonestAdvantage` (no
generator-surjectivity assumption on `g`). -/
theorem semiHonestAdvantage_compose_ddhOT_le_of_receiverRounds_empty {m : ℕ}
    {sc₁ : Schedule m (otSpec G)} {In Coins₁ Out : Fin m → Type}
    (P : Protocol m (otSpec G) sc₁ In Coins₁ Out) (f : Functionality m In Out)
    (S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (hno : receiverOracleRounds I sc₁ = ∅)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool) :
    semiHonestAdvantage (P.compose fun _ => ddhOTProtocol g q) noOracleWorld f I
        (composeSim P (S₁ I) (fun _ => ddhOTSimAll g q)) x D ≤
      semiHonestAdvantage P (otWorld G) f I (S₁ I) x
        (composeDistinguisher P (fun _ => ddhOTSimAll g q) I x D) := by
  have hcomp := semiHonestAdvantage_compose_le_sum_roundGame P (otWorld G) noOracleWorld
    (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D f S₁
  refine hcomp.trans <| (add_le_add le_rfl ((Finset.sum_le_sum (g := fun _ => (0 : ℝ≥0))
    fun j hj => ?_).trans_eq (by simp))).trans_eq (add_zero _)
  have hne : ∀ c, Sum.inr c ∈ (composeRoundEnv P (otWorld G) noOracleWorld
      (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D j).support →
      c.coalition ≠ {1} := fun c hc h1 => by
    have hmem : j ∈ receiverOracleRounds I sc₁ := Finset.mem_filter.mpr ⟨hj,
      (mem_support_composeRoundEnv_coalition_eq P (otWorld G) noOracleWorld
        (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D j hc).trans
        (congrArg some h1)⟩
    simp [hno] at hmem
  rw [roundGame_ddhOT_eq_of_ne_receiver g q _ hne, Game.advantage_self]

/-- Exact zero-error plain-model privacy for fixed-group `ddhOTProtocol g q` when
`receiverOracleRounds I sc₁ = ∅`, without requiring `g` to generate `G`
(`idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver` needs no surjectivity). -/
theorem semiHonestAdvantage_compose_ddhOT_eq_zero_of_receiverRounds_empty {m : ℕ}
    {sc₁ : Schedule m (otSpec G)} {In Coins₁ Out : Fin m → Type}
    (P : Protocol m (otSpec G) sc₁ In Coins₁ Out) (f : Functionality m In Out)
    (S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (hP : ProbComp.eval (idealJoint f I (S₁ I) x) = P.realJoint (otWorld G) I x)
    (hno : receiverOracleRounds I sc₁ = ∅)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool) :
    semiHonestAdvantage (P.compose fun _ => ddhOTProtocol g q) noOracleWorld f I
        (composeSim P (S₁ I) (fun _ => ddhOTSimAll g q)) x D = 0 := by
  have hle := semiHonestAdvantage_compose_ddhOT_le_of_receiverRounds_empty g q P f S₁ I x hno D
  rw [(semiHonestAdvantage_eq_zero_iff P (otWorld G) f I (S₁ I) x).mpr hP] at hle
  exact le_antisymm hle zero_le

/-- General per-round fixed-group DDH reduction step for composing any `otSpec G`-hybrid protocol
`P` with `ddhOTProtocol g q`, retaining the outer `semiHonestAdvantage` term. Concrete per-instance
bound with unrestricted `ProbComp` simulator and no efficiency certificate or asymptotic claim
(#1212, #5293). -/
theorem semiHonestAdvantage_compose_ddhOT_le_add_sum {m : ℕ}
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (f : Functionality m In Out)
    (S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool) :
    semiHonestAdvantage (P.compose fun _ => ddhOTProtocol g q) noOracleWorld f I
        (composeSim P (S₁ I) (fun _ => ddhOTSimAll g q)) x D ≤
      semiHonestAdvantage P (otWorld G) f I (S₁ I) x
          (composeDistinguisher P (fun _ => ddhOTSimAll g q) I x D) +
        ∑ j ∈ receiverOracleRounds I sc₁,
          ddhAdvantage q g
            (roundEnvToFixedDDHDistinguisher g q (fixedDDHOTRoundEnvProg g q P I x D j)) := by
  let env (j : ℕ) := composeRoundEnv P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
    (fun _ => ddhOTSimAll g q) I x D j
  have hcomp := semiHonestAdvantage_compose_le_sum_roundGame P (otWorld G) noOracleWorld
    (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D f S₁
  refine hcomp.trans (add_le_add le_rfl ?_)
  rw [receiverOracleRounds, Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  have heval : ProbComp.eval (fixedDDHOTRoundEnvProg g q P I x D j) = env j :=
    eval_fixedDDHOTRoundEnvProg g q P I x D j
  by_cases hrecv : nthOracleSubCoalition I sc₁ j = some {1}
  · simp only [hrecv, ↓reduceIte]
    change Game.advantage ((env j).bind _) ((env j).bind _) ≤ _
    rw [← heval]
    exact le_of_eq (advantage_roundGame_ddhOT_receiver_eq g q hgen _ fun c hc => Option.some.inj
      ((mem_support_fixedDDHOTRoundEnvProg_coalition_eq g q P I x D j hc).symm.trans hrecv))
  · simp only [hrecv, ↓reduceIte]
    have hne : ∀ c, Sum.inr c ∈ (ProbComp.eval (fixedDDHOTRoundEnvProg g q P I x D j)).support →
        c.coalition ≠ {1} := fun c hc h1 =>
      hrecv ((mem_support_fixedDDHOTRoundEnvProg_coalition_eq g q P I x D j hc).trans
        (congrArg some h1))
    change Game.advantage ((env j).bind _) ((env j).bind _) ≤ 0
    rw [← heval, roundGame_ddhOT_eq_of_ne_receiver g q _ hne, Game.advantage_self]

/-- General per-round fixed-group DDH reduction step for composing any `otSpec G`-hybrid protocol
`P` (with exact outer privacy at `(I, x)`) with `ddhOTProtocol g q`. Concrete per-instance bound
with unrestricted `ProbComp` simulator and no efficiency certificate or asymptotic claim (#1212,
#5293). -/
theorem semiHonestAdvantage_compose_ddhOT_le_sum {m : ℕ}
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (f : Functionality m In Out)
    (S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (hP : ProbComp.eval (idealJoint f I (S₁ I) x) = P.realJoint (otWorld G) I x)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool) :
    semiHonestAdvantage (P.compose fun _ => ddhOTProtocol g q) noOracleWorld f I
        (composeSim P (S₁ I) (fun _ => ddhOTSimAll g q)) x D ≤
      ∑ j ∈ receiverOracleRounds I sc₁,
        ddhAdvantage q g
          (roundEnvToFixedDDHDistinguisher g q (fixedDDHOTRoundEnvProg g q P I x D j)) := by
  have h := semiHonestAdvantage_compose_ddhOT_le_add_sum g q hgen P f S₁ I x D
  rw [(semiHonestAdvantage_eq_zero_iff P (otWorld G) f I (S₁ I) x).mpr hP, zero_add] at h
  exact h

/-- Exact single-distinguisher fixed-group hybrid reduction step for composing `P` with
`ddhOTProtocol g q`: `semiHonestAdvantage = sc₁.oracleRounds * ddhAdvantage q g
(fixedDDHOTHybridDistinguisher ...)`. Concrete per-instance reduction with unrestricted `ProbComp`
simulator and no efficiency certificate or asymptotic claim (#1212, #5293). -/
theorem semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage {m : ℕ}
    (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) {sc₁ : Schedule m (otSpec G)}
    {In Coins₁ Out : Fin m → Type} (P : Protocol m (otSpec G) sc₁ In Coins₁ Out)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : CoalitionSimulator sc₁ In Coins₁ Out I) (x : (i : Fin m) → In i)
    (hP : ProbComp.eval (idealJoint f I S₁ x) = P.realJoint (otWorld G) I x)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool) :
    semiHonestAdvantage (P.compose fun _ => ddhOTProtocol g q) noOracleWorld f I
        (composeSim P S₁ (fun _ => ddhOTSimAll g q)) x D =
      (sc₁.oracleRounds : ℝ≥0) *
        ddhAdvantage q g (fixedDDHOTHybridDistinguisher g q P I x D) := by
  let env := composeRoundEnv P (otWorld G) noOracleWorld (fun _ => ddhOTProtocol g q)
    (fun _ => ddhOTSimAll g q) I x D
  let dist (j : ℕ) := roundEnvToFixedDDHDistinguisher g q (fixedDDHOTRoundEnvProg g q P I x D j)
  let H (j : ℕ) : Game := (env j).bind
    (roundGame fun op J q' => ProbComp.eval (idealJoint (otWorld G op) J (ddhOTSimAll g q J) q'))
  have hH0 : H 0 = ProbComp.eval (idealJoint f I
      (composeSim P S₁ (fun _ => ddhOTSimAll g q)) x >>= D) := by
    dsimp only [H, env]
    rw [composeRoundEnv_zero_bind_roundGame, ← hP]
    simp [idealJoint, composeSim, composeDistinguisher, pmf_norm, Function.comp_def]
  have hHR : H sc₁.oracleRounds =
      ((P.compose fun _ => ddhOTProtocol g q).realJoint noOracleWorld I x).bind
        fun r => ProbComp.eval (D r) :=
    composeRoundEnv_bind_roundGame_of_oracleRounds_le P (otWorld G) noOracleWorld
      (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D _ le_rfl
  by_cases hR : 0 < sc₁.oracleRounds
  · have : NeZero sc₁.oracleRounds := ⟨Nat.ne_of_gt hR⟩
    have hHyb (μ : PMF (G × G × G)) :
        μ.bind (fun t => ProbComp.eval
            ((fixedDDHOTHybridDistinguisher g q P I x D) t.1 t.2.1 t.2.2)) =
          (PMF.uniformOfFintype (Fin sc₁.oracleRounds)).bind fun j =>
            μ.bind fun t => ProbComp.eval (dist j.val t.1 t.2.1 t.2.2) := by
      simp only [fixedDDHOTHybridDistinguisher, hR, ↓reduceDIte, ProbComp.eval_bind,
        ProbComp.eval_uniform, dist]
      pmf_swap
    have hstep (j : ℕ) (_ : j < sc₁.oracleRounds) :
        (Game.succProbability (H j) : ℝ) - Game.succProbability (H (j + 1)) =
          1 * ((Game.succProbability (ProbComp.eval (ddhRandomExperiment q g (dist j))) : ℝ) -
            Game.succProbability (ProbComp.eval (ddhRealExperiment q g (dist j)))) := by
      have heval : ProbComp.eval (fixedDDHOTRoundEnvProg g q P I x D j) = env j :=
        eval_fixedDDHOTRoundEnvProg g q P I x D j
      by_cases hrecv : nthOracleSubCoalition I sc₁ j = some {1}
      · have hE (c) (hc) : RoundChallenge.coalition c = {1} := Option.some.inj
          ((mem_support_fixedDDHOTRoundEnvProg_coalition_eq g q P I x D j hc).symm.trans hrecv)
        rw [one_mul, eval_ddhRandom_roundEnvToFixed_of_receiver g q hgen _ hE,
          eval_ddhReal_roundEnvToFixed_of_receiver g q _ hE, heval]
        simp only [H, env, composeRoundEnv_succ_bind_roundGame]
      · have hne (c) (hc) : RoundChallenge.coalition c ≠ {1} := fun h1 => hrecv
          ((mem_support_fixedDDHOTRoundEnvProg_coalition_eq g q P I x D j hc).trans
            (congrArg some h1))
        have hD_eq : ProbComp.eval (ddhRealExperiment q g (dist j)) =
            ProbComp.eval (ddhRandomExperiment q g (dist j)) := by
          rw [eval_ddhRealExperiment_roundEnvToFixed,
            eval_ddhRandomExperiment_roundEnvToFixed g q hgen]
          exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun
            | .inl _, _ => rfl | .inr c, hr => by simp [hne c hr]
        rw [hD_eq, show H j = H (j + 1) by
          simpa only [H, env, composeRoundEnv_succ_bind_roundGame, ← heval] using
            roundGame_ddhOT_eq_of_ne_receiver g q _ hne, sub_self, sub_self, mul_zero]
    have hred := Game.succProbability_hybrid_reduction H
      (fun j => ProbComp.eval (ddhRandomExperiment q g (dist j)))
      (fun j => ProbComp.eval (ddhRealExperiment q g (dist j))) _ _ le_rfl 1 hstep
    simp only [Fin.isLt, ↓reduceIte, mul_one] at hred
    refine NNReal.coe_injective <| by
      rw [NNReal.coe_mul, NNReal.coe_natCast, semiHonestAdvantage, ddhAdvantage, ← hH0, ← hHR,
        Game.coe_advantage, Game.coe_advantage, eval_ddhRealExperiment_eq_bind,
        eval_ddhRandomExperiment_eq_bind, hHyb, hHyb, hred, abs_mul, Nat.abs_cast, abs_sub_comm]
      simp_rw [← eval_ddhRealExperiment_eq_bind, ← eval_ddhRandomExperiment_eq_bind]
  · simp [semiHonestAdvantage, ← hH0, ← hHR, Nat.eq_zero_of_not_pos hR]

/-- Deterministic plain-model fixed-group DDH-GMW protocol. -/
@[expose] noncomputable def gmwDDHOTProtocol (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwGroupOTProtocol g m n k C).compose (fun _ => ddhOTProtocol g q)

/-- Composed coalition simulator for `gmwDDHOTProtocol`. -/
@[expose] noncomputable def gmwDDHOTSim (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTProtocol g m n k C) (gmwGroupOTSim g m n k C I) (fun _ => ddhOTSimAll g q)

/-- Per-round fixed-group DDH reduction step for deterministic `gmwDDHOTProtocol`. Concrete
per-instance bound with unrestricted `ProbComp` simulator and no efficiency certificate or
asymptotic claim (#1212, #5293). -/
theorem semiHonestAdvantage_gmwDDHOT_le_sum (hg : g ≠ 0) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) (x : (i : Fin m) → BitString n) :
    ∀ D, semiHonestAdvantage (gmwDDHOTProtocol g q m n k C) noOracleWorld
        (Functionality.ofDeterministic (circuitFunctionality m n k C)) I
        (gmwDDHOTSim g q m n k C I) x D ≤
      ∑ j ∈ receiverOracleRounds I (gmwGroupOTSchedule G m n k C),
        ddhAdvantage q g (roundEnvToFixedDDHDistinguisher g q
          (fixedDDHOTRoundEnvProg g q (gmwGroupOTProtocol g m n k C) I x D j)) :=
  fun D => semiHonestAdvantage_compose_ddhOT_le_sum g q hgen (gmwGroupOTProtocol g m n k C)
    (Functionality.ofDeterministic (circuitFunctionality m n k C))
    (gmwGroupOTSim g m n k C) I x (perfectSemiHonestPrivate_gmwGroupOT hg m n k C I x) D

/-- Exact single uniform-hop fixed-group DDH hybrid reduction step for deterministic
`gmwDDHOTProtocol`. Concrete per-instance reduction with unrestricted `ProbComp` simulator and no
efficiency certificate or asymptotic claim (#1212, #5293). -/
theorem semiHonestAdvantage_gmwDDHOT_eq_mul_ddhAdvantage
    (hg : g ≠ 0) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k))
    (I : Finset (Fin m)) (x : (i : Fin m) → BitString n) :
    ∀ D, semiHonestAdvantage (gmwDDHOTProtocol g q m n k C) noOracleWorld
        (Functionality.ofDeterministic (circuitFunctionality m n k C)) I
        (gmwDDHOTSim g q m n k C I) x D =
      ((gmwOT12Schedule m n k C).oracleRounds : ℝ≥0) *
        ddhAdvantage q g
          (fixedDDHOTHybridDistinguisher g q (gmwGroupOTProtocol g m n k C) I x D) := by
  intro D
  have h := semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage g q hgen
    (gmwGroupOTProtocol g m n k C) (Functionality.ofDeterministic (circuitFunctionality m n k C))
    I (gmwGroupOTSim g m n k C I) x (perfectSemiHonestPrivate_gmwGroupOT hg m n k C I x) D
  rwa [oracleRounds_gmwGroupOTSchedule] at h

/-- Randomized plain-model fixed-group DDH-GMW protocol. -/
@[expose] noncomputable def gmwDDHOTRandomizedProtocol (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwGroupOTRandomizedProtocol g m coins n k C).compose (fun _ => ddhOTProtocol g q)

/-- Composed coalition simulator for `gmwDDHOTRandomizedProtocol`. -/
@[expose] noncomputable def gmwDDHOTRandomizedSim (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTRandomizedProtocol g m coins n k C)
    (gmwGroupOTRandomizedSim g m coins n k C I) (fun _ => ddhOTSimAll g q)

/-- Exact single uniform-hop fixed-group DDH hybrid reduction step for randomized
`gmwDDHOTRandomizedProtocol` against every proper coalition `I ≠ Finset.univ`. Concrete
per-instance reduction with unrestricted `ProbComp` simulator and no efficiency certificate or
asymptotic claim (#1212, #5293). -/
theorem semiHonestAdvantage_gmwDDHOTRandomized_eq_mul_ddhAdvantage
    (hg : g ≠ 0) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ) (x : (i : Fin m) → BitString n) :
    ∀ D, semiHonestAdvantage (gmwDDHOTRandomizedProtocol g q m coins n k C) noOracleWorld
        (randomizedCircuitFunctionality m coins n k C) I
        (gmwDDHOTRandomizedSim g q m coins n k C I) x D =
      ((gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))).oracleRounds : ℝ≥0)
        * ddhAdvantage q g
          (fixedDDHOTHybridDistinguisher g q
            (gmwGroupOTRandomizedProtocol g m coins n k C) I x D) := by
  intro D
  have h := semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage g q hgen
    (gmwGroupOTRandomizedProtocol g m coins n k C) _ I
    (gmwGroupOTRandomizedSim g m coins n k C I) x
    (perfectSemiHonestPrivateProper_gmwGroupOTRandomized hg m coins n k C I hI x) D
  rwa [oracleRounds_gmwGroupOTSchedule] at h

end FixedDDH

end Cslib.Crypto.Protocols.MPC
