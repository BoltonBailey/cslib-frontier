/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT.AuxClock
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.ZeroKnowledge.View
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Computability.Complexity.Classes.BPP.Countable
import CslibFrontier.Computability.Complexity.Classes.BPP.PPTGap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Goldreich–Oren Step: 2-Round Auxiliary-Input Zero Knowledge

This module formalizes the uniform strict-PPT step toward the Goldreich–Oren impossibility theorem
[GoldreichOren1994]: any language `L` admitting a 2-round (verifier-first: `V₁ → msg`, `P → resp`,
`V₂` decides) interactive proof system with nontrivial completeness–soundness gap `s < c` and
uniform strict-PPT auxiliary-input computational zero knowledge (`AuxInputZeroKnowledge`) belongs
to `BPP`. Consequently, no language outside `BPP` has such a 2-round auxiliary-input
zero-knowledge interactive proof.

## Scope and limitations

`AuxInputZeroKnowledge` matches the uniform strict-PPT convention of [Goldreich1998Fragments],
Definition 4.3.8, pp. 151–152, and p. 145. Expected-polynomial-time simulators (as in the full
statement of [GoldreichOren1994]) remain outside scope and open under `#5293`.

## Proof outline

Let `(V, P)` be a 2-round interactive proof for `L` with completeness `c`, soundness `s < c`, and
auxiliary-input zero knowledge (`AuxInputZeroKnowledge`, following [Goldreich1998Fragments],
Definition 4.3.8, pp. 151–152, with primary-input-clocked verifiers, simulators, and distinguishers
sharing the auxiliary input `z`).

1. Consider the deterministic auxiliary-input malicious verifier `goAuxVerifier` which parses a
   framed first message `msg` from a polynomial prefix of `z`, sends `msg` to the prover `P`, and
   outputs the prover's truncated reply `resp.take (V.respBound |(enc x)|)`.
2. Auxiliary-input zero knowledge yields a uniform strict PPT simulator `S` clocked in `|(enc x)|`
   (`IsPPTWithAux enc encBits S`), which by input-tape prefix locality
   (`IsPPTWithAux.exists_eval_take`) depends only on a polynomial prefix of `z` of length
   `c_S * (|(enc x)| + 1) ^ d_S`.
3. Pad `msg` via `Cslib.BitString.padWord (padBound |(enc x)|) msg` to an exact length
   `2 * padBound |(enc x)| + 1` exceeding `S`'s prefix bound, and place the honest verifier's
   private state `st` *after* the padding in `z = padWord (padBound |(enc x)|) msg ++ st`. Because
   `S` cannot read past the padding, `ProbComp.eval (S x z)` equals
   `ProbComp.eval (S x (padWord (padBound |(enc x)|) msg))` and is independent of `st`, while the
   uniform distinguisher `goDistinguisher` (chosen after `S`) recovers `st` from past the padding
   and evaluates `V.decide x st view`.
4. The explicit uniform strict PPT decider `goDecider` runs `out ← V.firstRound x`, runs
   `resp ← S x (padWord (padBound |(enc x)|) out.msg)`, and evaluates
   `V.decide x out.state (resp.take (V.respBound |(enc x)|))`.
   - On `x ∈ L` with `|(enc x)|` sufficiently large, averaging the pointwise distinguishing
     advantage bound over `out ← V.firstRound x` (`goDecider_advantage_le`) gives acceptance
     probability at least `c - (c - s) / 2`.
   - On every `x ∉ L`, the cheating prover `goCheatingProver` replying to `msg` with
     `S x (padWord (padBound |(enc x)|) msg)` induces the exact same acceptance law as `goDecider`
     (`eval_goDecider_eq_runAccept_goCheatingProver`), bounding acceptance probability by `s`
     (`goDecider_soundness_le`).
5. Shifting and amplifying the constant-gap PPT decider via
   `Cslib.Complexity.mem_BPP_of_isPPTOn_eventually_gap` concludes `L ∈ BPP enc`.

## Main definitions

* `Cslib.Crypto.Impossibilities.FirstRoundOutput`, `encFirstRoundOutput`: first-round verifier
  message and retained private state, with its structure encoding.
* `Cslib.Crypto.Impossibilities.TwoRoundVerifier`, `TwoRoundProof`: 2-round interactive verifier
  and proof system with completeness `c` and soundness `s` against unbounded stateful provers.
* `Cslib.Crypto.Impossibilities.AuxInputZeroKnowledge`: instance-indexed auxiliary-input
  computational zero knowledge against primary-input-clocked verifiers and distinguishers.
* `Cslib.Crypto.Impossibilities.goAuxVerifier`, `goDistinguisher`, `goDecider`, `goCheatingProver`:
  the Goldreich–Oren malicious verifier, distinguisher, BPP decider, and cheating prover.

## Main results

* `Cslib.Crypto.Impossibilities.eval_goDecider_eq_runAccept_goCheatingProver`,
  `Cslib.Crypto.Impossibilities.goDecider_soundness_le`,
  `Cslib.Crypto.Impossibilities.goDecider_advantage_le`,
  `Cslib.Crypto.Impossibilities.goDecider_completeness_ge`: exact soundness identity and concrete
  quantitative soundness/completeness bounds for `goDecider`.
* `Cslib.Crypto.Impossibilities.mem_BPP_of_twoRound_auxInputZeroKnowledge`,
  `Cslib.Crypto.Impossibilities.not_exists_twoRound_auxInputZeroKnowledge_of_not_mem_BPP`: the
  uniform strict-PPT Goldreich–Oren impossibility step and its contrapositive for languages outside
  `BPP`.

## References

* [O. Goldreich, Y. Oren,
  *Definitions and Properties of Zero-Knowledge Proof Systems*][GoldreichOren1994]
* [O. Goldreich,
  *Foundations of Cryptography (Fragments of a Book – Version 2.03)*][Goldreich1998Fragments],
  Definition 4.3.8, pp. 151–152, and p. 145.
-/

public section

namespace Cslib.Crypto.Impossibilities

open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 2-round interactive proof systems -/

/-- Output of the first round of a 2-round (verifier-first) interactive proof: the message `msg`
sent to the prover and the private verifier state `state` kept for the decision stage. -/
@[ext]
structure FirstRoundOutput where
  /-- First message sent from the verifier to the prover. -/
  msg : List Bool
  /-- Private verifier state retained for the decision stage. -/
  state : List Bool

/-- Structure encoding of `FirstRoundOutput` as the framed pair `(msg, state)`. -/
enc_structure encFirstRoundOutput : FirstRoundOutput where
  msg : encBits, state : encBits

/-- Encoded input `(x, (state, resp))` of a 2-round verifier's decision procedure: the instance `x`
encoded by `enc` and framed, followed by the framed private verifier state `state`, followed by the
prover's response `resp`. -/
abbrev encTwoRoundDecideInput {α : Type} (enc : α ↪ List Bool) :
    α × List Bool × List Bool ↪ List Bool :=
  encProd enc (encProd encBits encBits)

/-- A uniform strict PPT 2-round (verifier-first) interactive verifier `(V₁, V₂)`:
1. On input `x`, run `firstRound x` to sample the first message `msg` and private state `state`.
2. Send `msg` to the prover, receive reply `resp`, and read its prefix of length
   `respBound (enc x).length`.
3. Run `decide x state (resp.take (respBound (enc x).length))` to accept or reject. -/
structure TwoRoundVerifier {α : Type} (enc : α ↪ List Bool) where
  /-- First-round randomized message and private-state generator `V₁`. -/
  firstRound : α → ProbComp FirstRoundOutput
  /-- Maximum prover-response prefix length read by the verifier, as a function of `|(enc x)|`. -/
  respBound : ℕ → ℕ
  /-- Second-round decision procedure `V₂(x, state, resp)`. -/
  decide : α → List Bool → List Bool → ProbComp Bool
  /-- `firstRound` is uniform strict PPT in `x`. -/
  isPPT_firstRound : IsPPTOn enc encFirstRoundOutput firstRound
  /-- `respBound` is computable in polynomial time in unary. -/
  polyTime_respBound : ComputableInPolyTime respBound encUnary encUnary
  /-- `decide` is uniform strict PPT in `(x, state, resp)`. -/
  isPPT_decide : IsPPTOn (encTwoRoundDecideInput enc) encBool
    (fun ⟨x, st, resp⟩ => decide x st resp)

namespace TwoRoundVerifier

variable {α : Type} {enc : α ↪ List Bool}

/-- Embed a 2-round verifier as a single-query `FunctionOracleComp Unit Bool` verifier in the
sense of `Cslib.Complexity.IP`. -/
@[expose]
def toOracleVerifier (V : TwoRoundVerifier enc) (x : α) :
    FunctionOracleComp Unit Bool := do
  let out ← ProbOracleComp.sample (V.firstRound x)
  let resp ← List.take (V.respBound (enc x).length) <$> ProbOracleComp.query ((), out.msg)
  ProbOracleComp.sample (V.decide x out.state resp)

/-- `toOracleVerifier` is uniform strict oracle PPT in `x`. -/
theorem isOraclePPT_toOracleVerifier (V : TwoRoundVerifier enc) :
    IsOraclePPTOn enc encBool V.toOracleVerifier := by
  have := V.isPPT_firstRound
  have := V.polyTime_respBound
  have := V.isPPT_decide
  unfold toOracleVerifier
  realize_ppt

/-- Acceptance Boolean experiment (`Game`) of a 2-round verifier `V` interacting with an
arbitrary stateful prover `P : Prover Unit` on instance `x`. -/
@[expose]
noncomputable def runAccept (V : TwoRoundVerifier enc) (x : α)
    (P : Prover Unit) : Game :=
  (P.run (V.toOracleVerifier x) P.init).map Prod.fst

/-- Explicit 3-step bind expansion of `V.runAccept x P`. -/
@[simp, scoped grind =]
theorem runAccept_eq (V : TwoRoundVerifier enc) (x : α) (P : Prover Unit) :
    V.runAccept x P =
      (ProbComp.eval (V.firstRound x)).bind fun out =>
        ((P.respond ((), out.msg)).run P.init).bind fun p =>
          ProbComp.eval (V.decide x out.state (p.1.take (V.respBound (enc x).length))) := by
  simp only [runAccept, toOracleVerifier, Prover.run_bind, Prover.run_sample, Prover.run_map,
    Prover.run_query, PMF.map_bind, PMF.bind_map, Function.comp_def, Prod.map_fst]
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  refine congrArg (PMF.bind _) (funext fun p => ?_)
  rw [PMF.map_comp]
  exact PMF.map_id _

end TwoRoundVerifier

/-- A 2-round interactive proof system for a language `L : Set α` with completeness `c` and
soundness error `s` against computationally unbounded stateful provers. -/
structure TwoRoundProof {α : Type} (enc : α ↪ List Bool) (L : Set α) (c s : ℝ) where
  /-- The honest 2-round PPT verifier. -/
  verifier : TwoRoundVerifier enc
  /-- The honest prover family (possibly computationally unbounded and randomized). -/
  prover : α → Prover Unit
  /-- Completeness: on every `x ∈ L`, the honest prover convinces `verifier` with probability at
  least `c`. -/
  complete : ∀ x ∈ L, c ≤ Pr[verifier.runAccept x (prover x)]
  /-- Soundness: on every `x ∉ L`, every computationally unbounded stateful prover convinces
  `verifier` with probability at most `s`. -/
  sound : ∀ x ∉ L, ∀ P : Prover Unit, Pr[verifier.runAccept x P] ≤ s

/-- Any 2-round interactive proof with completeness `≥ 2 / 3` and soundness `≤ 1 / 3` places
`L ∈ IP enc`. -/
theorem TwoRoundProof.mem_IP {α : Type} {enc : α ↪ List Bool} {L : Set α} {c s : ℝ}
    (π : TwoRoundProof enc L c s) (hc : 2 / 3 ≤ c) (hs : s ≤ 1 / 3) : L ∈ IP enc := by
  refine ⟨π.verifier.toOracleVerifier, π.verifier.isOraclePPT_toOracleVerifier, ?_, ?_⟩
  · intro x hx
    refine ⟨π.prover x, ?_⟩
    have hprob : (2 / 3 : ℝ) ≤ Pr[π.verifier.runAccept x (π.prover x)] := hc.trans (π.complete x hx)
    have hfin : acceptProb (π.verifier.toOracleVerifier x) (π.prover x) ≠ ⊤ :=
      PMF.apply_ne_top _ _
    have hcast : ENNReal.ofReal (2 / 3 : ℝ) ≤
        acceptProb (π.verifier.toOracleVerifier x) (π.prover x) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hprob
    have h23 : (2 / 3 : ENNReal) = ENNReal.ofReal (2 / 3 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
      simp
    rwa [h23]
  · intro x hx P
    have hprob : Pr[π.verifier.runAccept x P] ≤ 1 / 3 := (π.sound x hx P).trans hs
    have hfin : acceptProb (π.verifier.toOracleVerifier x) P ≠ ⊤ := PMF.apply_ne_top _ _
    have hcast : acceptProb (π.verifier.toOracleVerifier x) P ≤ ENNReal.ofReal (1 / 3 : ℝ) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hprob
    have h13 : (1 / 3 : ENNReal) = ENNReal.ofReal (1 / 3 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
      simp
    rwa [h13]

/-! ### Auxiliary-input computational zero knowledge -/

/-- **Auxiliary-input computational zero knowledge** ([Goldreich1998Fragments], Definition 4.3.8,
pp. 151–152, with the strict-PPT convention on p. 145 and clock conventions on p. 152): for every
malicious verifier `Vstar` clocked in `|(enc x)|` (`IsOraclePPTWithAux enc encBits Vstar`), there
exists a uniform strict PPT simulator `S` clocked in `|(enc x)|` (`IsPPTWithAux enc encBits S`)
such that for every distinguisher `adversary` clocked in `|(enc x, view)|` receiving the same
arbitrary, unbounded auxiliary input `z : List Bool`, and every inverse-polynomial exponent `k : ℕ`,
the distinguishing advantage between `zkRealView (prover x) (Vstar x z)` and `ProbComp.eval (S x z)`
is eventually at most `1 / (|(enc x)| + 1) ^ k` across all `x ∈ L` and all `z : List Bool`.
Expected-polynomial-time simulators (as in [GoldreichOren1994]) remain open under `#5293`. -/
@[expose]
def AuxInputZeroKnowledge {α : Type} (enc : α ↪ List Bool) (L : Set α)
    (prover : α → Prover Unit) : Prop :=
  ∀ Vstar : α → List Bool → FunctionOracleComp Unit (List Bool),
    IsOraclePPTWithAux enc encBits Vstar →
    ∃ S : α → List Bool → ProbComp (List Bool),
      IsPPTWithAux enc encBits S ∧
      ∀ adversary : α → List Bool → List Bool → ProbComp Bool,
        IsPPTWithAux (encProd enc encBits) encBool (fun (x, view) z => adversary x z view) →
        ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
          ∀ (x : α) (z : List Bool),
            x ∈ L → (enc x).length = n →
            Game.advantage
              (distinguishingGame (zkRealView (prover x) (Vstar x z)) (adversary x z))
              (distinguishingGame (ProbComp.eval (S x z)) (adversary x z)) ≤
              (1 : ℝ≥0) / ((n : ℝ≥0) + 1) ^ k

/-! ### Explicit Goldreich–Oren constructions and efficiency certificates -/

/-- Deterministic auxiliary-input malicious verifier for Goldreich–Oren: truncates the auxiliary
input `z` to `2 * msgCap |(enc x)| + 1` bits, extracts the self-delimited first message
`undelimit (...)`, sends it to the prover, and returns the prover's reply truncated to
`V.respBound |(enc x)|`. -/
@[expose]
def goAuxVerifier {α : Type} (enc : α ↪ List Bool) (V : TwoRoundVerifier enc)
    (msgCap : ℕ → ℕ) (x : α) (z : List Bool) : FunctionOracleComp Unit (List Bool) :=
  List.take (V.respBound (enc x).length) <$>
    ProbOracleComp.query ((), Cslib.Encoding.undelimit (z.take (2 * msgCap (enc x).length + 1)))

/-- `goAuxVerifier` is uniform strict oracle PPT clocked in `x` (`IsOraclePPTWithAux`), when
`msgCap` is unary-polynomial-time bounded by `c_m * (n + 1) ^ d_m`. -/
theorem isOraclePPTWithAux_goAuxVerifier {α : Type} {enc : α ↪ List Bool}
    (V : TwoRoundVerifier enc) {msgCap : ℕ → ℕ}
    (hmsgCap : ComputableInPolyTime msgCap encUnary encUnary)
    {c_m d_m : ℕ} (hmsgLe : ∀ n, 2 * msgCap n + 1 ≤ c_m * (n + 1) ^ d_m) :
    IsOraclePPTWithAux enc encBits (goAuxVerifier enc V msgCap) := by
  have hOn : IsOraclePPTOn (encProd enc encBits) encBits
      (fun p : α × List Bool => goAuxVerifier enc V msgCap p.1 p.2) := by
    have := V.polyTime_respBound
    have := ComputableInPolyTime.undelimit
    unfold goAuxVerifier
    realize_ppt
  have haux := hOn.isOraclePPTWithAux_take c_m d_m
  refine haux.congr fun x z State oracle s => ?_
  have htake : (z.take (c_m * ((enc x).length + 1) ^ d_m)).take (2 * msgCap (enc x).length + 1) =
      z.take (2 * msgCap (enc x).length + 1) := by
    rw [List.take_take, Nat.min_eq_left (hmsgLe (enc x).length)]
  simp only [goAuxVerifier, htake]

/-- Goldreich–Oren distinguisher: recovers the honest verifier's private state `st` stored past
the `2 * padBound |(enc x)| + 1`-bit padding prefix of `z` (reading at most `stCap |(enc x)|`
bits), and evaluates `V.decide x st (view.take (V.respBound |(enc x)|))`. -/
@[expose]
def goDistinguisher {α : Type} (enc : α ↪ List Bool) (V : TwoRoundVerifier enc)
    (padBound stCap : ℕ → ℕ) (x : α) (z view : List Bool) : ProbComp Bool :=
  let padLen := 2 * padBound (enc x).length + 1
  let st := (z.take (padLen + stCap (enc x).length)).drop padLen
  V.decide x st (view.take (V.respBound (enc x).length))

/-- `goDistinguisher` is uniform strict PPT clocked in `(x, view)` (`IsPPTWithAux`). -/
theorem isPPTWithAux_goDistinguisher {α : Type} {enc : α ↪ List Bool}
    (V : TwoRoundVerifier enc) {padBound stCap : ℕ → ℕ}
    (hpad : ComputableInPolyTime padBound encUnary encUnary)
    (hstCap : ComputableInPolyTime stCap encUnary encUnary)
    {c_z d_z : ℕ} (hzLe : ∀ n, 2 * padBound n + 1 + stCap n ≤ c_z * (n + 1) ^ d_z) :
    IsPPTWithAux (encProd enc encBits) encBool
      (fun (x, view) z => goDistinguisher enc V padBound stCap x z view) := by
  let prog : (α × List Bool) → List Bool → ProbComp Bool :=
    fun (x, view) z => goDistinguisher enc V padBound stCap x z view
  have hOn : IsPPTOn (encProd (encProd enc encBits) encBits) encBool
      (fun p : (α × List Bool) × List Bool => prog p.1 p.2) := by
    have := V.polyTime_respBound
    have := V.isPPT_decide
    dsimp only [prog, goDistinguisher]
    realize_ppt
  have haux := hOn.isPPTWithAux_take (program := prog) c_z d_z
  refine haux.congr fun ⟨x, view⟩ z => ?_
  have hlen_le : (enc x).length ≤ (encProd enc encBits (x, view)).length := by enc_len
  have hbound : 2 * padBound (enc x).length + 1 + stCap (enc x).length ≤
      c_z * ((encProd enc encBits (x, view)).length + 1) ^ d_z :=
    (hzLe (enc x).length).trans
      (Nat.mul_le_mul_left c_z (Nat.pow_le_pow_left (Nat.add_le_add_right hlen_le 1) d_z))
  have htake :
      (z.take (c_z * ((encProd enc encBits (x, view)).length + 1) ^ d_z)).take
        (2 * padBound (enc x).length + 1 + stCap (enc x).length) =
      z.take (2 * padBound (enc x).length + 1 + stCap (enc x).length) := by
    rw [List.take_take, Nat.min_eq_left hbound]
  simp only [prog, goDistinguisher, htake]

/-- The Goldreich–Oren uniform PPT decider: runs `out ← V.firstRound x`, runs the simulator `S`
on the padded first message `padWord (padBound |(enc x)|) out.msg` (without revealing `out.state`),
and evaluates `V.decide x out.state (resp.take (V.respBound |(enc x)|))`. -/
@[expose]
def goDecider {α : Type} (enc : α ↪ List Bool) (V : TwoRoundVerifier enc)
    (S : α → List Bool → ProbComp (List Bool)) (padBound : ℕ → ℕ) (x : α) : ProbComp Bool := do
  let out ← V.firstRound x
  let resp ← S x (padWord (padBound (enc x).length) out.msg)
  V.decide x out.state (resp.take (V.respBound (enc x).length))

/-- `goDecider` is uniform strict PPT in `x`. -/
theorem isPPTOn_goDecider {α : Type} {enc : α ↪ List Bool}
    (V : TwoRoundVerifier enc) {S : α → List Bool → ProbComp (List Bool)}
    (hS : IsPPTWithAux enc encBits S) {padBound : ℕ → ℕ}
    (hpad : ComputableInPolyTime padBound encUnary encUnary) :
    IsPPTOn enc encBool (goDecider enc V S padBound) := by
  have := V.isPPT_firstRound
  have := V.polyTime_respBound
  have := V.isPPT_decide
  have hS_on := hS.isPPTOn
  have hpadWord : ComputableInPolyTime (fun p : α × FirstRoundOutput =>
      padWord (padBound (enc p.1).length) p.2.msg)
      (encProd enc encFirstRoundOutput) encBits :=
    ComputableInPolyTime.bitsPadWord (by realize_ppt) (by realize_ppt)
  unfold goDecider
  realize_ppt

/-- The Goldreich–Oren cheating prover: on any verifier message `msg`, runs the simulator `S` on
the padded message `padWord (padBound |(enc x)|) msg` (never seeing the verifier's private state)
and sends the output as its reply. -/
@[expose]
noncomputable def goCheatingProver {α : Type} (enc : α ↪ List Bool)
    (S : α → List Bool → ProbComp (List Bool)) (padBound : ℕ → ℕ) (x : α) : Prover Unit where
  State := Unit
  init := ()
  respond q _ := (ProbComp.eval (S x (padWord (padBound (enc x).length) q.2))).map (·, ())

/-! ### Exact soundness identity and concrete quantitative bounds -/

/-- Exact soundness identity: `goDecider` has the exact same Boolean acceptance distribution as the
honest verifier `V` interacting with the cheating prover `goCheatingProver`. -/
theorem eval_goDecider_eq_runAccept_goCheatingProver {α : Type} (enc : α ↪ List Bool)
    (V : TwoRoundVerifier enc) (S : α → List Bool → ProbComp (List Bool))
    (padBound : ℕ → ℕ) (x : α) :
    ProbComp.eval (goDecider enc V S padBound x) =
      V.runAccept x (goCheatingProver enc S padBound x) := by
  simp only [goDecider, goCheatingProver, TwoRoundVerifier.runAccept_eq, ProbComp.eval_bind,
    StateT.run, PMF.bind_map, Function.comp_def]

/-- **Concrete Goldreich–Oren soundness bound**: on every `x ∉ L`, `goDecider` accepts with
probability at most the proof system's soundness error `s`. -/
theorem goDecider_soundness_le {α : Type} {enc : α ↪ List Bool} {L : Set α} {c s : ℝ}
    (π : TwoRoundProof enc L c s) (S : α → List Bool → ProbComp (List Bool))
    (padBound : ℕ → ℕ) {x : α} (hx : x ∉ L) :
    Pr[goDecider enc π.verifier S padBound x] ≤ s := by
  rw [eval_goDecider_eq_runAccept_goCheatingProver]
  exact π.sound x hx (goCheatingProver enc S padBound x)

/-- Taking the first `2 * msgCap + 1` bits of `padWord padBound msg ++ st` and undelimiting
recovers `msg` whenever `msg.length ≤ msgCap`. -/
private theorem undelimit_take_padWord_append {msg st : List Bool} {msgCap padBound : ℕ}
    (hmsg : msg.length ≤ msgCap) :
    Cslib.Encoding.undelimit ((padWord padBound msg ++ st).take (2 * msgCap + 1)) = msg := by
  unfold padWord
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by enc_len)]
  exact undelimit_delimit_append msg _

/-- Dropping `2 * padBound + 1` bits from
`(padWord padBound msg ++ st).take (2 * padBound + 1 + stCap)` recovers `st` whenever
`msg.length ≤ padBound` and `st.length ≤ stCap`. -/
private theorem drop_take_padWord_append {msg st : List Bool} {padBound stCap : ℕ}
    (hmsg : msg.length ≤ padBound) (hst : st.length ≤ stCap) :
    ((padWord padBound msg ++ st).take (2 * padBound + 1 + stCap)).drop
      (2 * padBound + 1) = st := by
  have hlen : (padWord padBound msg).length = 2 * padBound + 1 := length_padWord hmsg
  rw [← hlen, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    show (padWord padBound msg).length + stCap - (padWord padBound msg).length = stCap by omega,
    List.take_of_length_le hst, List.drop_left]

/-- **Concrete Goldreich–Oren advantage bound**: if `S` ignores auxiliary bits past
`2 * padBound |(enc x)| + 1` and `goDistinguisher` has advantage at most `ε` on every padded
`(out.msg, out.state)` in the support of `V.firstRound x`, then `goDecider` is within `ε`
distinguishing advantage of the honest interaction `V.runAccept x P`. -/
theorem goDecider_advantage_le {α : Type} {enc : α ↪ List Bool}
    (V : TwoRoundVerifier enc) (P : Prover Unit)
    (S : α → List Bool → ProbComp (List Bool)) (msgCap padBound stCap : ℕ → ℕ)
    (x : α) (ε : ℝ≥0)
    (hcap_le : msgCap (enc x).length ≤ padBound (enc x).length)
    (hsupp : ∀ out ∈ (ProbComp.eval (V.firstRound x)).support,
      out.msg.length ≤ msgCap (enc x).length ∧ out.state.length ≤ stCap (enc x).length)
    (hS_take : ∀ z : List Bool,
      ProbComp.eval (S x (z.take (2 * padBound (enc x).length + 1))) = ProbComp.eval (S x z))
    (hadv : ∀ out ∈ (ProbComp.eval (V.firstRound x)).support,
      let z := padWord (padBound (enc x).length) out.msg ++ out.state
      Game.advantage
        (distinguishingGame (zkRealView P (goAuxVerifier enc V msgCap x z))
          (goDistinguisher enc V padBound stCap x z))
        (distinguishingGame (ProbComp.eval (S x z))
          (goDistinguisher enc V padBound stCap x z)) ≤ ε) :
    Game.advantage (V.runAccept x P) (ProbComp.eval (goDecider enc V S padBound x)) ≤ ε := by
  have hreal_eq : V.runAccept x P = (ProbComp.eval (V.firstRound x)).bind fun out =>
      ((P.respond ((), out.msg)).run P.init).bind fun p =>
        ProbComp.eval (V.decide x out.state (p.1.take (V.respBound (enc x).length))) :=
    V.runAccept_eq x P
  have hdec_eq : ProbComp.eval (goDecider enc V S padBound x) =
      (ProbComp.eval (V.firstRound x)).bind fun out =>
        (ProbComp.eval (S x (padWord (padBound (enc x).length) out.msg))).bind fun resp =>
          ProbComp.eval (V.decide x out.state (resp.take (V.respBound (enc x).length))) := by
    simp only [goDecider, ProbComp.eval_bind]
  rw [hreal_eq, hdec_eq]
  refine Game.advantage_bind_le_of_support (ProbComp.eval (V.firstRound x)) _ _ fun out hout => ?_
  obtain ⟨hmsg_le, hst_le⟩ := hsupp out hout
  have hmsg_pad : out.msg.length ≤ padBound (enc x).length := hmsg_le.trans hcap_le
  let z := padWord (padBound (enc x).length) out.msg ++ out.state
  have hund : Cslib.Encoding.undelimit (z.take (2 * msgCap (enc x).length + 1)) = out.msg :=
    undelimit_take_padWord_append hmsg_le
  have hdrop : (z.take (2 * padBound (enc x).length + 1 + stCap (enc x).length)).drop
      (2 * padBound (enc x).length + 1) = out.state :=
    drop_take_padWord_append hmsg_pad hst_le
  have htake_z : z.take (2 * padBound (enc x).length + 1) =
      padWord (padBound (enc x).length) out.msg := by
    have hlen : (padWord (padBound (enc x).length) out.msg).length =
        2 * padBound (enc x).length + 1 := length_padWord hmsg_pad
    simp only [z, ← hlen, List.take_left]
  have hreal_out :
      distinguishingGame (zkRealView P (goAuxVerifier enc V msgCap x z))
        (goDistinguisher enc V padBound stCap x z) =
      ((P.respond ((), out.msg)).run P.init).bind fun p =>
        ProbComp.eval
          (V.decide x out.state (p.1.take (V.respBound (enc x).length))) := by
    simp only [distinguishingGame_eq_bind, zkRealView, goAuxVerifier, goDistinguisher, hund,
      hdrop, Prover.run_map, Prover.run_query, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def, Prod.map_fst, List.take_take, min_self]
  have hsim_out :
      distinguishingGame (ProbComp.eval (S x z))
        (goDistinguisher enc V padBound stCap x z) =
      (ProbComp.eval (S x (padWord (padBound (enc x).length) out.msg))).bind fun resp =>
        ProbComp.eval
          (V.decide x out.state (resp.take (V.respBound (enc x).length))) := by
    rw [← hS_take z, htake_z]
    simp only [distinguishingGame_eq_bind, goDistinguisher, hdrop, PMF.monad_bind_eq_bind]
  rw [← hreal_out, ← hsim_out]
  exact hadv out hout

/-- **Concrete Goldreich–Oren completeness bound**: under the hypotheses of
`goDecider_advantage_le`, `goDecider` accepts `x` with probability at least
`Pr[V.runAccept x P] - ε`. -/
theorem goDecider_completeness_ge {α : Type} {enc : α ↪ List Bool}
    (V : TwoRoundVerifier enc) (P : Prover Unit)
    (S : α → List Bool → ProbComp (List Bool)) (msgCap padBound stCap : ℕ → ℕ)
    (x : α) (ε : ℝ≥0)
    (hcap_le : msgCap (enc x).length ≤ padBound (enc x).length)
    (hsupp : ∀ out ∈ (ProbComp.eval (V.firstRound x)).support,
      out.msg.length ≤ msgCap (enc x).length ∧ out.state.length ≤ stCap (enc x).length)
    (hS_take : ∀ z : List Bool,
      ProbComp.eval (S x (z.take (2 * padBound (enc x).length + 1))) = ProbComp.eval (S x z))
    (hadv : ∀ out ∈ (ProbComp.eval (V.firstRound x)).support,
      let z := padWord (padBound (enc x).length) out.msg ++ out.state
      Game.advantage
        (distinguishingGame (zkRealView P (goAuxVerifier enc V msgCap x z))
          (goDistinguisher enc V padBound stCap x z))
        (distinguishingGame (ProbComp.eval (S x z))
          (goDistinguisher enc V padBound stCap x z)) ≤ ε) :
    Pr[V.runAccept x P] - (ε : ℝ) ≤ Pr[goDecider enc V S padBound x] := by
  have h := goDecider_advantage_le V P S msgCap padBound stCap x ε hcap_le hsupp hS_take hadv
  have hreal : (Game.advantage (V.runAccept x P)
      (ProbComp.eval (goDecider enc V S padBound x)) : ℝ) ≤ (ε : ℝ) := by exact_mod_cast h
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability] at hreal
  linarith [(le_abs_self _).trans hreal]

/-! ### Impossibility step: Goldreich–Oren (1994) -/

/-- Strict-PPT auxiliary-input zero-knowledge step toward [GoldreichOren1994]
(expected-polynomial-time simulation remains open under `#5293`): any language `L` with a 2-round
interactive proof system having nontrivial completeness–soundness gap `s < c` and uniform
strict-PPT auxiliary-input computational zero knowledge (`AuxInputZeroKnowledge`, matching
[Goldreich1998Fragments], Definition 4.3.8 and p. 145) belongs to `BPP enc`. -/
theorem mem_BPP_of_twoRound_auxInputZeroKnowledge {α : Type} {enc : α ↪ List Bool}
    {L : Set α} {c s : ℝ} (π : TwoRoundProof enc L c s) (hgap : s < c)
    (hzk : AuxInputZeroKnowledge enc L π.prover) :
    L ∈ BPP enc := by
  obtain ⟨c₁, d₁, hlen₁⟩ := π.verifier.isPPT_firstRound.length_le
  let msgCap : ℕ → ℕ := fun n => c₁ * (n + 1) ^ d₁
  have hmsgCap : ComputableInPolyTime msgCap encUnary encUnary := by
    dsimp only [msgCap]
    fun_prop
  have hV_aux : IsOraclePPTWithAux enc encBits (goAuxVerifier enc π.verifier msgCap) :=
    isOraclePPTWithAux_goAuxVerifier π.verifier hmsgCap (c_m := 2 * c₁ + 1) (d_m := d₁) fun n => by
      have hpos : 1 ≤ (n + 1) ^ d₁ := Nat.one_le_pow _ _ (Nat.succ_pos n)
      dsimp only [msgCap]
      nlinarith
  obtain ⟨S, hS_aux, hS_zk⟩ := hzk (goAuxVerifier enc π.verifier msgCap) hV_aux
  obtain ⟨c_S, d_S, hS_take⟩ := hS_aux.exists_eval_take
  let padBound : ℕ → ℕ := fun n => msgCap n + c_S * (n + 1) ^ d_S
  have hpad : ComputableInPolyTime padBound encUnary encUnary := by
    dsimp only [padBound, msgCap]
    fun_prop
  let c_z : ℕ := 3 * c₁ + 2 * c_S + 1
  let d_z : ℕ := max d₁ d_S
  have hD_aux : IsPPTWithAux (encProd enc encBits) encBool
      (fun (x, view) z => goDistinguisher enc π.verifier padBound msgCap x z view) :=
    isPPTWithAux_goDistinguisher π.verifier hpad hmsgCap (c_z := c_z) (d_z := d_z) fun n => by
      have h1 : (n + 1) ^ d₁ ≤ (n + 1) ^ d_z :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left d₁ d_S)
      have h2 : (n + 1) ^ d_S ≤ (n + 1) ^ d_z :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right d₁ d_S)
      have hpos : 1 ≤ (n + 1) ^ d_z := Nat.one_le_pow _ _ (Nat.succ_pos n)
      dsimp only [padBound, msgCap, c_z]
      nlinarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hS_zk _ hD_aux 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / (c - s))
  refine mem_BPP_of_isPPTOn_eventually_gap (D := goDecider enc π.verifier S padBound)
    (c := (c + s) / 2) (s := s) (N₀ := max N₁ N₂)
    (isPPTOn_goDecider π.verifier hS_aux hpad) (by linarith) ?_
    (fun _ _ hxL => goDecider_soundness_le π S padBound hxL)
  intro x hxlen hxL
  let ε : ℝ≥0 := (1 : ℝ≥0) / (((enc x).length : ℝ≥0) + 1) ^ 1
  have hcomp := goDecider_completeness_ge π.verifier (π.prover x) S msgCap padBound msgCap x ε
    (Nat.le_add_right _ _)
    (fun out hout =>
      ⟨(encFirstRoundOutput_msg_length_le out).trans (hlen₁ x out hout),
        (encFirstRoundOutput_state_length_le out).trans (hlen₁ x out hout)⟩)
    (fun z => hS_take x z (by dsimp only [padBound]; omega))
    (fun out _ => hN₁ (enc x).length ((le_max_left N₁ N₂).trans hxlen) x _ hxL rfl)
  have hε_lt : (ε : ℝ) ≤ (c - s) / 2 := by
    have hden : 2 / (c - s) < ((enc x).length : ℝ) + 1 := by
      cast_linarith [(le_max_right N₁ N₂).trans hxlen]
    have hε_eq : (ε : ℝ) = 1 / (((enc x).length : ℝ) + 1) := by simp [ε]
    rw [hε_eq, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2), one_mul]
    rw [div_lt_iff₀ (sub_pos.mpr hgap)] at hden
    linarith
  linarith [π.complete x hxL]

/-- Contrapositive step of `mem_BPP_of_twoRound_auxInputZeroKnowledge`: no language outside
`BPP enc` has a 2-round interactive proof system with `s < c` and uniform strict-PPT
auxiliary-input computational zero knowledge. -/
theorem not_exists_twoRound_auxInputZeroKnowledge_of_not_mem_BPP {α : Type} {enc : α ↪ List Bool}
    {L : Set α} (hL : L ∉ BPP enc) {c s : ℝ} (hgap : s < c) :
    ¬ ∃ π : TwoRoundProof enc L c s, AuxInputZeroKnowledge enc L π.prover :=
  fun ⟨π, hzk⟩ => hL (mem_BPP_of_twoRound_auxInputZeroKnowledge π hgap hzk)

/-! ### Non-vacuity and negative/boundary witnesses -/

private def headTrueLang : Set (List Bool) :=
  { w | w.headD false = true }

private def trivialTwoRoundVerifier : TwoRoundVerifier encBits where
  firstRound _ := pure ⟨[], []⟩
  respBound _ := 0
  decide x _ _ := pure (x.headD false)
  isPPT_firstRound :=
    (ComputableInPolyTime.const (encIn := encBits)
      (encOut := encFirstRoundOutput) ⟨[], []⟩).isPPTOn
  polyTime_respBound := ComputableInPolyTime.const 0
  isPPT_decide := by
    have hheadBit : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := by
      polytime
    exact (hheadBit.comp (ComputableInPolyTime.fst _ _)).isPPTOn

private noncomputable def trivialTwoRoundProof :
    TwoRoundProof encBits headTrueLang 1 0 where
  verifier := trivialTwoRoundVerifier
  prover _ := Prover.const []
  complete x hx := by
    have h : x.headD false = true := hx
    simp only [TwoRoundVerifier.runAccept_eq, trivialTwoRoundVerifier, Prover.const,
      Prover.stateless, StateT.run, ProbComp.eval_pure, PMF.pure_bind, h]
    simp
  sound x hx P := by
    have h : x.headD false = false := Bool.eq_false_iff.mpr hx
    simp only [TwoRoundVerifier.runAccept_eq, trivialTwoRoundVerifier, ProbComp.eval_pure,
      PMF.pure_bind, h]
    simp

/-- Non-vacuity witness: there exists a nontrivial 2-round interactive proof (on a language with
both members and non-members) satisfying `AuxInputZeroKnowledge` with exact simulation, confirming
the hypotheses of `mem_BPP_of_twoRound_auxInputZeroKnowledge` are jointly satisfiable. -/
theorem auxInputZeroKnowledge_trivial :
    ∃ (L : Set (List Bool)) (π : TwoRoundProof encBits L 1 0),
      [true] ∈ L ∧ [false] ∉ L ∧ AuxInputZeroKnowledge encBits L π.prover := by
  refine ⟨headTrueLang, trivialTwoRoundProof, by simp [headTrueLang], by simp [headTrueLang], ?_⟩
  intro Vstar hV
  obtain ⟨c_V, d_V, hV_take⟩ := hV.exists_run_interpret_take
  let S₀ : List Bool → List Bool → ProbComp (List Bool) := fun x z =>
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun (_ : Unit × List Bool) (_ : Unit) => pure (([] : List Bool), ())))
      (Vstar x z)).run ()
  have hS₀_on : IsPPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool => S₀ p.1 p.2) :=
    (hV.isOraclePPTOn.run_interpret_preprocess_of_finite
      (operationEncoding := encFinEnum Unit) (stateEncoding := encFinEnum Unit)
      (prepare := id) (initial := fun _ => ()) (handler := fun _ _ _ => pure ([], ()))
      ComputableInPolyTime.id'
      ((ComputableInPolyTime.const ([] : List Bool)).prod (ComputableInPolyTime.const ())).isPPTOn
      (ComputableInPolyTime.const ())).map (ComputableInPolyTime.fst _ _)
  let S : List Bool → List Bool → ProbComp (List Bool) := fun x z =>
    S₀ x (z.take (c_V * (x.length + 1) ^ d_V))
  refine ⟨S, hS₀_on.isPPTWithAux_take c_V d_V,
    fun adversary _ _ => Filter.Eventually.of_forall fun _ x z _ _ => ?_⟩
  have h1 : ProbComp.eval (S x z) =
      zkRealView (Prover.const []) (Vstar x (z.take (c_V * (x.length + 1) ^ d_V))) := by
    simp only [S, S₀, zkRealView, Prover.run, Prover.const, Prover.stateless,
      ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
    rfl
  have h2 := hV_take x z le_rfl Unit (Prover.const (Operation := Unit) []).respond
    (Prover.const (Operation := Unit) []).init
  have heq : ProbComp.eval (S x z) =
      zkRealView (Prover.const (Operation := Unit) []) (Vstar x z) := by
    rw [h1, zkRealView, zkRealView]
    exact congrArg (PMF.map Prod.fst) h2
  rw [trivialTwoRoundProof, heq, Game.advantage_self]
  exact zero_le

private def alwaysAcceptTwoRoundVerifier : TwoRoundVerifier encBits where
  firstRound _ := pure ⟨[], []⟩
  respBound _ := 0
  decide _ _ _ := pure true
  isPPT_firstRound :=
    (ComputableInPolyTime.const (encIn := encBits)
      (encOut := encFirstRoundOutput) ⟨[], []⟩).isPPTOn
  polyTime_respBound := ComputableInPolyTime.const 0
  isPPT_decide :=
    (ComputableInPolyTime.const (encIn := encTwoRoundDecideInput encBits) true).isPPTOn

private example {s : ℝ} (hs : s < 1) :
    ¬ ∀ x ∉ headTrueLang, ∀ P : Prover Unit,
      Pr[alwaysAcceptTwoRoundVerifier.runAccept x P] ≤ s := by
  intro h
  have h1 := h [false] (by simp [headTrueLang]) (Prover.const [])
  simp [alwaysAcceptTwoRoundVerifier] at h1
  linarith

/-- Unconditional falsification of `AuxInputZeroKnowledge`: for any language `L ∉ BPP encBits`,
a prover on `Set.univ` that replies with the characteristic bit of `L` is not auxiliary-input
zero knowledge (otherwise the simulator would place `L ∈ BPP encBits`). -/
theorem not_auxInputZeroKnowledge_nonBPP :
    ∃ prover : List Bool → Prover Unit,
      ¬ AuxInputZeroKnowledge encBits Set.univ prover := by
  classical
  obtain ⟨L, hL⟩ := exists_not_mem_BPP
  let prover : List Bool → Prover Unit := fun x => Prover.const [decide (x ∈ L)]
  refine ⟨prover, fun hzk => hL ?_⟩
  let Vstar : List Bool → List Bool → FunctionOracleComp Unit (List Bool) :=
    fun _ _ => List.take 1 <$> ProbOracleComp.query ((), [])
  have hV_aux : IsOraclePPTWithAux encBits encBits Vstar := by
    have hV_on : IsOraclePPTOn (encProd encBits encBits) encBits (fun p => Vstar p.1 p.2) := by
      unfold Vstar
      realize_ppt
    simpa [Vstar] using hV_on.isOraclePPTWithAux_take (program := Vstar) 0 0
  obtain ⟨S, hS_aux, hS_zk⟩ := hzk Vstar hV_aux
  let adv : List Bool → List Bool → List Bool → ProbComp Bool :=
    fun _ _ view => pure (view.headD false)
  have hadv_aux : IsPPTWithAux (encProd encBits encBits) encBool
      (fun (x, view) z => adv x z view) := by
    let advProg : (List Bool × List Bool) → List Bool → ProbComp Bool :=
      fun (x, view) z => adv x z view
    have hadv_on : IsPPTOn (encProd (encProd encBits encBits) encBits) encBool
        (fun p : (List Bool × List Bool) × List Bool => advProg p.1 p.2) := by
      dsimp only [advProg, adv]
      realize_ppt
    simpa [advProg, adv] using hadv_on.isPPTWithAux_take (program := advProg) 0 0
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hS_zk adv hadv_aux 1)
  let D : List Bool → ProbComp Bool := fun x => (fun v => v.headD false) <$> S x []
  have hD_ppt : IsPPTOn encBits encBool D := by
    have := hS_aux.isPPTOn
    dsimp only [D]
    realize_ppt
  have hclose : ∀ x : List Bool, max N₁ 3 ≤ x.length →
      |(if x ∈ L then (1 : ℝ) else 0) - Pr[D x]| ≤ 1 / 3 := fun x hx => by
    have hadv := NNReal.coe_le_coe.mpr
      (hN₁ x.length ((le_max_left N₁ 3).trans hx) x [] trivial rfl)
    have hreal : Pr[distinguishingGame (zkRealView (prover x) (Vstar x [])) (adv x [])] =
        if x ∈ L then 1 else 0 := by
      simp only [distinguishingGame_eq_bind, zkRealView, prover, Vstar, adv, Prover.const,
        Prover.stateless, Prover.run_map, Prover.run_query, StateT.run, PMF.monad_bind_eq_bind,
        PMF.pure_map, PMF.pure_bind, Prod.map_fst, List.take_succ_cons, List.take_zero,
        List.headD_cons, ProbComp.eval_pure, PMF.pure_apply]
      by_cases hxL : x ∈ L <;> simp [hxL]
    have hsim : Pr[distinguishingGame (ProbComp.eval (S x [])) (adv x [])] = Pr[D x] := by
      simp only [distinguishingGame_eq_bind, adv, D, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.map]
      rfl
    simp only [NNReal.coe_div, NNReal.coe_one, pow_one, NNReal.coe_add, NNReal.coe_natCast,
      Game.coe_advantage, Game.coe_succProbability, hreal, hsim] at hadv
    exact hadv.trans ((div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)).mpr
      (by cast_linarith [(le_max_right N₁ 3).trans hx]))
  refine mem_BPP_of_isPPTOn_eventually_gap (D := D) (c := 2 / 3) (s := 1 / 3) (N₀ := max N₁ 3)
    hD_ppt (by norm_num)
    (fun x hx hxL => by linarith [(le_abs_self _).trans (by simpa [hxL] using hclose x hx)])
    (fun x hx hxL => by simpa [hxL] using hclose x hx)

end Cslib.Crypto.Impossibilities
