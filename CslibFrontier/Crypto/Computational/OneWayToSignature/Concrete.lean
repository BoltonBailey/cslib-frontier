/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.OneWay.Control
public import CslibFrontier.Crypto.Computational.OneWayToSignature
public import CslibFrontier.Crypto.Computational.Signature.Bridge
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Finite-control reductions and concrete attacks for OWF–signature reductions

Complements `CslibFrontier.Crypto.Computational.OneWayToSignature` ([BonehShoup2023], Section 14.1,
pp. 584–585) and `CslibFrontier.Crypto.Computational.OneWay.Control` with a finite-control
`SignatureScheme → OneWay` transfer, an existential finite-control bridge for `lamportScheme`, and
explicit concrete attacks and refutations on `lamportScheme`:

1. **Finite-control `SignatureScheme → OneWay` reduction**:
   `sigToOwfControlProfile` and `exists_controlProfile_sigToOwfForgerBody` lift any
   `WithinInversionControl` adversary profile `B` across the shared zero-query reduction
   `sigToOwfForgerBody` (`CslibFrontier.Crypto.Computational.OneWayToSignature`) via uniform
   scheme-only overheads `(kGlue, sGlue, c, d)`.
   `succWithin_inversionGame_sigKeyFunction_of_control` (with those overheads hoisted independently
   of `SigResource`, `budget`, `hlaw`, `SigWithin`, `εS`, `mapRes`, and `hctrl`, falling back to
   `1` when `size < budget m`) transfers concrete `Game.SuccWithin` one-time signature security
   to concrete `WithinInversionControl` OWF security on `sigKeyFunction`, and
   `oneWay_sigKeyFunction_of_controlWithin` recovers asymptotic `OneWay` without an extra `hsupp`
   premise.
   *Scope note (`#4088` / `#5285`)*: `WithinAllQueries n 0` is sufficient for `hctrl` because
   `sigToOwfForger` makes zero queries, though not necessary for non-vacuity (`S.eufOneTimeGame`
   already caps answered queries at `1`). To avoid vacuity in `hS ∧ hneg` (a fixed-control,
   `0`-query machine with unbounded running time can brute-force `S.keyGen n`, and `n`-dependent
   hardwiring avoids a uniform polynomial envelope), callers must instantiate `SigWithin` with a
   predicate bounding running time / step budget, encoded machine description size (both control
   states and tapes / transition table), and uniform polynomial efficiency (`IsOraclePPT` across
   `n`), rather than query-only `WithinQueries` or un-descripted `WithinOracleTimeUpTo`.
2. **Existential finite-control Lamport bridge**:
   `exists_lamportUniformInverter_of_computesOracleInTime` and
   `exists_succProbability_eufOneTimeGame_lamport_le_of_controlWithin` cut a halting oracle
   machine off at a polynomial-time clock `clock n pk` via `IsOraclePPTOn.runOracle_of_clock` and
   hoist the uniform inverter and polynomially bounded `ControlProfile` ahead of `{valid}`,
   `(hvalid)`, `{ε}`, and `(hconc)`, requiring `T n pk.length ≤ clock n pk` only on supported
   public keys of `lamportKeyGen f n` for `1 ≤ n`. Pending an oracle finite-control compiler
   (`#5285`), the resulting `ControlProfile` is existential and depends on `(f, A, T, clock)`
   rather than giving a constructive resource map of `(k, Nat.card Control, T, clock)`.
3. **Sharp concrete attacks and refutations on `lamportScheme`**:
   * `lamportTwoQueryForger` (`2` queries): wins `(lamportScheme f hf).eufCmaGame` with
     probability `1` (`= PMF.pure true`) for **every** `f` (`hf`) and `n ≥ 2`, refuting `EUFCMA`
     (`not_eufCMA_lamport`).
   * `lamportMalleableForger` (`1` query): exploits non-canonical trailing-bit decoding of `frames`
     to win `((lamportScheme f hf).toScheme n).oneTimeSufCmaExperiment` with probability `1`
     (`= PMF.pure true`) for **every** `f` (`hf`) and `1 ≤ n`.
   * Complementing the `0`-query breaks `lamportConstForger` (`n = 0` and constant-on-`{0,1}ⁿ` maps)
     and `lamportRightInverseForger` (`n`-bit `f`-preimages on `{0,1}ⁿ`) in
     `CslibFrontier.Crypto.Computational.OneTimeSignature.Concrete`.

## Main definitions

* `Cslib.Crypto.sigToOwfControlProfile`: lifted finite-control profile for `sigToOwfForgerBody`.
* `Cslib.Crypto.lamportTwoQueryForger`: unconditional `2`-query `eufCmaGame` forger for `n ≥ 2`.
* `Cslib.Crypto.lamportMalleableForger`: unconditional `1`-query `oneTimeSufCmaExperiment` forger
  for `n ≥ 1`.

## Main results

* `Cslib.Crypto.withinAllQueries_sigToOwfForger`: `sigToOwfForger` makes `0` signing queries.
* `Cslib.Crypto.polynomiallyBounded_sigToOwfControlProfile`: polynomial closure of
  `sigToOwfControlProfile`.
* `Cslib.Crypto.exists_controlProfile_sigToOwfForgerBody`: adversary-independent finite-control
  lift across `sigToOwfForgerBody`.
* `Cslib.Crypto.succWithin_inversionGame_sigKeyFunction_of_control`,
  `Cslib.Crypto.oneWay_sigKeyFunction_of_controlWithin`: concrete `Game.SuccWithin` and asymptotic
  `OneWay` reductions from finite-control one-time signature security.
* `Cslib.Crypto.exists_lamportUniformInverter_of_computesOracleInTime`,
  `Cslib.Crypto.exists_succProbability_eufOneTimeGame_lamport_le_of_controlWithin`: existential
  finite-control bridge for `lamportScheme`.
* `Cslib.Crypto.withinAllQueries_lamportTwoQueryForger`,
  `Cslib.Crypto.isOraclePPT_lamportTwoQueryForger`,
  `Cslib.Crypto.eval_eufCmaGame_lamportTwoQueryForger_eq_pure_true`,
  `Cslib.Crypto.not_eufCMA_lamport`: unconditional `2`-query `eufCmaGame` break and `¬ EUFCMA`.
* `Cslib.Crypto.withinAllQueries_lamportMalleableForger`,
  `Cslib.Crypto.isOraclePPT_lamportMalleableForger`,
  `Cslib.Crypto.eval_oneTimeSufCmaExperiment_lamportMalleableForger_eq_pure_true`: unconditional
  `1`-query trailing-bit framing SUF-CMA break.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.11.1 (Definition 8.6, p. 336), Section 13.1 (Attack Game 13.1, p. 529; Definition 13.2
  and Attack Game 13.2, p. 530), Section 14.1 (Definitions 14.1–14.2, pp. 583–584; basic Lamport
  scheme `S_L` and Theorem 14.1, pp. 584–585).
* [J. Rompel, *One-Way Functions are Necessary and Sufficient for Secure Signatures*][Rompel1990]
  (full text not directly inspected; the finite-control concrete formulation of the necessity
  direction, the existential finite-control Lamport bridge, and the concrete `lamportScheme`
  attacks/refutations are original library infrastructure and constructions).
-/

public section

namespace Cslib.Crypto

open Filter Probability _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped NNReal

/-! ### 1. Finite-control `SignatureScheme → OneWay` reduction and concrete transfer -/

/-- `sigToOwfForger` issues `0` external signing queries at every `(n, pk)`. -/
theorem withinAllQueries_sigToOwfForger (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (adversary : Inverter) (n : ℕ) :
    Game.WithinAllQueries n 0 (sigToOwfForger S evaluate schedule adversary) :=
  fun _ => ProbOracleComp.IsQueryBounded.sample _

/-- Lifted finite-control profile achieved by `sigToOwfForgerBody` from an inverter profile `B`
and fixed scheme-only reduction overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def sigToOwfControlProfile (kGlue sGlue c d : ℕ)
    (B : ControlTime.ControlProfile) : ControlTime.ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := ControlTime.seqTime
    (ControlTime.samplePrepareSteps c d (fun k => ControlTime.gluePoly c d k + B.profile k))
    (ControlTime.gluePoly c d)

/-- Polynomial preservation of `sigToOwfControlProfile`. -/
theorem polynomiallyBounded_sigToOwfControlProfile (kGlue sGlue c d : ℕ)
    {B : ControlTime.ControlProfile} (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (sigToOwfControlProfile kGlue sGlue c d B).profile :=
  ControlTime.polynomiallyBounded_seqTime
    (ControlTime.polynomiallyBounded_samplePrepareSteps
      ((ControlTime.polynomiallyBounded_gluePoly c d).add hB))
    (ControlTime.polynomiallyBounded_gluePoly c d)

private noncomputable def sigToOwfPost (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool)
    (q : ℕ × List Bool) : ProbComp (List Bool × List Bool) := do
  let msg := List.replicate q.1 false
  let sig ← S.sign (evaluate q.1 q.2).2 msg
  return (msg, sig)

/-- **Adversary-independent finite-control transfer for `sigToOwfForgerBody`**: fixed machine
overheads `(kGlue, sGlue, c, d)` depending only on `(S, evaluate, schedule)` lift any
`WithinInversionControl` profile `B` on `adversary` to `ControlTime.WithinControlProfile` on
`sigToOwfForgerBody`. -/
theorem exists_controlProfile_sigToOwfForgerBody (S : SignatureScheme)
    {evaluate : ℕ → List Bool → List Bool × List Bool} {schedule : ℕ → ℕ}
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hsched : ComputableInPolyTime schedule encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (adversary : Inverter) (n : ℕ) (B : ControlTime.ControlProfile),
        WithinInversionControl 0 B adversary →
        ControlTime.WithinControlProfile (encProd encUnary encBits) (encProd encBits encBits) n
          (sigToOwfControlProfile kGlue sGlue c d B)
          (fun p => sigToOwfForgerBody S evaluate schedule adversary p.1 p.2) := by
  let samp : ℕ × List Bool → ProbComp ℕ :=
    fun p => ProbComp.sampleDyadicIndex (schedule (p.1 + 1))
  let keepN : ℕ × List Bool → ℕ :=
    fun t => ((Decoder.unary.pair Decoder.bits).decode t.2).1
  let prep : (ℕ × List Bool) × ℕ → ℕ × List Bool :=
    fun q => (q.2, encProd encUnary encBits q.1)
  have hsamp : IsPPTOn (encProd encUnary encBits) encUnary samp := by
    have _ := hsched; realize_ppt [samp]
  have hkeepN : ComputableInPolyTime keepN (encProd encUnary encBits) encUnary := by
    have _ := (Decoder.unary.pair Decoder.bits).computableInPolyTime; realize_ppt [keepN]
  have hprep : ComputableInPolyTime prep
      (encProd (encProd encUnary encBits) encUnary) (encProd encUnary encBits) := by
    realize_ppt [prep]
  have hpostPPT : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (sigToOwfPost S evaluate) := by have _ := heval; realize_ppt [sigToOwfPost]
  obtain ⟨tS, sS, cS, dS, _, _, hSamp⟩ := ControlTime.exists_keep_ppt_controlTime hsamp
  obtain ⟨tK, sK, cK, dK, _, _, hKeep⟩ := ControlTime.exists_keep_controlTime hkeepN
  obtain ⟨tP, sP, cP, dP, _, _, hPrep⟩ := ControlTime.exists_prepare_controlTime hprep
  obtain ⟨tPo, sPo, cPo, dPo, _, _, hPost⟩ :=
    ControlTime.exists_computesInControlTimeOn_of_isPPTOn hpostPPT
  let c := cS + cK + cP + cPo
  let d := dS + dK + dP + dPo
  refine ⟨tK + tP + tS + tPo + 6, sS + sP + sK + sPo + 3 * ControlTime.compOverheadStates,
    c, d, by omega, by omega, fun adversary n B hadv => ?_⟩
  let T : ℕ → ℕ := fun k => ControlTime.gluePoly c d k + B.profile k
  have h1 := hSamp.mono le_rfl le_rfl fun _ =>
    Nat.mul_le_mul_left 2 (ControlTime.gluePoly_mono (by omega : cS ≤ c) (by omega : dS ≤ d) le_rfl)
  have h2K' := (hKeep hadv).mono le_rfl le_rfl fun _ =>
    Nat.add_le_add_right
      (ControlTime.gluePoly_mono (by omega : cK ≤ c) (by omega : dK ≤ d) le_rfl) _
  have h2P : ComputesInControlTimeOn (encProd (encProd encUnary encBits) encUnary)
      (encProd encUnary encBits) (tK + B.tapes + tP + 2)
      (sP + (sK + B.states) + ControlTime.compOverheadStates)
      (fun z => ControlTime.prepareSteps c d T
        (encProd (encProd encUnary encBits) encUnary z).length)
      (fun q => (fun cand => (keepN (prep q), cand)) <$> adversary (prep q).1 (prep q).2) :=
    (hPrep (T := T) h2K').mono le_rfl le_rfl fun z => by
      have hp := ControlTime.gluePoly_mono (by omega : cP ≤ c) (by omega : dP ≤ d)
        (le_refl (encProd (encProd encUnary encBits) encUnary z).length)
      have hs := ControlTime.stepEnvelope_mono T hp
      simp only [ControlTime.prepareSteps]; omega
  have h12 := h1.bind_seqTime (t₁ := fun m => 2 * ControlTime.gluePoly c d m)
    (ControlTime.prepareSteps_mono c d T) h2P
  have hPost' := hPost.mono le_rfl le_rfl fun _ =>
    ControlTime.gluePoly_mono (by omega : cPo ≤ c) (by omega : dPo ≤ d) le_rfl
  have h123 := h12.bind_seqTime (t₁ := ControlTime.samplePrepareSteps c d T)
    (ControlTime.gluePoly_mono_right c d) hPost'
  refine (h123.mono (by dsimp only [sigToOwfControlProfile]; omega)
    (by dsimp only [sigToOwfControlProfile, ControlTime.compOverheadStates]; omega)
    fun _ => le_rfl).congr fun ⟨m, pk⟩ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm,
    sigToOwfForgerBody, sigToOwfPost, keepN, prep, samp,
    (Decoder.unary.pair Decoder.bits).decode_enc]

/-- **Concrete `Game.SuccWithin` transfer for `sigKeyFunction`**: scheme-only overheads
`(kGlue, sGlue, c, d)` depending solely on `(S, evaluate, schedule)` lift concrete one-time
signature security `(SigWithin, εS)` (for any `SigWithin` admitting zero-query closed
`WithinControlProfile` forgers via `mapRes`) to concrete `WithinInversionControl` OWF security on
`sigKeyFunction`, falling back trivially to `1` when `size < budget m` (note `budget` is
unconstrained relative to `schedule`).

Per `#5285`, `WithinAllQueries n 0` is sufficient for `hctrl` (because `sigToOwfForger` makes zero
queries), not necessary for non-vacuity (`S.eufOneTimeGame` already caps answered queries at `1`);
callers must instantiate `SigWithin` with a predicate bounding running time / step budget, encoded
machine description size (both control states and tapes / transition table), and uniform polynomial
efficiency (`IsOraclePPT` across `n`), not `WithinQueries` or un-descripted `WithinOracleTimeUpTo`,
and note that `(dyadicSize (schedule (m + 1)) : ℝ≥0)` requires `εS m (mapRes m B')` smaller than
`1 / dyadicSize (schedule (m + 1))` for nontrivial (`< 1`) concrete inversion bounds. -/
theorem succWithin_inversionGame_sigKeyFunction_of_control (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hsched : ComputableInPolyTime schedule encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {SigResource : Type*} (budget : ℕ → ℕ)
        (_ : ∀ k, k ≤ schedule k)
        (_ : ∀ k (cand : List Bool), GeneratorReindex.parameter schedule cand.length = k →
          evaluate k cand ∈ (ProbComp.eval (S.keyGen k)).support)
        (_ : ∀ k size, budget k ≤ size →
          ProbComp.eval (S.keyGen k) = (BitString.uniformList size).map (evaluate k))
        {SigWithin : ℕ → SigResource → Forger → Prop} {εS : ℕ → SigResource → ℝ≥0},
        Game.SuccWithin (fun F m => ProbComp.eval (S.eufOneTimeGame F m)) SigWithin εS →
        ∀ (mapRes : ℕ → ControlTime.ControlProfile → SigResource),
        (∀ (n : ℕ) (B : ControlTime.ControlProfile)
          (body : ℕ × List Bool → ProbComp (List Bool × List Bool)),
          ControlTime.WithinControlProfile (encProd encUnary encBits)
            (encProd encBits encBits) n B body →
          SigWithin n (mapRes n B) fun m pk => ProbOracleComp.sample (body (m, pk))) →
        Game.SuccWithin (fun adv size =>
            ProbComp.eval (inversionGame (sigKeyFunction evaluate schedule) adv size))
          WithinInversionControl
          (fun size B =>
            let m := GeneratorReindex.parameter schedule size
            let B' := sigToOwfControlProfile kGlue sGlue c d B
            if budget m ≤ size then
              (dyadicSize (schedule (m + 1)) : ℝ≥0) * εS m (mapRes m B')
            else 1) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hW⟩ :=
    exists_controlProfile_sigToOwfForgerBody S heval hsched
  refine ⟨kGlue, sGlue, c, d, hc, hd, ?_⟩
  intro SigResource budget hge hsupp hlaw SigWithin εS hS mapRes hctrl size B adv hadv
  dsimp only
  split_ifs with hcond
  · set m := GeneratorReindex.parameter schedule size
    set B' := sigToOwfControlProfile kGlue sGlue c d B
    have hred := succProbability_inversionGame_sigKeyFunction_le S evaluate schedule hge
      (hsupp m) (hlaw m size hcond) adv
    have hsig := hS m (mapRes m B') (sigToOwfForger S evaluate schedule adv)
      (hctrl m B' _ (hW adv m B hadv))
    exact hred.trans (mul_le_mul_of_nonneg_left hsig zero_le)
  · exact Game.succProbability_le_one _

/-- Asymptotic recovery of `OneWay (sigKeyFunction evaluate schedule)` from concrete one-time
security under any finite-control-admitting `SigWithin` whose error surface decays negligibly
along every polynomially bounded `ControlProfile`. No separate support premise `hsupp` is needed:
for `size ≥ schedule 1`, `hlaw` applies both to `size` and to every preimage candidate `cand` with
the same positive reindexed parameter.

Per `#5285`, to avoid vacuity in `hS ∧ hneg`, callers must instantiate `SigWithin` so it bounds
running time / step budget, encoded machine description size, and uniform `IsOraclePPT` efficiency
across `n` (`WithinAllQueries n 0` is sufficient for `hctrl`, not necessary for non-vacuity). -/
theorem oneWay_sigKeyFunction_of_controlWithin
    {SigResource : Type*} (S : SignatureScheme)
    (c d : ℕ) (evaluate : ℕ → List Bool → List Bool × List Bool)
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hlaw : ∀ k size, c * ((encUnary k).length + 1) ^ d ≤ size →
      ProbComp.eval (S.keyGen k) = (BitString.uniformList size).map (evaluate k))
    {SigWithin : ℕ → SigResource → Forger → Prop} {εS : ℕ → SigResource → ℝ≥0}
    (hS : Game.SuccWithin (fun F m => ProbComp.eval (S.eufOneTimeGame F m)) SigWithin εS)
    (mapRes : ℕ → ControlTime.ControlProfile → SigResource)
    (hctrl : ∀ (n : ℕ) (B : ControlTime.ControlProfile)
      (body : ℕ × List Bool → ProbComp (List Bool × List Bool)),
      ControlTime.WithinControlProfile (encProd encUnary encBits)
        (encProd encBits encBits) n B body →
      SigWithin n (mapRes n B) fun m pk => ProbOracleComp.sample (body (m, pk)))
    (hneg : ∀ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εS n (mapRes n B)) :
    OneWay (sigKeyFunction evaluate (fun n => c * (n + 1) ^ d + n + 1)) := by
  let schedule : ℕ → ℕ := fun n => c * (n + 1) ^ d + n + 1
  have hsched : ComputableInPolyTime schedule encUnary encUnary := by
    dsimp only [schedule]; realize_ppt
  have hge : ∀ k, k + 1 ≤ schedule k := fun k => by dsimp [schedule]; omega
  obtain ⟨kGlue, sGlue, cG, dG, -, -, hW⟩ :=
    exists_controlProfile_sigToOwfForgerBody S heval hsched
  refine oneWay_of_controlWithin (computableInPolyTime_sigKeyFunction (by fun_prop) hsched)
    (ε := fun size B =>
      if schedule 1 ≤ size then
        let m := GeneratorReindex.parameter schedule size
        (dyadicSize (schedule (m + 1)) : ℝ≥0) *
          εS m (mapRes m (sigToOwfControlProfile kGlue sGlue cG dG B))
      else 1) ?_ fun B hB => ?_
  · intro size B adv hadv
    dsimp only
    split_ifs with hcond
    · set m := GeneratorReindex.parameter schedule size
      have hm1 : 1 ≤ m :=
        Nat.le_findGreatest ((Nat.le_succ 1).trans ((hge 1).trans hcond)) hcond
      have hsch0 : schedule 0 ≤ size := by
        have hc2 : c ≤ c * 2 ^ d := Nat.le_mul_of_pos_right c (pow_pos (by decide) d)
        have : schedule 0 ≤ schedule 1 := by
          dsimp [schedule]
          rw [one_pow, mul_one]
          omega
        exact this.trans hcond
      have hfits : schedule m ≤ size := GeneratorReindex.parameter_fits hsch0
      have hbud : c * ((encUnary m).length + 1) ^ d ≤ size := by
        simp only [encUnary_apply, List.length_replicate]
        dsimp [schedule] at hfits; omega
      have hsupp : ∀ cand : List Bool, GeneratorReindex.parameter schedule cand.length = m →
          evaluate m cand ∈ (ProbComp.eval (S.keyGen m)).support := by
        intro cand hcand
        have hschC : schedule m ≤ cand.length := by
          have hmne : m ≠ 0 := by omega
          exact (Nat.findGreatest_eq_iff.mp hcand).2.1 hmne
        have hbudC : c * ((encUnary m).length + 1) ^ d ≤ cand.length := by
          simp only [encUnary_apply, List.length_replicate]
          dsimp [schedule] at hschC; omega
        rw [hlaw m cand.length hbudC, PMF.mem_support_map_iff]
        exact ⟨cand, BitString.mem_support_uniformList_iff.mpr rfl, rfl⟩
      have hred := succProbability_inversionGame_sigKeyFunction_le S evaluate schedule
        (fun k => (hge k).trans' (Nat.le_succ k)) hsupp (hlaw m size hbud) adv
      set B' := sigToOwfControlProfile kGlue sGlue cG dG B
      have hsig := hS m (mapRes m B') (sigToOwfForger S evaluate schedule adv)
        (hctrl m B' _ (hW adv m B hadv))
      exact hred.trans (mul_le_mul_of_nonneg_left hsig zero_le)
    · exact Game.succProbability_le_one _
  · set B' := sigToOwfControlProfile kGlue sGlue cG dG B
    have hscaled := (hneg B' (polynomiallyBounded_sigToOwfControlProfile kGlue sGlue cG dG hB))
      |>.polynomiallyBounded_mul (dyadicSize_polynomiallyBounded.comp
        (hsched.polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 1))))
    have hdecay := hscaled.comp_of_polynomial_bound
      (GeneratorReindex.parameter_tendsto schedule)
      (hsched.polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 1)))
      (Eventually.of_forall fun size => (GeneratorReindex.lt_length_succ_parameter hge size).le)
    refine negligible_of_eventually_le hdecay ?_
    filter_upwards [eventually_ge_atTop (schedule 1)] with size hsize
    simp [hsize]

/-! ### 2. Existential finite-control Lamport bridge (`#5285` scope) -/

private noncomputable def clockedForger {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (clock : ℕ → List Bool → ℕ) : Forger :=
  fun n pk =>
    (Decoder.bits.pair Decoder.bits).decode <$>
      machine.runOracle (clock n pk) (encProd encUnary encBits (n, pk))

private theorem isOraclePPT_clockedForger {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) {clock : ℕ → List Bool → ℕ}
    (hclock : ComputableInPolyTime (fun p : ℕ × List Bool => clock p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPT (encProd encBits encBits) (clockedForger machine clock) := by
  let decClock : List Bool → ℕ := fun word =>
    let p := (Decoder.unary.pair Decoder.bits).decode word
    clock p.1 p.2
  have hdec : ComputableInPolyTime decClock encBits encUnary := by
    have _ := (Decoder.unary.pair Decoder.bits).computableInPolyTime
    dsimp only [decClock]; realize_ppt
  have hrun := (IsOraclePPTOn.runOracle_of_clock machine hdec).preprocess
    (.of_enc_eq (.id' (encIn := encProd encUnary encBits)) fun _ => rfl)
  exact ((hrun.congr fun p _ _ _ => by
    simp only [decClock, ← encProd_apply, (Decoder.unary.pair Decoder.bits).decode_enc]).map
    (Decoder.bits.pair Decoder.bits).computableInPolyTime).isOraclePPT

private theorem runWith_clockedForger_eq {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (clock : ℕ → List Bool → ℕ)
    {t : ℕ} {A : Forger} {n : ℕ} {pk : List Bool}
    (hle : t ≤ clock n pk)
    {State : Type} (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s : State)
    (hlaw : ProbOracleComp.runWith oracle (encProd encBits encBits <$> A n pk) s =
      ProbOracleComp.runWith oracle
        (machine.runOracle t (encProd encUnary encBits (n, pk))) s)
    (hhalt : ∀ final ∈ (ProbOracleComp.runWith oracle
        (machine.runOracleConfigFrom t
          (machine.initialConfig (encProd encUnary encBits (n, pk)))) s).support,
      final.1.tapes.state = none) :
    ProbOracleComp.runWith oracle (clockedForger machine clock n pk) s =
      ProbOracleComp.runWith oracle (A n pk) s := by
  rw [clockedForger, ProbOracleComp.runWith_map, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map,
    MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted machine oracle _ hle s hhalt,
    ← ProbOracleComp.runWith_map, ← MultiTapePTM.runOracle_eq_map, ← hlaw,
    ProbOracleComp.runWith_map, PMF.map_comp]
  have hid : (Prod.map (Decoder.bits.pair Decoder.bits).decode (id : State → State) ∘
      Prod.map (encProd encBits encBits) (id : State → State)) = id := by
    funext ⟨x, st⟩
    exact Prod.ext ((Decoder.bits.pair Decoder.bits).decode_enc x) rfl
  rw [hid, PMF.map_id]

private theorem mem_keyGen_pk_of_mem_simKeys {f : List Bool → List Bool} {n j : ℕ}
    (hj : j < 2 * n) {xStar : List Bool} (hx : xStar.length = n) {pk sk : List Bool}
    (hmem : (pk, sk) ∈ (ProbComp.eval (lamportSimKeys f n j (f xStar))).support) :
    ∃ sk', (pk, sk') ∈ (ProbComp.eval (lamportKeyGen f n)).support := by
  supp_cases hmem [lamportSimKeys] with ⟨front, hfront, back, hback, heq⟩
  obtain ⟨hfrontLen, hfrontElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hfront
  obtain ⟨hbackLen, hbackElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hback
  refine ⟨encList encBits (front ++ xStar :: back), ?_⟩
  rw [show pk = encList encBits ((front ++ xStar :: back).map f) by
    simpa [List.map_append] using heq.1]
  simp only [lamportKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, ProbComp.mem_support_replicate_iff]
  refine ⟨front ++ xStar :: back, ⟨by simp [hfrontLen, hbackLen]; omega, fun w hw => ?_⟩, rfl⟩
  rw [BitString.eval_sampleList]
  simp only [List.mem_append, List.mem_cons] at hw
  rcases hw with hw | rfl | hw
  · simpa [BitString.eval_sampleList] using hfrontElem w hw
  · exact BitString.mem_support_uniformList_iff.mpr hx
  · simpa [BitString.eval_sampleList] using hbackElem w hw

/-- **Existential uniform finite-control Lamport reduction**: given an explicit halting oracle
forger `A` (`ComputesOracleInTime (encProd encBits encBits) T A`) and a polynomial-time clock
envelope `clock` bounding `T n pk.length ≤ clock n pk` on supported keys of `lamportKeyGen f n`
for `1 ≤ n`, there exist a uniform strict-PPT `inverter` and a polynomially bounded
`ControlProfile` `prof` hoisted ahead of `{valid}`, `(hvalid)` satisfying the `dyadicSize (2 * n)`
bound of `succProbability_eufOneTimeGame_lamport_le`. Pending an oracle finite-control compiler
(`#5285`), `prof` is obtained existentially via
`ControlTime.exists_withinControlProfile_of_isPPTOn` rather than as an explicit formula in
`(k, Nat.card Control, T, clock)`. -/
theorem exists_lamportUniformInverter_of_computesOracleInTime {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {T : ℕ → ℕ → ℕ} {clock : ℕ → List Bool → ℕ} {A : Forger}
    (hA : ComputesOracleInTime (encProd encBits encBits) T A)
    (hclock : ComputableInPolyTime (fun p : ℕ × List Bool => clock p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hle : ∀ n, 1 ≤ n → ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (lamportKeyGen f n)).support →
      T n pk.length ≤ clock n pk) :
    ∃ (inverter : Inverter) (prof : ControlTime.ControlProfile),
      IsPPT encBits inverter ∧ PolynomiallyBounded prof.profile ∧
      (∀ n, WithinInversionControl n prof inverter) ∧
      ∀ {valid : ℕ → List Bool → Bool}
        (_ : ∀ n (w : List Bool), w.length = n → valid n w = true) (n : ℕ),
        Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame A n)) ≤
          (dyadicSize (2 * n) : ℝ≥0) *
            Game.succProbability (ProbComp.eval (inversionGameOn f valid inverter n)) := by
  obtain ⟨_, k, Control, hfin, machine, hrun⟩ := hA
  have : Finite Control := hfin
  let forger' := clockedForger machine clock
  have hppt : IsPPT encBits (lamportInverter f hf forger') :=
    isPPT_lamportInverter hf (isOraclePPT_clockedForger machine hclock)
  obtain ⟨prof, hprof, hwithin⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn hppt.on
  refine ⟨lamportInverter f hf forger', prof, hppt, hprof, hwithin, fun {valid} hvalid n => ?_⟩
  have heq : ProbComp.eval (inversionGameOn f valid (lamportInverter f hf forger') n) =
      ProbComp.eval (inversionGameOn f valid (lamportInverter f hf A) n) := by
    by_cases hn : 1 ≤ n
    · simp only [inversionGameOn, ProbComp.eval_bind]
      refine PMF.bind_congr_on_support _ _ _ fun xStar hxStar => ?_
      rw [BitString.eval_sampleList] at hxStar
      have hxLen : xStar.length = n := BitString.length_of_mem_support_uniformList hxStar
      congr 1
      simp only [lamportInverter, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun j => ?_)
      split_ifs with hj
      · rw [ProbComp.eval_bind, ProbComp.eval_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
        obtain ⟨sk', hpkMem⟩ := mem_keyGen_pk_of_mem_simKeys hj hxLen hkeys
        obtain ⟨hlaw, hhalt⟩ := hrun (n, pk) (List (List Bool))
          (fun q s => ProbComp.eval ((lamportScheme f hf).oneTimeSigningOracle n sk q s)) []
        have hrunEq := runWith_clockedForger_eq machine clock (hle n hn pk sk' hpkMem)
          (fun q s => ProbComp.eval ((lamportScheme f hf).oneTimeSigningOracle n sk q s)) []
          hlaw hhalt
        simp only [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
        rw [hrunEq]
      · rfl
    · obtain rfl : n = 0 := by omega
      simp [inversionGameOn, lamportInverter]
  rw [heq]
  exact succProbability_eufOneTimeGame_lamport_le hf (hvalid n) A

/-- Existential `ControlProfile` consequence for `lamportScheme` (`#5285` scope): hoisting `prof`
ahead of `{valid}`, `(hvalid)`, `{ε}`, and `(hconc)`, any concrete `WithinInversionControl` bound
`ε` on `f` yields `(dyadicSize (2 * n) : ℝ≥0) * ε n prof` against any halting oracle forger
admitting a polynomial-time clock envelope over honest public keys of `lamportKeyGen f n`
(`1 ≤ n`). Because `prof` is existential and depends on `(f, A, T, clock)` rather than a
constructive resource map, this theorem cannot instantiate a budget-restricted `ε` at a single
fixed `n`. -/
theorem exists_succProbability_eufOneTimeGame_lamport_le_of_controlWithin
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {T : ℕ → ℕ → ℕ} {clock : ℕ → List Bool → ℕ} {A : Forger}
    (hA : ComputesOracleInTime (encProd encBits encBits) T A)
    (hclock : ComputableInPolyTime (fun p : ℕ × List Bool => clock p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hle : ∀ n, 1 ≤ n → ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (lamportKeyGen f n)).support →
      T n pk.length ≤ clock n pk) :
    ∃ prof : ControlTime.ControlProfile, PolynomiallyBounded prof.profile ∧
      ∀ {valid : ℕ → List Bool → Bool}
        (_ : ∀ n (w : List Bool), w.length = n → valid n w = true)
        {ε : ℕ → ControlTime.ControlProfile → ℝ≥0},
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGameOn f valid adv n))
          WithinInversionControl ε →
        ∀ n, Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame A n)) ≤
          (dyadicSize (2 * n) : ℝ≥0) * ε n prof := by
  obtain ⟨inv, prof, -, hprof, hwithin, hbound⟩ :=
    exists_lamportUniformInverter_of_computesOracleInTime hf hA hclock hle
  exact ⟨prof, hprof, fun {valid} hvalid {ε} hconc n =>
    (hbound hvalid n).trans (mul_le_mul_of_nonneg_left (hconc n prof inv (hwithin n)) zero_le)⟩

/-! ### 3. Sharp concrete attacks and refutations on `lamportScheme` -/

/-- Unconditional 2-query forger breaking Lamport's full `eufCmaGame` at every `n ≥ 2`: queries
`0^n` and `1^n` (taking up to `n * (2 * n + 1)` reply bits), mixes word `0` from `sig1` with words
`1..n-1` from `sig0`, and outputs a valid signature on `true :: 0^(n-1)`. -/
@[expose] def lamportTwoQueryForger : Forger :=
  fun n _ => do
    let sig0 ← List.take (n * (2 * n + 1)) <$> ProbOracleComp.query ((), List.replicate n false)
    let sig1 ← List.take (n * (2 * n + 1)) <$> ProbOracleComp.query ((), List.replicate n true)
    return (true :: List.replicate (n - 1) false,
      encList encBits ((frames sig1).getD 0 [] :: (frames sig0).tail))

/-- `lamportTwoQueryForger` issues at most `2` signing queries at every `(n, pk)`. -/
theorem withinAllQueries_lamportTwoQueryForger (n : ℕ) :
    Game.WithinAllQueries n 2 lamportTwoQueryForger :=
  fun _ =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query ((), List.replicate n false))).bind fun _ =>
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query ((), List.replicate n true))).bind fun _ => .pure _ 0

/-- `lamportTwoQueryForger` is uniformly strict oracle PPT. -/
theorem isOraclePPT_lamportTwoQueryForger :
    IsOraclePPT (encProd encBits encBits) lamportTwoQueryForger := by
  have _ := computableInPolyTime_frames
  have _ := IsOraclePPTOn.query_take () (input := encProd encUnary encBits)
    (limit := fun p : ℕ × List Bool => p.1 * (2 * p.1 + 1))
    (request := fun p : ℕ × List Bool => List.replicate p.1 false) (by fun_prop) (by fun_prop)
  have _ := IsOraclePPTOn.query_take () (input := encProd (encProd encUnary encBits) encBits)
    (limit := fun q : (ℕ × List Bool) × List Bool => q.1.1 * (2 * q.1.1 + 1))
    (request := fun q : (ℕ × List Bool) × List Bool => List.replicate q.1.1 true)
    (by fun_prop) (by fun_prop)
  realize_ppt [lamportTwoQueryForger]

private theorem lamportSign_sigWords_length_le {n : ℕ} {skWords : List (List Bool)}
    (msg : List Bool) (hskLen : skWords.length = 2 * n)
    (hskElem : ∀ x ∈ skWords, x ∈ (ProbComp.eval (BitString.sampleList n)).support) :
    (encList encBits ((List.range n).map fun i =>
      skWords.getD (2 * i + (msg.getD i false).toNat) [])).length ≤ n * (2 * n + 1) := by
  rw [Turing.MultiTapeTM.length_encList_of_forall encBits _ (k := n) fun w hw => ?_,
    List.length_map, List.length_range]
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  rw [List.mem_range] at hi
  have hidx : 2 * i + (msg.getD i false).toNat < skWords.length := by
    have := Bool.toNat_le (msg.getD i false); omega
  rw [encBits_apply, List.getD_eq_getElem _ _ hidx]
  have hmem := hskElem _ (List.getElem_mem hidx)
  rw [BitString.eval_sampleList] at hmem
  exact BitString.length_of_mem_support_uniformList hmem

/-- **Unconditional probability-`1` break of `lamportScheme` under 2 signing queries (`n ≥ 2`)**:
for every `f` (`hf`), `lamportTwoQueryForger` wins `(lamportScheme f hf).eufCmaGame` with exact
distribution `PMF.pure true` (probability `1`) at every `n ≥ 2`. -/
theorem eval_eufCmaGame_lamportTwoQueryForger_eq_pure_true {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {n : ℕ} (hn : 2 ≤ n) :
    ProbComp.eval ((lamportScheme f hf).eufCmaGame lamportTwoQueryForger n) = PMF.pure true := by
  simp only [SignatureScheme.eufCmaGame, lamportScheme, lamportKeyGen, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun skWords hsk => ?_
  obtain ⟨hskLen, hskElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hsk
  have htake0 := List.take_of_length_le
    (lamportSign_sigWords_length_le (List.replicate n false) hskLen hskElem)
  have htake1 := List.take_of_length_le
    (lamportSign_sigWords_length_le (List.replicate n true) hskLen hskElem)
  have hframes : ∀ l : List (List Bool), frames (encList encBits l) = l := fun l => by
    rw [frames_encList, coe_encBits, List.map_id]
  simp only [lamportTwoQueryForger, ProbOracleComp.query, interp_norm]
  simp only [StateT.run, SignatureScheme.signingOracle, SignatureScheme.signingOracleOn,
    List.length_replicate, beq_self_eq_true, ↓reduceIte, lamportSign, hframes, hskLen, pmf_norm]
  rw [htake0, htake1]
  have hdrop : ((List.range n).map fun i =>
      skWords.getD (2 * i + ((List.replicate n false).getD i false).toNat) []).tail =
      (List.range (n - 1)).map fun j => skWords.getD (2 * (j + 1)) [] := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_tail, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem (List.replicate n false) false (by simp at hj2 ⊢; omega),
      List.getElem_replicate]; simp [Nat.mul_add, Nat.add_comm]
  have hlen_msg : (true :: List.replicate (n - 1) false).length = n := by simp; omega
  have hfresh : (List.replicate n true :: [List.replicate n false]).contains
      (true :: List.replicate (n - 1) false) = false := by
    rcases n with _ | _ | k <;> [omega; omega; simp [List.replicate_succ]]
  have hspliced :
      (((List.range n).map fun k => skWords.getD
        (2 * k + ((List.replicate n true).getD k false).toNat) []).getD 0 [] ::
        ((List.range n).map fun k => skWords.getD
          (2 * k + ((List.replicate n false).getD k false).toNat) []).tail) =
      ((List.range n).map fun i => skWords.getD
        (2 * i + ((true :: List.replicate (n - 1) false).getD i false).toNat) []) := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    rcases i with _ | j
    · simp [show (0 : ℕ) < n by omega]
    · simp only [List.getElem_cons_succ, hdrop, List.getElem_map, List.getElem_range]
      congr 1
      have hj : j + 1 < n := by simp at hi2; omega
      simp [Nat.mul_add, Nat.add_comm]
  have hkey : (encList encBits (skWords.map f), encList encBits skWords) ∈
      (ProbComp.eval (lamportKeyGen f n)).support := by
    simp only [lamportKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨skWords, hsk, rfl⟩
  have hsigMem : encList encBits ((List.range n).map fun i =>
      skWords.getD (2 * i + ((true :: List.replicate (n - 1) false).getD i false).toNat) []) ∈
      (ProbComp.eval (lamportSign (encList encBits skWords)
        (true :: List.replicate (n - 1) false))).support := by
    simp [lamportSign, hframes, hskLen, hlen_msg]
  have hver := lamportVerify_lamportSign f n _ hkey (true :: List.replicate (n - 1) false)
    hlen_msg _ hsigMem
  simp only [hframes, hspliced, hlen_msg, beq_self_eq_true, hfresh, Bool.not_false, Bool.true_and,
    hver]

/-- Unconditional `EUFCMA` refutation for `lamportScheme`: for **every** polynomial-time function
`f` (even when `f` is one-way, in which case `lamportScheme f hf` is `OneTimeEUFCMA`),
`lamportScheme f hf` is never `EUFCMA`. -/
theorem not_eufCMA_lamport {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) : ¬ (lamportScheme f hf).EUFCMA := by
  intro heuf
  refine not_negligible_const one_ne_zero (negligible_of_eventually_le
    (heuf.negligible lamportTwoQueryForger isOraclePPT_lamportTwoQueryForger) ?_)
  refine Filter.eventually_atTop.mpr ⟨2, fun n hn =>
    (Game.succProbability_eq_one_iff.mpr
      (eval_eufCmaGame_lamportTwoQueryForger_eq_pure_true hf hn)).ge⟩

private def tailTrue : List Bool → List Bool
  | [] => [true]
  | b :: xs => true :: b :: tailTrue xs

private theorem undelimit_dropDelimited_tailTrue (x : List Bool) :
    undelimit (tailTrue x) = x ∧ dropDelimited (tailTrue x) = [] := by
  induction x with
  | nil => simp [tailTrue]
  | cons b xs ih =>
    simp [tailTrue, undelimit_true_cons_cons, dropDelimited_true_cons_cons, ih]

private theorem frames_tailTrue (x : List Bool) : frames (tailTrue x) = [x] := by
  have hne : tailTrue x ≠ [] := by cases x <;> simp [tailTrue]
  rw [frames_of_ne_nil hne, (undelimit_dropDelimited_tailTrue x).1,
    (undelimit_dropDelimited_tailTrue x).2, frames_nil]

private theorem tailTrue_eq_dropLast_append (x : List Bool) :
    tailTrue x = (delimit x).dropLast ++ [true] ∧ tailTrue x ≠ delimit x := by
  induction x with
  | nil => simp [tailTrue, delimit]
  | cons b xs ih =>
    have hne : delimit xs ≠ [] := by rw [← List.length_pos_iff_ne_nil]; enc_len
    rw [tailTrue, delimit_cons, List.dropLast_cons_of_ne_nil (by simp),
      List.dropLast_cons_of_ne_nil hne, List.cons_append, List.cons_append]
    exact ⟨by simp [ih.1], fun h => ih.2 (by simpa [List.cons.injEq] using h)⟩

private theorem frames_dropLast_append_true_of_ne_nil {l : List (List Bool)} (hl : l ≠ []) :
    frames ((encList encBits l).dropLast ++ [true]) = l ∧
      (encList encBits l).dropLast ++ [true] ≠ encList encBits l := by
  obtain ⟨w, x, rfl⟩ : ∃ w x, l = w ++ [x] :=
    ⟨l.dropLast, l.getLast hl, (List.dropLast_append_getLast hl).symm⟩
  have henc : encList encBits (w ++ [x]) = encList encBits w ++ delimit x := by
    rw [encList_append, encList_cons, encList_nil, encBits_apply, List.append_nil]
  have hne : delimit x ≠ [] := by rw [← List.length_pos_iff_ne_nil]; enc_len
  rw [henc, List.dropLast_append_of_ne_nil hne, List.append_assoc,
    ← (tailTrue_eq_dropLast_append x).1, Turing.MultiTapeTM.frames_encList_append,
    frames_tailTrue, coe_encBits, List.map_id]
  exact ⟨rfl, fun h => (tailTrue_eq_dropLast_append x).2 (List.append_cancel_left h)⟩

/-- 1-query signature-malleability forger against `lamportScheme` in `oneTimeSufCmaExperiment`:
queries `0^n` (taking up to `n * (2 * n + 1)` bits) and outputs
`(0^n, sig.take (sig.length - 1) ++ [true])`. -/
@[expose] def lamportMalleableForger : Forger :=
  fun n _ => do
    let msg := List.replicate n false
    let sig ← List.take (n * (2 * n + 1)) <$> ProbOracleComp.query ((), msg)
    return (msg, sig.take (sig.length - 1) ++ [true])

/-- `lamportMalleableForger` issues at most `1` external signing query at every `(n, pk)`. -/
theorem withinAllQueries_lamportMalleableForger (n : ℕ) :
    Game.WithinAllQueries n 1 lamportMalleableForger :=
  fun _ =>
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query ((), List.replicate n false))).bind fun _ => .pure _ 0

/-- `lamportMalleableForger` is uniformly strict oracle PPT. -/
theorem isOraclePPT_lamportMalleableForger :
    IsOraclePPT (encProd encBits encBits) lamportMalleableForger := by
  have _ := IsOraclePPTOn.query_take () (input := encProd encUnary encBits)
    (limit := fun p : ℕ × List Bool => p.1 * (2 * p.1 + 1))
    (request := fun p : ℕ × List Bool => List.replicate p.1 false) (by fun_prop) (by fun_prop)
  realize_ppt [lamportMalleableForger]

/-- **Concrete `1`-query SUF-CMA failure of `lamportScheme` (`1 ≤ n`)**: for every `f` (`hf`) and
every `1 ≤ n`, `lamportMalleableForger` wins
`((lamportScheme f hf).toScheme n).oneTimeSufCmaExperiment` with exact distribution `PMF.pure true`
(probability `1`) by replacing the trailing delimiter bit of `encList encBits sigWords` with `true`,
exploiting `frames`'s non-canonical trailing-bit decoding. -/
theorem eval_oneTimeSufCmaExperiment_lamportMalleableForger_eq_pure_true {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval (((lamportScheme f hf).toScheme n).oneTimeSufCmaExperiment
      (lamportMalleableForger.toNBit n)) = PMF.pure true := by
  rw [Signature.Scheme.oneTimeSufCmaExperiment, eval_forgeExperiment_eq,
    show ((lamportScheme f hf).toScheme n).keyGen = lamportKeyGen f n from rfl, lamportKeyGen]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun skWords hsk => ?_
  obtain ⟨hskLen, hskElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hsk
  have hlen : (List.replicate n false).length = n := List.length_replicate
  let msgN : {m : List Bool // m.length = n} := ⟨List.replicate n false, hlen⟩
  set sigWords := (List.range n).map fun i =>
    skWords.getD (2 * i + ((List.replicate n false).getD i false).toNat) []
  have htake : List.take (n * (2 * n + 1)) (encList encBits sigWords) = encList encBits sigWords :=
    List.take_of_length_le
      (lamportSign_sigWords_length_le (List.replicate n false) hskLen hskElem)
  have hsign : ((lamportScheme f hf).toScheme n).sign (encList encBits skWords)
      msgN = pure (encList encBits sigWords) := by
    simp [msgN, lamportScheme, lamportSign, frames_encList, coe_encBits,
      List.map_id, hskLen, sigWords]
  have hne : sigWords ≠ [] := by rw [← List.length_pos_iff_ne_nil]; simp [sigWords]; omega
  obtain ⟨hframes, hsigNe⟩ := frames_dropLast_append_true_of_ne_nil hne
  have hver : lamportVerify f (encList encBits (skWords.map f)) (List.replicate n false)
      ((encList encBits sigWords).dropLast ++ [true]) = true := by
    have hkey : (encList encBits (skWords.map f), encList encBits skWords) ∈
        (ProbComp.eval (lamportKeyGen f n)).support := by
      simp only [lamportKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff]
      exact ⟨skWords, hsk, rfl⟩
    have hsigMem : encList encBits sigWords ∈ (ProbComp.eval
        (lamportSign (encList encBits skWords) (List.replicate n false))).support := by
      simp [lamportSign, frames_encList, coe_encBits, List.map_id, hskLen, hlen, sigWords]
    simpa [lamportVerify, hframes, frames_encList] using
      lamportVerify_lamportSign f n _ hkey (List.replicate n false) hlen
        (encList encBits sigWords) hsigMem
  simp only [lamportMalleableForger, Forger.toNBit, ProbOracleComp.query, interp_norm,
    dite_eq_left_of_eq_true (eq_true hlen)]
  rw [show (OracleComp.query (Sum.inr msgN) :
      ProbOracleComp (fun _ : {m : List Bool // m.length = n} => List Bool) (List Bool)) =
      ProbOracleComp.query msgN from rfl]
  simp only [ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    dite_eq_left_of_eq_true (eq_true hlen), ProbOracleComp.logOracle_run, Signer.oneTime_nil,
    Signer.ofSign_apply, hsign, StateT.run_bind, StateT.run_map, StateT.run_pure,
    SignatureScheme.toScheme_verify, show (lamportScheme f hf).verify = lamportVerify f from rfl,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm, htake,
    ← List.dropLast_eq_take, freshPair, msgN, hver, hsigNe, List.nil_append, List.mem_singleton,
    Prod.mk.injEq, and_false, not_false_eq_true, decide_true, Bool.true_and]

end Cslib.Crypto
