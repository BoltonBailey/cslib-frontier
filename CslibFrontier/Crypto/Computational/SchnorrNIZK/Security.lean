/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrNIZK.ForkPass
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Certified Schnorr Fiat–Shamir NIZK extractors under discrete log

This module gives explicit uniform strict-PPT discrete-logarithm extractors, exact `PMF`
identifications, concrete single-parameter bounds, and asymptotic security steps under
`F.DiscreteLog` for the two adaptive Fiat–Shamir NIZK forking reductions in
`CslibFrontier.Crypto.Protocols.SigmaProtocol` (plain random-oracle proof-of-knowledge extraction
`fiatShamirNIZKExtract` is certified in `CslibFrontier.Crypto.Computational.SchnorrNIZK.PoK`):

1. **Statement-independent coins (`fiatShamirNIZKSimExtractWith`, `decodeOuter = true`)**:
   presamples `2B` statement-independent `(challenge, exponent)` coin pairs and runs
   `schnorrNIZKForkPass` twice with spliced answers.
   * *Witness-free adaptive simulation-extractability (`checkWitness = false`)*:
     `schnorrNIZKSimExtExtractor` certifies `fiatShamirNIZKSimExtractWith` at
     `valid := fun _ _ => true` against the witness-free programmable-ROM simulator oracle
     (`schnorrNIZKSimHandler`), yielding `DiscreteLog.negligible_schnorrNativeNIZKSimExtGameOn`.
   * *Witness-gated real-prove extraction (`checkWitness = true`)*:
     `schnorrNIZKSimExtractor` certifies `fiatShamirNIZKSimExtractWith` at
     `valid := fun x y => decide (x • g = y)` against the witness-gated non-programmable-RO handler
     (`schnorrNIZKRealHandler`), yielding `DiscreteLog.negligible_schnorrNativeNIZKRealExtGameOn`.
     Because `schnorrNIZKRealHandler` requires the adversary to supply a witness on every prove
     query (and discards `sk`), this is witness-gated real-prove extraction rather than
     witness-free simulation-extractability.

2. **Lazy two-pass `PMF.pi` simulation (`fiatShamirNIZKSimExtract`, `decodeOuter = false`)**:
   presamples two independent banks of `2B` `(challenge, exponent)` coin pairs, runs Pass 1 on the
   first bank while recording the per-call prove-statement log `first.queried`, and runs Pass 2
   reusing the first bank on matching statements and the second bank on fresh statements. Exact lazy
   `PMF.pi` equivalence equates its law with `fiatShamirNIZKSimExtract` (which uses
   `SimCoinSource.ofFintype` / `PMF.pi`) with zero approximation error, yielding:
   * `schnorrNIZKSimExtPiExtractor` and `DiscreteLog.negligible_schnorrNativeNIZKSimExtGame`
     for witness-free adaptive simulation-extractability (`checkWitness = false`);
   * `schnorrNIZKSimPiExtractor` and `DiscreteLog.negligible_schnorrNativeNIZKRealExtGame`
     for witness-gated real-prove extraction (`checkWitness = true`).

All four native games use the canonical-point random oracle (`schnorrNIZKHashHandler` returns `[]`
without modifying the cache on non-canonical hash words); the `*Game` variants fix the forged target
statement to the challenge public key `pk`, while the `*GameOn` variants guard a free output
statement by `yW == pk`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSampledSimulate`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSampledSimCoinSource`: strict-PPT sampled
  simulator law and statement-independent `SimCoinSource` for `schnorrOptSigma`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimPiExtractor`: explicit uniform
  strict-PPT two-pass discrete-logarithm extractors realizing `fiatShamirNIZKSimExtractWith` and
  `fiatShamirNIZKSimExtract` in witness-gated real-prove mode (`checkWitness = true`).
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimExtExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimExtPiExtractor`: explicit uniform
  strict-PPT two-pass discrete-logarithm extractors realizing `fiatShamirNIZKSimExtractWith` and
  `fiatShamirNIZKSimExtract` in witness-free adaptive simulation-extractability mode
  (`checkWitness = false`, `valid := fun _ _ => true`).

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKSimExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKSimPiExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKSimExtExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKSimExtPiExtractor`: uniform
  strict-PPT certificates for all four two-pass extractors.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKSimExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKSimPiExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKSimExtExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKSimExtPiExtractor`: exact
  `discreteLogGame` identifications with the `oneWayGame`s of `fiatShamirNIZKSimExtractWith` and
  `fiatShamirNIZKSimExtract`.
* `DecodablePrimeOrderGroupFamily.succProbability_schnorrNativeNIZKRealExtGameOn_bound`,
  `DecodablePrimeOrderGroupFamily.succProbability_schnorrNativeNIZKRealExtGame_bound`:
  single-parameter concrete witness-gated real-prove extraction bounds.
* `DecodablePrimeOrderGroupFamily.succProbability_schnorrNativeNIZKSimExtGameOn_bound`,
  `DecodablePrimeOrderGroupFamily.succProbability_schnorrNativeNIZKSimExtGame_bound`:
  single-parameter concrete witness-free adaptive simulation-extractability bounds.
* `DiscreteLog.negligible_schnorrNativeNIZKRealExtGameOn`,
  `DiscreteLog.negligible_schnorrNativeNIZKRealExtGame`:
  asymptotic witness-gated real-prove extraction steps under `F.DiscreteLog` for deterministic group
  families of polynomial description length.
* `DiscreteLog.negligible_schnorrNativeNIZKSimExtGameOn`,
  `DiscreteLog.negligible_schnorrNativeNIZKSimExtGame`:
  asymptotic witness-free adaptive simulation-extractability steps under `F.DiscreteLog` for
  deterministic group families of polynomial description length.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 20.3.3–20.3.5 (Theorems 20.2 and 20.3).
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM Protocols Protocols.SigmaProtocol
  Protocols.ROMSignature PrimeOrderGroupFamily
open scoped BigOperators ENNReal NNReal

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Sampled simulator, `SimCoinSource`, and native coin sampler -/

/-- The strict-PPT sampled simulator law for `schnorrOptSigma` at security parameter `n`. -/
@[expose] noncomputable def schnorrOptSampledSimulate (n : ℕ) (d : F.Desc) {m : ℕ}
    (u : F.Carrier d) (c : BitString m) : PMF (Option (F.Carrier d) × ZMod (F.order d)) :=
  ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun z =>
    (some (z • F.generator d - (ofBits (List.ofFn c) : ZMod (F.order d)) • u), z)

/-- Statement-independent evaluation of a sampled `(challenge, exponent)` coin at statement `u`. -/
private def schnorrOptCoinEval (d : F.Desc) {m : ℕ} (coin : BitString m × ℕ) (u : F.Carrier d) :
    Option (F.Carrier d) × BitString m × ZMod (F.order d) :=
  let z : ZMod (F.order d) := coin.2
  (some (z • F.generator d - (ofBits (List.ofFn coin.1) : ZMod (F.order d)) • u), coin.1, z)

/-- Statement-independent `SimCoinSource` for `schnorrOptSampledSimulate`: a single pair
`(c, e)` drawn from `(BitString m, F.sampleExp n d)` determines the simulated conversation at every
statement `u`. -/
@[expose] noncomputable def schnorrOptSampledSimCoinSource (n : ℕ) (d : F.Desc) (m : ℕ) :
    SimCoinSource (F.Carrier d) (Option (F.Carrier d)) (BitString m) (ZMod (F.order d))
      (F.schnorrOptSampledSimulate n d) where
  Coins := BitString m × ℕ
  coins := (PMF.uniformOfFintype (BitString m)).bind fun c =>
    (ProbComp.eval (F.sampleExp n d)).map (c, ·)
  eval coin u :=
    let z : ZMod (F.order d) := coin.2
    (some (z • F.generator d - (ofBits (List.ofFn coin.1) : ZMod (F.order d)) • u), coin.1, z)
  map_eval u := by
    simp only [simulateConversation, schnorrOptSampledSimulate, pmf_norm]
    rfl

/-- Strict-PPT sampler for one `NIZKSimCoin`: uniform `m`-bit challenge and `F.sampleExp n d`. -/
private noncomputable def sampleNIZKSimCoin (n : ℕ) (d : F.Desc) (m : ℕ) :
    ProbComp NIZKSimCoin := do
  let c ← BitString.sampleList m
  let e ← F.sampleExp n d
  return ⟨c, e⟩

private theorem isPPTOn_sampleNIZKSimCoin :
    IsPPTOn (encProd encUnary (encProd F.encDesc encUnary)) encNIZKSimCoin
      (fun (n, d, m) => F.sampleNIZKSimCoin n d m) := by
  have hexp : IsPPTOn (encProd encUnary F.encDesc) encNat (fun (n, d) => F.sampleExp n d) :=
    F.isPPTOn_sampleExp (by fun_prop) (by fun_prop)
  unfold sampleNIZKSimCoin
  realize_ppt

private theorem eval_sampleNIZKSimCoin (n : ℕ) (d : F.Desc) (m : ℕ) :
    ProbComp.eval (F.sampleNIZKSimCoin n d m) =
      (F.schnorrOptSampledSimCoinSource n d m).coins.map fun coin =>
        ⟨List.ofFn coin.1, coin.2⟩ := by
  simp only [sampleNIZKSimCoin, schnorrOptSampledSimCoinSource, BitString.eval_sampleList,
    BitString.uniformList, pmf_norm]
  rfl

private theorem eval_replicate_sampleNIZKSimCoin (n : ℕ) (d : F.Desc) (m k : ℕ) :
    ProbComp.eval (OracleComp.replicate k (F.sampleNIZKSimCoin n d m)) =
      (PMF.iid (F.schnorrOptSampledSimCoinSource n d m).coins k).map fun coins =>
        (List.ofFn coins).map fun coin => ⟨List.ofFn coin.1, coin.2⟩ := by
  rw [ProbComp.eval_replicate_iid, eval_sampleNIZKSimCoin, PMF.iid_map, PMF.map_comp]
  congr 1 with coins : 1
  simp [List.map_ofFn, Function.comp_def]

/-- `schnorrOptSampledSimulate` conversations are within `2⁻ⁿ` of exact `schnorrOptSimulate`
conversations. -/
private theorem closeTo_simulateConversation_schnorrOptSampledSimulate (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d) :
    CloseTo (simulateConversation (F.schnorrOptSimulate d hm) u)
      (simulateConversation (F.schnorrOptSampledSimulate n d (m := m)) u) (1 / 2 ^ n : ℝ≥0) := by
  unfold simulateConversation
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right _ fun c _ => CloseTo.bind_left ?_ _
  have h := (F.closeTo_uniform_sampleExp n d).map fun z : ZMod (F.order d) =>
    (some (z • F.generator d - (ofBits (List.ofFn c) : ZMod (F.order d)) • u), z)
  simp only [schnorrOptSimulate, schnorrOptSampledSimulate, challengeEmbedding, PMF.map_comp,
    Function.comp_def] at h ⊢
  exact h

/-! ### Explicit uniform strict-PPT two-pass extractors -/

/-- Shared two-pass extractor core realizing `fiatShamirNIZKSimExtractWith` (statement-independent
`(c, e)` coins, `decodeOuter = true`) for witness-gated (`checkWitness = true`) or witness-free
(`checkWitness = false`) prove channels. -/
private noncomputable def schnorrNIZKExtractorCore {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (checkWitness : Bool) (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let coins ← OracleComp.replicate (budget + budget) (F.sampleNIZKSimCoin n d (width n))
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← F.schnorrNIZKForkPass machine c e keyC keyD true checkWitness
    ⟨n, d, pk, tape, ⟨coins, coins, [], answers⟩⟩
  let spliced := answers.take (first.index - 1) ++ answers'.drop (first.index - 1)
  let second ← F.schnorrNIZKForkPass machine c e keyC keyD true checkWitness
    ⟨n, d, pk, tape, ⟨coins, coins, [], spliced⟩⟩
  return F.schnorrForkOutput d answers answers'
    (first.index, first.challenge, first.response)
    (second.index, second.challenge, second.response)

/-- Shared two-pass extractor core realizing `fiatShamirNIZKSimExtract` (lazy two-pass `PMF.pi`
simulation, `decodeOuter = false`) for witness-gated (`checkWitness = true`) or witness-free
(`checkWitness = false`) prove channels. -/
private noncomputable def schnorrNIZKPiExtractorCore {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (checkWitness : Bool) (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let coins₁ ← OracleComp.replicate (budget + budget) (F.sampleNIZKSimCoin n d (width n))
  let coins₂ ← OracleComp.replicate (budget + budget) (F.sampleNIZKSimCoin n d (width n))
  let first ← F.schnorrNIZKForkPass machine c e keyC keyD false checkWitness
    ⟨n, d, pk, tape, ⟨coins₁, coins₁, [], answers⟩⟩
  let spliced := answers.take (first.index - 1) ++ answers'.drop (first.index - 1)
  let second ← F.schnorrNIZKForkPass machine c e keyC keyD false checkWitness
    ⟨n, d, pk, tape, ⟨coins₁, coins₂, first.queried, spliced⟩⟩
  return F.schnorrForkOutput d answers answers'
    (first.index, first.challenge, first.response)
    (second.index, second.challenge, second.response)

/-- Native two-pass discrete-logarithm extractor realizing `fiatShamirNIZKSimExtractWith` in
witness-gated real-prove mode (`checkWitness = true`, `decodeOuter = true`, targeting
`schnorrNativeNIZKRealExtGameOn`). -/
noncomputable def schnorrNIZKSimExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.schnorrNIZKExtractorCore machine c e keyC keyD true width n input

/-- Native two-pass discrete-logarithm extractor realizing `fiatShamirNIZKSimExtract` (lazy two-pass
`PMF.pi` simulation) in witness-gated real-prove mode (`checkWitness = true`, `decodeOuter = false`,
targeting `schnorrNativeNIZKRealExtGame`). -/
noncomputable def schnorrNIZKSimPiExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.schnorrNIZKPiExtractorCore machine c e keyC keyD true width n input

/-- Native two-pass discrete-logarithm extractor realizing `fiatShamirNIZKSimExtractWith` in
witness-free adaptive simulation-extractability mode (`checkWitness = false`, `decodeOuter = true`,
targeting `schnorrNativeNIZKSimExtGameOn`). -/
noncomputable def schnorrNIZKSimExtExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.schnorrNIZKExtractorCore machine c e keyC keyD false width n input

/-- Native two-pass discrete-logarithm extractor realizing `fiatShamirNIZKSimExtract` (lazy two-pass
`PMF.pi` simulation) in witness-free adaptive simulation-extractability mode
(`checkWitness = false`, `decodeOuter = false`, targeting `schnorrNativeNIZKSimExtGame`). -/
noncomputable def schnorrNIZKSimExtPiExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.schnorrNIZKPiExtractorCore machine c e keyC keyD false width n input

private theorem computableInPolyTime_nizkForkOutput :
    ComputableInPolyTime
      (fun (d, answers, answers', first, second) =>
        F.schnorrForkOutput d answers answers'
          (first.index, first.challenge, first.response)
          (second.index, second.challenge, second.response))
      (encProd F.encDesc (encProd (encList encBits) (encProd (encList encBits)
        (encProd encNIZKForkResult encNIZKForkResult))))
      encBits := by
  have hout := F.computableInPolyTime_schnorrForkOutput
  change ComputableInPolyTime
    ((fun (d, answers, answers', first, second) =>
        F.schnorrForkOutput d answers answers' first second) ∘
      fun (d, answers, answers', first, second) =>
        (d, answers, answers', (first.index, first.challenge, first.response),
          (second.index, second.challenge, second.response)))
    (encProd F.encDesc (encProd (encList encBits) (encProd (encList encBits)
      (encProd encNIZKForkResult encNIZKForkResult))))
    encBits
  exact hout.comp (by fun_prop)

private theorem isPPTOn_schnorrNIZKExtractorCore {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (checkWitness : Bool) {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) =>
        F.schnorrNIZKExtractorCore machine c e keyC keyD checkWitness width n (d, pk)) := by
  have hcoin := isPPTOn_sampleNIZKSimCoin F
  have hpass := F.isPPTOn_schnorrNIZKForkPass machine c e keyC keyD true checkWitness
  have hout := computableInPolyTime_nizkForkOutput F
  unfold schnorrNIZKExtractorCore
  realize_ppt

private theorem isPPTOn_schnorrNIZKPiExtractorCore {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (checkWitness : Bool) {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) =>
        F.schnorrNIZKPiExtractorCore machine c e keyC keyD checkWitness width n (d, pk)) := by
  have hcoin := isPPTOn_sampleNIZKSimCoin F
  have hpass := F.isPPTOn_schnorrNIZKForkPass machine c e keyC keyD false checkWitness
  have hout := computableInPolyTime_nizkForkOutput F
  unfold schnorrNIZKPiExtractorCore
  realize_ppt

/-- `schnorrNIZKSimExtractor` is uniform strict PPT whenever `width` is computable in polynomial
time. -/
theorem isPPTOn_schnorrNIZKSimExtractor {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) => F.schnorrNIZKSimExtractor machine c e keyC keyD width n (d, pk)) :=
  F.isPPTOn_schnorrNIZKExtractorCore machine c e keyC keyD true hwidth

/-- `schnorrNIZKSimPiExtractor` is uniform strict PPT whenever `width` is computable in polynomial
time. -/
theorem isPPTOn_schnorrNIZKSimPiExtractor {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) => F.schnorrNIZKSimPiExtractor machine c e keyC keyD width n (d, pk)) :=
  F.isPPTOn_schnorrNIZKPiExtractorCore machine c e keyC keyD true hwidth

/-- `schnorrNIZKSimExtExtractor` is uniform strict PPT whenever `width` is computable in polynomial
time. -/
theorem isPPTOn_schnorrNIZKSimExtExtractor {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) => F.schnorrNIZKSimExtExtractor machine c e keyC keyD width n (d, pk)) :=
  F.isPPTOn_schnorrNIZKExtractorCore machine c e keyC keyD false hwidth

/-- `schnorrNIZKSimExtPiExtractor` is uniform strict PPT whenever `width` is computable in
polynomial time. -/
theorem isPPTOn_schnorrNIZKSimExtPiExtractor {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) => F.schnorrNIZKSimExtPiExtractor machine c e keyC keyD width n (d, pk)) :=
  F.isPPTOn_schnorrNIZKPiExtractorCore machine c e keyC keyD false hwidth

/-! ### Algebraic two-pass fork identification -/

section Laws

variable {F}

private theorem nizkForkingAlgorithm_challenge {m q : ℕ} {Req Reply S α : Type}
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (sig : ForkingReduction.Signer Req Reply (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) S)
    (admissible : F.Carrier d → Bool)
    (hrej : ForkingReduction.RejectsProgrammed sig
      (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible))
    (prog : α → OracleComp (ForgerSpec Req (F.Carrier d × Option (F.Carrier d)) Reply
      (BitString m)) (F.Carrier d × Option (F.Carrier d) × ZMod (F.order d)))
    (samples : α → List S) (s : α) (answers : Fin q → BitString m) (default : BitString m)
    {j : Fin q} {pos : Option ℕ}
    {out : ForkingReduction.Outcome (F.Carrier d) (Option (F.Carrier d)) (BitString m)
      (ZMod (F.order d))}
    {qs : List (F.Carrier d × Option (F.Carrier d))}
    (hfa : OracleComp.forkingAlgorithm default q (fun a =>
      ForkingReduction.program sig (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible)
        (prog a) (samples a)) s answers = (some j, (pos, out), qs)) :
    out.challenge = answers j := by
  simp only [OracleComp.forkingAlgorithm] at hfa
  generalize hrun : OracleComp.runWithAnswers default
    (ForkingReduction.program sig (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible)
      (prog s) (samples s)) (List.ofFn answers) = run at hfa
  obtain ⟨⟨position, outcome⟩, queries⟩ := run
  simp only [Prod.mk.injEq] at hfa
  obtain ⟨hj, ⟨rfl, rfl⟩, rfl⟩ := hfa
  obtain ⟨hposition, -⟩ := OracleComp.validIndex_eq_some hj
  have h := (ForkingReduction.runWithAnswers_program default sig
    (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible) hrej (prog s) (samples s)
    (List.ofFn answers) hrun).2 j hposition
  rw [← h.2.1, List.getD_ofFn]

/-- Purely algebraic two-pass extraction identity shared by both native simulation extractors. -/
private def forkScalar (d : F.Desc) {m q : ℕ} (hm : 2 ^ m ≤ F.order d)
    (answers answers' : Fin (q + 1) → BitString m)
    (run₁ run₂ : Option (Fin (q + 1)) ×
      ((Option ℕ × ForkingReduction.Outcome (F.Carrier d) (Option (F.Carrier d)) (BitString m)
        (ZMod (F.order d))) × List (F.Carrier d × Option (F.Carrier d)))) : ZMod (F.order d) :=
  let (idx₁, (_, out₁), _) := run₁
  let (idx₂, (_, out₂), _) := run₂
  match idx₁ with
  | none => 0
  | some j =>
    if idx₂ = some j ∧ answers j ≠ answers' j then
      F.schnorrOptExtract d hm out₁.message out₁.commitment out₁.challenge out₁.response
        out₂.challenge out₂.response
    else 0

/-- Shared two-pass evaluation bridge: given exact pass-1 and pass-2 agreement with
`OracleComp.forkingAlgorithm`, splicing at the first pass's returned index and reading
`schnorrForkOutput` as a scalar yields `PMF.pure (forkScalar ...)`. -/
private theorem eval_schnorrNIZKTwoPass {m q : ℕ} {Req Reply S α : Type}
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (sig : ForkingReduction.Signer Req Reply (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) S)
    (admissible : F.Carrier d → Bool)
    (hrej : ForkingReduction.RejectsProgrammed sig
      (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible))
    (prog : α → OracleComp (ForgerSpec Req (F.Carrier d × Option (F.Carrier d)) Reply (BitString m))
      (F.Carrier d × Option (F.Carrier d) × ZMod (F.order d)))
    (samples : α → List S) (s₁ s₂ : α) (answers answers' : Fin (q + 1) → BitString m)
    (dflt : BitString m) (pass₁ : ProbComp NIZKForkResult)
    (pass₂ : NIZKForkResult → List (List Bool) → ProbComp NIZKForkResult)
    (res₁ res₂ : NIZKForkResult) :
    let fp := fun a => ForkingReduction.program sig
      (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible) (prog a) (samples a)
    let r₁ := OracleComp.forkingAlgorithm dflt (q + 1) fp s₁ answers
    let ans₂ := Probability.Forking.splice (r₁.1.getD 0) answers answers'
    let r₂ := OracleComp.forkingAlgorithm dflt (q + 1) fp s₂ ans₂
    match r₁, r₂ with
    | (idx₁, (_, out₁), _), (idx₂, (_, out₂), _) =>
      ProbComp.eval pass₁ = PMF.pure res₁ →
      res₁.index = forkIndexCode idx₁ →
      (∀ j, idx₁ = some j →
        res₁.challenge = List.ofFn out₁.challenge ∧
        (ofBits res₁.response : ZMod (F.order d)) = out₁.response) →
      ProbComp.eval (pass₂ res₁ ((List.ofFn ans₂).map List.ofFn)) = PMF.pure res₂ →
      res₂.index = forkIndexCode idx₂ →
      (∀ j, idx₂ = some j →
        res₂.challenge = List.ofFn out₂.challenge ∧
        (ofBits res₂.response : ZMod (F.order d)) = out₂.response) →
      ((ProbComp.eval pass₁).bind fun first =>
        (ProbComp.eval (pass₂ first
          (((List.ofFn answers).map List.ofFn).take (first.index - 1) ++
            ((List.ofFn answers').map List.ofFn).drop (first.index - 1)))).bind fun second =>
        PMF.pure (ofBits (F.schnorrForkOutput d ((List.ofFn answers).map List.ofFn)
          ((List.ofFn answers').map List.ofFn)
          (first.index, first.challenge, first.response)
          (second.index, second.challenge, second.response)) : ZMod (F.order d))) =
        PMF.pure (forkScalar d hm answers answers' r₁ r₂) := by
  intro fp r₁ ans₂ r₂
  rcases hr₁ : r₁ with ⟨idx₁, ⟨pos₁, out₁⟩, qs₁⟩
  rcases hr₂ : r₂ with ⟨idx₂, ⟨pos₂, out₂⟩, qs₂⟩
  intro hev₁ hidx₁ hch₁ hev₂ hidx₂ hch₂
  have hsplice :
      ((List.ofFn answers).map List.ofFn).take (res₁.index - 1) ++
        ((List.ofFn answers').map List.ofFn).drop (res₁.index - 1) =
      (List.ofFn ans₂).map List.ofFn := by
    have h := take_append_drop_forkRunWords r₁ answers answers'
    dsimp only [ans₂]
    rw [hidx₁]
    rw [hr₁] at h ⊢
    exact h
  rw [hev₁, PMF.pure_bind, hsplice, hev₂, PMF.pure_bind]
  congr 1
  rw [hidx₁, hidx₂, F.toPrimeOrderGroupFamily.ofBits_schnorrForkOutput_eq]
  rcases idx₁ with _ | j
  · rfl
  · simp only [forkScalar]
    split_ifs with hcond
    · obtain ⟨rfl, hne⟩ := hcond
      have hc₁ := nizkForkingAlgorithm_challenge d hm sig admissible hrej prog samples s₁ answers
        dflt hr₁
      have hc₂ := nizkForkingAlgorithm_challenge d hm sig admissible hrej prog samples s₂ ans₂
        dflt hr₂
      simp only [ans₂, hr₁, Option.getD_some, Probability.Forking.splice, lt_irrefl, ↓reduceIte]
        at hc₂
      obtain ⟨hresC₁, hresZ₁⟩ := hch₁ j rfl
      obtain ⟨hresC₂, hresZ₂⟩ := hch₂ j rfl
      have hcne : (ofBits (List.ofFn (answers j)) : ZMod (F.order d)) ≠
          ofBits (List.ofFn (answers' j)) := (F.challengeEmbedding d hm).injective.ne hne
      rw [hresC₁, hresC₂, hc₁, hc₂, extractNat_cast hcne, hresZ₁, hresZ₂]
      rfl
    · rfl

private theorem onTapes_forkScalar_cases {α : Type} {m q : ℕ} (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d) (default : BitString m)
    (prog : α → OracleComp (NIZKHashSpec (F.Carrier d) (Option (F.Carrier d)) (BitString m))
      (Option ℕ × ForkingReduction.Outcome (F.Carrier d) (Option (F.Carrier d)) (BitString m)
        (ZMod (F.order d))))
    (s : α) (answers answers' : Fin (q + 1) → BitString m) :
    (Probability.Forking.onTapes (OracleComp.forkingAlgorithm default (q + 1) prog)
        s answers answers' = none ∧
      forkScalar d hm answers answers'
        (OracleComp.forkingAlgorithm default (q + 1) prog s answers)
        (OracleComp.forkingAlgorithm default (q + 1) prog s
          (Probability.Forking.splice
            ((OracleComp.forkingAlgorithm default (q + 1) prog s answers).1.getD 0)
            answers answers')) = 0) ∨
    (∃ j out qs out' qs',
      Probability.Forking.onTapes (OracleComp.forkingAlgorithm default (q + 1) prog)
        s answers answers' = some (j, (out, qs), (out', qs')) ∧
      forkScalar d hm answers answers'
        (OracleComp.forkingAlgorithm default (q + 1) prog s answers)
        (OracleComp.forkingAlgorithm default (q + 1) prog s
          (Probability.Forking.splice
            ((OracleComp.forkingAlgorithm default (q + 1) prog s answers).1.getD 0)
            answers answers')) =
        F.schnorrOptExtract d hm out.2.message out.2.commitment out.2.challenge
          out.2.response out'.2.challenge out'.2.response) := by
  dsimp only [forkScalar, Probability.Forking.onTapes]
  rcases OracleComp.forkingAlgorithm default (q + 1) prog s answers with ⟨idx₁, out₁, qs₁⟩
  cases idx₁ with
  | none => left; exact ⟨rfl, rfl⟩
  | some j =>
    dsimp only [Option.getD_some]
    by_cases hcond : (OracleComp.forkingAlgorithm default (q + 1) prog s
        (Probability.Forking.splice j answers answers')).1 = some j ∧
        answers j ≠ answers' j
    · right
      let pair₂ := (OracleComp.forkingAlgorithm default (q + 1) prog s
        (Probability.Forking.splice j answers answers')).2
      exact ⟨j, out₁, qs₁, pair₂.1, pair₂.2, ite_eq_left hcond, ite_eq_left hcond⟩
    · left; exact ⟨ite_eq_right hcond, ite_eq_right hcond⟩

/-! ### Exact law for `schnorrNIZKSimExtractor` -/

private theorem nizkMatchCoin (d : F.Desc) {m : ℕ} (y : F.Carrier d) (c : BitString m × ℕ) :
    let coin : NIZKSimCoin := ⟨List.ofFn c.1, c.2⟩
    let (optT, ch, z) := F.schnorrOptCoinEval d c y
    ∃ t : F.Carrier d, optT = some t ∧
      F.schnorrNIZKSimCommit d (F.encode d y) coin = F.encode d t ∧
      coin.challenge = List.ofFn ch ∧
      (coin.exponent % F.order d).bits = F.encScalar d z :=
  ⟨_, rfl, F.schnorrNIZKSimCommit_encode d y _, rfl, by simp [encScalar, ZMod.val_natCast]⟩

private theorem nizkBanksMatch_same (n : ℕ) (d : F.Desc) {m Q B : ℕ}
    (coins : Fin Q → BitString m × ℕ) (answers : List (List Bool)) (hBQ : B ≤ Q) :
    F.NIZKBanksMatch d (F.schnorrOptSampledSimCoinSource n d m).eval
      ⟨(List.ofFn coins).map (fun c => ⟨List.ofFn c.1, c.2⟩),
        (List.ofFn coins).map (fun c => ⟨List.ofFn c.1, c.2⟩), [], answers⟩
      (List.ofFn coins) (F.schnorrOptSampledSimCoinSource n d m).coins.support_nonempty.some B := by
  intro i hi y
  have hiQ : i < Q := lt_of_lt_of_le hi hBQ
  simpa [nizkSelectCoin, schnorrOptSampledSimCoinSource, schnorrOptCoinEval,
    List.getD_eq_getElem?_getD, hiQ] using nizkMatchCoin d y (coins ⟨i, hiQ⟩)

/-- Exact scalar output law of `schnorrNIZKExtractorCore`: on a canonical public key `F.encode d u`,
it equals `fiatShamirNIZKSimExtractWith` with `schnorrOptSampledSimCoinSource` (reading the
witness coordinate and defaulting `none` to `0`). -/
private theorem map_eval_schnorrNIZKExtractorCore {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (checkWitness : Bool) (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (hm : 2 ^ width n ≤ F.order d)
    (u : F.Carrier d) :
    (ProbComp.eval (F.schnorrNIZKExtractorCore machine c e keyC keyD checkWitness width n
        (d, F.encode d u))).map (fun g => (ofBits g : ZMod (F.order d))) =
      (fiatShamirNIZKSimExtractWith (F.schnorrOptSigma d hm)
        (F.schnorrOptSampledSimCoinSource n d (width n)) (F.schnorrOptExtract d hm)
        (F.schnorrNIZKValid d checkWitness) (fun y => decide (y = u))
        (F.schnorrNIZKSimProver machine c e keyC keyD n d (width n) true checkWitness u)
        (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
          (fun r => (r.map Prod.snd).getD 0) := by
  simp only [schnorrNIZKExtractorCore, BitString.eval_sampleList, eval_replicate_sampleNIZKSimCoin,
    ProbComp.eval_replicate_sampleList, fiatShamirNIZKSimExtractWith, Probability.Forking.fork,
    simForkCoins, pmf_norm]
  refine congrArg _ (funext fun tape => congrArg _ (funext fun coins =>
    congrArg _ (funext fun answers => congrArg _ (funext fun answers' => ?_))))
  let B := savedCoinBudget c e keyC keyD n
  let dflt := Classical.arbitrary (BitString (width n))
  let src := F.schnorrOptSampledSimCoinSource n d (width n)
  let valid : ZMod (F.order d) → F.Carrier d → Bool := F.schnorrNIZKValid d checkWitness
  let cw := (List.ofFn coins).map fun coin => (⟨List.ofFn coin.1, coin.2⟩ : NIZKSimCoin)
  have hmatch (ans : List (List Bool)) := nizkBanksMatch_same n d coins ans (Nat.le_add_right B B)
  obtain ⟨res₁, hev₁, hidx₁, -, hch₁⟩ := F.eval_schnorrNIZKSimForkPass machine c e keyC keyD n d hm
    true checkWitness u tape src ⟨cw, cw, [], (List.ofFn answers).map List.ofFn⟩ (List.ofFn coins)
    answers dflt rfl (hmatch _)
  obtain ⟨res₂, hev₂, hidx₂, -, hch₂⟩ := F.eval_schnorrNIZKSimForkPass machine c e keyC keyD n d hm
    true checkWitness u tape src ⟨cw, cw, [], _⟩ (List.ofFn coins)
    (Probability.Forking.splice _ answers answers') dflt rfl (hmatch _)
  refine (eval_schnorrNIZKTwoPass d hm (simSigner src valid) (fun y => decide (y = u))
    (FiatShamirNIZK.rejectsProgrammed _ _ _ _ _)
    (fun s : List Bool × List src.Coins =>
      (F.schnorrNIZKSimProver machine c e keyC keyD n d (width n) true checkWitness u).prove s.1)
    Prod.snd (tape, List.ofFn coins) (tape, List.ofFn coins) answers answers' dflt _
    (fun _ spliced => F.schnorrNIZKForkPass machine c e keyC keyD true checkWitness
      ⟨n, d, F.encode d u, tape, ⟨cw, cw, [], spliced⟩⟩)
    res₁ res₂ hev₁ hidx₁ (fun j hj => ⟨(hch₁ j hj).1, (hch₁ j hj).2.1⟩)
    hev₂ hidx₂ (fun j hj => ⟨(hch₂ j hj).1, (hch₂ j hj).2.1⟩)).trans (congrArg PMF.pure ?_)
  rcases onTapes_forkScalar_cases d hm dflt
      (simForkingProg (F.schnorrOptSigma d hm) src valid (fun y => decide (y = u))
        (F.schnorrNIZKSimProver machine c e keyC keyD n d (width n) true checkWitness u))
      (tape, List.ofFn coins) answers answers' with
    ⟨hon, hfs⟩ | ⟨_, _, _, _, _, hon, hfs⟩ <;>
  · rw [hon]; exact hfs

private theorem discreteLogGame_schnorrNIZKExtractorCore {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (checkWitness : Bool) (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ)
    (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKExtractorCore machine c e keyC keyD checkWitness width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtractWith (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimCoinSource n (description n) (width n))
          (F.schnorrOptExtract (description n) hm)
          (F.schnorrNIZKValid (description n) checkWitness) (fun y => decide (y = u))
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) true
            checkWitness u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) := by
  rw [oneWayGame_schnorrKeyGen_eq]
  simp only [discreteLogGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine congrArg _ (funext fun α => ?_)
  rw [← map_eval_schnorrNIZKExtractorCore machine c e keyC keyD checkWitness width n
      (description n) hm, PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

/-- Exact `discreteLogGame` equality for `schnorrNIZKSimExtractor` (witness-gated mode): for every
machine, coin-budget parameters, width schedule with `2 ^ width n ≤ F.order (description n)`, and
deterministic description schedule `description`, the discrete-logarithm game of
`schnorrNIZKSimExtractor` equals the `oneWayGame` of `fiatShamirNIZKSimExtractWith` at
`schnorrOptSigma` with `schnorrOptSampledSimCoinSource` and witness-gated `valid` (projecting the
witness coordinate and defaulting `none` to `0`). -/
theorem discreteLogGame_schnorrNIZKSimExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ)
    (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKSimExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtractWith (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimCoinSource n (description n) (width n))
          (F.schnorrOptExtract (description n) hm)
          (fun x y => decide (x • F.generator (description n) = y)) (fun y => decide (y = u))
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) true true u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) :=
  discreteLogGame_schnorrNIZKExtractorCore machine c e keyC keyD true width description n hm

/-- Exact `discreteLogGame` equality for `schnorrNIZKSimExtExtractor` (witness-free simulation-
extractability mode): for every machine, coin-budget parameters, width schedule with
`2 ^ width n ≤ F.order (description n)`, and deterministic description schedule `description`, the
discrete-logarithm game of `schnorrNIZKSimExtExtractor` equals the `oneWayGame` of
`fiatShamirNIZKSimExtractWith` at `schnorrOptSigma` with `schnorrOptSampledSimCoinSource` and
unconditional `valid := fun _ _ => true` (projecting the witness coordinate and defaulting `none` to
`0`). -/
theorem discreteLogGame_schnorrNIZKSimExtExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ)
    (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKSimExtExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtractWith (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimCoinSource n (description n) (width n))
          (F.schnorrOptExtract (description n) hm)
          (fun _ _ => true) (fun y => decide (y = u))
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) true false u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) :=
  discreteLogGame_schnorrNIZKExtractorCore machine c e keyC keyD false width description n hm

/-! ### Exact lazy two-pass `PMF.pi` equivalence for `schnorrNIZKSimPiExtractor` -/

section LazyPi

private abbrev SimTable (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) :=
  F.Carrier d → Option (F.Carrier d) × BitString m × ZMod (F.order d)

/-- Patch `f₂` from index `used` onwards using `g₁` on statements recorded in `log`, keeping `f₂`
unchanged below `used`. -/
private def patchFrom (d : F.Desc) {m Q : ℕ} (used : ℕ) (g₁ : Fin Q → SimTable F d m)
    (log : List (Option (F.Carrier d))) (f₂ : Fin Q → SimTable F d m) :
    Fin Q → SimTable F d m :=
  fun i y =>
    if i.val < used then f₂ i y
    else match log[i.val - used]? with
      | some (some y₁) => if y = y₁ then g₁ i y₁ else f₂ i y
      | _ => f₂ i y

private theorem patchFrom_cons_update (d : F.Desc) {m Q used : ℕ} (hused : used < Q)
    (g₁ f₂ : Fin Q → SimTable F d m) (g₁_0 g₂ : SimTable F d m)
    (opt : Option (F.Carrier d)) (log : List (Option (F.Carrier d))) :
    let idx : Fin Q := ⟨used, hused⟩
    patchFrom d used (Function.update g₁ idx g₁_0) (opt :: log)
        (Function.update f₂ idx g₂) =
      patchFrom d (used + 1) g₁ log
        (Function.update f₂ idx (opt.elim g₂ fun y₁ => Function.update g₂ y₁ (g₁_0 y₁))) := by
  funext i y
  by_cases hlt : i.val < used
  · have hne : i ≠ ⟨used, hused⟩ := fun h => by subst h; exact lt_irrefl _ hlt
    simp [patchFrom, hlt, Nat.lt_succ_of_lt hlt, Function.update_of_ne hne]
  · by_cases heq : i.val = used
    · have hi : i = ⟨used, hused⟩ := Fin.ext heq; subst hi
      cases opt with
      | none => simp [patchFrom]
      | some y₁ => by_cases hy : y = y₁ <;> simp [patchFrom, hy]
    · have hgt : used < i.val := by omega
      have hne : i ≠ ⟨used, hused⟩ := fun h => heq (congrArg Fin.val h)
      have hsub : i.val - used = (i.val - (used + 1)) + 1 := by omega
      simp [patchFrom, hlt, Nat.not_lt.mpr (Nat.succ_le_of_lt hgt), hsub, Function.update_of_ne hne]

private theorem drop_ofFn_congr_ge (d : F.Desc) {m Q : ℕ} (used : ℕ)
    {f g : Fin Q → SimTable F d m} (hfg : ∀ i : Fin Q, used ≤ i.val → f i = g i) :
    (List.ofFn f).drop used = (List.ofFn g).drop used := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
  simp only [List.getElem_drop, List.getElem_ofFn]
  exact hfg ⟨used + k, by simp at hk₁; omega⟩ (Nat.le_add_right used k)

private theorem drop_update_succ (d : F.Desc) {m Q used : ℕ} (hused : used < Q)
    (f : Fin Q → SimTable F d m) (g : SimTable F d m) :
    (List.ofFn (Function.update f ⟨used, hused⟩ g)).drop (used + 1) =
      (List.ofFn f).drop (used + 1) :=
  drop_ofFn_congr_ge d (used + 1) fun i hi =>
    Function.update_of_ne (fun h => by subst h; dsimp only at hi; omega) _ _

private theorem drop_patchFrom_update (d : F.Desc) {m Q used : ℕ} (hused : used < Q)
    (g₁ : Fin Q → SimTable F d m) (log₁ : List (Option (F.Carrier d)))
    (f : Fin Q → SimTable F d m) (g : SimTable F d m) :
    (List.ofFn (patchFrom d 0 g₁ log₁ (Function.update f ⟨used, hused⟩ g))).drop
        (used + 1) =
      (List.ofFn (patchFrom d 0 g₁ log₁ f)).drop (used + 1) :=
  drop_ofFn_congr_ge d (used + 1) fun i hi => by
    have hne : i ≠ ⟨used, hused⟩ := fun h => by subst h; dsimp only at hi; omega
    funext y'; simp [patchFrom, Function.update_of_ne hne]

private noncomputable abbrev indRawLaw (n : ℕ) (d : F.Desc) (m : ℕ) :
    PMF (BitString m × ℕ) :=
  (PMF.uniformOfFintype (BitString m)).bind fun c =>
    (ProbComp.eval (F.sampleExp n d)).map (c, ·)

private noncomputable abbrev indCoinLaw (n : ℕ) (d : F.Desc) (m : ℕ) :
    PMF (SimTable F d m) :=
  (indRawLaw (F := F) n d m).map (F.schnorrOptCoinEval d)

private theorem indCoinLaw_map_eval (n : ℕ) (d : F.Desc) {m : ℕ} (y : F.Carrier d) :
    (indCoinLaw (F := F) n d m).map (fun g => g y) =
      simulateConversation (F.schnorrOptSampledSimulate n d) y := by
  have h := (F.schnorrOptSampledSimCoinSource n d m).map_eval y
  simp only [schnorrOptSampledSimCoinSource] at h
  simpa only [indCoinLaw, schnorrOptCoinEval, PMF.map_comp, Function.comp_def] using h

variable (n : ℕ) (d : F.Desc) {m Q : ℕ} [Fintype (F.Carrier d)]

private noncomputable abbrev piSimSrc (n : ℕ) (d : F.Desc) (m : ℕ) [Fintype (F.Carrier d)] :=
  SimCoinSource.ofFintype (F.schnorrOptSampledSimulate n d (m := m))

private noncomputable abbrev piCoinLaw (n : ℕ) (d : F.Desc) (m : ℕ) [Fintype (F.Carrier d)] :
    PMF (SimTable F d m) :=
  PMF.pi fun y => simulateConversation (F.schnorrOptSampledSimulate n d (m := m)) y

private noncomputable abbrev piSigner (n : ℕ) (d : F.Desc) (m : ℕ) (cw : Bool)
    [Fintype (F.Carrier d)] :
    ForkingReduction.Signer (ZMod (F.order d) × F.Carrier d)
      (Option (Option (F.Carrier d) × ZMod (F.order d)))
      (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) (SimTable F d m) :=
  FiatShamirNIZK.signer (F.schnorrNIZKValid d cw)
    (piCoinLaw (F := F) n d m).support_nonempty.some
    (fun f _ y _ => f y)

private noncomputable def piTailDist {Q : ℕ} (μ : PMF (SimTable F d m)) (used : ℕ)
    (pref : Fin Q → SimTable F d m) : PMF (Fin Q → SimTable F d m) :=
  PMF.pi fun i : Fin Q => if i.val < used then PMF.pure (pref i) else μ

private theorem piTailDist_zero (μ : PMF (SimTable F d m)) (pref : Fin Q → SimTable F d m) :
    piTailDist d μ 0 pref = PMF.iid μ Q := by
  simpa [piTailDist] using (PMF.iid_eq_pi μ Q).symm

private theorem piTailDist_split (μ : PMF (SimTable F d m)) {used : ℕ} (hused : used < Q)
    (pref : Fin Q → SimTable F d m) :
    piTailDist d μ used pref =
      μ.bind fun g => piTailDist d μ (used + 1) (Function.update pref ⟨used, hused⟩ g) := by
  set idx : Fin Q := ⟨used, hused⟩
  have hnot : ¬(idx.val < used) := Nat.lt_irrefl _
  conv_lhs => unfold piTailDist; rw [← PMF.pi_bind_update _ idx]
  simp only [piTailDist, hnot, ↓reduceIte]
  refine congrArg (PMF.bind μ) (funext fun g => congrArg PMF.pi (funext fun i => ?_))
  by_cases hi : i = idx
  · subst hi; simp [idx]
  · have hne : i.val ≠ used := fun h => hi (Fin.ext h)
    have hlt : (i.val < used + 1) ↔ (i.val < used) := by omega
    simp [Function.update_of_ne hi, hlt]

private theorem piTailDist_update_map {Q : ℕ} (p : PMF (SimTable F d m)) {used : ℕ}
    (hused : used < Q) (pref pref' : Fin Q → SimTable F d m) (g : SimTable F d m)
    (hpr : ∀ i : Fin Q, i.val < used → pref' i = pref i) :
    piTailDist d p (used + 1) (Function.update pref ⟨used, hused⟩ g) =
      (piTailDist d p (used + 1) pref').map fun h => Function.update h ⟨used, hused⟩ g := by
  set idx : Fin Q := ⟨used, hused⟩
  unfold piTailDist
  rw [← PMF.pi_update_pure (fun i : Fin Q => if i.val < used + 1 then PMF.pure (pref' i) else p)
    idx g]
  congr 1; funext i
  by_cases hi : i = idx
  · subst hi; simp [idx]
  · have hne : i.val ≠ used := fun h => hi (Fin.ext h)
    by_cases hli : i.val < used
    · have h1 : i.val < used + 1 := by omega
      simp only [Function.update_of_ne hi, h1, ↓reduceIte, hpr i hli]
    · have h1 : ¬(i.val < used + 1) := by omega
      simp only [Function.update_of_ne hi, h1, ↓reduceIte]

private theorem nizkTypedRunLog_query_bind {α : Type} {cw : Bool} (answers : List (BitString m))
    (default : BitString m) (q : Bool × List Bool)
    (cont : List Bool → OracleComp RawWordSpec α)
    (st : ForkingReduction.State (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) (SimTable F d m)) :
    F.nizkTypedRunLog d cw (piSigner n d m cw) default answers (OracleComp.query q >>= cont) st =
      let ((reply, st'), _) := OracleComp.runWithAnswers default
        ((F.nizkTypedSimRawStep d cw (piSigner n d m cw) q).run st) (answers.drop st.count)
      F.nizkQuerySlotOf d cw q ++
        F.nizkTypedRunLog d cw (piSigner n d m cw) default answers (cont reply) st' := by
  change F.nizkTypedRunLog d cw (piSigner n d m cw) default answers (.liftBind q cont) st = _
  rw [nizkTypedRunLog.eq_def]

/-- One typed step of `nizkTypedSimRawStep` on `(List.ofFn f).drop used` advances `used` by `0` or
`1`, updates `count` by `qs'.length`, and inspects `f ⟨used, _⟩` only at `y` when `q` is a valid
prove query on `y`. -/
private theorem piStep_cases (cw : Bool) (answers : List (BitString m)) (default : BitString m)
    (table : List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ))
    (log : List (F.Carrier d × Option (F.Carrier d))) (count used : ℕ) (hused : used < Q)
    (q : Bool × List Bool) :
    (∃ reply table' log' count' qs',
      count' = count + qs'.length ∧
      F.nizkQuerySlotOf d cw q = [] ∧
      (∀ g : Fin Q → SimTable F d m,
        OracleComp.runWithAnswers default
          ((F.nizkTypedSimRawStep d cw (piSigner n d m cw) q).run
            ⟨table, log, count, (List.ofFn g).drop used⟩)
          (answers.drop count) =
          ((reply, ⟨table', log', count', (List.ofFn g).drop used⟩), qs'))) ∨
    (∃ reply table' log' count' qs',
      count' = count + qs'.length ∧
      F.nizkQuerySlotOf d cw q = [none] ∧
      (∀ g : Fin Q → SimTable F d m,
        OracleComp.runWithAnswers default
          ((F.nizkTypedSimRawStep d cw (piSigner n d m cw) q).run
            ⟨table, log, count, (List.ofFn g).drop used⟩)
          (answers.drop count) =
          ((reply, ⟨table', log', count', (List.ofFn g).drop (used + 1)⟩), qs'))) ∨
    (∃ y : F.Carrier d,
      F.nizkQuerySlotOf d cw q = [some y] ∧
      ∀ g : Fin Q → SimTable F d m,
        let (t?, c, z) := g ⟨used, hused⟩ y
        OracleComp.runWithAnswers default
          ((F.nizkTypedSimRawStep d cw (piSigner n d m cw) q).run
            ⟨table, log, count, (List.ofFn g).drop used⟩)
          (answers.drop count) =
          ((F.nizkProveOut d (t?, c, z), ⟨((y, t?), c, none) :: table, (y, t?) :: log, count,
            (List.ofFn g).drop (used + 1)⟩), [])) := by
  rcases F.runWithAnswers_nizkTypedSimRawStep_cases d cw (fun f y => f y)
      (piCoinLaw (F := F) n d m).support_nonempty.some answers default table log count q with
    ⟨hslot, hrun⟩ | ⟨hslot, ⟨_, y, t, -, -, hlook⟩ | ⟨_, _, -, -, -, hrun⟩⟩ |
      ⟨_, y, -, -, -, hslot, hrun⟩
  · exact Or.inl ⟨[], table, log, count, [], rfl, hslot, fun g => hrun _⟩
  · cases hlk : @List.lookup _ _ instBEqOfDecidableEq (y, some t) table with
    | some e =>
      rw [hlk] at hlook
      exact Or.inr (Or.inl ⟨List.ofFn e.1, table, log, count, [], rfl, hslot,
        fun g => by simpa [List.tail_drop] using hlook ((List.ofFn g).drop used)⟩)
    | none =>
      rw [hlk] at hlook
      exact Or.inr (Or.inl ⟨List.ofFn ((answers.drop count).headD default),
        ((y, some t), (answers.drop count).headD default, some count) :: table, log, count + 1,
        [(y, some t)], rfl, hslot,
        fun g => by simpa [List.tail_drop] using hlook ((List.ofFn g).drop used)⟩)
  · exact Or.inr (Or.inl ⟨[], table, log, count, [], rfl, hslot,
      fun g => by simpa [List.tail_drop] using hrun ((List.ofFn g).drop used)⟩)
  · refine Or.inr (Or.inr ⟨y, hslot, fun g => ?_⟩)
    have hhead : ((List.ofFn g).drop used).headD
        (piCoinLaw (F := F) n d m).support_nonempty.some = g ⟨used, hused⟩ := by
      simp [List.headD_eq_head?_getD, List.head?_drop, hused]
    have h := hrun ((List.ofFn g).drop used)
    rw [hhead, List.tail_drop] at h
    exact h

private noncomputable def rawPassProj {α : Type} (cw : Bool) (answers : List (BitString m))
    (default : BitString m) (prog : OracleComp RawWordSpec α)
    (table : List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ))
    (log : List (F.Carrier d × Option (F.Carrier d))) (count used : ℕ)
    (f : Fin Q → SimTable F d m) :=
  let ((out, st), qs) := OracleComp.runWithAnswers default
    ((OracleComp.interpret (F.nizkTypedSimRawStep d cw (piSigner n d m cw)) prog).run
      ⟨table, log, count, (List.ofFn f).drop used⟩) (answers.drop count)
  ((out, st.table, st.log, st.count), qs)

private theorem rawPassProj_query_bind {α : Type} (cw : Bool) (answers : List (BitString m))
    (default : BitString m) (q : Bool × List Bool) (cont : List Bool → OracleComp RawWordSpec α)
    (table table' : List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ))
    (log log' : List (F.Carrier d × Option (F.Carrier d)))
    (count count' used used' : ℕ) (reply : List Bool)
    (qs' : List (F.Carrier d × Option (F.Carrier d))) (f : Fin Q → SimTable F d m)
    (hcnt : count' = count + qs'.length)
    (hstep : OracleComp.runWithAnswers default
      ((F.nizkTypedSimRawStep d cw (piSigner n d m cw) q).run
        ⟨table, log, count, (List.ofFn f).drop used⟩) (answers.drop count) =
      ((reply, ⟨table', log', count', (List.ofFn f).drop used'⟩), qs')) :
    rawPassProj n d cw answers default (OracleComp.query q >>= cont) table log count used f =
      let (x, qs) := rawPassProj n d cw answers default (cont reply) table' log' count' used' f
      (x, qs' ++ qs) := by
  simp only [rawPassProj, interp_norm, OracleComp.runWithAnswers_bind, hstep, List.drop_drop,
    ← hcnt]

/-- **Pass 1 lazy `PMF.pi` equivalence**: running `prog` on `f ← PMF.iid (PMF.pi μ) Q` and keeping
`(run₁, f)` has the exact same law as sampling statement-independent `g₁ ← PMF.iid (ν.map ev) Q`
for Pass 1, recording `log₁ := nizkTypedRunLog ...`, sampling fresh `f₂ ← PMF.iid (PMF.pi μ) Q`,
and patching `f₂` with `g₁` on `log₁`. -/
private theorem pi_lazy_pass1 {α : Type} (cw : Bool) (answers : List (BitString m))
    (default : BitString m) {prog : OracleComp RawWordSpec α} {k : ℕ} (hk : IsQueryBounded prog k)
    (table : List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ))
    (log : List (F.Carrier d × Option (F.Carrier d))) (count used : ℕ) (hused : used + k ≤ Q)
    (pref : Fin Q → SimTable F d m) :
    (piTailDist d (piCoinLaw (F := F) n d m) used pref).map
      (fun f => (rawPassProj n d cw answers default prog table log count used f, f)) =
    (piTailDist d (indCoinLaw (F := F) n d m) used pref).bind fun g₁ =>
      let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) default answers prog
        ⟨table, log, count, (List.ofFn g₁).drop used⟩
      (piTailDist d (piCoinLaw (F := F) n d m) used pref).map fun f₂ =>
        (rawPassProj n d cw answers default prog table log count used g₁,
          patchFrom d used g₁ log₁ f₂) := by
  let μ := piCoinLaw (F := F) n d m
  let ν := indCoinLaw (F := F) n d m
  induction hk generalizing table log count used pref with
  | pure a n₀ =>
    have hpatch (g₁ f₂ : Fin Q → SimTable F d m) : patchFrom d used g₁ [] f₂ = f₂ := by
      funext i y
      by_cases hlt : i.val < used <;> simp [patchFrom, hlt]
    simp only [rawPassProj, OracleComp.interpret_pure, StateT.run_pure,
      OracleComp.runWithAnswers_pure]
    exact ((PMF.bind_congr_on_support (piTailDist d ν used pref) _
        (fun _ => (piTailDist d μ used pref).map fun f₂ => (((a, table, log, count), []), f₂))
        fun g₁ _ => PMF.map_congr_on_support _ _ _ fun f₂ _ =>
          congrArg (((a, table, log, count), []), ·) (hpatch g₁ f₂)).trans
      (PMF.bind_const _ _)).symm
  | liftBind q cont n₀ hcont ih =>
    have hlt : used < Q := by omega
    let idx : Fin Q := ⟨used, hlt⟩
    rcases piStep_cases n d cw answers default table log count used hlt q with
      ⟨reply, table', log', count', qs', hcnt, hslot, hstep⟩ |
      ⟨reply, table', log', count', qs', hcnt, hslot, hstep⟩ |
      ⟨y, hslot, hstep⟩
    · simpa only [rawPassProj_query_bind n d cw answers default q cont table table' log log' count
        count' used used reply qs' _ hcnt (hstep _), nizkTypedRunLog_query_bind, hstep, hslot,
        List.nil_append, PMF.map_bind, PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun ((x, qs), f) => ((x, qs' ++ qs), f))
          (ih reply table' log' count' used (by omega) pref)
    · conv_lhs => rw [piTailDist_split d μ hlt pref, PMF.map_bind]
      conv_rhs =>
        rw [piTailDist_split d ν hlt pref, PMF.bind_bind]
        arg 2; ext g₁_0; arg 2; ext g₁; rw [piTailDist_split d μ hlt pref, PMF.map_bind]
      drop_uniform ← with g₁_0
      peel_binds g
      have h' := congrArg (PMF.map (Prod.map (Prod.map id (qs' ++ ·)) id))
        (ih reply table' log' count' (used + 1) (by omega) (Function.update pref idx g))
      rw [PMF.map_bind] at h'
      rw [show (piTailDist d μ (used + 1) (Function.update pref idx g)).map
          (fun f => (rawPassProj n d cw answers default (OracleComp.query q >>= cont) table log
            count used f, f)) = _ from by
        simpa only [rawPassProj_query_bind n d cw answers default q cont table table' log log' count
          count' used (used + 1) reply qs' _ hcnt (hstep _), PMF.map_comp, Function.comp_def,
          Prod.map, id_eq] using h']
      symm
      rw [piTailDist_update_map d ν hlt pref (Function.update pref idx g) g₁_0
        (fun i hi => Function.update_of_ne (Fin.ne_of_lt (show i < idx from hi)) _ _), PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun g₁ => ?_)
      simp only [Function.comp_def, rawPassProj_query_bind n d cw answers default q cont table
        table' log log' count count' used (used + 1) reply qs' _ hcnt (hstep _),
        nizkTypedRunLog_query_bind, hstep, hslot, List.singleton_append, drop_update_succ d hlt]
      refine PMF.map_congr_on_support _ _ _ fun f₂ hf₂ => Prod.ext
        (by simp only [rawPassProj, drop_update_succ d hlt]) ?_
      have hf₂idx : f₂ idx = g := by
        simpa [piTailDist, idx] using (PMF.mem_support_pi_iff _ _).mp hf₂ idx
      rw [show f₂ = Function.update f₂ idx g from by rw [← hf₂idx, Function.update_eq_self],
        patchFrom_cons_update d hlt, Option.elim_none, ← hf₂idx, Function.update_eq_self]
    · let p := fun y' => simulateConversation (F.schnorrOptSampledSimulate n d (m := m)) y'
      let target (f : Fin Q → SimTable F d m) :=
        (rawPassProj n d cw answers default (OracleComp.query q >>= cont) table log count used f, f)
      rw [piTailDist_split d ν hlt pref, PMF.bind_bind]
      have hres :
          (piTailDist d μ used pref).map target =
          (p y).bind fun v => μ.bind fun g₂ =>
            (piTailDist d μ (used + 1) (Function.update pref idx (Function.update g₂ y v))).map
              target := by
        rw [piTailDist_split d μ hlt pref, PMF.map_bind]
        simpa only [Function.update_eq_self] using
          (PMF.bind_pi_function_update p y (p y) fun g =>
            (piTailDist d μ (used + 1) (Function.update pref idx g)).map target).symm
      rw [hres]
      let body (v : Option (F.Carrier d) × BitString m × ZMod (F.order d)) :=
        let (t?, c, _) := v
        μ.bind fun g₂ =>
          let pref' := Function.update pref idx (Function.update g₂ y v)
          (piTailDist d ν (used + 1) pref').bind fun g₁ =>
            (piTailDist d μ (used + 1) pref').map fun f₂ =>
              (rawPassProj n d cw answers default (cont (F.nizkProveOut d v))
                (((y, t?), c, none) :: table) ((y, t?) :: log) count (used + 1) g₁,
                patchFrom d (used + 1) g₁ (F.nizkTypedRunLog d cw (piSigner n d m cw) default
                  answers (cont (F.nizkProveOut d v)) ⟨((y, t?), c, none) :: table, (y, t?) :: log,
                    count, (List.ofFn g₁).drop (used + 1)⟩) f₂)
      refine Eq.trans (b := ν.bind fun g₁_0 => body (g₁_0 y)) ?_
          (congrArg (PMF.bind ν) (funext fun g₁_0 => Eq.symm ?_))
      · rw [show (ν.bind fun x => body (x y)) = (ν.map fun x => x y).bind body from by
            conv_rhs => rw [PMF.bind_map]
            rfl,
          indCoinLaw_map_eval n d y]
        refine congrArg (PMF.bind _) (funext fun v => ?_)
        dsimp only [body]
        refine congrArg (PMF.bind μ) (funext fun g₂ => ?_)
        rcases v with ⟨t?, c, z⟩
        rw [← ih (F.nizkProveOut d (t?, c, z)) (((y, t?), c, none) :: table) ((y, t?) :: log)
          count (used + 1) (by omega) (Function.update pref idx (Function.update g₂ y (t?, c, z)))]
        refine PMF.map_congr_on_support _ _ _ fun f hf => ?_
        have hfidx : f ⟨used, hlt⟩ = Function.update g₂ y (t?, c, z) := by
          simpa [piTailDist, idx] using (PMF.mem_support_pi_iff _ _).mp hf ⟨used, hlt⟩
        simp only [target, rawPassProj_query_bind n d cw answers default q cont table _ log _ count
          count used (used + 1) _ [] _ rfl (hstep _), hfidx, Function.update_self,
          List.nil_append]
      · conv_lhs => simp only [piTailDist_split d (piCoinLaw (F := F) n d m) hlt pref, PMF.map_bind]
        dsimp only [body]
        peel_binds g₂
        let pref' := Function.update pref idx (Function.update g₂ y (g₁_0 y))
        have hpr : ∀ i : Fin Q, i.val < used → pref' i = pref i :=
          fun i hi => Function.update_of_ne (Fin.ne_of_lt (show i < idx from hi)) _ _
        rw [piTailDist_update_map d ν hlt pref pref' g₁_0 hpr, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun g₁ => ?_)
        simp only [Function.comp_def, rawPassProj_query_bind n d cw answers default q cont table _
          log _ count count used (used + 1) _ [] _ rfl (hstep _), nizkTypedRunLog_query_bind, hstep,
          Function.update_self, List.nil_append, hslot, List.singleton_append,
          drop_update_succ d hlt]
        rw [piTailDist_update_map d μ hlt pref pref' g₂ hpr, PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun f₂ hf₂ => Prod.ext
          (by simp only [Function.comp_apply, rawPassProj, drop_update_succ d hlt]) ?_
        have hf₂idx : f₂ idx = Function.update g₂ y (g₁_0 y) := by
          simpa [piTailDist, pref', idx] using (PMF.mem_support_pi_iff _ _).mp hf₂ idx
        simp only [Function.comp_apply]
        rw [patchFrom_cons_update d hlt, Option.elim_some, ← hf₂idx, Function.update_eq_self]

private theorem pi_lazy_pass2_prove_step {α : Type} (cw : Bool) (answers : List (BitString m))
    (default : BitString m) (g₁ : Fin Q → SimTable F d m) (log₁ : List (Option (F.Carrier d)))
    (q : Bool × List Bool) (cont : List Bool → OracleComp RawWordSpec α)
    (table : List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ))
    (log : List (F.Carrier d × Option (F.Carrier d))) (count used : ℕ) (hlt : used < Q)
    (pref : Fin Q → SimTable F d m) (y : F.Carrier d)
    (hstep : ∀ g : Fin Q → SimTable F d m,
      let (t?, c, z) := g ⟨used, hlt⟩ y
      OracleComp.runWithAnswers default
        ((F.nizkTypedSimRawStep d cw (piSigner n d m cw) q).run
          ⟨table, log, count, (List.ofFn g).drop used⟩) (answers.drop count) =
        ((F.nizkProveOut d (t?, c, z), ⟨((y, t?), c, none) :: table, (y, t?) :: log, count,
          (List.ofFn g).drop (used + 1)⟩), []))
    (p : PMF (SimTable F d m)) :
    (piTailDist d p used pref).map (fun f =>
      rawPassProj n d cw answers default (OracleComp.query q >>= cont) table log count used
        (patchFrom d 0 g₁ log₁ f)) =
    (p.map fun g => g y).bind fun vy =>
      let v := match log₁[used]? with
        | some (some y₁) => if y = y₁ then g₁ ⟨used, hlt⟩ y₁ else vy
        | _ => vy
      let (t?, c, _) := v
      (piTailDist d p (used + 1) pref).map fun f =>
        rawPassProj n d cw answers default (cont (F.nizkProveOut d v))
          (((y, t?), c, none) :: table) ((y, t?) :: log) count (used + 1)
          (patchFrom d 0 g₁ log₁ f) := by
  rw [piTailDist_split d p hlt pref, PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind p) (funext fun g => ?_)
  rw [piTailDist_update_map d p hlt pref pref g (fun _ _ => rfl), PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun f => ?_)
  dsimp only [Function.comp_apply]
  rw [rawPassProj_query_bind n d cw answers default q cont table _ log _ count count used (used + 1)
    _ [] _ rfl (hstep _)]
  simp only [List.nil_append, patchFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
    Function.update_self, rawPassProj, drop_patchFrom_update d hlt]

/-- **Pass 2 lazy `PMF.pi` equivalence**: for fixed `g₁` and `log₁`, running `prog` on
`patchFrom d 0 g₁ log₁ f₂` with `f₂ ← PMF.iid (PMF.pi μ) Q` has the exact same law as running
on `patchFrom d 0 g₁ log₁ g₂` with statement-independent `g₂ ← PMF.iid (ν.map ev) Q`. -/
private theorem pi_lazy_pass2 {α : Type} (cw : Bool) (answers : List (BitString m))
    (default : BitString m) (g₁ : Fin Q → SimTable F d m) (log₁ : List (Option (F.Carrier d)))
    {prog : OracleComp RawWordSpec α} {k : ℕ} (hk : IsQueryBounded prog k)
    (table : List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ))
    (log : List (F.Carrier d × Option (F.Carrier d))) (count used : ℕ) (hused : used + k ≤ Q)
    (pref : Fin Q → SimTable F d m) :
    (piTailDist d (piCoinLaw (F := F) n d m) used pref).map
      (fun f => rawPassProj n d cw answers default prog table log count used
        (patchFrom d 0 g₁ log₁ f)) =
    (piTailDist d (indCoinLaw (F := F) n d m) used pref).map
      (fun f => rawPassProj n d cw answers default prog table log count used
        (patchFrom d 0 g₁ log₁ f)) := by
  let μ := piCoinLaw (F := F) n d m
  let ν := indCoinLaw (F := F) n d m
  induction hk generalizing table log count used pref with
  | pure a n₀ =>
    simp only [rawPassProj, OracleComp.interpret_pure, StateT.run_pure,
      OracleComp.runWithAnswers_pure, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]
  | liftBind q cont n₀ hcont ih =>
    have hlt : used < Q := by omega
    rcases piStep_cases n d cw answers default table log count used hlt q with
      ⟨reply, table', log', count', qs', hcnt, -, hstep⟩ |
      ⟨reply, table', log', count', qs', hcnt, -, hstep⟩ |
      ⟨y, -, hstep⟩
    · simpa only [rawPassProj_query_bind n d cw answers default q cont table table' log log' count
        count' used used reply qs' _ hcnt (hstep _), PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun (x, qs) => (x, qs' ++ qs))
          (ih reply table' log' count' used (by omega) pref)
    · have hstepP (p : PMF (SimTable F d m)) :
          (piTailDist d p used pref).map (fun f =>
            rawPassProj n d cw answers default (OracleComp.query q >>= cont) table log count used
              (patchFrom d 0 g₁ log₁ f)) =
          (piTailDist d p (used + 1) pref).map (fun f =>
            let (x, qs) := rawPassProj n d cw answers default (cont reply) table' log' count'
              (used + 1) (patchFrom d 0 g₁ log₁ f)
            (x, qs' ++ qs)) := by
        rw [piTailDist_split d p hlt pref, PMF.map_bind]
        drop_uniform with g
        rw [piTailDist_update_map d p hlt pref pref g (fun _ _ => rfl), PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun f => ?_)
        rw [Function.comp_apply, rawPassProj_query_bind n d cw answers default q cont table table'
          log log' count count' used (used + 1) reply qs' _ hcnt (hstep _)]
        simp only [rawPassProj, drop_patchFrom_update d hlt]
      rw [hstepP μ, hstepP ν]
      simpa only [PMF.map_comp, Function.comp_def] using
        congrArg (PMF.map fun (x, qs) => (x, qs' ++ qs))
          (ih reply table' log' count' (used + 1) (by omega) pref)
    · rw [pi_lazy_pass2_prove_step n d cw answers default g₁ log₁ q cont table log count used hlt
          pref y hstep μ,
        pi_lazy_pass2_prove_step n d cw answers default g₁ log₁ q cont table log count used hlt
          pref y hstep ν, PMF.pi_map_eval _ y, indCoinLaw_map_eval n d y]
      exact congrArg (PMF.bind _) (funext fun _ => ih _ _ _ count (used + 1) (by omega) pref)

private theorem nizkBanksMatch_patched {B : ℕ}
    (s₁ s₂ : Fin Q → BitString m × ℕ) (log₁ : List (Option (F.Carrier d)))
    (answers : List (List Bool)) (hBQ : B ≤ Q) :
    F.NIZKBanksMatch d (piSimSrc (F := F) n d m).eval
      ⟨(List.ofFn s₁).map (fun c => ⟨List.ofFn c.1, c.2⟩),
        (List.ofFn s₂).map (fun c => ⟨List.ofFn c.1, c.2⟩),
        log₁.map (F.encodeQuerySlot d), answers⟩
      (List.ofFn (patchFrom d 0 (fun i => F.schnorrOptCoinEval d (s₁ i)) log₁
        (fun i => F.schnorrOptCoinEval d (s₂ i))))
      (piSimSrc (F := F) n d m).coins.support_nonempty.some B := by
  intro i hi y
  have hiQ : i < Q := lt_of_lt_of_le hi hBQ
  have hgetP : (log₁.map (F.encodeQuerySlot d)).getD i ⟨false, []⟩ =
      (log₁[i]?).elim ⟨false, []⟩ (F.encodeQuerySlot d) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases log₁[i]? <;> rfl
  simp only [nizkSelectCoin, hgetP, piSimSrc, SimCoinSource.ofFintype, patchFrom, Nat.not_lt_zero,
    ↓reduceIte, Nat.sub_zero, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn,
    hiQ, dite_true, Option.map_some, Option.getD_some]
  cases log₁[i]? with
  | none => exact nizkMatchCoin d y (s₂ ⟨i, hiQ⟩)
  | some oy =>
    cases oy with
    | none => simpa [encodeQuerySlot] using nizkMatchCoin d y (s₂ ⟨i, hiQ⟩)
    | some y₁ =>
      have hbeq : (F.encode d y₁ == F.encode d y) = decide (y = y₁) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq, (F.encode_injective d).eq_iff]
        exact eq_comm
      by_cases hy : y = y₁
      · subst hy; simpa [encodeQuerySlot, hbeq] using nizkMatchCoin d y (s₁ ⟨i, hiQ⟩)
      · simpa [encodeQuerySlot, hbeq, hy] using nizkMatchCoin d y (s₂ ⟨i, hiQ⟩)

private noncomputable def simForkAlgOfRaw (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d)
    (default : BitString m) {B : ℕ} (ans : Fin (B + 1) → BitString m)
    (r : ((List Bool × List Bool) ×
      List ((F.Carrier d × Option (F.Carrier d)) × BitString m × Option ℕ) ×
      List (F.Carrier d × Option (F.Carrier d)) × ℕ) ×
      List (F.Carrier d × Option (F.Carrier d))) :=
  let ((out, table, log, count), qs) := r
  let fin := OracleComp.runWithAnswers default
    (ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrOptSigma d hm) fun _ => true)
      (F.decodeNIZKOutput d false u out, ⟨table, log, count, ([] : List (SimTable F d m))⟩))
    ((List.ofFn ans).drop qs.length)
  (OracleComp.validIndex (B + 1) (qs ++ fin.2).length fin.1.1, (fin.1, qs ++ fin.2))

/-- Helper turning `rawPassProj` into `forkingAlgorithm` of `simForkingProg` (which ignores
`st.samples`). -/
private theorem simForkingAlg_of_raw {k : ℕ} {Control : Type} (cw : Bool)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d) (tape : List Bool)
    (f : Fin (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) →
      SimTable F d m)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m)
    (default : BitString m) :
    let B := savedCoinBudget c e keyC keyD n
    let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
      savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, F.encode d u, tape)
    OracleComp.forkingAlgorithm default (B + 1)
        (simForkingProg (F.schnorrOptSigma d hm) (piSimSrc (F := F) n d m)
          (F.schnorrNIZKValid d cw) (fun _ => true)
          (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
        (tape, List.ofFn f) answers =
      simForkAlgOfRaw d hm u default answers
        (rawPassProj n d cw (List.ofFn answers) default rawProg [] [] 0 0 f) := by
  have hforge : (OracleComp.interpret (ForkingReduction.handler (piSigner n d m cw))
      ((F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u).prove tape)).run
      ⟨[], [], 0, List.ofFn f⟩ =
      Prod.map (F.decodeNIZKOutput d false u) id <$>
        (OracleComp.interpret (F.nizkTypedSimRawStep d cw (piSigner n d m cw))
          (savedWordReplay machine
            (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
            c e keyC keyD (n, F.encode d u, tape))).run ⟨[], [], 0, List.ofFn f⟩ := by
    simp only [schnorrNIZKSimProver]
    rw [savedWordReplay_eq_interpret, OracleComp.interpret_map, OracleComp.interpret_interpret,
      StateT.run_map]
    rfl
  have hfinDrop : ∀ (out : F.Carrier d × Option (F.Carrier d) × ZMod (F.order d))
      (st : ForkingReduction.State (F.Carrier d × Option (F.Carrier d)) (BitString m)
        (F.Carrier d × Option (F.Carrier d)) (SimTable F d m)),
      ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrOptSigma d hm) fun _ => true)
        (out, st) =
      ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrOptSigma d hm) fun _ => true)
        (out, ⟨st.table, st.log, st.count, ([] : List (SimTable F d m))⟩) := by
    intro out st; simp [ForkingReduction.finish, ForkingReduction.verdict]
  have hprog :
      ForkingReduction.program (piSigner n d m cw)
        (FiatShamirNIZK.check (F.schnorrOptSigma d hm) fun _ => true)
        ((F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u).prove tape) (List.ofFn f) =
      (OracleComp.interpret (F.nizkTypedSimRawStep d cw (piSigner n d m cw))
        (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
          c e keyC keyD (n, F.encode d u, tape))).run ⟨[], [], 0, List.ofFn f⟩ >>=
        fun (out, st) => ForkingReduction.finish
          (FiatShamirNIZK.check (F.schnorrOptSigma d hm) fun _ => true)
          (F.decodeNIZKOutput d false u out,
            ⟨st.table, st.log, st.count, ([] : List (SimTable F d m))⟩) := by
    rw [ForkingReduction.program, hforge, bind_map_left]
    exact congrArg (_ >>= ·) (funext fun ⟨out, st⟩ => hfinDrop _ _)
  have hrun := congrArg (fun p => OracleComp.runWithAnswers default p (List.ofFn answers)) hprog
  have hgoal : OracleComp.runWithAnswers default
      (simForkingProg (F.schnorrOptSigma d hm) (piSimSrc (F := F) n d m)
        (F.schnorrNIZKValid d cw) (fun _ => true)
        (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u) (tape, List.ofFn f))
      (List.ofFn answers) = _ := hrun
  dsimp only [OracleComp.forkingAlgorithm, simForkAlgOfRaw, rawPassProj]
  rw [hgoal, OracleComp.runWithAnswers_bind]
  simp only [List.drop_zero]

private theorem fiatShamirNIZKSimExtract_eq_mix {k : ℕ} {Control : Type} (cw : Bool)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d) :
    let B := savedCoinBudget c e keyC keyD n
    let Q := B + B
    let dflt := Classical.arbitrary (BitString m)
    let src := piSimSrc (F := F) n d m
    let valid : ZMod (F.order d) → F.Carrier d → Bool := F.schnorrNIZKValid d cw
    (fiatShamirNIZKSimExtract (F.schnorrOptSigma d hm) (F.schnorrOptSampledSimulate n d)
      (F.schnorrOptExtract d hm) valid
      (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u) B B).map
        (fun r => (r.map Prod.snd).getD 0) =
    (BitString.uniformList B).bind fun tape =>
      (PMF.uniformOfFintype (Fin (B + 1) → BitString m)).bind fun answers =>
        (PMF.uniformOfFintype (Fin (B + 1) → BitString m)).bind fun answers' =>
          (PMF.iid src.coins Q).map fun f =>
            let r₁ := OracleComp.forkingAlgorithm dflt (B + 1)
              (simForkingProg (F.schnorrOptSigma d hm) src valid (fun _ => true)
                (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
              (tape, List.ofFn f) answers
            let r₂ := OracleComp.forkingAlgorithm dflt (B + 1)
              (simForkingProg (F.schnorrOptSigma d hm) src valid (fun _ => true)
                (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
              (tape, List.ofFn f) (Probability.Forking.splice (r₁.1.getD 0) answers answers')
            forkScalar d hm answers answers' r₁ r₂ := by
  simp only [fiatShamirNIZKSimExtract, fiatShamirNIZKSimExtractWith, Probability.Forking.fork,
    simForkCoins, piSimSrc, pmf_norm]
  rw [show (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u).coins =
    BitString.uniformList (savedCoinBudget c e keyC keyD n) from rfl]
  conv_rhs =>
    arg 2; ext tape; arg 2; ext answers; arg 2; ext answers'
    rw [PMF.map]
  peel_binds tape f answers answers'
  refine congrArg PMF.pure ?_
  dsimp only [piSimSrc]
  rcases onTapes_forkScalar_cases d hm (Classical.arbitrary (BitString m))
      (simForkingProg (F.schnorrOptSigma d hm)
        (SimCoinSource.ofFintype (F.schnorrOptSampledSimulate n d))
        (F.schnorrNIZKValid d cw) (fun _ => true)
        (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
      (tape, List.ofFn f) answers answers' with
    ⟨hon, hfs⟩ | ⟨_, _, _, _, _, hon, hfs⟩ <;>
  · rw [hon, hfs]
    rfl

private theorem schnorrNIZKSimPiExtractor_eq_mix {k : ℕ} {Control : Type} (cw : Bool)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (hm : 2 ^ width n ≤ F.order d) (u : F.Carrier d) :
    let B := savedCoinBudget c e keyC keyD n
    let Q := B + B
    let m := width n
    let dflt := Classical.arbitrary (BitString m)
    let src := piSimSrc (F := F) n d m
    let valid : ZMod (F.order d) → F.Carrier d → Bool := F.schnorrNIZKValid d cw
    (ProbComp.eval (F.schnorrNIZKPiExtractorCore machine c e keyC keyD cw width n
        (d, F.encode d u))).map (fun g => (ofBits g : ZMod (F.order d))) =
    (BitString.uniformList B).bind fun tape =>
      (PMF.uniformOfFintype (Fin (B + 1) → BitString m)).bind fun answers =>
        (PMF.uniformOfFintype (Fin (B + 1) → BitString m)).bind fun answers' =>
          (PMF.iid (indRawLaw (F := F) n d m) Q).bind fun s₁ =>
            (PMF.iid (indRawLaw (F := F) n d m) Q).map fun s₂ =>
              let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
                savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec)
                  (op, word)) c e keyC keyD (n, F.encode d u, tape)
              let g₁ : Fin Q → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₁ i)
              let g₂ : Fin Q → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₂ i)
              let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) dflt (List.ofFn answers)
                rawProg ⟨[], [], 0, List.ofFn g₁⟩
              let r₁ := OracleComp.forkingAlgorithm dflt (B + 1)
                (simForkingProg (F.schnorrOptSigma d hm) src valid (fun _ => true)
                  (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
                (tape, List.ofFn g₁) answers
              let r₂ := OracleComp.forkingAlgorithm dflt (B + 1)
                (simForkingProg (F.schnorrOptSigma d hm) src valid (fun _ => true)
                  (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
                (tape, List.ofFn (patchFrom d 0 g₁ log₁ g₂))
                (Probability.Forking.splice (r₁.1.getD 0) answers answers')
              forkScalar d hm answers answers' r₁ r₂ := by
  let B := savedCoinBudget c e keyC keyD n
  let Q := B + B
  let m := width n
  let dflt := Classical.arbitrary (BitString m)
  let src := piSimSrc (F := F) n d m
  simp only [schnorrNIZKPiExtractorCore, BitString.eval_sampleList,
    F.eval_replicate_sampleNIZKSimCoin, schnorrOptSampledSimCoinSource,
    ProbComp.eval_replicate_sampleList, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun tape => congrArg (PMF.bind _) (funext fun answers =>
    congrArg (PMF.bind _) (funext fun answers' => congrArg (PMF.bind _) (funext fun s₁ => ?_))))
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun s₂ => ?_)
  let cw₁ := (List.ofFn s₁).map fun coin => (⟨List.ofFn coin.1, coin.2⟩ : NIZKSimCoin)
  let cw₂ := (List.ofFn s₂).map fun coin => (⟨List.ofFn coin.1, coin.2⟩ : NIZKSimCoin)
  let g₁ : Fin Q → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₁ i)
  let g₂ : Fin Q → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₂ i)
  have hmatch₁ : F.NIZKBanksMatch d src.eval ⟨cw₁, cw₁, [], (List.ofFn answers).map List.ofFn⟩
      (List.ofFn g₁) src.coins.support_nonempty.some B := by
    have hm₁ := nizkBanksMatch_patched n d s₁ s₁ [] ((List.ofFn answers).map List.ofFn)
      (Nat.le_add_right B B)
    rw [List.map_nil, show patchFrom d 0 (fun i => F.schnorrOptCoinEval d (s₁ i)) []
      (fun i => F.schnorrOptCoinEval d (s₁ i)) = g₁ from
      funext fun _ => funext fun _ => by simp [patchFrom, g₁]] at hm₁
    exact hm₁
  obtain ⟨res₁, hev₁, hidx₁, hlog₁, hch₁⟩ := F.eval_schnorrNIZKSimForkPass machine c e keyC keyD
    n d hm false cw u tape src ⟨cw₁, cw₁, [], (List.ofFn answers).map List.ofFn⟩
    (List.ofFn g₁) answers dflt rfl hmatch₁
  simp only [Bool.false_eq_true, ↓reduceIte] at hidx₁ hch₁
  let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) dflt (List.ofFn answers)
    (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
      c e keyC keyD (n, F.encode d u, tape)) ⟨[], [], 0, List.ofFn g₁⟩
  let r₁ := OracleComp.forkingAlgorithm dflt (B + 1)
    (simForkingProg (F.schnorrOptSigma d hm) src (F.schnorrNIZKValid d cw)
      (fun _ => true) (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
    (tape, List.ofFn g₁) answers
  let ans₂ := Probability.Forking.splice (r₁.1.getD 0) answers answers'
  have hmatch₂ := nizkBanksMatch_patched n d s₁ s₂ log₁
    ((List.ofFn ans₂).map List.ofFn) (Nat.le_add_right B B)
  obtain ⟨res₂, hev₂, hidx₂, -, hch₂⟩ := F.eval_schnorrNIZKSimForkPass machine c e keyC keyD
    n d hm false cw u tape src
    ⟨cw₁, cw₂, log₁.map (F.encodeQuerySlot d), (List.ofFn ans₂).map List.ofFn⟩
    (List.ofFn (patchFrom d 0 g₁ log₁ g₂)) ans₂ dflt rfl hmatch₂
  simp only [Bool.false_eq_true, ↓reduceIte] at hidx₂ hch₂
  have hlog₁' : res₁.queried = log₁.map (F.encodeQuerySlot d) := hlog₁
  rw [← hlog₁'] at hev₂
  exact eval_schnorrNIZKTwoPass d hm (piSigner n d m cw) (fun _ => true)
    (FiatShamirNIZK.rejectsProgrammed _ _ _ _ _)
    (fun s : List Bool × List (SimTable F d m) =>
      (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u).prove s.1)
    Prod.snd (tape, List.ofFn g₁) (tape, List.ofFn (patchFrom d 0 g₁ log₁ g₂))
    answers answers' dflt _
    (fun first spliced => F.schnorrNIZKForkPass machine c e keyC keyD false cw
      ⟨n, d, F.encode d u, tape, ⟨cw₁, cw₂, first.queried, spliced⟩⟩)
    res₁ res₂ hev₁ hidx₁ (fun j hj => ⟨(hch₁ j hj).1, (hch₁ j hj).2.1⟩)
    hev₂ hidx₂ (fun j hj => ⟨(hch₂ j hj).1, (hch₂ j hj).2.1⟩)

private theorem forkScalar_simForkingAlg_eq {k : ℕ} {Control : Type} (cw : Bool)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d) (tape : List Bool)
    (f₁ f₂ : Fin (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) →
      SimTable F d m)
    (answers answers' : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m)
    (dflt : BitString m) :
    let B := savedCoinBudget c e keyC keyD n
    let prog := simForkingProg (F.schnorrOptSigma d hm) (piSimSrc (F := F) n d m)
      (F.schnorrNIZKValid d cw) (fun _ => true)
      (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u)
    let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
      savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, F.encode d u, tape)
    let r₁ := OracleComp.forkingAlgorithm dflt (B + 1) prog (tape, List.ofFn f₁) answers
    let r₂ := OracleComp.forkingAlgorithm dflt (B + 1) prog (tape, List.ofFn f₂)
      (Probability.Forking.splice (r₁.1.getD 0) answers answers')
    let s₁ := simForkAlgOfRaw d hm u dflt answers
      (rawPassProj n d cw (List.ofFn answers) dflt rawProg [] [] 0 0 f₁)
    let ans₂ := Probability.Forking.splice (s₁.1.getD 0) answers answers'
    forkScalar d hm answers answers' r₁ r₂ =
      forkScalar d hm answers answers' s₁
        (simForkAlgOfRaw d hm u dflt ans₂
          (rawPassProj n d cw (List.ofFn ans₂) dflt rawProg [] [] 0 0 f₂)) := by
  have h1 := simForkingAlg_of_raw n d cw machine c e keyC keyD hm u tape f₁ answers dflt
  refine congrArg₂ (forkScalar d hm answers answers') h1 ?_
  have hspl := congrArg (fun x => Probability.Forking.splice (x.1.getD 0) answers answers') h1
  exact (congrArg (OracleComp.forkingAlgorithm dflt (savedCoinBudget c e keyC keyD n + 1)
    (simForkingProg (F.schnorrOptSigma d hm) (piSimSrc (F := F) n d m)
      (F.schnorrNIZKValid d cw) (fun _ => true)
      (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
    (tape, List.ofFn f₂)) hspl).trans
    (simForkingAlg_of_raw n d cw machine c e keyC keyD hm u tape f₂ _ dflt)

private theorem map_forkScalar_eq_rawPass {k : ℕ} {Control : Type} (cw : Bool)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (hm : 2 ^ m ≤ F.order d) (u : F.Carrier d) (tape : List Bool)
    (answers answers' : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m)
    (dflt : BitString m) :
    let B := savedCoinBudget c e keyC keyD n
    let Q := B + B
    let src := piSimSrc (F := F) n d m
    let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
      savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, F.encode d u, tape)
    (PMF.iid (piCoinLaw (F := F) n d m) Q).map (fun f =>
      let r₁ := OracleComp.forkingAlgorithm dflt (B + 1)
        (simForkingProg (F.schnorrOptSigma d hm) src (F.schnorrNIZKValid d cw)
          (fun _ => true) (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
        (tape, List.ofFn f) answers
      let r₂ := OracleComp.forkingAlgorithm dflt (B + 1)
        (simForkingProg (F.schnorrOptSigma d hm) src (F.schnorrNIZKValid d cw)
          (fun _ => true) (F.schnorrNIZKSimProver machine c e keyC keyD n d m false cw u))
        (tape, List.ofFn f) (Probability.Forking.splice (r₁.1.getD 0) answers answers')
      forkScalar d hm answers answers' r₁ r₂) =
    ((PMF.iid (piCoinLaw (F := F) n d m) Q).map fun f =>
      (rawPassProj n d cw (List.ofFn answers) dflt rawProg [] [] 0 0 f, f)).map fun (raw₁, f) =>
        let r₁ := simForkAlgOfRaw d hm u dflt answers raw₁
        let ans₂ := Probability.Forking.splice (r₁.1.getD 0) answers answers'
        forkScalar d hm answers answers' r₁
          (simForkAlgOfRaw d hm u dflt ans₂
            (rawPassProj n d cw (List.ofFn ans₂) dflt rawProg [] [] 0 0 f)) := by
  refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
  exact congrArg (PMF.map · _) (funext fun f =>
    forkScalar_simForkingAlg_eq n d cw machine c e keyC keyD hm u tape f f answers answers' dflt)

end LazyPi

/-- Exact scalar output law of `schnorrNIZKPiExtractorCore`: on a canonical public key
`F.encode d u`, it equals `fiatShamirNIZKSimExtract` (with `SimCoinSource.ofFintype` / `PMF.pi`,
defaulting `none` to `0`) with zero approximation error. -/
private theorem map_eval_schnorrNIZKPiExtractorCore {k : ℕ} {Control : Type} (cw : Bool)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) [Fintype (F.Carrier d)]
    (hm : 2 ^ width n ≤ F.order d) (u : F.Carrier d) :
    (ProbComp.eval (F.schnorrNIZKPiExtractorCore machine c e keyC keyD cw width n
        (d, F.encode d u))).map (fun g => (ofBits g : ZMod (F.order d))) =
      (fiatShamirNIZKSimExtract (F.schnorrOptSigma d hm) (F.schnorrOptSampledSimulate n d)
        (F.schnorrOptExtract d hm) (F.schnorrNIZKValid d cw)
        (F.schnorrNIZKSimProver machine c e keyC keyD n d (width n) false cw u)
        (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
          (fun r => (r.map Prod.snd).getD 0) := by
  let B := savedCoinBudget c e keyC keyD n
  let Q := B + B
  let m := width n
  let dflt := Classical.arbitrary (BitString m)
  let pref₀ : Fin Q → SimTable F d m := fun _ => (piCoinLaw (F := F) n d m).support_nonempty.some
  rw [schnorrNIZKSimPiExtractor_eq_mix n d cw machine c e keyC keyD width hm u,
    fiatShamirNIZKSimExtract_eq_mix n d cw machine c e keyC keyD hm u]
  refine congrArg (PMF.bind _) (funext fun tape => congrArg (PMF.bind _) (funext fun answers =>
    congrArg (PMF.bind _) (funext fun answers' => ?_)))
  let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
    savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
      c e keyC keyD (n, F.encode d u, tape)
  have hR : IsQueryBounded rawProg B :=
    isQueryBounded_savedWordReplay machine _ (fun _ _ => IsCostBounded.query _) c e keyC keyD n
      (F.encode d u) tape
  have h1 := pi_lazy_pass1 n d cw (List.ofFn answers) dflt hR [] [] 0 0 (by omega : 0 + B ≤ Q) pref₀
  simp only [piTailDist_zero, List.drop_zero] at h1
  have hpiMap : PMF.iid (indCoinLaw (F := F) n d m) Q =
      (PMF.iid (indRawLaw (F := F) n d m) Q).map (fun s i => F.schnorrOptCoinEval d (s i)) :=
    PMF.iid_map _ _ _
  refine Eq.trans ?_
    (map_forkScalar_eq_rawPass n d cw machine c e keyC keyD hm u tape answers answers' dflt).symm
  rw [h1, PMF.map_bind, hpiMap, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun s₁ => ?_)
  dsimp only [Function.comp_def]
  let g₁ : Fin Q → SimTable F d m := fun i => F.schnorrOptCoinEval d (s₁ i)
  let log₁ := F.nizkTypedRunLog d cw (piSigner n d m cw) dflt (List.ofFn answers) rawProg
    ⟨[], [], 0, List.ofFn g₁⟩
  let r₁ := simForkAlgOfRaw d hm u dflt answers
    (rawPassProj n d cw (List.ofFn answers) dflt rawProg [] [] 0 0 g₁)
  let ans₂ := Probability.Forking.splice (r₁.1.getD 0) answers answers'
  have h2 := pi_lazy_pass2 n d cw (List.ofFn ans₂) dflt g₁ log₁ hR [] [] 0 0 (by omega : 0 + B ≤ Q)
    pref₀
  simp only [piTailDist_zero] at h2
  have h2' := congrArg (PMF.map fun raw₂ =>
    forkScalar d hm answers answers' r₁ (simForkAlgOfRaw d hm u dflt ans₂ raw₂)) h2
  rw [hpiMap] at h2'
  simp only [PMF.map_comp] at h2'
  refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
  refine Eq.trans ?_ h2'.symm
  exact congrArg (PMF.map · _) (funext fun s₂ =>
    forkScalar_simForkingAlg_eq n d cw machine c e keyC keyD hm u tape g₁
      (patchFrom d 0 g₁ log₁ fun i => F.schnorrOptCoinEval d (s₂ i)) answers answers' dflt)

private theorem discreteLogGame_schnorrNIZKPiExtractorCore {k : ℕ} {Control : Type} (cw : Bool)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ)
    [Fintype (F.Carrier (description n))]
    (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKPiExtractorCore machine c e keyC keyD cw width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtract (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimulate n (description n))
          (F.schnorrOptExtract (description n) hm)
          (F.schnorrNIZKValid (description n) cw)
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) false cw u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) := by
  rw [oneWayGame_schnorrKeyGen_eq]
  simp only [discreteLogGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine congrArg _ (funext fun α => ?_)
  rw [← map_eval_schnorrNIZKPiExtractorCore cw machine c e keyC keyD width n (description n) hm,
    PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

/-- Exact `discreteLogGame` equality for `schnorrNIZKSimPiExtractor` (witness-gated mode): for every
machine, coin-budget parameters, width schedule with `2 ^ width n ≤ F.order (description n)`, and
deterministic description schedule `description`, the discrete-logarithm game of
`schnorrNIZKSimPiExtractor` equals the `oneWayGame` of `fiatShamirNIZKSimExtract` at
`schnorrOptSigma` with `schnorrOptSampledSimulate` and witness-gated `valid` (projecting the witness
coordinate and defaulting `none` to `0`) with zero approximation error. -/
theorem discreteLogGame_schnorrNIZKSimPiExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ)
    [Fintype (F.Carrier (description n))]
    (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKSimPiExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtract (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimulate n (description n))
          (F.schnorrOptExtract (description n) hm)
          (fun x y => decide (x • F.generator (description n) = y))
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) false true u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) :=
  discreteLogGame_schnorrNIZKPiExtractorCore true machine c e keyC keyD width description n hm

/-- Exact `discreteLogGame` equality for `schnorrNIZKSimExtPiExtractor` (witness-free simulation-
extractability mode): for every machine, coin-budget parameters, width schedule with
`2 ^ width n ≤ F.order (description n)`, and deterministic description schedule `description`, the
discrete-logarithm game of `schnorrNIZKSimExtPiExtractor` equals the `oneWayGame` of
`fiatShamirNIZKSimExtract` at `schnorrOptSigma` with `schnorrOptSampledSimulate` and unconditional
`valid := fun _ _ => true` (projecting the witness coordinate and defaulting `none` to `0`) with
zero approximation error. -/
theorem discreteLogGame_schnorrNIZKSimExtPiExtractor {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ)
    [Fintype (F.Carrier (description n))]
    (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKSimExtPiExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => (fiatShamirNIZKSimExtract (F.schnorrOptSigma (description n) hm)
          (F.schnorrOptSampledSimulate n (description n))
          (F.schnorrOptExtract (description n) hm)
          (fun _ _ => true)
          (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) false false u)
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).map
            (fun r => (r.map Prod.snd).getD 0)) :=
  discreteLogGame_schnorrNIZKPiExtractorCore false machine c e keyC keyD width description n hm

/-! ### Native-to-ideal statistical transport and Jensen averaging -/

/-- Polynomial upper bound on encoded group elements `(F.encode (description n) u).length` when
`description` has polynomially bounded encoded description length. -/
private theorem exists_encode_length_bound (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length) :
    ∃ keyC keyD : ℕ, ∀ n (u : F.Carrier (description n)),
      (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨cE, dE, henc⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  obtain ⟨keyC, keyD, hpoly⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => cE * ((F.encDesc (description n)).length + 1) ^ dE by
      fun_prop)
  exact ⟨keyC, keyD, fun n u => (henc (description n) u).trans (hpoly n)⟩

private theorem closeTo_runWith_schnorrNIZKRealHandler (d : F.Desc) (n m : ℕ)
    {α : Type} {prog : OracleComp RawWordSpec α} {B : ℕ} (hB : IsQueryBounded prog B)
    (state : List ((F.Carrier d × Option (F.Carrier d)) × BitString m) ×
      List (F.Carrier d × Option (F.Carrier d))) :
    CloseTo
      (OracleComp.runWith
        (F.schnorrNIZKRealHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) prog state)
      (OracleComp.runWith
        (F.schnorrNIZKRealHandler d m (PMF.uniformOfFintype (ZMod (F.order d)))) prog state)
      (B * (1 / 2 ^ n : ℝ≥0)) := by
  apply hB.closeTo_runWith
  rintro ⟨_ | _, word⟩ ⟨cache, proved⟩
  · simp only [schnorrNIZKRealHandler]
    cases F.decode d ((Decoder.bits.pair Decoder.bits).decode word).2 with
    | none => exact (CloseTo.refl _).mono zero_le
    | some y =>
      dsimp only
      split_ifs with hv
      · simpa only [Nat.cast_one, one_mul, PMF.monad_bind_eq_bind] using
          (F.closeTo_uniform_sampleExp n d).symm.bind_left _
      · exact (CloseTo.refl _).mono zero_le
  · exact (CloseTo.refl _).mono zero_le

private theorem runWith_schnorrNIZKRealHandler_ideal (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) {α : Type} (prog : OracleComp RawWordSpec α)
    (state : List ((F.Carrier d × Option (F.Carrier d)) × BitString m) ×
      List (F.Carrier d × Option (F.Carrier d))) :
    OracleComp.runWith (F.schnorrNIZKRealHandler d m (PMF.uniformOfFintype (ZMod (F.order d))))
        prog state =
      (OracleComp.interpret
        (nizkRealExtHandler (F.schnorrOptSigma d hm) (fun x y => decide (x • F.generator d = y)))
        (OracleComp.interpret (fun q => F.schnorrNIZKSimRoute d m true q.1 q.2) prog)).run
        state := by
  rw [OracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  congr 2 with q : 1
  funext ⟨cache, proved⟩
  change F.schnorrNIZKRealHandler d m _ q (cache, proved) =
    (OracleComp.interpret
      (nizkRealExtHandler (F.schnorrOptSigma d hm) (fun x y => decide (x • F.generator d = y)))
      (F.schnorrNIZKSimRoute d m true q.1 q.2)).run (cache, proved)
  rcases q with ⟨_ | _, word⟩
  · simp only [schnorrNIZKRealHandler, schnorrNIZKSimRoute, ↓reduceIte]
    cases F.decode d ((Decoder.bits.pair Decoder.bits).decode word).2 with
    | none => rw [OracleComp.interpret_pure]; rfl
    | some y =>
      dsimp only
      rw [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map,
        show (if true then (Decoder.bits.pair Decoder.bits).decode word else ([], word)) =
          (Decoder.bits.pair Decoder.bits).decode word from rfl]
      split_ifs with hv
      · simp only [nizkRealExtHandler, hv, ite_true, fiatShamirNIZKProve, schnorrOptSigma,
          schnorrBitSigma, schnorr, linear, challengeEmbedding, LinearMap.toSpanSingleton_apply,
          interp_norm, pmf_norm, smul_eq_mul]
        simp only [StateT.run, pmf_norm]
        rfl
      · simp [nizkRealExtHandler, StateT.run, hv]
  · simp only [schnorrNIZKRealHandler, schnorrNIZKHashHandler, schnorrNIZKSimRoute]
    cases F.decodeNIZKPoint d word with
    | none => rw [OracleComp.interpret_pure]; simp
    | some yt =>
      dsimp only
      rw [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map]
      simp only [nizkRealExtHandler, StateT.run, PMF.monad_map_eq_map, PMF.map_comp,
        Function.comp_def]

private theorem runWith_schnorrNIZKSimHandler (n : ℕ) (d : F.Desc) {m : ℕ}
    {α : Type} (prog : OracleComp RawWordSpec α)
    (state : List ((F.Carrier d × Option (F.Carrier d)) × BitString m) ×
      List (F.Carrier d × Option (F.Carrier d))) :
    OracleComp.runWith
        (F.schnorrNIZKSimHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) prog state =
      (OracleComp.interpret
        (nizkSimExtHandler (F.schnorrOptSampledSimulate n d (m := m))
          (fun (_ : ZMod (F.order d)) _ => true))
        (OracleComp.interpret (fun q => F.schnorrNIZKSimRoute d m false q.1 q.2) prog)).run
        state := by
  rw [OracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  congr 2 with q : 1
  funext ⟨cache, proved⟩
  change F.schnorrNIZKSimHandler d m _ q (cache, proved) =
    (OracleComp.interpret
      (nizkSimExtHandler (F.schnorrOptSampledSimulate n d (m := m))
        (fun (_ : ZMod (F.order d)) _ => true))
      (F.schnorrNIZKSimRoute d m false q.1 q.2)).run (cache, proved)
  rcases q with ⟨_ | _, word⟩
  · simp only [schnorrNIZKSimHandler, schnorrNIZKSimRoute, Bool.false_eq_true, ↓reduceIte]
    cases F.decode d word with
    | none => rw [OracleComp.interpret_pure]; rfl
    | some y =>
      dsimp only
      rw [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map]
      simp only [nizkSimExtHandler, ↓reduceIte, nizkSimProve, schnorrOptSampledSimulate, StateT.run,
        pmf_norm]
  · simp only [schnorrNIZKSimHandler, schnorrNIZKHashHandler, schnorrNIZKSimRoute]
    cases F.decodeNIZKPoint d word with
    | none => rw [OracleComp.interpret_pure]; simp
    | some yt =>
      dsimp only
      rw [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map]
      simp only [nizkSimExtHandler, StateT.run, PMF.monad_map_eq_map, PMF.map_comp,
        Function.comp_def]

private theorem game_bind_schnorrKeyGen_le_add_sqrt {d : F.Desc}
    (G H : F.Carrier d → Game) (c k : ℝ) (hk : 0 ≤ k)
    (hle : ∀ u : F.Carrier d,
      (Game.succProbability (G u) : ℝ) ≤ c + √(k * (Game.succProbability (H u) : ℝ))) :
    (Game.succProbability
        ((schnorrKeyGen (F.generator d)).bind fun (p : ZMod (F.order d) × F.Carrier d) =>
          G p.2) : ℝ) ≤
      c + √(k * (Game.succProbability
        ((schnorrKeyGen (F.generator d)).bind fun (p : ZMod (F.order d) × F.Carrier d) =>
          H p.2) : ℝ)) := by
  let p := PMF.uniformOfFintype (ZMod (F.order d))
  have hexp (K : F.Carrier d → Game) :
      (Game.succProbability
          ((schnorrKeyGen (F.generator d)).bind fun (q : ZMod (F.order d) × F.Carrier d) =>
            K q.2) : ℝ) =
        ∑ α : ZMod (F.order d),
          (p α).toReal * (Game.succProbability (K (α • F.generator d)) : ℝ) := by
    simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, schnorrKeyGen,
      PMF.bind_map, PMF.bind_apply, tsum_fintype]
    rw [ENNReal.toReal_sum fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
  rw [hexp G, hexp H]
  have haff : ∑ α, (p α).toReal * (Game.succProbability (G (α • F.generator d)) : ℝ) ≤
      c + √k * ∑ α, (p α).toReal * √(Game.succProbability (H (α • F.generator d)) : ℝ) :=
    Probability.PMF.sum_le_affine p fun α => by
      simpa only [Real.sqrt_mul hk] using hle (α • F.generator d)
  have hjensen : ∑ α, (p α).toReal * √(Game.succProbability (H (α • F.generator d)) : ℝ) ≤
      √(∑ α, (p α).toReal * (Game.succProbability (H (α • F.generator d)) : ℝ)) := by
    have hsq := Probability.PMF.sq_tsum_le_tsum_sq p
      (g := fun α => √(Game.succProbability (H (α • F.generator d)) : ℝ))
      (fun _ => Real.sqrt_nonneg _)
      (fun α => Real.sqrt_le_one.mpr (NNReal.coe_le_one.mpr (Game.succProbability_le_one _)))
    simp only [tsum_fintype, Real.sq_sqrt (NNReal.coe_nonneg _)] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  calc _ ≤ c + √k * ∑ α, (p α).toReal * √(Game.succProbability (H (α • F.generator d)) : ℝ) := haff
    _ ≤ c + √k * √(∑ α, (p α).toReal * (Game.succProbability (H (α • F.generator d)) : ℝ)) := by
        gcongr
    _ = _ := by rw [← Real.sqrt_mul hk]

private theorem succProbability_simExtractGame_le_oneWay (d : F.Desc)
    (admissible : F.Carrier d → F.Carrier d → Bool)
    (ext : F.Carrier d → PMF (Option (F.Carrier d × ZMod (F.order d))))
    (hmsg : ∀ u y w, some (y, w) ∈ (ext u).support → admissible u y = true → y = u) :
    Game.succProbability
        ((schnorrKeyGen (F.generator d)).bind fun (p : ZMod (F.order d) × F.Carrier d) =>
          fiatShamirNIZKSimExtractGame (fun α y => α • F.generator d = y) (admissible p.2)
            (ext p.2)) ≤
      Game.succProbability (oneWayGame (schnorrKeyGen (F.generator d))
        (fun α u => α • F.generator d = u)
        (fun u => (ext u).map fun r => (r.map Prod.snd).getD 0)) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [oneWayGame, fiatShamirNIZKSimExtractGame, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨α, u⟩ _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun r hr => ?_
  rcases r with _ | ⟨y, w⟩
  · simp
  · by_cases hadm : admissible u y = true
    · have hyu := hmsg u y w hr hadm
      subst hyu
      simp [hadm]
    · simp [hadm]

/-! ### Asymptotic security steps under `F.DiscreteLog` -/

private theorem runWith_savedCoins_decode {k : ℕ} {Control Store : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (oracle : Bool × List Bool → StateT Store PMF (List Bool)) (pk : List Bool) (init : Store)
    (comp : FunctionOracleComp Bool (List Bool × List Bool))
    (hpk : pk.length ≤ keyC * (n + 1) ^ keyD)
    (hrun : ProbOracleComp.runWith oracle (encProd encBits encBits <$> comp) init =
      (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
        ProbOracleComp.runWith oracle
          (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
            (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
            (encProd encUnary encBits (n, pk))) init) :
    ProbOracleComp.runWith oracle comp init =
      (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
        OracleComp.runWith oracle
          (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec)
            (op, word)) c e keyC keyD (n, pk, coins)) init := by
  have h := congrArg (PMF.map (Prod.map (Decoder.bits.pair Decoder.bits).decode id)) hrun
  simp only [PMF.map_bind, ← ProbOracleComp.runWith_map, Functor.map_map, Decoder.decode_enc,
    id_map'] at h
  rw [h]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [← ROMSignature.runWith_savedWordReplay machine c e keyC keyD (n, pk, coins) oracle init]
  simp only [savedWordReplay, savedRawWordReplay, hpk, ite_true]

private noncomputable def schnorrNativeRealExtPost (d : F.Desc) (m : ℕ) (decodeOuter : Bool)
    (pk : List Bool)
    (res : (List Bool × List Bool) ×
      (List ((F.Carrier d × Option (F.Carrier d)) × BitString m) ×
        List (F.Carrier d × Option (F.Carrier d)))) : Game :=
  let ((a, b), (cache, proved)) := res
  if decodeOuter then
    let (tW, zW) := (Decoder.bits.pair Decoder.bits).decode b
    match F.decode d a, F.decode d tW with
    | some y, some t =>
      (ROMSignature.oracle (BitString m) (y, some t) cache).bind fun (ch, _) =>
        PMF.pure ((a == pk) && F.encodeSchnorrVerify d a tW (List.ofFn ch) zW &&
          !proved.contains (y, some t))
    | _, _ => PMF.pure false
  else
    match F.decode d pk, F.decode d a with
    | some u, some t =>
      (ROMSignature.oracle (BitString m) (u, some t) cache).bind fun (ch, _) =>
        PMF.pure (F.encodeSchnorrVerify d pk a (List.ofFn ch) b && !proved.contains (u, some t))
    | _, _ => PMF.pure false

private theorem post_schnorrNativeNIZKExt_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (decodeOuter checkWitness : Bool)
    (handler : (q : (ZMod (F.order d) × F.Carrier d) ⊕ (F.Carrier d × Option (F.Carrier d))) →
      StateT (List ((F.Carrier d × Option (F.Carrier d)) × BitString m) ×
        List (F.Carrier d × Option (F.Carrier d))) PMF
        (NIZKDistinguisherSpec (ZMod (F.order d)) (F.Carrier d) (Option (F.Carrier d))
          (BitString m) (ZMod (F.order d)) q))
    (u : F.Carrier d) (coins : List Bool) :
    let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
      savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, F.encode d u, coins)
    ((OracleComp.interpret handler
      (OracleComp.interpret (fun q => F.schnorrNIZKSimRoute d m checkWitness q.1 q.2) rawProg)).run
        ([], [])).bind (schnorrNativeRealExtPost d m decodeOuter (F.encode d u)) =
    ((OracleComp.interpret handler
      (F.decodeNIZKOutput d decodeOuter u <$>
        savedWordReplay machine (F.schnorrNIZKSimRoute d m checkWitness) c e keyC keyD
          (n, F.encode d u, coins))).run ([], [])).bind fun ((y, prf), (cache, proved)) =>
        ((OracleComp.interpret (ROMSignature.oracle (BitString m))
          (fiatShamirNIZKVerify (F.schnorrOptSigma d hm) y prf)).run cache).bind
            fun (acc, _) =>
              PMF.pure ((if decodeOuter then decide (y = u) else true) && acc &&
                !@List.contains _ instBEqOfDecidableEq proved (y, prf.1)) := by
  dsimp only
  conv_rhs =>
    rw [savedWordReplay_eq_interpret, OracleComp.interpret_map, StateT.run_map,
      PMF.monad_map_eq_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ((a, b), (cache, proved)) => ?_)
  simp only [schnorrNativeRealExtPost, decodeNIZKOutput, fiatShamirNIZKVerify,
    OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map,
    PMF.bind_map, Function.comp_def]
  have hct (pt : F.Carrier d × Option (F.Carrier d)) :
      proved.contains pt = @List.contains _ instBEqOfDecidableEq proved pt :=
    Bool.eq_iff_iff.mpr (by simp)
  cases decodeOuter with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, F.decode_encode, Bool.true_and]
    cases ht : F.decode d a with
    | none => simp [schnorrOptSigma, PMF.bind_const]
    | some t =>
      refine congrArg (PMF.bind _) (funext fun (ch, _) => congrArg PMF.pure ?_)
      rw [← hct, ← ht, F.schnorrOptSigma_verify_decode]
      simp [DecodablePrimeOrderGroupFamily.isElem, ht]
  | true =>
    simp only [↓reduceIte]
    cases hy : F.decode d a with
    | none => simp [schnorrOptSigma, PMF.bind_const]
    | some y =>
      cases ht : F.decode d ((Decoder.bits.pair Decoder.bits).decode b).1 with
      | none => simp [schnorrOptSigma, PMF.bind_const]
      | some t =>
        refine congrArg (PMF.bind _) (funext fun (ch, _) => congrArg PMF.pure ?_)
        have hyu : (F.encode d y == F.encode d u) = decide (y = u) :=
          Bool.eq_iff_iff.mpr (by simp [(F.encode_injective d).eq_iff])
        rw [← hct, ← ht, F.schnorrOptSigma_verify_decode, F.encode_eq_of_decode_eq_some hy, hyu]
        simp [DecodablePrimeOrderGroupFamily.isElem, ht]

/-- Shared native-to-ideal statistical transport for both `schnorrNativeNIZKRealExtGameOn`
(`decodeOuter = true`) and `schnorrNativeNIZKRealExtGame` (`decodeOuter = false`). -/
private theorem closeTo_schnorrNativeNIZKRealExt {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (decodeOuter : Bool)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hkey : ∀ u : F.Carrier d, (F.encode d u).length ≤ keyC * (n + 1) ^ keyD)
    (hrun : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    CloseTo
      (if decodeOuter then F.schnorrNativeNIZKRealExtGameOn n d m prover
        else F.schnorrNativeNIZKRealExtGame n d m prover)
      ((schnorrKeyGen (F.generator d)).bind fun (p : ZMod (F.order d) × F.Carrier d) =>
        fiatShamirNIZKRealExtGameOn (fun y => if decodeOuter then decide (y = p.2) else true)
          (F.schnorrOptSigma d hm) (fun x y => decide (x • F.generator d = y))
          (F.schnorrNIZKSimProver machine c e keyC keyD n d m decodeOuter true p.2))
      (((savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  rw [show (if decodeOuter then F.schnorrNativeNIZKRealExtGameOn n d m prover
      else F.schnorrNativeNIZKRealExtGame n d m prover) =
    (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun (pk, _) =>
      (ProbOracleComp.runWith
        (F.schnorrNIZKRealHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
        (prover pk) ([], [])).bind (schnorrNativeRealExtPost d m decodeOuter pk) from by
      cases decodeOuter <;> rfl]
  refine (((F.closeTo_schnorrSigKeyGen n d).symm.bind_left _).trans
    (show CloseTo _ _ (savedCoinBudget c e keyC keyD n * (1 / 2 ^ n : ℝ≥0)) from ?_)).mono
    (le_of_eq (by push_cast; rw [add_mul, one_mul, add_comm]))
  simp only [schnorrIdealKeyGen, schnorrKeyGen, fiatShamirNIZKRealExtGameOn, schnorrNIZKSimProver,
    pmf_norm]
  peel_binds α
  let u := α • F.generator d
  rw [runWith_savedCoins_decode machine c e keyC keyD n _ (F.encode d u) ([], [])
      (prover (F.encode d u)) (hkey u) (hrun (F.encode d u) (hkey u) _ _ _), PMF.bind_bind]
  peel_binds coins
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => IsCostBounded.query _) c e keyC keyD n (F.encode d u) coins
  have hcloseRun := closeTo_runWith_schnorrNIZKRealHandler d n m hR ([], [])
  rw [runWith_schnorrNIZKRealHandler_ideal d hm] at hcloseRun
  have hbound := hcloseRun.bind_left (schnorrNativeRealExtPost d m decodeOuter (F.encode d u))
  rwa [post_schnorrNativeNIZKExt_eq machine c e keyC keyD n d hm decodeOuter true _ u coins] at
    hbound

/-- Shared native-to-ideal statistical transport for both `schnorrNativeNIZKSimExtGameOn`
(`decodeOuter = true`) and `schnorrNativeNIZKSimExtGame` (`decodeOuter = false`), paying only the
`1 / 2 ^ n` key-sampling distance because `schnorrNIZKSimHandler` matches `nizkSimExtHandler` with
`schnorrOptSampledSimulate` and `valid := fun _ _ => true` identically. -/
private theorem closeTo_schnorrNativeNIZKSimExt {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (decodeOuter : Bool)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hkey : ∀ u : F.Carrier d, (F.encode d u).length ≤ keyC * (n + 1) ^ keyD)
    (hrun : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    CloseTo
      (if decodeOuter then F.schnorrNativeNIZKSimExtGameOn n d m prover
        else F.schnorrNativeNIZKSimExtGame n d m prover)
      ((schnorrKeyGen (F.generator d)).bind fun (p : ZMod (F.order d) × F.Carrier d) =>
        fiatShamirNIZKSimExtGameOn (fun y => if decodeOuter then decide (y = p.2) else true)
          (F.schnorrOptSigma d hm) (F.schnorrOptSampledSimulate n d (m := m))
          (fun (_ : ZMod (F.order d)) _ => true)
          (F.schnorrNIZKSimProver machine c e keyC keyD n d m decodeOuter false p.2))
      (1 / 2 ^ n : ℝ≥0) := by
  rw [show (if decodeOuter then F.schnorrNativeNIZKSimExtGameOn n d m prover
      else F.schnorrNativeNIZKSimExtGame n d m prover) =
    (ProbComp.eval (F.schnorrSigKeyGen n d)).bind fun (pk, _) =>
      (ProbOracleComp.runWith
        (F.schnorrNIZKSimHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
        (prover pk) ([], [])).bind (schnorrNativeRealExtPost d m decodeOuter pk) from by
      cases decodeOuter <;> rfl]
  have hkeyClose := (F.closeTo_schnorrSigKeyGen n d).symm.bind_left fun (pk, _) =>
    (ProbOracleComp.runWith
      (F.schnorrNIZKSimHandler d m ((ProbComp.eval (F.sampleExp n d)).map Nat.cast))
      (prover pk) ([], [])).bind (schnorrNativeRealExtPost d m decodeOuter pk)
  convert hkeyClose using 1
  symm
  simp only [schnorrIdealKeyGen, schnorrKeyGen, fiatShamirNIZKSimExtGameOn, schnorrNIZKSimProver,
    pmf_norm]
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  let u := α • F.generator d
  rw [runWith_savedCoins_decode machine c e keyC keyD n _ (F.encode d u) ([], [])
      (prover (F.encode d u)) (hkey u) (hrun (F.encode d u) (hkey u) _ _ _), PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [runWith_schnorrNIZKSimHandler n d]
  exact post_schnorrNativeNIZKExt_eq machine c e keyC keyD n d hm decodeOuter false _ u coins

private theorem realExt_bound_step {G_nat G_id G_ext G_dl : Game} {B n m q : ℕ}
    (hmq : 2 ^ m ≤ q)
    (hclose : CloseTo G_nat G_id ((((B + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0))))
    (havg : (Game.succProbability G_id : ℝ) ≤
      B * (B + B) / q + B / 2 ^ n + (B + 1) / 2 ^ m +
        √((B + 1) * (Game.succProbability G_ext : ℝ)))
    (hmono : Game.succProbability G_ext ≤ Game.succProbability G_dl) :
    (Game.succProbability G_nat : ℝ) ≤
      B * (B + B) / 2 ^ m + B / 2 ^ n + (B + 1) / 2 ^ m +
        √((B + 1) * Game.succProbability G_dl) + (B + 1) / 2 ^ n := by
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hq : (B * (B + B) : ℝ) / q ≤ (B * (B + B) : ℝ) / 2 ^ m :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hmq)
  have hsqrt : √((B + 1 : ℝ) * (Game.succProbability G_ext : ℝ)) ≤
      √((B + 1 : ℝ) * (Game.succProbability G_dl : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hmono) (by positivity))
  have hδ : ((((B + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) = (B + 1 : ℝ) / 2 ^ n := by
    push_cast; ring
  rw [hδ] at hworld
  linarith

private theorem msg_of_mem_support_simExtract {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) [Fintype (F.Carrier d)] {m : ℕ} (hm : 2 ^ m ≤ F.order d) (checkWitness : Bool)
    (valid : ZMod (F.order d) → F.Carrier d → Bool) (u y : F.Carrier d) (w : ZMod (F.order d))
    (hr : some (y, w) ∈ (fiatShamirNIZKSimExtract (F.schnorrOptSigma d hm)
      (F.schnorrOptSampledSimulate n d) (F.schnorrOptExtract d hm) valid
      (F.schnorrNIZKSimProver machine c e keyC keyD n d m false checkWitness u)
      (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)).support) :
    y = u := by
  supp_cases hr [fiatShamirNIZKSimExtract, fiatShamirNIZKSimExtractWith, Probability.Forking.fork]
    with ⟨res, ⟨s, -, ans, ans', htap⟩, heq⟩
  rcases res with _ | ⟨j, ⟨⟨_, o⟩, _⟩, ⟨⟨_, o'⟩, _⟩⟩
  · simp at heq
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    simp only [Probability.Forking.onTapes] at htap
    generalize hfa : OracleComp.forkingAlgorithm (Classical.arbitrary _) _ _ s ans = fa at htap
    rcases fa with ⟨_ | j₀, ⟨_, out⟩, _⟩
    · simp at htap
    · dsimp only at htap
      split_ifs at htap
      simp only [Option.some.injEq, Prod.mk.injEq] at htap
      obtain ⟨-, ⟨⟨-, rfl⟩, -⟩, -⟩ := htap
      simp only [OracleComp.forkingAlgorithm, simForkingProg, ForkingReduction.program,
        schnorrNIZKSimProver, OracleComp.runWithAnswers_bind, OracleComp.interpret_map,
        StateT.run_map, OracleComp.runWithAnswers_map] at hfa
      generalize OracleComp.runWithAnswers (Classical.arbitrary _) _ (List.ofFn ans) = r at hfa
      rcases r with ⟨⟨_, st⟩, _⟩
      simp only [decodeNIZKOutput, Bool.false_eq_true, ↓reduceIte, ForkingReduction.finish,
        FiatShamirNIZK.check] at hfa
      split at hfa <;>
        (simp only [OracleComp.runWithAnswers_pure, OracleComp.runWithAnswers_map_query,
          ForkingReduction.verdict, Prod.mk.injEq] at hfa
         obtain ⟨-, ⟨-, ho⟩, -⟩ := hfa
         exact (congrArg ForkingReduction.Outcome.message ho).symm)

private theorem negligible_of_realExt_step (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} {G_nat G_dl : ℕ → Game}
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (hbreak : Negligible fun n => Game.succProbability (G_dl n))
    (hbound : ∀ n,
      (Game.succProbability (G_nat n) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        savedCoinBudget c e keyC keyD n / 2 ^ n +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) * Game.succProbability (G_dl n)) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ n) :
    Negligible fun n => Game.succProbability (G_nat n) := by
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  negligible using hbound

/-- Quantitative single-parameter concrete witness-gated real-prove extraction bound for
`schnorrNativeNIZKRealExtGameOn`: for any saved-coin machine realization `(machine, c, e, keyC,
keyD)` matching `prover` on `pk` words of length at most `keyC * (n + 1) ^ keyD` (covering all
encoded elements of `F.Carrier (description n)`), the prover's winning probability in
`schnorrNativeNIZKRealExtGameOn` at parameter `n` is bounded explicitly in terms of
`savedCoinBudget c e keyC keyD n`, `width n`, `n`, and the discrete-logarithm winning probability
of `schnorrNIZKSimExtractor`. For witness-free simulation-extractability, see
`succProbability_schnorrNativeNIZKSimExtGameOn_bound`. -/
theorem succProbability_schnorrNativeNIZKRealExtGameOn_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) (hm : 2 ^ width n ≤ F.order (description n))
    (hkey : ∀ u : F.Carrier (description n),
      (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    (Game.succProbability
      (F.schnorrNativeNIZKRealExtGameOn n (description n) (width n) prover) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        savedCoinBudget c e keyC keyD n / 2 ^ n +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKSimExtractor machine c e keyC keyD width) n)) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ n := by
  let d := description n; let m := width n; let B := savedCoinBudget c e keyC keyD n
  let ext := fun u => fiatShamirNIZKSimExtractWith (F.schnorrOptSigma d hm)
    (F.schnorrOptSampledSimCoinSource n d m) (F.schnorrOptExtract d hm)
    (fun x y => decide (x • F.generator d = y)) (fun y => decide (y = u))
    (F.schnorrNIZKSimProver machine c e keyC keyD n d m true true u) B B
  have hclose := closeTo_schnorrNativeNIZKRealExt machine c e keyC keyD n d hm true
    prover hkey hsaved
  simp only [↓reduceIte] at hclose
  have havg := game_bind_schnorrKeyGen_le_add_sqrt (d := d)
    (fun u => fiatShamirNIZKRealExtGameOn (fun y => decide (y = u)) (F.schnorrOptSigma d hm)
      (fun x y => decide (x • F.generator d = y))
      (F.schnorrNIZKSimProver machine c e keyC keyD n d m true true u))
    (fun u => fiatShamirNIZKSimExtractGame (fun α y => α • F.generator d = y)
      (fun y => decide (y = u)) (ext u))
    (B * (B + B) / F.order d + B / 2 ^ n + (B + 1) / 2 ^ m) (B + 1) (by positivity) fun u => by
      simpa only [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow,
        NNReal.coe_natCast, NNReal.coe_ofNat, ← div_eq_mul_inv, mul_one_div,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
        succProbability_fiatShamirNIZKRealExtGameOn_le_of_closeTo
          (fun _ _ hv => of_decide_eq_true hv) (F.schnorrOptSigma_specialSoundness d hm)
          (F.schnorrOptSigma_specialHVZK d hm)
          (F.schnorrOptSigma_unpredictableCommitments d hm)
          (fun _ y _ => F.closeTo_simulateConversation_schnorrOptSampledSimulate n d hm y)
          (F.schnorrOptSampledSimCoinSource n d m) (fun y => decide (y = u))
          (F.callBounded_schnorrNIZKSimProver machine c e keyC keyD n d m true true u)
  have hmono := succProbability_simExtractGame_le_oneWay d (fun u y => decide (y = u)) ext
    (fun u y _ _ hadm => of_decide_eq_true hadm)
  rw [← discreteLogGame_schnorrNIZKSimExtractor machine c e keyC keyD width description n
    hm] at hmono
  exact realExt_bound_step hm hclose havg hmono

/-- Asymptotic witness-gated real-prove extraction step for Schnorr Fiat–Shamir NIZK on the target
statement (`schnorrNativeNIZKRealExtGameOn`, certified via `schnorrNIZKSimExtractor` and
`fiatShamirNIZKSimExtractWith`; derived from [BonehShoup2023], Sections 20.3.4–20.3.5, and
[BellareNeven2006], Lemma 1, rather than a standalone cited theorem in [BonehShoup2023] or a
registered results-inventory entry). Because `schnorrNativeNIZKRealExtGameOn` discards `sk` and
gates prove queries on caller-supplied valid witnesses `(x, y)` on a non-programmable random
oracle, this is witness-gated real-prove extraction rather than witness-free adaptive
simulation-extractability; see `DiscreteLog.negligible_schnorrNativeNIZKSimExtGameOn` for the
witness-free programmable-ROM simulator-oracle headline. -/
theorem DiscreteLog.negligible_schnorrNativeNIZKRealExtGameOn {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {prover : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprover : IsOraclePPT (encProd encBits encBits) prover) :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKRealExtGameOn n (description n) (width n) (prover n)) := by
  obtain ⟨keyC, keyD, hkey⟩ := exists_encode_length_bound description hdescription
  obtain ⟨k, Control, _, machine, c, e, -, -, hrun⟩ :=
    hprover.exists_savedCoins_of_length_le keyC keyD
  refine negligible_of_realExt_step c e keyC keyD hchallenge
    (hDL (F.schnorrNIZKSimExtractor machine c e keyC keyD width)
      (F.isPPTOn_schnorrNIZKSimExtractor machine c e keyC keyD hwidth)) fun n => ?_
  exact F.succProbability_schnorrNativeNIZKRealExtGameOn_bound machine c e keyC keyD description
    width (prover n) n (hwq n) (hkey n) (hrun n)

/-- Quantitative single-parameter concrete witness-gated real-prove extraction bound for
`schnorrNativeNIZKRealExtGame`: for any saved-coin machine realization `(machine, c, e, keyC,
keyD)` matching `prover` on `pk` words of length at most `keyC * (n + 1) ^ keyD` (covering all
encoded elements of `F.Carrier (description n)`), the prover's winning probability in
`schnorrNativeNIZKRealExtGame` at parameter `n` is bounded explicitly in terms of
`savedCoinBudget c e keyC keyD n`, `width n`, `n`, and the discrete-logarithm winning probability
of `schnorrNIZKSimPiExtractor`. For witness-free simulation-extractability, see
`succProbability_schnorrNativeNIZKSimExtGame_bound`. -/
theorem succProbability_schnorrNativeNIZKRealExtGame_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) (hm : 2 ^ width n ≤ F.order (description n))
    (hkey : ∀ u : F.Carrier (description n),
      (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    (Game.succProbability
      (F.schnorrNativeNIZKRealExtGame n (description n) (width n) prover) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) / 2 ^ width n +
        savedCoinBudget c e keyC keyD n / 2 ^ n +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKSimPiExtractor machine c e keyC keyD width) n)) +
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ n := by
  let d := description n; let m := width n; let B := savedCoinBudget c e keyC keyD n
  let _ : Fintype (F.Carrier d) := Fintype.ofBijective _ (F.smul_generator_bijective d)
  let prov := F.schnorrNIZKSimProver machine c e keyC keyD n d m false true
  let ext := fun u => fiatShamirNIZKSimExtract (F.schnorrOptSigma d hm)
    (F.schnorrOptSampledSimulate n d) (F.schnorrOptExtract d hm)
    (fun x y => decide (x • F.generator d = y)) (prov u) B B
  have hclose := closeTo_schnorrNativeNIZKRealExt machine c e keyC keyD n d hm false
    prover hkey hsaved
  simp only [Bool.false_eq_true, ↓reduceIte] at hclose
  have havg := game_bind_schnorrKeyGen_le_add_sqrt (d := d)
    (fun u => fiatShamirNIZKRealExtGame (F.schnorrOptSigma d hm)
      (fun x y => decide (x • F.generator d = y)) (prov u))
    (fun u => fiatShamirNIZKSimExtractGame (fun α y => α • F.generator d = y) (fun _ => true)
      (ext u))
    (B * (B + B) / F.order d + B / 2 ^ n + (B + 1) / 2 ^ m) (B + 1) (by positivity) fun u => by
      simpa only [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow,
        NNReal.coe_natCast, NNReal.coe_ofNat, ← div_eq_mul_inv, mul_one_div,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
        succProbability_fiatShamirNIZKRealExtGame_le_of_closeTo
          (fun _ _ hv => of_decide_eq_true hv) (F.schnorrOptSigma_specialSoundness d hm)
          (F.schnorrOptSigma_specialHVZK d hm)
          (F.schnorrOptSigma_unpredictableCommitments d hm)
          (fun _ y _ => F.closeTo_simulateConversation_schnorrOptSampledSimulate n d hm y)
          (F.callBounded_schnorrNIZKSimProver machine c e keyC keyD n d m false true u)
  have hmono := succProbability_simExtractGame_le_oneWay d (fun _ _ => true) ext
    (fun u y w hr _ => msg_of_mem_support_simExtract machine c e keyC keyD n d hm true _ u y w hr)
  rw [← discreteLogGame_schnorrNIZKSimPiExtractor machine c e keyC keyD width description n
    hm] at hmono
  exact realExt_bound_step hm hclose havg hmono

/-- Asymptotic witness-gated real-prove extraction step for Schnorr Fiat–Shamir NIZK via lazy
two-pass `PMF.pi` simulation (`schnorrNativeNIZKRealExtGame`, certified via
`schnorrNIZKSimPiExtractor` and `fiatShamirNIZKSimExtract`; derived from [BonehShoup2023], Sections
20.3.4–20.3.5, and [BellareNeven2006], Lemma 1, rather than a standalone cited theorem in
[BonehShoup2023] or a registered results-inventory entry). Because `schnorrNativeNIZKRealExtGame`
discards `sk` and gates prove queries on caller-supplied valid witnesses `(x, y)` on a
non-programmable random oracle, this is witness-gated real-prove extraction rather than
witness-free adaptive simulation-extractability; see
`DiscreteLog.negligible_schnorrNativeNIZKSimExtGame` for the witness-free programmable-ROM
simulator-oracle headline. -/
theorem DiscreteLog.negligible_schnorrNativeNIZKRealExtGame {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {prover : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprover : IsOraclePPT (encProd encBits encBits) prover) :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKRealExtGame n (description n) (width n) (prover n)) := by
  obtain ⟨keyC, keyD, hkey⟩ := exists_encode_length_bound description hdescription
  obtain ⟨k, Control, _, machine, c, e, -, -, hrun⟩ :=
    hprover.exists_savedCoins_of_length_le keyC keyD
  refine negligible_of_realExt_step c e keyC keyD hchallenge
    (hDL (F.schnorrNIZKSimPiExtractor machine c e keyC keyD width)
      (F.isPPTOn_schnorrNIZKSimPiExtractor machine c e keyC keyD hwidth)) fun n => ?_
  exact F.succProbability_schnorrNativeNIZKRealExtGame_bound machine c e keyC keyD description
    width (prover n) n (hwq n) (hkey n) (hrun n)

private theorem simExt_bound_step {G_nat G_id G_ext G_dl : Game} {B n m : ℕ}
    (hclose : CloseTo G_nat G_id (1 / 2 ^ n : ℝ≥0))
    (havg : (Game.succProbability G_id : ℝ) ≤
      (B + 1) / 2 ^ m + √((B + 1) * (Game.succProbability G_ext : ℝ)))
    (hmono : Game.succProbability G_ext ≤ Game.succProbability G_dl) :
    (Game.succProbability G_nat : ℝ) ≤
      (B + 1) / 2 ^ m + √((B + 1) * Game.succProbability G_dl) + 1 / 2 ^ n := by
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hsqrt : √((B + 1 : ℝ) * (Game.succProbability G_ext : ℝ)) ≤
      √((B + 1 : ℝ) * (Game.succProbability G_dl : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hmono) (by positivity))
  have hδ : ((1 / 2 ^ n : ℝ≥0) : ℝ) = 1 / 2 ^ n := by push_cast; rfl
  rw [hδ] at hworld
  linarith

private theorem negligible_of_simExt_step (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} {G_nat G_dl : ℕ → Game}
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (hbreak : Negligible fun n => Game.succProbability (G_dl n))
    (hbound : ∀ n,
      (Game.succProbability (G_nat n) : ℝ) ≤
        (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) * Game.succProbability (G_dl n)) +
        1 / 2 ^ n) :
    Negligible fun n => Game.succProbability (G_nat n) := by
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  negligible using hbound

/-- Quantitative single-parameter concrete witness-free adaptive simulation-extractability bound
for `schnorrNativeNIZKSimExtGameOn`: against the witness-free programmable-ROM simulator oracle
`schnorrNIZKSimHandler` (taking canonical statement words alone, including `pk`), any saved-coin
machine realization `(machine, c, e, keyC, keyD)` matching `prover` on `pk` words of length at most
`keyC * (n + 1) ^ keyD` wins with probability at most `(B + 1) / 2 ^ m + √((B + 1) * ε_dl) +
1 / 2 ^ n`, where `ε_dl` is the discrete-logarithm winning probability of
`schnorrNIZKSimExtExtractor`. -/
theorem succProbability_schnorrNativeNIZKSimExtGameOn_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) (hm : 2 ^ width n ≤ F.order (description n))
    (hkey : ∀ u : F.Carrier (description n),
      (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    (Game.succProbability
      (F.schnorrNativeNIZKSimExtGameOn n (description n) (width n) prover) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKSimExtExtractor machine c e keyC keyD width) n)) +
        1 / 2 ^ n := by
  let d := description n; let m := width n; let B := savedCoinBudget c e keyC keyD n
  let ext := fun u => fiatShamirNIZKSimExtractWith (F.schnorrOptSigma d hm)
    (F.schnorrOptSampledSimCoinSource n d m) (F.schnorrOptExtract d hm)
    (fun _ _ => true) (fun y => decide (y = u))
    (F.schnorrNIZKSimProver machine c e keyC keyD n d m true false u) B B
  have hclose := closeTo_schnorrNativeNIZKSimExt machine c e keyC keyD n d hm true
    prover hkey hsaved
  simp only [↓reduceIte] at hclose
  have havg := game_bind_schnorrKeyGen_le_add_sqrt (d := d)
    (fun u => fiatShamirNIZKSimExtGameOn (fun y => decide (y = u)) (F.schnorrOptSigma d hm)
      (F.schnorrOptSampledSimulate n d (m := m)) (fun (_ : ZMod (F.order d)) _ => true)
      (F.schnorrNIZKSimProver machine c e keyC keyD n d m true false u))
    (fun u => fiatShamirNIZKSimExtractGame (fun α y => α • F.generator d = y)
      (fun y => decide (y = u)) (ext u))
    ((B + 1) / 2 ^ m) (B + 1) (by positivity) fun u => by
      simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat] using
        succProbability_fiatShamirNIZKSimExtGameOn_le (F.schnorrOptSigma_specialSoundness d hm)
          (F.schnorrOptSampledSimCoinSource n d m) (fun _ _ => true) (fun y => decide (y = u))
          (F.callBounded_schnorrNIZKSimProver machine c e keyC keyD n d m true false u)
  have hmono := succProbability_simExtractGame_le_oneWay d (fun u y => decide (y = u)) ext
    (fun u y _ _ hadm => of_decide_eq_true hadm)
  rw [← discreteLogGame_schnorrNIZKSimExtExtractor machine c e keyC keyD width description n
    hm] at hmono
  exact simExt_bound_step hclose havg hmono

/-- Asymptotic witness-free adaptive simulation-extractability for Schnorr Fiat–Shamir NIZK on the
target statement (`schnorrNativeNIZKSimExtGameOn`, certified via `schnorrNIZKSimExtExtractor` and
`fiatShamirNIZKSimExtractWith` at `valid := fun _ _ => true`; derived from [BonehShoup2023],
Sections 20.3.4–20.3.5, and [BellareNeven2006], Lemma 1, rather than a standalone cited theorem in
[BonehShoup2023] or a registered results-inventory entry): for a deterministic group family
`description` of polynomial encoded length and a polynomial-time challenge width `width` with
`2 ^ width n ≤ q` and negligible `1 / 2 ^ width n`, every uniform oracle-PPT adaptive word prover
given a witness-free programmable-ROM simulator oracle on canonical statements (including `pk`) and
the canonical-point hash oracle (`schnorrNIZKHashHandler`) outputs a fresh accepting proof on `pk`
with negligible probability under `F.DiscreteLog`. -/
theorem DiscreteLog.negligible_schnorrNativeNIZKSimExtGameOn {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {prover : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprover : IsOraclePPT (encProd encBits encBits) prover) :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKSimExtGameOn n (description n) (width n) (prover n)) := by
  obtain ⟨keyC, keyD, hkey⟩ := exists_encode_length_bound description hdescription
  obtain ⟨k, Control, _, machine, c, e, -, -, hrun⟩ :=
    hprover.exists_savedCoins_of_length_le keyC keyD
  refine negligible_of_simExt_step c e keyC keyD hchallenge
    (hDL (F.schnorrNIZKSimExtExtractor machine c e keyC keyD width)
      (F.isPPTOn_schnorrNIZKSimExtExtractor machine c e keyC keyD hwidth)) fun n => ?_
  exact F.succProbability_schnorrNativeNIZKSimExtGameOn_bound machine c e keyC keyD description
    width (prover n) n (hwq n) (hkey n) (hrun n)

/-- Quantitative single-parameter concrete witness-free adaptive simulation-extractability bound
for `schnorrNativeNIZKSimExtGame`: against the witness-free programmable-ROM simulator oracle
`schnorrNIZKSimHandler` (taking canonical statement words alone, including `pk`), any saved-coin
machine realization `(machine, c, e, keyC, keyD)` matching `prover` on `pk` words of length at most
`keyC * (n + 1) ^ keyD` wins with probability at most `(B + 1) / 2 ^ m + √((B + 1) * ε_dl) +
1 / 2 ^ n`, where `ε_dl` is the discrete-logarithm winning probability of
`schnorrNIZKSimExtPiExtractor`. -/
theorem succProbability_schnorrNativeNIZKSimExtGame_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (prover : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) (hm : 2 ^ width n ≤ F.order (description n))
    (hkey : ∀ u : F.Carrier (description n),
      (F.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    (Game.succProbability
      (F.schnorrNativeNIZKSimExtGame n (description n) (width n) prover) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKSimExtPiExtractor machine c e keyC keyD width) n)) +
        1 / 2 ^ n := by
  let d := description n; let m := width n; let B := savedCoinBudget c e keyC keyD n
  let _ : Fintype (F.Carrier d) := Fintype.ofBijective _ (F.smul_generator_bijective d)
  let prov := F.schnorrNIZKSimProver machine c e keyC keyD n d m false false
  let ext := fun u => fiatShamirNIZKSimExtract (F.schnorrOptSigma d hm)
    (F.schnorrOptSampledSimulate n d) (F.schnorrOptExtract d hm) (fun _ _ => true) (prov u) B B
  have hclose := closeTo_schnorrNativeNIZKSimExt machine c e keyC keyD n d hm false
    prover hkey hsaved
  simp only [Bool.false_eq_true, ↓reduceIte] at hclose
  have havg := game_bind_schnorrKeyGen_le_add_sqrt (d := d)
    (fun u => fiatShamirNIZKSimExtGame (F.schnorrOptSigma d hm)
      (F.schnorrOptSampledSimulate n d (m := m)) (fun (_ : ZMod (F.order d)) _ => true) (prov u))
    (fun u => fiatShamirNIZKSimExtractGame (fun α y => α • F.generator d = y) (fun _ => true)
      (ext u))
    ((B + 1) / 2 ^ m) (B + 1) (by positivity) fun u => by
      simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat] using
        succProbability_fiatShamirNIZKSimExtGame_le (F.schnorrOptSigma_specialSoundness d hm)
          (fun _ _ => true)
          (F.callBounded_schnorrNIZKSimProver machine c e keyC keyD n d m false false u)
  have hmono := succProbability_simExtractGame_le_oneWay d (fun _ _ => true) ext
    (fun u y w hr _ => msg_of_mem_support_simExtract machine c e keyC keyD n d hm false _ u y w hr)
  rw [← discreteLogGame_schnorrNIZKSimExtPiExtractor machine c e keyC keyD width description n
    hm] at hmono
  exact simExt_bound_step hclose havg hmono

/-- Asymptotic witness-free adaptive simulation-extractability for Schnorr Fiat–Shamir NIZK via
lazy two-pass `PMF.pi` simulation (`schnorrNativeNIZKSimExtGame`, certified via
`schnorrNIZKSimExtPiExtractor` and `fiatShamirNIZKSimExtract` at `valid := fun _ _ => true`;
derived from [BonehShoup2023], Sections 20.3.4–20.3.5, and [BellareNeven2006], Lemma 1, rather than
a standalone cited theorem in [BonehShoup2023] or a registered results-inventory entry): for a
deterministic group family `description` of polynomial encoded length and a polynomial-time
challenge width `width` with `2 ^ width n ≤ q` and negligible `1 / 2 ^ width n`, every uniform
oracle-PPT adaptive word prover given a witness-free programmable-ROM simulator oracle on canonical
statements (including `pk`) and the canonical-point hash oracle (`schnorrNIZKHashHandler`) outputs
a fresh accepting proof on `pk` with negligible probability under `F.DiscreteLog`. -/
theorem DiscreteLog.negligible_schnorrNativeNIZKSimExtGame {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {prover : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprover : IsOraclePPT (encProd encBits encBits) prover) :
    Negligible fun n => Game.succProbability
      (F.schnorrNativeNIZKSimExtGame n (description n) (width n) (prover n)) := by
  obtain ⟨keyC, keyD, hkey⟩ := exists_encode_length_bound description hdescription
  obtain ⟨k, Control, _, machine, c, e, -, -, hrun⟩ :=
    hprover.exists_savedCoins_of_length_le keyC keyD
  refine negligible_of_simExt_step c e keyC keyD hchallenge
    (hDL (F.schnorrNIZKSimExtPiExtractor machine c e keyC keyD width)
      (F.isPPTOn_schnorrNIZKSimExtPiExtractor machine c e keyC keyD hwidth)) fun n => ?_
  exact F.succProbability_schnorrNativeNIZKSimExtGame_bound machine c e keyC keyD description
    width (prover n) n (hwq n) (hkey n) (hrun n)

end Laws

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
