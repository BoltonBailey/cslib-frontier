/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrNIZK.ForkPass
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified Schnorr Fiat–Shamir NIZK two-pass extractors and fork bridge

Defines the strict-PPT sampled Schnorr simulator (`schnorrOptSampledSimulate`), its
statement-independent `SimCoinSource` (`schnorrOptSampledSimCoinSource`), the four explicit
uniform strict-PPT two-pass discrete-logarithm extractors and their `IsPPTOn` certificates, the
shared bank-matching two-pass fork bridge (`eval_schnorrNIZKTwoPass_of_banksMatch`), and
`discreteLogGame_schnorrNIZKExtractorCore`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSampledSimulate`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrOptSampledSimCoinSource`: strict-PPT sampled
  simulator law and statement-independent `SimCoinSource` for `schnorrOptSigma`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimPiExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimExtExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.schnorrNIZKSimExtPiExtractor`: uniform strict-PPT
  two-pass discrete-logarithm extractors.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKSimExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKSimPiExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKSimExtExtractor`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_schnorrNIZKSimExtPiExtractor`: uniform
  strict-PPT certificates for all four extractors.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_schnorrNIZKTwoPass_of_banksMatch`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.discreteLogGame_schnorrNIZKExtractorCore`: shared
  two-pass fork bridge and exact `discreteLogGame` equality for `decodeOuter = true`.
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM Protocols Protocols.SigmaProtocol
  Protocols.ROMSignature PrimeOrderGroupFamily
open scoped ENNReal NNReal

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Sampled simulator, `SimCoinSource`, and native coin sampler -/

/-- Strict-PPT sampled simulator law for `schnorrOptSigma` at security parameter `n`. -/
@[expose] noncomputable def schnorrOptSampledSimulate (n : ℕ) (d : F.Desc) {m : ℕ}
    (u : F.Carrier d) (c : BitString m) : PMF (Option (F.Carrier d) × ZMod (F.order d)) :=
  ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun z =>
    (some (z • F.generator d - (ofBits (List.ofFn c) : ZMod (F.order d)) • u), z)

/-- Statement-independent evaluation of a sampled `(challenge, exponent)` coin at statement `u`. -/
@[expose] def schnorrOptCoinEval (d : F.Desc) {m : ℕ} (coin : BitString m × ℕ) (u : F.Carrier d) :
    Option (F.Carrier d) × BitString m × ZMod (F.order d) :=
  let z : ZMod (F.order d) := coin.2
  (some (z • F.generator d - (ofBits (List.ofFn coin.1) : ZMod (F.order d)) • u), coin.1, z)

/-- Statement-independent `SimCoinSource` for `schnorrOptSampledSimulate`. -/
@[expose] noncomputable def schnorrOptSampledSimCoinSource (n : ℕ) (d : F.Desc) (m : ℕ) :
    SimCoinSource (F.Carrier d) (Option (F.Carrier d)) (BitString m) (ZMod (F.order d))
      (F.schnorrOptSampledSimulate n d) where
  Coins := BitString m × ℕ
  coins := (PMF.uniformOfFintype (BitString m)).bind fun c =>
    (ProbComp.eval (F.sampleExp n d)).map (c, ·)
  eval := F.schnorrOptCoinEval d
  map_eval u := by
    simp only [simulateConversation, schnorrOptSampledSimulate, schnorrOptCoinEval, pmf_norm]
    rfl

/-- Strict-PPT sampler for one `NIZKSimCoin`: uniform `m`-bit challenge and `F.sampleExp n d`. -/
@[expose] noncomputable def sampleNIZKSimCoin (n : ℕ) (d : F.Desc) (m : ℕ) :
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

/-- Exact `PMF` law of replicating `sampleNIZKSimCoin` `k` times. -/
theorem eval_replicate_sampleNIZKSimCoin (n : ℕ) (d : F.Desc) (m k : ℕ) :
    ProbComp.eval (OracleComp.replicate k (F.sampleNIZKSimCoin n d m)) =
      (PMF.iid (F.schnorrOptSampledSimCoinSource n d m).coins k).map fun coins =>
        (List.ofFn coins).map fun coin => ⟨List.ofFn coin.1, coin.2⟩ := by
  have h1 : ProbComp.eval (F.sampleNIZKSimCoin n d m) =
      (F.schnorrOptSampledSimCoinSource n d m).coins.map fun coin =>
        ⟨List.ofFn coin.1, coin.2⟩ := by
    simp only [sampleNIZKSimCoin, schnorrOptSampledSimCoinSource, BitString.eval_sampleList,
      BitString.uniformList, pmf_norm]
    rfl
  rw [ProbComp.eval_replicate_iid, h1, PMF.iid_map, PMF.map_comp]
  congr 1 with coins : 1
  simp [List.map_ofFn, Function.comp_def]

/-- `schnorrOptSampledSimulate` conversations are within `2⁻ⁿ` of exact `schnorrOptSimulate`. -/
theorem closeTo_simulateConversation_schnorrOptSampledSimulate (n : ℕ) (d : F.Desc) {m : ℕ}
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

/-! ### Unified explicit uniform strict-PPT two-pass extractors -/

section Extractors

variable {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
  (c e keyC keyD : ℕ)

/-- Unified two-pass extractor core realizing `fiatShamirNIZKSimExtractWith` (`decodeOuter = true`)
and `fiatShamirNIZKSimExtract` (`decodeOuter = false`) in witness-gated (`checkWitness = true`) or
witness-free (`checkWitness = false`) mode. -/
@[expose] noncomputable def schnorrNIZKTwoPassCore (decodeOuter checkWitness : Bool)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let coins₁ ← OracleComp.replicate (budget + budget) (F.sampleNIZKSimCoin n d (width n))
  let coins₂ ← if decodeOuter then pure coins₁
    else OracleComp.replicate (budget + budget) (F.sampleNIZKSimCoin n d (width n))
  let first ← F.schnorrNIZKForkPass machine c e keyC keyD decodeOuter checkWitness
    ⟨n, d, pk, tape, ⟨coins₁, coins₁, [], answers⟩⟩
  let spliced := answers.take (first.index - 1) ++ answers'.drop (first.index - 1)
  let second ← F.schnorrNIZKForkPass machine c e keyC keyD decodeOuter checkWitness
    ⟨n, d, pk, tape, ⟨coins₁, coins₂, if decodeOuter then [] else first.queried, spliced⟩⟩
  return F.schnorrForkOutput d answers answers'
    (first.index, first.challenge, first.response)
    (second.index, second.challenge, second.response)

/-- Native two-pass DL extractor for `schnorrNativeNIZKRealExtGameOn`. -/
noncomputable def schnorrNIZKSimExtractor (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) :=
  F.schnorrNIZKTwoPassCore machine c e keyC keyD true true width n input

/-- Native two-pass lazy-`PMF.pi` DL extractor for `schnorrNativeNIZKRealExtGame`. -/
noncomputable def schnorrNIZKSimPiExtractor (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) :=
  F.schnorrNIZKTwoPassCore machine c e keyC keyD false true width n input

/-- Native two-pass DL extractor for `schnorrNativeNIZKSimExtGameOn`. -/
noncomputable def schnorrNIZKSimExtExtractor (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp (List Bool) :=
  F.schnorrNIZKTwoPassCore machine c e keyC keyD true false width n input

/-- Native two-pass lazy-`PMF.pi` DL extractor for `schnorrNativeNIZKSimExtGame`. -/
noncomputable def schnorrNIZKSimExtPiExtractor (width : ℕ → ℕ) (n : ℕ)
    (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.schnorrNIZKTwoPassCore machine c e keyC keyD false false width n input

/-- Selecting between `schnorrNIZKSimPiExtractor` and `schnorrNIZKSimExtPiExtractor` by `cw`
equals `schnorrNIZKTwoPassCore` at `decodeOuter = false`. -/
theorem ite_schnorrNIZKPiExtractor_eq (cw : Bool) (width : ℕ → ℕ) :
    (if cw then F.schnorrNIZKSimPiExtractor machine c e keyC keyD width
      else F.schnorrNIZKSimExtPiExtractor machine c e keyC keyD width) =
      F.schnorrNIZKTwoPassCore machine c e keyC keyD false cw width := by
  cases cw <;> rfl

end Extractors

section ExtractorPPT

variable {k : ℕ} {Control : Type} [Finite Control]
  (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)

private theorem isPPTOn_schnorrNIZKTwoPassCore (decodeOuter checkWitness : Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) =>
        F.schnorrNIZKTwoPassCore machine c e keyC keyD decodeOuter checkWitness width n
          (d, pk)) := by
  have _ := isPPTOn_sampleNIZKSimCoin F
  have _ := F.isPPTOn_schnorrNIZKForkPass machine c e keyC keyD decodeOuter checkWitness
  have _ := F.computableInPolyTime_schnorrForkOutput
  unfold schnorrNIZKTwoPassCore
  cases decodeOuter <;> simp only [↓reduceIte, Bool.false_eq_true] <;> realize_ppt

variable {width : ℕ → ℕ}

/-- `schnorrNIZKSimExtractor` is uniform strict PPT whenever `width` is polynomial-time. -/
theorem isPPTOn_schnorrNIZKSimExtractor (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) => F.schnorrNIZKSimExtractor machine c e keyC keyD width n (d, pk)) :=
  F.isPPTOn_schnorrNIZKTwoPassCore machine c e keyC keyD true true hwidth

/-- `schnorrNIZKSimPiExtractor` is uniform strict PPT whenever `width` is polynomial-time. -/
theorem isPPTOn_schnorrNIZKSimPiExtractor (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) => F.schnorrNIZKSimPiExtractor machine c e keyC keyD width n (d, pk)) :=
  F.isPPTOn_schnorrNIZKTwoPassCore machine c e keyC keyD false true hwidth

/-- `schnorrNIZKSimExtExtractor` is uniform strict PPT whenever `width` is polynomial-time. -/
theorem isPPTOn_schnorrNIZKSimExtExtractor (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) => F.schnorrNIZKSimExtExtractor machine c e keyC keyD width n (d, pk)) :=
  F.isPPTOn_schnorrNIZKTwoPassCore machine c e keyC keyD true false hwidth

/-- `schnorrNIZKSimExtPiExtractor` is uniform strict PPT whenever `width` is polynomial-time. -/
theorem isPPTOn_schnorrNIZKSimExtPiExtractor
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun (n, d, pk) => F.schnorrNIZKSimExtPiExtractor machine c e keyC keyD width n (d, pk)) :=
  F.isPPTOn_schnorrNIZKTwoPassCore machine c e keyC keyD false false hwidth

end ExtractorPPT

/-! ### Algebraic two-pass fork identification -/

section Laws

variable {F}

private theorem nizkForkingAlgorithm_challenge {m q : ℕ} {Req Reply S α : Type}
    {d : F.Desc} (hm : 2 ^ m ≤ F.order d)
    (sig : ForkingReduction.Signer Req Reply (F.Carrier d × Option (F.Carrier d)) (BitString m)
      (F.Carrier d × Option (F.Carrier d)) S)
    (admissible : F.Carrier d → Bool)
    (hrej : ForkingReduction.RejectsProgrammed sig
      (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible))
    (prog : α → OracleComp (ForgerSpec Req (F.Carrier d × Option (F.Carrier d)) Reply
      (BitString m)) (F.Carrier d × Option (F.Carrier d) × ZMod (F.order d)))
    (samples : α → List S) (s : α) (answers : Fin q → BitString m) (dflt : BitString m)
    {j : Fin q} {pos : Option ℕ}
    {out : ForkingReduction.Outcome (F.Carrier d) (Option (F.Carrier d)) (BitString m)
      (ZMod (F.order d))}
    {qs : List (F.Carrier d × Option (F.Carrier d))}
    (hfa : OracleComp.forkingAlgorithm dflt q (fun a =>
      ForkingReduction.program sig (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible)
        (prog a) (samples a)) s answers = (some j, (pos, out), qs)) :
    out.challenge = answers j := by
  simp only [OracleComp.forkingAlgorithm] at hfa
  generalize hrun : OracleComp.runWithAnswers dflt
    (ForkingReduction.program sig (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible)
      (prog s) (samples s)) (List.ofFn answers) = run at hfa
  obtain ⟨⟨position, outcome⟩, queries⟩ := run
  simp only [Prod.mk.injEq] at hfa
  obtain ⟨hj, ⟨rfl, rfl⟩, rfl⟩ := hfa
  have h := (ForkingReduction.runWithAnswers_program dflt sig
    (FiatShamirNIZK.check (F.schnorrOptSigma d hm) admissible) hrej (prog s) (samples s)
    (List.ofFn answers) hrun).2 j (OracleComp.validIndex_eq_some hj).1
  rw [← h.2.1]
  simp [List.getD_eq_getElem?_getD]

/-- Purely algebraic two-pass extraction identity shared by both native simulation extractors. -/
@[expose] def forkScalar (d : F.Desc) {m q : ℕ} (hm : 2 ^ m ≤ F.order d)
    (answers answers' : Fin (q + 1) → BitString m)
    (run₁ run₂ : Option (Fin (q + 1)) ×
      ((Option ℕ × ForkingReduction.Outcome (F.Carrier d) (Option (F.Carrier d)) (BitString m)
        (ZMod (F.order d))) × List (F.Carrier d × Option (F.Carrier d)))) : ZMod (F.order d) :=
  match run₁, run₂ with
  | (some j, ((_, o₁), _)), (idx₂, ((_, o₂), _)) =>
    if idx₂ = some j ∧ answers j ≠ answers' j then
      F.schnorrOptExtract d hm o₁.message o₁.commitment o₁.challenge o₁.response
        o₂.challenge o₂.response
    else 0
  | (none, _), _ => 0

/-- Direct equality between `forkScalar` and extracting the witness coordinate from
`Probability.Forking.onTapes`. -/
theorem forkScalar_eq_onTapes {α : Type} {m q : ℕ} (d : F.Desc) (hm : 2 ^ m ≤ F.order d)
    (dflt : BitString m)
    (prog : α → OracleComp (NIZKHashSpec (F.Carrier d) (Option (F.Carrier d)) (BitString m))
      (Option ℕ × ForkingReduction.Outcome (F.Carrier d) (Option (F.Carrier d)) (BitString m)
        (ZMod (F.order d))))
    (s : α) (answers answers' : Fin (q + 1) → BitString m) :
    let alg := OracleComp.forkingAlgorithm dflt (q + 1) prog
    let r₁ := alg s answers
    forkScalar d hm answers answers' r₁
        (alg s (Probability.Forking.splice (r₁.1.getD 0) answers answers')) =
      (((Probability.Forking.onTapes alg s answers answers').map
          fun (_, ((_, o₁), _), ((_, o₂), _)) =>
          (o₁.message, F.schnorrOptExtract d hm o₁.message o₁.commitment o₁.challenge o₁.response
            o₂.challenge o₂.response)).map Prod.snd).getD 0 := by
  dsimp only [forkScalar, Probability.Forking.onTapes]
  rcases OracleComp.forkingAlgorithm dflt (q + 1) prog s answers with ⟨_ | j, ⟨_, o₁⟩, _⟩
  · rfl
  · dsimp only [Option.getD_some]
    rcases OracleComp.forkingAlgorithm dflt (q + 1) prog s
      (Probability.Forking.splice j answers answers') with ⟨idx₂, ⟨_, o₂⟩, _⟩
    split_ifs <;> rfl

/-- Single-coin agreement between a native `NIZKSimCoin` and `schnorrOptCoinEval`. -/
theorem nizkMatchCoin (d : F.Desc) {m : ℕ} (y : F.Carrier d) (c : BitString m × ℕ) :
    let coin : NIZKSimCoin := ⟨List.ofFn c.1, c.2⟩
    let (optT, ch, z) := F.schnorrOptCoinEval d c y
    ∃ t : F.Carrier d, optT = some t ∧
      F.schnorrNIZKSimCommit d (F.encode d y) coin = F.encode d t ∧
      coin.challenge = List.ofFn ch ∧
      (coin.exponent % F.order d).bits = F.encScalar d z :=
  ⟨_, rfl, F.schnorrNIZKSimCommit_encode d y _, rfl, by simp [encScalar, ZMod.val_natCast]⟩

/-- Lift a pointwise scalar output-law equality to an exact `discreteLogGame` = `oneWayGame`
equality at deterministic group descriptions. -/
theorem discreteLogGame_eq_oneWayGame_of_map_eval (description : ℕ → F.Desc)
    (adv : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ)
    (ext : F.Carrier (description n) → PMF (ZMod (F.order (description n))))
    (hmap : ∀ u, (ProbComp.eval (adv n (description n, F.encode (description n) u))).map
      (fun g => (ofBits g : ZMod (F.order (description n)))) = ext u) :
    F.discreteLogGame (fun n => PMF.pure (description n)) adv n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u) ext := by
  rw [oneWayGame_schnorrKeyGen_eq]
  simp only [discreteLogGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine congrArg _ (funext fun α => ?_)
  rw [← hmap (α • F.generator (description n)), PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

section TwoPassBridge

variable {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
  (c e keyC keyD : ℕ)

/-- Unified two-pass evaluation bridge: given pass-1 and pass-2 `NIZKBanksMatch` witnesses for any
`(decodeOuter, checkWitness)` mode and `SimCoinSource`, running `schnorrNIZKForkPass` twice with
spliced answers and reading `schnorrForkOutput` as a scalar yields `PMF.pure (forkScalar ...)`. -/
theorem eval_schnorrNIZKTwoPass_of_banksMatch (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (decodeOuter checkWitness : Bool) (u : F.Carrier d) (tape : List Bool)
    (src : SimCoinSource (F.Carrier d) (Option (F.Carrier d)) (BitString m) (ZMod (F.order d))
      (F.schnorrOptSampledSimulate n d (m := m)))
    (cw₁ cw₂ : List NIZKSimCoin) (trs₁ trs₂ : List src.Coins)
    (answers answers' : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m)
    (dflt : BitString m) :
    let B := savedCoinBudget c e keyC keyD n
    let fp := simForkingProg (F.schnorrOptSigma d hm) src (F.schnorrNIZKValid d checkWitness)
      (fun y => if decodeOuter then decide (y = u) else true)
      (F.schnorrNIZKSimProver machine c e keyC keyD n d m decodeOuter checkWitness u)
    let r₁ := OracleComp.forkingAlgorithm dflt (B + 1) fp (tape, trs₁) answers
    let ans₂ := Probability.Forking.splice (r₁.1.getD 0) answers answers'
    let r₂ := OracleComp.forkingAlgorithm dflt (B + 1) fp (tape, trs₂) ans₂
    let prev₂ := if decodeOuter then []
      else (F.nizkTypedRunLog d checkWitness (simSigner src (F.schnorrNIZKValid d checkWitness))
        dflt (List.ofFn answers)
        (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec)
          (op, word)) c e keyC keyD (n, F.encode d u, tape))
        ⟨[], [], 0, trs₁⟩).map (F.encodeQuerySlot d)
    F.NIZKBanksMatch d src.eval ⟨cw₁, cw₁, [], (List.ofFn answers).map List.ofFn⟩ trs₁
      src.coins.support_nonempty.some B →
    F.NIZKBanksMatch d src.eval ⟨cw₁, cw₂, prev₂, (List.ofFn ans₂).map List.ofFn⟩ trs₂
      src.coins.support_nonempty.some B →
    ((ProbComp.eval (F.schnorrNIZKForkPass machine c e keyC keyD decodeOuter checkWitness
        ⟨n, d, F.encode d u, tape, ⟨cw₁, cw₁, [], (List.ofFn answers).map List.ofFn⟩⟩)).bind
      fun first =>
        (ProbComp.eval (F.schnorrNIZKForkPass machine c e keyC keyD decodeOuter checkWitness
          ⟨n, d, F.encode d u, tape, ⟨cw₁, cw₂, if decodeOuter then [] else first.queried,
            ((List.ofFn answers).map List.ofFn).take (first.index - 1) ++
              ((List.ofFn answers').map List.ofFn).drop (first.index - 1)⟩⟩)).bind
          fun second =>
            PMF.pure (ofBits (F.schnorrForkOutput d ((List.ofFn answers).map List.ofFn)
              ((List.ofFn answers').map List.ofFn)
              (first.index, first.challenge, first.response)
              (second.index, second.challenge, second.response)) : ZMod (F.order d))) =
      PMF.pure (forkScalar d hm answers answers' r₁ r₂) := by
  intro B fp r₁ ans₂ r₂ prev₂ hmatch₁ hmatch₂
  obtain ⟨res₁, hev₁, hidx₁, hlog₁, hch₁⟩ := F.eval_schnorrNIZKSimForkPass machine c e keyC keyD
    n d hm decodeOuter checkWitness u tape src ⟨cw₁, cw₁, [], (List.ofFn answers).map List.ofFn⟩
    trs₁ answers dflt rfl hmatch₁
  obtain ⟨res₂, hev₂, hidx₂, -, hch₂⟩ := F.eval_schnorrNIZKSimForkPass machine c e keyC keyD
    n d hm decodeOuter checkWitness u tape src ⟨cw₁, cw₂, prev₂, (List.ofFn ans₂).map List.ofFn⟩
    trs₂ ans₂ dflt rfl hmatch₂
  have hprev : (if decodeOuter then [] else res₁.queried) = prev₂ := by
    cases decodeOuter <;> simp [prev₂, hlog₁]
  have hsplice :
      ((List.ofFn answers).map List.ofFn).take (res₁.index - 1) ++
        ((List.ofFn answers').map List.ofFn).drop (res₁.index - 1) =
      (List.ofFn ans₂).map List.ofFn := by
    rw [show res₁.index = forkIndexCode r₁.1 from hidx₁]
    exact take_append_drop_forkRunWords r₁ answers answers'
  rw [hev₁, PMF.pure_bind, hprev, hsplice, hev₂, PMF.pure_bind]
  congr 1
  rcases hr₁ : r₁ with ⟨idx₁, ⟨pos₁, out₁⟩, qs₁⟩
  rcases hr₂ : r₂ with ⟨idx₂, ⟨pos₂, out₂⟩, qs₂⟩
  rw [show res₁.index = forkIndexCode idx₁ from
      hidx₁.trans (congrArg (forkIndexCode ∘ Prod.fst) hr₁),
    show res₂.index = forkIndexCode idx₂ from
      hidx₂.trans (congrArg (forkIndexCode ∘ Prod.fst) hr₂),
    F.toPrimeOrderGroupFamily.ofBits_schnorrForkOutput_eq]
  rcases idx₁ with _ | j
  · rfl
  · simp only [forkScalar]
    split_ifs with hcond
    · obtain ⟨rfl, hne⟩ := hcond
      have hc₁ := nizkForkingAlgorithm_challenge hm _ _
        (FiatShamirNIZK.rejectsProgrammed _ _ _ _ _) _ Prod.snd (tape, trs₁) answers dflt hr₁
      have hc₂ := nizkForkingAlgorithm_challenge hm _ _
        (FiatShamirNIZK.rejectsProgrammed _ _ _ _ _) _ Prod.snd (tape, trs₂) ans₂ dflt hr₂
      simp only [ans₂, hr₁, Option.getD_some, Probability.Forking.splice, lt_irrefl, ↓reduceIte]
        at hc₂
      obtain ⟨hresC₁, hresZ₁, -⟩ := hch₁ j (congrArg Prod.fst hr₁)
      obtain ⟨hresC₂, hresZ₂, -⟩ := hch₂ j (congrArg Prod.fst hr₂)
      have hcne : (ofBits (List.ofFn (answers j)) : ZMod (F.order d)) ≠
          ofBits (List.ofFn (answers' j)) := (F.challengeEmbedding d hm).injective.ne hne
      rw [hresC₁.trans (congrArg (fun x => List.ofFn x.2.1.2.challenge) hr₁),
        hresC₂.trans (congrArg (fun x => List.ofFn x.2.1.2.challenge) hr₂),
        hc₁, hc₂, extractNat_cast hcne,
        hresZ₁.trans (congrArg (fun x => x.2.1.2.response) hr₁),
        hresZ₂.trans (congrArg (fun x => x.2.1.2.response) hr₂)]
      rfl
    · rfl

/-- Exact `discreteLogGame` equality for the statement-independent two-pass extractor core
(`decodeOuter = true`), stated in unfolded `Probability.Forking.fork` form so the pinned
`fiatShamirNIZKSimExtractWith` consumers remain solely the named theorems in `Security.lean`. -/
theorem discreteLogGame_schnorrNIZKExtractorCore (checkWitness : Bool) (width : ℕ → ℕ)
    (description : ℕ → F.Desc) (n : ℕ) (hm : 2 ^ width n ≤ F.order (description n)) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (if checkWitness then F.schnorrNIZKSimExtractor machine c e keyC keyD width
          else F.schnorrNIZKSimExtExtractor machine c e keyC keyD width) n =
      oneWayGame (schnorrKeyGen (F.generator (description n)))
        (fun α u => α • F.generator (description n) = u)
        (fun u => ((Probability.Forking.fork
          (simForkCoins (F.schnorrOptSampledSimCoinSource n (description n) (width n))
            (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) true
              checkWitness u)
            (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n))
          (OracleComp.forkingAlgorithm (Classical.arbitrary (BitString (width n)))
            (savedCoinBudget c e keyC keyD n + 1)
            (simForkingProg (F.schnorrOptSigma (description n) hm)
              (F.schnorrOptSampledSimCoinSource n (description n) (width n))
              (F.schnorrNIZKValid (description n) checkWitness) (fun y => decide (y = u))
              (F.schnorrNIZKSimProver machine c e keyC keyD n (description n) (width n) true
                checkWitness u)))).map fun res =>
            res.map fun (_, (out, _), (out', _)) =>
              (out.2.message,
                F.schnorrOptExtract (description n) hm out.2.message out.2.commitment
                  out.2.challenge out.2.response out'.2.challenge out'.2.response)).map
          (fun r => (r.map Prod.snd).getD 0)) := by
  have hcore : (if checkWitness then F.schnorrNIZKSimExtractor machine c e keyC keyD width
      else F.schnorrNIZKSimExtExtractor machine c e keyC keyD width) =
      F.schnorrNIZKTwoPassCore machine c e keyC keyD true checkWitness width := by
    cases checkWitness <;> rfl
  rw [hcore]
  refine discreteLogGame_eq_oneWayGame_of_map_eval description _ n _ fun u => ?_
  let d := description n
  let B := savedCoinBudget c e keyC keyD n
  let dflt := Classical.arbitrary (BitString (width n))
  let src := F.schnorrOptSampledSimCoinSource n d (width n)
  simp only [schnorrNIZKTwoPassCore, ↓reduceIte, BitString.eval_sampleList,
    eval_replicate_sampleNIZKSimCoin, ProbComp.eval_replicate_sampleList,
    Probability.Forking.fork, simForkCoins, pmf_norm]
  rw [show (F.schnorrNIZKSimProver machine c e keyC keyD n d (width n) true checkWitness u).coins =
    BitString.uniformList B from rfl]
  peel_binds tape answers answers' coins
  let cw := (List.ofFn coins).map fun coin => (⟨List.ofFn coin.1, coin.2⟩ : NIZKSimCoin)
  have hmatch (ans : List (List Bool)) :
      F.NIZKBanksMatch d src.eval ⟨cw, cw, [], ans⟩ (List.ofFn coins)
        src.coins.support_nonempty.some B := by
    intro i hi y
    have hiQ : i < savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n :=
      lt_of_lt_of_le hi (Nat.le_add_right _ _)
    have hget : (List.ofFn coins).getD i src.coins.support_nonempty.some = coins ⟨i, hiQ⟩ := by
      simp [List.getD_eq_getElem?_getD, hiQ]
    have hsel : nizkSelectCoin ⟨cw, cw, [], ans⟩ i (F.encode d y) =
        ⟨List.ofFn (coins ⟨i, hiQ⟩).1, (coins ⟨i, hiQ⟩).2⟩ := by
      simp [nizkSelectCoin, cw, List.getD_eq_getElem?_getD, hiQ]
    dsimp only
    rw [hget, hsel]
    exact nizkMatchCoin d y (coins ⟨i, hiQ⟩)
  exact (eval_schnorrNIZKTwoPass_of_banksMatch machine c e keyC keyD n d hm true checkWitness u
    tape src cw cw (List.ofFn coins) (List.ofFn coins) answers answers' dflt (hmatch _)
    (hmatch _)).trans (congrArg PMF.pure (forkScalar_eq_onTapes d hm dflt
      (simForkingProg (F.schnorrOptSigma d hm) src (F.schnorrNIZKValid d checkWitness)
        (fun y => decide (y = u))
        (F.schnorrNIZKSimProver machine c e keyC keyD n d (width n) true checkWitness u))
      (tape, List.ofFn coins) answers answers'))

end TwoPassBridge

end Laws

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
