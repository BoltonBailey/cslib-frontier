/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.GeneratorReindex
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Equivalence between one-way functions and one-time digital signatures, and necessity for EUF-CMA

This module establishes the foundational reductions connecting one-way functions (`OneWay` and
`OneWayOn`) and uniform digital signature schemes (`SignatureScheme`):

1. **Secure signatures imply one-way functions (`SignatureScheme.OneTimeEUFCMA.exists_oneWay`,
   `SignatureScheme.EUFCMA.exists_oneWay`)**: for any digital signature scheme `S` that is
   existentially unforgeable under one-time (or full adaptive) chosen-message attack, reindexing the
   seeded key-generation evaluator `(seed ↦ (n, (evaluate n seed).1))` across all input lengths via
   `GeneratorReindex.parameter` yields a one-way function. Any PPT inverter for this function gives
   a zero-query PPT forger that recovers a valid secret key for the challenge public key and signs
   `0^n`.
2. **Lamport's one-time signature scheme from a one-way function (`lamportScheme`,
   `succProbability_eufOneTimeGame_lamport_le`, `OneWayOn.oneTimeEUFCMA_lamport`,
   `OneWayOn.exists_oneTimeSignature`, `OneWay.exists_oneTimeSignature`)**: given any deterministic
   polynomial-time function `f : List Bool → List Bool`, `lamportScheme f` is the basic Lamport
   scheme `S_L` of [BonehShoup2023], Section 14.1 (pp. 584–585) on domain `X = {0,1}ⁿ` and message
   length `v = n`. Key generation samples `2n` independent `n`-bit secret words and publishes their
   `f`-images as the verification key; signing an `n`-bit message reveals one secret word per
   message bit; verification checks that each revealed signature block has length `msg.length`
   (`σᵢ ∈ {0,1}ⁿ`) and that its `f`-image matches the corresponding public-key block. When `f` is
   one-way on a domain `valid` containing every `n`-bit word (`OneWayOn f valid`, [BonehShoup2023],
   Section 8.11.1, Definition 8.6, p. 336; `valid n w = decide (w.length = n)` gives the source's
   assumption on `X = {0,1}ⁿ`), `lamportScheme f` is one-time EUF-CMA secure (`OneTimeEUFCMA`,
   [BonehShoup2023], Definition 14.1, p. 583; Attack Game 13.1, pp. 529–530): any one-time forger
   must supply an `n`-bit preimage at some slot `j` never revealed by the single signing query.
3. **Equivalence (`exists_oneWay_iff_exists_oneTimeSignature`)**: a one-way function (`OneWay`)
   exists if and only if a one-time EUF-CMA secure signature scheme exists.

Together with `SignatureScheme.EUFCMA.oneTimeEUFCMA`, this establishes the necessity half of
Rompel's theorem (`(∃ S, S.EUFCMA) → ∃ f, OneWay f`) and the one-time sufficiency half
(`(∃ f, OneWay f) ↔ (∃ S, S.OneTimeEUFCMA)`). The many-time sufficiency half is proved in
`CslibFrontier.Crypto.Computational.Rompel` from universal one-way hash families and authentication
trees: every uniform `OneWay` function yields a stateless many-time `SignatureScheme` satisfying
`EUFCMA` on `n`-bit messages (`OneWay.exists_eufCMA`) and a `WordSignatureScheme` satisfying
`EUFCMA` on arbitrary-length messages (`OneWay.exists_wordEUFCMA`), and
`exists_oneWay_iff_exists_signature` states Rompel's equivalence.

## Main definitions

* `Cslib.Crypto.sigKeyFunction`: reindexed public-key function along a schedule `schedule`.
* `Cslib.Crypto.sigToOwfForgerBody`, `Cslib.Crypto.sigToOwfForger`: zero-query forger
  constructed from an OWF inverter against `sigKeyFunction`.
* `Cslib.Crypto.lamportKeyGen`, `lamportSign`, `lamportVerify`, `lamportScheme`: Lamport's one-time
  digital signature scheme built from any polynomial-time function `f`.
* `Cslib.Crypto.lamportInverter`: reduction inverting `f` from a one-time forger against
  `lamportScheme f`.

## Main results

* `Cslib.Crypto.computableInPolyTime_sigKeyFunction`,
  `Cslib.Crypto.isOraclePPT_sigToOwfForger`,
  `Cslib.Crypto.succProbability_inversionGame_sigKeyFunction_le`: efficiency, strict oracle-PPT
  certificate, and concrete loss bound for the `SignatureScheme → OneWay` reduction.
* `Cslib.Crypto.SignatureScheme.OneTimeEUFCMA.exists_oneWay`: any one-time EUF-CMA secure signature
  scheme implies the existence of a one-way function.
* `Cslib.Crypto.SignatureScheme.EUFCMA.exists_oneWay`: any full EUF-CMA secure signature scheme
  implies the existence of a one-way function.
* `Cslib.Crypto.succProbability_eufOneTimeGame_lamport_le`: concrete loss bound
  `SIGadv[A, S_L] ≤ dyadicSize (2 * n) * OWadv[B, f]` for a one-query forger `A` and
  `B := lamportInverter f hf A` scored on `valid` via `inversionGameOn` (for any domain `valid`
  containing every `n`-bit word; `dyadicSize (2 * n) ≤ 4 * n` for `n ≥ 1`, `2` at `n = 0`).
* `Cslib.Crypto.OneWayOn.oneTimeEUFCMA_lamport`: Lamport's scheme `S_L` constructed from a function
  that is one-way on a domain containing every `n`-bit word (`OneWayOn`, [BonehShoup2023],
  Definition 8.6, p. 336) is one-time EUF-CMA secure (`OneTimeEUFCMA`, [BonehShoup2023],
  Section 14.1, pp. 584–585; Definition 14.1, p. 583; Attack Game 13.1, pp. 529–530;
  Theorem 14.2, p. 587).
* `Cslib.Crypto.OneWayOn.exists_oneTimeSignature`, `Cslib.Crypto.OneWay.exists_oneTimeSignature`:
  any `OneWayOn` (on a domain containing every `n`-bit word) or `OneWay` function implies the
  existence of a one-time EUF-CMA secure signature scheme.
* `Cslib.Crypto.exists_oneWay_iff_exists_oneTimeSignature`: equivalence between one-way functions
  and one-time EUF-CMA secure signature schemes.

## References

* [L. Lamport, *Constructing Digital Signatures from a One-Way Function*][Lamport1979] (historical
  attribution; primary technical report not inspected)
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 8.11.1
  (Definition 8.6, p. 336), Section 13.1 (Attack Game 13.1, pp. 529-530), Chapter 14
  (Definition 14.1, p. 583), Section 14.1 (basic Lamport scheme `S_L` and Theorem 14.1,
  pp. 584-585), and Section 14.2 (Theorem 14.2, p. 587).
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]
* [J. Rompel, *One-Way Functions are Necessary and Sufficient for Secure Signatures*][Rompel1990]
-/

public section

namespace Cslib.Crypto

open Filter ProbComp Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

private theorem computableInPolyTime_frames {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List Bool} (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => frames (w a)) encIn (encList encBits) :=
  computableInDegree_frames.computableInPolyTime.comp hw

/-! ### Secure digital signatures imply one-way functions -/

/-- Reindexed public-key function induced by a seeded key-generation evaluator `evaluate` along
parameter schedule `schedule`, pairing `n := GeneratorReindex.parameter schedule seed.length`
in unary with `(evaluate n seed).1`. -/
@[expose] def sigKeyFunction (evaluate : ℕ → List Bool → List Bool × List Bool)
    (schedule : ℕ → ℕ) (seed : List Bool) : List Bool :=
  let n := GeneratorReindex.parameter schedule seed.length
  encProd encUnary encBits (n, (evaluate n seed).1)

/-- `sigKeyFunction` is deterministic polynomial time whenever the public-key projection
`(evaluate · ·).1` and `schedule` are. -/
@[program_certificate]
theorem computableInPolyTime_sigKeyFunction
    {evaluate : ℕ → List Bool → List Bool × List Bool} {schedule : ℕ → ℕ}
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => (evaluate p.1 p.2).1)
      (encProd encUnary encBits) encBits)
    (hsched : ComputableInPolyTime schedule encUnary encUnary) :
    ComputableInPolyTime (sigKeyFunction evaluate schedule) encBits encBits := by
  have := GeneratorReindex.isPolyTime_parameter hsched ComputableInPolyTime.length_bits
  realize_ppt [sigKeyFunction]

private theorem dyadicSize_mul_succProbability_uniform (bound : ℕ)
    (trial : Fin (dyadicSize bound) → Game) :
    (dyadicSize bound : ℝ≥0) *
      Game.succProbability ((PMF.uniformOfFintype (Fin (dyadicSize bound))).bind trial) =
    ∑ idx : Fin (dyadicSize bound), Game.succProbability (trial idx) := by
  rw [Game.succProbability_uniform, Fintype.card_fin,
    mul_div_cancel₀ _ (by exact_mod_cast (dyadicSize_pos bound).ne')]

/-- Closed zero-query forger body mapping an OWF `Inverter` against `sigKeyFunction` to a
signature candidate for `S`: samples `size ← sampleDyadicIndex (schedule (n + 1))`, invokes
`adversary size (encProd encUnary encBits (n, pk))` to obtain a candidate seed `cand`, and signs
`0^n` using `(evaluate n cand).2`. -/
@[expose] noncomputable def sigToOwfForgerBody (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (adversary : Inverter) (n : ℕ) (pk : List Bool) : ProbComp (List Bool × List Bool) := do
  let size ← sampleDyadicIndex (schedule (n + 1))
  let cand ← adversary size (encProd encUnary encBits (n, pk))
  let msg := List.replicate n false
  let sig ← S.sign (evaluate n cand).2 msg
  return (msg, sig)

/-- Oracle-level zero-query `Forger` obtained from `sigToOwfForgerBody`. -/
@[expose] noncomputable def sigToOwfForger (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (adversary : Inverter) : Forger :=
  fun n pk => ProbOracleComp.sample (sigToOwfForgerBody S evaluate schedule adversary n pk)

private theorem isPPTOn_sigToOwfForgerBody (S : SignatureScheme)
    {evaluate : ℕ → List Bool → List Bool × List Bool}
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    {schedule : ℕ → ℕ} (hsched : ComputableInPolyTime schedule encUnary encUnary)
    {adversary : Inverter} (hadversary : IsPPT encBits adversary) :
    IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool => sigToOwfForgerBody S evaluate schedule adversary p.1 p.2) := by
  realize_ppt [sigToOwfForgerBody]

/-- `sigToOwfForger` is uniformly strict oracle PPT whenever `evaluate`, `schedule`, and
`adversary` are polynomial time. -/
theorem isOraclePPT_sigToOwfForger (S : SignatureScheme)
    {evaluate : ℕ → List Bool → List Bool × List Bool}
    (heval : ComputableInPolyTime (fun p : ℕ × List Bool => evaluate p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    {schedule : ℕ → ℕ} (hsched : ComputableInPolyTime schedule encUnary encUnary)
    {adversary : Inverter} (hadversary : IsPPT encBits adversary) :
    IsOraclePPT (encProd encBits encBits) (sigToOwfForger S evaluate schedule adversary) :=
  (isPPTOn_sigToOwfForgerBody S heval hsched hadversary).isOraclePPTOn.isOraclePPT

/-- **Pointwise concrete loss bound for `sigKeyFunction`**: whenever `k ≤ schedule k`, `evaluate n`
maps seeds of parameter `n := GeneratorReindex.parameter schedule size` into supported key pairs
of `S.keyGen n`, and `S.keyGen n` agrees with `(BitString.uniformList size).map (evaluate n)`,
`adversary`'s `size`-bit inversion probability is at most `dyadicSize (schedule (n + 1))` times
`sigToOwfForger`'s success probability in `S.eufOneTimeGame` at parameter `n`. -/
theorem succProbability_inversionGame_sigKeyFunction_le (S : SignatureScheme)
    (evaluate : ℕ → List Bool → List Bool × List Bool) (schedule : ℕ → ℕ)
    (hge : ∀ k, k ≤ schedule k) {size : ℕ}
    (hsupp : ∀ cand : List Bool,
      GeneratorReindex.parameter schedule cand.length =
        GeneratorReindex.parameter schedule size →
      evaluate (GeneratorReindex.parameter schedule size) cand ∈
        (ProbComp.eval (S.keyGen (GeneratorReindex.parameter schedule size))).support)
    (hlaw : ProbComp.eval (S.keyGen (GeneratorReindex.parameter schedule size)) =
      (BitString.uniformList size).map
        (evaluate (GeneratorReindex.parameter schedule size)))
    (adversary : Inverter) :
    Game.succProbability
        (ProbComp.eval (inversionGame (sigKeyFunction evaluate schedule) adversary size)) ≤
      (dyadicSize (schedule (GeneratorReindex.parameter schedule size + 1)) : ℝ≥0) *
        Game.succProbability (ProbComp.eval
          (S.eufOneTimeGame (sigToOwfForger S evaluate schedule adversary)
            (GeneratorReindex.parameter schedule size))) := by
  set n := GeneratorReindex.parameter schedule size
  have hlt_size : size < schedule (n + 1) :=
    if hlt : n < size then Nat.lt_of_not_ge
      (Nat.findGreatest_is_greatest (P := fun k => schedule k ≤ size) (Nat.lt_succ_self _) hlt)
    else by linarith [GeneratorReindex.parameter_le schedule size, hge (n + 1)]
  simp only [pmf_norm, SignatureScheme.eufOneTimeGame, sigToOwfForger, sigToOwfForgerBody,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_sample,
    eval_sampleDyadicIndex, List.length_replicate, beq_self_eq_true, List.contains_nil,
    Bool.not_false, Bool.true_and]
  rw [PMF.bind_comm (ProbComp.eval (S.keyGen n)), dyadicSize_mul_succProbability_uniform]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_univ ⟨size, hlt_size.trans (lt_dyadicSize _)⟩))
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [inversionGame, inversionExperiment, hlaw, BitString.eval_sampleList, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun seed hseed => ?_
  rw [show sigKeyFunction evaluate schedule seed = encProd encUnary encBits (n, (evaluate n seed).1)
    by simp [sigKeyFunction, BitString.length_of_mem_support_uniformList hseed, n]]
  refine PMF.bind_apply_mono_on_support _ true fun cand _ => ?_
  cases hwin :
      (sigKeyFunction evaluate schedule cand == encProd encUnary encBits (n, (evaluate n seed).1))
  · simp
  · rcases Prod.mk.inj ((encProd encUnary encBits).injective (beq_iff_eq.mp hwin)) with
      ⟨hparam, hpk⟩
    have hpk' : (evaluate n cand).1 = (evaluate n seed).1 := hparam ▸ hpk
    exact PMF.le_bind_apply_on_support _ fun sig hsig => by
      simp [hpk' ▸ S.verify_sign n _ (hsupp cand hparam) _ List.length_replicate sig hsig]

/-- Any digital signature scheme that is existentially unforgeable under one-time chosen-message
attack (`OneTimeEUFCMA`) implies the existence of a one-way function. -/
theorem SignatureScheme.OneTimeEUFCMA.exists_oneWay {S : SignatureScheme}
    (hS : S.OneTimeEUFCMA) : ∃ f, OneWay f := by
  obtain ⟨c, d, evaluate, heval, hsupp, hlaw⟩ := S.keyGen_ppt.exists_total_seeded_evaluator
  let schedule (n : ℕ) : ℕ := c * (n + 1) ^ d + n + 1
  have hsched : ComputableInPolyTime schedule encUnary encUnary := by realize_ppt [schedule]
  refine ⟨sigKeyFunction evaluate schedule,
    OneWay.of_inversion_negligible (computableInPolyTime_sigKeyFunction (by fun_prop) hsched)
      fun adversary hadversary => ?_⟩
  have hforger := hS.negligible _ (isOraclePPT_sigToOwfForger S heval hsched hadversary)
  have hscaled : Negligible (fun n => (dyadicSize (schedule (n + 1)) : ℝ≥0) *
      Game.succProbability (ProbComp.eval
        (S.eufOneTimeGame (sigToOwfForger S evaluate schedule adversary) n))) := by negligible
  have hge : ∀ n, n + 1 ≤ schedule n := fun n => by dsimp [schedule]; omega
  refine negligible_of_eventually_le (hscaled.comp_of_polynomial_bound
    (GeneratorReindex.parameter_tendsto schedule)
    (hsched.polynomiallyBounded.comp (PolynomiallyBounded.id.add (.const 1)))
    (Eventually.of_forall fun size => (GeneratorReindex.lt_length_succ_parameter hge size).le)) ?_
  filter_upwards [eventually_ge_atTop (schedule 0)] with size hsize
  exact succProbability_inversionGame_sigKeyFunction_le S evaluate schedule
    (fun k => (hge k).trans' (Nat.le_succ k)) (fun _ _ => hsupp _ _)
    (hlaw _ size (by
      simpa only [encUnary_apply, List.length_replicate] using
        le_trans (by dsimp only [schedule]; omega) (GeneratorReindex.parameter_fits hsize)))
    adversary

/-- Any digital signature scheme that is existentially unforgeable under adaptive chosen-message
attack (`EUFCMA`) implies the existence of a one-way function. -/
theorem SignatureScheme.EUFCMA.exists_oneWay {S : SignatureScheme} (hS : S.EUFCMA) :
    ∃ f, OneWay f :=
  hS.oneTimeEUFCMA.exists_oneWay

/-! ### Lamport's one-time signature scheme from any one-way function -/

/-- Lamport key generation: sample `2n` independent `n`-bit secret words, publish their `f`-images
as the framed public key, and keep the framed secret words as the signing key. -/
@[expose] noncomputable def lamportKeyGen (f : List Bool → List Bool) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let skWords ← OracleComp.replicate (2 * n) (BitString.sampleList n)
  return (encList encBits (skWords.map f), encList encBits skWords)

/-- Lamport signing: decode the secret key into `2n` words and, when the message length matches,
reveal word `2 * i + msg[i].toNat` for each bit position `i < msg.length`. -/
@[expose] def lamportSign (sk msg : List Bool) : ProbComp (List Bool) :=
  let skWords := frames sk
  pure <|
    if skWords.length == 2 * msg.length then
      encList encBits ((List.range msg.length).map fun i =>
        skWords.getD (2 * i + (msg.getD i false).toNat) [])
    else
      []

/-- Lamport verification ([BonehShoup2023], Section 14.1, pp. 584–585): decode the public key into
`2 * msg.length` blocks and the signature into `msg.length` blocks, and check for every
`i < msg.length` that the revealed block `sigWords[i]` lies in `{0,1}^{msg.length}` (so wrong-length
preimages of `f` are rejected) and `f (sigWords[i]) = pkWords[2 * i + msg[i].toNat]`.

Because the total decoder `frames` does not require a canonical `encList encBits` tail (for
instance `[true, false]` and `[true, false, true]` also decode to `[[false]]` alongside the
canonical `[true, false, false]`), this check is trivially malleable on a fixed message and does
not give strong unforgeability (`SUF-CMA`); it is sound for `OneTimeEUFCMA` because a forgery must
be on a fresh message and `lamportInverter` uses the same `frames` decoder. -/
@[expose] def lamportVerify (f : List Bool → List Bool) (pk msg sig : List Bool) : Bool :=
  let pkWords := frames pk
  let sigWords := frames sig
  (pkWords.length == 2 * msg.length) && (sigWords.length == msg.length) &&
    (List.range msg.length).all fun i =>
      (sigWords.getD i []).length == msg.length &&
        f (sigWords.getD i []) == pkWords.getD (2 * i + (msg.getD i false).toNat) []

attribute [local fun_prop] computableInPolyTime_frames IsPPTOn.replicate

@[program_certificate]
theorem isPPTOn_lamportKeyGen {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    IsPPTOn encUnary (encProd encBits encBits) (lamportKeyGen f) := by
  realize_ppt [lamportKeyGen]

@[program_certificate]
theorem isPPTOn_lamportSign :
    IsPPTOn (encProd encBits encBits) encBits (fun p => lamportSign p.1 p.2) := by
  realize_ppt [lamportSign]

@[program_certificate]
theorem computableInPolyTime_lamportVerify {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => lamportVerify f p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBool := by
  realize_ppt [lamportVerify]

@[simp]
private theorem frames_encList_bits (l : List (List Bool)) :
    frames (encList encBits l) = l := by
  rw [frames_encList]
  exact List.map_id l

theorem lamportVerify_lamportSign (f : List Bool → List Bool) (n : ℕ)
    (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (lamportKeyGen f n)).support)
    (msg : List Bool) (hmsg : msg.length = n)
    (sig : List Bool) (hsig : sig ∈ (ProbComp.eval (lamportSign keys.2 msg)).support) :
    lamportVerify f keys.1 msg sig = true := by
  supp_cases hkeys [lamportKeyGen] with ⟨skWords, hskWords, rfl⟩
  obtain ⟨hskLen, hskElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hskWords
  supp_cases hsig [lamportSign, frames_encList_bits, hskLen, hmsg, beq_self_eq_true, ↓reduceIte]
  simp only [lamportVerify, frames_encList_bits, List.length_map, List.length_range, hskLen, hmsg,
    beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  intro i hi
  have h2i : 2 * i + (msg.getD i false).toNat < skWords.length := by
    have := Bool.toNat_le (msg.getD i false)
    omega
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
    List.getD_eq_getElem (skWords.map f) _ (by simpa only [List.length_map] using h2i),
    List.getElem_map, List.getD_eq_getElem _ _ h2i]
  exact ⟨BitString.length_of_mem_support_uniformList
    (BitString.eval_sampleList n ▸ hskElem _ (List.getElem_mem h2i)), rfl⟩

/-- Lamport's one-time digital signature scheme built from any polynomial-time function `f`. -/
@[expose] noncomputable def lamportScheme (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) : SignatureScheme where
  keyGen := lamportKeyGen f
  sign := lamportSign
  verify := lamportVerify f
  keyGen_ppt := isPPTOn_lamportKeyGen hf
  sign_ppt := isPPTOn_lamportSign
  verify_polyTime := (computableInPolyTime_lamportVerify hf)
  verify_sign := lamportVerify_lamportSign f

/-! ### Security reduction for Lamport's one-time signature scheme -/

private theorem two_mul_add_toNat_div_two (i : ℕ) (b : Bool) :
    (2 * i + b.toNat) / 2 = i := by
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem eval_replicate_split {α : Type} (prog : ProbComp α) {m j : ℕ} (hj : j < m) :
    ProbComp.eval (OracleComp.replicate m prog) =
      (do
        let xStar ← ProbComp.eval prog
        let front ← ProbComp.eval (OracleComp.replicate j prog)
        (ProbComp.eval (OracleComp.replicate (m - j - 1) prog)).map fun back =>
          front ++ xStar :: back) := by
  conv_lhs => rw [show m = j + (m - j - 1 + 1) by omega, OracleComp.replicate_add,
    OracleComp.replicate_succ]
  simp only [pmf_norm]
  rw [PMF.bind_comm]
  rfl

private def agreeAt (n j : ℕ) (req : List Bool) : Prop :=
  req.length = n → ∀ k ∈ List.range n, 2 * k + (req.getD k false).toNat ≠ j

private theorem lamportSign_eq_of_agreeAt {n j : ℕ} (hj : j < 2 * n)
    {w : List (List Bool)} (hw : w.length = 2 * n) {req : List Bool}
    (hagree : agreeAt n j req) :
    lamportSign (encList encBits w) req =
      lamportSign (encList encBits (w.take j ++ [] :: w.drop (j + 1))) req := by
  have htake : (w.take j).length = j := List.length_take_of_le (by omega)
  have hlen2 : (w.take j ++ [] :: w.drop (j + 1)).length = 2 * n := by
    simp only [List.length_append, List.length_cons, List.length_drop, htake, hw]; omega
  simp only [lamportSign, frames_encList_bits, hw, hlen2]
  split_ifs with hreq
  · have hreq_len : req.length = n := by simp only [beq_iff_eq] at hreq; omega
    congr 2
    refine List.map_congr_left fun k hk => ?_
    have hsplit : w = w.take j ++ w.getD j [] :: w.drop (j + 1) := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_cons_drop, List.take_append_drop]
    conv_lhs => rw [hsplit]
    exact List.getD_append_cons_of_ne _ _ _ _ _ (htake.symm ▸ hagree hreq_len k (hreq_len ▸ hk))
  · rfl

private theorem exists_unqueried_index {n : ℕ} (hn : 1 ≤ n) {msg : List Bool}
    (hmsg : msg.length = n) {queried : List (List Bool)} (hqlen : queried.length ≤ 1)
    (hnot_mem : !queried.contains msg = true) :
    ∃ i < n, ∀ r ∈ queried, agreeAt n (2 * i + (msg.getD i false).toNat) r := by
  rcases queried with _ | ⟨req, _ | ⟨_, _⟩⟩
  · exact ⟨0, by omega, fun _ h => nomatch h⟩
  · by_cases hreq : req.length = n
    · have ⟨i, hi, hdiff⟩ : ∃ i < n, msg.getD i false ≠ req.getD i false := by
        by_contra! h
        exact absurd (List.ext_getElem (hmsg.trans hreq.symm) fun i hi₁ hi₂ => by
          simpa only [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] using
            h i (by omega)) (by simpa [List.contains_iff_mem] using hnot_mem)
      refine ⟨i, hi, fun r hr _ k _ heq => ?_⟩
      rcases List.mem_singleton.mp hr with rfl
      cases h1 : msg.getD i false <;> cases h2 : r.getD k false <;> simp_all
      all_goals omega
    · exact ⟨0, by omega, fun r hr hlen => absurd (List.mem_singleton.mp hr ▸ hlen) hreq⟩
  · simp at hqlen

/-- Sample the simulated public key and dummy signing key around a challenge `y` at index `j`. -/
@[expose] noncomputable def lamportSimKeys (f : List Bool → List Bool) (n j : ℕ) (y : List Bool) :
    ProbComp (List Bool × List Bool) := do
  let front ← OracleComp.replicate j (BitString.sampleList n)
  let back ← OracleComp.replicate (2 * n - j - 1) (BitString.sampleList n)
  return (encList encBits (front.map f ++ y :: back.map f),
    encList encBits (front ++ [] :: back))

@[program_certificate]
theorem isPPTOn_lamportSimKeys {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    IsPPTOn (encProd (encProd encUnary encBits) encUnary) (encProd encBits encBits)
      (fun q : (ℕ × List Bool) × ℕ => lamportSimKeys f q.1.1 q.2 q.1.2) := by
  realize_ppt [lamportSimKeys]

/-- Reduction that inverts `f` on challenge `y` at security parameter `n` by embedding `y` at a
uniformly sampled index `j < dyadicSize (2 * n)`. When `j < 2 * n`, embed `y` in slot `j` of a
Lamport public key and run a one-time forger; otherwise return the empty word. -/
@[expose] noncomputable def lamportInverter (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) (adversary : Forger)
    (n : ℕ) (y : List Bool) : ProbComp (List Bool) := do
  let j ← sampleDyadicIndex (2 * n)
  if j < 2 * n then do
    let (pk, sk) ← lamportSimKeys f n j y
    let ((_, sig), _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        ((lamportScheme f hf).oneTimeSigningOracle n sk)) (adversary n pk)).run []
    return (frames sig).getD (j / 2) []
  else
    return []

theorem isPPT_lamportInverter {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBits (lamportInverter f hf adversary) := by
  have := (lamportScheme f hf).isPPTOn_run_oneTimeSigningOracle hadversary
  have := isPPTOn_lamportSimKeys hf
  realize_ppt [lamportInverter]

private theorem bind_map_true_le_sum {α β : Type*} {m : ℕ} (μ : PMF α)
    (p : α → PMF β) (win : α → β → Bool)
    (q : α → ℕ → PMF β) (invWin : α → ℕ → β → Bool) (trial : Fin (dyadicSize m) → PMF Bool)
    (hpt : ∀ w ∈ μ.support, ∀ x, (p w) x * (if win w x then 1 else 0) ≤
      ∑ j : Fin (dyadicSize m),
        if j.val < m then (q w j.val) x * (if invWin w j.val x then 1 else 0) else 0)
    (htrial : ∀ j : Fin (dyadicSize m), j.val < m →
      μ.bind (fun w => (q w j.val).bind fun x => PMF.pure (invWin w j.val x)) = trial j) :
    (μ.bind (fun w => (p w).bind fun x => PMF.pure (win w x))) true ≤
      ∑ j : Fin (dyadicSize m), (trial j) true := by
  rw [PMF.bind_apply]
  refine (tsum_le_tsum (g := fun w => ∑ j : Fin (dyadicSize m),
    μ w * if j.val < m then ((q w j.val).map (invWin w j.val)) true else 0) fun w => ?_).trans ?_
  · dsimp only
    rw [← Finset.mul_sum]
    by_cases hw : w ∈ μ.support
    · refine mul_le_mul_right ((PMF.map_apply_true _ _ ▸ tsum_le_tsum (hpt w hw)).trans ?_) (μ w)
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      exact Finset.sum_le_sum fun j _ => by
        split_ifs <;> [exact (PMF.map_apply_true _ _).ge; simp]
    · simp [(PMF.apply_eq_zero_iff μ w).mpr hw]
  · rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    exact Finset.sum_le_sum fun j _ => by
      split_ifs with hj <;> [exact (htrial j hj ▸ PMF.bind_apply ..).ge; simp]

private noncomputable def lamportRunWith (f : List Bool → List Bool)
    (hf : ComputableInPolyTime f encBits encBits) (adversary : Forger)
    (n : ℕ) (pk sk : List Bool) : PMF ((List Bool × List Bool) × List (List Bool)) :=
  ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      ((lamportScheme f hf).oneTimeSigningOracle n sk)) (adversary n pk)).run [])

private def lamportDummySk (w : List (List Bool)) (j : ℕ) : List Bool :=
  encList encBits (w.take j ++ [] :: w.drop (j + 1))

private def lamportInvWin (f : List Bool → List Bool) (valid : ℕ → List Bool → Bool) (n : ℕ)
    (w : List (List Bool)) (j : ℕ)
    (out : (List Bool × List Bool) × List (List Bool)) : Bool :=
  let cand := (frames out.1.2).getD (j / 2) []
  valid n cand && f cand == f (w.getD j [])

private theorem lamport_pointwise_le {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {valid : ℕ → List Bool → Bool}
    (adversary : Forger) {n : ℕ} (hn : 1 ≤ n)
    (hvalid : ∀ w : List Bool, w.length = n → valid n w = true)
    {w : List (List Bool)} (hw_len : w.length = 2 * n)
    (out : (List Bool × List Bool) × List (List Bool)) :
    let pk := encList encBits (w.map f)
    lamportRunWith f hf adversary n pk (encList encBits w) out *
      (if (out.1.1.length == n) && !out.2.contains out.1.1 &&
          lamportVerify f pk out.1.1 out.1.2 then 1 else 0) ≤
      ∑ j : Fin (dyadicSize (2 * n)),
        if j.val < 2 * n then
          lamportRunWith f hf adversary n pk (lamportDummySk w j.val) out *
            (if lamportInvWin f valid n w j.val out then 1 else 0)
        else 0 := by
  intro pk
  cases hwin :
      ((out.1.1.length == n) && !out.2.contains out.1.1 && lamportVerify f pk out.1.1 out.1.2)
  · simp
  · by_cases hsupp : out ∈ (lamportRunWith f hf adversary n pk (encList encBits w)).support
    · have hqlen : out.2.length ≤ 1 :=
        (lamportScheme f hf).length_le_one_of_mem_support_run_oneTimeSigningOracle n
          (encList encBits w) (adversary n pk) (by rwa [← ProbOracleComp.eval_run_interpret])
      simp only [Bool.and_eq_true, beq_iff_eq] at hwin
      obtain ⟨⟨hmsg_len, hnot_mem⟩, hver⟩ := hwin
      obtain ⟨i, hi, hagree⟩ := exists_unqueried_index hn hmsg_len hqlen hnot_mem
      set jStar := 2 * i + (out.1.1.getD i false).toNat
      have hjStar_lt : jStar < 2 * n := by
        have := Bool.toNat_le (out.1.1.getD i false)
        omega
      have hrun_eq : lamportRunWith f hf adversary n pk (encList encBits w) out =
          lamportRunWith f hf adversary n pk (lamportDummySk w jStar) out := by
        simp only [lamportRunWith, ProbOracleComp.eval_run_interpret]
        exact (lamportScheme f hf).run_oneTimeSigningOracle_apply_eq_of_agree n
          (encList encBits w) (lamportDummySk w jStar)
          (fun _ hreq => lamportSign_eq_of_agreeAt hjStar_lt hw_len hreq)
          (adversary n pk) [] out.1 out.2 hagree
      have hinvWin : lamportInvWin f valid n w jStar out = true := by
        simp only [lamportVerify, pk, frames_encList_bits, Bool.and_eq_true,
          List.all_eq_true, List.mem_range, beq_iff_eq] at hver
        obtain ⟨hcand_len, hcand_eq⟩ := hver.2 i (by omega)
        simp only [lamportInvWin, jStar, two_mul_add_toNat_div_two, Bool.and_eq_true, beq_iff_eq]
        refine ⟨hvalid _ (hcand_len.trans hmsg_len), hcand_eq.trans ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp; omega : jStar < (w.map f).length), List.getElem_map,
          ← List.getD_eq_getElem _ _ (by omega : jStar < w.length)]
      refine (le_of_eq ?_).trans (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ ⟨jStar, hjStar_lt.trans (lt_dyadicSize (2 * n))⟩))
      simp [hjStar_lt, hrun_eq, hinvWin]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hsupp]

/-- **Concrete reduction bound for Lamport's one-time signature scheme `S_L`** ([BonehShoup2023],
Section 14.1, pp. 584–585): for every parameter `n` and every answer domain `valid` containing all
`n`-bit words, a one-time forger `adversary` succeeds against `lamportScheme f hf` with probability
at most `dyadicSize (2 * n)` times the inversion probability of `lamportInverter f hf adversary` in
`inversionGameOn f valid` (Definition 8.6, p. 336). Because `lamportInverter` draws its slot guess
with fair coins from `{0, …, dyadicSize (2 * n) - 1}` where `dyadicSize m = 2 ^ (Nat.log 2 m + 1)`,
the loss factor is `dyadicSize (2 * n)` (`≤ 4 * n` for `n ≥ 1`, and `2` at `n = 0`) instead of
the source's `2 * n`. -/
theorem succProbability_eufOneTimeGame_lamport_le {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    {valid : ℕ → List Bool → Bool} {n : ℕ}
    (hvalid : ∀ w : List Bool, w.length = n → valid n w = true) (adversary : Forger) :
    Game.succProbability (ProbComp.eval ((lamportScheme f hf).eufOneTimeGame adversary n)) ≤
      (dyadicSize (2 * n) : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval (inversionGameOn f valid (lamportInverter f hf adversary) n)) := by
  by_cases hn : 1 ≤ n
  · simp only [pmf_norm, SignatureScheme.eufOneTimeGame, lamportScheme, lamportKeyGen,
      inversionGameOn, lamportInverter, BitString.eval_sampleList, eval_sampleDyadicIndex]
    rw [PMF.bind_comm (BitString.uniformList n), dyadicSize_mul_succProbability_uniform]
    simp only [Game.succProbability, ← ENNReal.toNNReal_sum fun _ _ => PMF.apply_ne_top _ _]
    refine ENNReal.toNNReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _) ?_
    apply bind_map_true_le_sum
      (q := fun w j =>
        lamportRunWith f hf adversary n (encList encBits (w.map f)) (lamportDummySk w j))
      (invWin := lamportInvWin f valid n)
    · exact fun w hw => lamport_pointwise_le hf adversary hn hvalid
        ((ProbComp.mem_support_replicate_iff _ _ _).mp hw).1
    · intro j hj
      rw [eval_replicate_split (BitString.sampleList n) hj]
      simp only [hj, ↓reduceIte, BitString.eval_sampleList, lamportSimKeys, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun xStar _ =>
        PMF.bind_congr_on_support _ _ _ fun front hfront =>
        PMF.bind_congr_on_support _ _ _ fun back _ => ?_
      have hfl : front.length = j.val := ((ProbComp.mem_support_replicate_iff _ _ _).mp hfront).1
      simp [lamportScheme, lamportRunWith, lamportDummySk, lamportInvWin, ← hfl]
  · obtain rfl : n = 0 := by omega
    have hinv0 : ProbComp.eval (inversionGameOn f valid (lamportInverter f hf adversary) 0) =
        PMF.pure true := by
      simp [inversionGameOn, lamportInverter, BitString.eval_sampleList, pmf_norm, PMF.map,
        PMF.bind_const, hvalid [] rfl]
    simp only [hinv0, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, mul_one]
    exact (Game.succProbability_le_one _).trans (by exact_mod_cast dyadicSize_pos 0)

/-- **One-time security of the basic Lamport signature scheme `S_L`** ([BonehShoup2023],
Section 14.1, pp. 584–585; Theorem 14.1, p. 584 is the one-bit case; general security follows from
Theorem 14.2, p. 587; historical attribution to [Lamport1979], whose primary technical report was
not inspected): if `f` is one-way on an answer domain `valid` containing every `n`-bit word
(`OneWayOn f valid`, [BonehShoup2023], Section 8.11.1, Definition 8.6, p. 336), then
`lamportScheme f` is existentially unforgeable under a one-time adaptive chosen-message attack
(`OneTimeEUFCMA`, [BonehShoup2023], Definition 14.1, p. 583; Attack Game 13.1, pp. 529–530).

With `valid n w = decide (w.length = n)` the assumption is Definition 8.6 on `X = {0,1}ⁿ` (wider
predicates, such as `fun _ _ => true` for `OneWay`, give stronger assumptions). Material deviations
from [BonehShoup2023], Section 14.1:
* Message length `v` equals the security parameter `n` (`{0,1}ⁿ`), with `X = {0,1}ⁿ` and framing
  encoding `encList encBits` for keys and signatures. The total decoder `frames` also accepts
  non-canonical final frames (e.g., `[true, false]` and `[true, false, true]` alongside
  `[true, false, false]` for `[[false]]`); this is sound for `OneTimeEUFCMA` (which requires a
  fresh message, and `lamportInverter` uses the same `frames` decoder), though `lamportScheme` is
  malleable on the same message and thus not strongly unforgeable (`SUF-CMA`).
* The edge case `n = 0` is admitted: `M = {[]}` with `pk = sk = sig = []`, where both the
  one-time signature game and `inversionGameOn` (via `lamportInverter` returning `[]`) can be won
  with probability `1`, and the concrete bound holds trivially (`≤ 1 ≤ 2 = dyadicSize 0 * 1`).
* Adversaries and reductions are uniform strict PPT (`IsPPT`, `IsOraclePPT`) receiving `n` in unary.
* The reduction `lamportInverter` draws its slot guess with fair coins from
  `{0, …, dyadicSize (2 * n) - 1}` (`dyadicSize (2 * n) ≤ 4 * n` for `n ≥ 1`, `2` at `n = 0`),
  giving `SIGadv[A, S_L] ≤ dyadicSize (2 * n) * OWadv[B, f]`
  (`succProbability_eufOneTimeGame_lamport_le`) for one-query forger `A` and `B` scored on `valid`
  via `inversionGameOn`, instead of the source's factor `2 * n`. -/
theorem OneWayOn.oneTimeEUFCMA_lamport {f : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} (hf : OneWayOn f valid)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true) :
    (lamportScheme f hf.polyTime).OneTimeEUFCMA := by
  refine SignatureScheme.OneTimeEUFCMA.of_negligible fun adversary hadversary => ?_
  have hinv_neg := hf.negligible (lamportInverter f hf.polyTime adversary)
    (isPPT_lamportInverter hf.polyTime hadversary)
  negligible using fun n =>
    succProbability_eufOneTimeGame_lamport_le hf.polyTime (hvalid n) adversary

/-- Any function one-way on a domain containing every `n`-bit word implies the existence of a
one-time EUF-CMA secure signature scheme. -/
theorem OneWayOn.exists_oneTimeSignature {f : List Bool → List Bool}
    {valid : ℕ → List Bool → Bool} (hf : OneWayOn f valid)
    (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true) :
    ∃ S : SignatureScheme, S.OneTimeEUFCMA :=
  ⟨lamportScheme f hf.polyTime, hf.oneTimeEUFCMA_lamport hvalid⟩

/-- Any one-way function implies the existence of a one-time EUF-CMA secure signature scheme. -/
theorem OneWay.exists_oneTimeSignature {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ S : SignatureScheme, S.OneTimeEUFCMA :=
  hf.oneWayOn.exists_oneTimeSignature fun _ _ _ => rfl

/-- **Equivalence between one-way functions and one-time digital signatures**: a one-way function
exists if and only if a one-time EUF-CMA secure uniform signature scheme exists. -/
theorem exists_oneWay_iff_exists_oneTimeSignature :
    (∃ f, OneWay f) ↔ (∃ S : SignatureScheme, S.OneTimeEUFCMA) :=
  ⟨fun ⟨_, hf⟩ => hf.exists_oneTimeSignature, fun ⟨_, hS⟩ => hS.exists_oneWay⟩

end Cslib.Crypto
