/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
public import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Protocols.OPRF.Scheme
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.UnitSampling
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational ROM security of Diffie–Hellman OPRF (`OPRF1` and `OPRF2`)

Building on `CslibFrontier/Crypto/Protocols/OPRF/Scheme.lean`, this module formalizes the
random-oracle pseudorandomness of `F'(k, x) := H'(x, k • H(x))` ([BonehShoup2023], Section 11.6.3,
eq. (11.21), pp. 454–456) and its certified strict-PPT reduction to standard Computational
Diffie–Hellman (`CDH`) ([BonehShoup2023], Exercise 11.3, p. 458), together with the
deviating-sender wrong-output randomness bound for `OPRF2` (p. 456).

* **ROM PRF game (`oprfPRFWordRealGame`, `oprfPRFWordIdealGame`, `OPRFWordPRF`):** models a
  fair-coin word distinguisher given `(n, d, pk)` (`pk = F.encode d (k • g)` when
  `includePK = true` for `OPRF2`, and `pk = []` when `includePK = false` for `OPRF1`) and oracle
  access `OPRFOp` to `.hashIn` (`H`), `.hashOut` (`H'`), and `.eval` (`F'(k, ·)` in real vs. an
  independent random function `R(·)` in ideal).
* **Certified CDH reduction (`oprfToCDHWord`, `isPPTOn_oprfToCDHWord`, `CDH.oprfWordPRF`):** using
  commuting random-oracle presampling (`RandomOracle.answer_comm`) for `H`-queries, `CloseTo`
  uniform-exponent hops, `ProbOracleComp.closeTo_runWith_of_untilBad_inv`, and
  `CDH.negligible_expected_inv_order`, standard `F.toPrimeOrderGroupFamily.CDH setup` (zero novel
  hardness assumptions!) implies both `OPRF2` (`includePK = true`) and `OPRF1`
  (`includePK = false`) word-level ROM PRF security whenever `setup` has polynomially bounded
  description and group-element encodings.
* **Deviating-sender `OPRF2` security (`oprf2_deviating_sender_hit_le`,
  `closeTo_oprf2_deviating_sender_rom_eval`):** when a deviating `OPRF2` sender adds `dev v ≠ 0` to
  `k • v`, the fair-coin receiver's unblinded output hits any fixed set of `Q` sender queries to
  `H'` with probability at most `Q / (F.order d - 1) + 2 / 2 ^ n`, leaving `H'(x, unblinded)` close
  to uniform.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.OPRFOp`: ROM OPRF adversary oracle operations (`.hashIn`, `.hashOut`,
  `.eval`).
* `Cslib.Crypto.Protocols.OPRF.OPRFCDHState`: memoization-cache state for `oprfCDHHandler`.
* `Cslib.Crypto.Protocols.OPRF.encOPRFPRFInput`: input encoding `(n, d, pk)` for ROM OPRF
  distinguishers.
* `Cslib.Crypto.Protocols.OPRF.oprfPRFWordRealGame`,
  `Cslib.Crypto.Protocols.OPRF.oprfPRFWordIdealGame`,
  `Cslib.Crypto.Protocols.OPRF.OPRFWordPRF`: fair-coin word-level ROM PRF games and security notion.
* `Cslib.Crypto.Protocols.OPRF.oprfToCDHWord`: certified strict-PPT reduction from `OPRFWordPRF` to
  word-level `WordCDH`.

## Main results

* `Cslib.Crypto.Protocols.OPRF.isPPTOn_oprfToCDHWord`: uniform strict-PPT certificate for
  `oprfToCDHWord`.
* `Cslib.Crypto.Protocols.OPRF.WordCDH.oprfWordPRF`,
  `Cslib.Crypto.Protocols.OPRF.CDH.oprfWordPRF`: `F.WordCDH setup` (and
  `F.toPrimeOrderGroupFamily.CDH setup` when decodable) implies
  `OPRFWordPRF F setup includePK outLen` for both `OPRF2` (`true`) and `OPRF1` (`false`).
* `Cslib.Crypto.Protocols.OPRF.oprf2_deviating_sender_hit_le`,
  `Cslib.Crypto.Protocols.OPRF.closeTo_oprf2_deviating_sender_rom_eval`: `OPRF2` deviating-sender
  output randomness bounds.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.6.3 (eq. (11.21), `OPRF1`, `OPRF2`, pp. 454–456) and
  Exercise 11.3 (p. 458).
-/

public section

namespace Cslib.Crypto.Protocols.OPRF

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Oracle interface, games, and security definition -/

/-- Oracle operations available to a ROM distinguisher against Diffie–Hellman OPRF: `hashIn`
queries `H : {0,1}^* → G`, `hashOut` queries `H' : {0,1}^* × G → {0,1}^ℓ` (on words), and
`eval` queries the OPRF evaluation oracle `x ↦ H'(x, k • H(x))` (real) or `R(x)` (ideal). -/
inductive OPRFOp where
  /-- Evaluate the hash-to-group random oracle `H(x)`. -/
  | hashIn
  /-- Evaluate the output random oracle `H'(q)` (`(x, w)` framed via `encProd encBits encBits`). -/
  | hashOut
  /-- Evaluate the OPRF oracle at `x`. -/
  | eval
  deriving DecidableEq

instance : FinEnum OPRFOp :=
  FinEnum.ofList [.hashIn, .hashOut, .eval] (by intro x; cases x <;> simp)

/-- Word encoding of ROM OPRF distinguisher inputs `(n, d, pk)`. -/
abbrev encOPRFPRFInput (F : PrimeOrderGroupFamily) :
    (ℕ × F.Desc × List Bool) ↪ List Bool :=
  encProd encUnary (encProd F.encDesc encBits)

/-- Fair-coin group-element word sampler `F.encode d ((e : ZMod (F.order d)) • F.generator d)` with
`e ← F.sampleExp n d`. -/
@[expose] noncomputable def oprfSampleGroupWord (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool) :=
  (fun e => F.smul (d, e, F.encode d (F.generator d))) <$> F.sampleExp n d

/-- Real ROM OPRF oracle handler using lazy association-list memoization: `.hashIn` queries
`H(x)` (`cH`), `.hashOut` queries `H'(q)` (`cH'`), and `.eval` returns `H'(encProd (x, k • H(x)))`
updating both `cH` and `cH'`. -/
@[expose] noncomputable def oprfPRFRealHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (req : OPRFOp × List Bool) :
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun (cH, cH') =>
    match req.1 with
    | .hashIn => do
      let (hWord, cH₁) ← memoize (fun _ => oprfSampleGroupWord F n d) req.2 cH
      return (hWord, (cH₁, cH'))
    | .hashOut => do
      let (y, cH₁') ← memoize (fun _ => BitString.sampleList outLen) req.2 cH'
      return (y, (cH, cH₁'))
    | .eval => do
      let (hWord, cH₁) ← memoize (fun _ => oprfSampleGroupWord F n d) req.2 cH
      let wWord := F.smul (d, k, hWord)
      let qWord := encProd encBits encBits (req.2, wWord)
      let (y, cH₁') ← memoize (fun _ => BitString.sampleList outLen) qWord cH'
      return (y, (cH₁, cH₁'))

/-- Ideal ROM OPRF oracle handler using three independent lazy random oracles (`cH`, `cH'`,
`cEval`). An `.eval` query evaluates a fresh independent random function `R(x)` (`cEval`). -/
@[expose] noncomputable def oprfPRFIdealHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (req : OPRFOp × List Bool) :
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool) ×
        List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn => do
      let (hWord, cH₁) ← memoize (fun _ => oprfSampleGroupWord F n d) req.2 cH
      return (hWord, (cH₁, cH', cEval))
    | .hashOut => do
      let (y, cH₁') ← memoize (fun _ => BitString.sampleList outLen) req.2 cH'
      return (y, (cH, cH₁', cEval))
    | .eval => do
      let (y, cEval₁) ← memoize (fun _ => BitString.sampleList outLen) req.2 cEval
      return (y, (cH, cH', cEval₁))

/-- Real ROM OPRF game ([BonehShoup2023], eq. (11.21), pp. 454–456): draws `d ← setup n` and
key pair `kp ← oprfKeyGenWord F n d`, passes `pk = kp.publicKey` (`OPRF2`, `includePK = true`) or
`[]` (`OPRF1`, `includePK = false`), and runs `adversary` against `oprfPRFRealHandler`. -/
@[expose] noncomputable def oprfPRFWordRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let kp ← oprfKeyGenWord F n d
    let pk := if includePK then kp.publicKey else []
    Prod.fst <$> ((adversary (n, d, pk)).runState fun q =>
      oprfPRFRealHandler F n d (outLen n) kp.secretKey q).run ([], [])

/-- Ideal ROM OPRF game: draws `d ← setup n` and key pair `kp ← oprfKeyGenWord F n d`, passes `pk`
as in the real game, and runs `adversary` against the independent random function `.eval` of
`oprfPRFIdealHandler`. -/
@[expose] noncomputable def oprfPRFWordIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let kp ← oprfKeyGenWord F n d
    let pk := if includePK then kp.publicKey else []
    Prod.fst <$> ((adversary (n, d, pk)).runState fun q =>
      oprfPRFIdealHandler F n d (outLen n) q).run ([], [], [])

/-- Word-level ROM pseudorandomness of the Diffie–Hellman OPRF ([BonehShoup2023], §11.6.3,
eq. (11.21)): every uniform strict oracle-PPT adversary has negligible advantage distinguishing the
real `F'(k, x) = H'(x, k • H(x))` game (`oprfPRFWordRealGame`) from the ideal random-function
game (`oprfPRFWordIdealGame`). Setting `includePK = true` models `OPRF2` (with public key
`u = k • g`) and `includePK = false` models `OPRF1` (without public key). -/
@[expose] def OPRFWordPRF (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (includePK : Bool) (outLen : ℕ → ℕ) : Prop :=
  ∀ adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool,
    IsOraclePPTOn (encOPRFPRFInput F) encBool adversary →
      Negligible fun n =>
        Game.advantage (oprfPRFWordRealGame F setup includePK outLen adversary n)
          (oprfPRFWordIdealGame F setup includePK outLen adversary n)

/-! ### Certified strict-PPT CDH reduction (`oprfToCDHWord`) -/

/-- State of the CDH reduction's simulated oracle caches: `cH` stores blinding exponents for `H`,
`cH'` caches `H'`, and `cEval` caches ideal `.eval` replies. -/
@[ext] structure OPRFCDHState where
  /-- Memoized blinding exponents for `.hashIn` queries. -/
  cH : List (List Bool × ℕ)
  /-- Memoized outputs for `.hashOut` queries. -/
  cH' : List (List Bool × List Bool)
  /-- Memoized outputs for `.eval` queries. -/
  cEval : List (List Bool × List Bool)
  deriving DecidableEq

private enc_structure encOPRFCDHState : OPRFCDHState where
  cH : (encMemoCache encBits encNat),
  cH' : (encMemoCache encBits encBits),
  cEval : (encMemoCache encBits encBits)

/-- CDH reduction's simulated oracle handler for `OPRFOp`: answers `.hashIn` by sampling
`r ← F.sampleNonzeroExp n d` (memoized as `(x, r)` in `cH`) and returning `r • vWord`, `.hashOut`
via `cH'`, and `.eval` by populating `cH` identically and returning a fresh random value from
`cEval`. -/
@[expose] noncomputable def oprfCDHHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord : List Bool) (req : OPRFOp × List Bool) :
    StateT OPRFCDHState ProbComp (List Bool) :=
  fun st =>
    match req.1 with
    | .hashIn =>
      (fun (r, cH₁) => (F.smul (d, r, vWord), ⟨cH₁, st.cH', st.cEval⟩)) <$>
        memoize (fun _ => F.sampleNonzeroExp n d) req.2 st.cH
    | .hashOut =>
      (fun (y, cH₁') => (y, ⟨st.cH, cH₁', st.cEval⟩)) <$>
        memoize (fun _ => BitString.sampleList outLen) req.2 st.cH'
    | .eval => do
      let (_, cH₁) ← memoize (fun _ => F.sampleNonzeroExp n d) req.2 st.cH
      (fun (y, cEval₁) => (y, ⟨cH₁, st.cH', cEval₁⟩)) <$>
        memoize (fun _ => BitString.sampleList outLen) req.2 st.cEval

/-- Dispatching `oprfCDHHandler` on `.hashIn` memoizes a nonzero exponent in `cH` and returns
`r • vWord`. -/
@[simp, scoped grind =]
theorem oprfCDHHandler_hashIn (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord x : List Bool) (st : OPRFCDHState) :
    oprfCDHHandler F n d outLen vWord (.hashIn, x) st =
      (fun (r, cH₁) => (F.smul (d, r, vWord), ⟨cH₁, st.cH', st.cEval⟩)) <$>
        memoize (fun _ => F.sampleNonzeroExp n d) x st.cH := rfl

/-- Dispatching `oprfCDHHandler` on `.hashOut` memoizes `BitString.sampleList` in `cH'`. -/
@[simp, scoped grind =]
theorem oprfCDHHandler_hashOut (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord q : List Bool) (st : OPRFCDHState) :
    oprfCDHHandler F n d outLen vWord (.hashOut, q) st =
      (fun (y, cH₁') => (y, ⟨st.cH, cH₁', st.cEval⟩)) <$>
        memoize (fun _ => BitString.sampleList outLen) q st.cH' := rfl

/-- Dispatching `oprfCDHHandler` on `.eval` populates `cH` and memoizes `BitString.sampleList` in
`cEval`. -/
@[simp, scoped grind =]
theorem oprfCDHHandler_eval (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (vWord x : List Bool) (st : OPRFCDHState) :
    oprfCDHHandler F n d outLen vWord (.eval, x) st =
      (do let (_, cH₁) ← memoize (fun _ => F.sampleNonzeroExp n d) x st.cH
          (fun (y, cEval₁) => (y, ⟨cH₁, st.cH', cEval₁⟩)) <$>
            memoize (fun _ => BitString.sampleList outLen) x st.cEval) := rfl

/-- Explicit word-level CDH reduction ([BonehShoup2023], Exercise 11.3, p. 458): on CDH challenge
`(d, uWord, vWord)`, returns `F.encode d 0` immediately if `vWord = F.encode d 0`; otherwise runs
`adversary (n, d, pk)` against `oprfCDHHandler`, picks a uniformly sampled entry index `idx` from
`cH'`, decodes `q = encProd encBits encBits (x, w)` via `(undelimit q, dropDelimited q)`, looks up
the blinding factor `r` for `x` in `cH`, and outputs `F.smul (d, invExpNat F d r, w)`. -/
@[expose] noncomputable def oprfToCDHWord (F : PrimeOrderGroupFamily) (includePK : Bool)
    (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool)
    (n : ℕ) (inst : F.Desc × List Bool × List Bool) : ProbComp (List Bool) :=
  let (d, uWord, vWord) := inst
  if vWord == F.encode d 0 then
    return F.encode d 0
  else do
    let pk := if includePK then uWord else []
    let (_, st) ←
      ((adversary (n, d, pk)).runState fun req =>
        oprfCDHHandler F n d (outLen n) vWord req).run ⟨[], [], []⟩
    let idx ← ProbComp.sampleModIndex n st.cH'.length
    let qWord := (st.cH'.getD idx ([], [])).1
    let xWord := undelimit qWord
    let wWord := dropDelimited qWord
    match st.cH.lookup xWord with
    | some r => return F.smul (d, invExpNat F d r, wWord)
    | none => return F.encode d 0

private def extractOPRFCDH (F : PrimeOrderGroupFamily) (d : F.Desc)
    (st : OPRFCDHState) (idx : ℕ) : List Bool :=
  let qWord := (st.cH'.getD idx ([], [])).1
  (st.cH.find? (fun entry => undelimit qWord == entry.1)).elim (F.encode d 0) fun entry =>
    F.smul (d, invExpNat F d entry.2, dropDelimited qWord)

private theorem extractOPRFCDH_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (st : OPRFCDHState) (idx : ℕ) :
    extractOPRFCDH F d st idx =
      match st.cH.lookup (undelimit (st.cH'.getD idx ([], [])).1) with
      | some r => F.smul (d, invExpNat F d r, dropDelimited (st.cH'.getD idx ([], [])).1)
      | none => F.encode d 0 := by
  simp only [extractOPRFCDH, List.lookup_eq_map_find?]
  cases st.cH.find? (fun entry => undelimit (st.cH'.getD idx ([], [])).1 == entry.1) <;> rfl

private theorem isPPTOn_oprfCDHHandlerStep {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn (encProd F.encWordCDHInput (encProd (encProd (encFinEnum OPRFOp) encBits)
        encOPRFCDHState)) (encProd encBits encOPRFCDHState) fun p =>
      oprfCDHHandler F p.1.1 p.1.2.1 (outLen p.1.1) p.1.2.2.2 p.2.1 p.2.2 := by
  let enc := encProd F.encWordCDHInput
    (encProd (encProd (encFinEnum OPRFOp) encBits) encOPRFCDHState)
  have hop : ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool × List Bool) ×
      (OPRFOp × List Bool) × OPRFCDHState => p.2.1.1) enc (encFinEnum OPRFOp) := by polytime
  have h1 : IsPPTOn enc (encProd encBits encOPRFCDHState) fun p =>
      (fun rc : ℕ × List (List Bool × ℕ) =>
        (F.smul (p.1.2.1, rc.1, p.1.2.2.2), ⟨rc.2, p.2.2.cH', p.2.2.cEval⟩)) <$>
        memoize (fun _ => F.sampleNonzeroExp p.1.1 p.1.2.1) p.2.1.2 p.2.2.cH := by ppt
  have h2 : IsPPTOn enc (encProd encBits encOPRFCDHState) fun p =>
      (fun yc : List Bool × List (List Bool × List Bool) =>
        (yc.1, ⟨p.2.2.cH, yc.2, p.2.2.cEval⟩)) <$>
        memoize (fun _ => BitString.sampleList (outLen p.1.1)) p.2.1.2 p.2.2.cH' := by ppt
  have h3 : IsPPTOn enc (encProd encBits encOPRFCDHState) fun p =>
      (memoize (fun _ => F.sampleNonzeroExp p.1.1 p.1.2.1) p.2.1.2 p.2.2.cH).bind fun rcH =>
        (fun yc : List Bool × List (List Bool × List Bool) =>
          (yc.1, ⟨rcH.2, p.2.2.cH', yc.2⟩)) <$>
          memoize (fun _ => BitString.sampleList (outLen p.1.1)) p.2.1.2 p.2.2.cEval := by ppt
  refine (IsPPTOn.cond (hop.beq (.const .hashIn)) h1
    (IsPPTOn.cond (hop.beq (.const .hashOut)) h2 h3)).congr fun ⟨⟨_, _, _, _⟩, ⟨op, _⟩, _⟩ => ?_
  cases op <;> simp

private theorem memoize_encBits_size_le {β : Type} (encV : β ↪ List Bool) (samp : ProbComp β)
    (req : List Bool) (c : List (List Bool × β)) (B : ℕ)
    (hc : ∀ e ∈ c, (encV e.2).length ≤ B)
    (hs : ∀ y ∈ (ProbComp.eval samp).support, (encV y).length ≤ B)
    {v : β} {c₁ : List (List Bool × β)}
    (hm : (v, c₁) ∈ (ProbComp.eval (memoize (fun _ => samp) req c)).support) :
    (encV v).length ≤ B ∧ (∀ e ∈ c₁, (encV e.2).length ≤ B) ∧
      (encMemoCache encBits encV c₁).length ≤
        (encMemoCache encBits encV c).length + (4 * req.length + 2 * B + 3) := by
  rw [ProbComp.eval_memoize] at hm
  obtain ⟨hv, hc₁, hg⟩ := memoize_call_size_le encBits encV (fun _ => ProbComp.eval samp)
    req c B hc hs (v, c₁) hm
  rw [encBits_apply] at hg
  dsimp only at hg
  exact ⟨hv, hc₁, by omega⟩

private theorem oprfCDHHandler_size_bounds {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    ∃ (bU maxVal : ℕ × F.Desc × List Bool × List Bool → ℕ),
      ComputableInPolyTime maxVal F.encWordCDHInput encUnary ∧
      (∀ (a : ℕ × F.Desc × List Bool × List Bool) (req : OPRFOp × List Bool) (st : OPRFCDHState),
        ((∀ e ∈ st.cH, (encNat e.2).length ≤ bU a) ∧
          (∀ e ∈ st.cH', e.2.length ≤ maxVal a) ∧
          (∀ e ∈ st.cEval, e.2.length ≤ maxVal a)) →
        ∀ res ∈ (ProbComp.eval (oprfCDHHandler F a.1 a.2.1 (outLen a.1) a.2.2.2 req st)).support,
          ((∀ e ∈ res.2.cH, (encNat e.2).length ≤ bU a) ∧
            (∀ e ∈ res.2.cH', e.2.length ≤ maxVal a) ∧
            (∀ e ∈ res.2.cEval, e.2.length ≤ maxVal a)) ∧
          res.1.length ≤ 16 * req.2.length + 6 * maxVal a + 16 ∧
          (encOPRFCDHState res.2).length ≤ (encOPRFCDHState st).length +
            (16 * req.2.length + 6 * maxVal a + 16)) := by
  have hunit : IsPPTOn F.encWordCDHInput encNat (fun a => F.sampleNonzeroExp a.1 a.2.1) := by ppt
  have hsmulP : IsPPTOn (encProd F.encWordCDHInput encNat) encBits
      (fun p => pure (F.smul (p.1.2.1, p.2, p.1.2.2.2))) := by ppt
  obtain ⟨cU, dU, hlenU⟩ := hunit.length_le
  obtain ⟨cS, dS, hlenS⟩ := hsmulP.length_le
  let bU (a : ℕ × F.Desc × List Bool × List Bool) := cU * ((F.encWordCDHInput a).length + 1) ^ dU
  let bS (a : ℕ × F.Desc × List Bool × List Bool) :=
    cS * (2 * (F.encWordCDHInput a).length + bU a + 2) ^ dS
  let maxVal (a : ℕ × F.Desc × List Bool × List Bool) := bU a + bS a + outLen a.1
  refine ⟨bU, maxVal, ?_, ?_⟩
  · have hA : ComputableInPolyTime (fun a => (F.encWordCDHInput a).length)
        F.encWordCDHInput encUnary := by polytime
    let addP {f g} (hf : ComputableInPolyTime f F.encWordCDHInput encUnary)
        (hg : ComputableInPolyTime g F.encWordCDHInput encUnary) :=
      ComputableInPolyTime.unary_add.comp (hf.prod hg)
    let polyP c d {f} (hf : ComputableInPolyTime f F.encWordCDHInput encUnary) :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const c).prod ((ComputableInPolyTime.unary_pow d).comp hf))
    have hbU := polyP cU dU (addP hA (.const 1))
    have hbS := polyP cS dS (addP (addP (ComputableInPolyTime.unary_mul.comp
      ((ComputableInPolyTime.const 2).prod hA)) hbU) (.const 2))
    exact addP (addP hbU hbS) (hout.comp (.fst _ _))
  intro a ⟨op, req⟩ st ⟨h1, h2, h3⟩ ⟨reply, st'⟩ hmem
  have hS : ∀ r, (encNat r).length ≤ bU a → (F.smul (a.2.1, r, a.2.2.2)).length ≤ bS a :=
    fun r hr => (hlenS (a, r) _ (by simp [ProbComp.eval_pure])).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        have : (encProd F.encWordCDHInput encNat (a, r)).length ≤
          2 * (F.encWordCDHInput a).length + bU a + 1 := by enc_len
        omega) _))
  have hB : ∀ y ∈ (ProbComp.eval (BitString.sampleList (outLen a.1))).support,
      (encBits y).length ≤ maxVal a := fun y hy => by
    have := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hy)
    simp only [encBits_apply, maxVal]
    omega
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCDHHandler_hashIn] with ⟨⟨r, cH₁⟩, hmr, rfl, rfl⟩
    obtain ⟨hr, hcH₁, hg⟩ := memoize_encBits_size_le encNat _ req st.cH (bU a) h1 (hlenU a) hmr
    have hsm := hS r hr
    refine ⟨⟨hcH₁, h2, h3⟩, by dsimp only [maxVal]; omega, ?_⟩
    simp only [encOPRFCDHState_apply, maxVal] at hg ⊢
    enc_len
  · supp_cases hmem [oprfCDHHandler_hashOut] with ⟨⟨y, cH₁'⟩, hmy, rfl, rfl⟩
    obtain ⟨hy, hcH₁', hg⟩ := memoize_encBits_size_le encBits _ req st.cH' (maxVal a) h2 hB hmy
    refine ⟨⟨h1, hcH₁', h3⟩, by dsimp only [encBits_apply] at hy ⊢; omega, ?_⟩
    simp only [encOPRFCDHState_apply]
    enc_len
  · supp_cases hmem [oprfCDHHandler_eval] with ⟨⟨r, cH₁⟩, hmr, ⟨y, cEval₁⟩, hmy, rfl, rfl⟩
    obtain ⟨_, hcH₁, hgH⟩ := memoize_encBits_size_le encNat _ req st.cH (bU a) h1 (hlenU a) hmr
    obtain ⟨hy, hcEval₁, hgE⟩ := memoize_encBits_size_le encBits _ req st.cEval (maxVal a) h3 hB hmy
    refine ⟨⟨hcH₁, h2, hcEval₁⟩, by dsimp only [encBits_apply] at hy ⊢; omega, ?_⟩
    simp only [encOPRFCDHState_apply, maxVal] at hgH hgE ⊢
    enc_len

/-- `oprfToCDHWord` is uniform strict PPT whenever `outLen` is computable in polynomial time
(in unary) and `adversary` is uniform strict oracle-PPT. -/
@[program_certificate]
theorem isPPTOn_oprfToCDHWord {F : PrimeOrderGroupFamily} {includePK : Bool}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool}
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encBool adversary) :
    IsPPTOn F.encWordCDHInput encBits
      (fun x => oprfToCDHWord F includePK outLen adversary x.1 x.2) := by
  obtain ⟨bU, maxVal, hmaxVal, hbounds⟩ := oprfCDHHandler_size_bounds (F := F) hout
  let encS := encProd F.encWordCDHInput (encProd encBool encOPRFCDHState)
  let prepare (a : ℕ × F.Desc × List Bool × List Bool) : ℕ × F.Desc × List Bool :=
    (a.1, a.2.1, if includePK then a.2.2.1 else [])
  have hprep : ComputableInPolyTime prepare F.encWordCDHInput (encOPRFPRFInput F) := by
    cases includePK <;> dsimp only [prepare, Bool.false_eq_true, ↓reduceIte] <;> polytime
  have hrun : IsPPTOn F.encWordCDHInput (encProd encBool encOPRFCDHState) fun a =>
      ((adversary (prepare a)).runState fun req =>
        oprfCDHHandler F a.1 a.2.1 (outLen a.1) a.2.2.2 req).run ⟨[], [], []⟩ :=
    hA.isPPTOn_runState (operationEncoding := encFinEnum OPRFOp)
      (resources := fun a (q : List Bool) => 16 * q.length + 6 * maxVal a + 16)
      hprep (isPPTOn_oprfCDHHandlerStep hout) (.const (⟨[], [], []⟩ : OPRFCDHState))
      (fun a st => (∀ e ∈ st.cH, (encNat e.2).length ≤ bU a) ∧
        (∀ e ∈ st.cH', e.2.length ≤ maxVal a) ∧ (∀ e ∈ st.cEval, e.2.length ≤ maxVal a))
      (by simp) (by polytime) hbounds
  have hidx : IsPPTOn encS encUnary
      fun p : (ℕ × F.Desc × List Bool × List Bool) × (Bool × OPRFCDHState) =>
        ProbComp.sampleModIndex p.1.1 p.2.2.cH'.length :=
    isPPTOn_sampleModIndex (by polytime)
      (ComputableInPolyTime.length_list' (encA := encProd encBits encBits) (by polytime))
  have hextract : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc × List Bool × List Bool) × (Bool × OPRFCDHState)) × ℕ =>
        extractOPRFCDH F q.1.1.2.1 q.1.2.2 q.2) (encProd encS encUnary) encBits := by
    realize_ppt [extractOPRFCDH]
  have hmain : IsPPTOn F.encWordCDHInput encBits fun a =>
      if a.2.2.2 == F.encode a.2.1 0 then return F.encode a.2.1 0
      else do
        let r ← ((adversary (prepare a)).runState fun req =>
          oprfCDHHandler F a.1 a.2.1 (outLen a.1) a.2.2.2 req).run ⟨[], [], []⟩
        let idx ← ProbComp.sampleModIndex a.1 r.2.cH'.length
        return extractOPRFCDH F a.2.1 r.2 idx := by realize_ppt
  refine hmain.congr fun a => ?_
  by_cases hzero : a.2.2.2 == F.encode a.2.1 0
  · simp only [oprfToCDHWord, hzero, ↓reduceIte]
  · simp only [oprfToCDHWord, prepare, hzero, Bool.false_eq_true, ↓reduceIte, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun idx => ?_))
    rw [extractOPRFCDH_eq]
    cases r.2.cH.lookup (undelimit (r.2.cH'.getD idx ([], [])).1) <;> simp [pmf_norm]

/-! ### Hybrid game-hopping reduction to CDH -/

section Hybrid

private def oprfSplitPair? (q : List Bool) : Option (List Bool × List Bool) :=
  let p := (undelimit q, dropDelimited q)
  if encProd encBits encBits p = q then some p else none

@[local grind =]
private theorem oprfSplitPair?_encPair (x w : List Bool) :
    oprfSplitPair? (encProd encBits encBits (x, w)) = some (x, w) := by
  simp only [oprfSplitPair?, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, ↓reduceIte]

private theorem eq_encPair_of_oprfSplitPair?_eq_some {q : List Bool} {p : List Bool × List Bool}
    (h : oprfSplitPair? q = some p) : q = encProd encBits encBits p := by
  grind [oprfSplitPair?]

private theorem closeTo_answer_of_closeTo {Query Value : Type} [DecidableEq Query]
    {μ ν : PMF Value} {ε : ℝ≥0∞} (h : CloseTo μ ν ε) (q : Query)
    (cache : RandomOracle.Cache (fun _ : Query => Value)) :
    CloseTo (RandomOracle.answer (fun _ => μ) q cache)
      (RandomOracle.answer (fun _ => ν) q cache) ε := by
  cases hc : cache q with
  | some v =>
    simpa only [RandomOracle.answer_of_some _ _ _ _ hc] using (CloseTo.refl _).mono bot_le
  | none =>
    simpa only [RandomOracle.answer_of_none _ _ _ hc] using h.map _

private theorem answer_map_cache {α β : Type} (f : α → β) (hDist : PMF α) (x : List Bool)
    (c : RandomOracle.Cache (fun _ : List Bool => α)) :
    (RandomOracle.answer (fun _ => hDist) x c).map
        (fun (h, c₁) => (f h, fun y => (c₁ y).map f)) =
      RandomOracle.answer (fun _ => hDist.map f) x (fun y => (c y).map f) := by
  cases hc : c x with
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc,
      RandomOracle.answer_of_none _ _ _ (by simp [hc]), PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · hDist) (funext fun h => Prod.ext rfl (funext fun y => ?_))
    by_cases hy : y = x <;> simp [Function.update, hy]
  | some h =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc,
      RandomOracle.answer_of_some _ _ _ (f h) (by simp [hc]), PMF.pure_map]

private theorem eval_memoize_map_ofList_map {α β : Type} (f : α → β) (samp : ProbComp α)
    (x : List Bool) (c : List (List Bool × α)) :
    (ProbComp.eval (memoize (fun _ => samp) x c)).map
        (fun (h, c₁) => (f h, fun y => (c₁.lookup y).map f)) =
      RandomOracle.answer (fun _ => (ProbComp.eval samp).map f) x
        (fun y => (c.lookup y).map f) := by
  change _ = RandomOracle.answer _ x (fun y => (RandomOracle.ofList c y).map f)
  rw [ProbComp.eval_memoize, ← answer_map_cache f (ProbComp.eval samp) x (RandomOracle.ofList c),
    ← RandomOracle.memoize_map_ofList, PMF.map_comp]
  rfl

private theorem answer_step_cases {α β : Type} [DecidableEq α] (μ : PMF β) (x : α)
    (c : α → Option β) {y : β} {c₁ : α → Option β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) x c).support) :
    (c x = none ∧ c₁ = Function.update c x (some y)) ∨ (c x = some y ∧ c₁ = c) := by
  cases hc : c x with
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc] at hm
    supp_cases hm with ⟨v, _, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc] at hm
    supp_cases hm
    exact Or.inr ⟨rfl, rfl⟩

private theorem answer_step_self {α β : Type} [DecidableEq α] {μ : PMF β} {x : α}
    {c c₁ : α → Option β} {y : β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) x c).support) : c₁ x = some y := by
  rcases answer_step_cases _ _ _ hm with ⟨_, rfl⟩ | ⟨h, rfl⟩ <;> simp_all [Function.update]

private theorem answer_step_mono {α β : Type} [DecidableEq α] {μ : PMF β} {x : α}
    {c c₁ : α → Option β} {y : β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) x c).support)
    {z : α} {v : β} (hz : c z = some v) : c₁ z = some v := by
  rcases answer_step_cases _ _ _ hm with ⟨hc, rfl⟩ | ⟨_, rfl⟩
  · grind [Function.update_apply]
  · exact hz

private theorem answer_step_mono_isSome {α β : Type} [DecidableEq α] {μ : PMF β} {x : α}
    {c c₁ : α → Option β} {y : β}
    (hm : (y, c₁) ∈ (RandomOracle.answer (fun _ => μ) x c).support)
    {z : α} (hz : (c z).isSome = true) : (c₁ z).isSome = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hz
  simp [answer_step_mono hm hv]

private abbrev BitsCache := RandomOracle.Cache (fun _ : List Bool => List Bool)
private abbrev emptyC {α : Type} : RandomOracle.Cache (fun _ : List Bool => α) := fun _ => none

variable (F : PrimeOrderGroupFamily) (d : F.Desc)

private abbrev ElemCache := RandomOracle.Cache (fun _ : List Bool => F.Carrier d)
private noncomputable abbrev unifExp := PMF.uniformOfFintype (ZMod (F.order d))

private abbrev oprfPK (includePK : Bool) (k : ZMod (F.order d)) : List Bool :=
  if includePK then F.encode d (k • F.generator d) else []

private abbrev IsValidPK (pk : List Bool) : Prop :=
  pk = [] ∨ ∃ x : F.Carrier d, pk = F.encode d x

private theorem isValidPK_oprfPK (includePK : Bool) (k : ZMod (F.order d)) :
    IsValidPK F d (oprfPK F d includePK k) := by
  cases includePK <;> simp [IsValidPK, oprfPK]

private noncomputable abbrev oprfCDHWinProb (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool)
    (n : ℕ) (a b : ZMod (F.order d)) : ℝ≥0∞ :=
  ((ProbComp.eval (oprfToCDHWord F includePK outLen adversary n
    (d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)))).map
    (fun guess => decide (guess = F.encode d ((a * b) • F.generator d)))) true

private noncomputable abbrev oprfExpCDHWin (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool) (n : ℕ) : ℝ≥0∞ :=
  ∑' a : ZMod (F.order d), unifExp F d a *
    ∑' b : ZMod (F.order d), unifExp F d b * oprfCDHWinProb F d includePK outLen adversary n a b

private noncomputable def oprfRealHandlerOf {α : Type} (enc mulK : α → List Bool)
    (outLen : ℕ) (hDist : PMF α) (req : OPRFOp × List Bool) :
    StateT (RandomOracle.Cache (fun _ : List Bool => α) × BitsCache) PMF (List Bool) :=
  fun (cH, cH') =>
    match req.1 with
    | .hashIn =>
      (fun (h, cH₁) => (enc h, (cH₁, cH'))) <$> RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁'))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (RandomOracle.answer (fun _ => hDist) req.2 cH).bind fun (h, cH₁) =>
        (fun (y, cH₁') => (y, (cH₁, cH₁'))) <$>
          RandomOracle.answer (fun _ => BitString.uniformList outLen)
            (encProd encBits encBits (req.2, mulK h)) cH'

private noncomputable abbrev oprfRealElemHandler (k : ZMod (F.order d)) (outLen : ℕ)
    (hDist : PMF (F.Carrier d)) :=
  oprfRealHandlerOf (F.encode d) (fun h => F.encode d (k • h)) outLen hDist

private noncomputable def oprfIdealLazyHandlerOf {α : Type} (enc : α → List Bool)
    (outLen : ℕ) (hDist : PMF α) (req : OPRFOp × List Bool) :
    StateT (RandomOracle.Cache (fun _ : List Bool => α) × BitsCache × BitsCache) PMF
      (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn =>
      (fun (h, cH₁) => (enc h, (cH₁, cH', cEval))) <$>
        RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁', cEval))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (fun (y, cEval₁) => (y, (cH, cH', cEval₁))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval

private noncomputable def oprfIdealElemHandler (outLen : ℕ) (hDist : PMF (F.Carrier d))
    (req : OPRFOp × List Bool) : StateT (ElemCache F d × BitsCache × BitsCache) PMF (List Bool) :=
  fun (cH, cH', cEval) =>
    match req.1 with
    | .hashIn =>
      (fun (h, cH₁) => (F.encode d h, (cH₁, cH', cEval))) <$>
        RandomOracle.answer (fun _ => hDist) req.2 cH
    | .hashOut =>
      (fun (y, cH₁') => (y, (cH, cH₁', cEval))) <$>
        RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH'
    | .eval =>
      (RandomOracle.answer (fun _ => hDist) req.2 cH).bind fun (_, cH₁) =>
        (fun (y, cEval₁) => (y, (cH₁, cH', cEval₁))) <$>
          RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval

private noncomputable def oprfElemSampDist (n : ℕ) : PMF (F.Carrier d) :=
  (ProbComp.eval (F.sampleExp n d)).map fun e : ℕ => (e : ZMod (F.order d)) • F.generator d

private noncomputable def oprfElemUnifDist : PMF (F.Carrier d) :=
  (unifExp F d).map fun e => e • F.generator d

private theorem map_encode_oprfElemSampDist (n : ℕ) :
    (oprfElemSampDist F d n).map (F.encode d) = ProbComp.eval (oprfSampleGroupWord F n d) := by
  simp only [oprfElemSampDist, oprfSampleGroupWord, pmf_norm, F.smul_encode]

private theorem closeTo_oprfElemUnif_samp (n : ℕ) :
    CloseTo (oprfElemUnifDist F d) (oprfElemSampDist F d n) (1 / 2 ^ n : ℝ≥0∞) := by
  simpa only [oprfElemUnifDist, oprfElemSampDist, pmf_norm] using
    F.closeTo_map_uniform_sampleExp n d (fun e => e • F.generator d)

private theorem runWith_realList_eq_realElem (n outLen kExp : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    (ProbComp.eval ((prog.runState fun req =>
        oprfPRFRealHandler F n d outLen kExp req).run ([], []))).map Prod.fst =
      (ProbOracleComp.runWith (oprfRealElemHandler F d kExp outLen (oprfElemSampDist F d n)) prog
        (emptyC, emptyC)).map Prod.fst := by
  let funcH := oprfRealHandlerOf id (fun w => F.smul (d, kExp, w)) outLen
    (ProbComp.eval (oprfSampleGroupWord F n d))
  have hlist := ProbOracleComp.runWith_map_state
    (fun req s => ProbComp.eval (oprfPRFRealHandler F n d outLen kExp req s)) funcH
    (fun s : List (List Bool × List Bool) × List (List Bool × List Bool) =>
      (RandomOracle.ofList s.1, RandomOracle.ofList s.2))
    (fun ⟨op, req⟩ ⟨cH, cH'⟩ => by
      rcases op with _ | _ | _
      · simp [oprfPRFRealHandler, funcH, oprfRealHandlerOf, ProbComp.eval_memoize, pmf_norm,
          ← RandomOracle.memoize_map_ofList]
      · simp [oprfPRFRealHandler, funcH, oprfRealHandlerOf, ProbComp.eval_memoize,
          BitString.eval_sampleList, pmf_norm, ← RandomOracle.memoize_map_ofList]
      · simp only [oprfPRFRealHandler, funcH, oprfRealHandlerOf, ProbComp.eval_memoize,
          BitString.eval_sampleList, pmf_norm, ← RandomOracle.memoize_map_ofList]
        exact congrArg (PMF.bind _) (funext fun _ => rfl)) prog ([], [])
  have helem := ProbOracleComp.runWith_map_state
    (oprfRealElemHandler F d kExp outLen (oprfElemSampDist F d n)) funcH
    (fun s : ElemCache F d × BitsCache => (fun y => (s.1 y).map (F.encode d), s.2))
    (fun ⟨op, req⟩ ⟨cH, cH'⟩ => by
      rcases op with _ | _ | _
      · simp only [oprfRealHandlerOf, funcH, pmf_norm, ← map_encode_oprfElemSampDist,
          ← answer_map_cache (F.encode d), id_eq]
      · simp [oprfRealHandlerOf, funcH, pmf_norm]
      · simp only [oprfRealHandlerOf, funcH, pmf_norm, ← map_encode_oprfElemSampDist,
          ← answer_map_cache (F.encode d)]
        exact congrArg (PMF.bind _) (funext fun _ => by simp [F.smul_encode]))
    prog (emptyC, emptyC)
  rw [ProbOracleComp.eval_runState]
  simpa only [pmf_norm] using (congrArg (PMF.map Prod.fst) hlist).trans
    (congrArg (PMF.map Prod.fst) helem).symm

private theorem oprfIdealElemLazy_presample_cH (outLen : ℕ) (hDist : PMF (F.Carrier d))
    (q : List Bool) {α : Type} :
    ∀ (prog : FunctionOracleComp OPRFOp α) (cH : ElemCache F d) (cH' cEval : BitsCache),
      ((RandomOracle.answer (fun _ => hDist) q cH).bind fun (_, cH₁) =>
        (ProbOracleComp.runWith (oprfIdealLazyHandlerOf (F.encode d) outLen hDist) prog
          (cH₁, cH', cEval)).map Prod.fst) =
      (ProbOracleComp.runWith (oprfIdealLazyHandlerOf (F.encode d) outLen hDist) prog
        (cH, cH', cEval)).map Prod.fst := by
  intro prog cH cH' cEval
  induction prog using ProbOracleComp.induction generalizing cH cH' cEval with
  | pure a => simp [runWith_norm, PMF.bind_const]
  | sample_bind m cont ih =>
    simp only [runWith_norm, pmf_norm]
    pmf_swap
    exact ih _ cH cH' cEval
  | query_bind req cont ih =>
    rcases req with ⟨op, x⟩
    rcases op with _ | _ | _ <;> simp only [runWith_norm, oprfIdealLazyHandlerOf, pmf_norm]
    · have hcomm := congrArg (PMF.bind · fun ((_, b), c₂) =>
        (ProbOracleComp.runWith (oprfIdealLazyHandlerOf (F.encode d) outLen hDist)
          (cont (F.encode d b)) (c₂, cH', cEval)).map Prod.fst)
        (RandomOracle.answer_comm (fun _ => hDist) q x cH)
      simp only [pmf_norm] at hcomm
      exact hcomm.trans (congrArg (PMF.bind _) (funext fun r => ih (F.encode d r.1) r.2 cH' cEval))
    · pmf_swap
      exact ih _ cH _ cEval
    · pmf_swap
      exact ih _ cH cH' _

private theorem runWith_idealElem_eq_idealElemLazy (outLen : ℕ) (hDist : PMF (F.Carrier d))
    {α : Type} :
    ∀ (prog : FunctionOracleComp OPRFOp α) (cH : ElemCache F d) (cH' cEval : BitsCache),
      (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen hDist) prog
          (cH, cH', cEval)).map Prod.fst =
        (ProbOracleComp.runWith (oprfIdealLazyHandlerOf (F.encode d) outLen hDist) prog
          (cH, cH', cEval)).map Prod.fst := by
  intro prog cH cH' cEval
  induction prog using ProbOracleComp.induction generalizing cH cH' cEval with
  | pure a => simp [runWith_norm]
  | sample_bind m cont ih =>
    simp only [runWith_norm, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun c => ih c cH cH' cEval)
  | query_bind req cont ih =>
    rcases req with ⟨op, x⟩
    rcases op with _ | _ | _ <;>
      simp only [runWith_norm, oprfIdealElemHandler, oprfIdealLazyHandlerOf, pmf_norm]
    · exact congrArg (PMF.bind _) (funext fun ⟨h, cH₁⟩ => ih (F.encode d h) cH₁ cH' cEval)
    · exact congrArg (PMF.bind _) (funext fun ⟨y, cH₁'⟩ => ih y cH cH₁' cEval)
    · pmf_swap
      exact (congrArg (PMF.bind _) (funext fun ⟨_, cH₁⟩ => ih _ cH₁ cH' _)).trans
        (oprfIdealElemLazy_presample_cH F d outLen hDist x (cont _) cH cH' _)

private theorem runWith_idealList_eq_idealElem (n outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    (ProbComp.eval ((prog.runState fun req =>
        oprfPRFIdealHandler F n d outLen req).run ([], [], []))).map Prod.fst =
      (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen (oprfElemSampDist F d n)) prog
        (emptyC, emptyC, emptyC)).map Prod.fst := by
  let funcH := oprfIdealLazyHandlerOf id outLen (ProbComp.eval (oprfSampleGroupWord F n d))
  have hlist := ProbOracleComp.runWith_map_state
    (fun req s => ProbComp.eval (oprfPRFIdealHandler F n d outLen req s)) funcH
    (fun s : List (List Bool × List Bool) × List (List Bool × List Bool) ×
        List (List Bool × List Bool) =>
      (RandomOracle.ofList s.1, RandomOracle.ofList s.2.1, RandomOracle.ofList s.2.2))
    (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => by
      rcases op with _ | _ | _ <;>
        simp [oprfPRFIdealHandler, funcH, oprfIdealLazyHandlerOf, ProbComp.eval_memoize,
          BitString.eval_sampleList, pmf_norm, ← RandomOracle.memoize_map_ofList]) prog ([], [], [])
  have helem := ProbOracleComp.runWith_map_state
    (oprfIdealLazyHandlerOf (F.encode d) outLen (oprfElemSampDist F d n)) funcH
    (fun s : ElemCache F d × BitsCache × BitsCache =>
      (fun y => (s.1 y).map (F.encode d), s.2.1, s.2.2))
    (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => by
      rcases op with _ | _ | _ <;>
        simp [oprfIdealLazyHandlerOf, funcH, pmf_norm, ← map_encode_oprfElemSampDist,
          ← answer_map_cache (F.encode d)]) prog (emptyC, emptyC, emptyC)
  rw [ProbOracleComp.eval_runState, runWith_idealElem_eq_idealElemLazy]
  simpa only [pmf_norm] using (congrArg (PMF.map Prod.fst) hlist).trans
    (congrArg (PMF.map Prod.fst) helem).symm

private abbrev OPRFCoupledState := ElemCache F d × BitsCache × BitsCache × Bool

private def oprfHitAt (k : ZMod (F.order d)) (cH : ElemCache F d) (qWord : List Bool) : Bool :=
  match oprfSplitPair? qWord with
  | some (x, w) =>
    match cH x with
    | some h => decide (w = F.encode d (k • h))
    | none => false
  | none => false

private def oprfCombinedH' (k : ZMod (F.order d)) (cH : ElemCache F d) (cH' cEval : BitsCache)
    (qWord : List Bool) : Option (List Bool) :=
  match cH' qWord with
  | some y => some y
  | none =>
    match oprfSplitPair? qWord with
    | some (x, w) =>
      match cH x with
      | some h => if w = F.encode d (k • h) then cEval x else none
      | none => none
    | none => none

private def oprfCoupledInv {F : PrimeOrderGroupFamily} {d : F.Desc}
    (st : OPRFCoupledState F d) : Prop :=
  ∀ x, (st.2.2.1 x).isSome → (st.1 x).isSome

private noncomputable def oprfCoupledIdealHandler (k : ZMod (F.order d)) (outLen : ℕ)
    (req : OPRFOp × List Bool) : StateT (OPRFCoupledState F d) PMF (List Bool) :=
  fun (cH, cH', cEval, bad) =>
    match req.1 with
    | .hashIn =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).map fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        (F.encode d h, (cH₁, cH', cEval, bad || (cH' q).isSome))
    | .hashOut =>
      let bad₁ := bad || oprfHitAt F d k cH req.2
      (RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cH').map
        fun (y, cH₁') => (y, (cH, cH₁', cEval, bad₁))
    | .eval =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).bind fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        let bad₁ := bad || (cH' q).isSome
        (RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval).map
          fun (y, cEval₁) => (y, (cH₁, cH', cEval₁, bad₁))

private noncomputable def oprfCoupledRealHandler (k : ZMod (F.order d)) (outLen : ℕ)
    (req : OPRFOp × List Bool) : StateT (OPRFCoupledState F d) PMF (List Bool) :=
  fun (cH, cH', cEval, bad) =>
    match req.1 with
    | .hashIn =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).map fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        (F.encode d h, (cH₁, cH', cEval, bad || (cH' q).isSome))
    | .hashOut =>
      let bad₁ := bad || oprfHitAt F d k cH req.2
      match oprfCombinedH' F d k cH cH' cEval req.2 with
      | some y => PMF.pure (y, (cH, Function.update cH' req.2 (some y), cEval, bad₁))
      | none =>
        (BitString.uniformList outLen).map fun y =>
          (y, (cH, Function.update cH' req.2 (some y), cEval, bad₁))
    | .eval =>
      (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req.2 cH).bind fun (h, cH₁) =>
        let q := encProd encBits encBits (req.2, F.encode d (k • h))
        let bad₁ := bad || (cH' q).isSome
        match cH' q with
        | some y => PMF.pure (y, (cH₁, cH', Function.update cEval req.2 (some y), bad₁))
        | none =>
          (RandomOracle.answer (fun _ => BitString.uniformList outLen) req.2 cEval).map
            fun (y, cEval₁) => (y, (cH₁, cH', cEval₁, bad₁))

private theorem oprfCombinedH'_eq_of_hashIn {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x : List Bool}
    {h : F.Carrier d} (hx : oprfCoupledInv (cH, cH', cEval, false))
    (hcH₁ : (h, cH₁) ∈ (RandomOracle.answer (fun _ => oprfElemUnifDist F d) x cH).support) :
    oprfCombinedH' F d k cH₁ cH' cEval = oprfCombinedH' F d k cH cH' cEval := by
  funext qWord
  rcases answer_step_cases _ _ _ hcH₁ with ⟨hc, rfl⟩ | ⟨_, rfl⟩
  · have := hx x
    cases hcE : cEval x <;> grind [oprfCombinedH', Function.update_apply]
  · rfl

private theorem oprfCombinedH'_update_hashOut {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} (cH : ElemCache F d) (cH' cEval : BitsCache) (qWord y : List Bool) :
    oprfCombinedH' F d k cH (Function.update cH' qWord (some y)) cEval =
      Function.update (oprfCombinedH' F d k cH cH' cEval) qWord (some y) := by
  funext q
  grind [oprfCombinedH', Function.update_apply]

private theorem oprfCombinedH'_eval_ne {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x y qWord : List Bool}
    {h : F.Carrier d} (hq : qWord ≠ encProd encBits encBits (x, F.encode d (k • h)))
    (hcH_step : (cH x = none ∧ cH₁ = Function.update cH x (some h)) ∨
      (cH x = some h ∧ cH₁ = cH)) :
    oprfCombinedH' F d k cH₁ cH' (Function.update cEval x (some y)) qWord =
      oprfCombinedH' F d k cH cH' cEval qWord := by
  rcases hcH_step with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;>
    cases hsp : oprfSplitPair? qWord with
    | none => grind [oprfCombinedH']
    | some p =>
      have hp := eq_encPair_of_oprfSplitPair?_eq_some hsp
      grind [oprfCombinedH', Function.update_apply]

private theorem oprfCombinedH'_eval_none {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x y : List Bool}
    {h : F.Carrier d} (hnone : cH' (encProd encBits encBits (x, F.encode d (k • h))) = none)
    (hcH_step : (cH x = none ∧ cH₁ = Function.update cH x (some h)) ∨
      (cH x = some h ∧ cH₁ = cH)) :
    oprfCombinedH' F d k cH₁ cH' (Function.update cEval x (some y)) =
      Function.update (oprfCombinedH' F d k cH cH' cEval)
        (encProd encBits encBits (x, F.encode d (k • h))) (some y) := by
  funext qWord
  by_cases hq : qWord = encProd encBits encBits (x, F.encode d (k • h))
  · subst hq
    rcases hcH_step with ⟨_, rfl⟩ | ⟨h1, rfl⟩ <;>
      grind [oprfCombinedH', Function.update_apply]
  · rw [Function.update_of_ne hq]
    exact oprfCombinedH'_eval_ne hq hcH_step

private theorem oprfCombinedH'_eval_some {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {x y : List Bool}
    {h : F.Carrier d} (hsome : cH' (encProd encBits encBits (x, F.encode d (k • h))) = some y)
    (hcH_step : (cH x = none ∧ cH₁ = Function.update cH x (some h)) ∨
      (cH x = some h ∧ cH₁ = cH)) :
    oprfCombinedH' F d k cH₁ cH' (Function.update cEval x (some y)) =
      oprfCombinedH' F d k cH cH' cEval := by
  funext qWord
  by_cases hq : qWord = encProd encBits encBits (x, F.encode d (k • h))
  · subst hq
    grind [oprfCombinedH']
  · exact oprfCombinedH'_eval_ne hq hcH_step

private theorem oprfCombinedH'_eq_of_hit_false {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} {cH : ElemCache F d} {cH' cEval : BitsCache} {q : List Bool}
    (hhf : oprfHitAt F d k cH q = false) :
    oprfCombinedH' F d k cH cH' cEval q = cH' q := by
  grind [oprfCombinedH', oprfHitAt]

private theorem oprfCoupledInv_update_cEval {F : PrimeOrderGroupFamily} {d : F.Desc}
    {cH cH₁ : ElemCache F d} {cH' cEval : BitsCache} {req y : List Bool} {h : F.Carrier d}
    {b b' : Bool} (hst : oprfCoupledInv (cH, cH', cEval, b))
    (hh : (h, cH₁) ∈ (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req cH).support) :
    oprfCoupledInv (cH₁, cH', Function.update cEval req (some y), b') := by
  intro x hx
  by_cases hxq : x = req
  · subst hxq
    simp [answer_step_self hh]
  · exact answer_step_mono_isSome hh (hst x (by simpa [Function.update, hxq] using hx))

private theorem oprfCoupledRealHandler_inv (k : ZMod (F.order d)) (outLen : ℕ) :
    ∀ (req : OPRFOp × List Bool) (st : OPRFCoupledState F d), oprfCoupledInv st →
      ∀ res ∈ (oprfCoupledRealHandler F d k outLen req st).support, oprfCoupledInv res.2 := by
  rintro ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hst ⟨ans, cH₁, cH₁', cEval₁, bad₁⟩ hmem
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCoupledRealHandler] with ⟨⟨h, cH₀⟩, hh, _, rfl, rfl, rfl, _⟩
    exact fun x hx => answer_step_mono_isSome hh (hst x hx)
  · simp only [oprfCoupledRealHandler] at hmem
    cases hc : oprfCombinedH' F d k cH cH' cEval req <;> supp_cases hmem [hc] <;> exact hst
  · supp_cases hmem [oprfCoupledRealHandler] with ⟨⟨h, cH₀⟩, hh, hmem2⟩
    cases hc' : cH' (encProd encBits encBits (req, F.encode d (k • h))) with
    | some y =>
      supp_cases hmem2 [hc'] with ⟨_, rfl, rfl, rfl, _⟩
      exact oprfCoupledInv_update_cEval hst hh
    | none =>
      supp_cases hmem2 [hc'] with ⟨⟨y, cEval₀⟩, hy, _, rfl, rfl, rfl, _⟩
      rcases answer_step_cases _ _ _ hy with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact oprfCoupledInv_update_cEval hst hh
      · exact fun x hx => answer_step_mono_isSome hh (hst x hx)

private theorem runWith_coupledReal_eq_realElem (k : ZMod (F.order d)) (outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    (ProbOracleComp.runWith (oprfCoupledRealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false)).map Prod.fst =
      (ProbOracleComp.runWith (oprfRealElemHandler F d k outLen (oprfElemUnifDist F d)) prog
        (emptyC, emptyC)).map Prod.fst := by
  let repr (st : OPRFCoupledState F d) : ElemCache F d × BitsCache :=
    (st.1, oprfCombinedH' F d k st.1 st.2.1 st.2.2.1)
  have hstep : ∀ req (st : OPRFCoupledState F d), oprfCoupledInv st →
      (oprfCoupledRealHandler F d k outLen req st).map (fun (a, s') => (a, repr s')) =
      oprfRealElemHandler F d k outLen (oprfElemUnifDist F d) req (repr st) := by
    intro ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hst
    rcases op with _ | _ | _ <;>
      simp only [oprfCoupledRealHandler, oprfRealHandlerOf, repr, pmf_norm]
    · exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ⟨h, cH₁⟩ hh =>
        Prod.ext rfl (Prod.ext rfl (oprfCombinedH'_eq_of_hashIn hst hh))
    · cases hc : oprfCombinedH' F d k cH cH' cEval req with
      | some y =>
        rw [RandomOracle.answer_of_some _ _ _ _ hc, PMF.pure_map, PMF.pure_map,
          oprfCombinedH'_update_hashOut, ← hc, Function.update_eq_self]
      | none =>
        rw [RandomOracle.answer_of_none _ _ _ hc, PMF.map_comp, PMF.map_comp]
        simp only [Function.comp_def, oprfCombinedH'_update_hashOut]
    · refine PMF.bind_congr_on_support _ _ _ fun ⟨h, cH₁⟩ hh => ?_
      have hcH_step := answer_step_cases _ _ _ hh
      cases hc' : cH' (encProd encBits encBits (req, F.encode d (k • h))) with
      | some y =>
        have hcomb : oprfCombinedH' F d k cH cH' cEval
            (encProd encBits encBits (req, F.encode d (k • h))) = some y := by
          grind [oprfCombinedH']
        rw [RandomOracle.answer_of_some _ _ _ _ hcomb, PMF.pure_map, PMF.pure_map,
          oprfCombinedH'_eval_some hc' hcH_step]
      | none =>
        cases hev : cEval req with
        | some y =>
          rcases hcH_step with ⟨hc0, _⟩ | ⟨hc0, rfl⟩
          · exact absurd (hst req (by simp [hev])) (by simp [hc0])
          · have hcomb : oprfCombinedH' F d k cH₁ cH' cEval
                (encProd encBits encBits (req, F.encode d (k • h))) = some y := by
              grind [oprfCombinedH']
            simp only [RandomOracle.answer_of_some _ _ _ _ hev,
              RandomOracle.answer_of_some _ _ _ _ hcomb, pmf_norm]
        | none =>
          have hcomb : oprfCombinedH' F d k cH cH' cEval
              (encProd encBits encBits (req, F.encode d (k • h))) = none := by
            rcases hcH_step with ⟨hc0, _⟩ | ⟨hc0, _⟩ <;> grind [oprfCombinedH']
          simp only [RandomOracle.answer_of_none _ _ _ hev,
            RandomOracle.answer_of_none _ _ _ hcomb, pmf_norm,
            oprfCombinedH'_eval_none hc' hcH_step]
  have hmain := ProbOracleComp.runWith_map_state_of_invariant _ _ repr oprfCoupledInv
    (fun q s hs a s' hmem => oprfCoupledRealHandler_inv F d k outLen q s hs (a, s') hmem)
    hstep prog (emptyC, emptyC, emptyC, false) (fun x hx => by simp at hx)
  have hrepr0 : repr (emptyC, emptyC, emptyC, false) = (emptyC, emptyC) :=
    Prod.ext rfl (funext fun x => by grind [oprfCombinedH'])
  simpa only [hrepr0, pmf_norm] using congrArg (PMF.map Prod.fst) hmain

private theorem oprfCoupledIdealHandler_inv (k : ZMod (F.order d)) (outLen : ℕ) :
    ∀ (req : OPRFOp × List Bool) (st : OPRFCoupledState F d), oprfCoupledInv st →
      ∀ res ∈ (oprfCoupledIdealHandler F d k outLen req st).support, oprfCoupledInv res.2 := by
  rintro ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hst ⟨ans, cH₁, cH₁', cEval₁, bad₁⟩ hmem
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCoupledIdealHandler] with ⟨⟨h, cH₀⟩, hh, _, rfl, _, rfl, _⟩
    exact fun x hx => answer_step_mono_isSome hh (hst x hx)
  · supp_cases hmem [oprfCoupledIdealHandler] with ⟨⟨y, cH₀'⟩, _, _, rfl, _, rfl, _⟩
    exact hst
  · supp_cases hmem [oprfCoupledIdealHandler] with
      ⟨⟨h, cH₀⟩, hh, ⟨y, cEval₀⟩, hy, _, rfl, _, rfl, _⟩
    rcases answer_step_cases _ _ _ hy with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact oprfCoupledInv_update_cEval hst hh
    · exact fun x hx => answer_step_mono_isSome hh (hst x hx)

private theorem coupled_apply_eq_zero_of_bad_true {F : PrimeOrderGroupFamily} {d : F.Desc}
    {μ : PMF (List Bool × OPRFCoupledState F d)} {a : List Bool} {s' : OPRFCoupledState F d}
    (hb' : s'.2.2.2 = false) (h : ∀ res ∈ μ.support, res.2.2.2.2 = true) :
    μ (a, s') = 0 :=
  (PMF.apply_eq_zero_iff _ _).mpr fun hm => by
    have := h _ hm
    simp [hb'] at this

private theorem oprfCoupledIdealHandler_agree (k : ZMod (F.order d)) (outLen : ℕ) :
    ∀ (req : OPRFOp × List Bool) (st : OPRFCoupledState F d), oprfCoupledInv st →
      ¬st.2.2.2 = true → ∀ a (s' : OPRFCoupledState F d), ¬s'.2.2.2 = true →
        oprfCoupledIdealHandler F d k outLen req st (a, s') =
          oprfCoupledRealHandler F d k outLen req st (a, s') := by
  rintro ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ _ hnb a s' hnb'
  have hb' : s'.2.2.2 = false := Bool.eq_false_iff.mpr hnb'
  obtain rfl : bad = false := Bool.eq_false_iff.mpr hnb
  rcases op with _ | _ | _
  · rfl
  · by_cases hhit : oprfHitAt F d k cH req = true
    · rw [coupled_apply_eq_zero_of_bad_true hb' fun _ hmem => by
          supp_cases hmem [oprfCoupledIdealHandler, hhit]
          rfl,
        coupled_apply_eq_zero_of_bad_true hb' fun _ hmem => by
          simp only [oprfCoupledRealHandler, hhit, Bool.or_true] at hmem
          cases hc : oprfCombinedH' F d k cH cH' cEval req <;> supp_cases hmem [hc] <;> rfl]
    · have hhf : oprfHitAt F d k cH req = false := Bool.eq_false_iff.mpr hhit
      have hcomb := oprfCombinedH'_eq_of_hit_false (cH' := cH') (cEval := cEval) hhf
      cases hc : cH' req with
      | some y =>
        have hupd : Function.update cH' req (some y) = cH' := hc ▸ Function.update_eq_self req cH'
        simp [oprfCoupledIdealHandler, oprfCoupledRealHandler, hhf, hcomb, hc,
          RandomOracle.answer_of_some _ _ _ _ hc, hupd]
      | none =>
        simp only [oprfCoupledIdealHandler, oprfCoupledRealHandler, hhf, hcomb, hc,
          RandomOracle.answer_of_none _ _ _ hc, pmf_norm]
  · simp only [oprfCoupledIdealHandler, oprfCoupledRealHandler, PMF.bind_apply]
    refine tsum_congr fun ⟨h, cH₁⟩ => congrArg _ ?_
    cases hc' : cH' (encProd encBits encBits (req, F.encode d (k • h))) with
    | none => simp
    | some y =>
      simp only [Option.isSome_some, Bool.or_true]
      rw [coupled_apply_eq_zero_of_bad_true hb' fun _ hmem => by supp_cases hmem; rfl,
        coupled_apply_eq_zero_of_bad_true hb' fun _ hmem => by supp_cases hmem; rfl]

private theorem closeTo_coupledIdeal_coupledReal (k : ZMod (F.order d)) (outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    CloseTo
      (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false))
      (ProbOracleComp.runWith (oprfCoupledRealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false))
      ((ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false)).toOuterMeasure {x | x.2.2.2.2 = true}) :=
  ProbOracleComp.closeTo_runWith_of_untilBad_inv
    (oprfCoupledIdealHandler F d k outLen) (oprfCoupledRealHandler F d k outLen)
    oprfCoupledInv (fun st => st.2.2.2 = true)
    (fun req st hst _ a s' hmem _ =>
      oprfCoupledIdealHandler_inv F d k outLen req st hst (a, s') hmem)
    (fun ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ hbad ⟨_, _, _, _, _⟩ hx => by
      obtain rfl : bad = true := hbad
      rcases op with _ | _ | _ <;> supp_cases hx [oprfCoupledIdealHandler] <;> simp)
    (oprfCoupledIdealHandler_agree F d k outLen) prog (fun x hx => by simp at hx) (by simp)

private def oprfElemWin (k : ZMod (F.order d)) (cH : ElemCache F d) (cH' : BitsCache) : Prop :=
  ∃ x h, cH x = some h ∧ (cH' (encProd encBits encBits (x, F.encode d (k • h)))).isSome

private theorem oprfCoupledIdeal_bad_imp_win (k : ZMod (F.order d)) (outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    ∀ res ∈ (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false)).support,
      res.2.2.2.2 = true → oprfElemWin F d k res.2.1 res.2.2.1 := by
  rintro ⟨resB, resSt⟩ hres
  refine ProbOracleComp.runWith_invariant (oprfCoupledIdealHandler F d k outLen)
    (fun st => st.2.2.2 = true → oprfElemWin F d k st.1 st.2.1) (fun ⟨op, req⟩
      ⟨cH, cH', cEval, bad⟩ hst a ⟨cH₁, cH₁', cEval₁, bad₁⟩ hmem hbad₁ => ?_) prog _ (by simp)
    resB resSt hres
  have hhash : ∀ {h cH₀},
      (h, cH₀) ∈ (RandomOracle.answer (fun _ => oprfElemUnifDist F d) req cH).support →
      (bad || (cH' (encProd encBits encBits (req, F.encode d (k • h)))).isSome) = true →
      oprfElemWin F d k cH₀ cH' := fun hh hbd => by
    rcases Bool.or_eq_true_iff.mp hbd with hb | hhit
    · obtain ⟨x, hx, h1, h2⟩ := hst hb
      exact ⟨x, hx, answer_step_mono hh h1, h2⟩
    · exact ⟨req, _, answer_step_self hh, hhit⟩
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCoupledIdealHandler] with ⟨⟨h, cH₀⟩, hh, _, rfl, rfl, rfl, hbd⟩
    exact hhash hh (hbd.trans hbad₁)
  · supp_cases hmem [oprfCoupledIdealHandler] with ⟨⟨y, cH₀'⟩, hh', _, rfl, rfl, rfl, hbd⟩
    rcases Bool.or_eq_true_iff.mp (hbd.trans hbad₁) with hb | hhit
    · obtain ⟨x, hx, h1, h2⟩ := hst hb
      exact ⟨x, hx, h1, answer_step_mono_isSome hh' h2⟩
    · cases hsp : oprfSplitPair? req with
      | none => simp [oprfHitAt, hsp] at hhit
      | some p =>
        cases hcH : cH p.1 with
        | none => simp [oprfHitAt, hsp, hcH] at hhit
        | some h =>
          simp only [oprfHitAt, hsp, hcH, decide_eq_true_eq] at hhit
          refine ⟨p.1, h, hcH, ?_⟩
          dsimp only
          rw [← hhit, ← eq_encPair_of_oprfSplitPair?_eq_some hsp, answer_step_self hh']
          rfl
  · supp_cases hmem [oprfCoupledIdealHandler] with
      ⟨⟨h, cH₀⟩, hh, ⟨y, cEval₀⟩, _, _, rfl, rfl, rfl, hbd⟩
    exact hhash hh (hbd.trans hbad₁)

private theorem runWith_coupledIdeal_map_eq_idealElem (k : ZMod (F.order d)) (outLen : ℕ)
    (prog : FunctionOracleComp OPRFOp Bool) :
    (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k outLen) prog
        (emptyC, emptyC, emptyC, false)).map (fun (b, st) => (b, (st.1, st.2.1, st.2.2.1))) =
      ProbOracleComp.runWith (oprfIdealElemHandler F d outLen (oprfElemUnifDist F d)) prog
        (emptyC, emptyC, emptyC) := by
  refine ProbOracleComp.runWith_map_state _ _
    (fun st : OPRFCoupledState F d => (st.1, st.2.1, st.2.2.1))
    (fun ⟨op, req⟩ ⟨cH, cH', cEval, bad⟩ => ?_) prog _
  rcases op with _ | _ | _ <;> simp [oprfCoupledIdealHandler, oprfIdealElemHandler, pmf_norm]

private noncomputable def oprfElemCDHDist (n : ℕ) (b : ZMod (F.order d)) : PMF (F.Carrier d) :=
  (ProbComp.eval (F.sampleNonzeroExp n d)).map fun r : ℕ =>
    ((r : ZMod (F.order d)) * b) • F.generator d

private theorem closeTo_oprfElemUnif_cdhDist (n : ℕ) {b : ZMod (F.order d)} (hb : b ≠ 0) :
    CloseTo (oprfElemUnifDist F d) (oprfElemCDHDist F d n b)
      ((F.order d : ℝ≥0∞)⁻¹ + (1 / 2 ^ n : ℝ≥0∞)) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let mulU : (ZMod (F.order d))ˣ ≃ (ZMod (F.order d))ˣ := Equiv.mulRight (Units.mk0 b hb)
  let mid : PMF (F.Carrier d) := (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
    fun ρ : (ZMod (F.order d))ˣ => ((ρ : ZMod (F.order d)) * b) • F.generator d
  have heq : (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map
      (fun ρ : (ZMod (F.order d))ˣ => (ρ : ZMod (F.order d)) • F.generator d) = mid := by
    dsimp only [mid]
    relabel_uniform ← mulU with ρ
  have h1 : CloseTo (oprfElemUnifDist F d) mid ((F.order d : ℝ≥0∞)⁻¹) := by
    rw [← heq]
    simpa only [oprfElemUnifDist, pmf_norm] using
      (closeTo_uniformOfFintype_zmod_units (F.order d)).map (fun e => e • F.generator d)
  have h2 : CloseTo mid (oprfElemCDHDist F d n b) (1 / 2 ^ n : ℝ≥0∞) := by
    simpa only [mid, oprfElemCDHDist, pmf_norm, ENNReal.coe_div (pow_ne_zero n two_ne_zero),
      ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] using
      (F.closeTo_sampleNonzeroExp_units n d).symm.map
        (fun z : ZMod (F.order d) => (z * b) • F.generator d)
  exact h1.trans h2

private noncomputable def oprfCDHRun (n outLen : ℕ) (vWord : List Bool)
    (prog : FunctionOracleComp OPRFOp Bool) : PMF (Bool × OPRFCDHState) :=
  ProbComp.eval ((prog.runState fun req => oprfCDHHandler F n d outLen vWord req).run ⟨[], [], []⟩)

private theorem oprfCDHRun_cH_nonzero (n outLen : ℕ) (vWord : List Bool)
    (prog : FunctionOracleComp OPRFOp Bool) :
    ∀ res ∈ (oprfCDHRun F d n outLen vWord prog).support,
      ∀ e ∈ res.2.cH, (e.2 : ZMod (F.order d)) ≠ 0 := by
  rintro ⟨resB, resSt⟩ hres
  rw [oprfCDHRun, ProbOracleComp.eval_runState] at hres
  refine ProbOracleComp.runWith_invariant
    (fun req s => ProbComp.eval (oprfCDHHandler F n d outLen vWord req s))
    (fun st : OPRFCDHState => ∀ e ∈ st.cH, (e.2 : ZMod (F.order d)) ≠ 0)
    (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ hst a st' hmem => ?_) prog _ (by simp)
    resB resSt hres
  have hkeep := fun {r₀ : ℕ} {c₀ : List (List Bool × ℕ)}
      (hm : (r₀, c₀) ∈ (ProbComp.eval
        (memoize (fun _ => F.sampleNonzeroExp n d) req cH)).support) =>
    (RandomOracle.memoize_invariant (fun _ => ProbComp.eval (F.sampleNonzeroExp n d))
      (fun _ (r : ℕ) => (r : ZMod (F.order d)) ≠ 0) req cH hst
      (fun r hr => F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hr) (r₀, c₀)
      (by rwa [ProbComp.eval_memoize] at hm)).2
  rcases op with _ | _ | _
  · supp_cases hmem [oprfCDHHandler_hashIn] with ⟨⟨r, cH₀⟩, hh, _, rfl⟩
    exact hkeep hh
  · supp_cases hmem [oprfCDHHandler_hashOut] with ⟨_, _, _, rfl⟩
    exact hst
  · supp_cases hmem [oprfCDHHandler_eval] with ⟨⟨r, cH₀⟩, hh, _, _, _, rfl⟩
    exact hkeep hh

private theorem runWith_cdhRun_map_eq_idealElem (n outLen : ℕ) (b : ZMod (F.order d))
    (prog : FunctionOracleComp OPRFOp Bool) :
    (oprfCDHRun F d n outLen (F.encode d (b • F.generator d)) prog).map
        (fun (bit, st) => (bit,
          (fun x => (st.cH.lookup x).map
            (fun r : ℕ => ((r : ZMod (F.order d)) * b) • F.generator d),
           RandomOracle.ofList st.cH', RandomOracle.ofList st.cEval))) =
      ProbOracleComp.runWith (oprfIdealElemHandler F d outLen (oprfElemCDHDist F d n b)) prog
        (emptyC, emptyC, emptyC) := by
  let toElem : ℕ → F.Carrier d := fun r => ((r : ZMod (F.order d)) * b) • F.generator d
  let repr (st : OPRFCDHState) :=
    (fun x => (st.cH.lookup x).map toElem, RandomOracle.ofList st.cH', RandomOracle.ofList st.cEval)
  rw [oprfCDHRun, ProbOracleComp.eval_runState]
  refine ProbOracleComp.runWith_map_state _ _ repr (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => ?_) prog _
  rcases op with _ | _ | _
  · simp only [oprfCDHHandler_hashIn, oprfIdealElemHandler, oprfElemCDHDist, pmf_norm]
    rw [← eval_memoize_map_ofList_map toElem (F.sampleNonzeroExp n d) req cH, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun ⟨r, cH₁⟩ => by
      simp [toElem, F.smul_encode, mul_smul, repr])
  · simp only [oprfCDHHandler_hashOut, oprfIdealElemHandler, ProbComp.eval_memoize,
      BitString.eval_sampleList, pmf_norm, repr, ← RandomOracle.memoize_map_ofList]
  · simp only [oprfCDHHandler_eval, oprfIdealElemHandler, oprfElemCDHDist, pmf_norm, repr]
    rw [← eval_memoize_map_ofList_map toElem (F.sampleNonzeroExp n d) req cH, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => by
      simp only [ProbComp.eval_memoize, BitString.eval_sampleList,
        ← RandomOracle.memoize_map_ofList, pmf_norm])

private theorem oprfCDHRun_cH'_length_le (n outLen : ℕ) (vWord : List Bool)
    {prog : FunctionOracleComp OPRFOp Bool} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    ∀ res ∈ (oprfCDHRun F d n outLen vWord prog).support, res.2.cH'.length ≤ Q := by
  intro res hres
  simpa using ProbOracleComp.measure_runState_le (cost := fun _ => 1) hQ
    (fun req => oprfCDHHandler F n d outLen vWord req)
    (fun st : OPRFCDHState => st.cH'.length) (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ ⟨a, st'⟩ hm => by
      rcases op with _ | _ | _
      · supp_cases hm [StateT.run, oprfCDHHandler_hashIn] with ⟨_, _, _, rfl⟩
        exact Nat.le_succ _
      · supp_cases hm [StateT.run, oprfCDHHandler_hashOut] with ⟨⟨y, c⟩, hy, _, rfl⟩
        rw [ProbComp.eval_memoize] at hy
        exact RandomOracle.length_le_of_mem_support_memoize _ _ _ hy
      · supp_cases hm [StateT.run, oprfCDHHandler_eval] with ⟨_, _, _, _, _, rfl⟩
        exact Nat.le_succ _) ⟨[], [], []⟩ res hres

private theorem closeTo_oprfRealElem_runWith {F : PrimeOrderGroupFamily} {d : F.Desc}
    {k : ZMod (F.order d)} (outLen : ℕ) {Q : ℕ} {μ ν : PMF (F.Carrier d)} {ε : ℝ≥0∞}
    (hdist : CloseTo μ ν ε) {prog : FunctionOracleComp OPRFOp Bool} (hQ : prog.IsQueryBounded Q) :
    CloseTo
      ((ProbOracleComp.runWith (oprfRealElemHandler F d k outLen μ) prog
        (emptyC, emptyC)).map Prod.fst)
      ((ProbOracleComp.runWith (oprfRealElemHandler F d k outLen ν) prog
        (emptyC, emptyC)).map Prod.fst) ((Q : ℝ≥0∞) * ε) := by
  refine (ProbOracleComp.closeTo_runWith_of_isQueryBounded (fun ⟨op, req⟩ ⟨cH, cH'⟩ => ?_)
    hQ _).map _
  rcases op with _ | _ | _
  · exact (closeTo_answer_of_closeTo hdist req cH).map _
  · exact (CloseTo.refl _).mono bot_le
  · exact (closeTo_answer_of_closeTo hdist req cH).bind_left _

private theorem closeTo_oprfIdealElem_runWith {F : PrimeOrderGroupFamily} {d : F.Desc}
    (outLen : ℕ) {Q : ℕ} {μ ν : PMF (F.Carrier d)} {ε : ℝ≥0∞}
    (hdist : CloseTo μ ν ε) {prog : FunctionOracleComp OPRFOp Bool} (hQ : prog.IsQueryBounded Q) :
    CloseTo
      (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen μ) prog (emptyC, emptyC, emptyC))
      (ProbOracleComp.runWith (oprfIdealElemHandler F d outLen ν) prog (emptyC, emptyC, emptyC))
      ((Q : ℝ≥0∞) * ε) := by
  refine ProbOracleComp.closeTo_runWith_of_isQueryBounded (fun ⟨op, req⟩ ⟨cH, cH', cEval⟩ => ?_)
    hQ _
  rcases op with _ | _ | _
  · exact (closeTo_answer_of_closeTo hdist req cH).map _
  · exact (CloseTo.refl _).mono bot_le
  · exact (closeTo_answer_of_closeTo hdist req cH).bind_left _

private theorem oprf_pk_eq (includePK : Bool) (kExp : ℕ) :
    (if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []) =
      oprfPK F d includePK (kExp : ZMod (F.order d)) := by
  cases includePK <;> simp [oprfPK, F.smul_encode]

private theorem closeTo_unifExp_sampleExp (n : ℕ) :
    CloseTo (unifExp F d) ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      (1 / 2 ^ n : ℝ≥0∞) := by
  simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using F.closeTo_uniform_sampleExp n d

section Reduction

variable (includePK : Bool) (outLen : ℕ → ℕ)
variable (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool) (n : ℕ)

private theorem oprfToCDHWord_eval_eq {k b : ZMod (F.order d)} (hb : b ≠ 0) :
    oprfCDHWinProb F d includePK outLen adversary n k b =
      ∑' z : Bool × OPRFCDHState,
        oprfCDHRun F d n (outLen n) (F.encode d (b • F.generator d))
          (adversary (n, d, oprfPK F d includePK k)) z *
          ((ProbComp.eval (ProbComp.sampleModIndex n z.2.cH'.length)).bind fun idx =>
            PMF.pure (decide (extractOPRFCDH F d z.2 idx =
              F.encode d ((k * b) • F.generator d)))) true := by
  have hne0 : (F.encode d (b • F.generator d) == F.encode d 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, (F.encode_injective d).eq_iff]
    exact fun h0 => hb (F.smul_generator_injective d (by simpa using h0))
  simp only [oprfCDHWinProb, oprfToCDHWord, oprfPK, hne0, Bool.false_eq_true, ↓reduceIte,
    oprfCDHRun, pmf_norm, PMF.bind_apply]
  refine tsum_congr fun z => congrArg (_ * ·) (tsum_congr fun idx => congrArg (_ * ·) ?_)
  cases h : z.2.cH.lookup (undelimit (z.2.cH'.getD idx ([], [])).1) <;>
    simp only [extractOPRFCDH_eq, h, pmf_norm, PMF.pure_apply]

private theorem oprfCDHState_point_bound (k b : ZMod (F.order d)) (pk : List Bool) {Q : ℕ}
    (hQpk : (adversary (n, d, pk)).IsQueryBounded Q) (z : Bool × OPRFCDHState)
    (hz : z ∈ (oprfCDHRun F d n (outLen n) (F.encode d (b • F.generator d))
      (adversary (n, d, pk))).support)
    (hwin : oprfElemWin F d k (fun x => (z.2.cH.lookup x).map fun r : ℕ =>
      ((r : ZMod (F.order d)) * b) • F.generator d) (RandomOracle.ofList z.2.cH')) :
    1 ≤ (Q : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex n z.2.cH'.length)).bind
      fun idx => PMF.pure (decide (extractOPRFCDH F d z.2 idx =
        F.encode d ((k * b) • F.generator d)))) true + (Q : ℝ≥0∞) / 2 ^ n := by
  rcases z with ⟨bit, st⟩
  rcases hwin with ⟨x, h, hx, hq⟩
  obtain ⟨r, hr_look, hr_eq⟩ := Option.map_eq_some_iff.mp hx
  have hr_nz := oprfCDHRun_cH_nonzero F d n (outLen n) _ _ _ hz (x, r)
    (List.mem_of_lookup_eq_some hr_look)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (List.mem_of_lookup_eq_some hy)
  have hidx_eq : extractOPRFCDH F d st i = F.encode d ((k * b) • F.generator d) := by
    have hgd : (st.cH'.getD i ([], [])).1 = encProd encBits encBits (x, F.encode d (k • h)) := by
      simpa [List.getD, hi_lt] using congrArg Prod.fst hi_eq
    rw [extractOPRFCDH_eq, hgd, encProd_apply, encBits_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, hr_look]
    dsimp only
    rw [F.smul_encode, ← hr_eq, natCast_invExpNat hr_nz, smul_smul, smul_smul,
      mul_assoc, mul_left_comm k, ← mul_assoc, inv_mul_cancel₀ hr_nz, one_mul]
  have hterm_le : ProbComp.eval (ProbComp.sampleModNat n st.cH'.length) i ≤
      ((ProbComp.eval (ProbComp.sampleModIndex n st.cH'.length)).bind fun idx =>
        PMF.pure (decide (extractOPRFCDH F d st idx =
          F.encode d ((k * b) • F.generator d)))) true := by
    rw [← ProbComp.sampleModIndex_eq_sampleModNat n (Nat.zero_lt_of_lt hi_lt), PMF.bind_apply]
    simpa [hidx_eq] using le_tsum (fun idx => (ProbComp.eval (ProbComp.sampleModIndex n
      st.cH'.length)) idx * (PMF.pure (decide (extractOPRFCDH F d st idx =
        F.encode d ((k * b) • F.generator d)))) true) i
  have hq_le : (st.cH'.length : ℝ≥0∞) ≤ Q := by
    exact_mod_cast oprfCDHRun_cH'_length_le F d n (outLen n) _ hQpk _ hz
  exact (ProbComp.one_le_mul_eval_sampleModNat_add (w := n) (m := st.cH'.length) hi_lt).trans
    (by gcongr)

private theorem oprfCDHState_win_bound {k b : ZMod (F.order d)} (hb : b ≠ 0) {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemCDHDist F d n b))
      (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)).toOuterMeasure
        {x | oprfElemWin F d k x.2.1 x.2.2.1} ≤
      (Q : ℝ≥0∞) * oprfCDHWinProb F d includePK outLen adversary n k b + (Q : ℝ≥0∞) / 2 ^ n := by
  have hQpk := hQ _ (isValidPK_oprfPK F d includePK k)
  let cdhRun := oprfCDHRun F d n (outLen n) (F.encode d (b • F.generator d))
    (adversary (n, d, oprfPK F d includePK k))
  let guessProb (st : OPRFCDHState) : ℝ≥0∞ :=
    ((ProbComp.eval (ProbComp.sampleModIndex n st.cH'.length)).bind fun idx =>
      PMF.pure (decide (extractOPRFCDH F d st idx =
        F.encode d ((k * b) • F.generator d)))) true
  rw [← runWith_cdhRun_map_eq_idealElem, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply,
    oprfToCDHWord_eval_eq F d includePK outLen adversary n (k := k) hb]
  refine (tsum_le_tsum (g := fun z => (Q : ℝ≥0∞) * (cdhRun z * guessProb z.2) +
      cdhRun z * ((Q : ℝ≥0∞) / 2 ^ n)) fun z => ?_).trans (le_of_eq ?_)
  · by_cases hwin : oprfElemWin F d k (fun x => (z.2.cH.lookup x).map fun r : ℕ =>
        ((r : ZMod (F.order d)) * b) • F.generator d) (RandomOracle.ofList z.2.cH')
    · by_cases hsupp : z ∈ cdhRun.support
      · rw [Set.indicator_of_mem hwin]
        have hpb := oprfCDHState_point_bound F d outLen adversary n k b _ hQpk z hsupp hwin
        exact (mul_one (cdhRun z)).symm.trans_le
          ((mul_le_mul_of_nonneg_left hpb zero_le).trans_eq
            (by rw [mul_add, ← mul_assoc, mul_comm (cdhRun z) (Q : ℝ≥0∞), mul_assoc]))
      · rw [Set.indicator_of_mem hwin, (PMF.apply_eq_zero_iff _ _).mpr hsupp]
        exact zero_le
    · simp [Set.indicator_of_notMem, hwin]
  · rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem closeTo_oprfPRF_real_unif {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFRealHandler F n d (outLen n) kExp q).run ([], []))).map Prod.fst)
      ((unifExp F d).bind fun k =>
        (ProbOracleComp.runWith (oprfRealElemHandler F d k (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC)).map Prod.fst)
      (((Q + 1 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  simp_rw [oprf_pk_eq, runWith_realList_eq_realElem]
  have h1 := CloseTo.bind (closeTo_unifExp_sampleExp F d n).symm fun k _ =>
    closeTo_oprfRealElem_runWith (k := k) (outLen n) (closeTo_oprfElemUnif_samp F d n).symm
      (hQ _ (isValidPK_oprfPK F d includePK k))
  simp only [PMF.bind_map, Function.comp_def] at h1
  exact h1.mono (le_of_eq (by
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, add_mul, one_mul, add_comm]))

private theorem closeTo_oprfPRF_unif_ideal {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((unifExp F d).bind fun k =>
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)).map Prod.fst)
      ((ProbComp.eval (F.sampleExp n d)).bind fun kExp =>
        let pk := if includePK then F.smul (d, kExp, F.encode d (F.generator d)) else []
        (ProbComp.eval (((adversary (n, d, pk)).runState fun q =>
          oprfPRFIdealHandler F n d (outLen n) q).run ([], [], []))).map Prod.fst)
      (((Q + 1 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  simp_rw [oprf_pk_eq, runWith_idealList_eq_idealElem]
  have h1 := CloseTo.bind (closeTo_unifExp_sampleExp F d n) fun k _ =>
    (closeTo_oprfIdealElem_runWith (outLen n) (closeTo_oprfElemUnif_samp F d n)
      (hQ _ (isValidPK_oprfPK F d includePK k))).map Prod.fst
  simp only [PMF.bind_map, Function.comp_def] at h1
  exact h1.mono (le_of_eq (by
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, add_mul, one_mul, add_comm]))

private theorem oprfElemWin_prob_le_cdh (k : ZMod (F.order d)) {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
      (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)).toOuterMeasure
        {x | oprfElemWin F d k x.2.1 x.2.2.1} ≤
      ((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
        (Q : ℝ≥0∞) * ∑' b : ZMod (F.order d), unifExp F d b *
          oprfCDHWinProb F d includePK outLen adversary n k b := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let μ := ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
    (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)
  let S : Set (Bool × ElemCache F d × BitsCache × BitsCache) :=
    {x | oprfElemWin F d k x.2.1 x.2.2.1}
  let err : ℝ≥0∞ := 2 * (Q : ℝ≥0∞) / 2 ^ n + (Q : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹
  have hpt : ∀ b : ZMod (F.order d), b ≠ 0 → μ.toOuterMeasure S ≤
      (Q : ℝ≥0∞) * oprfCDHWinProb F d includePK outLen adversary n k b + err := fun b hb => by
    have hclose := closeTo_oprfIdealElem_runWith (outLen n) (closeTo_oprfElemUnif_cdhDist F d n hb)
      (hQ _ (isValidPK_oprfPK F d includePK k)) S
    have hcdh := oprfCDHState_win_bound F d includePK outLen adversary n (k := k) hb hQ
    refine hclose.trans ((add_le_add hcdh le_rfl).trans (le_of_eq ?_))
    dsimp only [err]
    simp only [div_eq_mul_inv]
    ring
  have h0 : ∑' b : ZMod (F.order d), unifExp F d b * (if b = 0 then (1 : ℝ≥0∞) else 0) =
      (F.order d : ℝ≥0∞)⁻¹ := by
    rw [tsum_eq_single (0 : ZMod (F.order d)) (fun b hb => by simp [hb])]
    simp [unifExp, PMF.uniformOfFintype_apply, ZMod.card]
  calc μ.toOuterMeasure S
      = ∑' b : ZMod (F.order d), unifExp F d b * μ.toOuterMeasure S := by
        rw [ENNReal.tsum_mul_right, (unifExp F d).tsum_coe, one_mul]
    _ ≤ ∑' b : ZMod (F.order d), (unifExp F d b * (if b = 0 then (1 : ℝ≥0∞) else 0) +
          ((Q : ℝ≥0∞) * (unifExp F d b * oprfCDHWinProb F d includePK outLen adversary n k b) +
            unifExp F d b * err)) := by
        refine tsum_le_tsum fun b => ?_
        by_cases hb : b = 0
        · simp only [hb, ↓reduceIte, mul_one]
          exact (mul_le_of_le_one_right zero_le (PMF.toOuterMeasure_le_one μ S)).trans le_self_add
        · simp only [hb, ↓reduceIte, mul_zero, zero_add]
          exact (mul_le_mul_of_nonneg_left (hpt b hb) zero_le).trans_eq
            (by rw [mul_add, mul_left_comm])
    _ = _ := by
        simp only [tsum_add, h0, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
          (unifExp F d).tsum_coe, one_mul, err]
        push_cast
        ring

private theorem closeTo_oprfPRF_unif_mid {Q : ℕ}
    (hQ : ∀ pk, IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded Q) :
    CloseTo
      ((unifExp F d).bind fun k =>
        (ProbOracleComp.runWith (oprfRealElemHandler F d k (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC)).map Prod.fst)
      ((unifExp F d).bind fun k =>
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d))
          (adversary (n, d, oprfPK F d includePK k)) (emptyC, emptyC, emptyC)).map Prod.fst)
      (((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
        (Q : ℝ≥0∞) * oprfExpCDHWin F d includePK outLen adversary n) := by
  refine (CloseTo.bind_right_tsum (unifExp F d)
    (err := fun k => ((2 * Q : ℕ) : ℝ≥0∞) / 2 ^ n + ((Q + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
      (Q : ℝ≥0∞) * ∑' b : ZMod (F.order d), unifExp F d b *
        oprfCDHWinProb F d includePK outLen adversary n k b) fun k _ => ?_).mono (le_of_eq ?_)
  · let prog := adversary (n, d, oprfPK F d includePK k)
    have hmap := runWith_coupledIdeal_map_eq_idealElem F d k (outLen n) prog
    have hbad_le : (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k (outLen n)) prog
        (emptyC, emptyC, emptyC, false)).toOuterMeasure {x | x.2.2.2.2 = true} ≤
        (ProbOracleComp.runWith (oprfIdealElemHandler F d (outLen n) (oprfElemUnifDist F d)) prog
          (emptyC, emptyC, emptyC)).toOuterMeasure {x | oprfElemWin F d k x.2.1 x.2.2.1} := by
      rw [← hmap, PMF.toOuterMeasure_map_apply]
      exact PMF.toOuterMeasure_mono _ fun x ⟨hbad, hx⟩ =>
        oprfCoupledIdeal_bad_imp_win F d k (outLen n) _ x hx hbad
    have hc := (closeTo_coupledIdeal_coupledReal F d k (outLen n) prog).symm.map Prod.fst
    rw [runWith_coupledReal_eq_realElem,
      show (ProbOracleComp.runWith (oprfCoupledIdealHandler F d k (outLen n)) prog
        (emptyC, emptyC, emptyC, false)).map Prod.fst = _ from by
        simpa [pmf_norm] using congrArg (PMF.map Prod.fst) hmap] at hc
    exact hc.mono (hbad_le.trans (oprfElemWin_prob_le_cdh F d includePK outLen adversary n k hQ))
  · simp_rw [mul_add]
    simp only [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, oprfExpCDHWin]
    congr 2
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun a => mul_left_comm _ _ _

end Reduction

private theorem oprfWordPRF_query_bound {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp Bool}
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encBool adversary) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, ∀ d ∈ (setup n).support, ∀ pk,
      IsValidPK F d pk → (adversary (n, d, pk)).IsQueryBounded (Q n) := by
  obtain ⟨cd, kd, hdesc_le⟩ := hdesc
  obtain ⟨ce, ke, henc_le⟩ := F.exists_length_encode_le
  obtain ⟨ca, da, hQ_raw⟩ := hA.query_bounds
  let Ld (n : ℕ) : ℕ := cd * (n + 1) ^ kd
  let B (n : ℕ) : ℕ := ce * (Ld n + 1) ^ ke
  let Q (n : ℕ) : ℕ := ca * (2 * n + 4 * Ld n + 4 * B n + 8) ^ da
  refine ⟨Q, by dsimp only [Q, B, Ld]; fun_prop, fun n d hd pk hpk => ?_⟩
  have hdesc_n : (F.encDesc d).length ≤ Ld n := hdesc_le n d hd
  have hpk_le : pk.length ≤ B n := by
    rcases hpk with rfl | ⟨x, rfl⟩
    · simp
    · exact (henc_le d x).trans (by dsimp only [B, Ld]; gcongr)
  have hlen : (encOPRFPRFInput F (n, d, pk)).length + 1 ≤
      2 * n + 4 * Ld n + 4 * B n + 8 := by enc_len [encOPRFPRFInput]
  exact (hQ_raw (n, d, pk)).1.mono (by dsimp only [Q]; gcongr)

end Hybrid

/-- **Word-level CDH implies Diffie–Hellman OPRF pseudorandomness** ([BonehShoup2023], §11.6.3,
eq. (11.21) and Exercise 11.3, p. 458): every uniform strict oracle-PPT distinguisher against
`OPRF2` (`includePK = true`) or `OPRF1` (`includePK = false`) has negligible advantage under
`WordCDH`, whenever `outLen` is polynomial-time computable in unary and `setup` outputs group
descriptions of polynomially bounded length. -/
theorem WordCDH.oprfWordPRF {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.WordCDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    OPRFWordPRF F setup includePK outLen := by
  intro adversary hA
  obtain ⟨Q, hQ_poly, hQ_bound⟩ := oprfWordPRF_query_bound hdesc hA
  have hcdh_red := hCDH (oprfToCDHWord F includePK outLen adversary)
    (isPPTOn_oprfToCDHWord hout hA)
  have hinv_neg := hCDH.cdh.negligible_expected_inv_order
  have hle : ∀ n, Game.advantage (oprfPRFWordRealGame F setup includePK outLen adversary n)
      (oprfPRFWordIdealGame F setup includePK outLen adversary n) ≤
      (((4 * Q n + 2 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((Q n + 1 : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (Q n : ℝ≥0) * Game.succProbability (F.cdhWordGame setup
          (oprfToCDHWord F includePK outLen adversary) n) := fun n => by
    rw [← ENNReal.coe_le_coe, ← Game.closeTo_iff_coe_advantage_le]
    have hcdh_true : (Game.succProbability (F.cdhWordGame setup
        (oprfToCDHWord F includePK outLen adversary) n) : ℝ≥0∞) =
        ∑' d : F.Desc, setup n d * oprfExpCDHWin F d includePK outLen adversary n := by
      rw [Game.coe_succProbability_ennreal]
      simp [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, ProbComp.eval_bind,
        ProbComp.eval_uniform, PMF.bind_apply, PMF.map_apply, oprfExpCDHWin, oprfCDHWinProb,
        unifExp]
    have hinv_eq : ((∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0∞) =
        ∑' d : F.Desc, setup n d * (F.order d : ℝ≥0∞)⁻¹ :=
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top <|
        (tsum_le_tsum fun d => mul_le_of_le_one_right zero_le
          (ENNReal.inv_le_one.mpr (by exact_mod_cast (F.prime_order d).pos))).trans_eq
          (setup n).tsum_coe)
    simp only [oprfPRFWordRealGame, oprfPRFWordIdealGame, oprfKeyGenWord, Game.withSetup, pmf_norm]
    refine (CloseTo.bind_right_tsum (setup n)
      (err := fun d => ((4 * Q n + 2 : ℕ) : ℝ≥0∞) / 2 ^ n +
        ((Q n + 1 : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ +
        (Q n : ℝ≥0∞) * oprfExpCDHWin F d includePK outLen adversary n) fun d hd => ?_).mono
      (le_of_eq ?_)
    · game_trans using
        [closeTo_oprfPRF_real_unif F d includePK outLen adversary n (hQ_bound n d hd),
         closeTo_oprfPRF_unif_mid F d includePK outLen adversary n (hQ_bound n d hd),
         closeTo_oprfPRF_unif_ideal F d includePK outLen adversary n (hQ_bound n d hd)]
      refine le_of_eq ?_
      simp only [div_eq_mul_inv]
      push_cast
      ring
    · simp_rw [mul_add]
      rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, (setup n).tsum_coe, one_mul]
      simp_rw [mul_left_comm ((setup n) _)]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← hcdh_true, ← hinv_eq]
      push_cast [ENNReal.coe_div (pow_ne_zero n two_ne_zero)]
      rfl
  negligible using hle

/-- **Typed CDH implies Diffie–Hellman OPRF pseudorandomness** for every
`DecodablePrimeOrderGroupFamily` ([BonehShoup2023], §11.6.3, eq. (11.21) and Exercise 11.3,
p. 458): derived directly from `WordCDH.oprfWordPRF` via `cdh_iff_encoded`. -/
theorem CDH.oprfWordPRF {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k) :
    OPRFWordPRF F.toPrimeOrderGroupFamily setup includePK outLen :=
  WordCDH.oprfWordPRF ((F.cdh_iff_encoded setup).mp hCDH) hout hdesc

/-! ### Deviating-sender `OPRF2` security in the random-oracle model -/

/-- **Deviating-sender `OPRF2` oracle-hit bound** ([BonehShoup2023], §11.6.3, p. 456): when a
deviating sender adds `dev v ≠ 0` to `k • v`, the fair-coin receiver's `H'` query word
`encProd encBits encBits (xWord, oprfUnblind2Word ...)` hits any fixed list `queries` of `H'`
queries with probability at most `queries.length / (F.order d - 1) + 2 / 2 ^ n`. -/
theorem oprf2_deviating_sender_hit_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (k : ZMod (F.order d)) (h : F.Carrier d) (dev : F.Carrier d → F.Carrier d)
    (hdev : ∀ v, dev v ≠ 0) (xWord : List Bool) (queries : List (List Bool)) :
    ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map fun st =>
      let v := maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
        (st.maskExp : ZMod (F.order d)) h
      encProd encBits encBits (xWord,
        oprfUnblind2Word F d (F.encode d (k • F.generator d)) st.blindExp st.maskExp
          (F.encode d (k • v + dev v)))).toOuterMeasure
      {q | q ∈ queries} ≤
      ((queries.length : ℝ≥0∞) / (F.order d - 1 : ℕ)) + ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let f : F.Carrier d → List Bool := fun u => encProd encBits encBits (xWord, F.encode d u)
  rw [Cslib.Probability.PMF.map_congr_on_support _ _ (fun st =>
      let v := maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
        (st.maskExp : ZMod (F.order d)) h
      f (maskedUnblind (k • F.generator d) (expToUnit (F.order d) st.blindExp)
        (st.maskExp : ZMod (F.order d)) (k • v + dev v))) fun st hst => by
    supp_cases hst [oprfBlind2Word] with ⟨ρ, hρsup, _, _, rfl⟩
    dsimp only [f]
    rw [oprfUnblind2Word_encode (F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hρsup)]]
  have hj := (oprf2_deviating_sender_joint F n d k h dev hdev).map (fun p => f p.2)
  simp only [pmf_norm, PMF.bind_const] at hj
  let g : (ZMod q)ˣ → List Bool := fun ρ => f (k • h + (ρ : ZMod q) • F.generator d)
  have hginj : Function.Injective g := fun ρ₁ ρ₂ hρ =>
    Units.ext (F.smul_generator_injective d (add_left_cancel (F.encode_injective d
      (by simpa [g, f] using congrArg dropDelimited hρ))))
  have hunif : ((PMF.uniformOfFintype (ZMod q)ˣ).map g).toOuterMeasure {w | w ∈ queries} ≤
      (queries.length : ℝ≥0∞) / (q - 1 : ℕ) := by
    have hfilt : (Finset.univ.filter fun ρ : (ZMod q)ˣ => g ρ ∈ queries).card ≤ queries.length :=
      ((Finset.card_image_of_injective _ hginj).symm.trans_le (Finset.card_le_card fun w hw => by
        rcases Finset.mem_image.mp hw with ⟨_, hmem, rfl⟩
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hmem).2)).trans
        (List.toFinset_card_le queries)
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum : ∑ ρ : (ZMod q)ˣ, (g ⁻¹' {w | w ∈ queries}).indicator
          (PMF.uniformOfFintype (ZMod q)ˣ) ρ =
        ∑ ρ : (ZMod q)ˣ, if g ρ ∈ queries then ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 :=
      Finset.sum_congr rfl fun ρ _ => by
        by_cases hmem : g ρ ∈ queries <;>
          simp [Set.indicator, hmem, PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient,
            Nat.totient_prime Fact.out]
    rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
    gcongr
  exact (hj {w | w ∈ queries}).trans (add_le_add hunif le_rfl)

/-- **Deviating-sender `OPRF2` output randomness in the ROM** ([BonehShoup2023], §11.6.3, p. 456):
against any fixed cache of `cache.length` prior queries to `H'`, a deviating sender adding
`dev v ≠ 0` to `k • v` leaves the fair-coin receiver's word-level unblinded ROM evaluation
`H'(x, oprfUnblind2Word ...)` within statistical distance
`cache.length / (F.order d - 1) + 2 / 2 ^ n` of uniform `BitString.uniformList outLen`. -/
theorem closeTo_oprf2_deviating_sender_rom_eval (F : PrimeOrderGroupFamily) (n outLen : ℕ)
    (d : F.Desc) (k : ZMod (F.order d)) (h : F.Carrier d) (dev : F.Carrier d → F.Carrier d)
    (hdev : ∀ v, dev v ≠ 0) (xWord : List Bool) (cache : List (List Bool × List Bool)) :
    CloseTo
      ((ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).bind fun st =>
        let v := maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
          (st.maskExp : ZMod (F.order d)) h
        let uWord := oprfUnblind2Word F d (F.encode d (k • F.generator d)) st.blindExp st.maskExp
          (F.encode d (k • v + dev v))
        (RandomOracle.answer (fun _ => BitString.uniformList outLen)
          (encProd encBits encBits (xWord, uWord)) (RandomOracle.ofList cache)).map
          Prod.fst)
      (BitString.uniformList outLen)
      (((cache.length : ℝ≥0∞) / (F.order d - 1 : ℕ)) + ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  let qDist := (ProbComp.eval (oprfBlind2Word F n d (F.encode d h))).map fun st =>
    let v := maskedBlind (F.generator d) (expToUnit (F.order d) st.blindExp)
      (st.maskExp : ZMod (F.order d)) h
    encProd encBits encBits (xWord,
      oprfUnblind2Word F d (F.encode d (k • F.generator d)) st.blindExp st.maskExp
        (F.encode d (k • v + dev v)))
  let queries := cache.map Prod.fst
  have hclose : CloseTo
      (qDist.bind fun qWord => (RandomOracle.answer (fun _ => BitString.uniformList outLen) qWord
        (RandomOracle.ofList cache)).map Prod.fst)
      (BitString.uniformList outLen)
      (qDist.toOuterMeasure {q | q ∈ queries}) := by
    conv => arg 2; rw [← PMF.bind_const qDist (BitString.uniformList outLen)]
    refine (CloseTo.bind_right_tsum qDist
      (err := fun qWord => if qWord ∈ queries then (1 : ℝ≥0∞) else 0) fun qWord _ => ?_).mono
      (le_of_eq ?_)
    · by_cases hmem : qWord ∈ queries
      · simp only [hmem, ↓reduceIte]
        exact fun S => (PMF.toOuterMeasure_le_one _ S).trans le_add_self
      · have hnone : (RandomOracle.ofList cache) qWord = none :=
          List.lookup_eq_none_iff.mpr fun p hp =>
            bne_iff_ne.mpr fun heq => hmem (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
        simp only [hmem, ↓reduceIte, RandomOracle.answer_of_none _ _ _ hnone, pmf_norm,
          Probability.PMF.map_id', CloseTo.refl]
    · rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun qWord => by
        by_cases hmem : qWord ∈ queries <;> simp [Set.indicator, hmem]
  simpa only [qDist, queries, List.length_map, pmf_norm] using
    hclose.mono (oprf2_deviating_sender_hit_le F n d k h dev hdev xWord queries)

end Cslib.Crypto.Protocols.OPRF
