/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.NybergRueppelSig.ForkPass
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# ROM EUF-CMA security of Nyberg–Rueppel signatures under discrete logarithms

This module completes the asymptotic security reduction from
`PrimeOrderGroupFamily.DiscreteLog` to `ROMSignature.EUFCMA` for `nrNativeROMScheme`, using the
word-level scheme in `Scheme.lean` and the strict-PPT forking pass in `ForkPass.lean`.

Unlike Schnorr signatures, Nyberg–Rueppel hashes only the reconstructed commitment
`K = s • g + r • pk`, not the message. A winning forgery therefore either:
1. Hits a point programmed by an earlier signing query (`case1 = true`), immediately yielding
   a witness `(progR, progS)` against `(rWord, sWord)` in Pass 1 because freshness ensures the
   forged and signed messages differ while sharing `(K, c)`; or
2. Names a valid own hash query position (`index = j + 1`), enabling a Bellare–Neven fork that
   either yields `r₁ ≠ r₂ (mod q)` (extracting `sk`) or satisfies `r₁ ≡ r₂ (mod q)` (a collision
   `c₂ - c₁ ≡ m₁ - m₂` bounded by `(2 * 2 ^ msgWidth) / 2 ^ width`).

## Main definitions

* `nrForkOutput`, `nrForkingAdversary`: the strict-PPT two-pass discrete-log reduction adversary.

## Main results

* `isPPTOn_nrForkingAdversary`: uniform strict-PPT certificate for `nrForkingAdversary`.
* `DiscreteLog.eufCma_nrNativeROMScheme`: `nrNativeROMScheme` is EUF-CMA secure in the ROM under
  `F.DiscreteLog`, provided `2 ^ width n ≤ q` and
  `Negligible (fun n => (2 ^ msgWidth n : ℝ≥0) / 2 ^ width n)`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### The native forking adversary -/

/-- Final discrete-log extraction from the two native forking passes.
Case 1 (`first.case1 = true`) extracts from the forged signature `(first.rWord, first.sWord)` and
the colliding programmed signing entry `(first.progR, first.progS)` captured during Pass 1.
Otherwise, when Pass 1 and Pass 2 fork at a shared own hash query with `r₁ ≢ r₂ (mod q)`,
extraction uses `(first.rWord, first.sWord)` and `(second.rWord, second.sWord)`. -/
@[expose] def nrForkOutput (d : F.Desc) (answers answers' : List (List Bool))
    (first second : NRForkOut) : List Bool :=
  if first.case1 = true then
    (extractNat (F.order d) (ofBits first.rWord) (ofBits first.progS)
      (ofBits first.progR) (ofBits first.sWord)).bits
  else if first.index ≠ 0 ∧ second.index = first.index ∧
      answers.getD (first.index - 1) [] ≠ answers'.getD (first.index - 1) [] ∧
      ofBits first.rWord % F.order d ≠ ofBits second.rWord % F.order d then
    (extractNat (F.order d) (ofBits first.rWord) (ofBits second.sWord)
      (ofBits second.rWord) (ofBits first.sWord)).bits
  else []

/-- Input tuple to the two-pass Nyberg–Rueppel witness extractor `nrForkOutput`. -/
abbrev NRForkOutIn (F : PrimeOrderGroupFamily) :=
  F.Desc × List (List Bool) × List (List Bool) × NRForkOut × NRForkOut

/-- Canonical prefix-free bit-string encoding of `NRForkOutIn`. -/
abbrev encNRForkOutIn : NRForkOutIn F ↪ List Bool :=
  encProd F.encDesc (encProd (encList encBits) (encProd (encList encBits)
    (encProd encNRForkOut encNRForkOut)))

/-- `nrForkOutput` is computable in polynomial time. -/
theorem computableInPolyTime_nrForkOutput :
    ComputableInPolyTime (fun x : NRForkOutIn F =>
        F.nrForkOutput x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encNRForkOutIn F) encBits := by
  have hofBits : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  unfold nrForkOutput
  realize_ppt

/-- **The two-pass native discrete-log adversary** induced by a guarded replay machine `machine`. -/
noncomputable def nrForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width msgWidth : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let B := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList B
  let transcripts ← OracleComp.replicate (B + B) (F.nrSimulatedSample n input.1 (width n))
  let answers ← OracleComp.replicate (B + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (B + 1) (BitString.sampleList (width n))
  let first ← F.nrForkPass machine c e keyC keyD input.1
    ⟨n, msgWidth n, input.2, tape, ⟨transcripts, answers⟩⟩
  let second ← F.nrForkPass machine c e keyC keyD input.1
    ⟨n, msgWidth n, input.2, tape,
      ⟨transcripts, answers.take (first.index - 1) ++ answers'.drop (first.index - 1)⟩⟩
  return F.nrForkOutput input.1 answers answers' first second

/-- **The forking adversary is uniform strict PPT** whenever `width` and `msgWidth` are
computable in polynomial time. -/
theorem isPPTOn_nrForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    {width msgWidth : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.nrForkingAdversary machine c e keyC keyD width msgWidth input.1 input.2) := by
  have hB := computableInPolyTime_savedCoinBudget c e keyC keyD
  have hsim := F.isPPTOn_nrSimulatedSample
  have hpass := F.isPPTOn_nrForkPass machine c e keyC keyD
  have hout := F.computableInPolyTime_nrForkOutput
  unfold nrForkingAdversary
  realize_ppt

/-! ### Game hops and extraction law -/

section Law

private noncomputable def nrLazyHandler (d : F.Desc) (width msgWidth : ℕ)
    (x : ZMod (F.order d)) :
    (q : List Bool ⊕ List Bool) → StateT (List (List Bool × BitString width) × List (List Bool)) PMF
      (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool) (BitString width) q) :=
  RandomOracle.lazyProgramHandler (PMF.uniformOfFintype (BitString width))
    (fun msg => msg.length == msgWidth) (fun msg _ log => PMF.pure (([], []), msg :: log))
    (fun _ => PMF.uniformOfFintype (ZMod (F.order d)))
    (fun _ k => F.encode d (k • F.generator d))
    (fun msg k c log =>
      (F.nrSignCoins (d, F.encScalar d x, msg, F.encScalar d k, List.ofFn c), msg :: log))

private noncomputable def nrOverwriteHandler (d : F.Desc) (width msgWidth : ℕ)
    (x : ZMod (F.order d)) :
    (q : List Bool ⊕ List Bool) → StateT (List (List Bool × BitString width) × List (List Bool)) PMF
      (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool) (BitString width) q) :=
  RandomOracle.overwriteProgramHandler (PMF.uniformOfFintype (BitString width))
    (fun msg => msg.length == msgWidth) (fun msg _ log => PMF.pure (([], []), msg :: log))
    (fun _ => PMF.uniformOfFintype (ZMod (F.order d)))
    (fun _ k => F.encode d (k • F.generator d))
    (fun msg k c log =>
      (F.nrSignCoins (d, F.encScalar d x, msg, F.encScalar d k, List.ofFn c), msg :: log))

private theorem nrHandler_eq_lazyHandler (d : F.Desc) (width msgWidth : ℕ)
    (x : ZMod (F.order d)) :
    handler (F.nrWordROMScheme d width msgWidth) (x, x • F.generator d) =
      nrLazyHandler F d width msgWidth x := by
  funext q ⟨cache, log⟩
  have hbeq : @List.lookup (List Bool) (BitString width) instBEqOfDecidableEq =
      @List.lookup (List Bool) (BitString width) List.instBEq :=
    funext fun a => funext fun c => List.lookup_beq_congr instBEqOfDecidableEq List.instBEq a c
  cases q with
  | inl msg =>
    by_cases hm : msg.length == msgWidth
    · simp only [handler, nrWordROMScheme, nrLazyHandler, RandomOracle.lazyProgramHandler, hm,
        ↓reduceIte, ↓reduceDIte, ← OracleComp.runWith_eq_run_interpret, runWith_map, runWith_query,
        oracle, memoize, pmf_norm, hbeq]
      rfl
    · simp [handler, nrWordROMScheme, nrLazyHandler, RandomOracle.lazyProgramHandler, hm,
        PMF.bind_const]
  | inr word =>
    simp only [handler, nrLazyHandler, RandomOracle.lazyProgramHandler, oracle, memoize,
      ← PMF.bind_pure_comp, hbeq]
    rfl

private theorem nrCommitment_minEnt (d : F.Desc) (pt : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).map fun k => F.encode d (k • F.generator d)) pt ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  have hinj : Function.Injective fun k : ZMod (F.order d) => F.encode d (k • F.generator d) :=
    fun _ _ h => smul_left_injective (ZMod (F.order d)) (F.generator_ne_zero d)
      (F.encode_injective d h)
  rw [PMF.map_apply]
  by_cases hex : ∃ k : ZMod (F.order d), F.encode d (k • F.generator d) = pt
  · obtain ⟨k, rfl⟩ := hex
    rw [tsum_eq_single k fun k' hk' => by simp [hinj.ne hk'.symm]]
    simp [ZMod.card]
  · simp only [show ∀ k : ZMod (F.order d), pt ≠ F.encode d (k • F.generator d) from
      fun k h => hex ⟨k, h.symm⟩, ↓reduceIte, tsum_zero, zero_le]

/-- Typed `(challenge, scalar)` distribution underlying `nrSimulatedSample`. -/
@[expose] noncomputable def nrSimSampleDist (n : ℕ) (d : F.Desc) (width : ℕ) :
    PMF (BitString width × List Bool) :=
  (PMF.uniformOfFintype (BitString width)).bind fun c =>
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map fun s =>
      (c, F.encScalar d s)

private noncomputable def nrUniformSampleDist (d : F.Desc) (width : ℕ) :
    PMF (BitString width × List Bool) :=
  (PMF.uniformOfFintype (BitString width)).bind fun c =>
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => (c, F.encScalar d s)

private theorem closeTo_nrUniformSampleDist_nrSimSampleDist (n : ℕ) (d : F.Desc) (width : ℕ) :
    CloseTo (nrUniformSampleDist F d width) (nrSimSampleDist F n d width) (1 / 2 ^ n : ℝ≥0) := by
  unfold nrUniformSampleDist nrSimSampleDist
  exact CloseTo.bind_right _ fun c _ =>
    (F.closeTo_uniform_sampleExp n d).map fun s => (c, F.encScalar d s)

/-- `ProbComp.eval (F.nrSimulatedSample n d width)` equals
`(nrSimSampleDist F n d width).map nrTypedSampleWords`. -/
theorem eval_nrSimulatedSample_eq (n : ℕ) (d : F.Desc) (width : ℕ) :
    ProbComp.eval (F.nrSimulatedSample n d width) =
      (nrSimSampleDist F n d width).map nrTypedSampleWords := by
  rw [eval_nrSimulatedSample]
  simp only [nrSimSampleDist, nrTypedSampleWords, PMF.map_bind, PMF.map_comp,
    Function.comp_def]

private def nrEraseTable {width : ℕ} (table : List (NRTypedEntry width)) :
    List (List Bool × BitString width) :=
  table.map fun e => (e.point, e.challenge)

private theorem nrLookup_eraseTable {width : ℕ} (table : List (NRTypedEntry width))
    (word : List Bool) :
    (nrEraseTable table).lookup word =
      (table.find? (fun e => e.point == word)).map (·.challenge) := by
  induction table with
  | nil => rfl
  | cons e t ih =>
    by_cases he : e.point == word
    · simp [nrEraseTable, List.lookup, he, beq_iff_eq.mpr (beq_iff_eq.mp he).symm]
    · simpa [nrEraseTable, List.lookup, he,
        beq_false_of_ne fun h => he (beq_iff_eq.mpr h.symm)] using ih

private theorem nrOracle_eraseTable {width : ℕ} (table : List (NRTypedEntry width))
    (word : List Bool) :
    (oracle (BitString width) word).run (nrEraseTable table) =
      match table.find? (fun e => e.point == word) with
      | some e => PMF.pure (e.challenge, nrEraseTable table)
      | none => (PMF.uniformOfFintype (BitString width)).map fun c =>
          (c, (word, c) :: nrEraseTable table) := by
  have hlook : @List.lookup (List Bool) (BitString width) instBEqOfDecidableEq word
      (nrEraseTable table) = (table.find? (fun e => e.point == word)).map (·.challenge) :=
    (List.lookup_beq_congr instBEqOfDecidableEq List.instBEq _ _).trans
      (nrLookup_eraseTable table word)
  cases hfind : table.find? (fun e => e.point == word) with
  | some e => exact run_oracle_of_lookup_eq_some (by rw [hlook, hfind]; rfl)
  | none =>
    rw [← PMF.bind_pure_comp]
    exact run_oracle_of_lookup_eq_none (by rw [hlook, hfind]; rfl)

private noncomputable def nrSimOnlineStep (d : F.Desc) (msgWidth : ℕ) (pk : List Bool)
    {width : ℕ} (sample : BitString width × List Bool) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × BitString width) × List (List Bool)) PMF
        (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool) (BitString width) q)
  | .inl msg => fun (table, log) =>
    if msg.length == msgWidth then
      let rWord := ((ofBits msg + ofBits (List.ofFn sample.1)) % F.order d).bits
      let point := F.nrRecoverCommitBits (d, pk, rWord, sample.2)
      PMF.pure ((rWord, sample.2), ((point, sample.1) :: table, msg :: log))
    else PMF.pure (([], []), (table, msg :: log))
  | .inr word => fun (table, log) =>
    ((oracle (BitString width) word).run table).map fun (c, t') => (c, (t', log))

private noncomputable def nrSimOnlineHandler (d : F.Desc) (msgWidth : ℕ) (pk : List Bool)
    {width : ℕ} (source : PMF (BitString width × List Bool))
    (q : List Bool ⊕ List Bool) (st : List (List Bool × BitString width) × List (List Bool)) :
    PMF (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool) (BitString width) q ×
      (List (List Bool × BitString width) × List (List Bool))) :=
  source.bind fun sample => nrSimOnlineStep F d msgWidth pk sample q st

private theorem nrOverwrite_eq_nrSimOnline_uniform (d : F.Desc) (width msgWidth : ℕ)
    (x : ZMod (F.order d)) :
    nrOverwriteHandler F d width msgWidth x =
      nrSimOnlineHandler F d msgWidth (F.encode d (x • F.generator d))
        (nrUniformSampleDist F d width) := by
  funext q ⟨table, log⟩
  cases q with
  | inl msg =>
    by_cases hm : msg.length == msgWidth
    · simp only [nrOverwriteHandler, RandomOracle.overwriteProgramHandler, hm, ↓reduceDIte,
        nrSimOnlineHandler, nrUniformSampleDist, nrSimOnlineStep, ite_true, pmf_norm]
      pmf_swap with c
      let r : ZMod (F.order d) := (ofBits msg : ZMod (F.order d)) + ofBits (List.ofFn c)
      rw [← Probability.PMF.uniformOfFintype_bind_add_right (r * x)]
      congr 1; funext s
      have hr : F.encScalar d r = ((ofBits msg + ofBits (List.ofFn c)) % F.order d).bits := by
        simp [r, encScalar, encNat_apply, ← ZMod.val_natCast, Nat.cast_add]
      have hsign := F.nrSignCoins_encScalar d x (s + r * x) msg (List.ofFn c)
      simp only [show (ofBits msg : ZMod (F.order d)) + ofBits (List.ofFn c) = r from rfl,
        add_sub_cancel_right] at hsign
      rw [hsign, hr, F.nrRecoverCommitBits_encode, ← hr]
      simp [encScalar, ofBits_bits, add_smul, mul_smul]
    · simp only [nrOverwriteHandler, RandomOracle.overwriteProgramHandler, hm, ↓reduceDIte,
        nrSimOnlineHandler, nrSimOnlineStep, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
        PMF.pure_map]
  | inr word =>
    simp only [nrOverwriteHandler, RandomOracle.overwriteProgramHandler, nrSimOnlineHandler,
      nrSimOnlineStep, PMF.bind_const, oracle, memoize, StateT.run,
      List.lookup_beq_congr List.instBEq instBEqOfDecidableEq word table]

private theorem closeTo_run_nrSimOnline_uniform_sampled {α : Type}
    (d : F.Desc) (n width msgWidth : ℕ) (pk : List Bool)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool)
      (BitString width)) α) {Qs : ℕ} (hQs : IsCostBounded signingCost prog Qs)
    (st : List (List Bool × BitString width) × List (List Bool)) :
    CloseTo
      ((interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
        (nrSimOnlineHandler F d msgWidth pk (nrUniformSampleDist F d width)) prog).run st)
      ((interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
        (nrSimOnlineHandler F d msgWidth pk (nrSimSampleDist F n d width)) prog).run st)
      ((Qs : ℝ≥0) * (1 / 2 ^ n : ℝ≥0)) := by
  rw [← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
  refine hQs.closeTo_runWith (fun q st => ?_) st
  cases q with
  | inl msg =>
    simpa [signingCost, nrSimOnlineHandler] using
      (closeTo_nrUniformSampleDist_nrSimSampleDist F n d width).bind_left
        (fun sample => nrSimOnlineStep F d msgWidth pk sample (Sum.inl msg) st)
  | inr word =>
    simp [signingCost, nrSimOnlineHandler, nrSimOnlineStep, PMF.bind_const]

private noncomputable def nrPresampleStep (d : F.Desc) (msgWidth : ℕ) (pk : List Bool)
    {width : ℕ} (sample : BitString width × List Bool) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (NRTypedEntry width) × List (List Bool) × ℕ) PMF
        (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool) (BitString width) q)
  | .inl msg => fun (table, log, count) =>
    if msg.length == msgWidth then
      let rWord := ((ofBits msg + ofBits (List.ofFn sample.1)) % F.order d).bits
      let point := F.nrRecoverCommitBits (d, pk, rWord, sample.2)
      PMF.pure ((rWord, sample.2),
        (⟨point, sample.1, none, rWord, sample.2⟩ :: table, msg :: log, count))
    else PMF.pure (([], []), (table, msg :: log, count))
  | .inr word => fun (table, log, count) =>
    match table.find? (fun e => e.point == word) with
    | some e => PMF.pure (e.challenge, (table, log, count))
    | none => (PMF.uniformOfFintype (BitString width)).map fun c =>
        (c, (⟨word, c, some count, [], []⟩ :: table, log, count + 1))

private noncomputable def nrPresampleRel {width : ℕ}
    (s : (List (NRTypedEntry width) × List (List Bool) × ℕ) ×
      List (BitString width × List Bool)) :
    NRTypedState width :=
  ⟨s.1.1, s.1.2.1, s.1.2.2, s.2⟩

private theorem run_nrForkHandler_eq_withSampleList (d : F.Desc) (msgWidth : ℕ) (pk : List Bool)
    {width : ℕ} (fallback : BitString width × List Bool)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool)
      (BitString width)) (List Bool × (List Bool × List Bool)))
    (s : (List (NRTypedEntry width) × List (List Bool) × ℕ) ×
      List (BitString width × List Bool)) :
    interpret (fun _ => PMF.uniformOfFintype (BitString width))
        ((interpret (F.nrForkHandler d msgWidth pk fallback) prog).run (nrPresampleRel s)) =
      ((interpret (OracleComp.withSampleList fallback (nrPresampleStep F d msgWidth pk))
        prog).run s).map (Prod.map id nrPresampleRel) := by
  rw [← OracleComp.evalWith_eq_interpret,
    OracleComp.map_run_interpret (OracleComp.isMonadHom_evalWith _)]
  simp_rw [OracleComp.evalWith_eq_interpret]
  refine (run_interpret_map_state _ _ nrPresampleRel (fun q ⟨⟨table, log, count⟩, _⟩ => ?_)
    prog s).symm
  cases q with
  | inl msg =>
    by_cases hm : msg.length == msgWidth <;>
      simp [nrForkHandler, nrPresampleRel, OracleComp.withSampleList, nrPresampleStep, hm,
        interpret_pure]
  | inr word =>
    simp only [nrForkHandler, nrPresampleRel, OracleComp.withSampleList, nrPresampleStep]
    cases table.find? (fun e => e.point == word) <;>
      simp [interpret_map, interpret_query, interpret_pure, pmf_norm]

private theorem run_nrSimOnline_eq_nrForkProgram (d : F.Desc) (msgWidth : ℕ)
    (pk : List Bool) {width : ℕ} (fallback : BitString width × List Bool)
    (source : PMF (BitString width × List Bool))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool)
      (BitString width)) (List Bool × (List Bool × List Bool)))
    {qTotal : ℕ} (hq : prog.IsQueryBounded qTotal) :
    ((interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
        (nrSimOnlineHandler F d msgWidth pk source) prog).run ([], [])).bind
        (fun ((msg, rs), table, log) =>
          ((oracle (BitString width) (F.nrRecoverCommitBits (d, pk, rs.1, rs.2))).run table).map
            fun (c, _) =>
              F.isScalarWord d rs.1 && F.isScalarWord d rs.2 &&
                F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) && !log.contains msg) =
      ((PMF.iid source qTotal).map List.ofFn).bind fun trs =>
        (interpret (fun _ => PMF.uniformOfFintype (BitString width))
          ((interpret (F.nrForkHandler d msgWidth pk fallback) prog).run ⟨[], [], 0, trs⟩ >>=
            F.nrForkFinishTyped d msgWidth pk)).map (fun (_, out) => out.won) := by
  let proj : List (NRTypedEntry width) × List (List Bool) × ℕ →
      List (List Bool × BitString width) × List (List Bool) :=
    fun s => (nrEraseTable s.1, s.2.1)
  have hstep (q : List Bool ⊕ List Bool) (s : List (NRTypedEntry width) × List (List Bool) × ℕ) :
      (source.bind fun v => nrPresampleStep F d msgWidth pk v q s).map (Prod.map id proj) =
        nrSimOnlineHandler F d msgWidth pk source q (proj s) := by
    cases q with
    | inl msg =>
      by_cases hm : msg.length == msgWidth <;>
        simp [proj, nrSimOnlineHandler, nrSimOnlineStep, nrPresampleStep, hm, pmf_norm,
          PMF.bind_const, nrEraseTable]
    | inr word =>
      simp only [proj, nrSimOnlineHandler, nrSimOnlineStep, nrPresampleStep, PMF.bind_const,
        nrOracle_eraseTable]
      cases s.1.find? (fun e => e.point == word) <;> simp [pmf_norm, nrEraseTable]
  have hpres := IsCostBounded.run_interpret_presample_when (selected := fun _ => true)
    (by simpa [Bool.toNat] using hq) source fallback (nrPresampleStep F d msgWidth pk) ([], [], 0)
  simp only [↓reduceIte, show withSampleListWhen (fun _ => true) fallback
      (nrPresampleStep F d msgWidth pk) = withSampleList fallback (nrPresampleStep F d msgWidth pk)
    from funext fun _ => by simp [withSampleListWhen]] at hpres
  rw [show (([], []) : List (List Bool × BitString width) × List (List Bool)) =
        proj ([], [], 0) from rfl,
    ← run_interpret_map_state _ _ proj hstep prog ([], [], 0), ← hpres]
  simp only [pmf_norm, interpret_bind]
  peel_binds trs
  let post : (List Bool × List Bool × List Bool) × List (List Bool × BitString width) ×
      List (List Bool) → Game := fun x =>
    ((oracle (BitString width) (F.nrRecoverCommitBits (d, pk, x.1.2.1, x.1.2.2))).run x.2.1).map
      fun y =>
        F.isScalarWord d x.1.2.1 && F.isScalarWord d x.1.2.2 &&
          F.nrSigVerifyBits (d, msgWidth, x.1.1, x.1.2.1, List.ofFn y.1) &&
          !x.2.2.contains x.1.1
  have hsub := congrArg (PMF.map fun x : (List Bool × List Bool × List Bool) × NRTypedState width =>
      (x.1, nrEraseTable x.2.table, x.2.log))
    (run_nrForkHandler_eq_withSampleList F d msgWidth pk fallback prog (([], [], 0), List.ofFn trs))
  simp only [nrPresampleRel, pmf_norm, Prod.map, id_eq] at hsub
  dsimp only [proj]
  refine (PMF.bind_map (f := fun x : (List Bool × List Bool × List Bool) ×
      (List (NRTypedEntry width) × List (List Bool) × ℕ) × List (BitString width × List Bool) =>
      (x.1, nrEraseTable x.2.1.1, x.2.1.2.1)) _ post).symm.trans ?_
  rw [← hsub, PMF.bind_map]
  peel_binds p
  rcases p with ⟨⟨msg, rs⟩, st⟩
  simp only [post, nrForkFinishTyped, Function.comp_def]
  rw [nrOracle_eraseTable]
  cases hfind : st.table.find? (fun e => e.point == F.nrRecoverCommitBits (d, pk, rs.1, rs.2)) with
  | none => simp only [interpret_map, interpret_query, pmf_norm, ← PMF.bind_pure_comp]
  | some e => cases hpos : e.pos <;> simp only [hpos, interpret_pure, pmf_norm]

/-- First-stage sampling distribution (`α`, forger coins, and presampled transcripts) for the
Nyberg–Rueppel forking reduction. -/
@[expose] noncomputable def nrStageFirst (d : F.Desc) (n width qTr : ℕ)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width)) :
    PMF (ZMod (F.order d) × A.Coins × List (BitString width × List Bool)) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    A.coins.bind fun coins =>
      ((PMF.iid (nrSimSampleDist F n d width) qTr).map List.ofFn).map fun trs =>
        (α, coins, trs)

/-- Nyberg–Rueppel forking program parameterized by the secret discrete-logarithm scalar `α`. -/
@[expose] noncomputable def nrForkProgramWithKey (d : F.Desc) (msgWidth : ℕ) {width : ℕ}
    (fallback : BitString width × List Bool)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width)) :
    ZMod (F.order d) × A.Coins × List (BitString width × List Bool) →
      OracleComp (fun _ : List Bool => BitString width) (Option ℕ × NRTypedOutcome width)
  | (α, coins, trs) => F.nrForkProgram d msgWidth fallback A (α • F.generator d, coins, trs)

private noncomputable def nrStageOutcomeGame (d : F.Desc) (n width msgWidth qTr : ℕ)
    (fallback : BitString width × List Bool)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (f : (Option ℕ × NRTypedOutcome width) × ℕ → Bool) : Game :=
  (nrStageFirst F d n width qTr A).bind fun s =>
    ((interpret countingUniform (nrForkProgramWithKey F d msgWidth fallback A s)).run 0).bind
      fun run => PMF.pure (f run)

/-- Two-pass Nyberg–Rueppel discrete-logarithm extraction game for an arbitrary query-bounded
algebraic forger `A`. -/
@[expose] noncomputable def nrTwoPassExtractGame (n : ℕ) (d : F.Desc) (width msgWidth B : ℕ)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width)) :
    PMF Bool :=
  let fallback : BitString width × List Bool := (Classical.arbitrary _, [])
  let default : BitString width := Classical.arbitrary _
  let first := nrStageFirst F d n width (B + B) A
  let prog := nrForkProgramWithKey F d msgWidth fallback A
  first.bind fun s =>
    (PMF.uniformOfFintype (Fin (B + 1) → BitString width)).bind fun answers =>
      (PMF.uniformOfFintype (Fin (B + 1) → BitString width)).map fun answers' =>
        decide ((ofBits (F.nrForkOutput d ((List.ofFn answers).map List.ofFn)
          ((List.ofFn answers').map List.ofFn)
          (nrForkRunWords (OracleComp.forkingAlgorithm default (B + 1) prog s answers))
          (nrForkRunWords (OracleComp.forkingAlgorithm default (B + 1) prog s
            (Probability.Forking.splice ((OracleComp.forkingAlgorithm default (B + 1) prog
              s answers).1.getD 0) answers answers')))) : ZMod (F.order d)) = s.1)

/-! #### Invariant of `nrForkProgram` and extraction -/

private def NREntryOk (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) {width : ℕ}
    (default : BitString width) (answers : List (BitString width))
    (log queries : List (List Bool)) (entry : NRTypedEntry width) : Prop :=
  match entry.pos with
  | none => ∃ msg ∈ log, msg.length = msgWidth ∧
      (ofBits entry.rWord : ZMod (F.order d)) =
        (ofBits msg : ZMod (F.order d)) + ofBits (List.ofFn entry.challenge) ∧
      entry.point = F.nrRecoverCommitBits (d, pk, entry.rWord, entry.sWord)
  | some j => j < queries.length ∧ queries[j]? = some entry.point ∧
      entry.challenge = answers.getD j default

private def NRConsistent (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) {width : ℕ}
    (default : BitString width) (answers : List (BitString width))
    (st : NRTypedState width) (queries : List (List Bool)) : Prop :=
  st.count = queries.length ∧
  ∀ entry ∈ st.table, NREntryOk F d msgWidth pk default answers st.log queries entry

private theorem nrConsistent_step (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) {width : ℕ}
    (fallback : BitString width × List Bool) (default : BitString width)
    (answers : List (BitString width))
    (q : List Bool ⊕ List Bool) (st : NRTypedState width) (queries : List (List Bool))
    (hs : NRConsistent F d msgWidth pk default answers st queries) :
    let step := OracleComp.runWithAnswers default
      ((F.nrForkHandler d msgWidth pk fallback q).run st) (answers.drop queries.length)
    NRConsistent F d msgWidth pk default answers step.1.2 (queries ++ step.2) := by
  obtain ⟨hcount, htable⟩ := hs
  have hpres (log' q' : List (List Bool)) (hlog : ∀ m ∈ st.log, m ∈ log')
      (hq : ∀ j < queries.length, q'[j]? = queries[j]?) (hqlen : queries.length ≤ q'.length)
      (e : NRTypedEntry width) (he : e ∈ st.table) :
      NREntryOk F d msgWidth pk default answers log' q' e := by
    have hold := htable e he
    cases hp : e.pos with
    | none =>
      simp only [NREntryOk, hp] at hold ⊢
      exact ⟨hold.choose, hlog _ hold.choose_spec.1, hold.choose_spec.2⟩
    | some j =>
      simp only [NREntryOk, hp] at hold ⊢
      exact ⟨by omega, (hq j hold.1).trans hold.2.1, hold.2.2⟩
  cases q with
  | inl msg =>
    refine ⟨by by_cases hm : msg.length == msgWidth <;>
        simp [nrForkHandler, hm, StateT.run, runWithAnswers_pure, hcount],
      fun e he => ?_⟩
    by_cases hm : msg.length == msgWidth
    · simp only [nrForkHandler, hm, ite_true, StateT.run, runWithAnswers_pure, List.mem_cons] at he
      simp only [nrForkHandler, hm, ite_true, StateT.run, runWithAnswers_pure, List.append_nil]
      rcases he with rfl | he
      · exact ⟨msg, List.mem_cons_self, beq_iff_eq.mp hm,
          by simp [← ZMod.val_natCast, Nat.cast_add], rfl⟩
      · exact hpres _ _ (fun _ => List.mem_cons_of_mem _) (fun _ _ => rfl) le_rfl e he
    · simp only [nrForkHandler, hm, Bool.false_eq_true, ite_false, StateT.run,
        runWithAnswers_pure, List.append_nil] at he ⊢
      exact hpres _ _ (fun _ => List.mem_cons_of_mem _) (fun _ _ => rfl) le_rfl e he
  | inr word =>
    simp only [nrForkHandler, StateT.run]
    cases st.table.find? (fun e => e.point == word) with
    | some _ => simpa [runWithAnswers_pure] using ⟨hcount, htable⟩
    | none =>
      refine ⟨by simp [runWithAnswers_map_query, hcount], fun e he => ?_⟩
      simp only [runWithAnswers_map_query, List.mem_cons] at he ⊢
      rcases he with rfl | he
      · exact ⟨by simp [hcount], by simp [hcount], by
          simp [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD, hcount]⟩
      · exact hpres _ _ (fun _ h => h)
          (fun j hj => by simp [List.getElem?_append_left hj]) (by simp) e he

private theorem nrExtractNat_eq_of_commit_eq (d : F.Desc) (α : ZMod (F.order d))
    (r₁ s₁ r₂ s₂ : List Bool)
    (hpt : F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), r₁, s₁) =
      F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), r₂, s₂))
    (hne : (ofBits r₁ : ZMod (F.order d)) ≠ ofBits r₂) :
    (extractNat (F.order d) (ofBits r₁) (ofBits s₂) (ofBits r₂) (ofBits s₁) : ZMod (F.order d)) =
      α := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [extractNat_cast hne]
  exact Protocols.NybergRueppelSig.extractSK_eq_of_fork (F.generator_ne_zero d) α
    (sig₁ := ⟨ofBits r₁, ofBits s₁⟩) (sig₂ := ⟨ofBits r₂, ofBits s₂⟩)
    (F.encode_injective d
      (by rw [← F.nrRecoverCommitBits_encode, hpt, F.nrRecoverCommitBits_encode]))
    hne

private theorem nrValidIndex_of_pos (d : F.Desc) (msgWidth : ℕ) {width Qro : ℕ}
    (α : ZMod (F.order d)) (answers : Fin (Qro + 1) → BitString width)
    (queries : List (List Bool)) (msg : List Bool) (rs : List Bool × List Bool)
    (log : List (List Bool)) (idx : ℕ) (c : BitString width)
    (hidx : idx < queries.length) (hidxQ : idx < Qro + 1)
    (hqidx : queries[idx]? =
      some (F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), rs.1, rs.2)))
    (hc : c = answers ⟨idx, hidxQ⟩) :
    let won := F.isScalarWord d rs.1 && F.isScalarWord d rs.2 &&
      F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) && !log.contains msg
    (won = true → false = true ∨ (validIndex (Qro + 1) queries.length
        (if won = true then some idx else none)).isSome = true) ∧
    (false = true → (extractNat (F.order d) (ofBits rs.1) (ofBits []) (ofBits []) (ofBits rs.2) :
        ZMod (F.order d)) = α) ∧
    (∀ j : Fin (Qro + 1),
      validIndex (Qro + 1) queries.length (if won = true then some idx else none) = some j →
        won = true ∧ F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn (answers j)) = true ∧
        True ∧ c = answers j ∧
        queries[j.val]? =
          some (F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), rs.1, rs.2))) := by
  refine ⟨fun hwon => Or.inr (by simp only [hwon, ite_true, OracleComp.validIndex, hidxQ, hidx,
      and_self, dite_true, Option.bind_some, Option.isSome_some]),
    fun h => by simp at h, fun j hj => ?_⟩
  obtain ⟨hp, -⟩ := OracleComp.validIndex_eq_some hj
  split_ifs at hp with hwon
  have hjval : j.val = idx := (Option.some.inj hp).symm
  have hchall : c = answers j := hc.trans (congrArg answers (Fin.ext hjval.symm))
  exact ⟨hwon, hchall ▸ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hwon).1).2,
    trivial, hchall, by rwa [hjval]⟩

private theorem nrRun_case1_or_validIndex (d : F.Desc) (msgWidth : ℕ) {width Qs Qro : ℕ}
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (fallback : BitString width × List Bool) (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro)
    (α : ZMod (F.order d)) (coins : A.Coins) (trs : List (BitString width × List Bool))
    (answers : Fin (Qro + 1) → BitString width) :
    let run := OracleComp.runWithAnswers default
      (F.nrForkProgram d msgWidth fallback A (α • F.generator d, coins, trs)) (List.ofFn answers)
    (run.1.2.won = true →
      run.1.2.case1 = true ∨ (OracleComp.validIndex (Qro + 1) run.2.length run.1.1).isSome = true) ∧
    (run.1.2.case1 = true →
      (extractNat (F.order d) (ofBits run.1.2.rWord) (ofBits run.1.2.progS)
        (ofBits run.1.2.progR) (ofBits run.1.2.sWord) : ZMod (F.order d)) = α) ∧
    (∀ j : Fin (Qro + 1),
      OracleComp.validIndex (Qro + 1) run.2.length run.1.1 = some j →
        run.1.2.won = true ∧
        F.nrSigVerifyBits (d, msgWidth, run.1.2.msg, run.1.2.rWord, List.ofFn (answers j)) = true ∧
        run.1.2.case1 = false ∧
        run.1.2.challenge = answers j ∧
        run.2[j.val]? = some (F.nrRecoverCommitBits (d, F.encode d (α • F.generator d),
          run.1.2.rWord, run.1.2.sWord))) := by
  have hq : ((interpret (F.nrForkHandler d msgWidth (F.encode d (α • F.generator d)) fallback)
      (A.forge (α • F.generator d) coins)).run
        (⟨[], [], 0, trs⟩ : NRTypedState width)).IsQueryBounded
      Qro := (hA _ coins).2.run_interpret (fun q st => by
        rcases q with _ | w <;> dsimp only [nrForkHandler, StateT.run]
        · split_ifs <;> exact .pure _ _
        · cases st.table.find? (fun e => e.point == w) with
          | none => exact .liftBind _ _ 0 fun _ => .pure _ 0
          | some _ => exact .pure _ _) _
  have hcons := runWithAnswers_run_interpret_invariant default
    (F.nrForkHandler d msgWidth (F.encode d (α • F.generator d)) fallback) (List.ofFn answers)
    (NRConsistent F d msgWidth (F.encode d (α • F.generator d)) default (List.ofFn answers))
    (nrConsistent_step F d msgWidth _ fallback default _) (A.forge (α • F.generator d) coins)
    ⟨[], [], 0, trs⟩ [] ⟨rfl, fun _ h => by simp at h⟩
  simp only [runWithAnswersState, List.length_nil, List.drop_zero, List.nil_append] at hcons
  rw [nrForkProgram, OracleComp.runWithAnswers_bind]
  generalize hrun₁ : OracleComp.runWithAnswers default _ (List.ofFn answers) = run₁ at hcons ⊢
  obtain ⟨⟨⟨msg, rs⟩, st⟩, queries₁⟩ := run₁
  have hlen₁ : queries₁.length ≤ Qro := by
    simpa only [hrun₁] using hq.length_runWithAnswers_le default (List.ofFn answers)
  obtain ⟨hcount, htable⟩ := hcons
  dsimp only [OracleComp.runWithAnswersOutput] at hcount htable
  simp only [nrForkFinishTyped]
  cases hfind : st.table.find? (fun e =>
      e.point == F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), rs.1, rs.2)) with
  | none =>
    simp only [OracleComp.runWithAnswers_map_query, List.headD_eq_head?_getD, List.head?_drop,
      List.getElem?_ofFn, hcount, Nat.lt_succ_of_le hlen₁, dite_true, Option.getD_some]
    exact nrValidIndex_of_pos F d msgWidth α answers _ msg rs st.log queries₁.length _
      (by simp) (Nat.lt_succ_of_le hlen₁) (by simp) rfl
  | some entry =>
    have hent := htable entry (List.mem_of_find?_eq_some hfind)
    have hpt := List.find?_some hfind
    simp only [beq_iff_eq] at hpt
    cases hpos : entry.pos with
    | none =>
      simp only [NREntryOk, hpos] at hent
      simp only [hpos, OracleComp.runWithAnswers_pure, List.append_nil]
      refine ⟨Or.inl, fun hc1 => ?_, fun j hj => by
        obtain ⟨hp, -⟩ := OracleComp.validIndex_eq_some hj
        cases hp⟩
      simp only [hc1, ite_true]
      obtain ⟨msg₀, hmem₀, hlen₀, hr₀, hpt₀⟩ := hent
      have hwon : F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn entry.challenge) = true ∧
          msg ∉ st.log :=
        let h := (Bool.and_eq_true _ _).mp hc1
        ⟨((Bool.and_eq_true _ _).mp h.1).2, by simpa [Bool.not_eq_true'] using h.2⟩
      obtain ⟨hlen₁', hr₁⟩ := F.eq_of_nrSigVerifyBits_eq_true d msgWidth hwon.1
      have hm_lt : 2 ^ msgWidth ≤ F.order d := (Nat.pow_le_pow_right (by omega) hmw).trans hwq
      refine nrExtractNat_eq_of_commit_eq F d α rs.1 rs.2 entry.rWord entry.sWord
        (hpt.symm.trans hpt₀) fun heq => hwon.2 (ofBits_injective_of_length_eq
          (hlen₁'.trans hlen₀.symm) (by
            simpa [ZMod.val_natCast,
              Nat.mod_eq_of_lt ((hlen₁' ▸ ofBits_lt_two_pow msg).trans_le hm_lt),
              Nat.mod_eq_of_lt ((hlen₀ ▸ ofBits_lt_two_pow msg₀).trans_le hm_lt)] using
              congrArg ZMod.val (add_right_cancel
                (hr₀.symm.trans (heq.symm.trans (sub_eq_iff_eq_add.mp hr₁)))).symm) ▸ hmem₀)
    | some idx =>
      simp only [NREntryOk, hpos] at hent
      simp only [hpos, OracleComp.runWithAnswers_pure, List.append_nil]
      exact nrValidIndex_of_pos F d msgWidth α answers queries₁ msg rs st.log idx entry.challenge
        hent.1 (Nat.lt_succ_of_le (hent.1.le.trans hlen₁)) (hpt ▸ hent.2.1)
        (by simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          Nat.lt_succ_of_le (hent.1.le.trans hlen₁), dite_true, Option.getD_some] using hent.2.2)

private noncomputable def nrBadChallenge (q width msgWidth : ℕ) (c₁ c₂ : BitString width) : Bool :=
  letI := Classical.propDecidable
  decide (∃ m₁ : ℕ, m₁ < 2 ^ msgWidth ∧ ∃ m₂ : ℕ, m₂ < 2 ^ msgWidth ∧
    ((ofBits (List.ofFn c₂) : ZMod q) - ofBits (List.ofFn c₁)) = (m₁ : ZMod q) - m₂)

private theorem nrBadChallenge_prob_le {q width msgWidth : ℕ} (hq : 2 ^ width ≤ q)
    (c₁ : BitString width) :
    ((PMF.uniformOfFintype (BitString width)).map (nrBadChallenge q width msgWidth c₁) true) ≤
      ((2 * 2 ^ msgWidth : ℕ) : ℝ≥0∞) / 2 ^ width := by
  let g : BitString width → ZMod q := fun c => (ofBits (List.ofFn c) : ZMod q)
  have hginj : Function.Injective g := fun a b hab => by
    have hlt (x : BitString width) : ofBits (List.ofFn x) < q :=
      (by simpa using ofBits_lt_two_pow (List.ofFn x) :
        ofBits (List.ofFn x) < 2 ^ width).trans_le hq
    exact List.ofFn_injective (ofBits_injective_of_length_eq (by simp) (by
      simpa [g, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a), Nat.mod_eq_of_lt (hlt b)] using
        congrArg ZMod.val hab))
  have hcard :
      (Finset.univ.filter fun c₂ => nrBadChallenge q width msgWidth c₁ c₂ = true).card ≤
        2 * 2 ^ msgWidth := by
    rw [← Finset.card_image_of_injective _ hginj]
    refine (Finset.card_le_card (t := Finset.univ.image fun p : Bool × Fin (2 ^ msgWidth) =>
        g c₁ + if p.1 then (p.2.val : ZMod q) else -(p.2.val : ZMod q)) fun y hy => ?_).trans
      (Finset.card_image_le.trans (by simp))
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, nrBadChallenge,
      decide_eq_true_eq] at hy ⊢
    obtain ⟨c₂, ⟨m₁, hm₁, m₂, hm₂, heq⟩, rfl⟩ := hy
    by_cases hle : m₂ ≤ m₁
    · refine ⟨(true, ⟨m₁ - m₂, by omega⟩), ?_⟩
      simp only [ite_true, Nat.cast_sub hle, g]
      linear_combination -heq
    · refine ⟨(false, ⟨m₂ - m₁, by omega⟩), ?_⟩
      simp only [Bool.false_eq_true, ite_false, Nat.cast_sub (Nat.le_of_not_ge hle), g]
      linear_combination -heq
  rw [PMF.map_apply_eq_toOuterMeasure]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    PMF.toOuterMeasure_uniformOfFintype_le_div (A := 2 * 2 ^ msgWidth) (B := 2 ^ width)
      (by positivity)
      (by simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
        (Nat.mul_le_mul_left (2 ^ width) hcard).trans_eq (Nat.mul_comm _ _))

private theorem nrFork_mem_support_extract_or_bad (d : F.Desc) (msgWidth : ℕ) {width Qs Qro : ℕ}
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (fallback : BitString width × List Bool) (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro)
    (α : ZMod (F.order d)) (coins : A.Coins) (trs : List (BitString width × List Bool))
    (answers answers' : Fin (Qro + 1) → BitString width) (j : Fin (Qro + 1))
    (hidx₁ : (OracleComp.forkingAlgorithm default (Qro + 1)
      (nrForkProgramWithKey F d msgWidth fallback A) (α, coins, trs) answers).1 = some j)
    (hidx₂ : (OracleComp.forkingAlgorithm default (Qro + 1)
      (nrForkProgramWithKey F d msgWidth fallback A) (α, coins, trs)
      (Probability.Forking.splice j answers answers')).1 = some j) :
    let run₁ := OracleComp.runWithAnswers default
      (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs)) (List.ofFn answers)
    let run₂ := OracleComp.runWithAnswers default
      (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
      (List.ofFn (Probability.Forking.splice j answers answers'))
    nrBadChallenge (F.order d) width msgWidth run₁.1.2.challenge run₂.1.2.challenge = true ∨
      ((ofBits run₁.1.2.rWord : ZMod (F.order d)) ≠ ofBits run₂.1.2.rWord) := by
  intro run₁ run₂
  have hrun (ans) :=
    nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs ans
  obtain ⟨_, hver₁, -, hch₁, _⟩ := (hrun answers).2.2 j hidx₁
  obtain ⟨_, hver₂, -, hch₂, _⟩ := (hrun (Forking.splice j answers answers')).2.2 j hidx₂
  by_cases hr : (ofBits run₁.1.2.rWord : ZMod (F.order d)) = ofBits run₂.1.2.rWord
  · left
    obtain ⟨hl1, hm1⟩ := F.eq_of_nrSigVerifyBits_eq_true d msgWidth hver₁
    obtain ⟨hl2, hm2⟩ := F.eq_of_nrSigVerifyBits_eq_true d msgWidth hver₂
    dsimp only [run₁, run₂, nrForkProgramWithKey] at hch₁ hch₂ hr ⊢
    simp only [nrBadChallenge, decide_eq_true_eq]
    refine ⟨ofBits _, hl1 ▸ ofBits_lt_two_pow _, ofBits _, hl2 ▸ ofBits_lt_two_pow _, ?_⟩
    rw [hch₁, hch₂]; linear_combination hm1 - hm2 - hr
  · exact Or.inr hr

private theorem nrFork_mem_support_extract (d : F.Desc) (msgWidth : ℕ) {width Qs Qro : ℕ}
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (fallback : BitString width × List Bool) (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro)
    (α : ZMod (F.order d)) (coins : A.Coins) (trs : List (BitString width × List Bool))
    (answers answers' : Fin (Qro + 1) → BitString width) (j : Fin (Qro + 1))
    (hidx₁ : (OracleComp.forkingAlgorithm default (Qro + 1)
      (nrForkProgramWithKey F d msgWidth fallback A) (α, coins, trs) answers).1 = some j)
    (hidx₂ : (OracleComp.forkingAlgorithm default (Qro + 1)
      (nrForkProgramWithKey F d msgWidth fallback A) (α, coins, trs)
      (Probability.Forking.splice j answers answers')).1 = some j)
    (hr : (ofBits (OracleComp.runWithAnswers default
      (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
      (List.ofFn answers)).1.2.rWord : ZMod (F.order d)) ≠
      ofBits (OracleComp.runWithAnswers default
        (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
        (List.ofFn (Probability.Forking.splice j answers answers'))).1.2.rWord) :
    (extractNat (F.order d)
      (ofBits (OracleComp.runWithAnswers default
        (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
        (List.ofFn answers)).1.2.rWord)
      (ofBits (OracleComp.runWithAnswers default
        (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
        (List.ofFn (Probability.Forking.splice j answers answers'))).1.2.sWord)
      (ofBits (OracleComp.runWithAnswers default
        (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
        (List.ofFn (Probability.Forking.splice j answers answers'))).1.2.rWord)
      (ofBits (OracleComp.runWithAnswers default
        (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
        (List.ofFn answers)).1.2.sWord) : ZMod (F.order d)) = α := by
  set run₁ := runWithAnswers default (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
    (List.ofFn answers)
  set run₂ := runWithAnswers default (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
    (List.ofFn (Forking.splice j answers answers'))
  have hrun (ans) :=
    nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs ans
  have h1 := (hrun answers).2.2 j hidx₁
  have h2 := (hrun (Forking.splice j answers answers')).2.2 j hidx₂
  have htake : run₁.2.take (j.val + 1) = run₂.2.take (j.val + 1) := by
    refine take_runWithAnswers default _ (List.ext_getElem (by simp) fun i hi _ => ?_)
    simp only [List.length_take, List.length_ofFn] at hi
    simp only [List.getElem_take, List.getElem_ofFn, Forking.splice, Fin.lt_def]
    split_ifs with h
    · rfl
    · omega
  have hqeq : run₁.2[j.val]? = run₂.2[j.val]? := by
    simpa only [List.getElem?_take, Nat.lt_succ_self, ite_true] using congrArg (·[j.val]?) htake
  exact nrExtractNat_eq_of_commit_eq F d α _ _ _ _
    (Option.some.inj (h1.2.2.2.2.symm.trans (hqeq.trans h2.2.2.2.2))) hr

/-- Bank-splicing identity relating list take/drop on `nrForkRunWords` to `Forking.splice`. -/
theorem nrTake_append_drop_splice {q width : ℕ}
    (r : Option (Fin (q + 1)) × ((Option ℕ × NRTypedOutcome width) × List (List Bool)))
    (answers answers' : Fin (q + 1) → BitString width) :
    ((List.ofFn answers).map List.ofFn).take ((nrForkRunWords r).index - 1) ++
        ((List.ofFn answers').map List.ofFn).drop ((nrForkRunWords r).index - 1) =
      (List.ofFn (Probability.Forking.splice (r.1.getD 0) answers answers')).map List.ofFn := by
  obtain ⟨idx, ⟨_, _⟩, _⟩ := r
  rw [Probability.Forking.ofFn_splice, List.map_append, List.map_take, List.map_drop]
  cases idx <;> simp [nrForkRunWords]

private noncomputable def nrSimOnlineGame (d : F.Desc) {width : ℕ} (msgWidth : ℕ)
    (source : PMF (BitString width × List Bool))
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width)) :
    Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α => A.coins.bind fun coins =>
    ((interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
      (nrSimOnlineHandler F d msgWidth (F.encode d (α • F.generator d)) source)
      (A.forge (α • F.generator d) coins)).run ([], [])).bind fun ((msg, rs), table, log) =>
        ((oracle (BitString width) (F.nrRecoverCommitBits
          (d, F.encode d (α • F.generator d), rs.1, rs.2))).run table).map fun (c, _) =>
            F.isScalarWord d rs.1 && F.isScalarWord d rs.2 &&
              F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) && !log.contains msg

private def nrForkGood (q : ℕ) {width Q : ℕ}
    (r : Option (Fin Q × ((Option ℕ × NRTypedOutcome width) × List (List Bool)) ×
      ((Option ℕ × NRTypedOutcome width) × List (List Bool)))) : Bool :=
  r.any fun (_, a, b) => a.1.2.case1 == false &&
    decide ((ofBits a.1.2.rWord : ZMod q) ≠ ofBits b.1.2.rWord)

private theorem nrWordROMScheme_verify_post_eq (d : F.Desc) {width : ℕ} (msgWidth : ℕ)
    (u : F.Carrier d) (msg : List Bool) (rs : List Bool × List Bool)
    (table : List (List Bool × BitString width)) (log : List (List Bool)) :
    ((interpret (oracle (BitString width))
        ((F.nrWordROMScheme d width msgWidth).verify u msg rs)).run table).bind
        (fun verified =>
          PMF.pure (verified.1 && !(@List.contains (List Bool) instBEqOfDecidableEq log msg))) =
      ((oracle (BitString width) (F.nrRecoverCommitBits (d, F.encode d u, rs.1, rs.2))).run
        table).map fun c =>
        F.isScalarWord d rs.1 && F.isScalarWord d rs.2 &&
          F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c.1) && !log.contains msg := by
  simp only [nrWordROMScheme, List.contains_beq_congr instBEqOfDecidableEq List.instBEq]
  split_ifs with hsc
  · simp only [hsc, Bool.true_and, interpret_map, interpret_query, StateT.run_map, pmf_norm,
      Function.comp_def, ← PMF.bind_pure_comp]
  · simp only [Bool.eq_false_iff.mpr hsc, Bool.false_and, interpret_pure, StateT.run_pure,
      PMF.monad_pure_eq_pure, pmf_norm]
    exact (PMF.map_const _ false).symm

private theorem eufCmaGame_nrWordROMScheme_to_nrStageFirst (n : ℕ) (d : F.Desc)
    {width msgWidth Qs Qro : ℕ} (fallback : BitString width × List Bool)
    (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (F.nrWordROMScheme d width msgWidth) A) : ℝ) ≤
      Qs * (Qs + Qro) / F.order d + Qs / 2 ^ n +
        ((nrStageOutcomeGame F d n width msgWidth (Qs + Qro) fallback A
          (·.1.2.won)) true).toReal := by
  have hq : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  have hg : nrSimOnlineGame F d msgWidth (nrSimSampleDist F n d width) A =
      nrStageOutcomeGame F d n width msgWidth (Qs + Qro) fallback A (·.1.2.won) := by
    simp only [nrSimOnlineGame, nrStageOutcomeGame, nrStageFirst, pmf_norm]
    peel_binds α coins
    rw [run_nrSimOnline_eq_nrForkProgram F d msgWidth _ fallback _ _ (hA.isQueryBounded _ coins)]
    simp only [nrForkProgramWithKey, PMF.bind_map]
    peel_binds trs
    have hq := F.isQueryBounded_nrForkProgram d msgWidth fallback A hA
      (α • F.generator d, coins, List.ofFn trs)
    change (interpret (fun _ => PMF.uniformOfFintype (BitString width))
        (F.nrForkProgram d msgWidth fallback A
          (α • F.generator d, coins, List.ofFn trs))).map (·.2.won) = _
    rw [interpret_uniform_eq default _ hq, run_interpret_countingUniform_eq default _ hq 0]
    simp only [pmf_norm, ← PMF.bind_pure_comp]
  have hcomb : CloseTo (eufCmaGame (F.nrWordROMScheme d width msgWidth) A)
      (nrStageOutcomeGame F d n width msgWidth (Qs + Qro) fallback A (·.1.2.won))
      (((Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0)⁻¹ + Qs * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [← hg, ENNReal.coe_add]
    refine CloseTo.trans (ν := nrSimOnlineGame F d msgWidth (nrUniformSampleDist F d width) A) ?_ ?_
    · simp only [eufCmaGame, nrSimOnlineGame,
        show (F.nrWordROMScheme d width msgWidth).keyGen =
          (SigmaProtocol.schnorrKeyGen (F.generator d)).map fun p => (p.2, p) from rfl,
        SigmaProtocol.schnorrKeyGen, pmf_norm]
      peel_binds x
      rw [nrHandler_eq_lazyHandler F d width msgWidth x]
      peel_binds coins
      simp only [nrWordROMScheme_verify_post_eq]
      refine CloseTo.bind_left ?_ _
      rw [← nrOverwrite_eq_nrSimOnline_uniform]
      simp only [nrLazyHandler, nrOverwriteHandler, ENNReal.coe_mul, ENNReal.coe_natCast,
        ENNReal.coe_inv hq]
      ro_reprogram using [fun _ _ pt => nrCommitment_minEnt F d pt,
        (hA (x • F.generator d) coins).1.of_le fun q => by cases q <;> rfl,
        (hA (x • F.generator d) coins).2.of_le fun q => by cases q <;> rfl]
    · dsimp only [nrSimOnlineGame]
      peel_binds α coins
      exact (closeTo_run_nrSimOnline_uniform_sampled F d n width msgWidth _ _
        (hA _ coins).1 ([], [])).bind_left _
  simpa only [Game.succProbability, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
    Nat.cast_mul, Nat.cast_add, div_eq_mul_inv, one_mul, ENNReal.toReal, add_assoc, add_comm,
    add_left_comm] using Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hcomb))

private theorem nrFork_bound_with_case1 (n : ℕ) (d : F.Desc) {width msgWidth Qs Qro : ℕ}
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (fallback : BitString width × List Bool) (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro) :
    let first := nrStageFirst F d n width (Qs + Qro) A
    let prog := nrForkProgramWithKey F d msgWidth fallback A
    let frk := Probability.Forking.fork first (OracleComp.forkingAlgorithm default (Qro + 1) prog)
    ((nrStageOutcomeGame F d n width msgWidth (Qs + Qro) fallback A (·.1.2.won)) true).toReal ≤
      ((nrStageOutcomeGame F d n width msgWidth (Qs + Qro) fallback A (·.1.2.case1)) true).toReal +
        (Qro + 1) / 2 ^ width +
        √((Qro + 1) * ((frk.map (nrForkGood (F.order d)) true).toReal +
          2 * 2 ^ msgWidth / 2 ^ width)) := by
  intro first prog frk
  let G := nrStageOutcomeGame F d n width msgWidth (Qs + Qro) fallback A
  have hq (s) : (prog s).IsQueryBounded (Qro + 1) :=
    F.isQueryBounded_nrForkProgram d msgWidth fallback A hA (s.1 • F.generator d, s.2.1, s.2.2)
  have hwon_le : G (·.1.2.won) true ≤ G (·.1.2.case1) true +
      G (fun run => (validIndex (Qro + 1) run.2 run.1.1).isSome) true := by
    refine PMF.bind_apply_le_add_on_support first true fun ⟨α, coins, trs⟩ _ => ?_
    rw [run_interpret_countingUniform_eq default (prog (α, coins, trs)) (hq _) 0]
    simp only [pmf_norm, zero_add]
    refine PMF.bind_apply_le_add_on_support _ true fun answers _ => ?_
    rcases hw :
        (runWithAnswers default (prog (α, coins, trs)) (List.ofFn answers)).1.2.won with _ | _
    · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    · rcases (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs
          answers).1 hw with hc1 | hval
      · simp only [PMF.pure_apply, prog, nrForkProgramWithKey, hc1, ite_true]
        exact le_self_add
      · simp only [PMF.pure_apply, prog, nrForkProgramWithKey, hval, ite_true]
        exact le_add_self
  have hbad := (Forking.bad_reply_le first (forkingAlgorithm default (Qro + 1) prog)
    (fun out => out.1.2.challenge) (fun ⟨α, coins, trs⟩ answers j hj =>
      (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs
        answers).2.2 j hj |>.2.2.2.1)
    (nrBadChallenge (F.order d) width msgWidth)).trans
      (Finset.sup_le fun c _ => nrBadChallenge_prob_le hwq c)
  have hfrk_split : frk.map Option.isSome true ≤ frk.map (nrForkGood (F.order d)) true +
      frk.map (fun r => r.any fun (_, a, b) =>
        nrBadChallenge (F.order d) width msgWidth a.1.2.challenge b.1.2.challenge) true := by
    simp only [PMF.map_apply_eq_toOuterMeasure]
    refine (frk.toOuterMeasure_mono fun r ⟨hr, hs⟩ => ?_).trans (MeasureTheory.measure_union_le _ _)
    rcases r with _ | ⟨j, a, b⟩
    · simp at hr
    · obtain ⟨⟨α, coins, trs⟩, -, answers, answers', hagree, hne, rfl, rfl,
          hpos₁, hpos₂, _, ⟨q₁, hq₁, hq₂⟩⟩ := mem_support_fork hs
      have hsp : Forking.splice j answers answers' = answers' :=
        funext fun i => by by_cases hi : i < j <;> simp [Forking.splice, hi, hagree]
      have mkIdx {ans}
          (hp : forkNamedPosition (runWithAnswers default (prog (α, coins, trs))
            (List.ofFn ans)) = some j.val)
          (hq' : (runWithAnswers default (prog (α, coins, trs)) (List.ofFn ans)).2[j.val]? =
            some q₁) :
          (forkingAlgorithm default (Qro + 1) prog (α, coins, trs) ans).1 = some j := by
        simp only [forkingAlgorithm, validIndex, hp, Option.bind_some, j.isLt,
          (List.getElem?_eq_some_iff.mp hq').1, and_self, dite_true, Fin.eta]
      have hidx₁ := mkIdx hpos₁ hq₁
      rcases nrFork_mem_support_extract_or_bad F d msgWidth hwq hmw fallback default A hA α coins
          trs answers answers' j hidx₁ (hsp.symm ▸ mkIdx hpos₂ hq₂) with hbd | hneR
      · exact Or.inr (by simpa only [Set.mem_ofPred_eq, Option.any_some, prog, hsp] using hbd)
      · exact Or.inl (by
          have hc1 := (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA
            α coins trs answers).2.2 j hidx₁ |>.2.2.1
          simpa only [Set.mem_ofPred_eq, nrForkGood, Option.any_some, prog, nrForkProgramWithKey,
            hsp, hc1, beq_self_eq_true, Bool.true_and, decide_eq_true_eq] using hneR)
  have hfork_le := le_add_sqrt_fork first prog default hq
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hfork_le
  ennreal_to_real at hwon_le hbad hfrk_split
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      hfrk_split.trans (add_le_add le_rfl hbad))
    (Nat.cast_nonneg (Qro + 1)))
  dsimp only [G, nrStageOutcomeGame] at hwon_le ⊢
  cast_linarith

private theorem discreteLogGame_nrForkingAdversary_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width msgWidth : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ) :
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    let A := F.nrDecodedForger d
      (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)
    F.discreteLogGame (fun n => PMF.pure (description n))
      (F.nrForkingAdversary machine c e keyC keyD width msgWidth) n =
      F.nrTwoPassExtractGame n d (width n) (msgWidth n) B A := by
  intro d B A
  let fallback : BitString (width n) × List Bool := (Classical.arbitrary _, [])
  let default : BitString (width n) := Classical.arbitrary _
  dsimp only [nrTwoPassExtractGame]
  simp only [discreteLogGame, nrForkingAdversary, nrStageFirst, A, B, nrDecodedForger,
    savedCoinForger, ProbComp.eval_replicate_iid, BitString.eval_sampleList,
    eval_nrSimulatedSample_eq, BitString.uniformList, PMF.iid_map,
    Probability.PMF.iid_uniformOfFintype, pmf_norm]
  peel_binds α tape trs answers answers'
  have hev := eval_nrForkPass F machine c e keyC keyD n (msgWidth n) d (α • F.generator d)
    (List.ofFn tape) (List.ofFn trs) (by simp)
  set r₁ := OracleComp.forkingAlgorithm default (B + 1) (F.nrForkProgram d (msgWidth n) fallback A)
    (α • F.generator d, List.ofFn tape, List.ofFn trs) answers
  have hev1 := hev answers default fallback
  have hev2 := hev (Probability.Forking.splice (r₁.1.getD 0) answers answers') default fallback
  have hspl := nrTake_append_drop_splice r₁ answers answers'
  simp only [r₁, A, nrDecodedForger, savedCoinForger, BitString.uniformList, List.map_ofFn,
    Function.comp_def] at hev1 hev2 hspl ⊢
  rw [hev1, PMF.pure_bind, hspl, hev2, PMF.pure_bind]
  rfl

private theorem nrTwoPassExtractGame_case1_le
    (n : ℕ) (d : F.Desc) (width msgWidth B : ℕ)
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded B B) :
    let fallback : BitString width × List Bool := (Classical.arbitrary _, [])
    ((nrStageOutcomeGame F d n width msgWidth (B + B) fallback A (·.1.2.case1)) true).toReal ≤
      ((F.nrTwoPassExtractGame n d width msgWidth B A) true).toReal := by
  intro fallback
  let default : BitString width := Classical.arbitrary _
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  dsimp only [nrStageOutcomeGame, nrTwoPassExtractGame]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨α, tape, trs⟩ _ => ?_
  dsimp only [nrForkProgramWithKey]
  rw [run_interpret_countingUniform_eq default (F.nrForkProgram d msgWidth fallback A _)
    (F.isQueryBounded_nrForkProgram d msgWidth fallback A hA _) 0]
  simp only [pmf_norm, zero_add]
  refine PMF.bind_apply_mono_on_support _ true fun answers _ => ?_
  rcases hc1 : (OracleComp.runWithAnswers default
      (F.nrForkProgram d msgWidth fallback A (α • F.generator d, tape, trs))
      (List.ofFn answers)).1.2.case1 with _ | _
  · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  · have hex := (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α tape trs
        answers).2.1 hc1
    rw [← PMF.bind_pure_comp,
      ← PMF.bind_const (PMF.uniformOfFintype (Fin (B + 1) → BitString width)) (PMF.pure true)]
    refine PMF.bind_apply_mono_on_support _ true fun answers' _ => ?_
    dsimp only [default, fallback] at hc1 hex
    simp only [Function.comp_def, nrForkOutput, nrForkRunWords, OracleComp.forkingAlgorithm,
      nrForkProgramWithKey, hc1, ↓reduceIte, ofBits_bits, hex, decide_true, le_refl]

private theorem nrTwoPassExtractGame_fork_le
    (n : ℕ) (d : F.Desc) (width msgWidth B : ℕ)
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded B B) :
    let fallback : BitString width × List Bool := (Classical.arbitrary _, [])
    let default : BitString width := Classical.arbitrary _
    let first := nrStageFirst F d n width (B + B) A
    let prog := nrForkProgramWithKey F d msgWidth fallback A
    let frk := Probability.Forking.fork first (OracleComp.forkingAlgorithm default (B + 1) prog)
    (frk.map (nrForkGood (F.order d)) true).toReal ≤
      ((F.nrTwoPassExtractGame n d width msgWidth B A) true).toReal := by
  intro fallback default first prog frk
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [nrTwoPassExtractGame, frk, Probability.Forking.fork, pmf_norm, ← PMF.bind_pure_comp]
  refine PMF.bind_apply_mono_on_support first true fun ⟨α, tape, trs⟩ _ =>
    PMF.bind_apply_mono_on_support _ true fun answers _ =>
      PMF.bind_apply_mono_on_support _ true fun answers' _ => ?_
  dsimp only [Function.comp_def]
  rcases hgood : nrForkGood (F.order d) (Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm default (B + 1) prog) (α, tape, trs) answers answers') with _ | _
  · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  · simp only [PMF.pure_apply, ↓reduceIte]
    dsimp only [Forking.onTapes, default, fallback, prog] at hgood ⊢
    set r₁ := forkingAlgorithm (Classical.arbitrary (BitString width)) (B + 1)
      (F.nrForkProgramWithKey d msgWidth (Classical.arbitrary (BitString width), []) A)
      (α, tape, trs) answers
    cases hidx : r₁.1 with
    | none => simp [hidx, nrForkGood] at hgood
    | some j =>
      simp only [hidx] at hgood
      split_ifs at hgood with hf
      · simp only [nrForkGood, Option.any_some, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hgood
        have hex := nrFork_mem_support_extract F d msgWidth hwq hmw fallback default A hA α tape
          trs answers answers' j hidx hf.1 hgood.2
        have hne_ans : ((List.ofFn answers).map List.ofFn).getD j.val [] ≠
            ((List.ofFn answers').map List.ofFn).getD j.val [] := by
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn,
            j.isLt, dite_true, Option.map_some, Option.getD_some, ne_eq,
            List.ofFn_injective.ne_iff] using hf.2
        have hne_r : ofBits r₁.2.1.2.rWord % F.order d ≠
            ofBits (forkingAlgorithm (Classical.arbitrary (BitString width)) (B + 1)
              (F.nrForkProgramWithKey d msgWidth (Classical.arbitrary (BitString width), []) A)
              (α, tape, trs) (Forking.splice j answers answers')).2.1.2.rWord % F.order d := by
          simpa [ZMod.natCast_eq_natCast_iff'] using hgood.2
        simp only [Option.getD_some, nrForkOutput, nrForkRunWords, hidx, hf.1, hgood.1,
          Option.elim_some, Nat.add_one_ne_zero, Bool.false_eq_true, ↓reduceIte, ne_eq,
          Nat.add_one_sub_one, hne_ans, not_false_eq_true, hne_r, and_self, ofBits_bits]
        split_ifs with h
        · exact le_rfl
        · exact absurd (decide_eq_true hex).symm h
      · simp [nrForkGood] at hgood

end Law

/-! ### Security under the discrete-logarithm assumption -/

/-- Pointwise algebraic forking reduction for `nrWordROMScheme`: any query-bounded algebraic
forger `A` against `nrWordROMScheme` satisfies the `(B, width, msgWidth)` forking bound in terms
of the two-pass extraction probability `nrTwoPassExtractGame`. -/
theorem eufCmaGame_nrWordROMScheme_le_nrTwoPassExtractGame (n : ℕ) (d : F.Desc)
    (width msgWidth B : ℕ) (hwq : 2 ^ width ≤ F.order d)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded B B) :
    (Game.succProbability (eufCmaGame (F.nrWordROMScheme d width msgWidth) A) : ℝ) ≤
      (B * (B + B) * ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ) +
        B * (1 / 2 ^ n : ℝ) +
        (B + 1) * ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ) +
        √((B + 1) * ((F.nrTwoPassExtractGame n d width msgWidth B A) true).toReal +
          (B + 1) * (2 * ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ))) +
        ((F.nrTwoPassExtractGame n d width msgWidth B A) true).toReal) := by
  let ρ : ℝ := (2 : ℝ) ^ msgWidth / 2 ^ width
  rw [show ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ) = ρ by simp [ρ]]
  by_cases hmw : msgWidth ≤ width
  · have hstage := @eufCmaGame_nrWordROMScheme_to_nrStageFirst F n d width msgWidth B B
      (Classical.arbitrary _, []) (Classical.arbitrary _) A hA
    have hfrk := @nrFork_bound_with_case1 F n d width msgWidth B B hwq hmw
      (Classical.arbitrary _, []) (Classical.arbitrary _) A hA
    have hdl1 := nrTwoPassExtractGame_case1_le F n d width msgWidth B hwq hmw A hA
    have hdl2 := nrTwoPassExtractGame_fork_le F n d width msgWidth B hwq hmw A hA
    have h1w : (1 : ℝ) / 2 ^ width ≤ ρ :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
    have hq : (B * (B + B) : ℝ) / F.order d ≤ B * (B + B) * ρ :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hwq)).trans
        ((div_eq_mul_one_div _ _).le.trans (mul_le_mul_of_nonneg_left h1w (by positivity)))
    have hq2 : (B + 1 : ℝ) / 2 ^ width ≤ (B + 1) * ρ :=
      (div_eq_mul_one_div _ _).le.trans (mul_le_mul_of_nonneg_left h1w (by positivity))
    have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (add_le_add hdl2
        (le_of_eq (mul_div_assoc 2 _ _ : (2 * 2 ^ msgWidth / 2 ^ width : ℝ) = 2 * ρ)))
      (by positivity : (0 : ℝ) ≤ B + 1))
    dsimp only at hfrk hdl1 hdl2 hsqrt
    simp only [mul_add, mul_div_assoc] at hfrk hsqrt
    have hqs : (B : ℝ) / 2 ^ n = B * (1 / 2 ^ n : ℝ) := by rw [mul_one_div]
    linarith
  · have hsucc :
        (Game.succProbability (eufCmaGame (F.nrWordROMScheme d width msgWidth) A) : ℝ) ≤ 1 :=
      NNReal.coe_le_coe.mpr (Game.succProbability_le_one _)
    have hmul : (1 : ℝ) ≤ (B + 1) * ρ :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 B)
        ((one_le_div (by positivity)).mpr
          (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : width ≤ msgWidth)))
    linarith [show (0 : ℝ) ≤ B * (B + B) * ρ by positivity,
      show (0 : ℝ) ≤ B * (1 / 2 ^ n : ℝ) by positivity,
      Real.sqrt_nonneg ((B + 1) *
        ((F.nrTwoPassExtractGame n d width msgWidth B A) true).toReal + (B + 1) * (2 * ρ)),
      ENNReal.toReal_nonneg (a := (F.nrTwoPassExtractGame n d width msgWidth B A) true)]

variable {F} in
/-- **Nyberg–Rueppel signatures with message recovery are EUF-CMA secure in the random-oracle
model under the discrete-logarithm assumption** (Nyberg and Rueppel, EUROCRYPT 1993; *Designs,
Codes and Cryptography*, 1996). Fix a group family `description` with polynomially bounded
description length, together with polynomial-time computable challenge width `width` and message
width `msgWidth` satisfying `2 ^ width n ≤ F.order (description n)` and negligible redundancy
ratio `2 ^ msgWidth n / 2 ^ width n`. Under `F.DiscreteLog`, every uniform oracle-PPT word forger
wins `ROMSignature.wordEufCmaGame` with negligible probability. -/
theorem DiscreteLog.eufCma_nrNativeROMScheme (cm : CanonicalElemMembership F)
    {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width msgWidth : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hredundancy : Negligible fun n => (2 ^ msgWidth n : ℝ≥0) / 2 ^ width n) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.nrNativeROMScheme cm n (description n) (width n) (msgWidth n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨k, Control, _, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordEufCmaGame_nrNativeROMScheme cm description hdescription width msgWidth
      hprogram
  let B := savedCoinBudget c e keyC keyD
  let adv := F.discreteLogGame (fun n => PMF.pure (description n))
    (F.nrForkingAdversary machine c e keyC keyD width msgWidth)
  have hbreak := hDL _ (F.isPPTOn_nrForkingAdversary machine c e keyC keyD hwidth hmsgWidth)
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hle : ∀ n, ((ROMSignature.wordEufCmaGame (encBitString (width n))
      (F.nrNativeROMScheme cm n (description n) (width n) (msgWidth n))
      (program n)).succProbability : ℝ) ≤
      B n * (B n + B n) * ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ) + B n * (1 / 2 ^ n : ℝ) +
        (B n + 1) * ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ) +
        √((B n + 1) * (adv n).succProbability +
          (B n + 1) * (2 * ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ))) +
        (adv n).succProbability + (B n + 1) * (1 / 2 ^ n : ℝ) := fun n => by
    obtain ⟨hcall, hclose⟩ := hgame n
    have hworld := Game.coe_succProbability_le_add_of_advantage_le
      (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
    have hmain := eufCmaGame_nrWordROMScheme_le_nrTwoPassExtractGame F n (description n) (width n)
      (msgWidth n) (B n) (hwq n) (F.nrDecodedForger (description n)
        (savedCoinForger machine (encBitString (width n)) c e keyC keyD n))
      (F.callBounded_nrDecodedForger (description n) hcall)
    rw [show ((F.nrTwoPassExtractGame n (description n) (width n) (msgWidth n)
          (B n) _) true).toReal = (adv n).succProbability by
      simp only [adv, B, Game.succProbability, discreteLogGame_nrForkingAdversary_eq,
        ENNReal.toReal]] at hmain
    simp only [NNReal.coe_mul, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] at hworld
    dsimp only [B] at hmain ⊢
    linarith
  negligible [B, adv] using hle

end Cslib.Crypto.PrimeOrderGroupFamily
