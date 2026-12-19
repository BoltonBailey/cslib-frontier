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
  cases q with
  | inl msg =>
    by_cases hm : msg.length == msgWidth
    · simp only [handler, nrWordROMScheme, nrLazyHandler, RandomOracle.lazyProgramHandler, hm,
        ↓reduceIte, ↓reduceDIte, ← OracleComp.runWith_eq_run_interpret, runWith_map, runWith_query,
        oracle, memoize, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_map, Function.comp_def]
      congr 1; funext k
      rw [show @List.lookup (List Bool) (BitString width) instBEqOfDecidableEq =
          @List.lookup (List Bool) (BitString width) List.instBEq from
        funext fun a => funext fun c => List.lookup_beq_congr instBEqOfDecidableEq List.instBEq a c]
      rfl
    · simp [handler, nrWordROMScheme, nrLazyHandler, RandomOracle.lazyProgramHandler, hm,
        PMF.bind_const]
  | inr word =>
    simp only [handler, nrLazyHandler, RandomOracle.lazyProgramHandler, oracle, memoize,
      ← PMF.bind_pure_comp]
    rw [List.lookup_beq_congr instBEqOfDecidableEq List.instBEq]; rfl

private theorem nrCommitment_minEnt (d : F.Desc) (pt : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).map fun k => F.encode d (k • F.generator d)) pt ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  have hinj : Function.Injective fun k : ZMod (F.order d) => F.encode d (k • F.generator d) :=
    fun _ _ h => smul_left_injective (ZMod (F.order d)) (F.generator_ne_zero d)
      (F.encode_injective d h)
  rw [PMF.map_apply]
  by_cases hex : ∃ k : ZMod (F.order d), F.encode d (k • F.generator d) = pt
  · obtain ⟨k, rfl⟩ := hex
    rw [tsum_eq_single k (fun k' hk' => by simp [hinj.ne hk'.symm])]
    simp [ZMod.card]
  · have hzero : ∀ k : ZMod (F.order d), pt ≠ F.encode d (k • F.generator d) :=
      fun k h => hex ⟨k, h.symm⟩
    simp [hzero]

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
    · have he' : (word == e.point) = true := beq_iff_eq.mpr (beq_iff_eq.mp he).symm
      simp [nrEraseTable, List.lookup, he, he']
    · have he' : (word == e.point) = false := beq_false_of_ne (fun h => he (beq_iff_eq.mpr h.symm))
      simpa [nrEraseTable, List.lookup, he, he'] using ih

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
    ∀ q (table : List (List Bool × BitString width)) (log : List (List Bool)),
      nrOverwriteHandler F d width msgWidth x q (table, log) =
        nrSimOnlineHandler F d msgWidth (F.encode d (x • F.generator d))
          (nrUniformSampleDist F d width) q (table, log) := by
  intro q table log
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
      have hpt : F.encode d ((s + r * x) • F.generator d) =
          F.nrRecoverCommitBits (d, F.encode d (x • F.generator d),
            ((ofBits msg + ofBits (List.ofFn c)) % F.order d).bits, F.encScalar d s) := by
        rw [F.nrRecoverCommitBits_encode, ← hr]
        simp [encScalar, ofBits_bits, add_smul, mul_smul]
      rw [hsign, hr, hpt]
    · simp only [nrOverwriteHandler, RandomOracle.overwriteProgramHandler, hm, ↓reduceDIte,
        nrSimOnlineHandler, nrSimOnlineStep, Bool.false_eq_true, ↓reduceIte, PMF.bind_const,
        PMF.pure_map]
  | inr word =>
    simp only [nrOverwriteHandler, RandomOracle.overwriteProgramHandler, nrSimOnlineHandler,
      nrSimOnlineStep, PMF.bind_const, oracle, memoize, StateT.run]
    refine congrArg (PMF.map fun x : BitString width × List (List Bool × BitString width) =>
        (x.1, x.2, log)) ?_
    congr 1
    exact List.lookup_beq_congr List.instBEq instBEqOfDecidableEq word table

private theorem run_nrOverwrite_eq_nrSimOnline_uniform {α : Type}
    (d : F.Desc) (width msgWidth : ℕ) (x : ZMod (F.order d))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool)
      (BitString width)) α)
    (table : List (List Bool × BitString width)) (log : List (List Bool)) :
    (interpret (nrOverwriteHandler F d width msgWidth x) prog).run (table, log) =
      (interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
          (nrSimOnlineHandler F d msgWidth (F.encode d (x • F.generator d))
          (nrUniformSampleDist F d width)) prog).run (table, log) := by
  rw [show nrOverwriteHandler F d width msgWidth x =
      nrSimOnlineHandler F d msgWidth (F.encode d (x • F.generator d))
        (nrUniformSampleDist F d width) from
    funext fun q => funext fun ⟨t, l⟩ =>
      nrOverwrite_eq_nrSimOnline_uniform F d width msgWidth x q t l]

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
  apply hQs.closeTo_runWith
  intro q st
  cases q with
  | inl msg =>
    simpa [signingCost, nrSimOnlineHandler] using
      (closeTo_nrUniformSampleDist_nrSimSampleDist F n d width).bind_left
        (fun sample => nrSimOnlineStep F d msgWidth pk sample (Sum.inl msg) st)
  | inr word =>
    simp only [signingCost, nrSimOnlineHandler, nrSimOnlineStep, PMF.bind_const, Nat.cast_zero,
      zero_mul]
    exact CloseTo.refl _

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

private theorem nrForkHandler_pmf_eq (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) {width : ℕ}
    (fallback : BitString width × List Bool) (q : List Bool ⊕ List Bool)
    (s : (List (NRTypedEntry width) × List (List Bool) × ℕ) ×
      List (BitString width × List Bool)) :
    interpret (fun _ => PMF.uniformOfFintype (BitString width))
        ((F.nrForkHandler d msgWidth pk fallback q).run (nrPresampleRel s)) =
      ((OracleComp.withSampleList fallback (nrPresampleStep F d msgWidth pk) q).run s).map
        (Prod.map id nrPresampleRel) := by
  obtain ⟨⟨table, log, count⟩, samples⟩ := s
  cases q with
  | inl msg =>
    by_cases hm : msg.length == msgWidth <;>
      simp [nrForkHandler, nrPresampleRel, OracleComp.withSampleList, nrPresampleStep, hm,
        StateT.run, interpret_pure, Prod.map]
  | inr word =>
    simp only [nrForkHandler, nrPresampleRel, OracleComp.withSampleList, nrPresampleStep,
      StateT.run]
    cases table.find? (fun e => e.point == word) <;>
      simp [interpret_map, interpret_query, interpret_pure, PMF.map_comp, Function.comp_def,
        Prod.map, nrPresampleRel]

private theorem nrOnline_eq_nrPresample_proj (d : F.Desc) (msgWidth : ℕ) (pk : List Bool)
    {width : ℕ} (source : PMF (BitString width × List Bool)) (q : List Bool ⊕ List Bool)
    (table : List (NRTypedEntry width)) (log : List (List Bool)) (count : ℕ) :
    nrSimOnlineHandler F d msgWidth pk source q (nrEraseTable table, log) =
      (source.bind (fun sample => nrPresampleStep F d msgWidth pk sample q (table, log, count))).map
        (Prod.map id fun (t, l, _) => (nrEraseTable t, l)) := by
  cases q with
  | inl msg =>
    by_cases hm : msg.length == msgWidth <;>
      simp [nrSimOnlineHandler, nrSimOnlineStep, nrPresampleStep, hm, PMF.map_bind,
        PMF.bind_const, Prod.map, nrEraseTable]
  | inr word =>
    simp only [nrSimOnlineHandler, nrSimOnlineStep, nrPresampleStep, PMF.bind_const]
    cases hfind : table.find? (fun e => e.point == word) with
    | some e =>
      have hlook : @List.lookup (List Bool) (BitString width) instBEqOfDecidableEq word
          (nrEraseTable table) = some e.challenge := by
        rw [List.lookup_beq_congr instBEqOfDecidableEq List.instBEq, nrLookup_eraseTable, hfind]
        rfl
      rw [run_oracle_of_lookup_eq_some hlook]
      simp [Prod.map]
    | none =>
      have hlook : @List.lookup (List Bool) (BitString width) instBEqOfDecidableEq word
          (nrEraseTable table) = none := by
        rw [List.lookup_beq_congr instBEqOfDecidableEq List.instBEq, nrLookup_eraseTable, hfind]
        rfl
      rw [run_oracle_of_lookup_eq_none hlook]
      simp only [PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def, Prod.map,
        nrEraseTable]
      rfl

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
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
      Prod.map, id_eq]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interp_norm, StateT.run_bind, interpret_bind]
    dsimp only [StateT.run]
    simp only [PMF.monad_bind_eq_bind]
    have hpmf := nrForkHandler_pmf_eq F d msgWidth pk fallback q s
    dsimp only [StateT.run] at hpmf
    rw [hpmf, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    exact ih x.1 x.2

private theorem run_nrSimOnlineHandler_eq_nrPresample (d : F.Desc) (msgWidth : ℕ)
    (pk : List Bool) {width : ℕ} (source : PMF (BitString width × List Bool))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool × List Bool)
      (BitString width)) (List Bool × (List Bool × List Bool)))
    (table : List (NRTypedEntry width)) (log : List (List Bool)) (count : ℕ) :
    (interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
      (nrSimOnlineHandler F d msgWidth pk source) prog).run (nrEraseTable table, log) =
      ((interpret (m := StateT (List (NRTypedEntry width) × List (List Bool) × ℕ) PMF)
        (fun q st => source.bind fun v =>
        nrPresampleStep F d msgWidth pk v q st) prog).run (table, log, count)).map
        (Prod.map id fun (t, l, _) => (nrEraseTable t, l)) := by
  induction prog using OracleComp.induction generalizing table log count with
  | pure a =>
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
      Prod.map, id_eq]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interp_norm, StateT.run_bind, interpret_bind]
    dsimp only [StateT.run]
    simp only [PMF.monad_bind_eq_bind]
    rw [nrOnline_eq_nrPresample_proj, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    exact ih x.1 x.2.1 x.2.2.1 x.2.2.2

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
              F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) && !log.contains msg) =
      ((PMF.iid source qTotal).map List.ofFn).bind fun trs =>
        (interpret (fun _ => PMF.uniformOfFintype (BitString width))
          ((interpret (F.nrForkHandler d msgWidth pk fallback) prog).run ⟨[], [], 0, trs⟩ >>=
            F.nrForkFinishTyped d msgWidth pk)).map (fun (_, out) => out.won) := by
  have hwith : OracleComp.withSampleListWhen (fun _ : List Bool ⊕ List Bool => true) fallback
      (nrPresampleStep F d msgWidth pk) =
      OracleComp.withSampleList fallback (nrPresampleStep F d msgWidth pk) :=
    funext fun q => by simp [OracleComp.withSampleListWhen]
  have hpres := OracleComp.IsCostBounded.run_interpret_presample_when (selected := fun _ => true)
    (by simpa [Bool.toNat] using hq) source fallback (nrPresampleStep F d msgWidth pk) ([], [], 0)
  simp only [↓reduceIte, hwith] at hpres
  have hpres' : ((PMF.iid source qTotal).map List.ofFn).bind (fun trs =>
      (interpret (fun _ => PMF.uniformOfFintype (BitString width))
        ((interpret (F.nrForkHandler d msgWidth pk fallback) prog).run ⟨[], [], 0, trs⟩)).map
        fun (res, st) => (res, (nrEraseTable st.table, st.log))) =
      (interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
        (nrSimOnlineHandler F d msgWidth pk source) prog).run ([], []) := by
    rw [show ([] : List (List Bool × BitString width)) =
      nrEraseTable ([] : List (NRTypedEntry width)) from rfl]
    rw [run_nrSimOnlineHandler_eq_nrPresample F d msgWidth pk source prog [] [] 0, ← hpres]
    simp only [PMF.bind_map, PMF.map_bind, Function.comp_def]
    refine congrArg _ (funext fun trs => ?_)
    have hsub := congrArg
      (PMF.map fun x : (List Bool × List Bool × List Bool) × NRTypedState width =>
        (x.1, nrEraseTable x.2.table, x.2.log))
      (run_nrForkHandler_eq_withSampleList F d msgWidth pk fallback prog
        (([], [], 0), List.ofFn trs))
    simpa only [nrPresampleRel, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using hsub
  rw [← hpres']
  simp only [pmf_norm, interpret_bind, Function.comp_def]
  refine congrArg _ (funext fun trs => congrArg _ (funext fun p => ?_))
  rcases p with ⟨⟨msg, rs⟩, st⟩
  simp only [nrForkFinishTyped]
  have hpure : ∀ {α β : Type} (p : PMF α) (f : α → β),
      (p.bind fun x => PMF.pure (f x)) = p.map f := fun p f => PMF.bind_pure_comp f p
  cases hfind : st.table.find? (fun e => e.point == F.nrRecoverCommitBits (d, pk, rs.1, rs.2)) with
  | none =>
    have hlook : @List.lookup (List Bool) (BitString width) instBEqOfDecidableEq
        (F.nrRecoverCommitBits (d, pk, rs.1, rs.2)) (nrEraseTable st.table) = none := by
      rw [List.lookup_beq_congr instBEqOfDecidableEq List.instBEq, nrLookup_eraseTable, hfind]
      rfl
    rw [run_oracle_of_lookup_eq_none hlook]
    simp only [interpret_map, interpret_query, PMF.monad_map_eq_map, hpure, PMF.map_comp,
      Function.comp_def]
  | some e =>
    have hlook : @List.lookup (List Bool) (BitString width) instBEqOfDecidableEq
        (F.nrRecoverCommitBits (d, pk, rs.1, rs.2)) (nrEraseTable st.table) =
        some e.challenge := by
      rw [List.lookup_beq_congr instBEqOfDecidableEq List.instBEq, nrLookup_eraseTable, hfind]
      rfl
    rw [run_oracle_of_lookup_eq_some hlook]
    cases hpos : e.pos <;> simp only [hpos, interpret_pure, PMF.monad_pure_eq_pure, PMF.pure_map]

private theorem fst_map_interpret_countingUniform {Q H α : Type} [Fintype H] [Nonempty H]
    (default : H) (p : OracleComp (fun _ : Q => H) α) {q : ℕ} (hq : p.IsQueryBounded q) :
    ((interpret countingUniform p).run 0).map Prod.fst =
      interpret (fun _ => PMF.uniformOfFintype H) p := by
  rw [run_interpret_countingUniform_eq default p hq 0, interpret_uniform_eq default p hq,
    PMF.map_comp]
  rfl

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

private def NRConsistent (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) {width : ℕ}
    (default : BitString width) (answers : List (BitString width))
    (st : NRTypedState width) (queries : List (List Bool)) : Prop :=
  st.count = queries.length ∧
  ∀ entry ∈ st.table,
    match entry.pos with
    | none => ∃ msg ∈ st.log, msg.length = msgWidth ∧
        (ofBits entry.rWord : ZMod (F.order d)) =
          (ofBits msg : ZMod (F.order d)) + ofBits (List.ofFn entry.challenge) ∧
        entry.point = F.nrRecoverCommitBits (d, pk, entry.rWord, entry.sWord)
    | some j => j < queries.length ∧ queries[j]? = some entry.point ∧
        entry.challenge = answers.getD j default

private theorem nrConsistent_step (d : F.Desc) (msgWidth : ℕ) (pk : List Bool) {width : ℕ}
    (fallback : BitString width × List Bool) (default : BitString width)
    (answers : List (BitString width))
    (q : List Bool ⊕ List Bool) (st : NRTypedState width) (queries : List (List Bool))
    (hs : NRConsistent F d msgWidth pk default answers st queries) :
    let step := OracleComp.runWithAnswers default
      ((F.nrForkHandler d msgWidth pk fallback q).run st) (answers.drop queries.length)
    NRConsistent F d msgWidth pk default answers step.1.2 (queries ++ step.2) := by
  obtain ⟨hcount, htable⟩ := hs
  cases q with
  | inl msg =>
    by_cases hm : msg.length == msgWidth
    · refine ⟨by simp [nrForkHandler, hm, StateT.run, runWithAnswers_pure, hcount], fun e he => ?_⟩
      simp only [nrForkHandler, hm, ite_true, StateT.run, runWithAnswers_pure, List.mem_cons] at he
      rcases he with rfl | he
      · refine ⟨msg, by simp [nrForkHandler, hm, StateT.run, runWithAnswers_pure],
          beq_iff_eq.mp hm, ?_, rfl⟩
        simp [← ZMod.val_natCast, Nat.cast_add]
      · simp only [nrForkHandler, hm, ite_true, StateT.run, runWithAnswers_pure]
        have hold := htable e he
        cases hp : e.pos with
        | none =>
          rw [hp] at hold
          obtain ⟨m₀, hm₀, hrest⟩ := hold
          exact ⟨m₀, List.mem_cons_of_mem _ hm₀, hrest⟩
        | some j =>
          rw [hp] at hold
          simpa [List.append_nil] using hold
    · refine ⟨by simp [nrForkHandler, hm, StateT.run, runWithAnswers_pure, hcount], fun e he => ?_⟩
      simp only [nrForkHandler, hm, Bool.false_eq_true, ite_false, StateT.run,
        runWithAnswers_pure] at he ⊢
      have hold := htable e he
      cases hp : e.pos with
      | none =>
        rw [hp] at hold
        obtain ⟨m₀, hm₀, hrest⟩ := hold
        exact ⟨m₀, List.mem_cons_of_mem _ hm₀, hrest⟩
      | some j =>
        rw [hp] at hold
        simpa [List.append_nil] using hold
  | inr word =>
    simp only [nrForkHandler, StateT.run]
    cases hfind : st.table.find? (fun e => e.point == word) with
    | some e =>
      dsimp only
      simpa [runWithAnswers_pure] using ⟨hcount, htable⟩
    | none =>
      dsimp only
      refine ⟨?_, fun e he => ?_⟩
      · simp [runWithAnswers_map_query, hcount]
      · simp only [runWithAnswers_map_query, List.mem_cons] at he
        rcases he with rfl | he
        · refine ⟨by simp [runWithAnswers_map_query, hcount], ?_, ?_⟩
          · simp [runWithAnswers_map_query, hcount]
          · simp [List.headD_eq_head?_getD, List.head?_drop,
              List.getD_eq_getElem?_getD, hcount]
        · obtain hold := htable e he
          cases hpos : e.pos with
          | none =>
            rw [hpos] at hold
            simpa [hpos, runWithAnswers_map_query] using hold
          | some j =>
            rw [hpos] at hold
            obtain ⟨hj, hq, hc⟩ := hold
            refine ⟨by simp [runWithAnswers_map_query]; omega, ?_, hc⟩
            simp [runWithAnswers_map_query, List.getElem?_append_left hj, hq]

private theorem nrConsistent_runWithAnswers (d : F.Desc) (msgWidth : ℕ) {width : ℕ}
    (fallback : BitString width × List Bool) (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (α : ZMod (F.order d)) (coins : A.Coins) (trs : List (BitString width × List Bool))
    (answers : List (BitString width)) :
    let run₁ := OracleComp.runWithAnswers default
      ((interpret (F.nrForkHandler d msgWidth (F.encode d (α • F.generator d)) fallback)
        (A.forge (α • F.generator d) coins)).run ⟨[], [], 0, trs⟩) answers
    NRConsistent F d msgWidth (F.encode d (α • F.generator d)) default answers run₁.1.2 run₁.2 := by
  simpa using OracleComp.runWithAnswers_run_interpret_invariant default
    (F.nrForkHandler d msgWidth (F.encode d (α • F.generator d)) fallback) answers
    (NRConsistent F d msgWidth (F.encode d (α • F.generator d)) default answers)
    (fun q st queries h => nrConsistent_step F d msgWidth (F.encode d (α • F.generator d))
      fallback default answers q st queries h)
    (A.forge (α • F.generator d) coins) ⟨[], [], 0, trs⟩ []
    ⟨rfl, fun _ h => by simp at h⟩

private theorem nrExtractNat_eq_of_commit_eq (d : F.Desc) (α : ZMod (F.order d))
    (r₁ s₁ r₂ s₂ : List Bool)
    (hpt : F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), r₁, s₁) =
      F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), r₂, s₂))
    (hne : (ofBits r₁ : ZMod (F.order d)) ≠ ofBits r₂) :
    (extractNat (F.order d) (ofBits r₁) (ofBits s₂) (ofBits r₂) (ofBits s₁) : ZMod (F.order d)) =
      α := by
  have hcomm : (ofBits s₁ : ZMod (F.order d)) • F.generator d +
        (ofBits r₁ : ZMod (F.order d)) • (α • F.generator d) =
      (ofBits s₂ : ZMod (F.order d)) • F.generator d +
        (ofBits r₂ : ZMod (F.order d)) • (α • F.generator d) := by
    apply F.encode_injective d
    rw [← F.nrRecoverCommitBits_encode, hpt, F.nrRecoverCommitBits_encode]
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [extractNat_cast hne]
  exact Protocols.NybergRueppelSig.extractSK_eq_of_fork (F.generator_ne_zero d) α
    (sig₁ := ⟨ofBits r₁, ofBits s₁⟩) (sig₂ := ⟨ofBits r₂, ofBits s₂⟩) hcomm hne

private theorem nrRun_case1_or_validIndex_pos_none (d : F.Desc) (msgWidth : ℕ) {width : ℕ}
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (α : ZMod (F.order d)) (msg : List Bool) (rs : List Bool × List Bool)
    (st : NRTypedState width) (entry : NRTypedEntry width)
    (hpt : entry.point = F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), rs.1, rs.2))
    (hm₀ : ∃ msg₀ ∈ st.log, msg₀.length = msgWidth ∧
      (ofBits entry.rWord : ZMod (F.order d)) =
        (ofBits msg₀ : ZMod (F.order d)) + ofBits (List.ofFn entry.challenge) ∧
      entry.point = F.nrRecoverCommitBits (d, F.encode d (α • F.generator d),
        entry.rWord, entry.sWord))
    (hc1 : (F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn entry.challenge) &&
      !st.log.contains msg) = true) :
    (extractNat (F.order d) (ofBits rs.1) (ofBits entry.sWord)
      (ofBits entry.rWord) (ofBits rs.2) : ZMod (F.order d)) = α := by
  obtain ⟨msg₀, hmem₀, hlen₀, hr₀, hpt₀⟩ := hm₀
  have hwon : F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn entry.challenge) = true ∧
      msg ∉ st.log := by simpa [Bool.and_eq_true, Bool.not_eq_true'] using hc1
  obtain ⟨hlen₁, hr₁⟩ := F.eq_of_nrSigVerifyBits_eq_true d msgWidth hwon.1
  have hm_lt : 2 ^ msgWidth ≤ F.order d := (Nat.pow_le_pow_right (by omega) hmw).trans hwq
  have hne : (ofBits rs.1 : ZMod (F.order d)) ≠ ofBits entry.rWord := by
    intro heq
    have hmsgZ : (ofBits msg : ZMod (F.order d)) = ofBits msg₀ :=
      (add_right_cancel (hr₀.symm.trans (heq.symm.trans (sub_eq_iff_eq_add.mp hr₁)))).symm
    have h1 : ofBits msg < F.order d := (hlen₁ ▸ ofBits_lt_two_pow msg).trans_le hm_lt
    have h2 : ofBits msg₀ < F.order d := (hlen₀ ▸ ofBits_lt_two_pow msg₀).trans_le hm_lt
    have hval : ofBits msg = ofBits msg₀ := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using
        congrArg ZMod.val hmsgZ
    have hmeq : msg = msg₀ := by
      rw [← Cslib.BitString.lowBits_lsbValue msg, ← ofBits_eq_lsbValue, hval,
        hlen₁, ← hlen₀, ofBits_eq_lsbValue, Cslib.BitString.lowBits_lsbValue msg₀]
    exact hwon.2 (hmeq ▸ hmem₀)
  exact nrExtractNat_eq_of_commit_eq F d α rs.1 rs.2 entry.rWord entry.sWord
    (hpt.symm.trans hpt₀) hne

private theorem isQueryBounded_nrForkHandler_run (d : F.Desc) (msgWidth : ℕ) {width Qs Qro : ℕ}
    (fallback : BitString width × List Bool)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro) (pk : F.Carrier d) (coins : A.Coins)
    (trs : List (BitString width × List Bool)) :
    ((interpret (F.nrForkHandler d msgWidth (F.encode d pk) fallback) (A.forge pk coins)).run
      (⟨[], [], 0, trs⟩ : NRTypedState width)).IsQueryBounded Qro := by
  refine (hA pk coins).2.run_interpret (fun q st => ?_) (⟨[], [], 0, trs⟩ : NRTypedState width)
  cases q with
  | inl _ => dsimp only [nrForkHandler, StateT.run]; split_ifs <;> exact .pure _ _
  | inr word =>
    dsimp only [nrForkHandler, StateT.run]
    cases st.table.find? (fun e => e.point == word) <;>
      [exact .liftBind _ _ 0 fun _ => .pure _ 0; exact .pure _ _]

private theorem nrRun_case1_or_validIndex_none (d : F.Desc) (msgWidth : ℕ) {width Qro : ℕ}
    (default : BitString width) (pk : F.Carrier d)
    (answers : Fin (Qro + 1) → BitString width) (queries₁ : List (List Bool))
    (msg : List Bool) (rs : List Bool × List Bool) (st : NRTypedState width)
    (hcount : st.count = queries₁.length) (hlen₁ : queries₁.length ≤ Qro) :
    let run := OracleComp.runWithAnswers default
      ((fun c => (if F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) &&
          !st.log.contains msg then some st.count else none,
        (⟨F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) && !st.log.contains msg,
          msg, rs.1, rs.2, c, false, [], []⟩ : NRTypedOutcome width))) <$>
        OracleComp.query (F.nrRecoverCommitBits (d, F.encode d pk, rs.1, rs.2)))
      ((List.ofFn answers).drop queries₁.length)
    (run.1.2.won = true →
      run.1.2.case1 = true ∨
        (OracleComp.validIndex (Qro + 1) (queries₁ ++ run.2).length run.1.1).isSome = true) ∧
    (∀ j : Fin (Qro + 1),
      OracleComp.validIndex (Qro + 1) (queries₁ ++ run.2).length run.1.1 = some j →
        run.1.2.won = true ∧
        F.nrSigVerifyBits (d, msgWidth, run.1.2.msg, run.1.2.rWord,
          List.ofFn (answers j)) = true ∧
        run.1.2.case1 = false ∧ run.1.2.challenge = answers j ∧
        (queries₁ ++ run.2)[j.val]? = some (F.nrRecoverCommitBits (d, F.encode d pk,
          run.1.2.rWord, run.1.2.sWord))) := by
  simp only [OracleComp.runWithAnswers_map_query, List.length_append, List.length_singleton,
    List.headD_eq_head?_getD, List.head?_drop, List.getElem?_ofFn, hcount,
    Nat.lt_succ_of_le hlen₁, dite_true, Option.getD_some]
  refine ⟨fun hwon => Or.inr ?_, fun j hj => ?_⟩
  · have hwon' : F.nrSigVerifyBits (d, msgWidth, msg, rs.1,
        List.ofFn (answers ⟨queries₁.length, Nat.lt_succ_of_le hlen₁⟩)) = true ∧
        msg ∉ st.log := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hwon
    simp [hwon', OracleComp.validIndex, hlen₁]
  · obtain ⟨hpos, -⟩ := OracleComp.validIndex_eq_some hj
    split_ifs at hpos with hwon
    have hjval : j.val = queries₁.length := (Option.some.inj hpos).symm
    have hwonj := hwon
    rw [show (⟨queries₁.length, Nat.lt_succ_of_le hlen₁⟩ : Fin (Qro + 1)) = j from
      Fin.ext hjval.symm] at hwonj
    exact ⟨hwon, ((Bool.and_eq_true _ _).mp hwonj).1, trivial,
      congrArg answers (Fin.ext hjval.symm), by simp [hjval]⟩

private theorem nrRun_case1_or_validIndex_some_idx (d : F.Desc) (msgWidth : ℕ) {width Qro : ℕ}
    (default : BitString width) (pk : F.Carrier d)
    (answers : Fin (Qro + 1) → BitString width) (queries₁ : List (List Bool))
    (msg : List Bool) (rs : List Bool × List Bool) (st : NRTypedState width)
    (entry : NRTypedEntry width) (idx : ℕ) (hidx : idx < queries₁.length)
    (hqidx : queries₁[idx]? = some entry.point)
    (hchidx : entry.challenge = (List.ofFn answers).getD idx default)
    (hpt : entry.point = F.nrRecoverCommitBits (d, F.encode d pk, rs.1, rs.2))
    (hlen₁ : queries₁.length ≤ Qro) :
    let won := F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn entry.challenge) &&
      !st.log.contains msg
    let out : Option ℕ × NRTypedOutcome width :=
      (if won then some idx else none,
        ⟨won, msg, rs.1, rs.2, entry.challenge, false, [], []⟩)
    (out.2.won = true →
      out.2.case1 = true ∨
        (OracleComp.validIndex (Qro + 1) queries₁.length out.1).isSome = true) ∧
    (∀ j : Fin (Qro + 1),
      OracleComp.validIndex (Qro + 1) queries₁.length out.1 = some j →
        out.2.won = true ∧
        F.nrSigVerifyBits (d, msgWidth, out.2.msg, out.2.rWord,
          List.ofFn (answers j)) = true ∧
        out.2.case1 = false ∧ out.2.challenge = answers j ∧
        queries₁[j.val]? = some (F.nrRecoverCommitBits (d, F.encode d pk,
          out.2.rWord, out.2.sWord))) := by
  refine ⟨fun hwon => Or.inr ?_, fun j hj => ?_⟩
  · have hwon' : F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn entry.challenge) = true ∧
        msg ∉ st.log := by
      simpa [Bool.and_eq_true, Bool.not_eq_true'] using hwon
    simp [hwon', OracleComp.validIndex, hidx.le.trans hlen₁, hidx]
  · obtain ⟨hp, -⟩ := OracleComp.validIndex_eq_some hj
    split_ifs at hp with hwon
    have hjval : j.val = idx := (Option.some.inj hp).symm
    have hchall : entry.challenge = answers j := by
      rw [hchidx, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [Nat.lt_succ_of_le (hidx.le.trans hlen₁), dite_true, Option.getD_some]
      exact congrArg answers (Fin.ext hjval.symm)
    exact ⟨hwon, hchall ▸ ((Bool.and_eq_true _ _).mp hwon).1, rfl, hchall,
      by rw [hjval, hqidx, hpt]⟩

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
  have hq := isQueryBounded_nrForkHandler_run F d msgWidth fallback A hA
    (α • F.generator d) coins trs
  have hcons := nrConsistent_runWithAnswers F d msgWidth fallback default A α coins trs
    (List.ofFn answers)
  dsimp only [nrForkProgram]; rw [OracleComp.runWithAnswers_bind]
  generalize hrun₁ : OracleComp.runWithAnswers default
    ((interpret (F.nrForkHandler d msgWidth (F.encode d (α • F.generator d)) fallback)
      (A.forge (α • F.generator d) coins)).run ⟨[], [], 0, trs⟩) (List.ofFn answers) = run₁
    at hcons ⊢
  obtain ⟨⟨⟨msg, rs⟩, st⟩, queries₁⟩ := run₁
  have hlen₁ : queries₁.length ≤ Qro := by
    have h := hq.length_runWithAnswers_le default (List.ofFn answers)
    rw [hrun₁] at h; exact h
  obtain ⟨hcount, htable⟩ := hcons
  dsimp only at hcount htable
  simp only [nrForkFinishTyped]
  cases hfind : st.table.find? (fun e =>
      e.point == F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), rs.1, rs.2)) with
  | none =>
    have h := nrRun_case1_or_validIndex_none F d msgWidth default (α • F.generator d) answers
      queries₁ msg rs st hcount hlen₁
    exact ⟨h.1, fun hc1 => by simp [OracleComp.runWithAnswers_map_query] at hc1, h.2⟩
  | some entry =>
    have hent := htable entry (List.mem_of_find?_eq_some hfind)
    have hpt : entry.point =
        F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), rs.1, rs.2) :=
      beq_iff_eq.mp (List.find?_some (p := fun e : NRTypedEntry width =>
        e.point == F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), rs.1, rs.2)) hfind)
    cases hpos : entry.pos with
    | none =>
      rw [hpos] at hent
      simp only [hpos, OracleComp.runWithAnswers_pure, List.append_nil]
      refine ⟨fun hwon => Or.inl hwon, fun hc1 => ?_, fun j hj => by
        obtain ⟨hp, -⟩ := OracleComp.validIndex_eq_some hj; cases hp⟩
      simp only [hc1, ite_true]
      exact nrRun_case1_or_validIndex_pos_none F d msgWidth hwq hmw α msg rs st entry hpt hent hc1
    | some idx =>
      rw [hpos] at hent
      simp only [hpos, OracleComp.runWithAnswers_pure, List.append_nil]
      obtain ⟨hidx, hqidx, hchidx⟩ := hent
      have h := nrRun_case1_or_validIndex_some_idx F d msgWidth default (α • F.generator d) answers
        queries₁ msg rs st entry idx hidx hqidx hchidx hpt hlen₁
      exact ⟨h.1, fun hc1 => by simp at hc1, by simpa using h.2⟩

private noncomputable def nrBadChallenge (q width msgWidth : ℕ) (c₁ c₂ : BitString width) : Bool :=
  letI := Classical.propDecidable
  decide (∃ m₁ : ℕ, m₁ < 2 ^ msgWidth ∧ ∃ m₂ : ℕ, m₂ < 2 ^ msgWidth ∧
    ((ofBits (List.ofFn c₂) : ZMod q) - ofBits (List.ofFn c₁)) = (m₁ : ZMod q) - m₂)

private theorem nrBadChallenge_card_le {q width msgWidth : ℕ} (hq : 2 ^ width ≤ q)
    (c₁ : BitString width) :
    (Finset.univ.filter fun c₂ => nrBadChallenge q width msgWidth c₁ c₂).card ≤
      2 * 2 ^ msgWidth := by
  have hqPos : 0 < q := lt_of_lt_of_le (by positivity) hq
  let g : BitString width → ZMod q := fun c => (ofBits (List.ofFn c) : ZMod q)
  have hginj : Function.Injective g := by
    intro a b hab
    have hlt : ∀ x : BitString width, ofBits (List.ofFn x) < q := fun x =>
      calc ofBits (List.ofFn x) < 2 ^ (List.ofFn x).length := ofBits_lt_two_pow _
        _ = 2 ^ width := by simp
        _ ≤ q := hq
    have hnat : ofBits (List.ofFn a) = ofBits (List.ofFn b) := by
      simpa [g, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt a), Nat.mod_eq_of_lt (hlt b)] using
        congrArg ZMod.val hab
    have hl : ∀ x : BitString width, Cslib.BitString.lowBits width (ofBits (List.ofFn x)) =
        List.ofFn x := fun x => by
      rw [ofBits_eq_lsbValue]; simpa using Cslib.BitString.lowBits_lsbValue (List.ofFn x)
    exact List.ofFn_injective (by rw [← hl a, hnat, hl b])
  let f : Bool × Fin (2 ^ msgWidth) → ZMod q := fun (b, δ) =>
    g c₁ + if b then (δ.val : ZMod q) else -(δ.val : ZMod q)
  have hsub : (Finset.univ.filter fun c₂ => nrBadChallenge q width msgWidth c₁ c₂).image g ⊆
      Finset.univ.image f := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨c₂, hbad, rfl⟩ := hy
    simp only [nrBadChallenge, decide_eq_true_eq] at hbad
    obtain ⟨m₁, hm₁, m₂, hm₂, heq⟩ := hbad
    by_cases hle : m₂ ≤ m₁
    · refine ⟨(true, ⟨m₁ - m₂, by omega⟩), ?_⟩
      have hcast : ((m₁ - m₂ : ℕ) : ZMod q) = (m₁ : ZMod q) - m₂ := by rw [Nat.cast_sub hle]
      simp only [f, ite_true, hcast, ← heq, g]; ring
    · refine ⟨(false, ⟨m₂ - m₁, by omega⟩), ?_⟩
      have hcast : -((m₂ - m₁ : ℕ) : ZMod q) = (m₁ : ZMod q) - m₂ := by
        rw [Nat.cast_sub (Nat.le_of_not_ge hle)]; ring
      simp only [f, Bool.false_eq_true, ite_false, hcast, ← heq, g]; ring
  calc (Finset.univ.filter fun c₂ => nrBadChallenge q width msgWidth c₁ c₂).card
      = ((Finset.univ.filter fun c₂ => nrBadChallenge q width msgWidth c₁ c₂).image g).card :=
          (Finset.card_image_of_injective _ hginj).symm
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Bool × Fin (2 ^ msgWidth))).card := Finset.card_image_le
    _ = 2 * 2 ^ msgWidth := by simp

private theorem nrBadChallenge_prob_le {q width msgWidth : ℕ} (hq : 2 ^ width ≤ q)
    (c₁ : BitString width) :
    ((PMF.uniformOfFintype (BitString width)).map (nrBadChallenge q width msgWidth c₁) true) ≤
      ((2 * 2 ^ msgWidth : ℕ) : ℝ≥0∞) / 2 ^ width := by
  have hcard := nrBadChallenge_card_le (msgWidth := msgWidth) hq c₁
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ.filter fun c₂ =>
      nrBadChallenge q width msgWidth c₁ c₂) (fun c₂ hc₂ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₂
        simp [hc₂])]
  have hle : (∑ _c₂ ∈ Finset.univ.filter (fun c₂ => nrBadChallenge q width msgWidth c₁ c₂ = true),
      ((2 ^ width : ℕ) : ℝ≥0∞)⁻¹) ≤ ((2 * 2 ^ msgWidth : ℕ) : ℝ≥0∞) / 2 ^ width := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.univ.filter fun c₂ => nrBadChallenge q width msgWidth c₁ c₂ = true).card :
          ℝ≥0∞) * ((2 ^ width : ℕ) : ℝ≥0∞)⁻¹
        ≤ ((2 * 2 ^ msgWidth : ℕ) : ℝ≥0∞) * ((2 ^ width : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
      _ = ((2 * 2 ^ msgWidth : ℕ) : ℝ≥0∞) / 2 ^ width := by simp [div_eq_mul_inv]
  refine le_trans (Finset.sum_le_sum fun b hb => ?_) hle
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  split_ifs with heq
  · simp
  · exact False.elim (heq hb.symm)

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
      (Probability.Forking.splice j answers answers')).1 = some j)
    (_hne : answers j ≠ answers' j) :
    let run₁ := OracleComp.runWithAnswers default
      (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs)) (List.ofFn answers)
    let run₂ := OracleComp.runWithAnswers default
      (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
      (List.ofFn (Probability.Forking.splice j answers answers'))
    nrBadChallenge (F.order d) width msgWidth run₁.1.2.challenge run₂.1.2.challenge = true ∨
      ((ofBits run₁.1.2.rWord : ZMod (F.order d)) ≠ ofBits run₂.1.2.rWord) := by
  have h1 := (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs
    answers).2.2 j hidx₁
  have h2 := (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs
    (Probability.Forking.splice j answers answers')).2.2 j hidx₂
  obtain ⟨_, hver₁, -, hch₁, _⟩ := h1
  obtain ⟨_, hver₂, -, hch₂, _⟩ := h2
  have hsp : Probability.Forking.splice j answers answers' j = answers' j := by
    simp [Probability.Forking.splice]
  rw [hsp] at hch₂
  by_cases hr : (ofBits (OracleComp.runWithAnswers default
      (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
      (List.ofFn answers)).1.2.rWord : ZMod (F.order d)) =
      ofBits (OracleComp.runWithAnswers default
        (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
        (List.ofFn (Probability.Forking.splice j answers answers'))).1.2.rWord
  · left
    obtain ⟨hl1, hm1⟩ := F.eq_of_nrSigVerifyBits_eq_true d msgWidth hver₁
    obtain ⟨hl2, hm2⟩ := F.eq_of_nrSigVerifyBits_eq_true d msgWidth hver₂
    dsimp only [nrForkProgramWithKey] at hch₁ hch₂ hr ⊢
    simp only [nrBadChallenge, decide_eq_true_eq]
    refine ⟨ofBits _, hl1 ▸ ofBits_lt_two_pow _, ofBits _, hl2 ▸ ofBits_lt_two_pow _, ?_⟩
    rw [hsp] at hm2
    rw [hch₁, hch₂]
    linear_combination hm1 - hm2 - hr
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
  set run₁ := OracleComp.runWithAnswers default
    (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs)) (List.ofFn answers)
  set run₂ := OracleComp.runWithAnswers default
    (nrForkProgramWithKey F d msgWidth fallback A (α, coins, trs))
    (List.ofFn (Probability.Forking.splice j answers answers'))
  have h1 := (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs
    answers).2.2 j hidx₁
  have h2 := (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs
    (Probability.Forking.splice j answers answers')).2.2 j hidx₂
  have htake : run₁.2.take (j.val + 1) = run₂.2.take (j.val + 1) := by
    refine OracleComp.take_runWithAnswers default _ (List.ext_getElem (by simp) fun i hi _ => ?_)
    simp only [List.length_take, List.length_ofFn] at hi
    simp only [List.getElem_take, List.getElem_ofFn, Probability.Forking.splice]
    simp [Fin.mk_lt_of_lt_val (by omega : i < j.val)]
  have hpt : F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), run₁.1.2.rWord,
        run₁.1.2.sWord) =
      F.nrRecoverCommitBits (d, F.encode d (α • F.generator d), run₂.1.2.rWord,
        run₂.1.2.sWord) := by
    have hqeq : run₁.2[j.val]? = run₂.2[j.val]? := by
      simpa only [List.getElem?_take, Nat.lt_succ_self, ite_true] using congrArg (·[j.val]?) htake
    exact Option.some.inj (h1.2.2.2.2.symm.trans (hqeq.trans h2.2.2.2.2))
  exact nrExtractNat_eq_of_commit_eq F d α run₁.1.2.rWord run₁.1.2.sWord run₂.1.2.rWord
    run₂.1.2.sWord hpt hr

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

private theorem nrWordROMScheme_to_nrSimOnline_uniform (d : F.Desc) {width msgWidth Qs Qro : ℕ}
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro) :
    CloseTo (eufCmaGame (F.nrWordROMScheme d width msgWidth) A)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α => A.coins.bind fun coins =>
        ((interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
          (nrSimOnlineHandler F d msgWidth (F.encode d (α • F.generator d))
          (nrUniformSampleDist F d width)) (A.forge (α • F.generator d) coins)).run ([], [])).bind
          fun ((msg, rs), table, log) =>
            ((oracle (BitString width) (F.nrRecoverCommitBits
              (d, F.encode d (α • F.generator d), rs.1, rs.2))).run table).map fun (c, _) =>
                F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) && !log.contains msg)
      ((Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0)⁻¹) := by
  have hq : (F.order d : ℝ≥0) ≠ 0 := by exact_mod_cast (F.prime_order d).ne_zero
  unfold eufCmaGame
  dsimp only
  rw [show (F.nrWordROMScheme d width msgWidth).keyGen =
      (SigmaProtocol.schnorrKeyGen (F.generator d)).map fun p => (p.2, p) from rfl]
  simp only [SigmaProtocol.schnorrKeyGen, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map, PMF.map_comp, Function.comp_def]
  peel_binds x
  rw [show handler (F.nrWordROMScheme d width msgWidth) (x, x • F.generator d) =
      nrLazyHandler F d width msgWidth x from nrHandler_eq_lazyHandler F d width msgWidth x]
  peel_binds coins
  have hcl' : CloseTo ((interpret (nrLazyHandler F d width msgWidth x)
      (A.forge (x • F.generator d) coins)).run ([], []))
      ((interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
        (nrSimOnlineHandler F d msgWidth (F.encode d (x • F.generator d))
          (nrUniformSampleDist F d width))
        (A.forge (x • F.generator d) coins)).run ([], []))
      (((Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← run_nrOverwrite_eq_nrSimOnline_uniform]
    simp only [nrLazyHandler, nrOverwriteHandler, ENNReal.coe_mul, ENNReal.coe_natCast,
      ENNReal.coe_inv hq]
    ro_reprogram using [fun _ _ pt => nrCommitment_minEnt F d pt,
      (hA (x • F.generator d) coins).1.of_le fun q => by cases q <;> rfl,
      (hA (x • F.generator d) coins).2.of_le fun q => by cases q <;> rfl]
  have hcl'' := hcl'.bind_left fun forged =>
    ((interpret (oracle (BitString width)) ((F.nrWordROMScheme d width msgWidth).verify
      (x • F.generator d) forged.1.1 forged.1.2)).run forged.2.1).map fun ver =>
        ver.1 && !forged.2.2.contains forged.1.1
  have hpure : ∀ {α β : Type} (p : PMF α) (f : α → β),
      (p.bind fun x => PMF.pure (f x)) = p.map f := fun p f => PMF.bind_pure_comp f p
  simpa only [nrWordROMScheme, interpret_map, interpret_query, StateT.run_map,
    PMF.monad_map_eq_map, PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, hpure, List.contains_beq_congr instBEqOfDecidableEq List.instBEq,
    ENNReal.coe_mul, ENNReal.coe_natCast] using hcl''

private theorem eufCmaGame_nrWordROMScheme_to_nrStageFirst (n : ℕ) (d : F.Desc)
    {width msgWidth Qs Qro : ℕ} (fallback : BitString width × List Bool)
    (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (eufCmaGame (F.nrWordROMScheme d width msgWidth) A) : ℝ) ≤
      Qs * (Qs + Qro) / F.order d + Qs / 2 ^ n +
        (((nrStageFirst F d n width (Qs + Qro) A).bind fun s =>
          ((interpret countingUniform
            (nrForkProgramWithKey F d msgWidth fallback A s)).run 0).bind fun run =>
            PMF.pure run.1.2.won) true).toReal := by
  let gStage : Game := (nrStageFirst F d n width (Qs + Qro) A).bind fun s =>
    ((interpret countingUniform
      (nrForkProgramWithKey F d msgWidth fallback A s)).run 0).bind fun run =>
      PMF.pure run.1.2.won
  have hg : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α => A.coins.bind fun coins =>
      ((interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
        (nrSimOnlineHandler F d msgWidth (F.encode d (α • F.generator d))
        (nrSimSampleDist F n d width)) (A.forge (α • F.generator d) coins)).run ([], [])).bind
        fun ((msg, rs), table, log) =>
          ((oracle (BitString width) (F.nrRecoverCommitBits
            (d, F.encode d (α • F.generator d), rs.1, rs.2))).run table).map fun (c, _) =>
              F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) && !log.contains msg) =
      gStage := by
    dsimp only [gStage, nrStageFirst]
    simp only [pmf_norm, Function.comp_def]
    refine congrArg _ (funext fun α => congrArg _ (funext fun coins => ?_))
    rw [run_nrSimOnline_eq_nrForkProgram F d msgWidth (F.encode d (α • F.generator d))
      fallback (nrSimSampleDist F n d width) (A.forge (α • F.generator d) coins)
      (hA.isQueryBounded (α • F.generator d) coins)]
    simp only [nrForkProgramWithKey, PMF.bind_map]
    refine congrArg _ (funext fun trs => ?_)
    have hqP : (F.nrForkProgram d msgWidth fallback A
        (α • F.generator d, coins, List.ofFn trs)).IsQueryBounded (Qro + 1) :=
      F.isQueryBounded_nrForkProgram d msgWidth fallback A hA _
    have hp := congrArg (PMF.map fun x : Option ℕ × NRTypedOutcome width => x.2.won)
      (fst_map_interpret_countingUniform default
        (F.nrForkProgram d msgWidth fallback A (α • F.generator d, coins, List.ofFn trs)) hqP)
    simp only [PMF.map_comp, Function.comp_def, nrForkProgram] at hp
    simpa only [PMF.map_comp, Function.comp_def, nrForkProgram, nrForkProgramWithKey,
      ← PMF.bind_pure_comp] using hp.symm
  have h3 : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α => A.coins.bind fun coins =>
        ((interpret (m := StateT (List (List Bool × BitString width) × List (List Bool)) PMF)
          (nrSimOnlineHandler F d msgWidth (F.encode d (α • F.generator d))
            (nrUniformSampleDist F d width)) (A.forge (α • F.generator d) coins)).run
              ([], [])).bind
          fun ((msg, rs), table, log) =>
            ((oracle (BitString width) (F.nrRecoverCommitBits
              (d, F.encode d (α • F.generator d), rs.1, rs.2))).run table).map fun (c, _) =>
                F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c) && !log.contains msg)
      gStage (((Qs : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [← hg]
    peel_binds α coins
    exact (closeTo_run_nrSimOnline_uniform_sampled F d n width msgWidth
      (F.encode d (α • F.generator d)) (A.forge (α • F.generator d) coins)
      (hA (α • F.generator d) coins).1 ([], [])).bind_left _
  have h1 := nrWordROMScheme_to_nrSimOnline_uniform F d (msgWidth := msgWidth) A hA
  have hcomb : CloseTo (eufCmaGame (F.nrWordROMScheme d width msgWidth) A) gStage
      (((Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0)⁻¹ + Qs * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    game_trans using [h1, h3]
    simp [ENNReal.coe_mul]
  have hadv := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hcomb))
  have htr : ∀ x : ℝ≥0∞, (x.toNNReal : ℝ) = x.toReal := fun _ => rfl
  simpa [gStage, Game.succProbability, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_inv, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
    Nat.cast_mul, Nat.cast_add, div_eq_mul_inv, htr, add_assoc, add_comm,
    add_left_comm] using hadv

private theorem nrFork_frk_pointwise_le (n : ℕ) (d : F.Desc) {width msgWidth Qs Qro : ℕ}
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (fallback : BitString width × List Bool) (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro)
    (r : Option (Fin (Qro + 1) × ((Option ℕ × NRTypedOutcome width) × List (List Bool)) ×
      ((Option ℕ × NRTypedOutcome width) × List (List Bool)))) :
    let first := nrStageFirst F d n width (Qs + Qro) A
    let prog := nrForkProgramWithKey F d msgWidth fallback A
    let frk := Probability.Forking.fork first (OracleComp.forkingAlgorithm default (Qro + 1) prog)
    (if true = r.isSome then frk r else 0) ≤
      (if true = r.any fun (_, a, b) => a.1.2.case1 == false &&
          decide ((ofBits a.1.2.rWord : ZMod (F.order d)) ≠ ofBits b.1.2.rWord) then frk r else 0) +
        if true = r.any fun (_, a, b) =>
          nrBadChallenge (F.order d) width msgWidth a.1.2.challenge b.1.2.challenge
        then frk r else 0 := by
  intro first prog frk
  rcases r with _ | ⟨j, a, b⟩
  · simp
  · by_cases hs : (some (j, a, b) ∈ frk.support)
    · obtain ⟨⟨α, coins, trs⟩, -, answers, answers', hagree, hne, rfl, rfl, hpos₁, hpos₂, _,
          ⟨q₁, hq₁, hq₂⟩⟩ := OracleComp.mem_support_fork hs
      have hlt₁ : j.val < (OracleComp.runWithAnswers default (prog (α, coins, trs))
          (List.ofFn answers)).2.length := (List.getElem?_eq_some_iff.mp hq₁).1
      have hlt₂ : j.val < (OracleComp.runWithAnswers default (prog (α, coins, trs))
          (List.ofFn answers')).2.length := (List.getElem?_eq_some_iff.mp hq₂).1
      have hsp : Probability.Forking.splice j answers answers' = answers' := by
        funext i; simp only [Probability.Forking.splice]
        split_ifs with hi
        · exact hagree i hi
        · rfl
      have hidx₁ : (OracleComp.forkingAlgorithm default (Qro + 1) prog (α, coins, trs)
          answers).1 = some j := by
        simp only [OracleComp.forkingAlgorithm, OracleComp.validIndex, hpos₁, Option.bind_some,
          j.isLt, hlt₁, and_self, dite_true]
      have hidx₂ : (OracleComp.forkingAlgorithm default (Qro + 1) prog (α, coins, trs)
          (Probability.Forking.splice j answers answers')).1 = some j := by
        rw [hsp]
        simp only [OracleComp.forkingAlgorithm, OracleComp.validIndex, hpos₂, Option.bind_some,
          j.isLt, hlt₂, and_self, dite_true]
      rcases nrFork_mem_support_extract_or_bad F d msgWidth hwq hmw fallback default A hA α coins
          trs answers answers' j hidx₁ hidx₂ hne with hbd | hr
      · dsimp only [prog] at hbd ⊢
        simp only [hsp] at hbd
        simp only [Option.isSome_some, Option.any_some, hbd, ite_true]
        exact le_add_of_nonneg_left (by positivity)
      · have hc1 : (OracleComp.runWithAnswers default (prog (α, coins, trs))
            (List.ofFn answers)).1.2.case1 = false :=
          (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs
            answers).2.2 j hidx₁ |>.2.2.1
        dsimp only [prog] at hc1 hr ⊢
        simp only [hsp] at hr
        simp only [Option.isSome_some, Option.any_some, hc1, beq_self_eq_true, Bool.true_and,
          decide_eq_true hr, ite_true]
        exact le_add_of_nonneg_right (by positivity)
    · have h0 : frk (some (j, a, b)) = 0 := by simpa [PMF.mem_support_iff] using hs
      simp [h0]

private theorem nrFork_frk_split_le (n : ℕ) (d : F.Desc) {width msgWidth Qs Qro : ℕ}
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (fallback : BitString width × List Bool) (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro) :
    let first := nrStageFirst F d n width (Qs + Qro) A
    let prog := nrForkProgramWithKey F d msgWidth fallback A
    let frk := Probability.Forking.fork first (OracleComp.forkingAlgorithm default (Qro + 1) prog)
    (frk.map Option.isSome true).toReal ≤
      (frk.map (fun r => r.any fun (_, a, b) => a.1.2.case1 == false &&
        decide ((ofBits a.1.2.rWord : ZMod (F.order d)) ≠ ofBits b.1.2.rWord)) true).toReal +
        2 * 2 ^ msgWidth / 2 ^ width := by
  intro first prog frk
  have hbad := Probability.Forking.bad_reply_le first (OracleComp.forkingAlgorithm default (Qro + 1)
    prog) (fun out => out.1.2.challenge) (fun ⟨α, coins, trs⟩ answers j hj =>
      (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α coins trs
        answers).2.2 j hj |>.2.2.2.1) (nrBadChallenge (F.order d) width msgWidth)
  have hbad_real : (frk.map (fun r => r.any fun (_, a, b) =>
      nrBadChallenge (F.order d) width msgWidth a.1.2.challenge b.1.2.challenge) true).toReal ≤
      2 * 2 ^ msgWidth / 2 ^ width := by
    have hsup : Finset.univ.sup (fun c : BitString width =>
        (PMF.uniformOfFintype (BitString width)).map
          (nrBadChallenge (F.order d) width msgWidth c) true) ≤
        ((2 * 2 ^ msgWidth : ℕ) : ℝ≥0∞) / 2 ^ width :=
      Finset.sup_le fun c _ => nrBadChallenge_prob_le hwq c
    have hle := hbad.trans hsup
    ennreal_to_real at hle
    simpa [Nat.cast_mul, Nat.cast_pow] using hle
  have hfrk_split : (frk.map Option.isSome true).toReal ≤
      (frk.map (fun r => r.any fun (_, a, b) => a.1.2.case1 == false &&
        decide ((ofBits a.1.2.rWord : ZMod (F.order d)) ≠ ofBits b.1.2.rWord)) true).toReal +
        (frk.map (fun r => r.any fun (_, a, b) =>
          nrBadChallenge (F.order d) width msgWidth a.1.2.challenge
            b.1.2.challenge) true).toReal := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      ?_
    simp only [PMF.map_apply]
    rw [← tsum_add]
    exact tsum_le_tsum fun r => by
      simpa only [first, prog, frk] using
        nrFork_frk_pointwise_le F n d hwq hmw fallback default A hA r
  linarith

private theorem nrFork_bound_with_case1 (n : ℕ) (d : F.Desc) {width msgWidth Qs Qro : ℕ}
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (fallback : BitString width × List Bool) (default : BitString width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded Qs Qro) :
    let first := nrStageFirst F d n width (Qs + Qro) A
    let prog := nrForkProgramWithKey F d msgWidth fallback A
    let frk := Probability.Forking.fork first (OracleComp.forkingAlgorithm default (Qro + 1) prog)
    (((first.bind fun s => ((interpret countingUniform (prog s)).run 0).bind fun run =>
      PMF.pure run.1.2.won) true).toReal) ≤
      ((first.bind fun s => ((interpret countingUniform (prog s)).run 0).bind fun run =>
        PMF.pure run.1.2.case1) true).toReal + (Qro + 1) / 2 ^ width +
        √((Qro + 1) * (((frk.map fun r => r.any fun (_, a, b) => a.1.2.case1 == false &&
            decide ((ofBits a.1.2.rWord : ZMod (F.order d)) ≠ ofBits b.1.2.rWord)) true).toReal +
          2 * 2 ^ msgWidth / 2 ^ width)) := by
  intro first prog frk
  have hq : ∀ s, (prog s).IsQueryBounded (Qro + 1) := fun ⟨α, coins, trs⟩ =>
    F.isQueryBounded_nrForkProgram d msgWidth fallback A hA (α • F.generator d, coins, trs)
  have hwon_s : ∀ s, (((interpret countingUniform (prog s)).run 0).bind fun run =>
      PMF.pure run.1.2.won) true ≤
      (((interpret countingUniform (prog s)).run 0).bind fun run => PMF.pure run.1.2.case1) true +
      (((interpret countingUniform (prog s)).run 0).bind fun run =>
        PMF.pure (OracleComp.validIndex (Qro + 1) run.2 run.1.1).isSome) true := by
    intro ⟨α, coins, trs⟩
    rw [run_interpret_countingUniform_eq default (prog (α, coins, trs)) (hq (α, coins, trs)) 0]
    simp only [PMF.bind_map, PMF.bind_apply, Function.comp_def, PMF.pure_apply, zero_add]
    rw [← tsum_add]
    refine tsum_le_tsum fun answers => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hw : (OracleComp.runWithAnswers default (prog (α, coins, trs))
        (List.ofFn answers)).1.2.won = true
    · obtain hdisj := (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α
        coins trs answers).1 hw
      dsimp only [prog, nrForkProgramWithKey] at hw hdisj ⊢
      rcases hdisj with hc1 | hval
      · simp only [hw, hc1, ite_true]
        exact le_add_of_nonneg_right (by positivity)
      · simp only [hw, hval, ite_true]
        exact le_add_of_nonneg_left (by positivity)
    · have hwf : (OracleComp.runWithAnswers default (prog (α, coins, trs))
          (List.ofFn answers)).1.2.won = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.true_eq_false, ite_false, zero_le]
  have hwon_le : (first.bind fun s => ((interpret countingUniform (prog s)).run 0).bind fun run =>
      PMF.pure run.1.2.won) true ≤
      (first.bind fun s => ((interpret countingUniform (prog s)).run 0).bind fun run =>
        PMF.pure run.1.2.case1) true +
      (first.bind fun s => ((interpret countingUniform (prog s)).run 0).bind fun run =>
        PMF.pure (OracleComp.validIndex (Qro + 1) run.2 run.1.1).isSome) true := by
    simp only [PMF.bind_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun s => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hwon_s s) (by positivity)
  have hfork_le := OracleComp.le_add_sqrt_fork first prog default hq
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    at hfork_le
  have hfrk_split := nrFork_frk_split_le F n d hwq hmw fallback default A hA
  ennreal_to_real at hwon_le
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfrk_split (Nat.cast_nonneg (Qro + 1)))
  cast_linarith

private theorem discreteLogGame_nrForkingAdversary_eq {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width msgWidth : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ) :
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    let A := F.schnorrDecodedForger d
      (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)
    F.discreteLogGame (fun n => PMF.pure (description n))
      (F.nrForkingAdversary machine c e keyC keyD width msgWidth) n =
      F.nrTwoPassExtractGame n d (width n) (msgWidth n) B A := by
  intro d B A
  let fallback : BitString (width n) × List Bool := (Classical.arbitrary _, [])
  let default : BitString (width n) := Classical.arbitrary _
  dsimp only [nrTwoPassExtractGame, A, schnorrDecodedForger, savedCoinForger]
  simp only [discreteLogGame, nrForkingAdversary, nrStageFirst,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, ProbComp.eval_replicate_iid,
    eval_nrSimulatedSample_eq, BitString.uniformList, PMF.iid_map, pmf_norm, Function.comp_def]
  have hpi : PMF.iid (PMF.uniformOfFintype (BitString (width n))) (B + 1) =
      PMF.uniformOfFintype (Fin (B + 1) → BitString (width n)) :=
    Probability.PMF.iid_uniformOfFintype (B + 1)
  rw [hpi]
  refine congrArg _ (funext fun α => congrArg _ (funext fun tape =>
    congrArg _ (funext fun trs => congrArg _ (funext fun answers =>
      congrArg _ (funext fun answers' => ?_)))))
  have hlen : B ≤ (List.ofFn trs).length := by dsimp only [B]; simp
  have hev1 := eval_nrForkPass F machine c e keyC keyD n (msgWidth n) d (α • F.generator d)
    (List.ofFn tape) (List.ofFn trs) hlen answers default fallback
  have hev2 := eval_nrForkPass F machine c e keyC keyD n (msgWidth n) d (α • F.generator d)
    (List.ofFn tape) (List.ofFn trs) hlen
    (Probability.Forking.splice ((OracleComp.forkingAlgorithm default (B + 1)
      (nrForkProgramWithKey F d (msgWidth n) fallback
        (F.schnorrDecodedForger d
          (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)))
      (α, List.ofFn tape, List.ofFn trs) answers).1.getD 0) answers answers') default fallback
  have hspl := nrTake_append_drop_splice (OracleComp.forkingAlgorithm default (B + 1)
      (nrForkProgramWithKey F d (msgWidth n) fallback
        (F.schnorrDecodedForger d
          (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)))
      (α, List.ofFn tape, List.ofFn trs) answers) answers answers'
  have hfork_key : ∀ a, OracleComp.forkingAlgorithm default (B + 1)
      (F.nrForkProgramWithKey d (msgWidth n) fallback A) (α, List.ofFn tape, List.ofFn trs) a =
      OracleComp.forkingAlgorithm default (B + 1)
        (F.nrForkProgram d (msgWidth n) fallback A)
        (α • F.generator d, List.ofFn tape, List.ofFn trs) a := fun _ => rfl
  simp only [A, B, schnorrDecodedForger, savedCoinForger, BitString.uniformList]
    at hfork_key hev1 hev2 hspl ⊢
  simp only [hfork_key, List.map_ofFn, Function.comp_def] at hev1 hev2 hspl ⊢
  rw [hev1, PMF.pure_bind, hspl, hev2, PMF.pure_bind]
  rfl

private theorem nrFork_case1_inner_le
    (d : F.Desc) (width msgWidth B : ℕ)
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded B B)
    (s : ZMod (F.order d) × A.Coins × List (BitString width × List Bool)) :
    let fallback : BitString width × List Bool := (Classical.arbitrary _, [])
    let default : BitString width := Classical.arbitrary _
    let prog := nrForkProgramWithKey F d msgWidth fallback A
    (((interpret countingUniform (prog s)).run 0).bind fun run => PMF.pure run.1.2.case1) true ≤
      ((PMF.uniformOfFintype (Fin (B + 1) → BitString width)).bind fun answers =>
        (PMF.uniformOfFintype (Fin (B + 1) → BitString width)).map fun answers' =>
          decide ((ofBits (F.nrForkOutput d ((List.ofFn answers).map List.ofFn)
            ((List.ofFn answers').map List.ofFn)
            (nrForkRunWords (OracleComp.forkingAlgorithm default (B + 1) prog s answers))
            (nrForkRunWords (OracleComp.forkingAlgorithm default (B + 1) prog s
              (Probability.Forking.splice ((OracleComp.forkingAlgorithm default (B + 1) prog
                s answers).1.getD 0) answers answers')))) : ZMod (F.order d)) = s.1)) true := by
  intro fallback default prog
  rcases s with ⟨α, tape, trs⟩
  rw [run_interpret_countingUniform_eq default (prog (α, tape, trs))
    (F.isQueryBounded_nrForkProgram d msgWidth fallback A hA (α • F.generator d, tape, trs)) 0]
  simp only [PMF.bind_map, PMF.bind_apply, PMF.map_apply, PMF.pure_apply, Function.comp_def,
    zero_add]
  refine tsum_le_tsum fun answers => mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hc1 : (OracleComp.runWithAnswers default (prog (α, tape, trs))
      (List.ofFn answers)).1.2.case1 = true
  · have hex := (nrRun_case1_or_validIndex F d msgWidth hwq hmw fallback default A hA α
        tape trs answers).2.1 hc1
    have h1 : ∀ answers' : Fin (B + 1) → BitString width,
        decide ((ofBits (F.nrForkOutput d ((List.ofFn answers).map List.ofFn)
          ((List.ofFn answers').map List.ofFn)
          (nrForkRunWords (OracleComp.forkingAlgorithm default (B + 1) prog (α, tape, trs)
            answers))
          (nrForkRunWords (OracleComp.forkingAlgorithm default (B + 1) prog (α, tape, trs)
            (Probability.Forking.splice ((OracleComp.forkingAlgorithm default (B + 1) prog
              (α, tape, trs) answers).1.getD 0) answers answers')))) :
          ZMod (F.order d)) = α) = true := fun answers' => by
      dsimp only [prog, nrForkOutput, nrForkRunWords, OracleComp.forkingAlgorithm,
        nrForkProgramWithKey] at hc1 ⊢
      simp only [hc1, ite_true, ofBits_bits, hex, decide_true]
    simp only [hc1, ite_true]
    exact le_of_eq (by simp only [h1, ite_true, PMF.tsum_coe])
  · have hcf : (OracleComp.runWithAnswers default (prog (α, tape, trs))
        (List.ofFn answers)).1.2.case1 = false := Bool.eq_false_iff.mpr hc1
    simp only [hcf, Bool.true_eq_false, ite_false, zero_le]

private theorem nrTwoPassExtractGame_case1_le
    (n : ℕ) (d : F.Desc) (width msgWidth B : ℕ)
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded B B) :
    let fallback : BitString width × List Bool := (Classical.arbitrary _, [])
    let first := nrStageFirst F d n width (B + B) A
    let prog := nrForkProgramWithKey F d msgWidth fallback A
    ((first.bind fun s => ((interpret countingUniform (prog s)).run 0).bind fun run =>
      PMF.pure run.1.2.case1) true).toReal ≤
      ((F.nrTwoPassExtractGame n d width msgWidth B A) true).toReal := by
  intro fallback first prog
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [nrTwoPassExtractGame, PMF.bind_apply]
  refine tsum_le_tsum fun s => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact nrFork_case1_inner_le F d width msgWidth B hwq hmw A hA s

private theorem nrFork_fork_term_le
    (d : F.Desc) (width msgWidth B : ℕ)
    (hwq : 2 ^ width ≤ F.order d) (hmw : msgWidth ≤ width)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width))
    (hA : A.CallBounded B B) (α : ZMod (F.order d)) (tape : A.Coins)
    (trs : List (BitString width × List Bool))
    (answers answers' : Fin (B + 1) → BitString width) :
    let fallback : BitString width × List Bool := (Classical.arbitrary _, [])
    let default : BitString width := Classical.arbitrary _
    let prog := nrForkProgramWithKey F d msgWidth fallback A
    let run₁ := OracleComp.forkingAlgorithm default (B + 1) prog (α, tape, trs) answers
    let run₂ := OracleComp.forkingAlgorithm default (B + 1) prog (α, tape, trs)
      (Probability.Forking.splice (run₁.1.getD 0) answers answers')
    ((PMF.pure (Probability.Forking.onTapes (OracleComp.forkingAlgorithm default (B + 1) prog)
        (α, tape, trs) answers answers')).map fun r => r.any fun (_, a, b) =>
          a.1.2.case1 == false &&
            decide ((ofBits a.1.2.rWord : ZMod (F.order d)) ≠ ofBits b.1.2.rWord)) true ≤
      if true = decide ((ofBits (F.nrForkOutput d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn) (nrForkRunWords run₁)
        (nrForkRunWords run₂)) : ZMod (F.order d)) = α) then 1 else 0 := by
  intro fallback default prog run₁ run₂
  rw [PMF.pure_map]
  by_cases hnone : run₁.1 = none
  · have hon : Probability.Forking.onTapes (OracleComp.forkingAlgorithm default (B + 1) prog)
        (α, tape, trs) answers answers' = none := by
      simp [Probability.Forking.onTapes, run₁] at hnone ⊢; simp [hnone]
    simp [hon, PMF.pure_apply]
  · obtain ⟨j, hidx⟩ := Option.ne_none_iff_exists'.mp hnone
    by_cases hf : (OracleComp.forkingAlgorithm default (B + 1) prog (α, tape, trs)
        (Probability.Forking.splice j answers answers')).1 = some j ∧ answers j ≠ answers' j
    · have hon : Probability.Forking.onTapes (OracleComp.forkingAlgorithm default (B + 1) prog)
          (α, tape, trs) answers answers' =
          some (j, run₁.2, (OracleComp.forkingAlgorithm default (B + 1) prog (α, tape, trs)
            (Probability.Forking.splice j answers answers')).2) := by
        dsimp only [Probability.Forking.onTapes, run₁] at hidx ⊢
        simp [hidx, hf]
      rw [hon, Option.any_some]
      dsimp only
      by_cases hg : (run₁.2.1.2.case1 == false && decide ((ofBits run₁.2.1.2.rWord :
            ZMod (F.order d)) ≠ ofBits (OracleComp.forkingAlgorithm default (B + 1) prog
            (α, tape, trs) (Probability.Forking.splice j answers answers')).2.1.2.rWord)) = true
      · rw [hg, PMF.pure_apply]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
        have hex := nrFork_mem_support_extract F d msgWidth hwq hmw fallback default A hA α
          tape trs answers answers' j hidx hf.1 hg.2
        have hne_ans : ((List.ofFn answers).map List.ofFn).getD j.val [] ≠
            ((List.ofFn answers').map List.ofFn).getD j.val [] := by
          have hj : j.val < B + 1 := j.isLt
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn,
            hj, dite_true, Option.map_some, Option.getD_some, ne_eq,
            List.ofFn_injective.ne_iff] using hf.2
        have hne_r : ofBits run₁.2.1.2.rWord % F.order d ≠
            ofBits (OracleComp.forkingAlgorithm default (B + 1) prog (α, tape, trs)
            (Probability.Forking.splice j answers answers')).2.1.2.rWord % F.order d := by
          simpa [ZMod.natCast_eq_natCast_iff'] using hg.2
        dsimp only [run₁, run₂] at hidx hg hne_r ⊢
        simp only [hidx, Option.getD_some, nrForkOutput, nrForkRunWords, hf.1, hg.1,
          Option.elim_some, Nat.add_one_ne_zero, Bool.false_eq_true, ↓reduceIte, ne_eq,
          Nat.add_one_sub_one, hne_ans, not_false_eq_true, hne_r, and_self, ofBits_bits]
        dsimp only [prog, OracleComp.forkingAlgorithm]
        simp only [hex, decide_true, ↓reduceIte, le_refl]
      · rw [Bool.eq_false_iff.mpr hg, PMF.pure_apply]
        simp
    · have hon : Probability.Forking.onTapes (OracleComp.forkingAlgorithm default (B + 1) prog)
          (α, tape, trs) answers answers' = none := by
        dsimp only [Probability.Forking.onTapes, run₁] at hidx ⊢
        simp [hidx, hf]
      simp [hon, PMF.pure_apply]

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
    (frk.map (fun r => r.any fun (_, a, b) => a.1.2.case1 == false &&
      decide ((ofBits a.1.2.rWord : ZMod (F.order d)) ≠ ofBits b.1.2.rWord)) true).toReal ≤
      ((F.nrTwoPassExtractGame n d width msgWidth B A) true).toReal := by
  intro fallback default first prog frk
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [nrTwoPassExtractGame, frk, Probability.Forking.fork, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_apply]
  refine tsum_le_tsum fun s => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases s with ⟨α, tape, trs⟩
  refine tsum_le_tsum fun answers => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [PMF.map_apply]
  refine tsum_le_tsum fun answers' => ?_
  have hterm := nrFork_fork_term_le F d width msgWidth B hwq hmw A hA α tape trs answers answers'
  calc (PMF.uniformOfFintype (Fin (B + 1) → BitString width)) answers' *
      ((PMF.pure (Probability.Forking.onTapes (OracleComp.forkingAlgorithm default (B + 1) prog)
        (α, tape, trs) answers answers')).map fun r => r.any fun (_, a, b) =>
          a.1.2.case1 == false &&
            decide ((ofBits a.1.2.rWord : ZMod (F.order d)) ≠ ofBits b.1.2.rWord)) true
      ≤ (PMF.uniformOfFintype (Fin (B + 1) → BitString width)) answers' *
          (if true = decide ((ofBits (F.nrForkOutput d ((List.ofFn answers).map List.ofFn)
            ((List.ofFn answers').map List.ofFn)
            (nrForkRunWords (OracleComp.forkingAlgorithm default (B + 1) prog (α, tape, trs)
              answers))
            (nrForkRunWords (OracleComp.forkingAlgorithm default (B + 1) prog (α, tape, trs)
              (Probability.Forking.splice ((OracleComp.forkingAlgorithm default (B + 1) prog
                (α, tape, trs) answers).1.getD 0) answers answers')))) :
            ZMod (F.order d)) = α) then 1 else 0) :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = _ := by split_ifs <;> simp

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
  by_cases hmw : msgWidth ≤ width
  swap
  · have hsucc : (Game.succProbability (eufCmaGame (F.nrWordROMScheme d width msgWidth) A) : ℝ) ≤
        1 := NNReal.coe_le_coe.mpr (Game.succProbability_le_one _)
    have hpow : (2 ^ width : ℝ) ≤ 2 ^ msgWidth := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : width ≤ msgWidth)
    have h1le : (1 : ℝ) ≤ ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ) := by
      push_cast; exact (one_le_div (by positivity)).mpr hpow
    have hB1 : (1 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 B
    have hmul : (1 : ℝ) ≤ (B + 1) * ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB1) h1le
    linarith [show (0 : ℝ) ≤ B * (B + B) * ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ) by positivity,
      show (0 : ℝ) ≤ B * (1 / 2 ^ n : ℝ) by positivity,
      Real.sqrt_nonneg ((B + 1) * ((F.nrTwoPassExtractGame n d width msgWidth B A) true).toReal +
        (B + 1) * (2 * ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ))),
      ENNReal.toReal_nonneg (a := (F.nrTwoPassExtractGame n d width msgWidth B A) true)]
  have hstage := @eufCmaGame_nrWordROMScheme_to_nrStageFirst F n d width msgWidth B B
    (Classical.arbitrary _, []) (Classical.arbitrary _) A hA
  have hfrk := @nrFork_bound_with_case1 F n d width msgWidth B B hwq hmw
    (Classical.arbitrary _, []) (Classical.arbitrary _) A hA
  have hdl1 := nrTwoPassExtractGame_case1_le F n d width msgWidth B hwq hmw A hA
  have hdl2 := nrTwoPassExtractGame_fork_le F n d width msgWidth B hwq hmw A hA
  have h1w : (1 : ℝ) / 2 ^ width ≤ ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ) := by
    push_cast; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_two_pow)
      (by positivity)
  have hq : (B * (B + B) : ℝ) / F.order d ≤
      B * (B + B) * ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ) := by
    calc _ ≤ (B * (B + B) : ℝ) * (1 / 2 ^ width) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by exact_mod_cast hwq)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1w (by positivity)
  have hq2 : (B + 1 : ℝ) / 2 ^ width ≤
      (B + 1) * ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ) := by
    rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left h1w (by positivity)
  have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (add_le_add hdl2 (le_of_eq (by push_cast; rw [mul_div_assoc] :
      (2 * 2 ^ msgWidth / 2 ^ width : ℝ) =
        2 * ((2 ^ msgWidth : ℝ≥0) / 2 ^ width : ℝ))))
    (Nat.cast_nonneg (B + 1)))
  dsimp only at hfrk hsqrt
  rw [mul_add] at hfrk
  rw [mul_add, mul_add] at hsqrt
  have hqs : (B : ℝ) / 2 ^ n = B * (1 / 2 ^ n : ℝ) := by rw [mul_one_div]
  simp only [mul_div_assoc] at hfrk hsqrt
  cast_linarith

private theorem nrEufCma_pointwise_bound (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width msgWidth : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ)
    (hwq : 2 ^ width n ≤ F.order (description n))
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hgame :
      (savedCoinForger machine (encBitString (width n)) c e keyC keyD n).CallBounded
          (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n) ∧
        CloseTo (wordEufCmaGame (encBitString (width n))
            (F.nrNativeROMScheme n (description n) (width n) (msgWidth n)) (program n))
          (eufCmaGame (F.nrWordROMScheme (description n) (width n) (msgWidth n))
            (F.schnorrDecodedForger (description n)
              (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)))
          ((savedCoinBudget c e keyC keyD n + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0))) :
    (Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.nrNativeROMScheme n (description n) (width n) (msgWidth n)) (program n)) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) *
          ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ) +
        savedCoinBudget c e keyC keyD n * (1 / 2 ^ n : ℝ) +
        (savedCoinBudget c e keyC keyD n + 1) * ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ) +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.nrForkingAdversary machine c e keyC keyD width msgWidth) n) +
          (savedCoinBudget c e keyC keyD n + 1) *
            (2 * ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ))) +
        Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
          (F.nrForkingAdversary machine c e keyC keyD width msgWidth) n) +
        (savedCoinBudget c e keyC keyD n + 1) * (1 / 2 ^ n : ℝ) := by
  obtain ⟨hcall, hclose⟩ := hgame
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  have hmain := eufCmaGame_nrWordROMScheme_le_nrTwoPassExtractGame F n (description n) (width n)
    (msgWidth n) (savedCoinBudget c e keyC keyD n) hwq
    (F.schnorrDecodedForger (description n)
      (savedCoinForger machine (encBitString (width n)) c e keyC keyD n))
    (F.callBounded_schnorrDecodedForger (description n) hcall)
  have hdl : ((F.nrTwoPassExtractGame n (description n) (width n) (msgWidth n)
      (savedCoinBudget c e keyC keyD n) (F.schnorrDecodedForger (description n)
        (savedCoinForger machine (encBitString (width n)) c e keyC keyD n))) true).toReal =
      Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
        (F.nrForkingAdversary machine c e keyC keyD width msgWidth) n) := by
    rw [Game.succProbability, discreteLogGame_nrForkingAdversary_eq]
    rfl
  rw [hdl] at hmain
  have hδ : ((((savedCoinBudget c e keyC keyD n + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) =
      (savedCoinBudget c e keyC keyD n + 1) * (1 / 2 ^ n : ℝ) := by push_cast; rfl
  rw [hδ] at hworld
  linarith

variable {F} in
/-- **Nyberg–Rueppel signatures with message recovery are EUF-CMA secure in the random-oracle
model under the discrete-logarithm assumption** (Nyberg and Rueppel, EUROCRYPT 1993; *Designs,
Codes and Cryptography*, 1996). Fix a group family `description` with polynomially bounded
description length, together with polynomial-time computable challenge width `width` and message
width `msgWidth` satisfying `2 ^ width n ≤ F.order (description n)` and negligible redundancy
ratio `2 ^ msgWidth n / 2 ^ width n`. Under `F.DiscreteLog`, every uniform oracle-PPT word forger
wins `ROMSignature.wordEufCmaGame` with negligible probability. -/
theorem DiscreteLog.eufCma_nrNativeROMScheme {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width msgWidth : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hredundancy : Negligible fun n => (2 ^ msgWidth n : ℝ≥0) / 2 ^ width n) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.nrNativeROMScheme n (description n) (width n) (msgWidth n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨k, Control, _, machine, c, e, keyC, keyD, -, hgame⟩ :=
    F.exists_closeTo_wordEufCmaGame_nrNativeROMScheme description hdescription width msgWidth
      hprogram
  have hadversary := F.isPPTOn_nrForkingAdversary machine c e keyC keyD hwidth hmsgWidth
  have hbreak := hDL _ hadversary
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.succProbability (wordEufCmaGame (encBitString (width n))
      (F.nrNativeROMScheme n (description n) (width n) (msgWidth n)) (program n)) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) *
          ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ) +
        savedCoinBudget c e keyC keyD n * (1 / 2 ^ n : ℝ) +
        (savedCoinBudget c e keyC keyD n + 1) * ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ) +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.nrForkingAdversary machine c e keyC keyD width msgWidth) n) +
          (savedCoinBudget c e keyC keyD n + 1) *
            (2 * ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ))) +
        Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
          (F.nrForkingAdversary machine c e keyC keyD width msgWidth) n) +
        (savedCoinBudget c e keyC keyD n + 1) * (1 / 2 ^ n : ℝ) := fun n =>
    nrEufCma_pointwise_bound F machine c e keyC keyD width msgWidth description n (hwq n)
      (hgame n)
  negligible using hbound

end Cslib.Crypto.PrimeOrderGroupFamily
