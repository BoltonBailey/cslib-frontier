/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.DHPSI.Security.Defs
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
public import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Crypto.Protocols.DHPSI.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Stateful chronological random-oracle handlers and DDH reduction for `DH-PSI`

Defines the hybrid specification `DHPSIHybridSpec`, the chronological hybrid game
`dhpsiHybridGame`, the strict PPT/exact/unified stateful random-oracle handlers, the state-coupling
simulation between the unified and exact handlers, and the strict PPT DDH distinguisher
`dhpsiSpecToDDH`.

## Main definitions

* `Cslib.Crypto.Protocols.DHPSI.DHPSIBuildInput`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIHybridSpec`: protocol-agnostic hybrid reduction interface.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiHybridGame`,
  `Cslib.Crypto.Protocols.DHPSI.DHPSIStage2CacheBounded`: chronological hybrid game and Stage-2
  cache bound.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiPPTOracle`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiExactOracle`,
  `Cslib.Crypto.Protocols.DHPSI.dhpsiUnifiedOracle`: PPT, exact, and unified stateful RO handlers.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiSpecToDDH`: 1-of-`Q` chronological DDH distinguisher.

## Main results

* `Cslib.Crypto.Protocols.DHPSI.runWith_dhpsiUnifiedOracle_to_exact_from`: state-coupling
  simulation between the unified and exact chronological RO handlers.
* `Cslib.Crypto.Protocols.DHPSI.advantage_runState_dhpsiPPTOracle_le`: statistical closeness of
  the PPT handler to the exact handler.
* `Cslib.Crypto.Protocols.DHPSI.isPPT_dhpsiSpecToDDH`: strict PPT certificate for
  `dhpsiSpecToDDH`.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability Cslib.RandomOracle Turing.MultiTapeTM OracleComp
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Public hybrid specification and game definitions -/

/-- Framed bit-string encoding of keep-entry quadruples `(q, H(q), H(q)^a, H(q)^{localExp * a})`. -/
abbrev encDHPSIKeepEntries :
    List (List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- Input supplied to a protocol-specific guess-input builder inside the shared hybrid game. -/
@[ext] structure DHPSIBuildInput (Desc : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : Desc
  /-- Adaptively chosen client/server sets and environment state. -/
  choice : DHPSIChoice
  /-- Corrupted party's sampled secret exponent. -/
  localExp : ℕ
  /-- Precomputed keep-set query/hash/blinded/double-blinded quadruples. -/
  keepEntries : List (List Bool × List Bool × List Bool × List Bool)
  /-- Hybrid blinded or uniform peer words for `randQueries`. -/
  randWords : List (List Bool)
  deriving DecidableEq

/-- Framed bit-string encoding of `DHPSIBuildInput`. -/
enc_structure encDHPSIBuildInput (Desc : Type) (encDesc : Desc ↪ List Bool) :
    DHPSIBuildInput Desc where
  secParam : encUnary, groupParameters : encDesc, choice : encDHPSIChoice, localExp : encNat,
  keepEntries : encDHPSIKeepEntries, randWords : (encList encBits)

/-- Parameterization of the shared chronological DDH hybrid game for a corrupted-party view `V`. -/
structure DHPSIHybridSpec (F : DecodablePrimeOrderGroupFamily) (V : Type) where
  /-- Framed bit-string encoding of the corrupted party's view. -/
  encV : V ↪ List Bool
  /-- Adaptive ROM environment. -/
  env : DHPSIEnvironment F.Desc V
  /-- Polynomial-time certificate for `env`. -/
  henv : env.IsPPT F.encDesc encV
  /-- Canonicalized words whose exact hashes and blinded images are kept throughout the hybrid. -/
  keepQueries : DHPSIChoice → List (List Bool)
  /-- Polynomial-time certificate for `keepQueries`. -/
  hkeep_poly : ComputableInPolyTime keepQueries encDHPSIChoice (encList encBits)
  /-- Length bound on `keepQueries`. -/
  hkeep_len : ∀ c, (keepQueries c).length ≤ (encDHPSIChoice c).length
  /-- Idempotence of canonicalization on `keepQueries`. -/
  hkeep_canon : ∀ c, dhpsiCanonWords (keepQueries c) = keepQueries c
  /-- Canonicalized words whose blinded images transition to uniform random group elements. -/
  randQueries : DHPSIChoice → List (List Bool)
  /-- Polynomial-time certificate for `randQueries`. -/
  hrand_poly : ComputableInPolyTime randQueries encDHPSIChoice (encList encBits)
  /-- Length bound on `randQueries`. -/
  hrand_len : ∀ c, (randQueries c).length ≤ (encDHPSIChoice c).length
  /-- Idempotence of canonicalization on `randQueries`. -/
  hrand_canon : ∀ c, dhpsiCanonWords (randQueries c) = randQueries c
  /-- Duplicate-freeness of `randQueries`. -/
  hrand_nodup : ∀ c, (randQueries c).Nodup
  /-- Disjointness between `keepQueries` and `randQueries`. -/
  hdisjoint : ∀ c x, x ∈ keepQueries c → x ∉ randQueries c
  /-- Protocol-specific deterministic map assembling `DHPSIGuessInput` from the hybrid outputs. -/
  buildGuessInput : DHPSIBuildInput F.Desc → DHPSIGuessInput F.Desc V
  /-- Polynomial-time certificate for `buildGuessInput`. -/
  hbuild_poly : ComputableInPolyTime buildGuessInput
    (encDHPSIBuildInput F.Desc F.encDesc) (encDHPSIGuessInput F.encDesc encV)

/-- Stage 1 of the hybrid: run `env.choose` and query all `keepQueries` on the random oracle. -/
@[expose] noncomputable def dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) :
    FunctionOracleComp Unit (DHPSIChoice × List (List Bool × List Bool)) := do
  let choice ← spec.env.choose n d
  let hKeep ← dhpsiQueryHashes (dhpsiHashLen F d) (spec.keepQueries choice)
  return (choice, hKeep)

/-- Unfolding `dhpsiSpecStage1` under `ProbOracleComp.runWith (dhpsiROOracle F d)`. -/
theorem runWith_dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc)
    (s : List ((Unit × List Bool) × List Bool)) {γ : Type}
    (k : (DHPSIChoice × List (List Bool × List Bool)) ×
      List ((Unit × List Bool) × List Bool) → PMF γ) :
    (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) s).bind k =
      (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.choose n d) s).bind fun p =>
        (ProbOracleComp.runWith (dhpsiROOracle F d)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.keepQueries p.1)) p.2).bind fun q =>
          k ((p.1, q.1), q.2) := by
  simp only [dhpsiSpecStage1, runWith_norm, pmf_norm]

/-- Chronological query rank of `q` in a prepended RO cache (earliest distinct query has rank 0). -/
@[expose] def dhpsiQueryRank (st : List ((Unit × List Bool) × List Bool)) (q : List Bool) : ℕ :=
  st.reverse.findIdx fun ((_, key), _) => key == q

/-- Hybrid word sampler at chronological threshold `limit`: blinds cached queries of rank `< limit`
by `a`, and samples an independent uniform encoded group element otherwise. -/
@[expose] noncomputable def dhpsiHybridRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d))
    (st : List ((Unit × List Bool) × List Bool)) (limit : ℕ) (y : List Bool) :
    PMF (List Bool) :=
  if dhpsiQueryRank st y < limit then
    PMF.pure (dhpsiBlindWord F d a.val ((st.lookup ((), y)).getD []))
  else
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)

/-- Shared Stage-2+3 execution parameterized by an oracle handler, randomized-word sampler, and
precomputed keep entries. -/
@[expose] noncomputable def dhpsiSpecStage23 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (randWord : State → List Bool → PMF (List Bool))
    (keepEntries : List (List Bool × List Bool × List Bool × List Bool))
    (n : ℕ) (d : F.Desc) (choice : DHPSIChoice) (localExp : ℕ) (st₁ : State) : Game := do
  let (_, st₂) ← ProbOracleComp.runWith oracle
    (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
  let randWords ← (spec.randQueries choice).mapM (randWord st₂)
  let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
  (ProbOracleComp.runWith oracle (spec.env.guess gIn) st₂).map Prod.fst

/-- Keep-entry quadruples computed directly from Stage-1 hashes and exponent `a`. -/
@[expose] noncomputable def dhpsiHybridKeepEntries (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (a : ZMod (F.order d)) (localExp : ℕ) (hKeep : List (List Bool × List Bool)) :
    List (List Bool × List Bool × List Bool × List Bool) :=
  hKeep.map fun p =>
    (p.1, p.2, dhpsiBlindWord F d a.val p.2, dhpsiBlindWord F d (localExp * a.val) p.2)

/-- Chronological hybrid game at query-rank threshold `limit`. -/
@[expose] noncomputable def dhpsiHybridGame (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (limit : ℕ) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let ((choice, hKeep), st₁) ←
    ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []
  let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
  dhpsiSpecStage23 F spec (dhpsiROOracle F d) (fun st₂ => dhpsiHybridRandWord F d a st₂ limit)
    (dhpsiHybridKeepEntries F d a localExp hKeep) n d choice localExp st₁

/-- Stage-2 cache length bound predicate for `dhpsiHybridGame_top_eq`. -/
@[expose] def DHPSIStage2CacheBounded (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (L : ℕ) : Prop :=
  ∀ choice hKeep st₁,
    ((choice, hKeep), st₁) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiSpecStage1 F spec n d) []).support →
    ∀ ps st₂, (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support →
      st₂.length ≤ L

/-! ### PPT stateful chronological RO handler and cache-entry helpers -/

/-- Uniform encoded group element `s • F.generator d` in `F.Carrier d`. -/
noncomputable abbrev dhpsiUniformElem (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    PMF (List Bool) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).map fun s => F.encode d (s • F.generator d)

/-- Entry in the chronological stateful random-oracle cache. -/
@[ext] structure DHPSIROEntry where
  /-- Whether this entry was queried strictly before threshold index `idx`. -/
  isBefore : Bool
  /-- Whether this entry was queried at threshold index `idx`. -/
  isAt : Bool
  /-- The queried bit-string key. -/
  query : List Bool
  /-- The encoded group element returned by the random oracle. -/
  elemWord : List Bool
  /-- The sampled scalar (masked to `0` at the challenge slot). -/
  scalar : ℕ
  deriving DecidableEq

private enc_structure encDHPSIROEntry : DHPSIROEntry where
  isBefore : encBool, isAt : encBool, query : encBits, elemWord : encBits, scalar : encNat

/-- Caller parameters for the PPT and exact chronological random-oracle handlers. -/
@[ext] structure DHPSIROCaller (Desc : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : Desc
  /-- Encoded DDH challenge element `v` programmed at index `idx`. -/
  vWord : List Bool
  /-- Target chronological query index `idx`. -/
  idx : ℕ
  deriving DecidableEq

private enc_structure encDHPSIROCaller (Desc : Type) (encDesc : Desc ↪ List Bool) :
    DHPSIROCaller Desc where
  secParam : encUnary, groupParameters : encDesc, vWord : encBits, idx : encUnary

private abbrev dhpsiUnitEnc : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- Looks up the first chronological cache entry matching query `q`. -/
abbrev dhpsiFindEntry (st : List DHPSIROEntry) (q : List Bool) : Option DHPSIROEntry :=
  st.find? fun e => e.query == q

/-- Looks up query `q` in the chronological cache, returning a default entry if absent. -/
abbrev dhpsiEntryD (st : List DHPSIROEntry) (q : List Bool) : DHPSIROEntry :=
  (dhpsiFindEntry st q).getD ⟨false, false, [], [], 0⟩

/-- Masks the recorded scalar of the `isAt` cache entry to `0`. -/
@[expose] def dhpsiMaskAt (e : DHPSIROEntry) : DHPSIROEntry :=
  if e.isAt then { e with scalar := 0 } else e

/-- Erases chronological metadata from a `DHPSIROEntry` list, yielding a standard RO cache. -/
@[expose] def dhpsiEraseEntries (st : List DHPSIROEntry) : List ((Unit × List Bool) × List Bool) :=
  st.map fun e => (((), e.query), e.elemWord)

/-- Checks whether any query in `xs` occupies the `isAt` slot in `st`. -/
@[expose] def dhpsiHasAtInKeep (xs : List (List Bool)) (st : List DHPSIROEntry) : Bool :=
  xs.any fun q => (dhpsiEntryD st q).isAt

@[local simp] private theorem dhpsiMaskAt_query (e : DHPSIROEntry) :
    (dhpsiMaskAt e).query = e.query := by
  unfold dhpsiMaskAt
  split_ifs <;> rfl

@[local simp] private theorem dhpsiMaskAt_elemWord (e : DHPSIROEntry) :
    (dhpsiMaskAt e).elemWord = e.elemWord := by
  unfold dhpsiMaskAt
  split_ifs <;> rfl

@[local simp] private theorem dhpsiMaskAt_isAt (e : DHPSIROEntry) :
    (dhpsiMaskAt e).isAt = e.isAt := by
  unfold dhpsiMaskAt
  split_ifs <;> rfl

@[local simp] private theorem dhpsiMaskAt_isBefore (e : DHPSIROEntry) :
    (dhpsiMaskAt e).isBefore = e.isBefore := by
  unfold dhpsiMaskAt
  split_ifs <;> rfl

/-- Masking the `isAt` entry commutes with `dhpsiFindEntry`. -/
@[local simp] theorem find?_map_dhpsiMaskAt (st : List DHPSIROEntry) (q : List Bool) :
    dhpsiFindEntry (st.map dhpsiMaskAt) q = (dhpsiFindEntry st q).map dhpsiMaskAt := by
  rw [dhpsiFindEntry, List.find?_map]
  exact congrArg (fun p => (st.find? p).map dhpsiMaskAt) (funext fun _ => by simp)

@[local simp] private theorem dhpsiMaskAt_isSome (st : List DHPSIROEntry) (q : List Bool) :
    (dhpsiFindEntry (st.map dhpsiMaskAt) q).isSome = (dhpsiFindEntry st q).isSome := by simp

@[local simp] private theorem dhpsiMaskAt_getD_elemWord (st : List DHPSIROEntry) (q : List Bool) :
    (dhpsiEntryD (st.map dhpsiMaskAt) q).elemWord = (dhpsiEntryD st q).elemWord := by
  rw [dhpsiEntryD, dhpsiEntryD, find?_map_dhpsiMaskAt]
  cases dhpsiFindEntry st q <;> simp

/-- Masking the `isAt` entry preserves `dhpsiHasAtInKeep`. -/
@[simp] theorem dhpsiHasAtInKeep_map_maskAt (xs : List (List Bool))
    (st : List DHPSIROEntry) :
    dhpsiHasAtInKeep xs (st.map dhpsiMaskAt) = dhpsiHasAtInKeep xs st := by
  unfold dhpsiHasAtInKeep
  refine congrArg (List.any xs) (funext fun q => ?_)
  rw [dhpsiEntryD, dhpsiEntryD, find?_map_dhpsiMaskAt]
  cases dhpsiFindEntry st q <;> simp

/-- Looking up `((), q)` in `dhpsiEraseEntries st` recovers the stored `elemWord`. -/
@[simp] theorem lookup_dhpsiEraseEntries (st : List DHPSIROEntry)
    (q : List Bool) :
    (dhpsiEraseEntries st).lookup ((), q) = (dhpsiFindEntry st q).map DHPSIROEntry.elemWord := by
  rw [dhpsiEraseEntries, List.lookup_eq_map_find?, List.find?_map, Option.map_map]
  rw [show ((fun e : (Unit × List Bool) × List Bool => ((), q) == e.1) ∘
        fun e : DHPSIROEntry => (((), e.query), e.elemWord)) = fun e => e.query == q from
      funext fun e => Bool.eq_iff_iff.mpr (by
        rw [Function.comp_apply, beq_iff_eq, beq_iff_eq, Prod.mk.injEq]
        exact ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩)]
  rfl

/-- Strict PPT stateful chronological random-oracle handler. -/
@[expose] noncomputable def dhpsiPPTOracle (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (request : Unit × List Bool)
    (st : List DHPSIROEntry) : ProbComp (List Bool × List DHPSIROEntry) :=
  if (dhpsiFindEntry st request.2).isSome then
    pure ((dhpsiEntryD st request.2).elemWord, st)
  else if decide (st.length = caller.idx) then
    pure (caller.vWord, ⟨false, true, request.2, caller.vWord, 0⟩ :: st)
  else do
    let r ← F.sampleExp caller.secParam caller.groupParameters
    let t := r % F.order caller.groupParameters
    let w := dhpsiBlindWord F caller.groupParameters t
      (F.encode caller.groupParameters (F.generator caller.groupParameters))
    return (w, ⟨decide (st.length < caller.idx), false, request.2, w, t⟩ :: st)

@[fun_prop] private theorem computableInPolyTime_findROEntry {γ : Type} {encIn : γ ↪ List Bool}
    {st : γ → List DHPSIROEntry} {q : γ → List Bool}
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry))
    (hq : ComputableInPolyTime q encIn encBits) :
    ComputableInPolyTime (fun c => dhpsiFindEntry (st c) (q c))
      encIn (encSilentOption encDHPSIROEntry) := by
  polytime

private theorem isPPTOn_dhpsiPPTOracle (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encHandlerCall (encDHPSIROCaller F.Desc F.encDesc) dhpsiUnitEnc
        (encList encDHPSIROEntry))
      (encProd encBits (encList encDHPSIROEntry))
      (fun ⟨caller, request, st⟩ => dhpsiPPTOracle F caller request st) := by
  let encIn := encHandlerCall (encDHPSIROCaller F.Desc F.encDesc) dhpsiUnitEnc
    (encList encDHPSIROEntry)
  have hcall := ComputableInPolyTime.id' (encIn := encIn)
  have hlen := ComputableInPolyTime.length_list' hcall.snd'.snd'
  have hidx := encDHPSIROCaller_idx_polyTime F.Desc F.encDesc hcall.fst'
  have heq : ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × (Unit × List Bool) ×
      List DHPSIROEntry => decide (p.2.2.length = p.1.idx)) encIn encBool :=
    ComputableInPolyTime.bool_and.comp ((ComputableInPolyTime.unary_le.comp (hlen.prod hidx)).prod
      (ComputableInPolyTime.unary_le.comp (hidx.prod hlen))) |>.of_enc_eq fun _ => by
        simp [Nat.eq_iff_le_and_ge]
  unfold dhpsiPPTOracle
  refine IsPPTOn.cond (by polytime) (by ppt) (IsPPTOn.cond heq (by ppt) ?_)
  refine (F.isPPTOn_sampleExp (by polytime) (by polytime)).bind_with ?_
  have ht : ComputableInPolyTime
      (fun p : (DHPSIROCaller F.Desc × (Unit × List Bool) × List DHPSIROEntry) × ℕ =>
        p.2 % F.order p.1.1.groupParameters) (encProd encIn encNat) encNat :=
    ComputableInPolyTime.binary_mod' (by polytime) (by polytime)
  ppt

private noncomputable def dhpsiPPTOracleResources (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (req : List Bool) : ℕ :=
  let b := max caller.vWord.length (dhpsiHashLen F caller.groupParameters) +
    (encNat (F.order caller.groupParameters)).length + req.length
  8 * b + 128

private theorem computableInPolyTime_dhpsiPPTOracleResources (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : DHPSIROCaller F.Desc × List Bool =>
        dhpsiPPTOracleResources F p.1 p.2)
      (encProd (encDHPSIROCaller F.Desc F.encDesc) encBits) encUnary := by
  polytime [dhpsiPPTOracleResources]

private theorem dhpsiPPTOracle_preserve_cons (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (request : Unit × List Bool) (st : List DHPSIROEntry)
    (hinv : ∀ e ∈ st, e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters))
    {b₁ b₂ : Bool} {w : List Bool} {sc : ℕ}
    (hw : w.length ≤ max caller.vWord.length (dhpsiHashLen F caller.groupParameters))
    (hsc : (encNat sc).length ≤ (encNat (F.order caller.groupParameters)).length) :
    let e : DHPSIROEntry := ⟨b₁, b₂, request.2, w, sc⟩
    (∀ e' ∈ e :: st, e'.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters)) ∧
      e.elemWord.length ≤ dhpsiPPTOracleResources F caller request.2 ∧
      (encList encDHPSIROEntry (e :: st)).length ≤
        (encList encDHPSIROEntry st).length + dhpsiPPTOracleResources F caller request.2 := by
  intro e
  have hlen : (encDHPSIROEntry e).length ≤
      2 * e.query.length + 2 * e.elemWord.length + 2 * (encNat e.scalar).length + 24 := by
    rw [encDHPSIROEntry_apply]
    enc_len
  have hcons : (encList encDHPSIROEntry (e :: st)).length =
      2 * (encDHPSIROEntry e).length + 1 + (encList encDHPSIROEntry st).length := by
    rw [encList_cons, List.length_append, length_delimit]
  exact ⟨fun e' he' => (List.mem_cons.mp he').elim (fun h => h ▸ hw) (hinv e'),
    by
      dsimp [dhpsiPPTOracleResources, e]
      omega,
    by
      dsimp only [dhpsiPPTOracleResources, e] at hlen hcons ⊢
      omega⟩

private theorem dhpsiPPTOracle_preserve (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (request : Unit × List Bool) (st : List DHPSIROEntry)
    (hinv : ∀ e ∈ st, e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters))
    (res : List Bool × List DHPSIROEntry)
    (hmem : res ∈ (ProbComp.eval (dhpsiPPTOracle F caller request st)).support) :
    (∀ e ∈ res.2, e.elemWord.length ≤
      max caller.vWord.length (dhpsiHashLen F caller.groupParameters)) ∧
      res.1.length ≤ dhpsiPPTOracleResources F caller request.2 ∧
      (encList encDHPSIROEntry res.2).length ≤
        (encList encDHPSIROEntry st).length + dhpsiPPTOracleResources F caller request.2 := by
  unfold dhpsiPPTOracle at hmem
  dsimp only at hmem
  by_cases hfound : (dhpsiFindEntry st request.2).isSome
  · simp only [hfound, ↓reduceIte] at hmem
    supp_cases hmem
    rcases Option.isSome_iff_exists.mp hfound with ⟨e, he⟩
    have hlen := hinv e (List.mem_of_find?_eq_some he)
    rw [dhpsiEntryD, he, Option.getD_some]
    exact ⟨hinv, by dsimp only [dhpsiPPTOracleResources]; omega, Nat.le_add_right _ _⟩
  · simp only [hfound, Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hat : st.length = caller.idx
    · simp only [hat, decide_true, ↓reduceIte] at hmem
      supp_cases hmem
      exact dhpsiPPTOracle_preserve_cons F caller request st hinv (le_max_left _ _)
        (length_encNat_mono (Nat.zero_le _))
    · simp only [hat, decide_false, Bool.false_eq_true, ↓reduceIte] at hmem
      supp_cases hmem with ⟨r, _, hres⟩
      subst hres
      have hw : (dhpsiBlindWord F caller.groupParameters (r % F.order caller.groupParameters)
          (F.encode caller.groupParameters (F.generator caller.groupParameters))).length ≤
          max caller.vWord.length (dhpsiHashLen F caller.groupParameters) := by
        rw [dhpsiBlindWord_encode]
        exact (length_encode_le_dhpsiHashLen F caller.groupParameters _).trans (le_max_right _ _)
      exact dhpsiPPTOracle_preserve_cons F caller request st hinv hw
        (length_encNat_mono (Nat.mod_lt r (F.prime_order caller.groupParameters).pos).le)

/-- Boolean invariant bounding every stored `elemWord` length in a chronological cache. -/
@[expose] noncomputable def dhpsiPPTOracleInv (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) : Bool :=
  st.all fun e =>
    decide (e.elemWord.length ≤ max caller.vWord.length (dhpsiHashLen F caller.groupParameters))

/-- Characterization of `dhpsiPPTOracleInv` as a universal length bound over cache entries. -/
theorem dhpsiPPTOracleInv_iff (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) :
    dhpsiPPTOracleInv F caller st = true ↔
      ∀ e ∈ st, e.elemWord.length ≤
        max caller.vWord.length (dhpsiHashLen F caller.groupParameters) := by
  simp [dhpsiPPTOracleInv, List.all_eq_true]

@[fun_prop] private theorem computableInPolyTime_dhpsiPPTOracleInv
    (F : DecodablePrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {caller : γ → DHPSIROCaller F.Desc} {st : γ → List DHPSIROEntry}
    (hc : ComputableInPolyTime caller encIn (encDHPSIROCaller F.Desc F.encDesc))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime (fun c => dhpsiPPTOracleInv F (caller c) (st c)) encIn encBool := by
  polytime [dhpsiPPTOracleInv]

private theorem isPPTOn_runState_dhpsiPPTOracle (F : DecodablePrimeOrderGroupFamily)
    {Caller α β : Type} {encC : Caller ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {prog : α → FunctionOracleComp Unit β} (hprog : IsOraclePPTOn encA encB prog)
    {toCaller : Caller → DHPSIROCaller F.Desc} {prep : Caller → α}
    {init : Caller → List DHPSIROEntry}
    (htc : ComputableInPolyTime toCaller encC (encDHPSIROCaller F.Desc F.encDesc))
    (hprep : ComputableInPolyTime prep encC encA)
    (hinit : ComputableInPolyTime init encC (encList encDHPSIROEntry))
    (hinv : ∀ c, dhpsiPPTOracleInv F (toCaller c) (init c) = true) :
    IsPPTOn encC (encProd encB (encList encDHPSIROEntry))
      (fun c => ((prog (prep c)).runState (dhpsiPPTOracle F (toCaller c))).run (init c)) := by
  have hp1 := ComputableInPolyTime.id'
    (encIn := encHandlerCall encC dhpsiUnitEnc (encList encDHPSIROEntry))
  have hp2 := ComputableInPolyTime.id' (encIn := encProd encC encBits)
  refine IsOraclePPTOn.isPPTOn_runState (source := encA) (output := encB)
    (operationEncoding := dhpsiUnitEnc)
    (oracle := fun c req st => dhpsiPPTOracle F (toCaller c) req st)
    (resources := fun c req => dhpsiPPTOracleResources F (toCaller c) req)
    (invariant := fun c st => dhpsiPPTOracleInv F (toCaller c) st = true)
    hprog hprep ((isPPTOn_dhpsiPPTOracle F).preprocess ((htc.comp hp1.fst').prod hp1.snd'))
    hinit hinv ((computableInPolyTime_dhpsiPPTOracleResources F).comp
      ((htc.comp hp2.fst').prod hp2.snd')) fun c req st hs res hmem => ?_
  have hres := dhpsiPPTOracle_preserve F (toCaller c) req st
    ((dhpsiPPTOracleInv_iff F (toCaller c) st).mp hs) res hmem
  exact ⟨(dhpsiPPTOracleInv_iff F (toCaller c) res.2).mpr hres.1, hres.2.1, hres.2.2⟩

/-! ### Exact and unified chronological oracles and state-coupling simulation -/

/-- Exact-uniform stateful chronological random-oracle handler programming index `idx` with
`vWord`. -/
@[expose] noncomputable def dhpsiExactOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (vWord : List Bool) (idx : ℕ) (req : Unit × List Bool) (st : List DHPSIROEntry) :
    PMF (List Bool × List DHPSIROEntry) :=
  if (dhpsiFindEntry st req.2).isSome then
    PMF.pure ((dhpsiEntryD st req.2).elemWord, st)
  else if decide (st.length = idx) then
    PMF.pure (vWord, ⟨false, true, req.2, vWord, 0⟩ :: st)
  else
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun t =>
      let w := F.encode d (t • F.generator d)
      (w, ⟨decide (st.length < idx), false, req.2, w, t.val⟩ :: st)

/-- Unified stateful chronological random-oracle handler sampling uniform group elements for all
queries. -/
@[expose] noncomputable def dhpsiUnifiedOracle (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) (req : Unit × List Bool) (st : List DHPSIROEntry) :
    PMF (List Bool × List DHPSIROEntry) :=
  if (dhpsiFindEntry st req.2).isSome then
    PMF.pure ((dhpsiEntryD st req.2).elemWord, st)
  else
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun t =>
      let w := F.encode d (t • F.generator d)
      (w, ⟨decide (st.length < idx), decide (st.length = idx), req.2, w, t.val⟩ :: st)

/-- Erasing chronological metadata projects `dhpsiUnifiedOracle` onto `dhpsiROOracle`. -/
theorem runWith_dhpsiUnifiedOracle_to_ro (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry) :
    (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).map
        (fun z => (z.1, dhpsiEraseEntries z.2)) =
      ProbOracleComp.runWith (dhpsiROOracle F d) p (dhpsiEraseEntries st) := by
  refine ProbOracleComp.runWith_map_state (dhpsiUnifiedOracle F d idx) (dhpsiROOracle F d)
    dhpsiEraseEntries (fun ⟨u, q⟩ s => by
      cases u
      simp only [dhpsiUnifiedOracle, dhpsiROOracle, memoize, lookup_dhpsiEraseEntries]
      rcases h : dhpsiFindEntry s q with _ | e <;>
        simp [dhpsiEntryD, h, PMF.map, PMF.bind_bind, PMF.pure_bind, dhpsiEraseEntries]) p st

/-- Structural invariant indexing chronological cache entries relative to threshold `idx`. -/
@[expose] def dhpsiEntryIdxInv (idx : ℕ) (st : List DHPSIROEntry) : Prop :=
  (st.map DHPSIROEntry.query).Nodup ∧
  ∀ i (hi : i < st.length),
    st[i].isAt = decide (st.length - 1 - i = idx) ∧
    st[i].isBefore = decide (st.length - 1 - i < idx)

/-- Invariant asserting every cache entry's `elemWord` equals `scalar • generator`. -/
@[expose] def dhpsiFullScalarInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : List DHPSIROEntry) : Prop :=
  ∀ e ∈ st, e.elemWord = F.encode d ((e.scalar : ZMod (F.order d)) • F.generator d)

/-- The empty chronological cache satisfies `dhpsiEntryIdxInv`. -/
theorem dhpsiEntryIdxInv_nil (idx : ℕ) : dhpsiEntryIdxInv idx [] :=
  ⟨by simp, fun _ hi => by cases hi⟩

private theorem dhpsiEntryIdxInv_cons {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {q w : List Bool} {s : ℕ}
    (hn : q ∉ st.map DHPSIROEntry.query) :
    dhpsiEntryIdxInv idx (⟨decide (st.length < idx), decide (st.length = idx), q, w, s⟩ :: st) := by
  refine ⟨by simp [hn, hinv.1], fun i hi => ?_⟩
  cases i with
  | zero => simp
  | succ j =>
    have hj : j < st.length := by simpa using hi
    simpa only [List.getElem_cons_succ, List.length_cons, Nat.add_sub_cancel,
      show st.length - (j + 1) = st.length - 1 - j by omega] using hinv.2 j hj

private theorem dhpsiEntryIdxInv_find?_isAt_none_iff {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) : (st.find? (·.isAt)).isNone ↔ st.length ≤ idx := by
  rw [Option.isNone_iff_eq_none, List.find?_eq_none]
  refine ⟨fun h => by_contra fun hlt => ?_, fun hle e he => ?_⟩
  · have hi : st.length - 1 - idx < st.length := by omega
    have hat : st[st.length - 1 - idx].isAt = true := by
      rw [(hinv.2 _ hi).1]
      exact decide_eq_true (by omega)
    simpa [hat] using h st[st.length - 1 - idx] (List.getElem_mem hi)
  · rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
    simp [(hinv.2 i hi).1, decide_eq_false (show st.length - 1 - i ≠ idx by omega)]

private theorem dhpsiEntryIdxInv_map_maskAt_eq {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) (hlen : st.length ≤ idx) : st.map dhpsiMaskAt = st :=
  List.ext_getElem (by simp) fun i hi _ => by
    have hf : st[i].isAt = false := by
      rw [(hinv.2 i (by simpa using hi)).1]
      exact decide_eq_false (by omega)
    simp [dhpsiMaskAt, hf]

/-- No entry in a valid chronological cache has both `isBefore` and `isAt` set. -/
theorem dhpsiEntryIdxInv_isBefore_not_isAt {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {e : DHPSIROEntry} (he : e ∈ st)
    (hb : e.isBefore = true) : e.isAt = false := by
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  have hlt : st.length - 1 - i < idx := of_decide_eq_true ((hinv.2 i hi).2.symm.trans hb)
  rw [(hinv.2 i hi).1]
  exact decide_eq_false (by omega)

/-- At most one entry in a valid chronological cache has `isAt = true`. -/
theorem dhpsiEntryIdxInv_isAt_unique {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {e₁ e₂ : DHPSIROEntry} (h₁ : e₁ ∈ st) (h₂ : e₂ ∈ st)
    (ha₁ : e₁.isAt = true) (ha₂ : e₂.isAt = true) : e₁ = e₂ := by
  rcases List.mem_iff_getElem.mp h₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.mem_iff_getElem.mp h₂ with ⟨i₂, hi₂, rfl⟩
  have hk₁ : st.length - 1 - i₁ = idx := of_decide_eq_true ((hinv.2 i₁ hi₁).1.symm.trans ha₁)
  have hk₂ : st.length - 1 - i₂ = idx := of_decide_eq_true ((hinv.2 i₂ hi₂).1.symm.trans ha₂)
  have : i₁ = i₂ := by omega
  subst this
  rfl

/-- Under `dhpsiEntryIdxInv`, the chronological query rank of `st[i].query` is
`st.length - 1 - i`. -/
theorem dhpsiQueryRank_eraseEntries_getElem {idx : ℕ} {st : List DHPSIROEntry}
    (hinv : dhpsiEntryIdxInv idx st) {i : ℕ} (hi : i < st.length) :
    dhpsiQueryRank (dhpsiEraseEntries st) st[i].query = st.length - 1 - i := by
  unfold dhpsiQueryRank dhpsiEraseEntries
  have hlen : (st.map fun e => (((), e.query), e.elemWord)).length = st.length := by simp
  have hr : st.length - 1 - i <
      (st.map fun e => (((), e.query), e.elemWord)).reverse.length := by
    rw [List.length_reverse, hlen]
    omega
  refine (List.findIdx_eq hr).mpr ⟨by simp [List.getElem_reverse, hlen, show
      st.length - 1 - (st.length - 1 - i) = i by omega], fun j hj => ?_⟩
  simp only [List.getElem_reverse, hlen, List.getElem_map]
  refine beq_false_of_ne fun hq => ?_
  have hidx : st.length - 1 - j < st.length := by omega
  have hqm : (st.map DHPSIROEntry.query)[st.length - 1 - j]'(by simp [hidx]) =
      (st.map DHPSIROEntry.query)[i]'(by simp [hi]) := by simpa using hq
  have := (hinv.1.getElem_inj_iff (i := st.length - 1 - j) (j := i)).mp hqm
  omega

/-- Membership in `st.map DHPSIROEntry.query` yields an index `i` witnessed by
`dhpsiFindEntry`. -/
theorem dhpsiEntryIdxInv_find?_query_getElem {st : List DHPSIROEntry}
    {q : List Bool} (hq : q ∈ st.map DHPSIROEntry.query) :
    ∃ (i : ℕ) (hi : i < st.length), dhpsiFindEntry st q = some st[i] ∧ st[i].query = q := by
  rcases List.mem_map.mp hq with ⟨e₀, he₀, rfl⟩
  have hsome : (dhpsiFindEntry st e₀.query).isSome :=
    List.find?_isSome.mpr ⟨e₀, he₀, beq_self_eq_true _⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨e, he⟩
  rcases List.mem_iff_getElem.mp (List.mem_of_find?_eq_some he) with ⟨i, hi, rfl⟩
  exact ⟨i, hi, he, beq_iff_eq.mp (List.find?_some (p := fun e : DHPSIROEntry =>
    e.query == e₀.query) he)⟩

private theorem dhpsiUnifiedOracle_entryIdxInv_step (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) (req : Unit × List Bool) (s : List DHPSIROEntry)
    (hs : dhpsiEntryIdxInv idx s) {a : List Bool} {s' : List DHPSIROEntry}
    (hm : (a, s') ∈ (dhpsiUnifiedOracle F d idx req s).support) : dhpsiEntryIdxInv idx s' := by
  simp only [dhpsiUnifiedOracle] at hm
  by_cases hf : (dhpsiFindEntry s req.2).isSome
  · simp only [hf, ↓reduceIte] at hm
    supp_cases hm
    exact hs
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hm
    supp_cases hm with ⟨t, rfl, rfl⟩
    exact dhpsiEntryIdxInv_cons hs fun hm' => by
      rcases List.mem_map.mp hm' with ⟨e, he, hqe⟩
      exact hf (List.find?_isSome.mpr ⟨e, he, beq_iff_eq.mpr hqe⟩)

/-- Running any oracle program under `dhpsiUnifiedOracle` preserves `dhpsiEntryIdxInv`,
`dhpsiFullScalarInv`, and entry membership. -/
theorem runWith_dhpsiUnifiedOracle_inv (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry)
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).support) :
    dhpsiEntryIdxInv idx st' ∧ dhpsiFullScalarInv F d st' ∧ ∀ e ∈ st, e ∈ st' :=
  ProbOracleComp.runWith_invariant (dhpsiUnifiedOracle F d idx)
    (fun st' => dhpsiEntryIdxInv idx st' ∧ dhpsiFullScalarInv F d st' ∧ ∀ e ∈ st, e ∈ st')
    (fun req s ⟨hi', hs', hsub⟩ a s' hres => by
      have hi'' := dhpsiUnifiedOracle_entryIdxInv_step F d idx req s hi' hres
      simp only [dhpsiUnifiedOracle] at hres
      by_cases hf : (dhpsiFindEntry s req.2).isSome
      · simp only [hf, ↓reduceIte] at hres
        supp_cases hres
        exact ⟨hi'', hs', hsub⟩
      · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hres
        supp_cases hres with ⟨t, rfl, rfl⟩
        exact ⟨hi'', fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ by simp) (hs' e),
          fun e he => List.mem_cons_of_mem _ (hsub e he)⟩)
    p st ⟨hi, hs, fun _ h => h⟩ r st' hm

/-- Running any oracle program under `dhpsiUnifiedOracle` preserves `dhpsiEntryIdxInv`. -/
theorem runWith_dhpsiUnifiedOracle_entryIdxInv (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (st : List DHPSIROEntry)
    (hi : dhpsiEntryIdxInv idx st) {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p st).support) :
    dhpsiEntryIdxInv idx st' :=
  ProbOracleComp.runWith_invariant (dhpsiUnifiedOracle F d idx) (dhpsiEntryIdxInv idx)
    (fun req s hs _ _ => dhpsiUnifiedOracle_entryIdxInv_step F d idx req s hs) p st hi r st' hm

/-- State-coupling distribution projecting a unified cache onto `(b, maskedCache)` for
`dhpsiExactOracle`. -/
@[expose] noncomputable def dhpsiRelate (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : List DHPSIROEntry) : PMF (ZMod (F.order d) × List DHPSIROEntry) :=
  match st.find? (·.isAt) with
  | some e => PMF.pure ((e.scalar : ZMod (F.order d)), st.map dhpsiMaskAt)
  | none => (PMF.uniformOfFintype (ZMod (F.order d))).map fun b => (b, st)

private theorem runWith_dhpsiExactOracle_prod (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (b : ZMod (F.order d))
    (s : List DHPSIROEntry) :
    ProbOracleComp.runWith (fun q (s' : ZMod (F.order d) × List DHPSIROEntry) =>
        (dhpsiExactOracle F d (F.encode d (s'.1 • F.generator d)) idx q s'.2).map
          fun z => (z.1, (s'.1, z.2))) p (b, s) =
      (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (b • F.generator d)) idx) p
        s).map fun (a, st) => (a, (b, st)) := by
  induction p using OracleComp.induction generalizing s with
  | pure a => simp [runWith_norm]
  | query_bind op cont ih =>
    rw [show PFunctor.FreeM.bind (OracleComp.query op) cont =
      (OracleComp.query op >>= cont) from rfl]
    cases op with
    | inl m =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_apply]
      exact congrArg (PMF.bind _) (funext fun x => ih x s)
    | inr q =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.map_bind, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun z => ih z.1 z.2)

private theorem runWith_dhpsiUnifiedOracle_step (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (idx : ℕ) (req : Unit × List Bool) (s : List DHPSIROEntry)
    (hs : dhpsiEntryIdxInv idx s) :
    ((dhpsiUnifiedOracle F d idx req s).bind fun (a, s') => (dhpsiRelate F d s').map (a, ·)) =
      (dhpsiRelate F d s).bind fun st' =>
        (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx req st'.2).map
          fun z => (z.1, (st'.1, z.2)) := by
  dsimp only [dhpsiUnifiedOracle, dhpsiRelate]
  by_cases hf : (dhpsiFindEntry s req.2).isSome
  · simp only [hf, ↓reduceIte, PMF.pure_bind]
    rcases hfind : s.find? (·.isAt) with _ | e <;> rw [hfind]
    · simp only [dhpsiExactOracle, hf, ↓reduceIte, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
    · simp only [dhpsiExactOracle, dhpsiMaskAt_isSome, dhpsiMaskAt_getD_elemWord, hf, ↓reduceIte,
        PMF.map, PMF.pure_bind, Function.comp_def]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
    rcases hfind : s.find? (·.isAt) with _ | e
    · have hle : s.length ≤ idx := (dhpsiEntryIdxInv_find?_isAt_none_iff hs).mp (by simp [hfind])
      by_cases hat : s.length = idx
      · rw [hfind]
        simp only [hat, decide_true, decide_false, lt_irrefl, List.find?_cons, Bool.false_eq_true,
          ↓reduceIte, dhpsiMaskAt, List.map_cons, dhpsiEntryIdxInv_map_maskAt_eq hs hle,
          ZMod.natCast_zmod_val, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          dhpsiExactOracle, hf]
      · have hlt : s.length < idx := Nat.lt_of_le_of_ne hle hat
        rw [hfind]
        simp only [hat, decide_false, hlt, decide_true, List.find?_cons, Bool.false_eq_true,
          ↓reduceIte, hfind, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
          dhpsiExactOracle, hf]
        rw [PMF.bind_comm]
    · have hlt_f : ¬ s.length ≤ idx := fun hle => by
        have := (dhpsiEntryIdxInv_find?_isAt_none_iff hs).mpr hle
        simp [hfind] at this
      have hne : s.length ≠ idx := by omega
      have hlt : ¬ s.length < idx := by omega
      rw [hfind]
      simp only [hne, decide_false, hlt, List.find?_cons, Bool.false_eq_true, ↓reduceIte, hfind,
        List.map_cons, dhpsiMaskAt, List.length_map, dhpsiExactOracle, dhpsiMaskAt_isSome, hf,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- State-coupling simulation between `dhpsiUnifiedOracle` and `dhpsiExactOracle`. -/
theorem runWith_dhpsiUnifiedOracle_to_exact_from (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (idx : ℕ) {α : Type} (p : FunctionOracleComp Unit α) (s₀ : List DHPSIROEntry)
    (hs₀ : dhpsiEntryIdxInv idx s₀) :
    ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) p s₀).bind fun (a, st) =>
        (dhpsiRelate F d st).map (a, ·)) =
      (dhpsiRelate F d s₀).bind fun st' =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx) p
          st'.2).map fun (a, st) => (a, (st'.1, st)) := by
  have hsim := ProbOracleComp.runWith_simulation_of_invariant (dhpsiUnifiedOracle F d idx)
    (fun q s' => (dhpsiExactOracle F d (F.encode d (s'.1 • F.generator d)) idx q s'.2).map
      fun z => (z.1, (s'.1, z.2)))
    (dhpsiRelate F d) (dhpsiEntryIdxInv idx)
    (fun req s hs _ _ => dhpsiUnifiedOracle_entryIdxInv_step F d idx req s hs)
    (runWith_dhpsiUnifiedOracle_step F d idx) p s₀ hs₀
  exact hsim.trans (congrArg (PMF.bind _) (funext fun ⟨b, st⟩ =>
    runWith_dhpsiExactOracle_prod F d idx p b st))

/-- Statistical closeness of `dhpsiPPTOracle` (`runState`) to `dhpsiExactOracle` (`runWith`). -/
theorem advantage_runState_dhpsiPPTOracle_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (vWord : List Bool) (idx : ℕ) {α : Type}
    (p : FunctionOracleComp Unit α) {q : ℕ} (hq : p.IsQueryBounded q)
    (st : List DHPSIROEntry) (k : α × List DHPSIROEntry → Game) :
    Game.advantage
      ((ProbComp.eval ((p.runState (dhpsiPPTOracle F ⟨n, d, vWord, idx⟩)).run st)).bind k)
      ((ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx) p st).bind k) ≤
      (q : ℝ≥0) / 2 ^ n := by
  rw [ProbOracleComp.eval_runState]
  induction hq generalizing st with
  | pure a q => simp [runWith_norm]
  | liftBind op cont q _ ih =>
    cases op with
    | inl m =>
      simp only [Sum.elim_inl, Nat.add_zero, ProbOracleComp.runWith, OracleComp.runWith_bind,
        OracleComp.runWith_query, OracleComp.sumHandler, pmf_norm]
      exact Game.advantage_bind_le_nnreal _ _ _ fun x => ih x st
    | inr r =>
      simp only [Sum.elim_inr]
      change Game.advantage
        ((ProbOracleComp.runWith
          (fun q s => ProbComp.eval (dhpsiPPTOracle F ⟨n, d, vWord, idx⟩ q s))
          (OracleComp.query (Sum.inr r) >>= cont) st).bind k)
        ((ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
          (OracleComp.query (Sum.inr r) >>= cont) st).bind k) ≤ ((q + 1 : ℕ) : ℝ≥0) / 2 ^ n
      simp only [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, PMF.bind_bind]
      dsimp only [dhpsiPPTOracle, dhpsiExactOracle]
      by_cases hf : (dhpsiFindEntry st r.2).isSome
      · simp only [hf, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
        exact (ih _ st).trans (by gcongr; exact Nat.le_succ q)
      · by_cases hat : st.length = idx
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_true,
            ProbComp.eval_pure, PMF.pure_bind]
          exact (ih _ _).trans (by gcongr; exact Nat.le_succ q)
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_false,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
          have hmid := F.advantage_bind_sampleExp_le n d fun t =>
            (ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
              (cont (F.encode d (t • F.generator d)))
              (⟨decide (st.length < idx), false, r.2, F.encode d (t • F.generator d), t.val⟩ ::
                st)).bind k
          let mid : Game := (ProbComp.eval (F.sampleExp n d)).bind fun r₀ =>
            (ProbOracleComp.runWith (dhpsiExactOracle F d vWord idx)
              (cont (F.encode d ((r₀ : ZMod (F.order d)) • F.generator d)))
              (⟨decide (st.length < idx), false, r.2,
                F.encode d ((r₀ : ZMod (F.order d)) • F.generator d),
                (r₀ : ZMod (F.order d)).val⟩ :: st)).bind k
          have hfirst : Game.advantage
              ((ProbComp.eval (F.sampleExp n d)).bind fun r₀ =>
                (ProbOracleComp.runWith
                  (fun q s => ProbComp.eval (dhpsiPPTOracle F ⟨n, d, vWord, idx⟩ q s))
                  (cont (dhpsiBlindWord F d (r₀ % F.order d) (F.encode d (F.generator d))))
                  (⟨decide (st.length < idx), false, r.2,
                    dhpsiBlindWord F d (r₀ % F.order d) (F.encode d (F.generator d)),
                    r₀ % F.order d⟩ :: st)).bind k) mid ≤ (q : ℝ≥0) / 2 ^ n :=
            Game.advantage_bind_le_nnreal _ _ _ fun r₀ => by
              have hblind : dhpsiBlindWord F d (r₀ % F.order d) (F.encode d (F.generator d)) =
                  F.encode d ((r₀ : ZMod (F.order d)) • F.generator d) := by
                rw [dhpsiBlindWord_encode, ZMod.natCast_mod]
              simpa only [hblind, ZMod.val_natCast] using ih _ _
          exact ((Game.advantage_triangle _ mid _).trans (add_le_add hfirst hmid)).trans_eq
            (by rw [← add_div, ← Nat.cast_add_one])

/-! ### Keep/rand builders, DDH reduction `dhpsiSpecToDDH`, and PPT certificate -/

/-- Builds keep-entry quadruples from the chronological cache `st` using `uWord` and `localExp`. -/
@[expose] def dhpsiBuildKeepEntries (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (uWord : List Bool) (localExp : ℕ) (xs : List (List Bool)) (st : List DHPSIROEntry) :
    List (List Bool × List Bool × List Bool × List Bool) :=
  xs.map fun q =>
    let e := (dhpsiFindEntry st q).getD ⟨false, false, q, [], 0⟩
    (q, e.elemWord, dhpsiBlindWord F d e.scalar uWord,
      dhpsiBlindWord F d (localExp * e.scalar) uWord)

@[fun_prop] private theorem computableInPolyTime_dhpsiBuildKeepEntries
    (F : DecodablePrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {d : γ → F.Desc} {uWord : γ → List Bool} {localExp : γ → ℕ}
    {xs : γ → List (List Bool)} {st : γ → List DHPSIROEntry}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hu : ComputableInPolyTime uWord encIn encBits)
    (hl : ComputableInPolyTime localExp encIn encNat)
    (hxs : ComputableInPolyTime xs encIn (encList encBits))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime
      (fun c => dhpsiBuildKeepEntries F (d c) (uWord c) (localExp c) (xs c) (st c))
      encIn encDHPSIKeepEntries := by
  polytime [dhpsiBuildKeepEntries]

@[fun_prop] private theorem computableInPolyTime_dhpsiHasAtInKeep {γ : Type}
    {encIn : γ ↪ List Bool} {xs : γ → List (List Bool)} {st : γ → List DHPSIROEntry}
    (hxs : ComputableInPolyTime xs encIn (encList encBits))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime (fun c => dhpsiHasAtInKeep (xs c) (st c)) encIn encBool := by
  polytime [dhpsiHasAtInKeep]

/-- PPT sampler producing blinded, target `wWord`, or fresh uniform words according to cache
rank. -/
@[expose] noncomputable def dhpsiBuildRandWord (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (uWord wWord : List Bool) (st : List DHPSIROEntry)
    (y : List Bool) : ProbComp (List Bool) :=
  if (dhpsiFindEntry st y).isSome then
    let e := dhpsiEntryD st y
    if e.isBefore then pure (dhpsiBlindWord F d e.scalar uWord)
    else if e.isAt then pure wWord
    else (fun r => dhpsiBlindWord F d r (F.encode d (F.generator d))) <$> F.sampleExp n d
  else (fun r => dhpsiBlindWord F d r (F.encode d (F.generator d))) <$> F.sampleExp n d

private theorem isPPTOn_dhpsiBuildRandWords (F : DecodablePrimeOrderGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {uWord wWord : γ → List Bool}
    {st : γ → List DHPSIROEntry} {xs : γ → List (List Bool)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hu : ComputableInPolyTime uWord encIn encBits)
    (hw : ComputableInPolyTime wWord encIn encBits)
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry))
    (hxs : ComputableInPolyTime xs encIn (encList encBits)) :
    IsPPTOn encIn (encList encBits)
      (fun c => (xs c).mapM (dhpsiBuildRandWord F (n c) (d c) (uWord c) (wWord c) (st c))) := by
  refine IsPPTOn.mapMWith (element := encBits) (output := encBits) ?_ hxs
  unfold dhpsiBuildRandWord
  have hsamp : IsPPTOn (encProd encIn encBits) encBits (fun p =>
      (fun r => dhpsiBlindWord F (d p.1) r (F.encode (d p.1) (F.generator (d p.1)))) <$>
        F.sampleExp (n p.1) (d p.1)) :=
    (F.isPPTOn_sampleExp (by polytime) (by polytime)).map_with (by polytime)
  exact IsPPTOn.cond (by polytime)
    (IsPPTOn.cond (by polytime) (by ppt) (IsPPTOn.cond (by polytime) (by ppt) hsamp)) hsamp

/-- Arguments passed into `dhpsiSpecAfterStage1` by the DDH reduction. -/
@[ext] structure DHPSIDDHArgs (Desc : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  groupParameters : Desc
  /-- Encoded DDH challenge element `u`. -/
  uWord : List Bool
  /-- Encoded DDH challenge element `v`. -/
  vWord : List Bool
  /-- Encoded DDH candidate shared element `w`. -/
  wWord : List Bool
  /-- Target chronological query index `idx`. -/
  idx : ℕ
  /-- Environment choice from Stage 1. -/
  choice : DHPSIChoice
  /-- Sampled local nonzero exponent. -/
  localExp : ℕ
  /-- Chronological cache produced by Stage 1. -/
  st1 : List DHPSIROEntry
  deriving DecidableEq

private enc_structure encDHPSIDDHArgs (Desc : Type) (encDesc : Desc ↪ List Bool) :
    DHPSIDDHArgs Desc where
  secParam : encUnary, groupParameters : encDesc, uWord : encBits, vWord : encBits,
  wWord : encBits, idx : encUnary, choice : encDHPSIChoice, localExp : encNat,
  st1 : (encList encDHPSIROEntry)

private theorem isOraclePPTOn_dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) :
    IsOraclePPTOn (encDHPSISetupInput F.encDesc) (encProd encDHPSIChoice encDHPSIHashPairs)
      (fun p : ℕ × F.Desc => dhpsiSpecStage1 F spec p.1 p.2) := by
  have hk := spec.hkeep_poly
  unfold dhpsiSpecStage1
  exact spec.henv.1.bind_with
    ((isOraclePPTOn_dhpsiQueryHashes (by polytime) (by polytime)).bind_with (by ppt))

/-- Replaces `st` with `[]` if `dhpsiPPTOracleInv` fails, ensuring a total PPT invariant. -/
@[expose] noncomputable def dhpsiGuardSt (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) : List DHPSIROEntry :=
  if dhpsiPPTOracleInv F caller st then st else []

@[fun_prop] private theorem computableInPolyTime_dhpsiGuardSt
    (F : DecodablePrimeOrderGroupFamily) {γ : Type} {encIn : γ ↪ List Bool}
    {caller : γ → DHPSIROCaller F.Desc} {st : γ → List DHPSIROEntry}
    (hc : ComputableInPolyTime caller encIn (encDHPSIROCaller F.Desc F.encDesc))
    (hst : ComputableInPolyTime st encIn (encList encDHPSIROEntry)) :
    ComputableInPolyTime (fun c => dhpsiGuardSt F (caller c) (st c))
      encIn (encList encDHPSIROEntry) := by
  polytime [dhpsiGuardSt]

private theorem dhpsiPPTOracleInv_guard (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry) :
    dhpsiPPTOracleInv F caller (dhpsiGuardSt F caller st) = true := by
  unfold dhpsiGuardSt
  split_ifs with h
  · exact h
  · simp [dhpsiPPTOracleInv]

/-- `dhpsiGuardSt` is the identity whenever `dhpsiPPTOracleInv` holds. -/
@[simp] theorem dhpsiGuardSt_of_inv (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (st : List DHPSIROEntry)
    (h : dhpsiPPTOracleInv F caller st = true) : dhpsiGuardSt F caller st = st := by
  simp [dhpsiGuardSt, h]

/-- Stage-2 and Stage-3 PPT computation of the DDH reduction `dhpsiSpecToDDH`. -/
@[expose] noncomputable def dhpsiSpecAfterStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (args : DHPSIDDHArgs F.Desc) : ProbComp Bool := do
  if dhpsiHasAtInKeep (spec.keepQueries args.choice) args.st1 then
    return false
  else
    let caller : DHPSIROCaller F.Desc :=
      ⟨args.secParam, args.groupParameters, args.vWord, args.idx⟩
    let st₁' := dhpsiGuardSt F caller args.st1
    let (_, st₂) ← ((dhpsiQueryHashes (dhpsiHashLen F args.groupParameters)
      (spec.randQueries args.choice)).runState (dhpsiPPTOracle F caller)).run st₁'
    let randWords ← (spec.randQueries args.choice).mapM
      (dhpsiBuildRandWord F args.secParam args.groupParameters args.uWord args.wWord st₂)
    let keepEntries := dhpsiBuildKeepEntries F args.groupParameters args.uWord args.localExp
      (spec.keepQueries args.choice) st₁'
    let gIn := spec.buildGuessInput
      ⟨args.secParam, args.groupParameters, args.choice, args.localExp, keepEntries, randWords⟩
    let (b, _) ← ((spec.env.guess gIn).runState (dhpsiPPTOracle F caller)).run
      (dhpsiGuardSt F caller st₂)
    return b

/-- DDH distinguisher implementing the 1-of-`Q` chronological hybrid reduction for `spec`. -/
@[expose] noncomputable def dhpsiSpecToDDH (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (Q : ℕ → ℕ) : F.DDHDistinguisher := fun n d u v w => do
  let idx ← ProbComp.sampleModIndex (n + (encNat (Q n)).length) (Q n)
  let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
  let ((choice, _), st₁) ←
    ((dhpsiSpecStage1 F spec n d).runState (dhpsiPPTOracle F caller)).run []
  let localExp ← F.sampleNonzeroExp n d
  dhpsiSpecAfterStage1 F spec
    ⟨n, d, F.encode d u, F.encode d v, F.encode d w, idx, choice, localExp, st₁⟩

private theorem isPPTOn_dhpsiSpecAfterStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) :
    IsPPTOn (encDHPSIDDHArgs F.Desc F.encDesc) encBool (dhpsiSpecAfterStage1 F spec) := by
  have hkeep := spec.hkeep_poly
  have hrand := spec.hrand_poly
  have hbuild := spec.hbuild_poly
  unfold dhpsiSpecAfterStage1
  refine IsPPTOn.cond (by polytime) (by ppt) ?_
  have hprog := isOraclePPTOn_dhpsiQueryHashes
    (ComputableInPolyTime.fst encUnary (encList encBits))
    (ComputableInPolyTime.snd encUnary (encList encBits))
  refine (isPPTOn_runState_dhpsiPPTOracle F hprog
    (toCaller := fun a : DHPSIDDHArgs F.Desc =>
      ⟨a.secParam, a.groupParameters, a.vWord, a.idx⟩)
    (prep := fun a : DHPSIDDHArgs F.Desc =>
      (dhpsiHashLen F a.groupParameters, spec.randQueries a.choice))
    (init := fun a : DHPSIDDHArgs F.Desc =>
      dhpsiGuardSt F ⟨a.secParam, a.groupParameters, a.vWord, a.idx⟩ a.st1)
    (by polytime) (by polytime) (by polytime)
    (fun a => dhpsiPPTOracleInv_guard F _ a.st1)).bind_with ?_
  refine (isPPTOn_dhpsiBuildRandWords F (by polytime) (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime)).bind_with ?_
  refine ((isPPTOn_runState_dhpsiPPTOracle F spec.henv.2
    (toCaller := fun c => ⟨c.1.1.secParam, c.1.1.groupParameters, c.1.1.vWord, c.1.1.idx⟩)
    (prep := fun c => spec.buildGuessInput ⟨c.1.1.secParam, c.1.1.groupParameters, c.1.1.choice,
      c.1.1.localExp, dhpsiBuildKeepEntries F c.1.1.groupParameters c.1.1.uWord c.1.1.localExp
        (spec.keepQueries c.1.1.choice)
        (dhpsiGuardSt F ⟨c.1.1.secParam, c.1.1.groupParameters, c.1.1.vWord, c.1.1.idx⟩
          c.1.1.st1), c.2⟩)
    (init := fun c =>
      dhpsiGuardSt F ⟨c.1.1.secParam, c.1.1.groupParameters, c.1.1.vWord, c.1.1.idx⟩ c.1.2.2)
    (by polytime) (by polytime) (by polytime)
    (fun c => dhpsiPPTOracleInv_guard F _ c.1.2.2)).map_with
      (f := fun _ (res : Bool × List DHPSIROEntry) => res.1) (by polytime)).congr fun _ => by
        simp only [map_eq_bind_pure_comp, Function.comp_def]

attribute [local fun_prop] PrimeOrderGroupFamily.encDDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encDDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encDDHInput_leftPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_rightPublic_polyTime
  PrimeOrderGroupFamily.encDDHInput_candidateShared_polyTime

/-- The DDH distinguisher `dhpsiSpecToDDH` is strict PPT whenever `Q` is unary polytime. -/
theorem isPPT_dhpsiSpecToDDH (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {Q : ℕ → ℕ}
    (hQ : ComputableInPolyTime Q encUnary encUnary) :
    (dhpsiSpecToDDH F spec Q).IsPPT := by
  unfold PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith dhpsiSpecToDDH
  refine (isPPTOn_sampleModIndex (by polytime) (by polytime)).bind_with ?_
  refine (isPPTOn_runState_dhpsiPPTOracle F (isOraclePPTOn_dhpsiSpecStage1 F spec)
    (toCaller := fun p : F.DDHInput × ℕ =>
      ⟨p.1.secParam, p.1.groupParameters, F.encode p.1.groupParameters p.1.rightPublic, p.2⟩)
    (prep := fun p : F.DDHInput × ℕ => (p.1.secParam, p.1.groupParameters))
    (by polytime) (by polytime) (.const []) (fun _ => rfl)).bind_with ?_
  refine (F.isPPTOn_sampleNonzeroExp (by polytime) (by polytime)).bind_with ?_
  exact (isPPTOn_dhpsiSpecAfterStage1 F spec).preprocess (by polytime)

/-- Polynomial oracle-query bound for `dhpsiSpecStage1`. -/
theorem query_bounds_dhpsiSpecStage1 (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) :
    ∃ c k : ℕ, ∀ (n : ℕ) (d : F.Desc),
      (dhpsiSpecStage1 F spec n d).IsQueryBounded
        (c * ((encDHPSISetupInput F.encDesc (n, d)).length + 1) ^ k) := by
  obtain ⟨c, k, hqb⟩ := (isOraclePPTOn_dhpsiSpecStage1 F spec).query_bounds
  exact ⟨c, k, fun n d => (hqb (n, d)).1⟩

end Cslib.Crypto.Protocols.DHPSI
