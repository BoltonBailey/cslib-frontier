/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Game
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString.List -- shake: keep
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Real/ideal Chou–Orlandi ROM games, universal simulator `coSim`, and step API

Defines the standalone word-level real-world and ideal-world ROM sender-privacy experiments for
Chou–Orlandi 1-out-of-2 oblivious transfer (`CORealState`, `coIdealOTHandler`, `coSenderIdealGame`,
`coRealHandler`, `coSenderRealGame`, `COSenderPrivacy`), the universal strict oracle-PPT simulator
`coSim`, and the shared `coLookup` / `coPendHit` / `coSimJointHandler` step API used by the hybrid
and extraction proofs.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CORealState`, `coIdealOTHandler`,
  `coSenderIdealGame`, `coRealHandler`, `coSenderRealGame`, `COSenderPrivacy`: real-world and
  ideal-world ROM sender-privacy games.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSim`, `COSimState`, `coLookup`, `coPendHit`,
  `coSimJointHandler`: universal strict oracle-PPT simulator, cache lookup, pending-slot matcher,
  and composed simulator-plus-ideal-OT handler.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_coSim`: uniform strict oracle-PPT
  certificate for `coSim`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_runState_coSim`,
  `coSimJointHandler_ro_some`,
  `coSimJointHandler_ro_fresh`, `coSimJointHandler_ro_hit`, `coSimJointHandler_ot_used`,
  `coSimJointHandler_ot_invalid`, `coSimJointHandler_ot_none_none`,
  `coSimJointHandler_ot_none_some`, `coSimJointHandler_ot_some_none`,
  `coSimJointHandler_ot_some_some`: folding and canonical step equations for `coSimJointHandler`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderKey_ne_of_ne_zero`,
  `wordSub_coSenderKey_eq`: Diffie–Hellman key distinctness and `wordSub` extraction identity.

## References

* [ChouOrlandi2015] T. Chou and C. Orlandi, *The Simplest Protocol for Oblivious Transfer*,
  LATINCRYPT 2015.
-/

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.BellareMicaliOT PrimeOrderGroupFamily
open scoped NNReal ENNReal

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

public section

/-! ### Real-world and ideal-world ROM sender privacy games -/

/-- Encoding of a Chou–Orlandi lazy random-oracle cache mapping bit-string queries to digests. -/
private abbrev encCOROCache : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- State of the real-world ROM sender-privacy challenger: shared lazy random-oracle cache and a
flag recording whether the single OT ciphertext query has already been answered. -/
structure CORealState where
  /-- Cached random-oracle entries `(query, digest)`. -/
  roCache : List (List Bool × List Bool)
  /-- Whether the single OT encryption call has already occurred. -/
  otUsed : Bool

/-- Single-query ideal 1-out-of-2 OT oracle: answers the first query `[true]` with `m₁` (and any
other word with `m₀`), then returns `[]` on all subsequent calls. -/
@[expose] noncomputable def coIdealOTHandler (m0 m1 : List Bool) (req : Unit × List Bool)
    (used : Bool) : ProbComp (List Bool × Bool) :=
  -- Treat only the canonical encoding `[true]` as choice 1.
  if used then pure ([], true)
  else pure (if req.2 == [true] then m1 else m0, true)

/-- Ideal-world ROM sender-privacy game: message pair `(m₀, m₁) ← gen n d` is placed behind the
single-query ideal OT oracle `coIdealOTHandler`, and simulator `sim n d` interacts only with it. -/
@[expose] noncomputable def coSenderIdealGame {Desc : Type} (setup : ℕ → PMF Desc)
    (gen : ℕ → Desc → ProbComp (List Bool × List Bool))
    (sim : ℕ → Desc → FunctionOracleComp Unit Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let msgs ← gen n d
    let res ← (ProbOracleComp.runState (sim n d)
      (coIdealOTHandler msgs.1 msgs.2)).run false
    return res.1

/-- Real-world oracle handler for a malicious receiver with channel `false` (OT message `B`) and
channel `true` (lazy random oracle `H`). -/
@[expose] noncomputable def coRealHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (state : CORealState) :
    ProbComp (List Bool × CORealState) :=
  if req.1 then do
    let res ← coLazyROHandler msgLen ((), req.2) state.roCache
    return (res.1, ⟨res.2, state.otUsed⟩)
  else if state.otUsed then
    return ([], state)
  else do
    let otRes ← (ProbOracleComp.runState
      (F.coSenderEncOracle msgLen d keys m0 m1 req.2) (coLazyROHandler msgLen)).run state.roCache
    return (encSilentOption encCOCiphertextPair otRes.1, ⟨otRes.2, true⟩)

/-- Real-world ROM sender-privacy game for group setup `setup`, message length `msgLen`,
message-pair sampler `gen`, and malicious oracle receiver `R`. -/
@[expose] noncomputable def coSenderRealGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let msgs ← gen n d
    let keys ← F.coSetupProb n d
    let res ← (ProbOracleComp.runState
      (R n (encProd F.encDesc encBits (d, keys.publicKey)))
      (F.coRealHandler (msgLen n) d keys msgs.1 msgs.2)).run ⟨[], false⟩
    return res.1

/-- **Single-instance, `Bool`-output, PPT-sampled-input ROM sender privacy** for Chou–Orlandi OT:
for every uniform oracle-PPT malicious receiver `R` outputting a single `Bool` (with no auxiliary
input `z` and no separate post-simulator distinguisher `D`, so any distinguisher must be folded into
`R`, placing `∃ sim` after `D`), there exists a uniform oracle-PPT simulator `sim` making only
`Unit`-indexed ideal OT queries such that for every uniform strict-PPT message-pair sampler `gen`
(`IsPPTOn`, used by `isPPTOn_coToSqDH` for the uniform `CDH` reduction) returning `msgLen n`-bit
pairs, `coSenderIdealGame` is computationally indistinguishable from `coSenderRealGame` (whose
`coSenderEncOracle` hashes `k_i` alone rather than `(A, B, k_i)`). -/
@[expose] def COSenderPrivacy (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) : Prop :=
  ∀ (R : ℕ → List Bool → FunctionOracleComp Bool Bool),
    IsOraclePPT encBool R →
    ∃ sim : ℕ → F.Desc → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encProd encUnary F.encDesc) encBool (fun p => sim p.1 p.2) ∧
      ∀ (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)),
        IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits) (fun p => gen p.1 p.2) →
        (∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
          m.1.length = msgLen n ∧ m.2.length = msgLen n) →
        Negligible fun n =>
          Game.advantage (F.coSenderRealGame setup msgLen gen R n)
            (coSenderIdealGame setup gen sim n)

/-! ### Simulator state, cache lookup, and pending-slot matching -/

/-- Internal state of the universal Chou–Orlandi ROM simulator `coSim`. -/
structure COSimState where
  /-- Lazy random-oracle cache `(query, digest)`. -/
  roCache : List (List Bool × List Bool)
  /-- Whether the single OT encryption query has occurred. -/
  otUsed : Bool
  /-- Pending unqueried key-ciphertext slot for choice `0`, if any. -/
  pend0 : Option (List Bool × List Bool)
  /-- Pending unqueried key-ciphertext slot for choice `1`, if any. -/
  pend1 : Option (List Bool × List Bool)
  /-- Whether the simulator has already queried the ideal OT oracle. -/
  otQueried : Bool

private enc_structure encCOSimState : COSimState where
  roCache : encCOROCache,
  otUsed : encBool,
  pend0 : (encSilentOption (encProd encBits encBits)),
  pend1 : (encSilentOption (encProd encBits encBits)),
  otQueried : encBool

/-- First cached digest for word `w` in an association-list RO cache. -/
@[expose] def coLookup (cache : List (List Bool × List Bool)) (w : List Bool) :
    Option (List Bool) :=
  (cache.find? (fun entry => entry.1 == w)).map Prod.snd

/-- Looking up any word in the empty cache returns `none`. -/
@[simp]
theorem coLookup_nil (w : List Bool) : coLookup [] w = none := rfl

/-- Functional update law for prepending `(w, ans)` to a cache. -/
theorem coLookup_cons (w ans : List Bool) (cache : List (List Bool × List Bool)) :
    coLookup ((w, ans) :: cache) = Function.update (coLookup cache) w (some ans) := by
  funext x
  unfold coLookup
  by_cases hx : x = w
  · subst hx; simp
  · simp [List.find?, beq_false_of_ne (Ne.symm hx), Function.update, hx]

/-- Looking up the newly prepended key returns its digest. -/
@[simp]
theorem coLookup_cons_self (w ans : List Bool) (cache : List (List Bool × List Bool)) :
    coLookup ((w, ans) :: cache) w = some ans := by
  simp [coLookup_cons]

/-- Looking up a key distinct from the newly prepended key ignores the head entry. -/
theorem coLookup_cons_of_ne {w x : List Bool} (h : x ≠ w) (ans : List Bool)
    (cache : List (List Bool × List Bool)) :
    coLookup ((w, ans) :: cache) x = coLookup cache x := by
  simp [coLookup_cons, h]

/-- `coLookup cache w` is `some` iff `w` appears among cached keys. -/
theorem coLookup_isSome_iff_mem_map_fst (cache : List (List Bool × List Bool)) (w : List Bool) :
    (coLookup cache w).isSome = true ↔ w ∈ cache.map Prod.fst := by
  induction cache with
  | nil => simp
  | cons hd tl ih =>
    by_cases heq : hd.1 = w
    · simp [coLookup, heq]
    · simp [coLookup, beq_false_of_ne heq, Ne.symm heq]

/-- `coLookup cache w` is `none` iff `w` does not appear among cached keys. -/
theorem coLookup_none_iff_not_mem_map_fst (cache : List (List Bool × List Bool)) (w : List Bool) :
    coLookup cache w = none ↔ w ∉ cache.map Prod.fst := by
  rw [← Option.not_isSome_iff_eq_none, Bool.not_eq_true, ← Bool.not_eq_true,
    coLookup_isSome_iff_mem_map_fst]

/-- Prepending a new entry to an RO cache preserves membership of previously cached keys. -/
theorem coLookup_isSome_cons_of_isSome {cache : List (List Bool × List Bool)} {k w ans : List Bool}
    (h : (coLookup cache k).isSome = true) :
    (coLookup ((w, ans) :: cache) k).isSome = true := by
  rw [coLookup_isSome_iff_mem_map_fst] at h ⊢; exact List.mem_cons_of_mem w h

/-- Polynomial-time computability of `coLookup`. -/
@[fun_prop]
theorem computableInPolyTime_coLookup {α : Type} {enc : α ↪ List Bool}
    {cache : α → List (List Bool × List Bool)} {w : α → List Bool}
    (hc : ComputableInPolyTime cache enc (encList (encProd encBits encBits)))
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => coLookup (cache a) (w a)) enc (encOption encBits) := by
  unfold coLookup
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun a (entry : List Bool × List Bool) => entry.1 == w a) hc (by fun_prop)
  fun_prop

/-- Check whether `w` matches a pending OT slot in `s`, returning `(choiceBit, ct)` with priority
given to `pend0`. -/
@[expose] def coPendHit (s : COSimState) (w : List Bool) : Option (Bool × List Bool) :=
  (s.pend0.filter (fun p => w == p.1)).map (fun p => (false, p.2)) <|>
    (s.pend1.filter (fun p => w == p.1)).map (fun p => (true, p.2))

/-- When neither pending slot is populated, `coPendHit` returns `none`. -/
@[simp]
theorem coPendHit_of_none (ro : List (List Bool × List Bool)) (u q : Bool) (w : List Bool) :
    coPendHit ⟨ro, u, none, none, q⟩ w = none := rfl

/-- `coPendHit s w` is `none` iff `w` disagrees with the keys of both pending slots. -/
theorem coPendHit_eq_none_iff (s : COSimState) (w : List Bool) :
    coPendHit s w = none ↔
      (∀ p0, s.pend0 = some p0 → w ≠ p0.1) ∧ (∀ p1, s.pend1 = some p1 → w ≠ p1.1) := by
  rcases s with ⟨_, _, _ | ⟨k0, c0⟩, _ | ⟨k1, c1⟩, _⟩ <;> simp [coPendHit]

/-- `coPendHit s w = some (false, ct)` iff `s.pend0 = some (w, ct)`. -/
theorem coPendHit_eq_some_false_iff (s : COSimState) (w ct : List Bool) :
    coPendHit s w = some (false, ct) ↔ s.pend0 = some (w, ct) := by
  rcases s with ⟨_, _, _ | ⟨k0, c0⟩, _ | ⟨k1, c1⟩, _⟩ <;> simp [coPendHit]

/-- `coPendHit s w = some (true, ct)` iff `w` misses `s.pend0` and matches `s.pend1 = some (w, ct)`.
-/
theorem coPendHit_eq_some_true_iff (s : COSimState) (w ct : List Bool) :
    coPendHit s w = some (true, ct) ↔
      (∀ p0, s.pend0 = some p0 → w ≠ p0.1) ∧ s.pend1 = some (w, ct) := by
  rcases s with ⟨_, _, _ | ⟨k0, c0⟩, _ | ⟨k1, c1⟩, _⟩ <;> simp [coPendHit]

/-- Matching `pend0` immediately produces `some (false, ct)`. -/
theorem coPendHit_of_pend0 {s : COSimState} {w ct : List Bool} (h : s.pend0 = some (w, ct)) :
    coPendHit s w = some (false, ct) :=
  (coPendHit_eq_some_false_iff s w ct).mpr h

/-- Missing `pend0` and matching `pend1` produces `some (true, ct)`. -/
theorem coPendHit_of_pend1 {s : COSimState} {w ct : List Bool}
    (h0 : ∀ p0, s.pend0 = some p0 → w ≠ p0.1) (h1 : s.pend1 = some (w, ct)) :
    coPendHit s w = some (true, ct) :=
  (coPendHit_eq_some_true_iff s w ct).mpr ⟨h0, h1⟩

/-! ### Universal oracle-PPT simulator `coSim` -/

private def simQueryOT (msgLen : ℕ) (c : Bool) : FunctionOracleComp Unit (List Bool) :=
  List.take msgLen <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), if c then [true] else [])

private noncomputable def liftSampleBits (w : ℕ) : FunctionOracleComp Unit (List Bool) :=
  ProbOracleComp.sample (Cslib.BitString.sampleList w)

private noncomputable def coSimROFresh (msgLen : ℕ) (w : List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) := do
  let ans ← liftSampleBits msgLen
  return (ans, { state with roCache := (w, ans) :: state.roCache })

private noncomputable def coSimROQueryPend (msgLen : ℕ) (w : List Bool) (state : COSimState)
    (c : Bool) (ct : List Bool) (p0 p1 : Option (List Bool × List Bool)) :
    FunctionOracleComp Unit (List Bool × COSimState) := do
  let mc ← simQueryOT msgLen c
  let ans := Cslib.BitString.listXor msgLen [ct, mc]
  return (ans, ⟨(w, ans) :: state.roCache, state.otUsed, p0, p1, true⟩)

private noncomputable def coSimROStep (msgLen : ℕ) (w : List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) :=
  (coLookup state.roCache w).elim
    (if state.otUsed && !state.otQueried then
      state.pend0.elim
        (state.pend1.elim (coSimROFresh msgLen w state)
          (fun p1 => if w == p1.1 then
            coSimROQueryPend msgLen w state true p1.2 none none
          else coSimROFresh msgLen w state))
        (fun p0 => if w == p0.1 then
          coSimROQueryPend msgLen w state false p0.2 none state.pend1
        else
          state.pend1.elim (coSimROFresh msgLen w state)
            (fun p1 => if w == p1.1 then
              coSimROQueryPend msgLen w state true p1.2 state.pend0 none
            else coSimROFresh msgLen w state))
    else coSimROFresh msgLen w state)
    (fun ans => pure (ans, state))

private theorem coSimROStep_of_lookup_some {msgLen : ℕ} {w ans : List Bool} {s : COSimState}
    (hl : coLookup s.roCache w = some ans) :
    coSimROStep msgLen w s = pure (ans, s) := by
  simp [coSimROStep, hl]

private theorem coSimROStep_eq_of_lookup_none (msgLen : ℕ) (w : List Bool) (s : COSimState)
    (hl : coLookup s.roCache w = none) :
    coSimROStep msgLen w s =
      if s.otUsed && !s.otQueried then
        match coPendHit s w with
        | some (false, ct) => coSimROQueryPend msgLen w s false ct none s.pend1
        | some (true, ct) => coSimROQueryPend msgLen w s true ct s.pend0 none
        | none => coSimROFresh msgLen w s
      else coSimROFresh msgLen w s := by
  unfold coSimROStep coPendHit
  rw [hl, Option.elim_none]
  split_ifs with hcond
  · cases h0 : s.pend0 <;> cases h1 : s.pend1 <;> simp [Option.filter]
    · split_ifs <;> rfl
    · split_ifs <;> rfl
    · split_ifs <;> rfl
  · rfl

/-- Canonical bit-string encoding of a ciphertext pair `(ct₀, ct₁)`. -/
@[expose] def coSimEncCt (ct0 ct1 : List Bool) : List Bool :=
  encSilentOption encCOCiphertextPair (some ⟨ct0, ct1⟩)

/-- Polynomial-time computability of `coSimEncCt`. -/
@[fun_prop]
theorem computableInPolyTime_coSimEncCt {α : Type} {enc : α ↪ List Bool}
    {ct0 ct1 : α → List Bool}
    (h0 : ComputableInPolyTime ct0 enc encBits)
    (h1 : ComputableInPolyTime ct1 enc encBits) :
    ComputableInPolyTime (fun a => coSimEncCt (ct0 a) (ct1 a)) enc encBits := by
  unfold coSimEncCt
  exact (ComputableInPolyTime.optionSome encCOCiphertextPair |>.comp (by fun_prop)).encoding_comp

private noncomputable def coSimOTFresh (msgLen : ℕ) (k0 k1 : List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) := do
  let ct0 ← liftSampleBits msgLen
  let ct1 ← liftSampleBits msgLen
  return (coSimEncCt ct0 ct1,
    ⟨state.roCache, true, some (k0, ct0), some (k1, ct1), false⟩)

private noncomputable def coSimOTPend (choose1 : Bool) (msgLen : ℕ) (kFresh eKnown : List Bool)
    (state : COSimState) : FunctionOracleComp Unit (List Bool × COSimState) := do
  let m ← simQueryOT msgLen choose1
  let ctFresh ← liftSampleBits msgLen
  let ctKnown := Cslib.BitString.listXor msgLen [eKnown, m]
  return (coSimEncCt (if choose1 then ctFresh else ctKnown) (if choose1 then ctKnown else ctFresh),
    ⟨state.roCache, true, if choose1 then some (kFresh, ctFresh) else none,
      if choose1 then none else some (kFresh, ctFresh), true⟩)

private noncomputable def coSimOTBothCached (msgLen : ℕ) (e0 e1 : List Bool)
    (state : COSimState) : FunctionOracleComp Unit (List Bool × COSimState) := do
  let m0 ← simQueryOT msgLen false
  let ct0 := Cslib.BitString.listXor msgLen [e0, m0]
  let ct1 := Cslib.BitString.listXor msgLen [e1, []]
  return (coSimEncCt ct0 ct1, ⟨state.roCache, true, none, none, true⟩)

private noncomputable def coSimOTStep (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (msgWord : List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) :=
  if state.otUsed then
    pure ([], state)
  else if F.isElem (d, msgWord) then
    let a := ofBits keys.secretKey
    let k0 := F.smul (d, a, msgWord)
    let k1 := F.smul (d, a, F.wordSub d msgWord keys.publicKey)
    (coLookup state.roCache k0).elim
      ((coLookup state.roCache k1).elim
        (coSimOTFresh msgLen k0 k1 state)
        (fun e1 => coSimOTPend true msgLen k0 e1 state))
      (fun e0 =>
        (coLookup state.roCache k1).elim
          (coSimOTPend false msgLen k1 e0 state)
          (fun e1 => coSimOTBothCached msgLen e0 e1 state))
  else
    pure ([], ⟨state.roCache, true, none, none, state.otQueried⟩)

private noncomputable def coSimStep (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (req : Bool × List Bool) (state : COSimState) :
    FunctionOracleComp Unit (List Bool × COSimState) :=
  if req.1 then coSimROStep msgLen req.2 state
  else F.coSimOTStep msgLen d keys req.2 state

/-- Universal ROM simulator for malicious Chou–Orlandi receivers `R`. -/
noncomputable def coSim (msgLen : ℕ → ℕ)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) (d : F.Desc) :
    FunctionOracleComp Unit Bool := do
  let keys ← ProbOracleComp.sample (F.coSetupProb n d)
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (F.coSimStep (msgLen n) d keys))
    (R n (encProd F.encDesc encBits (d, keys.publicKey)))).run ⟨[], false, none, none, false⟩
  return res.1

/-! ### Strict oracle-PPT certificate for `coSim` -/

private abbrev SimCaller (F : DecodablePrimeOrderGroupFamily) := (ℕ × F.Desc) × COKeyPair

private abbrev encSimCaller (F : DecodablePrimeOrderGroupFamily) :
    SimCaller F ↪ List Bool :=
  encProd (encProd encUnary F.encDesc) encCOKeyPair

private theorem isOraclePPTOn_coSimStep {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    IsOraclePPTOn (encHandlerCall (encSimCaller F) encBool encCOSimState)
      (encProd encBits encCOSimState)
      (fun ⟨⟨⟨n, d⟩, keys⟩, req, state⟩ => F.coSimStep (msgLen n) d keys req state) := by
  unfold coSimStep coSimROStep coSimROFresh coSimROQueryPend coSimOTStep coSimOTFresh
    coSimOTPend coSimOTBothCached simQueryOT liftSampleBits
  realize_ppt

private theorem encCOSimState_length_eq (s : COSimState) :
    (encCOSimState s).length =
      2 * (encList (encProd encBits encBits) s.roCache).length +
        2 * (encSilentOption (encProd encBits encBits) s.pend0).length +
        2 * (encSilentOption (encProd encBits encBits) s.pend1).length + 7 := by
  rcases s with ⟨c, u, p0, p1, q⟩
  enc_len [encCOSimState_apply, encCOROCache]

private theorem length_mem_support_liftSampleBits {w : ℕ} {ans : List Bool}
    (h : ans ∈ OracleComp.support (liftSampleBits w)) : ans.length = w := by
  obtain ⟨_, _, _, hpmf⟩ := ProbOracleComp.mem_support_iff_exists.mp h
  simp only [liftSampleBits, ProbOracleComp.run_interpret_sample,
    BitString.eval_sampleList, _root_.PMF.mem_support_map_iff] at hpmf
  rcases hpmf with ⟨_, y, hy, heq⟩
  obtain rfl := congrArg Prod.fst heq
  exact BitString.length_of_mem_support_uniformList hy

private noncomputable def coSimGrowthAt (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (w : List Bool) : ℕ :=
  let k0 := F.smul (d, ofBits keys.secretKey, w)
  let k1 := F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)
  2 * (2 * (2 * w.length + 2 + msgLen) + 2) +
    2 * (2 * k0.length + 2 + msgLen + 1) +
    2 * (2 * k1.length + 2 + msgLen + 1)

private theorem encSimStateGrowth {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair} {w : List Bool}
    {s s' : COSimState}
    (hrc : s'.roCache = s.roCache ∨
      ∃ ans, ans.length = msgLen ∧ s'.roCache = (w, ans) :: s.roCache := by exact Or.inl rfl)
    (hp0 : s'.pend0 = s.pend0 ∨ s'.pend0 = none ∨
      ∃ ct0, ct0.length = msgLen ∧
        s'.pend0 = some (F.smul (d, ofBits keys.secretKey, w), ct0) := by exact Or.inl rfl)
    (hp1 : s'.pend1 = s.pend1 ∨ s'.pend1 = none ∨
      ∃ ct1, ct1.length = msgLen ∧
        s'.pend1 = some (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey), ct1) :=
      by exact Or.inl rfl) :
    (encCOSimState s').length ≤ (encCOSimState s).length + F.coSimGrowthAt msgLen d keys w := by
  have hopt {k : List Bool} {o o' : Option (List Bool × List Bool)}
      (h : o' = o ∨ o' = none ∨ ∃ ct, ct.length = msgLen ∧ o' = some (k, ct)) :
      (encSilentOption (encProd encBits encBits) o').length ≤
        (encSilentOption (encProd encBits encBits) o).length + (2 * k.length + 2 + msgLen + 1) := by
    rcases h with rfl | rfl | ⟨ct, hct, rfl⟩
    · omega
    · simp only [encSilentOption_none, List.length_nil, Nat.zero_le]
    · rw [encSilentOption_some]; enc_len [encProd_apply]
  have hcache : (encList (encProd encBits encBits) s'.roCache).length ≤
      (encList (encProd encBits encBits) s.roCache).length +
        2 * (2 * w.length + 1 + msgLen) + 1 := by
    rcases hrc with heq | ⟨ans, hans, heq⟩
    · rw [heq]; omega
    · rw [heq]; enc_len [encList_cons, encProd_apply]
  have h0 := hopt hp0; have h1 := hopt hp1
  dsimp only [coSimGrowthAt]
  rw [encCOSimState_length_eq, encCOSimState_length_eq]; omega

private theorem coSimStep_preserve {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair}
    {req : Bool × List Bool} {state : COSimState} {result : List Bool × COSimState}
    (hres : result ∈ OracleComp.support (F.coSimStep msgLen d keys req state)) :
    (encCOSimState result.2).length ≤
      (encCOSimState state).length + F.coSimGrowthAt msgLen d keys req.2 := by
  unfold coSimStep at hres
  by_cases hro : req.1
  · simp only [hro, ↓reduceIte] at hres
    cases hl : coLookup state.roCache req.2 with
    | some _ =>
      rw [coSimROStep_of_lookup_some hl] at hres; supp_cases hres; exact F.encSimStateGrowth
    | none =>
      rw [coSimROStep_eq_of_lookup_none msgLen req.2 state hl] at hres
      have hfresh (h : result ∈ OracleComp.support (coSimROFresh msgLen req.2 state)) :
          (encCOSimState result.2).length ≤
            (encCOSimState state).length + F.coSimGrowthAt msgLen d keys req.2 := by
        unfold coSimROFresh at h; supp_cases h with ⟨ans, hmem, rfl⟩
        exact F.encSimStateGrowth (hrc := Or.inr ⟨ans, length_mem_support_liftSampleBits hmem, rfl⟩)
      split_ifs at hres
      · cases hp : coPendHit state req.2 with
        | none => exact hfresh (by simpa [hp] using hres)
        | some p =>
          rcases p with ⟨_ | _, ct⟩ <;> simp only [hp, coSimROQueryPend] at hres <;> supp_cases hres
          · exact F.encSimStateGrowth (hrc := Or.inr ⟨_, BitString.length_listXor _ _, rfl⟩)
              (hp0 := Or.inr (Or.inl rfl))
          · exact F.encSimStateGrowth (hrc := Or.inr ⟨_, BitString.length_listXor _ _, rfl⟩)
              (hp1 := Or.inr (Or.inl rfl))
      · exact hfresh hres
  · simp only [hro, Bool.false_eq_true, ↓reduceIte, coSimOTStep] at hres
    split_ifs at hres
    · supp_cases hres; exact F.encSimStateGrowth
    · cases hl0 : coLookup state.roCache (F.smul (d, ofBits keys.secretKey, req.2)) <;>
        cases hl1 : coLookup state.roCache
          (F.smul (d, ofBits keys.secretKey, F.wordSub d req.2 keys.publicKey)) <;>
        simp only [hl0, hl1, Option.elim_none, Option.elim_some, coSimOTFresh, coSimOTPend,
          coSimOTBothCached, ite_true, Bool.false_eq_true, ite_false] at hres
      · supp_cases hres with ⟨ct0, hmem0, ct1, hmem1, rfl⟩
        exact F.encSimStateGrowth
          (hp0 := Or.inr (Or.inr ⟨ct0, length_mem_support_liftSampleBits hmem0, rfl⟩))
          (hp1 := Or.inr (Or.inr ⟨ct1, length_mem_support_liftSampleBits hmem1, rfl⟩))
      · supp_cases hres with ⟨_, _, ct0, hmem0, rfl⟩
        exact F.encSimStateGrowth
          (hp0 := Or.inr (Or.inr ⟨ct0, length_mem_support_liftSampleBits hmem0, rfl⟩))
          (hp1 := Or.inr (Or.inl rfl))
      · supp_cases hres with ⟨_, _, ct1, hmem1, rfl⟩
        exact F.encSimStateGrowth (hp0 := Or.inr (Or.inl rfl))
          (hp1 := Or.inr (Or.inr ⟨ct1, length_mem_support_liftSampleBits hmem1, rfl⟩))
      · supp_cases hres
        exact F.encSimStateGrowth (hp0 := Or.inr (Or.inl rfl)) (hp1 := Or.inr (Or.inl rfl))
    · supp_cases hres
      exact F.encSimStateGrowth (hp0 := Or.inr (Or.inl rfl)) (hp1 := Or.inr (Or.inl rfl))

private theorem coSimGrowth_polyBounded {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    PolyBounded (fun p : SimCaller F × List Bool => (encProd (encSimCaller F) encBits p).length)
      (fun p => F.coSimGrowthAt (msgLen p.1.1.1) p.1.1.2 p.1.2 p.2) := by
  have hp : ComputableInPolyTime
      (fun p : SimCaller F × List Bool => F.coSimGrowthAt (msgLen p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd (encSimCaller F) encBits) encUnary := by
    unfold coSimGrowthAt
    realize_ppt
  simpa only [encUnary_apply, List.length_replicate] using hp.polyBounded_length

/-- The universal simulator `coSim` is uniformly strict oracle PPT whenever `msgLen` is
computable in unary polynomial time and `R` is uniform oracle PPT. -/
theorem isOraclePPTOn_coSim {msgLen : ℕ → ℕ}
    (hlen : ComputableInPolyTime msgLen encUnary encUnary)
    {R : ℕ → List Bool → FunctionOracleComp Bool Bool} (hR : IsOraclePPT encBool R) :
    IsOraclePPTOn (encProd encUnary F.encDesc) encBool (fun p => F.coSim msgLen R p.1 p.2) := by
  let initState : COSimState := ⟨[], false, none, none, false⟩
  have hrun := hR.run_interpret_preprocess_open_of_bounded_growth
    (External := Unit) (Caller := SimCaller F) (State := COSimState)
    (input := encSimCaller F) (operationEncoding := encBool) (stateEncoding := encCOSimState)
    (handler := fun ⟨⟨n, d⟩, keys⟩ => F.coSimStep (msgLen n) d keys)
    (prepare := fun ⟨⟨n, d⟩, keys⟩ => (n, encProd F.encDesc encBits (d, keys.publicKey)))
    (initial := fun _ => initState)
    (growth := fun ⟨⟨n, d⟩, keys⟩ w => F.coSimGrowthAt (msgLen n) d keys w)
    (by fun_prop) (F.isOraclePPTOn_coSimStep hlen) (.const initState)
    (fun _ _ => True) (fun _ => trivial) (F.coSimGrowth_polyBounded hlen)
    (fun ⟨⟨_, _⟩, _⟩ _ _ _ _ hres => ⟨trivial, F.coSimStep_preserve hres⟩)
  have hsetup := F.isPPTOn_coSetupProb
  unfold coSim
  realize_ppt

/-! ### Canonical key-pair helpers and `coSimJointHandler` evaluation laws -/

/-- Canonical Chou–Orlandi key pair associated with group exponent `a : ZMod (F.order d)`. -/
noncomputable def coKeysOfExp (d : F.Desc) (a : ZMod (F.order d)) : COKeyPair :=
  ⟨F.encode d (a • F.generator d), encNat a.val⟩

/-- Public-key projection of `coKeysOfExp`. -/
@[simp]
theorem coKeysOfExp_publicKey (d : F.Desc) (a : ZMod (F.order d)) :
    (F.coKeysOfExp d a).publicKey = F.encode d (a • F.generator d) := by rfl

/-- Decoded secret-key projection of `coKeysOfExp`. -/
@[simp]
theorem ofBits_coKeysOfExp_secretKey (d : F.Desc) (a : ZMod (F.order d)) :
    ofBits (F.coKeysOfExp d a).secretKey = a.val := by
  simp [coKeysOfExp, encNat_apply, ofBits_bits]

/-- Scalar multiplication on valid group words depends only on the exponent modulo `F.order d`. -/
theorem smul_ofBits_encNat_eq (d : F.Desc) {k₁ k₂ : ℕ}
    (hk : (k₁ : ZMod (F.order d)) = (k₂ : ZMod (F.order d))) {w : List Bool}
    (hw : F.isElem (d, w) = true) :
    F.smul (d, ofBits (encNat k₁), w) = F.smul (d, ofBits (encNat k₂), w) := by
  rcases F.exists_decode_eq_some_of_isElem hw with ⟨B, _, hB⟩
  rw [← hB]
  simp only [encNat_apply, ofBits_bits, F.smul_encode, hk]

/-- Subtracting an encoded group element preserves word validity. -/
theorem wordSub_of_isElem (d : F.Desc) (A : F.Carrier d) {w : List Bool}
    (hw : F.isElem (d, w) = true) :
    F.isElem (d, F.wordSub d w (F.encode d A)) = true := by
  rcases F.exists_decode_eq_some_of_isElem hw with ⟨B, _, hB⟩
  rw [← hB, F.wordSub_encode]
  exact F.isElem_encode d _

/-- Distinctness, group-element validity, and `wordSub` Square-DH extraction identity for
`(k₀, k₁)`. -/
theorem wordSub_coSenderKey_eq {d : F.Desc} {a : ZMod (F.order d)} (ha : a ≠ 0)
    {w : List Bool} (his : F.isElem (d, w) = true) :
    let k0 := F.smul (d, a.val, w)
    let k1 := F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d)))
    k0 ≠ k1 ∧ F.isElem (d, k0) = true ∧ F.isElem (d, k1) = true ∧
      F.wordSub d k0 k1 = F.encode d ((a * a) • F.generator d) := by
  obtain ⟨B, _, rfl⟩ := F.exists_decode_eq_some_of_isElem his
  have hk0 : F.smul (d, a.val, F.encode d B) = F.encode d (a • B) := by simp [F.smul_encode]
  have hk1 : F.smul (d, a.val, F.wordSub d (F.encode d B) (F.encode d (a • F.generator d))) =
      F.encode d (a • (B - a • F.generator d)) := by simp [F.wordSub_encode, F.smul_encode]
  refine ⟨fun heq => ?_, hk0 ▸ F.isElem_encode d _, hk1 ▸ F.isElem_encode d _, ?_⟩
  · have hgrp : a • B = a • (B - a • F.generator d) := F.encode_injective d (hk0 ▸ hk1 ▸ heq)
    have hzero : a • (a • F.generator d) = 0 := by
      rw [smul_sub] at hgrp
      simpa [sub_sub_cancel, sub_self] using (congrArg (a • B - ·) hgrp).symm
    have : Fact (Nat.Prime (F.order d)) := ⟨F.prime_order d⟩
    exact ha (mul_self_eq_zero.mp (F.smul_generator_injective d (by
      dsimp only
      rw [mul_smul, zero_smul, hzero])))
  · rw [hk0, hk1, F.wordSub_encode]
    simp only [smul_sub, sub_sub_cancel, mul_smul]

/-- For `a ≠ 0` and any valid group word `w`, the two Chou–Orlandi sender keys `k₀, k₁` are
distinct. -/
theorem coSenderKey_ne_of_ne_zero (d : F.Desc) {a : ZMod (F.order d)} (ha : a ≠ 0)
    {w : List Bool} (hw : F.isElem (d, w) = true) :
    F.smul (d, a.val, w) ≠
      F.smul (d, a.val, F.wordSub d w (F.encode d (a • F.generator d))) :=
  (F.wordSub_coSenderKey_eq ha hw).1

private theorem coSimStep_eq_coKeysOfExp (msgLen : ℕ) (d : F.Desc) (a : ℕ) :
    F.coSimStep msgLen d ⟨F.smul (d, a, F.encode d (F.generator d)), encNat a⟩ =
      F.coSimStep msgLen d (F.coKeysOfExp d (a : ZMod (F.order d))) := by
  funext ⟨b, w⟩ st
  cases b
  · simp only [coSimStep, coSimOTStep, Bool.false_eq_true, ↓reduceIte]
    by_cases hu : st.otUsed
    · simp [hu]
    · by_cases his : F.isElem (d, w)
      · have hk0 := F.smul_ofBits_encNat_eq d
          (ZMod.natCast_zmod_val (a : ZMod (F.order d))).symm his
        have hk1 := F.smul_ofBits_encNat_eq d
          (ZMod.natCast_zmod_val (a : ZMod (F.order d))).symm
          (F.wordSub_of_isElem d ((a : ZMod (F.order d)) • F.generator d) his)
        simp only [hu, Bool.false_eq_true, ↓reduceIte, his, coKeysOfExp, F.smul_encode, hk0, hk1]
      · simp [hu, his]
  · simp [coSimStep]

/-- Composed stateful handler obtained by running `coSimStep` against `coIdealOTHandler`. -/
noncomputable def coSimJointHandler (msgLen : ℕ) (d : F.Desc) (keys : COKeyPair)
    (m0 m1 : List Bool) (req : Bool × List Bool) (st : COSimState × Bool) :
    PMF (List Bool × COSimState × Bool) :=
  (ProbOracleComp.runWith (fun q b => ProbComp.eval (coIdealOTHandler m0 m1 q b))
      (F.coSimStep msgLen d keys req st.1) st.2).map
    fun ⟨⟨r, s'⟩, b'⟩ => (r, (s', b'))

/-- Evaluating `coSim` against `coIdealOTHandler` folds into `coSimJointHandler` keyed by
`coKeysOfExp`. -/
theorem eval_runState_coSim (msgLen : ℕ → ℕ)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool)
    (m0 m1 : List Bool) (n : ℕ) (d : F.Desc) :
    (ProbComp.eval ((ProbOracleComp.runState (F.coSim msgLen R n d)
        (coIdealOTHandler m0 m1)).run false)).map Prod.fst =
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        (ProbOracleComp.runWith
          (F.coSimJointHandler (msgLen n) d (F.coKeysOfExp d (a : ZMod (F.order d))) m0 m1)
          (R n (encProd F.encDesc encBits
            (d, F.encode d ((a : ZMod (F.order d)) • F.generator d))))
          (⟨[], false, none, none, false⟩, false)).map Prod.fst := by
  unfold coSim coSetupProb coSimJointHandler
  simp only [ProbOracleComp.eval_runState, runWith_norm, pmf_norm]
  dsimp only [StateT.run]
  refine congrArg ((ProbComp.eval (F.sampleExp n d)).bind) (funext fun a => ?_)
  rw [F.coSimStep_eq_coKeysOfExp (msgLen n) d a, F.smul_encode, PMF.map]
  rfl

@[local simp]
private theorem runWith_coIdealOT_simQueryOT (m0 m1 : List Bool) (msgLen : ℕ) (c b : Bool) :
    ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (simQueryOT msgLen c) b =
      PMF.pure (List.take msgLen (if b then [] else if c then m1 else m0), true) := by
  cases b <;> cases c <;> simp [simQueryOT, coIdealOTHandler, runWith_norm, pmf_norm]

@[local simp]
private theorem runWith_coIdealOT_liftSampleBits (m0 m1 : List Bool) (w : ℕ) (b : Bool) :
    ProbOracleComp.runWith (fun q x => ProbComp.eval (coIdealOTHandler m0 m1 q x))
        (liftSampleBits w) b =
      (BitString.uniformList w).map (·, b) := by
  simp [liftSampleBits, runWith_norm, BitString.eval_sampleList]

section JointHandlerSteps

variable {msgLen : ℕ} {d : F.Desc} {keys : COKeyPair} {m0 m1 w : List Bool} {s : COSimState}
  {b : Bool}

/-- On a cached RO query, `coSimJointHandler` deterministically returns the cached digest. -/
theorem coSimJointHandler_ro_some {ans : List Bool} (hl : coLookup s.roCache w = some ans) :
    F.coSimJointHandler msgLen d keys m0 m1 (true, w) (s, b) = PMF.pure (ans, (s, b)) := by
  simp [coSimJointHandler, coSimStep, coSimROStep_of_lookup_some hl, runWith_norm, pmf_norm]

/-- On an uncached RO query that misses pending slots (or when lazy programming is inactive),
`coSimJointHandler` samples a fresh `msgLen`-bit digest and caches it. -/
theorem coSimJointHandler_ro_fresh (hl : coLookup s.roCache w = none)
    (h : (s.otUsed && !s.otQueried) = false ∨ coPendHit s w = none) :
    F.coSimJointHandler msgLen d keys m0 m1 (true, w) (s, b) =
      (BitString.uniformList msgLen).map fun ans =>
        (ans, ({ s with roCache := (w, ans) :: s.roCache }, b)) := by
  unfold coSimJointHandler coSimStep
  simp only [↓reduceIte, coSimROStep_eq_of_lookup_none msgLen w s hl]
  rcases h with hf | hmiss
  · simp [hf, coSimROFresh, runWith_norm, pmf_norm]
  · by_cases hc : s.otUsed && !s.otQueried <;>
      simp [hc, hmiss, coSimROFresh, runWith_norm, pmf_norm]

/-- Case split for an uncached RO query: either `coSimJointHandler` takes the fresh-sampling
branch, or lazy programming triggers on a pending slot `(c, ct)`. -/
theorem coSimJointHandler_ro_none_cases (s : COSimState) (w : List Bool) :
    ((s.otUsed && !s.otQueried) = false ∨ coPendHit s w = none) ∨
      ((s.otUsed && !s.otQueried) = true ∧ ∃ c ct, coPendHit s w = some (c, ct)) := by
  by_cases hc : s.otUsed && !s.otQueried
  · cases coPendHit s w with
    | none => exact Or.inl (Or.inr rfl)
    | some p => exact Or.inr ⟨hc, p.1, p.2, rfl⟩
  · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hc))

/-- On an uncached RO query matching pending slot `(c, ct)` while `s.otUsed && !s.otQueried`,
`coSimJointHandler` queries `IdealOT` once and deterministically programs the RO. -/
theorem coSimJointHandler_ro_hit {ct : List Bool} {c : Bool}
    (hl : coLookup s.roCache w = none) (hc : (s.otUsed && !s.otQueried) = true)
    (hp : coPendHit s w = some (c, ct)) :
    let ans :=
      BitString.listXor msgLen [ct, List.take msgLen (if b then [] else if c then m1 else m0)]
    F.coSimJointHandler msgLen d keys m0 m1 (true, w) (s, b) =
      PMF.pure (ans, (⟨(w, ans) :: s.roCache, s.otUsed,
        if c then s.pend0 else none, if c then none else s.pend1, true⟩, true)) := by
  unfold coSimJointHandler coSimStep
  simp only [↓reduceIte, coSimROStep_eq_of_lookup_none msgLen w s hl, hc, hp]
  cases c <;> simp [coSimROQueryPend, runWith_norm, pmf_norm]

/-- Once `s.otUsed = true`, subsequent OT queries return `[]` without changing state. -/
theorem coSimJointHandler_ot_used (hu : s.otUsed = true) :
    F.coSimJointHandler msgLen d keys m0 m1 (false, w) (s, b) = PMF.pure ([], (s, b)) := by
  simp [coSimJointHandler, coSimStep, coSimOTStep, hu, runWith_norm, pmf_norm]

/-- On an invalid group word during the first OT query, `coSimJointHandler` returns `[]` and marks
`otUsed := true` with empty pending slots. -/
theorem coSimJointHandler_ot_invalid (huf : s.otUsed = false) (hisf : F.isElem (d, w) = false) :
    F.coSimJointHandler msgLen d keys m0 m1 (false, w) (s, b) =
      PMF.pure ([], (⟨s.roCache, true, none, none, s.otQueried⟩, b)) := by
  simp [coSimJointHandler, coSimStep, coSimOTStep, huf, hisf, runWith_norm, pmf_norm]

/-- Active OT query when neither sender key `k₀, k₁` is cached: samples two random ciphertexts and
records both pending slots. -/
theorem coSimJointHandler_ot_none_none (huf : s.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup s.roCache (F.smul (d, ofBits keys.secretKey, w)) = none)
    (hl1 : coLookup s.roCache
      (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)) = none) :
    F.coSimJointHandler msgLen d keys m0 m1 (false, w) (s, b) =
      (BitString.uniformList msgLen).bind fun ct0 =>
        (BitString.uniformList msgLen).map fun ct1 =>
          (coSimEncCt ct0 ct1, (⟨s.roCache, true,
            some (F.smul (d, ofBits keys.secretKey, w), ct0),
            some (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey), ct1),
            false⟩, b)) := by
  simp [coSimJointHandler, coSimStep, coSimOTStep, coSimOTFresh, huf, his, hl0, hl1,
    runWith_norm, pmf_norm]

/-- Active OT query when only `k₁` is cached (`e1`): queries `m₁`, encrypts `ct₁`, and samples
random `ct₀` for pending slot `0`. -/
theorem coSimJointHandler_ot_none_some {e1 : List Bool}
    (huf : s.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup s.roCache (F.smul (d, ofBits keys.secretKey, w)) = none)
    (hl1 : coLookup s.roCache
      (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)) = some e1) :
    let ct1 := BitString.listXor msgLen [e1, List.take msgLen (if b then [] else m1)]
    F.coSimJointHandler msgLen d keys m0 m1 (false, w) (s, b) =
      (BitString.uniformList msgLen).map fun ct0 =>
        (coSimEncCt ct0 ct1,
          (⟨s.roCache, true, some (F.smul (d, ofBits keys.secretKey, w), ct0), none, true⟩,
            true)) := by
  simp [coSimJointHandler, coSimStep, coSimOTStep, coSimOTPend, huf, his, hl0, hl1,
    runWith_norm, pmf_norm]

/-- Active OT query when only `k₀` is cached (`e0`): queries `m₀`, encrypts `ct₀`, and samples
random `ct₁` for pending slot `1`. -/
theorem coSimJointHandler_ot_some_none {e0 : List Bool}
    (huf : s.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup s.roCache (F.smul (d, ofBits keys.secretKey, w)) = some e0)
    (hl1 : coLookup s.roCache
      (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)) = none) :
    let ct0 := BitString.listXor msgLen [e0, List.take msgLen (if b then [] else m0)]
    F.coSimJointHandler msgLen d keys m0 m1 (false, w) (s, b) =
      (BitString.uniformList msgLen).map fun ct1 =>
        (coSimEncCt ct0 ct1,
          (⟨s.roCache, true, none,
            some (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey), ct1), true⟩,
            true)) := by
  simp [coSimJointHandler, coSimStep, coSimOTStep, coSimOTPend, huf, his, hl0, hl1,
    runWith_norm, pmf_norm]

/-- Active OT query when both `k₀, k₁` are cached (`e0, e1`): queries `m₀` and encrypts
deterministically (entering a `coBad` state). -/
theorem coSimJointHandler_ot_some_some {e0 e1 : List Bool}
    (huf : s.otUsed = false) (his : F.isElem (d, w) = true)
    (hl0 : coLookup s.roCache (F.smul (d, ofBits keys.secretKey, w)) = some e0)
    (hl1 : coLookup s.roCache
      (F.smul (d, ofBits keys.secretKey, F.wordSub d w keys.publicKey)) = some e1) :
    let ct0 := BitString.listXor msgLen [e0, List.take msgLen (if b then [] else m0)]
    let ct1 := BitString.listXor msgLen [e1, []]
    F.coSimJointHandler msgLen d keys m0 m1 (false, w) (s, b) =
      PMF.pure (coSimEncCt ct0 ct1, (⟨s.roCache, true, none, none, true⟩, true)) := by
  simp [coSimJointHandler, coSimStep, coSimOTStep, coSimOTBothCached, huf, his, hl0, hl1,
    runWith_norm, pmf_norm]

end JointHandlerSteps

end

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
