/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Shared Word-ROM Games and Ideal Signing Definitions for Word-Level LSAG

This module defines the shared stateful word random-oracle handlers, security games, and ideal
key-less signing simulator for word-level LSAG linkable ring signatures
(`CslibFrontier/Crypto/Computational/LinkableRingSig/Scheme.lean`):

* **Shared ROM handlers**: `lsagHashStep`, `LSAGOracleState`, `lsagWordROHandler`, and
  `lsagRestrictedWordROHandler` serve channel `true` (`Hash`) lazily and channel `false` (`Sign`)
  via honest setup keys.
* **Security games**: `lsagEufCmaAccept`, `lsagEufCmaGame`, `LSAGFixedBaseHonestRingEufCmaSecure`
  for honest-ring fixed-tag-base EUF-CMA unforgeability, and `lsagAllUnlinked`,
  `lsagValidCorruptPairs`, `lsagLinkabilityAccept`, `lsagLinkabilityGame`,
  `LSAGFixedBaseWitnessedLinkableSecure` for fixed-tag-base computational `t`-linkability against
  adversary-supplied witnessed `(pk, sk)` pairs.
* **Ideal signing**: `lsagIdealEntries`, `lsagInsertFreshTable`, `lsagSignIdealWithCoins`,
  `lsagSignIdeal`, `lsagIdealROHandler`, and `lsagRestrictedIdealROHandler` simulate `Sign`
  without secret keys using `I = β • pk`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagHashStep`, `encLSAGROTable`,
  `LSAGOracleState`, `encLSAGOracleState`, `lsagWordROHandler`, `lsagRestrictedWordROHandler`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagEufCmaAccept`, `lsagEufCmaGame`,
  `LSAGFixedBaseHonestRingEufCmaSecure`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagAllUnlinked`, `lsagValidCorruptPairs`,
  `lsagLinkabilityAccept`, `lsagLinkabilityGame`, `LSAGFixedBaseWitnessedLinkableSecure`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagIdealEntries`, `lsagInsertFreshTable`,
  `lsagSignIdealWithCoins`, `lsagSignIdeal`, `lsagIdealROHandler`,
  `lsagRestrictedIdealROHandler`.

## Main results

* `lsagRestrictedWordROHandler_false`, `lsagRestrictedIdealROHandler_false`: reduction lemmas for
  restricted word-ROM and ideal-ROM handlers.
* `length_lsagIdealEntries`, `table_length_lsagHashStep_le`, `lsagAllUnlinked_nodup`: length,
  table-growth, and distinct-key-image invariants.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace DecodablePrimeOrderGroupFamily

/-! ### Shared Word-ROM games: EUF-CMA and computational linkability -/

/-- Lazily sample or retrieve an `m`-bit random-oracle digest on list cache `table`. -/
@[expose] noncomputable def lsagHashStep (m : ℕ) (x : List Bool)
    (table : List (List Bool × List Bool)) :
    PMF (List Bool × List (List Bool × List Bool)) :=
  match table.lookup x with
  | some ans => PMF.pure (ans, table)
  | none =>
    (PMF.uniformOfFintype (BitString m)).map fun c =>
      let ans := List.ofFn c
      (ans, (x, ans) :: table)

/-- Framed word encoding of an LSAG random-oracle lookup table. -/
abbrev encLSAGROTable : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

/-- Shared oracle state for LSAG word-ROM games. -/
@[ext]
structure LSAGOracleState where
  /-- Random-oracle query cache. -/
  table : List (List Bool × List Bool) := []
  /-- `(ring, msg)` pairs submitted to `Sign`. -/
  signedPairs : List (List (List Bool) × List Bool) := []
  /-- Honest public keys signed for via `Sign`. -/
  signedHonestKeys : List (List Bool) := []
  deriving DecidableEq

/-- Framed word encoding of `LSAGOracleState`. -/
enc_structure encLSAGOracleState : LSAGOracleState where
  table : encLSAGROTable,
  signedPairs : (encList (encProd (encList encBits) encBits)),
  signedHonestKeys : (encList encBits)

variable (F : DecodablePrimeOrderGroupFamily)

/-- Shared word-ROM handler: channel `true` answers `Hash`, channel `false` decodes
`WordLSAGSignReq` and runs `lsagSignWord` using the secret key of an honest member in
`keyPairs`. -/
@[expose] noncomputable def lsagWordROHandler (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (keyPairs : List (List Bool × List Bool)) :
    Bool × List Bool → StateT LSAGOracleState PMF (List Bool)
  | (true, x), st => do
    let res ← lsagHashStep m x st.table
    return (res.1, { st with table := res.2 })
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if F.lsagSignPrecheck d hWord req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      match keyPairs.find? (fun p => p.1 == pk) with
      | some (_, skWord) => do
        let run ← ProbOracleComp.runWith
          (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
          (F.lsagSignWord n d m hWord req.ring req.msg req.signerIdx skWord) st.table
        return (encWordLSAGSig run.1,
          { table := run.2
            signedPairs := (req.ring, req.msg) :: st.signedPairs
            signedHonestKeys := pk :: st.signedHonestKeys })
      | none => PMF.pure ([], st)
    else
      PMF.pure ([], st)

/-- Restricted word-ROM handler identical to `lsagWordROHandler`, except `Sign` queries whose
signer public key satisfies `forbid` return `([], st)` without oracle queries or signing. -/
@[expose] noncomputable def lsagRestrictedWordROHandler (n : ℕ) (d : F.Desc) (m : ℕ)
    (hWord : List Bool) (keyPairs : List (List Bool × List Bool)) (forbid : List Bool → Bool) :
    Bool × List Bool → StateT LSAGOracleState PMF (List Bool)
  | (true, x), st => F.lsagWordROHandler n d m hWord keyPairs (true, x) st
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if forbid (req.ring.getD req.signerIdx []) then PMF.pure ([], st)
    else F.lsagWordROHandler n d m hWord keyPairs (false, reqWord) st

/-- When `forbid` is identically `false`, `lsagRestrictedWordROHandler` equals
`lsagWordROHandler`. -/
@[simp]
theorem lsagRestrictedWordROHandler_false (n : ℕ) (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (keyPairs : List (List Bool × List Bool)) :
    F.lsagRestrictedWordROHandler n d m hWord keyPairs (fun _ => false) =
      F.lsagWordROHandler n d m hWord keyPairs := by
  funext ⟨b, _⟩ st
  cases b <;> simp [lsagRestrictedWordROHandler]

/-- EUF-CMA acceptance check on decoded forgery `fg` and final oracle state `st`, restricting
forged rings to honest setup keys (`pkList`) with no unqueried honest `(ring, msg)` reuse. -/
@[expose] def lsagEufCmaAccept (pkList : List (List Bool)) (fg : WordLSAGForge)
    (st : LSAGOracleState) (verifyOk : Bool) : Bool :=
  verifyOk && fg.ring.all (fun pk => pkList.contains pk) &&
    !st.signedPairs.contains (fg.ring, fg.msg)

/-- Word-level LSAG EUF-CMA security game in the shared random-oracle model. -/
@[expose] noncomputable def lsagEufCmaGame (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge)
    (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (F.lsagVerifyWord d (chalBits n) hWord res.1.ring res.1.msg res.1.sig) res.2.table
  return lsagEufCmaAccept pkList res.1 res.2 ver.1

/-- Asymptotic word-level LSAG honest-ring, fixed-tag-base EUF-CMA unforgeability against uniform
oracle-PPT adversaries (with adaptive `Hash` and `Sign` queries on honest `pkList`, no `Corrupt`
oracle, fixed setup tag base `h` vs. `H₂(ring)`, and forged rings restricted to `pkList`;
intermediate step toward Liu–Wei–Wong, ACISP 2004, `#5293`, `#640`). -/
@[expose] def LSAGFixedBaseHonestRingEufCmaSecure (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) : Prop :=
  ∀ program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGForge,
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGForge program →
    Negligible fun n => Game.succProbability (F.lsagEufCmaGame setup ringSize chalBits program n)

/-- Pairwise unlinked predicate across a list of LSAG signatures (`keyImage` distinctness). -/
@[expose] def lsagAllUnlinked : List WordLSAGSig → Bool
  | [] => true
  | sig :: rest => rest.all (fun other => !lsagLinkWord sig other) && lsagAllUnlinked rest

/-- Check that every `(pk, skWord)` in `corruptKeys` is a valid canonical keypair `pk = sk • g`.
-/
@[expose] def lsagValidCorruptPairs (d : F.Desc)
    (corruptKeys : List (List Bool × List Bool)) : Bool :=
  corruptKeys.all fun (pk, skWord) =>
    F.toPrimeOrderGroupFamily.isScalarWord d skWord &&
      (pk == F.smul (d, ofBits skWord, F.encode d (F.generator d)))

/-- Linkability acceptance check: valid corruptions, all signatures verify with rings drawn from
`pkList ∪ corruptKeys`, all pairwise unlinked, and strictly more signatures than distinct
corrupted or `Sign`-queried honest keys appearing in `out.sigs` (`usedPks`). -/
@[expose] def lsagLinkabilityAccept (d : F.Desc) (pkList : List (List Bool))
    (out : WordLSAGLinkOut) (st : LSAGOracleState) (verifies : List Bool) : Bool :=
  let corruptPks := out.corruptKeys.map Prod.fst
  let usedPks := out.sigs.flatMap WordLSAGForge.ring
  F.lsagValidCorruptPairs d out.corruptKeys &&
    (verifies.length == out.sigs.length) &&
    verifies.all id &&
    out.sigs.all (fun fg => fg.ring.all fun pk =>
      pkList.contains pk || corruptPks.contains pk) &&
    lsagAllUnlinked (out.sigs.map WordLSAGForge.sig) &&
    decide (((corruptPks ++ st.signedHonestKeys).filter usedPks.contains).dedup.length <
      out.sigs.length)

/-- Word-level LSAG computational `t`-linkability game in the shared random-oracle model, accepting
via `lsagLinkabilityAccept` when `out.sigs` has strictly more pairwise-unlinked verifying signatures
than distinct corrupted or `Sign`-queried honest keys appearing across its rings. -/
@[expose] noncomputable def lsagLinkabilityGame (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ)
    (program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut)
    (n : ℕ) : Game := do
  let d ← setup n
  let hWord ← ProbComp.eval (F.lsagTagBaseGen n d)
  let keyPairs ← ProbComp.eval (F.lsagKeysGen (ringSize n) n d)
  let pkList := keyPairs.map Prod.fst
  let res ← ProbOracleComp.runWith
    (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
    (program (n, ⟨d, hWord, pkList⟩)) {}
  let ver ← ProbOracleComp.runWith
    (fun (q : Bool × List Bool) s => lsagHashStep (chalBits n) q.2 s)
    (res.1.sigs.mapM fun fg =>
      F.lsagVerifyWord d (chalBits n) hWord fg.ring fg.msg fg.sig)
    res.2.table
  return F.lsagLinkabilityAccept d pkList res.1 res.2 ver.1

/-- Asymptotic word-level LSAG fixed-tag-base `t`-linkability against uniform oracle-PPT
adversaries with adaptive `Hash` and `Sign` queries and adversary-supplied witnessed `(pk, sk)`
pairs chosen at game end (`lsagValidCorruptPairs` over `pkList ∪ corruptPks`, threshold counting
distinct corrupted or `Sign`-queried honest keys appearing in `out.sigs`, fixed `h` vs. `H₂(ring)`;
intermediate step toward Liu-Wei-Wong, ACISP 2004, `#5293`, `#640`). -/
@[expose] def LSAGFixedBaseWitnessedLinkableSecure (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) : Prop :=
  ∀ program : ℕ × WordLSAGPublicInput F → FunctionOracleComp Bool WordLSAGLinkOut,
    IsOraclePPTOn (encProd encUnary (encWordLSAGPublicInput F)) encWordLSAGLinkOut program →
    Negligible fun n =>
      Game.succProbability (F.lsagLinkabilityGame setup ringSize chalBits program n)

/-! ### Ideal signing simulation definitions -/

/-- Build the `k` random-oracle query-answer pairs produced by an ideal signing simulation over
`sWords` (`k` canonical scalar words) and `cWords` (`k` `m`-bit challenge words). -/
@[expose] def lsagIdealEntries (d : F.Desc) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (sWords cWords : List (List Bool)) :
    List (List Bool × List Bool) :=
  (List.range ring.length).map fun t =>
    let commit := F.lsagStepCommitWord d hWord keyImage
      (ring.getD t []) (sWords.getD t []) (cWords.getD t [])
    let x := lsagHashPointWord ring keyImage msg commit.1 commit.2
    let ans := cWords.getD ((t + 1) % ring.length) []
    (x, ans)

/-- Insert query-answer pairs into `table` only when absent, matching lazy RO caching. -/
@[expose] def lsagInsertFreshTable :
    List (List Bool × List Bool) → List (List Bool × List Bool) → List (List Bool × List Bool)
  | [], table => table
  | kv :: rest, table =>
    let tbl := match table.lookup kv.1 with
      | some _ => table
      | none => kv :: table
    lsagInsertFreshTable rest tbl

/-- Pure ideal LSAG signing using `(sWords, cWords)` coins and `keyImage` without any secret
key, returning the simulated word signature and updated random-oracle table. -/
@[expose] def lsagSignIdealWithCoins (d : F.Desc) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (sWords cWords : List (List Bool))
    (table : List (List Bool × List Bool)) : WordLSAGSig × List (List Bool × List Bool) :=
  let entries := F.lsagIdealEntries d hWord keyImage ring msg sWords cWords
  (⟨keyImage, cWords.getD 0 [], sWords.take ring.length⟩, lsagInsertFreshTable entries table)

/-- Randomized ideal LSAG signing drawing uniform `ZMod (F.order d)` responses and uniform
`m`-bit challenges without secret keys. -/
@[expose] noncomputable def lsagSignIdeal (d : F.Desc) (m : ℕ) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (table : List (List Bool × List Bool)) :
    PMF (WordLSAGSig × List (List Bool × List Bool)) := do
  let sVec ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length
  let cVec ← PMF.iid (PMF.uniformOfFintype (BitString m)) ring.length
  let sWords := List.ofFn fun i => (sVec i).val.bits
  let cWords := List.ofFn fun i => List.ofFn (cVec i)
  return F.lsagSignIdealWithCoins d hWord keyImage ring msg sWords cWords table

/-- Ideal word-ROM handler replacing `lsagSignWord` with `lsagSignIdeal` using `I = β • pk`. -/
@[expose] noncomputable def lsagIdealROHandler (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkList : List (List Bool)) (beta : ZMod (F.order d)) :
    Bool × List Bool → StateT LSAGOracleState PMF (List Bool)
  | (true, x), st => do
    let res ← lsagHashStep m x st.table
    return (res.1, { st with table := res.2 })
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if F.lsagSignPrecheck d hWord req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      if pkList.contains pk then do
        let keyImage := F.smul (d, beta.val, pk)
        let res ← F.lsagSignIdeal d m hWord keyImage req.ring req.msg st.table
        return (encWordLSAGSig res.1,
          { table := res.2
            signedPairs := (req.ring, req.msg) :: st.signedPairs
            signedHonestKeys := pk :: st.signedHonestKeys })
      else
        PMF.pure ([], st)
    else
      PMF.pure ([], st)

/-- Restricted ideal word-ROM handler identical to `lsagIdealROHandler`, except `Sign` queries
whose signer public key satisfies `forbid` return `([], st)`. -/
@[expose] noncomputable def lsagRestrictedIdealROHandler (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkList : List (List Bool)) (beta : ZMod (F.order d)) (forbid : List Bool → Bool) :
    Bool × List Bool → StateT LSAGOracleState PMF (List Bool)
  | (true, x), st => F.lsagIdealROHandler d m hWord pkList beta (true, x) st
  | (false, reqWord), st =>
    let req := decoderWordLSAGSignReq.decode reqWord
    if forbid (req.ring.getD req.signerIdx []) then PMF.pure ([], st)
    else F.lsagIdealROHandler d m hWord pkList beta (false, reqWord) st

/-- When `forbid` is identically `false`, `lsagRestrictedIdealROHandler` equals
`lsagIdealROHandler`. -/
@[simp]
theorem lsagRestrictedIdealROHandler_false (d : F.Desc) (m : ℕ) (hWord : List Bool)
    (pkList : List (List Bool)) (beta : ZMod (F.order d)) :
    F.lsagRestrictedIdealROHandler d m hWord pkList beta (fun _ => false) =
      F.lsagIdealROHandler d m hWord pkList beta := by
  funext ⟨b, _⟩ st
  cases b <;> simp [lsagRestrictedIdealROHandler]

/-! ### Automation API for LSAG tables, acceptance, and linkability predicates -/

/-- `lsagIdealEntries` produces one entry per ring member. -/
@[simp]
theorem length_lsagIdealEntries (d : F.Desc) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (sWords cWords : List (List Bool)) :
    (F.lsagIdealEntries d hWord keyImage ring msg sWords cWords).length = ring.length := by
  simp [lsagIdealEntries]

/-- `lsagEufCmaAccept` rejects whenever verification fails. -/
@[simp]
theorem lsagEufCmaAccept_false (pkList : List (List Bool)) (fg : WordLSAGForge)
    (st : LSAGOracleState) :
    lsagEufCmaAccept pkList fg st false = false :=
  rfl

/-- Every step of `lsagHashStep` grows the table length by at most `1`. -/
theorem table_length_lsagHashStep_le {m : ℕ} {x ans : List Bool}
    {table table' : List (List Bool × List Bool)}
    (hstep : (ans, table') ∈ (lsagHashStep m x table).support) :
    table'.length ≤ table.length + 1 := by
  dsimp only [lsagHashStep] at hstep
  split at hstep
  · rw [PMF.support_pure] at hstep
    obtain ⟨_, rfl⟩ := Prod.mk.inj hstep
    omega
  · rw [PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨_, _, heq⟩
    obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    simp

/-- Pairwise unlinked signatures have pairwise distinct key images. -/
theorem lsagAllUnlinked_nodup {sigs : List WordLSAGSig}
    (h : lsagAllUnlinked sigs = true) : (sigs.map WordLSAGSig.keyImage).Nodup := by
  induction sigs with
  | nil => simp
  | cons s rest ih =>
    simp only [lsagAllUnlinked, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨other, ho, hki⟩
    have hfalse := h.1 other ho
    simp [lsagLinkWord, hki] at hfalse

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
