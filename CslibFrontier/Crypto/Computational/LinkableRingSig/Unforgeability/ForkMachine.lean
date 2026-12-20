/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Fork-Pass Data Structures and Deterministic Replay Machine for Word-Level LSAG

This module defines the framed records, tagged random-oracle table operations, deterministic
fork-step handler (`lsagForkStep`), saved-coin replay adapter (`lsagSavedReplay`), and single-pass
PPT execution (`lsagForkRun`, `isPPTOn_lsagForkRun`) used by the native two-pass forking extractor
in `ForkVerify` and `ForkExtractor`.

## Main definitions

* `Cslib.Crypto.WordLSAGForkEntry`, `WordLSAGSignBank`, `WordLSAGForkState`,
  `WordLSAGForkBanks`, `WordLSAGForkContext`, `WordLSAGForkPassInput`: framed records and
  encodings for deterministic fork replay.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagInsertForkEntry`, `lsagInsertForkTable`,
  `lsagForkEraseState`, `lsagForkStep`, `lsagSavedReplay`, `lsagForkRun`: tagged table updates,
  deterministic fork step, and single-pass replay runner.

## Main results

* `lookup_eraseTags`, `lsagInsertForkTable_eraseTags`: tag-erasure agreement with
  `lsagInsertFreshTable`.
* `isPPTOn_lsagForkRun`: uniform strict-PPT certificate for `lsagForkRun`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Fork-pass data structures and framed encodings -/

/-- One recorded entry in the native forking random-oracle table. `tag = 0` marks entries
programmed by simulated `Sign` calls; `tag = pos + 1` marks `Hash` queries at index `pos`. -/
@[ext]
structure WordLSAGForkEntry where
  /-- Queried input word (`lsagHashPointWord`). -/
  point : List Bool
  /-- Cached `m`-bit digest word. -/
  ans : List Bool
  /-- One-based external `Hash` index (`0` if programmed by `Sign`). -/
  tag : ℕ
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkEntry`. -/
enc_structure encWordLSAGForkEntry : WordLSAGForkEntry where
  point : encBits, ans : encBits, tag : encUnary

/-- Presampled coins `(sWords, cWords)` consumed by one simulated `Sign` call. -/
@[ext]
structure WordLSAGSignBank where
  /-- `maxRing` canonical response scalar words. -/
  sWords : List (List Bool)
  /-- `maxRing` `m`-bit challenge words. -/
  cWords : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGSignBank`. -/
enc_structure encWordLSAGSignBank : WordLSAGSignBank where
  sWords : (encList encBits), cWords : (encList encBits)

/-- Native stateful replay state used inside `lsagForkStep`. -/
@[ext]
structure WordLSAGForkState where
  /-- Random-oracle table mapping query words to digests and tags. -/
  table : List WordLSAGForkEntry
  /-- Signed `(ring, msg)` pairs recorded during adversary execution. -/
  signedPairs : List (List (List Bool) × List Bool)
  /-- Honest public keys queried via `Sign`. -/
  signedHonestKeys : List (List Bool)
  /-- Number of simulated `Sign` queries consumed so far. -/
  simIdx : ℕ
  /-- Number of fresh external `Hash` answers consumed so far. -/
  hashCount : ℕ
  /-- Total oracle calls handled so far. -/
  used : ℕ
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkState`. -/
enc_structure encWordLSAGForkState : WordLSAGForkState where
  table : (encList encWordLSAGForkEntry),
  signedPairs : (encList (encProd (encList encBits) encBits)),
  signedHonestKeys : (encList encBits),
  simIdx : encUnary, hashCount : encUnary, used : encUnary

/-- Pre-sampled banks supplying ideal `Sign` transcripts and external `Hash` answers. -/
@[ext]
structure WordLSAGForkBanks where
  /-- Pre-sampled `Sign` simulation banks (one per adversary call). -/
  simBanks : List WordLSAGSignBank
  /-- Pre-sampled `m`-bit external `Hash` answer words. -/
  answers : List (List Bool)
  deriving DecidableEq

/-- Framed word encoding of `WordLSAGForkBanks`. -/
enc_structure encWordLSAGForkBanks : WordLSAGForkBanks where
  simBanks : (encList encWordLSAGSignBank), answers : (encList encBits)

/-- Public and guessed parameters passed to one native forking pass. -/
@[ext]
structure WordLSAGForkContext (F : DecodablePrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- Group description `d`. -/
  desc : F.Desc
  /-- Challenge bit width `m`. -/
  chalBits : ℕ
  /-- Encoded linkability tag base `h`. -/
  tagBase : List Bool
  /-- Honest public key list `pkList`. -/
  pkList : List (List Bool)
  /-- Scalar word for `β` where `h = β • g`. -/
  beta : ℕ
  /-- Ring length bound on decoded verification targets. -/
  maxVerify : ℕ
  /-- Guessed ring step `k*`. -/
  kStarGuess : ℕ
  /-- Guessed query index `pos((k* + 1) % L)`. -/
  qNextGuess : ℕ

/-- Framed word encoding of `WordLSAGForkContext F`. -/
enc_structure encWordLSAGForkContext (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGForkContext F where
  secParam : encUnary, desc : F.encDesc, chalBits : encUnary,
  tagBase : encBits, pkList : (encList encBits), beta : encNat,
  maxVerify : encUnary, kStarGuess : encUnary, qNextGuess : encUnary

/-- Complete input tuple for `lsagForkRun` and `lsagGenericForkPass`. -/
@[ext]
structure WordLSAGForkPassInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Replay context and guessed indices. -/
  ctx : WordLSAGForkContext F
  /-- Guarded saved-coin tape prefix of the adversary machine. -/
  coins : List Bool
  /-- Pre-sampled simulation and answer banks. -/
  banks : WordLSAGForkBanks

/-- Framed word encoding of `WordLSAGForkPassInput F`. -/
enc_structure encWordLSAGForkPassInput (F : DecodablePrimeOrderGroupFamily) :
    WordLSAGForkPassInput F where
  ctx : (encWordLSAGForkContext F), coins : encBits, banks : encWordLSAGForkBanks

namespace DecodablePrimeOrderGroupFamily

/-! ### Compositional `@[scoped fun_prop]` bridges for `Scheme.lean` primitives -/

/-- Compositional polynomial-time bridge for `lsagIsScalarWord`. -/
@[scoped fun_prop]
theorem computableInPolyTime_lsagIsScalarWord_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => F.lsagIsScalarWord (d x) (w x)) enc encBool := by
  have h := F.computableInPolyTime_lsagIsScalarWord.comp (hd.prod hw)
  exact h

/-- Compositional polynomial-time bridge for `lsagStepCommitWord`. -/
@[scoped fun_prop]
theorem computableInPolyTime_lsagStepCommitWord_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {hWord ki pk s c : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hh : ComputableInPolyTime hWord enc encBits)
    (hki : ComputableInPolyTime ki enc encBits) (hpk : ComputableInPolyTime pk enc encBits)
    (hs : ComputableInPolyTime s enc encBits) (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime
      (fun x => F.lsagStepCommitWord (d x) (hWord x) (ki x) (pk x) (s x) (c x))
      enc (encProd encBits encBits) := by
  have hmk : ComputableInPolyTime
      (fun x => (⟨d x, hWord x, ki x, pk x, s x, c x⟩ : WordLSAGStepInput F))
      enc (encWordLSAGStepInput F) := by fun_prop
  have h := F.computableInPolyTime_lsagStepCommitWord.comp hmk
  exact h

/-- Compositional polynomial-time bridge for `lsagHashPointWord`. -/
@[scoped fun_prop]
theorem computableInPolyTime_lsagHashPointWord_comp
    {α : Type} {enc : α ↪ List Bool} {ring : α → List (List Bool)}
    {ki msg lhs rhs : α → List Bool}
    (hr : ComputableInPolyTime ring enc (encList encBits))
    (hki : ComputableInPolyTime ki enc encBits) (hm : ComputableInPolyTime msg enc encBits)
    (hl : ComputableInPolyTime lhs enc encBits) (hrhs : ComputableInPolyTime rhs enc encBits) :
    ComputableInPolyTime
      (fun x => lsagHashPointWord (ring x) (ki x) (msg x) (lhs x) (rhs x)) enc encBits := by
  have hmk : ComputableInPolyTime
      (fun x => (⟨ring x, ki x, msg x, lhs x, rhs x⟩ : WordLSAGHashQuery))
      enc encWordLSAGHashQuery := by fun_prop
  have h := computableInPolyTime_lsagHashPointWord.comp hmk
  exact h

/-- Compositional polynomial-time bridge for `lsagVerifyFormat`. -/
@[scoped fun_prop]
theorem computableInPolyTime_lsagVerifyFormat_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {m : α → ℕ} {hWord : α → List Bool}
    {ring : α → List (List Bool)} {sig : α → WordLSAGSig}
    (hd : ComputableInPolyTime d enc F.encDesc) (hm : ComputableInPolyTime m enc encUnary)
    (hh : ComputableInPolyTime hWord enc encBits)
    (hr : ComputableInPolyTime ring enc (encList encBits))
    (hs : ComputableInPolyTime sig enc encWordLSAGSig) :
    ComputableInPolyTime
      (fun x => F.lsagVerifyFormat (d x) (m x) (hWord x) (ring x) (sig x)) enc encBool := by
  have hmk : ComputableInPolyTime
      (fun x => (⟨d x, m x, hWord x, ring x, [], sig x⟩ : WordLSAGVerifyInput F))
      enc (encWordLSAGVerifyInput F) := by fun_prop
  have h := F.computableInPolyTime_lsagVerifyFormat.comp hmk
  exact h

@[local fun_prop]
private theorem computableInPolyTime_lsagSignPrecheck_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {hWord : α → List Bool}
    {ring : α → List (List Bool)} {idx : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hh : ComputableInPolyTime hWord enc encBits)
    (hr : ComputableInPolyTime ring enc (encList encBits))
    (hi : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime
      (fun x => F.lsagSignPrecheck (d x) (hWord x) (ring x) (idx x)) enc encBool := by
  have h := F.computableInPolyTime_lsagSignPrecheck.comp (hd.prod (hh.prod (hr.prod hi)))
  exact h

/-! ### Fork-table insertion, replay step, and invariant bounds -/

/-- Insert `(k, v)` with tag `0` into `tbl` if `k` is not already present. -/
@[expose] def lsagInsertForkEntry (tbl : List WordLSAGForkEntry)
    (kv : List Bool × List Bool) : List WordLSAGForkEntry :=
  if (tbl.find? (fun e => e.point == kv.1)).isSome then tbl
  else ⟨kv.1, kv.2, 0⟩ :: tbl

/-- Fold `lsagInsertForkEntry` over a list of key-value pairs. -/
@[expose] def lsagInsertForkTable (entries : List (List Bool × List Bool))
    (table : List WordLSAGForkEntry) : List WordLSAGForkEntry :=
  entries.foldl lsagInsertForkEntry table

/-- Forget fork tags from a `WordLSAGForkState`, recovering the plain `LSAGOracleState`. -/
@[expose] def lsagForkEraseState (st : WordLSAGForkState) : LSAGOracleState :=
  ⟨st.table.map fun e => (e.point, e.ans), st.signedPairs, st.signedHonestKeys⟩

/-- Looking up `x` in the tag-erased table equals taking `.ans` from `find?` on the tagged table. -/
theorem lookup_eraseTags (tbl : List WordLSAGForkEntry) (x : List Bool) :
    (tbl.map fun e => (e.point, e.ans)).lookup x =
      (tbl.find? fun e => e.point == x).map WordLSAGForkEntry.ans := by
  induction tbl with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.lookup_cons, List.find?_cons, show (x == e.point) =
      (e.point == x) by simp [eq_comm]]
    cases e.point == x <;> simp [ih]

/-- Erasing tags from `lsagInsertForkTable` yields `lsagInsertFreshTable`. -/
theorem lsagInsertForkTable_eraseTags (entries : List (List Bool × List Bool))
    (tbl : List WordLSAGForkEntry) :
    (lsagInsertForkTable entries tbl).map (fun e => (e.point, e.ans)) =
      lsagInsertFreshTable entries (tbl.map fun e => (e.point, e.ans)) := by
  induction entries generalizing tbl with
  | nil => rfl
  | cons kv rest ih =>
    simp only [lsagInsertForkTable, List.foldl_cons, lsagInsertFreshTable, lsagInsertForkEntry,
      lookup_eraseTags]
    cases tbl.find? (fun e => e.point == kv.1) with
    | some _ => exact ih tbl
    | none => exact ih (⟨kv.1, kv.2, 0⟩ :: tbl)

private theorem lsagInsertForkTable_len_le (entries : List (List Bool × List Bool))
    (table : List WordLSAGForkEntry) :
    (encList encWordLSAGForkEntry (lsagInsertForkTable entries table)).length ≤
      (encList encWordLSAGForkEntry table).length +
        (entries.map fun kv => 2 * (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length + 1).sum := by
  induction entries generalizing table with
  | nil => simp [lsagInsertForkTable]
  | cons kv rest ih =>
    simp only [lsagInsertForkTable, List.foldl_cons, List.map_cons, List.sum_cons]
    refine (ih (lsagInsertForkEntry table kv)).trans ?_
    unfold lsagInsertForkEntry
    split_ifs
    · omega
    · enc_len

@[local fun_prop]
private theorem computableInPolyTime_lsagInsertForkEntry :
    ComputableInPolyTime (fun (tbl, kv) => lsagInsertForkEntry tbl kv)
      (encProd (encList encWordLSAGForkEntry) (encProd encBits encBits))
      (encList encWordLSAGForkEntry) := by
  realize_ppt [lsagInsertForkEntry]

private theorem computableInPolyTime_lsagInsertForkTable_pair :
    ComputableInPolyTime (fun (entries, tbl) => lsagInsertForkTable entries tbl)
      (encProd (encList (encProd encBits encBits)) (encList encWordLSAGForkEntry))
      (encList encWordLSAGForkEntry) := by
  unfold lsagInsertForkTable
  let E := encProd (encList (encProd encBits encBits)) (encList encWordLSAGForkEntry)
  let inv : List (List Bool × List Bool) × List WordLSAGForkEntry →
      List (List Bool × List Bool) → List WordLSAGForkEntry → Prop := fun x consumed acc =>
    acc.length ≤ x.2.length + consumed.length ∧
      ∀ e ∈ acc, e ∈ x.2 ∨ ∃ kv ∈ x.1, e = ⟨kv.1, kv.2, 0⟩
  let size : List (List Bool × List Bool) × List WordLSAGForkEntry → ℕ := fun x =>
    ((E x).length + 1) * (2 * (4 * ((E x).length + 1)) + 1)
  have hsize : PolyBounded (fun x => (E x).length) size :=
    PolyBounded.of_forall_le 9 2 fun x => by
      dsimp only [size]
      calc ((E x).length + 1) * (2 * (4 * ((E x).length + 1)) + 1)
          ≤ ((E x).length + 1) * (9 * ((E x).length + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 9 * ((E x).length + 1) ^ 2 := by rw [sq, Nat.mul_left_comm]
  refine (ComputableInPolyTime.foldl_spec (ComputableInPolyTime.fst _ _)
    (ComputableInPolyTime.snd _ _) computableInPolyTime_lsagInsertForkEntry inv
    (fun x => ⟨Nat.le_add_right _ _, fun _ he => Or.inl he⟩)
    (fun x consumed acc kv hpre ⟨hlen, hmem⟩ => by
      have hkv : kv ∈ x.1 := hpre.subset (by simp)
      unfold lsagInsertForkEntry; split_ifs
      · exact ⟨hlen.trans (by simp), hmem⟩
      · exact ⟨by simp; omega, fun e he => (List.mem_cons.mp he).elim
          (fun h => Or.inr ⟨kv, hkv, h⟩) (hmem e)⟩)
    hsize fun x consumed acc hpre ⟨hlen, hmem⟩ => ?_).1
  have hL : acc.length ≤ (E x).length + 1 := by
    have h1 := length_le_length_encList encWordLSAGForkEntry x.2
    have h2 := length_le_length_encList (encProd encBits encBits) x.1
    have h3 := hpre.length_le
    enc_len [E] at hlen ⊢
  refine length_encList_le_mul encWordLSAGForkEntry hL fun e he => ?_
  rcases hmem e he with he2 | ⟨kv, hkv, rfl⟩
  · have := length_le_encList_of_mem encWordLSAGForkEntry he2; enc_len [E]
  · have hkvL := length_le_encList_of_mem (encProd encBits encBits) hkv
    have hE : (encList (encProd encBits encBits) x.1).length ≤ (E x).length := by enc_len [E]
    have hkvd : (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length =
        2 * kv.1.length + 2 * kv.2.length + 2 := by enc_len [encWordLSAGForkEntry_apply]
    enc_len [encBits_apply] at hkvL

/-- Compositional polynomial-time bridge for `lsagInsertForkTable`. -/
@[scoped fun_prop]
theorem computableInPolyTime_lsagInsertForkTable_comp {α : Type} {enc : α ↪ List Bool}
    {entries : α → List (List Bool × List Bool)} {tbl : α → List WordLSAGForkEntry}
    (he : ComputableInPolyTime entries enc (encList (encProd encBits encBits)))
    (ht : ComputableInPolyTime tbl enc (encList encWordLSAGForkEntry)) :
    ComputableInPolyTime (fun x => lsagInsertForkTable (entries x) (tbl x)) enc
      (encList encWordLSAGForkEntry) := by
  have h := computableInPolyTime_lsagInsertForkTable_pair.comp (he.prod ht)
  exact h

/-- Compositional polynomial-time bridge for `lsagIdealEntries`. -/
@[scoped fun_prop]
theorem computableInPolyTime_lsagIdealEntries_comp {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {hWord ki msg : α → List Bool}
    {ring sWords cWords : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hh : ComputableInPolyTime hWord enc encBits)
    (hki : ComputableInPolyTime ki enc encBits)
    (hr : ComputableInPolyTime ring enc (encList encBits))
    (hm : ComputableInPolyTime msg enc encBits)
    (hs : ComputableInPolyTime sWords enc (encList encBits))
    (hc : ComputableInPolyTime cWords enc (encList encBits)) :
    ComputableInPolyTime
      (fun x => F.lsagIdealEntries (d x) (hWord x) (ki x) (ring x) (msg x) (sWords x) (cWords x))
      enc (encList (encProd encBits encBits)) := by
  have hcommit : ComputableInPolyTime
      (fun p : α × ℕ => F.lsagStepCommitWord (d p.1) (hWord p.1) (ki p.1)
        ((ring p.1).getD p.2 []) ((sWords p.1).getD p.2 []) ((cWords p.1).getD p.2 []))
      (encProd enc encUnary) (encProd encBits encBits) := by fun_prop
  exact ComputableInPolyTime.mapWithInput (by fun_prop)
    ((computableInPolyTime_lsagHashPointWord_comp (by fun_prop) (by fun_prop) (by fun_prop)
      hcommit.fst' hcommit.snd').prod (by fun_prop))

@[local fun_prop]
private theorem computableInPolyTime_getElem?_bits {α : Type} {enc : α ↪ List Bool}
    {xs : α → List (List Bool)} {i : α → ℕ}
    (hxs : ComputableInPolyTime xs enc (encList encBits))
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => (xs x)[i x]?) enc (encOption encBits) :=
  ComputableInPolyTime.getElem? hxs hi

/-- Deterministic oracle step for native two-pass forking replay using pre-sampled banks. -/
@[expose] def lsagForkStep (F : DecodablePrimeOrderGroupFamily)
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
    (request : Bool × List Bool) (state : WordLSAGForkState) :
    List Bool × WordLSAGForkState :=
  if request.1 then
    match state.table.find? (fun e => e.point == request.2) with
    | some e => (e.ans, { state with used := state.used + 1 })
    | none =>
      match banks.answers[state.hashCount]? with
      | some ans =>
        (ans, ⟨⟨request.2, ans, state.hashCount + 1⟩ :: state.table,
          state.signedPairs, state.signedHonestKeys, state.simIdx,
          state.hashCount + 1, state.used + 1⟩)
      | none => ([], { state with used := state.used + 1 })
  else
    let req := decoderWordLSAGSignReq.decode request.2
    if F.lsagSignPrecheck ctx.desc ctx.tagBase req.ring req.signerIdx then
      let pk := req.ring.getD req.signerIdx []
      if ctx.pkList.contains pk then
        let bank := banks.simBanks.getD state.used ⟨[], []⟩
        let keyImage := F.smul (ctx.desc, ctx.beta, pk)
        let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
          req.ring req.msg bank.sWords bank.cWords
        let outSig : WordLSAGSig :=
          ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
        (encWordLSAGSig outSig,
          ⟨lsagInsertForkTable entries state.table,
            (req.ring, req.msg) :: state.signedPairs,
            pk :: state.signedHonestKeys,
            state.simIdx + 1, state.hashCount, state.used + 1⟩)
      else ([], { state with used := state.used + 1 })
    else ([], { state with used := state.used + 1 })

private theorem computableInPolyTime_lsagForkStep (F : DecodablePrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun (caller, req, st) => F.lsagForkStep caller.ctx caller.banks req st)
      (encProd (encWordLSAGForkPassInput F)
        (encProd (encProd encBool encBits) encWordLSAGForkState))
      (encProd encBits encWordLSAGForkState) := by
  let In := WordLSAGForkPassInput F × (Bool × List Bool) × WordLSAGForkState
  unfold lsagForkStep
  refine ComputableInPolyTime.ite (by fun_prop) (by realize_ppt) ?_
  have hreq : ComputableInPolyTime (fun p : In => decoderWordLSAGSignReq.decode p.2.1.2)
      (encProd (encWordLSAGForkPassInput F)
        (encProd (encProd encBool encBits) encWordLSAGForkState))
      encWordLSAGSignReq := by fun_prop
  have hpk : ComputableInPolyTime (fun p : In =>
      (decoderWordLSAGSignReq.decode p.2.1.2).ring.getD
        (decoderWordLSAGSignReq.decode p.2.1.2).signerIdx [])
      (encProd (encWordLSAGForkPassInput F)
        (encProd (encProd encBool encBits) encWordLSAGForkState))
      encBits := by fun_prop
  have hbank : ComputableInPolyTime (fun p : In =>
      p.1.banks.simBanks.getD p.2.2.used ⟨[], []⟩)
      (encProd (encWordLSAGForkPassInput F)
        (encProd (encProd encBool encBits) encWordLSAGForkState))
      encWordLSAGSignBank := by fun_prop
  have hki : ComputableInPolyTime (fun p : In =>
      F.smul (p.1.ctx.desc, p.1.ctx.beta,
        (decoderWordLSAGSignReq.decode p.2.1.2).ring.getD
          (decoderWordLSAGSignReq.decode p.2.1.2).signerIdx []))
      (encProd (encWordLSAGForkPassInput F)
        (encProd (encProd encBool encBits) encWordLSAGForkState))
      encBits := by fun_prop
  dsimp only
  realize_ppt

private def lsagForkInvariant (banks : WordLSAGForkBanks) (state : WordLSAGForkState) : Prop :=
  state.hashCount ≤ banks.answers.length ∧
    ∀ e ∈ state.table, e.ans.length ≤ (encWordLSAGForkBanks banks).length ∧
      e.tag ≤ banks.answers.length

private structure LSAGPolyBoundIn (F : DecodablePrimeOrderGroupFamily) where
  ctx : WordLSAGForkContext F
  banks : WordLSAGForkBanks
  reqWord : List Bool
  bank : WordLSAGSignBank

private enc_structure encLSAGPolyBoundIn (F : DecodablePrimeOrderGroupFamily) :
    LSAGPolyBoundIn F where
  ctx : (encWordLSAGForkContext F), banks : encWordLSAGForkBanks,
  reqWord : encBits, bank : encWordLSAGSignBank

private theorem lsagIdealEntries_polyBounded (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
      (reqWord : List Bool) (used : ℕ),
      let req := decoderWordLSAGSignReq.decode reqWord
      let pk := req.ring.getD req.signerIdx []
      let bank := banks.simBanks.getD used ⟨[], []⟩
      let keyImage := F.smul (ctx.desc, ctx.beta, pk)
      let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
        req.ring req.msg bank.sWords bank.cWords
      let outSig : WordLSAGSig :=
        ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
      (encWordLSAGSig outSig).length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D ∧
      (entries.map fun kv => 2 * (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length + 1).sum +
        (encProd (encList encBits) encBits (req.ring, req.msg)).length + pk.length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D := by
  have hreq : ComputableInPolyTime
      (fun x : LSAGPolyBoundIn F => decoderWordLSAGSignReq.decode x.reqWord)
      (encLSAGPolyBoundIn F) encWordLSAGSignReq := by fun_prop
  have hpk : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      (decoderWordLSAGSignReq.decode x.reqWord).ring.getD
        (decoderWordLSAGSignReq.decode x.reqWord).signerIdx [])
      (encLSAGPolyBoundIn F) encBits := by fun_prop
  have hki : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      F.smul (x.ctx.desc, x.ctx.beta, (decoderWordLSAGSignReq.decode x.reqWord).ring.getD
        (decoderWordLSAGSignReq.decode x.reqWord).signerIdx []))
      (encLSAGPolyBoundIn F) encBits := by fun_prop
  have h1 : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      let req := decoderWordLSAGSignReq.decode x.reqWord
      (⟨F.smul (x.ctx.desc, x.ctx.beta, req.ring.getD req.signerIdx []), x.bank.cWords.getD 0 [],
        x.bank.sWords.take req.ring.length⟩ : WordLSAGSig))
      (encLSAGPolyBoundIn F) encWordLSAGSig := by fun_prop
  have h2 : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      let req := decoderWordLSAGSignReq.decode x.reqWord
      (F.lsagIdealEntries x.ctx.desc x.ctx.tagBase
        (F.smul (x.ctx.desc, x.ctx.beta, req.ring.getD req.signerIdx []))
        req.ring req.msg x.bank.sWords x.bank.cWords).map fun kv =>
          (⟨kv.1, kv.2, 0⟩ : WordLSAGForkEntry))
      (encLSAGPolyBoundIn F) (encList encWordLSAGForkEntry) := by fun_prop
  have h3 : ComputableInPolyTime (fun x : LSAGPolyBoundIn F =>
      ((decoderWordLSAGSignReq.decode x.reqWord).ring,
        (decoderWordLSAGSignReq.decode x.reqWord).msg))
      (encLSAGPolyBoundIn F) (encProd (encList encBits) encBits) := by fun_prop
  obtain ⟨c, d, hlen⟩ := (h1.prod (h2.prod (h3.prod hpk))).polyBounded_length.exists_le
  refine ⟨c * 12 ^ d, d, fun ctx banks reqWord used => ?_⟩
  let bank := banks.simBanks.getD used ⟨[], []⟩
  have hbankLen : (encWordLSAGSignBank bank).length ≤ (encWordLSAGForkBanks banks).length + 2 := by
    dsimp only [bank]
    rw [List.getD_eq_getElem?_getD]
    cases hget : banks.simBanks[used]? with
    | none => simp
    | some b =>
      have := length_le_encList_of_mem encWordLSAGSignBank (List.mem_of_getElem? hget)
      simp only [Option.getD_some]
      enc_len [encWordLSAGForkBanks_apply]
  let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
    reqWord.length + 1
  have hIn : (encLSAGPolyBoundIn F ⟨ctx, banks, reqWord, bank⟩).length + 1 ≤ 12 * W := by
    dsimp only [W]
    enc_len [encLSAGPolyBoundIn_apply, encBits_apply] at hbankLen ⊢
  have hAll := ((hlen ⟨ctx, banks, reqWord, bank⟩).trans
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hIn d))).trans_eq
    (by rw [Nat.mul_pow, ← Nat.mul_assoc])
  rw [length_encProd, length_encProd, length_encProd, length_encList, List.map_map] at hAll
  dsimp only [Function.comp_def, encBits_apply, bank, W] at hAll
  exact ⟨by omega, by omega⟩

private theorem lsagForkStep_insert_inv (banks : WordLSAGForkBanks)
    (es : List (List Bool × List Bool)) (tb : List WordLSAGForkEntry)
    (hes : ∀ kv ∈ es, kv.2.length ≤ (encWordLSAGForkBanks banks).length)
    (htb : ∀ e ∈ tb, e.ans.length ≤ (encWordLSAGForkBanks banks).length ∧
      e.tag ≤ banks.answers.length) :
    ∀ e ∈ lsagInsertForkTable es tb,
      e.ans.length ≤ (encWordLSAGForkBanks banks).length ∧ e.tag ≤ banks.answers.length := by
  induction es generalizing tb with
  | nil => exact htb
  | cons kv rest ih =>
    refine ih _ (fun k hk => hes k (List.mem_cons_of_mem _ hk)) fun z hz => ?_
    unfold lsagInsertForkEntry at hz
    split_ifs at hz
    · exact htb z hz
    · exact (List.mem_cons.mp hz).elim
        (fun h => h ▸ ⟨hes kv (List.mem_cons_self ..), Nat.zero_le _⟩) (htb z)

private theorem lsagForkStep_sign_mem_ans {F : DecodablePrimeOrderGroupFamily}
    (banks : WordLSAGForkBanks) (d : F.Desc) (hWord keyImage : List Bool)
    (ring : List (List Bool)) (msg : List Bool) (used : ℕ) :
    let bank := banks.simBanks.getD used ⟨[], []⟩
    ∀ kv ∈ F.lsagIdealEntries d hWord keyImage ring msg bank.sWords bank.cWords,
      kv.2.length ≤ (encWordLSAGForkBanks banks).length := by
  intro bank kv hkv
  simp only [lsagIdealEntries, List.mem_map] at hkv
  rcases hkv with ⟨t, _, rfl⟩
  rw [List.getD_eq_getElem?_getD]
  cases hgc : bank.cWords[(t + 1) % ring.length]? with
  | none =>
    simp [List.getD_eq_getElem?_getD, hgc]
  | some cw =>
    have hcw := length_le_encList_of_mem encBits (List.mem_of_getElem? hgc)
    have hbl : (encWordLSAGSignBank bank).length ≤ (encWordLSAGForkBanks banks).length := by
      dsimp only [bank]; rw [List.getD_eq_getElem?_getD]
      cases hgb : banks.simBanks[used]? with
      | none =>
        have hnil : bank.cWords = [] := by simp [bank, hgb]
        simp [hnil] at hgc
      | some b =>
        have := length_le_encList_of_mem encWordLSAGSignBank (List.mem_of_getElem? hgb)
        simp only [Option.getD_some]; enc_len [encWordLSAGForkBanks_apply]
    simp only [List.getD_eq_getElem?_getD, hgc, Option.getD_some]
    simp only [encBits_apply] at hcw
    enc_len [encWordLSAGSignBank_apply] at hbl

private theorem lsagForkStep_sign_growth
    (state : WordLSAGForkState) (tbl' : List WordLSAGForkEntry)
    (pair : List (List Bool) × List Bool) (pk : List Bool) (B : ℕ)
    (htl : (encList encWordLSAGForkEntry tbl').length ≤
      (encList encWordLSAGForkEntry state.table).length + B)
    (hp : (encProd (encList encBits) encBits pair).length + pk.length ≤ B) :
    (encWordLSAGForkState ⟨tbl', pair :: state.signedPairs, pk :: state.signedHonestKeys,
      state.simIdx + 1, state.hashCount, state.used + 1⟩).length ≤
      (encWordLSAGForkState state).length + 10 * B + 20 := by
  simp only [encWordLSAGForkState_apply, length_encProd, encList_cons, List.length_append,
    length_delimit, encUnary_apply, List.length_replicate, encBits_apply]
  enc_len [encBits_apply] at hp

private theorem lsagForkState_used_len_le (ctxLen banksLen wordLen : ℕ)
    (state : WordLSAGForkState) :
    (encWordLSAGForkState { state with used := state.used + 1 }).length ≤
      (encWordLSAGForkState state).length + 20 * (ctxLen + banksLen + wordLen + 1) := by
  enc_len [encWordLSAGForkState_apply]

private theorem lsagForkStep_bound_20 (C D W : ℕ) (hWpos : 1 ≤ W) :
    20 * W ≤ max 20 (10 * C + 20) * W ^ max 1 D := by
  have hD := Nat.pow_le_pow_right hWpos (Nat.le_max_left 1 D)
  rw [pow_one] at hD
  exact (Nat.mul_le_mul_left 20 hD).trans (Nat.mul_le_mul_right _ (by omega))

private theorem forkInvariant_lsagForkStep_sign (F : DecodablePrimeOrderGroupFamily)
    {C D : ℕ}
    (hpoly : ∀ (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
      (reqWord : List Bool) (used : ℕ),
      let req := decoderWordLSAGSignReq.decode reqWord
      let pk := req.ring.getD req.signerIdx []
      let bank := banks.simBanks.getD used ⟨[], []⟩
      let keyImage := F.smul (ctx.desc, ctx.beta, pk)
      let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
        req.ring req.msg bank.sWords bank.cWords
      let outSig : WordLSAGSig :=
        ⟨keyImage, bank.cWords.getD 0 [], bank.sWords.take req.ring.length⟩
      (encWordLSAGSig outSig).length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D ∧
      (entries.map fun kv => 2 * (encWordLSAGForkEntry ⟨kv.1, kv.2, 0⟩).length + 1).sum +
        (encProd (encList encBits) encBits (req.ring, req.msg)).length + pk.length ≤
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          reqWord.length + 1) ^ D)
    (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) (word : List Bool)
    (state : WordLSAGForkState) (hinv : lsagForkInvariant banks state) :
    let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
      word.length + 1
    let res := F.lsagForkStep ctx banks (false, word) state
    lsagForkInvariant banks res.2 ∧ res.1.length ≤ C * W ^ D ∧
      (encWordLSAGForkState res.2).length ≤ (encWordLSAGForkState state).length +
        max 20 (10 * C + 20) * W ^ max 1 D := by
  rcases hinv with ⟨hc, htbl⟩
  let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
    word.length + 1
  have hWpos : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
  have hW1 := lsagForkStep_bound_20 C D W hWpos
  have h10 : 10 * (C * W ^ D) + 20 ≤ max 20 (10 * C + 20) * W ^ max 1 D := by
    have hD := Nat.pow_le_pow_right hWpos (Nat.le_max_right 1 D)
    have hWP : 1 ≤ W ^ max 1 D := Nat.one_le_pow (max 1 D) W hWpos
    calc 10 * (C * W ^ D) + 20
        ≤ 10 * C * W ^ max 1 D + 20 * W ^ max 1 D :=
          Nat.add_le_add (Nat.mul_assoc 10 C (W ^ D) ▸ Nat.mul_le_mul_left (10 * C) hD)
            (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 20 hWP)
      _ = (10 * C + 20) * W ^ max 1 D := (Nat.add_mul _ _ _).symm
      _ ≤ max 20 (10 * C + 20) * W ^ max 1 D := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hfail : lsagForkInvariant banks { state with used := state.used + 1 } ∧
      ([] : List Bool).length ≤ C * W ^ D ∧
      (encWordLSAGForkState { state with used := state.used + 1 }).length ≤
        (encWordLSAGForkState state).length + max 20 (10 * C + 20) * W ^ max 1 D :=
    ⟨⟨hc, htbl⟩, Nat.zero_le _,
      (lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
        (encWordLSAGForkBanks banks).length word.length state).trans (Nat.add_le_add_left hW1 _)⟩
  simp only [lsagForkStep, Bool.false_eq_true, ↓reduceIte]
  let req := decoderWordLSAGSignReq.decode word
  split_ifs with hpre hpk
  · let pk := req.ring.getD req.signerIdx []
    let bank := banks.simBanks.getD state.used ⟨[], []⟩
    let keyImage := F.smul (ctx.desc, ctx.beta, pk)
    let entries := F.lsagIdealEntries ctx.desc ctx.tagBase keyImage
      req.ring req.msg bank.sWords bank.cWords
    obtain ⟨hsig, hent⟩ := hpoly ctx banks word state.used
    have hmem := lsagForkStep_sign_mem_ans banks ctx.desc ctx.tagBase keyImage
      req.ring req.msg state.used
    have htl := lsagInsertForkTable_len_le entries state.table
    have hgr := lsagForkStep_sign_growth state (lsagInsertForkTable entries state.table)
      (req.ring, req.msg) pk (C * W ^ D)
      (htl.trans (Nat.add_le_add_left
        ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hent)) _))
      ((Nat.le_add_left _ _).trans (Nat.add_assoc _ _ _ ▸ hent))
    exact ⟨⟨hc, lsagForkStep_insert_inv banks entries state.table hmem htbl⟩,
      hsig, hgr.trans (Nat.add_le_add_left h10 _)⟩
  · exact hfail
  · exact hfail

private theorem forkInvariant_lsagForkStep_hash (F : DecodablePrimeOrderGroupFamily)
    (C D : ℕ) (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks) (word : List Bool)
    (state : WordLSAGForkState) (hinv : lsagForkInvariant banks state) :
    let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
      word.length + 1
    let res := F.lsagForkStep ctx banks (true, word) state
    lsagForkInvariant banks res.2 ∧ res.1.length ≤ max 20 (10 * C + 20) * W ^ max 1 D ∧
      (encWordLSAGForkState res.2).length ≤ (encWordLSAGForkState state).length +
        max 20 (10 * C + 20) * W ^ max 1 D := by
  rcases hinv with ⟨hc, htbl⟩
  let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
    word.length + 1
  have hWpos : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
  have hW1 := lsagForkStep_bound_20 C D W hWpos
  have hbanksW : (encWordLSAGForkBanks banks).length ≤ 20 * W := by
    dsimp only [W]
    omega
  have hst0 := (lsagForkState_used_len_le (encWordLSAGForkContext F ctx).length
    (encWordLSAGForkBanks banks).length word.length state).trans (Nat.add_le_add_left hW1 _)
  simp only [lsagForkStep, ↓reduceIte]
  cases hfind : state.table.find? (fun e => e.point == word) with
  | some e =>
    have ⟨he1, _⟩ := htbl e (List.mem_of_find?_eq_some hfind)
    exact ⟨⟨hc, htbl⟩, (he1.trans hbanksW).trans hW1, hst0⟩
  | none =>
    cases hget : banks.answers[state.hashCount]? with
    | none => exact ⟨⟨hc, htbl⟩, Nat.zero_le _, hst0⟩
    | some ans =>
      have hlt : state.hashCount < banks.answers.length := (List.getElem?_eq_some_iff.mp hget).1
      have hans := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
      simp only [encBits_apply] at hans
      have hbl : (encList encBits banks.answers).length ≤ (encWordLSAGForkBanks banks).length := by
        enc_len [encWordLSAGForkBanks_apply]
      have hbl2 : banks.answers.length ≤ (encWordLSAGForkBanks banks).length :=
        (length_le_length_encList encBits banks.answers).trans hbl
      have hst : (encWordLSAGForkState ⟨⟨word, ans, state.hashCount + 1⟩ :: state.table,
          state.signedPairs, state.signedHonestKeys, state.simIdx, state.hashCount + 1,
          state.used + 1⟩).length ≤ (encWordLSAGForkState state).length + 20 * W := by
        dsimp only [W]
        enc_len [encWordLSAGForkState_apply, encWordLSAGForkEntry_apply] at hans hbl hbl2 ⊢
      refine ⟨⟨hlt, fun e he => (List.mem_cons.mp he).elim
        (fun h => h ▸ ⟨hans.trans hbl, hlt⟩) (htbl e)⟩,
        ((hans.trans hbl).trans hbanksW).trans hW1,
        hst.trans (Nat.add_le_add_left hW1 _)⟩

private theorem forkInvariant_lsagForkStep (F : DecodablePrimeOrderGroupFamily) :
    ∃ C D : ℕ, ∀ (ctx : WordLSAGForkContext F) (banks : WordLSAGForkBanks)
      (request : Bool × List Bool) (state : WordLSAGForkState),
      lsagForkInvariant banks state →
      let res := F.lsagForkStep ctx banks request state
      lsagForkInvariant banks res.2 ∧
      res.1.length ≤ C * ((encWordLSAGForkContext F ctx).length +
        (encWordLSAGForkBanks banks).length + request.2.length + 1) ^ D ∧
      (encWordLSAGForkState res.2).length ≤ (encWordLSAGForkState state).length +
        C * ((encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
          request.2.length + 1) ^ D := by
  obtain ⟨C, D, hpoly⟩ := F.lsagIdealEntries_polyBounded
  refine ⟨max 20 (10 * C + 20), max 1 D, fun ctx banks request state hinv => ?_⟩
  rcases request with ⟨_ | _, word⟩
  · obtain ⟨h1, h2, h3⟩ := F.forkInvariant_lsagForkStep_sign hpoly ctx banks word state hinv
    let W := (encWordLSAGForkContext F ctx).length + (encWordLSAGForkBanks banks).length +
      word.length + 1
    have hWC : C * W ^ D ≤ max 20 (10 * C + 20) * W ^ max 1 D :=
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right
        (by dsimp only [W]; exact Nat.add_pos_right _ one_pos) (Nat.le_max_right 1 D))).trans
        (Nat.mul_le_mul_right _ (by omega))
    exact ⟨h1, h2.trans hWC, h3⟩
  · exact F.forkInvariant_lsagForkStep_hash C D ctx banks word state hinv

/-- Guarded saved-coin replay wrapper around a multi-tape PTM adversary. -/
@[expose] def lsagSavedReplay {F : DecodablePrimeOrderGroupFamily} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (input : WordLSAGForkContext F × List Bool) :
    FunctionOracleComp Bool (List Bool) :=
  let pub : WordLSAGPublicInput F := ⟨input.1.desc, input.1.tagBase, input.1.pkList⟩
  let fullIn := encProd encUnary (encWordLSAGPublicInput F) (input.1.secParam, pub)
  if fullIn.length ≤ pubC * (input.1.secParam + 1) ^ pubD then
    _root_.Turing.MultiTapePTM.runCoins machine
      (fun op word => ProbOracleComp.query (op, word))
      (input.2.take (c * (fullIn.length + 1) ^ d)) fullIn
  else pure []

private theorem isOraclePPTOn_lsagSavedReplay {F : DecodablePrimeOrderGroupFamily}
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ) :
    IsOraclePPTOn (encProd (encWordLSAGForkContext F) encBits) encBits
      (F.lsagSavedReplay machine c d pubC pubD) := by
  have _ := _root_.Turing.MultiTapePTM.isOraclePPTOn_runCoins machine
  realize_ppt [lsagSavedReplay]

/-- Execute `lsagSavedReplay` under the deterministic bank-backed oracle `lsagForkStep`. -/
@[expose] noncomputable def lsagForkRun {F : DecodablePrimeOrderGroupFamily}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c d pubC pubD : ℕ) (input : WordLSAGForkPassInput F) :
    ProbComp (List Bool × WordLSAGForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun req st => pure (F.lsagForkStep input.ctx input.banks req st)))
    (F.lsagSavedReplay machine c d pubC pubD (input.ctx, input.coins))).run ⟨[], [], [], 0, 0, 0⟩

/-- `lsagForkRun` is uniform strict PPT on encoded fork-pass inputs. -/
theorem isPPTOn_lsagForkRun {F : DecodablePrimeOrderGroupFamily}
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c d pubC pubD : ℕ) :
    IsPPTOn (encWordLSAGForkPassInput F) (encProd encBits encWordLSAGForkState)
      (F.lsagForkRun machine c d pubC pubD) := by
  obtain ⟨C, D, hstep⟩ := F.forkInvariant_lsagForkStep
  have hhandler : IsPPTOn
      (encProd (encWordLSAGForkPassInput F)
        (encProd (encProd encBool encBits) encWordLSAGForkState))
      (encProd encBits encWordLSAGForkState)
      (fun (caller, req, st) => pure (F.lsagForkStep caller.ctx caller.banks req st)) :=
    (F.computableInPolyTime_lsagForkStep).isPPTOn
  refine (F.isOraclePPTOn_lsagSavedReplay machine c d pubC pubD).run_interpret_preprocess
    (input := encWordLSAGForkPassInput F) (operationEncoding := encBool)
    (stateEncoding := encWordLSAGForkState)
    (handler := fun caller req st => pure (F.lsagForkStep caller.ctx caller.banks req st))
    (prepare := fun caller => (caller.ctx, caller.coins))
    (initial := fun _ => (⟨[], [], [], 0, 0, 0⟩ : WordLSAGForkState))
    (resources := fun caller word =>
      C * ((encWordLSAGForkPassInput F caller).length + word.length + 1) ^ D)
    (by realize_ppt) hhandler (ComputableInPolyTime.const _)
    (fun caller st => lsagForkInvariant caller.banks st) (fun _ => ⟨Nat.zero_le _, by simp⟩)
    (by realize_ppt) ?_
  intro caller req st hst res hres
  simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hres
  subst hres
  obtain ⟨hinv, hrep, hgro⟩ := hstep caller.ctx caller.banks req st hst
  have hle : (encWordLSAGForkContext F caller.ctx).length +
      (encWordLSAGForkBanks caller.banks).length + req.2.length + 1 ≤
      (encWordLSAGForkPassInput F caller).length + req.2.length + 1 := by
    enc_len [encWordLSAGForkPassInput_apply]
  have hpow := Nat.pow_le_pow_left hle D
  exact ⟨hinv, hrep.trans (Nat.mul_le_mul_left C hpow),
    hgro.trans (Nat.add_le_add_left (Nat.mul_le_mul_left C hpow) _)⟩

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
