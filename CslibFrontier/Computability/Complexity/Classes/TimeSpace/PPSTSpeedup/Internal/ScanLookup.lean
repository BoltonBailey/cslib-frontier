/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup.Internal.ClockShift
public import CslibFrontier.Computability.Complexity.HPV.BlockTrajectory
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ChoiceTable
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Streaming schedule scans, table lookup, and input-window extraction

Internal data-access and streaming primitives for the PPST (1983) `Σ₄TIME` verifier:

* `Cslib.Complexity.PPST.findPosByVal`, `Cslib.Complexity.PPST.scanPosAt`,
  `Cslib.Complexity.PPST.scanPrevAt` (`encScanPrevQuery`): single-pass `streamFold_pair_final`
  scans recovering table positions, schedule coordinates, and work-tape providers.
* `Cslib.Complexity.PPST.fetchAt`, `Cslib.Complexity.PPST.lookupInTable` (`encTableLookupIn`),
  `Cslib.Complexity.PPST.lookupProvider` (`encProviderLookupIn`),
  `Cslib.Complexity.PPST.extractXWin` (`encExtractXWinIn`): linear-time indexed fetch, table and
  two-table provider lookup, and shifted `3 * b`-bit input-window extraction.
-/

namespace Cslib.Complexity.PPST

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open _root_.Turing.MultiTapeNTM.ChoiceTable Cslib.Complexity.HPV

/-! ### Part 1: Query encodings and shared `encPi` length helpers -/

@[expose] public section

/-- One-epoch move vector across the input tape (`none`) and `k` work tapes (`some h`). -/
abbrev MoveVec (k : ℕ) := Option (Fin k) → SignType

/-- State of the single-pass schedule-position scan `scanPosAt`. -/
structure ScanPosState (k : ℕ) where
  /-- Current epoch index during the fold. -/
  cur : ℕ
  /-- Target epoch index to snapshot. -/
  target : ℕ
  /-- Running cumulative head block positions. -/
  pos : Option (Fin k) → ℤ
  /-- Snapshotted block position at `target`. -/
  savedPos : Option (Fin k) → ℤ
  /-- Snapshotted move vector at `target`. -/
  savedMove : MoveVec k

/-- Query record `(target, base, stream)` for `scanPrevAt_inO`. -/
structure ScanPrevQuery (k : ℕ) where
  /-- Target epoch index `u`. -/
  target : ℕ
  /-- Work-head base positions `Fin k → ℤ`. -/
  base : Fin k → ℤ
  /-- Encoded frame stream `σFrames`. -/
  stream : List (List Bool)

noncomputable section

/-- Framed encoding of `ScanPosState k`. -/
enc_structure encScanPosState (k : ℕ) : ScanPosState k where
  cur : encNat,
  target : encNat,
  pos : (encPi (Index := Option (Fin k)) encIntBin),
  savedPos : (encPi (Index := Option (Fin k)) encIntBin),
  savedMove : (encFinite (MoveVec k))

/-- Encoding for an optional provider `(epochIdx, slot : Fin 3)`. -/
def encPrevEntry : Option (ℕ × Fin 3) ↪ List Bool :=
  encOption (encProd encNat (encFinite (Fin 3)))

/-- Right-nested `encProd` layout for `ScanPrevQuery k`:
`encProd encNat (encProd (encPi (Index := Fin k) encIntBin) (encList encBits))` in field order
`(target, base, stream)`, with `target` in binary (`encNat`) and `base` using signed binary
integers (`encIntBin`). -/
enc_structure encScanPrevQuery (k : ℕ) : ScanPrevQuery k where
  target : encNat,
  base : (encPi (Index := Fin k) encIntBin),
  stream : (encList encBits)

end

/-- Input record `(target, idx, views)` for `lookupInTable_inO`, agreeing bit-for-bit
with `encProd encNat (encProd (encList encBits) (encList encBits))`. -/
structure TableLookupIn where
  /-- Target epoch index to find. -/
  target : ℕ
  /-- Table index list. -/
  idx : List (List Bool)
  /-- Table view list. -/
  views : List (List Bool)

/-- Right-nested encoding of `TableLookupIn`, agreeing bit-for-bit with
`encProd encNat (encProd (encList encBits) (encList encBits))`. -/
enc_structure encTableLookupIn : TableLookupIn where
  target : encNat,
  idx : (encList encBits),
  views : (encList encBits)

/-- 5-field input record `(target, jIdx, jViews, aIdx, aViews)` for `lookupProvider_inO`. -/
structure ProviderLookupIn where
  /-- Target epoch index to look up. -/
  target : ℕ
  /-- `J`-table indices. -/
  jIdx : List (List Bool)
  /-- `J`-table views. -/
  jViews : List (List Bool)
  /-- `A`-table indices. -/
  aIdx : List (List Bool)
  /-- `A`-table views. -/
  aViews : List (List Bool)

/-- Flattened right-nested `encProd` encoding of `ProviderLookupIn` (`target` in binary
`encNat`, `jIdx`, `jViews`, `aIdx`, `aViews` via `encList encBits`). -/
enc_structure encProviderLookupIn : ProviderLookupIn where
  target : encNat,
  jIdx : (encList encBits),
  jViews : (encList encBits),
  aIdx : (encList encBits),
  aViews : (encList encBits)

/-- Structured view of `(raw, blockWidth, blockIdx)` used inside `extractXWin_inO`, agreeing
bit-for-bit with `encProd encBits (encProd encNat encIntBin)`. -/
structure ExtractXWinIn where
  /-- Input tape bitstring `x`. -/
  raw : List Bool
  /-- Block width `b`. -/
  blockWidth : ℕ
  /-- Signed head block index `j`. -/
  blockIdx : ℤ

/-- Right-nested encoding of `ExtractXWinIn`, agreeing bit-for-bit with
`encProd encBits (encProd encNat encIntBin)`. -/
enc_structure encExtractXWinIn : ExtractXWinIn where
  raw : encBits,
  blockWidth : encNat,
  blockIdx : encIntBin

end

public section

private lemma inO_mono_same {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {T B : α → ℕ}
    (hf : ComputableInOWithOutput f encIn encOut T T) (c : ℕ)
    (hT : ∀ x, T x ≤ c * (B x + 1)) :
    ComputableInOWithOutput f encIn encOut B B :=
  hf.mono c hT hT

private lemma length_encNat_add_le {c j m L : ℕ} (hc : c.size ≤ L) (hj : j ≤ m) :
    (encNat (c + j)).length ≤ L + m.size + 1 :=
  (length_encNat_eq_size _).trans_le <|
    ((Nat.size_le_size (by omega : c + j ≤ c + m)).trans (Nat.size_add_le c m)).trans (by omega)

private lemma natAbs_add_signType_le (z : ℤ) (s : SignType) :
    (z + (s : ℤ)).natAbs ≤ z.natAbs + 1 :=
  (Int.natAbs_add_le z (s : ℤ)).trans (Nat.add_le_add_left (by cases s <;> decide) _)

private def moveVecZero (k : ℕ) : MoveVec k := fun _ => 0

/-- Uniform encoding-length bound for `encPi` indexed by `Fin k × Fin 3`. -/
lemma length_encPi_fin_prod3_le {k : ℕ} {α : Type} (enc : α ↪ List Bool)
    (f : Fin k × Fin 3 → α) {B : ℕ} (h : ∀ hd, (enc (f hd)).length ≤ B) :
    (encPi enc f).length ≤ 3 * k * (2 * B + 1) := by
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm k 3] using
    length_encPi_le enc f (bound := B) h

/-! ### Part 2: Shared `streamFold_pair_final` linear driver -/

private lemma streamFold_linear_inO {ι σ ω : Type}
    {encIn : ι ↪ List Bool} {encS : σ ↪ List Bool} {encOut : ω ↪ List Bool}
    {g : ι → ω} {init : ι → σ} {elems : ι → List (List Bool)}
    {next : σ × List Bool → σ} {finish : σ → ω} {B : ι → ℕ} {C K C₀ : ℕ}
    (hinit : ComputableInOWithOutput (fun p => (init p, elems p)) encIn
      (encProd encS (encList encBits)) (fun p => (encIn p).length) (fun p => (encIn p).length))
    (hstep : ComputableInPolyTime next (encProd encS encBits) encS)
    (hfinish : ComputableInPolyTime finish encS encOut)
    (hg : ∀ p, g p = finish ((elems p).foldl (fun s a => next (s, a)) (init p)))
    (hC : 1 ≤ C)
    (hS : ∀ (q : σ × List (List Bool)) j, j ≤ q.2.length →
      (encS (streamState q.1 next q.2 j)).length ≤
        C * (q.2.length.size + (encS q.1).length + listMax List.length q.2 + 4))
    (hB : ∀ p, (elems p).length.size + listMax List.length (elems p) + 1 ≤ B p)
    (hinit_len : ∀ p, (encS (init p)).length ≤ K * B p + C₀) :
    ∃ d : ℕ, ComputableInOWithOutput g encIn encOut
      (fun p => (encIn p).length + ((elems p).length + 1) * (B p) ^ d)
      (fun p => (encIn p).length + (B p) ^ d) := by
  obtain ⟨d, hfold⟩ := ComputableInOWithOutput.streamFold_pair_final hstep hfinish hS fun q j hj =>
    by
    have hmem := le_listMax (f := List.length) (List.getElem_mem hj)
    simp only [encBits_apply]
    exact (hmem.trans (by omega)).trans (Nat.le_mul_of_pos_left _ hC)
  let M := C * (K + C₀ + 4) + 1
  have hMd : 1 ≤ M ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow (p : ι) :
      (C * ((elems p).length.size + (encS (init p)).length +
        listMax List.length (elems p) + 4) + 1) ^ d ≤ M ^ d * (B p) ^ d := by
    have hBp := hB p
    have hi := hinit_len p
    have harg : (elems p).length.size + (encS (init p)).length +
        listMax List.length (elems p) + 4 ≤ (K + C₀ + 4) * B p := by
      nlinarith [Nat.zero_le C₀, Nat.zero_le K]
    have hL : C * ((elems p).length.size + (encS (init p)).length +
        listMax List.length (elems p) + 4) + 1 ≤ M * B p := by
      dsimp only [M]
      nlinarith [Nat.zero_le C]
    exact (Nat.pow_le_pow_left hL d).trans_eq (mul_pow M (B p) d)
  have hcomb (N x y : ℕ) (hxy : x ≤ M ^ d * y) : N + x ≤ (M ^ d + 1) * (N + y + 1) := by
    nlinarith [Nat.zero_le N, Nat.zero_le y, hMd]
  refine ⟨d, ((hfold.comp hinit).of_enc_eq fun p => congrArg encOut (hg p)).mono (M ^ d + 1)
    (fun p => hcomb _ _ _ (by
      have := Nat.mul_le_mul_left ((elems p).length + 1) (hpow p)
      dsimp only
      nlinarith [Nat.zero_le (elems p).length]))
    (fun p => hcomb _ _ _ (hpow p))⟩

/-! ### Part 3: Index-table lookup (`findPosByVal`) -/

private structure FindIdxState where
  cur : ℕ
  target : ℕ
  found : Option ℕ

private enc_structure encFindIdxState : FindIdxState where
  cur : encNat,
  target : encNat,
  found : (encOption encNat)

private def findIdxStep : FindIdxState × List Bool → FindIdxState
  | (st, w) =>
    ⟨st.cur + 1, st.target,
      match st.found with
      | some pos => some pos
      | none => if ofBits w = st.target then some st.cur else none⟩

/-- Return the first position `p` in `xs` with `ofBits xs[p] = target`, if any. -/
def findPosByVal (target : ℕ) (xs : List (List Bool)) : Option ℕ :=
  (xs.foldl (fun s a => findIdxStep (s, a)) ⟨0, target, none⟩).found

private lemma findIdx_foldl_found_some (ys : List (List Bool)) (s : FindIdxState) (q : ℕ)
    (h : s.found = some q) :
    (ys.foldl (fun s a => findIdxStep (s, a)) s).found = some q := by
  induction ys generalizing s with
  | nil => exact h
  | cons _ _ ih => exact ih _ (by simp [findIdxStep, h])

private lemma findIdx_foldl_bounds (xs : List (List Bool)) (st : FindIdxState) :
    let res := xs.foldl (fun s a => findIdxStep (s, a)) st
    res.cur = st.cur + xs.length ∧ res.target = st.target ∧
      ∀ p, res.found = some p → (st.found = some p ∨ p < st.cur + xs.length) := by
  induction xs generalizing st with
  | nil => exact ⟨by simp, rfl, fun _ hp => Or.inl hp⟩
  | cons w xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hcur, htgt, hbound⟩ := ih (findIdxStep (st, w))
    have hstep_cur : (findIdxStep (st, w)).cur = st.cur + 1 := rfl
    refine ⟨by omega, htgt, fun p hp =>
      (hbound p hp).elim (fun hst' => ?_) (fun _ => Or.inr (by omega))⟩
    cases hf : st.found with
    | some _ =>
      simp only [findIdxStep, hf] at hst'
      exact Or.inl hst'
    | none =>
      simp only [findIdxStep, hf] at hst'
      split_ifs at hst'
      injection hst'
      exact Or.inr (by omega)

private lemma findIdx_foldl_none_iff (xs : List (List Bool)) (st : FindIdxState)
    (hnone : st.found = none) (p : ℕ) :
    (xs.foldl (fun s a => findIdxStep (s, a)) st).found = some p ↔
      ∃ (j : ℕ) (hj : j < xs.length), p = st.cur + j ∧ ofBits xs[j] = st.target ∧
        ∀ (j' : ℕ) (hj' : j' < j), ofBits xs[j'] ≠ st.target := by
  induction xs generalizing st with
  | nil => simp [hnone]
  | cons w xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    by_cases hw : ofBits w = st.target
    · rw [findIdx_foldl_found_some xs _ st.cur (by simp [findIdxStep, hnone, hw]),
        Option.some.injEq]
      refine ⟨fun h => ⟨0, Nat.succ_pos _, by omega, hw, fun _ h' => absurd h' (Nat.not_lt_zero _)⟩,
        fun ⟨j, _, h1, _, hmin⟩ => ?_⟩
      cases j with
      | zero => omega
      | succ j => exact absurd hw (hmin 0 (Nat.succ_pos j))
    · rw [ih _ (by simp [findIdxStep, hnone, hw])]
      dsimp only [findIdxStep]
      refine ⟨fun ⟨j, hj, h1, heq, hmin⟩ => ⟨j + 1, Nat.succ_lt_succ hj, by omega, heq, ?_⟩,
        fun ⟨j, hj, h1, heq, hmin⟩ => ?_⟩
      · intro j' hj'
        cases j' with
        | zero => exact hw
        | succ j' => exact hmin j' (Nat.lt_of_succ_lt_succ hj')
      cases j with
      | zero => exact absurd heq hw
      | succ j =>
        exact ⟨j, Nat.lt_of_succ_lt_succ hj, by omega, heq,
          fun j' hj' => hmin (j' + 1) (Nat.succ_lt_succ hj')⟩

/-- Exact characterization of `findPosByVal target xs = some p`. -/
lemma findPosByVal_eq_some_iff {target : ℕ} {xs : List (List Bool)} {p : ℕ} :
    findPosByVal target xs = some p ↔
      ∃ hp : p < xs.length, ofBits xs[p] = target ∧
        ∀ j (hj : j < p), ofBits xs[j] ≠ target := by
  rw [findPosByVal, findIdx_foldl_none_iff xs ⟨0, target, none⟩ rfl p]
  refine ⟨fun ⟨j, hj, h1, heq, hmin⟩ => ?_,
    fun ⟨hp, heq, hmin⟩ => ⟨p, hp, (zero_add p).symm, heq, hmin⟩⟩
  subst h1
  simpa only [zero_add] using ⟨hj, heq, hmin⟩

/-- If some entry of `xs` decodes to `target`, then `findPosByVal target xs` succeeds. -/
lemma findPosByVal_eq_some_of_mem {target : ℕ} {xs : List (List Bool)}
    (h : ∃ j : Fin xs.length, ofBits xs[j.val] = target) :
    ∃ p, findPosByVal target xs = some p := by
  classical
  have hex : ∃ j, ∃ hj : j < xs.length, ofBits xs[j] = target :=
    let ⟨j, hj⟩ := h
    ⟨j.val, j.isLt, hj⟩
  obtain ⟨hp, heq⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, findPosByVal_eq_some_iff.mpr ⟨hp, heq, fun _ hj hjeq =>
    Nat.find_min hex hj ⟨hj.trans hp, hjeq⟩⟩⟩

private lemma findPosByVal_inO :
    ∃ d : ℕ, ComputableInOWithOutput (fun p : ℕ × List (List Bool) => findPosByVal p.1 p.2)
      (encProd encNat (encList encBits)) (encOption encNat)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length + 1) * (p.2.length.size + p.1.size + listMax List.length p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length.size + p.1.size + listMax List.length p.2 + 1) ^ d) := by
  have hstep : ComputableInPolyTime findIdxStep
      (encProd encFindIdxState encBits) encFindIdxState := by
    have hfound :=
      ((encFindIdxState_found_polyTime (ComputableInPolyTime.fst _ _)).optionElimWithInput
        (body := fun _ pos => some pos)
        (by polytime : ComputableInPolyTime (fun p : FindIdxState × List Bool =>
          if ofBits p.2 = p.1.target then some p.1.cur else none)
          (encProd encFindIdxState encBits) (encOption encNat))
        ((ComputableInPolyTime.optionSome encNat).comp (ComputableInPolyTime.snd _ _))).of_enc_eq
      (g := fun p : FindIdxState × List Bool => match p.1.found with
        | some pos => some pos
        | none => if ofBits p.2 = p.1.target then some p.1.cur else none)
      fun p => by cases p.1.found <;> rfl
    exact encFindIdxState_mk_polyTime (by polytime)
      (encFindIdxState_target_polyTime (ComputableInPolyTime.fst _ _)) hfound
  have hinit := inO_mono_len ((encFindIdxState_mk_inO (ComputableInOWithOutput.const 0)
      (ComputableInOWithOutput.fst encNat (encList encBits))
      (ComputableInOWithOutput.const (encMid := encOption encNat) none)).prod
    (ComputableInOWithOutput.snd encNat (encList encBits))) 8 fun _ => by omega
  exact streamFold_linear_inO (encIn := encProd encNat (encList encBits))
    (encS := encFindIdxState) (encOut := encOption encNat) (C := 8) (K := 4) (C₀ := 4)
    (g := fun p => findPosByVal p.1 p.2) (init := fun p => ⟨0, p.1, none⟩) (elems := Prod.snd)
    (B := fun p => p.2.length.size + p.1.size + listMax List.length p.2 + 1)
    hinit hstep (encFindIdxState_found_polyTime ComputableInPolyTime.id') (fun _ => rfl)
    (by decide) (fun q j hj => by
      obtain ⟨hcur, htgt, hbound⟩ := findIdx_foldl_bounds (q.2.take j) q.1
      have hlen_tk : (q.2.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
      unfold streamState
      set s := (q.2.take j).foldl (fun s a => findIdxStep (s, a)) q.1
      have hq_cur : q.1.cur.size ≤ (encFindIdxState q.1).length := by
        simpa only [length_encNat_eq_size] using encFindIdxState_cur_length_le q.1
      have hq_tgt : (encNat s.target).length ≤ (encFindIdxState q.1).length :=
        htgt ▸ encFindIdxState_target_length_le q.1
      have hcur_le : (encNat s.cur).length ≤ (encFindIdxState q.1).length + q.2.length.size + 1 :=
        (show s.cur = q.1.cur + j from hlen_tk ▸ hcur) ▸ length_encNat_add_le hq_cur hj
      have hfnd_le : (encOption encNat s.found).length ≤
          (encFindIdxState q.1).length + q.2.length.size + 2 := by
        cases hf : s.found with
        | none => simp
        | some pos =>
          rcases hbound pos hf with hq | hlt
          · have := encFindIdxState_found_length_le q.1
            rw [hq] at this
            omega
          · have := (Nat.size_le_size (by omega : pos ≤ q.1.cur + q.2.length)).trans
              (Nat.size_add_le _ _)
            enc_len [encOption_some, length_encNat_eq_size]
      enc_len [encFindIdxState_apply, encFindIdxStateFields] at hq_tgt hcur_le hfnd_le ⊢)
    (fun _ => by omega)
    (fun p => by
      enc_len [encFindIdxState_apply, encFindIdxStateFields, length_encNat_eq_size, Nat.size_zero])

/-! ### Part 4: Schedule scans (`scanPosAt` and `scanPrevAt`) -/

/-- Total finite decoder for `MoveVec k`. -/
noncomputable def decodeMoveVec (k : ℕ) : List Bool → MoveVec k :=
  letI : Nonempty (MoveVec k) := ⟨moveVecZero k⟩
  (Decoder.finite (MoveVec k)).decode

/-- `decodeMoveVec` is a left inverse to `encFinite (MoveVec k)`. -/
lemma decodeMoveVec_enc (k : ℕ) (m : MoveVec k) :
    decodeMoveVec k (encFinite (MoveVec k) m) = m := by
  let _ : Nonempty (MoveVec k) := ⟨moveVecZero k⟩
  exact (Decoder.finite (MoveVec k)).decode_enc m

private noncomputable def scanPosStep (k : ℕ) : ScanPosState k × List Bool → ScanPosState k
  | (st, w) =>
    let m := decodeMoveVec k w
    ⟨st.cur + 1, st.target, fun head => st.pos head + (m head : ℤ),
      if st.cur = st.target then st.pos else st.savedPos,
      if st.cur = st.target then m else st.savedMove⟩

/-- Single-pass fold recovering `scheduleBlock σ target` and `σ target` from encoded frames. -/
noncomputable def scanPosAt (k : ℕ) (target : ℕ) (σ_frames : List (List Bool)) :
    ScanPosState k :=
  σ_frames.foldl (fun s a => scanPosStep k (s, a))
    ⟨0, target, fun _ => 0, fun _ => 0, moveVecZero k⟩

/-- Decode a list of encoded move-vector frames into a `Schedule k σ_frames.length`. -/
@[expose] noncomputable def scheduleOfFrames (k : ℕ) (σ_frames : List (List Bool)) :
    Schedule k σ_frames.length :=
  fun i => decodeMoveVec k σ_frames[i.val]

private lemma scanPos_foldl_abs_bound (k : ℕ) (ys : List (List Bool)) (s : ScanPosState k) :
    let r := ys.foldl (fun s a => scanPosStep k (s, a)) s
    r.cur = s.cur + ys.length ∧ r.target = s.target ∧
      (∀ head, (r.pos head).natAbs ≤ (s.pos head).natAbs + ys.length) ∧
      (∀ head, (r.savedPos head).natAbs ≤
        max (s.savedPos head).natAbs ((s.pos head).natAbs + ys.length)) := by
  induction ys generalizing s with
  | nil => exact ⟨by simp, rfl, fun _ => by simp, fun _ => by simp⟩
  | cons w ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2, h3, h4⟩ := ih (scanPosStep k (s, w))
    have hscur : (scanPosStep k (s, w)).cur = s.cur + 1 := rfl
    have hstep_abs (head : Option (Fin k)) :
        ((scanPosStep k (s, w)).pos head).natAbs ≤ (s.pos head).natAbs + 1 :=
      natAbs_add_signType_le (s.pos head) (decodeMoveVec k w head)
    refine ⟨by omega, h2, fun head => ?_, fun head => ?_⟩
    · have := h3 head
      have := hstep_abs head
      omega
    have h4' := h4 head
    have hsp : (scanPosStep k (s, w)).savedPos head =
        if s.cur = s.target then s.pos head else s.savedPos head := by
      dsimp only [scanPosStep]
      split_ifs <;> rfl
    rw [hsp] at h4'
    have := hstep_abs head
    split_ifs at h4' <;> omega

private lemma scanPos_foldl_inv (k : ℕ) (σ_frames : List (List Bool)) (target : ℕ)
    (j : ℕ) (hj : j ≤ σ_frames.length) :
    let st := (σ_frames.take j).foldl (fun s a => scanPosStep k (s, a))
      ⟨0, target, fun _ => 0, fun _ => 0, moveVecZero k⟩
    st.cur = j ∧ st.target = target ∧
      st.pos = scheduleBlock (scheduleOfFrames k σ_frames) j ∧
      (∀ head, (st.savedPos head).natAbs ≤ j) ∧
      (∀ ht : target < j, st.savedPos = scheduleBlock (scheduleOfFrames k σ_frames) target ∧
        st.savedMove = scheduleOfFrames k σ_frames ⟨target, by omega⟩) := by
  induction j with
  | zero => exact ⟨rfl, rfl, rfl, fun _ => by simp, fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ j ih =>
    have hj' : j < σ_frames.length := by omega
    obtain ⟨hcur, htgt, hpos, hsp, hsaved⟩ := ih hj'.le
    rw [List.take_succ_eq_append_getElem hj', List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (σ_frames.take j).foldl (fun s a => scanPosStep k (s, a))
      ⟨0, target, fun _ => 0, fun _ => 0, moveVecZero k⟩
    have hpos_abs (head : Option (Fin k)) : (st.pos head).natAbs ≤ j := by
      have habs := (scanPos_foldl_abs_bound k (σ_frames.take j)
        ⟨0, target, fun _ => 0, fun _ => 0, moveVecZero k⟩).2.2.1 head
      simpa only [List.length_take, Nat.min_eq_left hj'.le, Int.natAbs_zero, zero_add] using habs
    dsimp only [scanPosStep]
    refine ⟨by omega, htgt, funext fun head => by
      rw [hpos, scheduleBlock_succ _ hj' head, scheduleOfFrames], fun head => ?_, fun hlt => ?_⟩
    · split_ifs
      · exact (hpos_abs head).trans (Nat.le_succ _)
      · exact (hsp head).trans (Nat.le_succ _)
    · by_cases heq : j = target
      · subst heq
        rw [hcur, htgt, ite_eq_left rfl, ite_eq_left rfl]
        exact ⟨hpos, rfl⟩
      · rw [hcur, htgt, ite_eq_right heq, ite_eq_right heq]
        exact hsaved (by omega)

/-- Specification of `scanPosAt`: `savedPos` coordinates have `natAbs ≤ σ_frames.length`, and
for `target < σ_frames.length`, `savedPos` and `savedMove` equal the decoded schedule values. -/
lemma scanPosAt_spec (k : ℕ) (σ_frames : List (List Bool)) (target : ℕ) :
    (∀ head, ((scanPosAt k target σ_frames).savedPos head).natAbs ≤ σ_frames.length) ∧
    (∀ ht : target < σ_frames.length,
      (scanPosAt k target σ_frames).savedPos = scheduleBlock (scheduleOfFrames k σ_frames) target ∧
      (scanPosAt k target σ_frames).savedMove = scheduleOfFrames k σ_frames ⟨target, ht⟩) := by
  have h := scanPos_foldl_inv k σ_frames target σ_frames.length le_rfl
  rw [List.take_length] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Length bound for `encPi encIntBin f` from a uniform `natAbs.size` bound `B`. -/
lemma length_encPi_intBin_le_of_size {ι : Type} [Fintype ι]
    {f : ι → ℤ} {B : ℕ} (h : ∀ i, (f i).natAbs.size ≤ B) :
    (encPi encIntBin f).length ≤ Fintype.card ι * (2 * (B + 1) + 1) :=
  length_encPi_le encIntBin f (bound := B + 1) fun i => by
    rw [length_encIntBin]
    have := h i
    omega

private lemma length_encPi_intBin_le_of_step {ι : Type} [Fintype ι] {f₀ f₁ f : ι → ℤ} {L n : ℕ}
    (h₀ : (encPi encIntBin f₀).length ≤ L) (h₁ : (encPi encIntBin f₁).length ≤ L)
    (hf : ∀ i, (f i).natAbs ≤ max (f₁ i).natAbs ((f₀ i).natAbs + n)) :
    (encPi encIntBin f).length ≤ Fintype.card ι * (2 * (L + n.size + 2) + 1) :=
  length_encPi_intBin_le_of_size fun i => by
    have hle₀ := (length_le_encPi encIntBin f₀ i).trans h₀
    have hle₁ := (length_le_encPi encIntBin f₁ i).trans h₁
    rw [length_encIntBin] at hle₀ hle₁
    have hadd := Nat.size_add_le (f₀ i).natAbs n
    have hsz := Nat.size_le_size (hf i)
    rcases le_total (f₁ i).natAbs ((f₀ i).natAbs + n) with h | h
    · rw [max_eq_right h] at hsz
      omega
    · rw [max_eq_left h] at hsz
      omega

private lemma scanPos_streamState_len_le (k : ℕ) (q : ScanPosState k × List (List Bool))
    {j : ℕ} (hj : j ≤ q.2.length) :
    (encScanPosState k (streamState q.1 (scanPosStep k) q.2 j)).length ≤
      (16 * (k + 1) + 2 * Nat.card (MoveVec k) + 16) *
        (q.2.length.size + (encScanPosState k q.1).length + listMax List.length q.2 + 4) := by
  obtain ⟨hcur, htgt, hpos_abs, hsp_abs⟩ := scanPos_foldl_abs_bound k (q.2.take j) q.1
  have htk : (q.2.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
  unfold streamState
  set s := (q.2.take j).foldl (fun s a => scanPosStep k (s, a)) q.1
  have hinit_cur : q.1.cur.size ≤ (encScanPosState k q.1).length := by
    simpa only [length_encNat_eq_size] using encScanPosState_cur_length_le k q.1
  have hs_cur : (encNat s.cur).length ≤ (encScanPosState k q.1).length + q.2.length.size + 1 :=
    (show s.cur = q.1.cur + j from htk ▸ hcur) ▸ length_encNat_add_le hinit_cur hj
  have hs_tgt : (encNat s.target).length ≤ (encScanPosState k q.1).length :=
    htgt ▸ encScanPosState_target_length_le k q.1
  have hpi_le {f₁ f : Option (Fin k) → ℤ}
      (h₁ : (encPi encIntBin f₁).length ≤ (encScanPosState k q.1).length)
      (hf : ∀ head, (f head).natAbs ≤ max (f₁ head).natAbs ((q.1.pos head).natAbs + q.2.length)) :
      (encPi encIntBin f).length ≤
        (k + 1) * (2 * ((encScanPosState k q.1).length + q.2.length.size + 2) + 1) := by
    simpa only [Fintype.card_option, Fintype.card_fin] using
      length_encPi_intBin_le_of_step (encScanPosState_pos_length_le k q.1) h₁ hf
  have hs_pos := hpi_le (encScanPosState_pos_length_le k q.1) fun head =>
    ((hpos_abs head).trans (Nat.add_le_add_left (by omega) _)).trans (le_max_right _ _)
  have hs_sp := hpi_le (encScanPosState_savedPos_length_le k q.1) fun head =>
    (hsp_abs head).trans (max_le_max le_rfl (Nat.add_le_add_left (by omega) _))
  have hs_sm := length_encFinite_lt s.savedMove
  have hlen : (encScanPosState k s).length =
      2 * (encNat s.cur).length + 1 + (2 * (encNat s.target).length + 1 +
      (2 * (encPi encIntBin s.pos).length + 1 + (2 * (encPi encIntBin s.savedPos).length + 1 +
      (encFinite (MoveVec k) s.savedMove).length))) := by
    simp only [encScanPosState_apply, encScanPosStateFields, length_encProd]
  nlinarith

private lemma decodeMoveVec_polyTime {α : Type} (k : ℕ) (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : α × List Bool => decodeMoveVec k p.2)
      (encProd encA encBits) (encFinite (MoveVec k)) := by
  let _ : Nonempty (MoveVec k) := ⟨moveVecZero k⟩
  exact (Decoder.finite (MoveVec k)).computableInPolyTime.comp (ComputableInPolyTime.snd _ _)

/-- Linear-pass `ComputableInOWithOutput` bound for `scanPosAt`. -/
lemma scanPosAt_inO (k : ℕ) :
    ∃ d : ℕ, ComputableInOWithOutput (fun p : ℕ × List (List Bool) => scanPosAt k p.1 p.2)
      (encProd encNat (encList encBits)) (encScanPosState k)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length + 1) * (p.2.length.size + p.1.size + listMax List.length p.2 + 1) ^ d)
      (fun p => (encProd encNat (encList encBits) p).length +
        (p.2.length.size + p.1.size + listMax List.length p.2 + 1) ^ d) := by
  have hstep : ComputableInPolyTime (scanPosStep k)
      (encProd (encScanPosState k) encBits) (encScanPosState k) := by
    have hm := decodeMoveVec_polyTime k (encScanPosState k)
    have hfst := ComputableInPolyTime.fst (encScanPosState k) encBits
    have hpos := encScanPosState_pos_polyTime k hfst
    have heq := ComputableInPolyTime.decide_eq' (encScanPosState_cur_polyTime k hfst)
      (encScanPosState_target_polyTime k hfst)
    exact encScanPosState_mk_polyTime k (by polytime) (encScanPosState_target_polyTime k hfst)
      (ComputableInPolyTime.pi fun head =>
        ComputableInPolyTime.intBin_add'
          ((ComputableInPolyTime.pi_apply encIntBin head).comp hpos)
          ((ComputableInPolyTime.of_finite (encIn := encFinite (MoveVec k))
            (encOut := encIntBin) fun m : MoveVec k => (m head : ℤ)).comp hm))
      (ComputableInPolyTime.ite_decide heq hpos (encScanPosState_savedPos_polyTime k hfst))
      (ComputableInPolyTime.ite_decide heq hm (encScanPosState_savedMove_polyTime k hfst))
  have hinit := inO_mono_len ((encScanPosState_mk_inO k (ComputableInOWithOutput.const 0)
      (ComputableInOWithOutput.fst encNat (encList encBits))
      (ComputableInOWithOutput.const (encMid := encPi encIntBin) (fun _ => 0))
      (ComputableInOWithOutput.const (encMid := encPi encIntBin) (fun _ => 0))
      (ComputableInOWithOutput.const (encMid := encFinite (MoveVec k)) (moveVecZero k))).prod
    (ComputableInOWithOutput.snd encNat (encList encBits))) 16 fun _ => by omega
  let cInitLen : ℕ := 4 * (encPi encIntBin (fun _ : Option (Fin k) => (0 : ℤ))).length +
    (encFinite (MoveVec k) (moveVecZero k)).length + 16
  exact streamFold_linear_inO (encIn := encProd encNat (encList encBits))
    (encS := encScanPosState k) (encOut := encScanPosState k)
    (C := 16 * (k + 1) + 2 * Nat.card (MoveVec k) + 16) (K := 4) (C₀ := cInitLen)
    (g := fun p => scanPosAt k p.1 p.2)
    (init := fun p => ⟨0, p.1, fun _ => 0, fun _ => 0, moveVecZero k⟩)
    (elems := Prod.snd) (finish := id)
    (B := fun p => p.2.length.size + p.1.size + listMax List.length p.2 + 1)
    hinit hstep ComputableInPolyTime.id' (fun _ => rfl) (by omega)
    (fun q _ hj => scanPos_streamState_len_le k q hj) (fun _ => by omega) fun p => by
      enc_len [cInitLen, encScanPosState_apply, encScanPosStateFields, length_encNat_eq_size,
        Nat.size_zero]

/-! ### Part 5: Work-tape provider scan (`scanPrevAt`) -/

private structure ScanPrevState (k : ℕ) where
  cur : ℕ
  target : ℕ
  targetPos : Fin k → ℤ
  pos : Fin k → ℤ
  prev : Fin k × Fin 3 → Option (ℕ × Fin 3)

noncomputable section

private enc_structure encScanPrevState (k : ℕ) : ScanPrevState k where
  cur : encNat,
  target : encNat,
  targetPos : (encPi (Index := Fin k) encIntBin),
  pos : (encPi (Index := Fin k) encIntBin),
  prev : (encPi (Index := Fin k × Fin 3) encPrevEntry)

end

private def portOfDiff (z : ℤ) : Fin 3 :=
  if z = -1 then 0 else if z = 0 then 1 else 2

private lemma portOfDiff_eq_portOf {k q : ℕ} (σ : Schedule k q) (i u : Fin q) (h : Fin k)
    (d : Fin 3) (hin : InWindow σ h (portBlock σ u h d) i) :
    portOfDiff (portBlock σ u h d - scheduleBlock σ i (some h)) =
      portOf σ i h (portBlock σ u h d) := by
  simp only [InWindow, abs_le] at hin
  simp only [portOfDiff, portOf]
  split_ifs <;>
    refine Fin.ext ?_ <;>
    dsimp only <;>
    omega

private noncomputable def scanPrevStep (k : ℕ) : ScanPrevState k × List Bool → ScanPrevState k
  | (st, w) =>
    let m := decodeMoveVec k w
    ⟨st.cur + 1, st.target, st.targetPos,
      fun h => st.pos h + (m (some h) : ℤ),
      fun hd =>
        let diff := st.targetPos hd.1 + (hd.2.val : ℤ) - 1 - st.pos hd.1
        if st.cur < st.target ∧ -1 ≤ diff ∧ diff ≤ 1 then
          some (st.cur, portOfDiff diff)
        else st.prev hd⟩

/-- Single-pass fold recovering all `3 * k` work-tape providers `prevSlot σ u h d`. -/
noncomputable def scanPrevAt (k : ℕ) (target : ℕ) (targetPos : Fin k → ℤ)
    (σ_frames : List (List Bool)) : Fin k × Fin 3 → Option (ℕ × Fin 3) :=
  (σ_frames.foldl (fun s a => scanPrevStep k (s, a))
    ⟨0, target, targetPos, fun _ => 0, fun _ => none⟩).prev

private lemma scanPrev_foldl_targetPos (k : ℕ) (ys : List (List Bool)) (s : ScanPrevState k) :
    (ys.foldl (fun s a => scanPrevStep k (s, a)) s).targetPos = s.targetPos := by
  induction ys generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private lemma scanPrev_foldl_spec (k : ℕ) (σ_frames : List (List Bool))
    (u : Fin σ_frames.length) (j : ℕ) (hj : j ≤ σ_frames.length) :
    let σ := scheduleOfFrames k σ_frames
    let st := (σ_frames.take j).foldl (fun s a => scanPrevStep k (s, a))
      ⟨0, u.val, fun h => scheduleBlock σ u.val (some h), fun _ => 0, fun _ => none⟩
    st.cur = j ∧ st.target = u.val ∧
      st.pos = (fun h => scheduleBlock σ j (some h)) ∧
      ∀ h d,
        (st.prev (h, d) = none ↔
          ∀ i : Fin σ_frames.length, i.val < min j u.val → ¬ InWindow σ h (portBlock σ u h d) i) ∧
        (∀ i' d', st.prev (h, d) = some (i', d') ↔
          ∃ hi' : i' < σ_frames.length, i' < min j u.val ∧
            portBlock σ ⟨i', hi'⟩ h d' = portBlock σ u h d ∧
            ∀ m : Fin σ_frames.length, i' < m.val → m.val < min j u.val →
              ¬ InWindow σ h (portBlock σ u h d) m) := by
  intro σ
  induction j with
  | zero => exact ⟨rfl, rfl, rfl, fun _ _ => ⟨by simp, fun _ _ => by simp⟩⟩
  | succ j ih =>
    have hj' : j < σ_frames.length := by omega
    obtain ⟨hcur, htgt, hpos, hprev⟩ := ih (by omega)
    rw [List.take_succ_eq_append_getElem hj', List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (σ_frames.take j).foldl (fun s a => scanPrevStep k (s, a))
      ⟨0, u.val, fun h => scheduleBlock σ u.val (some h), fun _ => 0, fun _ => none⟩
    have htpos := scanPrev_foldl_targetPos k (σ_frames.take j)
      ⟨0, u.val, fun h => scheduleBlock σ u.val (some h), fun _ => 0, fun _ => none⟩
    dsimp only [scanPrevStep]
    refine ⟨by omega, htgt, funext fun h => by
      rw [hpos, scheduleBlock_succ _ hj' (some h)]
      rfl, fun h d => ?_⟩
    have hdiff : st.targetPos h + (d.val : ℤ) - 1 - st.pos h =
        portBlock σ u h d - scheduleBlock σ j (some h) := by
      rw [htpos, hpos]
      rfl
    have hin_iff : (-1 ≤ portBlock σ u h d - scheduleBlock σ j (some h) ∧
        portBlock σ u h d - scheduleBlock σ j (some h) ≤ 1) ↔
        InWindow σ h (portBlock σ u h d) ⟨j, hj'⟩ := by
      simp only [InWindow, abs_le]
      omega
    rw [hcur, htgt, hdiff]
    by_cases hju : j < u.val
    · by_cases hin : InWindow σ h (portBlock σ u h d) ⟨j, hj'⟩
      · rw [ite_eq_left ⟨hju, hin_iff.mpr hin⟩, Nat.min_eq_left (by omega : j + 1 ≤ u.val)]
        refine ⟨⟨(fun h => nomatch h),
            fun hall => absurd hin (hall ⟨j, hj'⟩ (Nat.lt_succ_self j))⟩, fun i' d' => ?_⟩
        rw [Option.some.injEq, Prod.mk.injEq]
        refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hi', hi'lt, hpb, hbet⟩ => ?_⟩
        · subst h1 h2
          exact ⟨hj', Nat.lt_succ_self j,
            by rw [portOfDiff_eq_portOf σ ⟨j, hj'⟩ u h d hin, portBlock_portOf hin],
            fun _ _ _ => by omega⟩
        have hi_eq : i' = j := by_contra fun hne =>
          hbet ⟨j, hj'⟩ (by omega : i' < j) (Nat.lt_succ_self j) hin
        subst hi_eq
        exact ⟨rfl, by rw [portOfDiff_eq_portOf σ ⟨i', hj'⟩ u h d hin, ← hpb, portOf_portBlock]⟩
      · rw [ite_eq_right (fun hc => hin (hin_iff.mp hc.2)),
          Nat.min_eq_left (by omega : j + 1 ≤ u.val)]
        obtain ⟨hnone, hsome⟩ := hprev h d
        rw [Nat.min_eq_left hju.le] at hnone hsome
        have hstep_not {m : Fin σ_frames.length} (hm : m.val < j + 1)
            (hp : m.val < j → ¬ InWindow σ h (portBlock σ u h d) m) :
            ¬ InWindow σ h (portBlock σ u h d) m :=
          (Nat.lt_succ_iff_lt_or_eq.mp hm).elim hp fun heq => (Fin.ext heq : m = ⟨j, hj'⟩) ▸ hin
        refine ⟨hnone.trans ⟨fun hall i hi => hstep_not hi (hall i),
            fun hall i hi => hall i (by omega)⟩,
          fun i' d' => (hsome i' d').trans ⟨fun ⟨hi', _, hpb, hbet⟩ =>
            ⟨hi', by omega, hpb, fun m hm1 hm2 => hstep_not hm2 (hbet m hm1)⟩,
            fun ⟨hi', _, hpb, hbet⟩ => ⟨hi', by_contra fun hge => by
              have heq : i' = j := by omega
              subst heq
              exact hin (hpb ▸ inWindow_portBlock σ ⟨i', hj'⟩ h d'),
              hpb, fun m hm1 _ => hbet m hm1 (by omega)⟩⟩⟩
    · rw [ite_eq_right (fun hc => hju hc.1), show min (j + 1) u.val = min j u.val by omega]
      exact hprev h d

/-- `scanPrevAt` agrees with `prevSlot` on `scheduleOfFrames k σ_frames`. -/
lemma scanPrevAt_eq_prevSlot (k : ℕ) (σ_frames : List (List Bool))
    (u : Fin σ_frames.length) (h : Fin k) (d : Fin 3) :
    let σ := scheduleOfFrames k σ_frames
    scanPrevAt k u.val (fun h' => scheduleBlock σ u.val (some h')) σ_frames (h, d) =
      (prevSlot σ u h d).map fun p => (p.1.val, p.2) := by
  intro σ
  obtain ⟨-, -, -, hprev⟩ := scanPrev_foldl_spec k σ_frames u σ_frames.length le_rfl
  obtain ⟨hnone, hsome⟩ := hprev h d
  rw [Nat.min_eq_right u.isLt.le, List.take_length] at hnone hsome
  unfold scanPrevAt
  cases hres : (σ_frames.foldl (fun s a => scanPrevStep k (s, a))
      ⟨0, u.val, fun h' => scheduleBlock σ u.val (some h'), fun _ => 0, fun _ => none⟩).prev (h,
          d) with
  | none =>
    symm
    rw [Option.map_eq_none_iff, prevSlot_eq_none_iff]
    exact fun i hi => hnone.mp hres i hi
  | some p =>
    obtain ⟨hi', hi'lt, hpb, hbet⟩ := (hsome p.1 p.2).mp hres
    rw [prevSlot_eq_some_iff.mpr ⟨Fin.lt_def.mpr hi'lt, hpb, fun m hm1 hm2 => hbet m hm1 hm2⟩,
      Option.map_some]

private lemma scanPrev_foldl_len_bound (k : ℕ) (ys : List (List Bool)) (s : ScanPrevState k) :
    let r := ys.foldl (fun s a => scanPrevStep k (s, a)) s
    r.cur = s.cur + ys.length ∧ r.target = s.target ∧ r.targetPos = s.targetPos ∧
      (∀ h, (r.pos h).natAbs ≤ (s.pos h).natAbs + ys.length) ∧
      (∀ hd, (encPrevEntry (r.prev hd)).length ≤
        max (encPrevEntry (s.prev hd)).length (2 * (s.cur + ys.length).size + 8)) := by
  induction ys generalizing s with
  | nil => exact ⟨by simp, rfl, rfl, fun _ => by simp, fun _ => le_max_left _ _⟩
  | cons w ys ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (scanPrevStep k (s, w))
    have hscur : (scanPrevStep k (s, w)).cur = s.cur + 1 := rfl
    refine ⟨by omega, h2, h3, fun h => ?_, fun hd => ?_⟩
    · have := h4 h
      have : ((scanPrevStep k (s, w)).pos h).natAbs ≤ (s.pos h).natAbs + 1 :=
        natAbs_add_signType_le (s.pos h) (decodeMoveVec k w (some h))
      omega
    · have h5' := h5 hd
      change (encPrevEntry _).length ≤
        max (encPrevEntry ((scanPrevStep k (s, w)).prev hd)).length
          (2 * ((scanPrevStep k (s, w)).cur + ys.length).size + 8) at h5'
      rw [hscur, show s.cur + 1 + ys.length = s.cur + (ys.length + 1) by omega] at h5'
      dsimp only [scanPrevStep] at h5'
      split_ifs at h5'
      · have hfin : (encFinite (Fin 3)
            (portOfDiff (s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1))).length < 3 :=
          Nat.lt_of_lt_of_eq (length_encFinite_lt _) (Nat.card_fin 3)
        have hnew : (encPrevEntry (some (s.cur,
            portOfDiff (s.targetPos hd.1 + (hd.2.val : ℤ) - 1 - s.pos hd.1)))).length ≤
            2 * (s.cur + (ys.length + 1)).size + 8 := by
          have := Nat.size_le_size (by omega : s.cur ≤ s.cur + (ys.length + 1))
          enc_len [encPrevEntry, encOption_some, length_encNat_eq_size]
        exact h5'.trans (max_le (hnew.trans (le_max_right _ _)) (le_max_right _ _))
      · exact h5'

private lemma scanPrev_streamState_len_le (k : ℕ) (q : ScanPrevState k × List (List Bool))
    {j : ℕ} (hj : j ≤ q.2.length) :
    (encScanPrevState k (streamState q.1 (scanPrevStep k) q.2 j)).length ≤
      (64 * (k + 1) + 32) *
        (q.2.length.size + (encScanPrevState k q.1).length + listMax List.length q.2 + 4) := by
  obtain ⟨hcur, htgt, htp, hpos_abs, hprev_len⟩ := scanPrev_foldl_len_bound k (q.2.take j) q.1
  have htk : (q.2.take j).length = j := by rw [List.length_take, Nat.min_eq_left hj]
  unfold streamState
  set s := (q.2.take j).foldl (fun s a => scanPrevStep k (s, a)) q.1
  have hinit_cur : q.1.cur.size ≤ (encScanPrevState k q.1).length := by
    simpa only [length_encNat_eq_size] using encScanPrevState_cur_length_le k q.1
  have hinit_tp : (encPi encIntBin s.targetPos).length ≤ (encScanPrevState k q.1).length :=
    htp ▸ encScanPrevState_targetPos_length_le k q.1
  have hs_tgt : (encNat s.target).length ≤ (encScanPrevState k q.1).length :=
    htgt ▸ encScanPrevState_target_length_le k q.1
  have hcur_sz : (q.1.cur + j).size ≤ (encScanPrevState k q.1).length + q.2.length.size + 1 := by
    simpa only [length_encNat_eq_size] using length_encNat_add_le hinit_cur hj
  have hs_cur : (encNat s.cur).length ≤ (encScanPrevState k q.1).length + q.2.length.size + 1 :=
    (show s.cur = q.1.cur + j from htk ▸ hcur) ▸ length_encNat_add_le hinit_cur hj
  have hs_pos : (encPi encIntBin s.pos).length ≤
      k * (2 * ((encScanPrevState k q.1).length + q.2.length.size + 2) + 1) := by
    simpa only [Fintype.card_fin] using
      length_encPi_intBin_le_of_step (encScanPrevState_pos_length_le k q.1)
        (encScanPrevState_pos_length_le k q.1) fun h =>
          ((hpos_abs h).trans (Nat.add_le_add_left (by omega) _)).trans (le_max_right _ _)
  have hs_prev : (encPi encPrevEntry s.prev).length ≤
      3 * k * (2 * (2 * ((encScanPrevState k q.1).length + q.2.length.size) + 10) + 1) :=
    length_encPi_fin_prod3_le encPrevEntry s.prev fun hd => by
      have ha := hprev_len hd
      rw [htk] at ha
      have := (length_le_encPi encPrevEntry q.1.prev hd).trans
        (encScanPrevState_prev_length_le k q.1)
      omega
  have hlen : (encScanPrevState k s).length =
      2 * (encNat s.cur).length + 1 + (2 * (encNat s.target).length + 1 +
      (2 * (encPi encIntBin s.targetPos).length + 1 +
      (2 * (encPi encIntBin s.pos).length + 1 + (encPi encPrevEntry s.prev).length))) := by
    simp only [encScanPrevState_apply, encScanPrevStateFields, length_encProd]
  nlinarith

private lemma scanPrevStep_polyTime (k : ℕ) :
    ComputableInPolyTime (scanPrevStep k)
      (encProd (encScanPrevState k) encBits) (encScanPrevState k) := by
  have hm := decodeMoveVec_polyTime k (encScanPrevState k)
  have hfst := ComputableInPolyTime.fst (encScanPrevState k) encBits
  have hcur := encScanPrevState_cur_polyTime k hfst
  have htgt := encScanPrevState_target_polyTime k hfst
  have htp := encScanPrevState_targetPos_polyTime k hfst
  have hpos := encScanPrevState_pos_polyTime k hfst
  have _ : ComputableInPolyTime portOfDiff encIntBin (encFinite (Fin 3)) := by polytime [portOfDiff]
  have _ := ComputableInPolyTime.binary_lt' hcur htgt
  refine encScanPrevState_mk_polyTime k (by polytime) htgt htp
    (ComputableInPolyTime.pi fun h => by
      have _ : ComputableInPolyTime
          (fun p : ScanPrevState k × List Bool => (decodeMoveVec k p.2 (some h) : ℤ))
          (encProd (encScanPrevState k) encBits) encIntBin :=
        (ComputableInPolyTime.of_finite (encIn := encFinite (MoveVec k))
          (encOut := encIntBin) fun m : MoveVec k => (m (some h) : ℤ)).comp hm
      have _ := (ComputableInPolyTime.pi_apply encIntBin h).comp hpos
      polytime)
    (ComputableInPolyTime.pi fun hd => by
      have _ := (ComputableInPolyTime.pi_apply encIntBin hd.1).comp htp
      have _ := (ComputableInPolyTime.pi_apply encIntBin hd.1).comp hpos
      have _ := (ComputableInPolyTime.pi_apply encPrevEntry hd).comp
        (encScanPrevState_prev_polyTime k hfst)
      polytime)

/-- Linear-pass `ComputableInOWithOutput` bound for `scanPrevAt`. -/
lemma scanPrevAt_inO (k : ℕ) :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun p : ScanPrevQuery k => scanPrevAt k p.target p.base p.stream)
      (encScanPrevQuery k) (encPi encPrevEntry)
      (fun p => (encScanPrevQuery k p).length +
        (p.stream.length + 1) *
          (p.stream.length.size + p.target.size + (encPi encIntBin p.base).length +
            listMax List.length p.stream + 1) ^ d)
      (fun p => (encScanPrevQuery k p).length +
        (p.stream.length.size + p.target.size + (encPi encIntBin p.base).length +
          listMax List.length p.stream + 1) ^ d) := by
  have hinit := inO_mono_len ((encScanPrevState_mk_inO k (ComputableInOWithOutput.const 0)
      (encScanPrevQuery_target_inO k) (encScanPrevQuery_base_inO k)
      (ComputableInOWithOutput.const (encMid := encPi encIntBin) (fun _ => 0))
      (ComputableInOWithOutput.const (encMid := encPi encPrevEntry) (fun _ => none))).prod
    (encScanPrevQuery_stream_inO k)) 16 fun _ => by omega
  let cInitLen : ℕ := 2 * (encPi encIntBin (fun _ : Fin k => (0 : ℤ))).length +
    (encPi encPrevEntry (fun _ : Fin k × Fin 3 => none)).length + 16
  exact streamFold_linear_inO (encIn := encScanPrevQuery k) (encS := encScanPrevState k)
    (encOut := encPi encPrevEntry) (C := 64 * (k + 1) + 32) (K := 4) (C₀ := cInitLen)
    (init := fun p => ⟨0, p.target, p.base, fun _ => 0, fun _ => none⟩)
    (elems := ScanPrevQuery.stream) (finish := ScanPrevState.prev)
    (B := fun p => p.stream.length.size + p.target.size + (encPi encIntBin p.base).length +
      listMax List.length p.stream + 1)
    hinit (scanPrevStep_polyTime k) (encScanPrevState_prev_polyTime k ComputableInPolyTime.id')
    (fun _ => rfl) (by omega) (fun q _ hj => scanPrev_streamState_len_le k q hj)
    (fun _ => by omega) fun p => by
      enc_len [cInitLen, encScanPrevState_apply, encScanPrevStateFields, length_encNat_eq_size,
        Nat.size_zero]

/-- Every provider epoch index returned by `scanPrevAt` is strictly less than `σFrames.length`. -/
lemma scanPrevAt_lt_length {k : ℕ} (σFrames : List (List Bool)) {u : ℕ}
    (hu : u < σFrames.length) (hd : Fin k × Fin 3) {u' : ℕ} {d' : Fin 3}
    (hpr : scanPrevAt k u (fun h => (scanPosAt k u σFrames).savedPos (some h))
      σFrames hd = some (u', d')) : u' < σFrames.length := by
  have hfun : (fun h => (scanPosAt k u σFrames).savedPos (some h)) =
      fun h => scheduleBlock (scheduleOfFrames k σFrames) u (some h) :=
    funext fun h => congrFun ((scanPosAt_spec k σFrames u).2 hu).1 (some h)
  rw [hfun, scanPrevAt_eq_prevSlot k σFrames ⟨u, hu⟩ hd.1 hd.2, Option.map_eq_some_iff] at hpr
  obtain ⟨⟨i', hi'⟩, -, heq⟩ := hpr
  have := (Prod.mk.inj heq).1
  omega

/-! ### Part 6: Indexed fetch, table/provider lookup, and input-window extraction -/

/-- Fetch `views[pos]` (`headD []` of `views.drop pos`) when `pos < views.length`, or `[]`. -/
@[expose] def fetchAt (views : List (List Bool)) (pos : ℕ) : List Bool :=
  (views.drop pos).headD []

/-- `fetchAt xs pos` equals `xs[pos]` whenever `pos < xs.length`. -/
lemma fetchAt_eq_getElem {xs : List (List Bool)} {pos : ℕ} (h : pos < xs.length) :
    fetchAt xs pos = xs[pos] := by
  simp only [fetchAt, List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem h,
    Option.getD_some]

private lemma fetchAt_mem_or_nil (xs : List (List Bool)) (pos : ℕ) :
    fetchAt xs pos = [] ∨ fetchAt xs pos ∈ xs := by
  by_cases h : pos < xs.length
  · exact Or.inr (fetchAt_eq_getElem h ▸ List.getElem_mem h)
  · exact Or.inl (by simp [fetchAt, List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt h)])

/-- Uniform length bound on `fetchAt xs pos`. -/
lemma fetchAt_length_le {B : ℕ} {xs : List (List Bool)} {pos : ℕ}
    (hxs : ∀ w ∈ xs, w.length ≤ B) : (fetchAt xs pos).length ≤ B :=
  (fetchAt_mem_or_nil xs pos).elim (fun h => by simp [h]) (hxs _)

/-- Linear-time `ComputableInOWithOutput` bound for `fetchAt`. -/
lemma fetchAt_inO :
    ComputableInOWithOutput (fun p : List (List Bool) × ℕ => fetchAt p.1 p.2)
      (encProd (encList encBits) encNat) encBits
      (fun p => (encProd (encList encBits) encNat p).length + p.2)
      (fun p => (encProd (encList encBits) encNat p).length + p.2) := by
  have hdrop := ComputableInOWithOutput.drop' (ComputableInOWithOutput.fst (encList encBits) encNat)
    (ComputableInOWithOutput.natToUnary.comp (ComputableInOWithOutput.snd (encList encBits) encNat))
  exact inO_mono_same ((ComputableInOWithOutput.headD' (enc := encBits) []).comp_linear hdrop) 8
    fun _ => by enc_len [Function.comp_apply]

/-- Look up `target` in `(idx, views)`, returning `some (views[pos])` if
`findPosByVal target idx = some pos`. -/
@[expose] def lookupInTable (target : ℕ) (idx views : List (List Bool)) : Option (List Bool) :=
  (findPosByVal target idx).map (fetchAt views)

/-- Characterization of `lookupInTable target idx views = some raw`. -/
lemma lookupInTable_eq_some_iff {target : ℕ} {idx views : List (List Bool)} {raw : List Bool} :
    lookupInTable target idx views = some raw ↔
      ∃ pos, findPosByVal target idx = some pos ∧ fetchAt views pos = raw :=
  Option.map_eq_some_iff

/-- Any value returned by `lookupInTable` is either `[]` or a member of `views`. -/
lemma lookupInTable_mem_or_nil {target : ℕ} {idx views : List (List Bool)} {raw : List Bool}
    (h : lookupInTable target idx views = some raw) :
    raw = [] ∨ raw ∈ views := by
  obtain ⟨pos, -, rfl⟩ := lookupInTable_eq_some_iff.mp h
  exact fetchAt_mem_or_nil views pos

/-- Linear-pass `ComputableInOWithOutput` bound for `lookupInTable`. -/
lemma lookupInTable_inO :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun p : TableLookupIn => lookupInTable p.target p.idx p.views)
      encTableLookupIn (encOption encBits)
      (fun p => (encTableLookupIn p).length +
        (p.idx.length + 1) *
          (p.idx.length.size + p.target.size + listMax List.length p.idx + 1) ^ d)
      (fun p => (encTableLookupIn p).length +
        (p.idx.length.size + p.target.size + listMax List.length p.idx + 1) ^ d) := by
  obtain ⟨d, hfind⟩ := findPosByVal_inO
  have hf := hfind.comp (inO_prod_linear encTableLookupIn_target_inO encTableLookupIn_idx_inO)
  have hbody : ComputableInOWithOutput (fun q : TableLookupIn × ℕ => some (fetchAt q.1.views q.2))
      (encProd encTableLookupIn encNat) (encOption encBits)
      (fun q => (encProd encTableLookupIn encNat q).length + q.2)
      (fun q => (encProd encTableLookupIn encNat q).length + q.2) :=
    inO_mono_same (ComputableInOWithOutput.some'.comp_linear (fetchAt_inO.comp
      (inO_prod_linear
        (encTableLookupIn_views_inO.comp_linear
          (ComputableInOWithOutput.fst encTableLookupIn encNat))
        (ComputableInOWithOutput.snd encTableLookupIn encNat)))) 4
      fun _ => by enc_len [Function.comp_apply, encTableLookupIn_apply, encTableLookupInFields]
  have helim := ComputableInOWithOutput.optionElimWithInput
    (body := fun p pos => some (fetchAt p.views pos)) hf
    (ComputableInOWithOutput.const (encIn := encTableLookupIn) (encMid := encOption encBits) none)
    hbody
  have hbd (p : TableLookupIn) (X : ℕ) :
      2 * ((encTableLookupIn p).length +
          ((encProd encNat (encList encBits) (p.target, p.idx)).length + X)) +
        (encTableLookupIn p).length +
        (findPosByVal p.target p.idx).elim (encTableLookupIn p).length
          (fun pos => (encProd encTableLookupIn encNat (p, pos)).length + pos) ≤
      16 * ((encTableLookupIn p).length + X + 1) := by
    have hqlen : (encProd encNat (encList encBits) (p.target, p.idx)).length ≤
        (encTableLookupIn p).length := by enc_len [encTableLookupIn_apply, encTableLookupInFields]
    cases hfv : findPosByVal p.target p.idx with
    | none =>
      simp only [Option.elim_none]
      omega
    | some pos =>
      have hpos_le : pos ≤ (encTableLookupIn p).length :=
        (findPosByVal_eq_some_iff.mp hfv).1.le.trans ((length_le_length_encList encBits p.idx).trans
          (by enc_len [encTableLookupIn_apply, encTableLookupInFields]))
      have hpos_enc : (encNat pos).length ≤ (encTableLookupIn p).length :=
        (length_encNat_le_self pos).trans hpos_le
      simp only [Option.elim_some]
      enc_len at hqlen hpos_le hpos_enc ⊢
  exact ⟨d, (helim.of_enc_eq (g := fun p => lookupInTable p.target p.idx p.views) fun p => by
    cases h : findPosByVal p.target p.idx <;> simp [lookupInTable, h]).mono 16
    (fun p => by simpa only [Function.comp_apply] using hbd p _)
    (fun p => by simpa only [Function.comp_apply] using hbd p _)⟩

/-- Look up `target` first in `(J_idx, J_views)`, falling back to `(A_idx, A_views)`. -/
@[expose] def lookupProvider (target : ℕ) (J_idx J_views A_idx A_views : List (List Bool)) :
    Option (List Bool) :=
  match lookupInTable target J_idx J_views with
  | some raw => some raw
  | none => lookupInTable target A_idx A_views

/-- Any value returned by `lookupProvider` is `[]` or lies in `Jv` or `Av`. -/
lemma lookupProvider_mem_or_nil {target : ℕ} {Ji Jv Ai Av : List (List Bool)}
    {raw : List Bool} (h : lookupProvider target Ji Jv Ai Av = some raw) :
    raw = [] ∨ raw ∈ Jv ∨ raw ∈ Av := by
  unfold lookupProvider at h
  cases h1 : lookupInTable target Ji Jv with
  | some r =>
    rw [h1, Option.some.injEq] at h
    exact h ▸ (lookupInTable_mem_or_nil h1).imp_right Or.inl
  | none =>
    rw [h1] at h
    exact (lookupInTable_mem_or_nil h).imp_right Or.inr

/-- Linear-pass `ComputableInOWithOutput` bound for `lookupProvider`. -/
lemma lookupProvider_inO :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun p : ProviderLookupIn => lookupProvider p.target p.jIdx p.jViews p.aIdx p.aViews)
      encProviderLookupIn (encOption encBits)
      (fun p =>
        (encProviderLookupIn p).length +
          (p.jIdx.length + p.aIdx.length + 1) *
            (p.jIdx.length.size + p.aIdx.length.size + p.target.size +
              listMax List.length p.jIdx + listMax List.length p.aIdx + 1) ^ d)
      (fun p =>
        (encProviderLookupIn p).length +
          (p.jIdx.length.size + p.aIdx.length.size + p.target.size +
            listMax List.length p.jIdx + listMax List.length p.aIdx + 1) ^ d) := by
  obtain ⟨d, hLk⟩ := lookupInTable_inO
  have hJ := hLk.comp (inO_mono_len (encTableLookupIn_mk_inO encProviderLookupIn_target_inO
      encProviderLookupIn_jIdx_inO encProviderLookupIn_jViews_inO) 4 fun _ => by omega)
  have hA := hLk.comp (inO_mono_len (encTableLookupIn_mk_inO encProviderLookupIn_target_inO
      encProviderLookupIn_aIdx_inO encProviderLookupIn_aViews_inO) 4 fun _ => by omega)
  have helim := ComputableInOWithOutput.optionElimWithInput (body := fun _ raw => some raw) hJ hA
    (ComputableInOWithOutput.some'.comp_linear (ComputableInOWithOutput.snd _ encBits))
  have hbd (p : ProviderLookupIn) {jM aM M : ℕ} (hjM : jM ≤ M) (haM : aM ≤ M) :
      2 * ((encProviderLookupIn p).length +
          ((encTableLookupIn ⟨p.target, p.jIdx, p.jViews⟩).length +
            jM * (p.jIdx.length.size + p.target.size + listMax List.length p.jIdx + 1) ^ d)) +
        (encProviderLookupIn p).length +
        (lookupInTable p.target p.jIdx p.jViews).elim
          ((encProviderLookupIn p).length +
            ((encTableLookupIn ⟨p.target, p.aIdx, p.aViews⟩).length +
              aM * (p.aIdx.length.size + p.target.size + listMax List.length p.aIdx + 1) ^ d))
          (fun raw => (encProd encProviderLookupIn encBits (p, raw)).length) ≤
      16 * ((encProviderLookupIn p).length +
        M * (p.jIdx.length.size + p.aIdx.length.size + p.target.size +
          listMax List.length p.jIdx + listMax List.length p.aIdx + 1) ^ d + 1) := by
    have hlenJ : (encTableLookupIn ⟨p.target, p.jIdx, p.jViews⟩).length ≤
        (encProviderLookupIn p).length := by
      enc_len [encTableLookupIn_apply, encTableLookupInFields,
        encProviderLookupIn_apply, encProviderLookupInFields]
    have hlenA : (encTableLookupIn ⟨p.target, p.aIdx, p.aViews⟩).length ≤
        (encProviderLookupIn p).length := by
      enc_len [encTableLookupIn_apply, encTableLookupInFields,
        encProviderLookupIn_apply, encProviderLookupInFields]
    have h1 := Nat.mul_le_mul hjM (Nat.pow_le_pow_left
      (by omega : p.jIdx.length.size + p.target.size + listMax List.length p.jIdx + 1 ≤
        p.jIdx.length.size + p.aIdx.length.size + p.target.size +
          listMax List.length p.jIdx + listMax List.length p.aIdx + 1) d)
    rcases hJval : lookupInTable p.target p.jIdx p.jViews with _ | raw
    · have h2 := Nat.mul_le_mul haM (Nat.pow_le_pow_left
        (by omega : p.aIdx.length.size + p.target.size + listMax List.length p.aIdx + 1 ≤
          p.jIdx.length.size + p.aIdx.length.size + p.target.size +
            listMax List.length p.jIdx + listMax List.length p.aIdx + 1) d)
      simp only [Option.elim_none]
      omega
    · have hraw_le : raw.length ≤ (encProviderLookupIn p).length :=
        (lookupInTable_mem_or_nil hJval).elim (fun h => by simp [h]) fun hmem =>
          (SizedListEncoding.length_elem_le (encA := encBits) (encL := encList encBits)
            p.jViews raw hmem).trans
            (by enc_len [encProviderLookupIn_apply, encProviderLookupInFields])
      simp only [Option.elim_some]
      enc_len at hlenJ h1 hraw_le ⊢
  exact ⟨d, (helim.of_enc_eq
    (g := fun p => lookupProvider p.target p.jIdx p.jViews p.aIdx p.aViews)
    fun p => by cases h : lookupInTable p.target p.jIdx p.jViews <;> simp [lookupProvider, h]).mono
    16 (fun p => by
      simpa only [Function.comp_apply] using
        hbd p (M := p.jIdx.length + p.aIdx.length + 1) (by omega) (by omega))
    (fun p => by
      simpa only [Function.comp_apply, one_mul] using
        hbd p (jM := 1) (aM := 1) (M := 1) le_rfl le_rfl)⟩

/-- Extract the clamped `3 * b`-bit input window around signed block `j`. -/
@[expose] def extractXWin (x : List Bool) (b : ℕ) (j : ℤ) : List Bool :=
  let base := ((b : ℤ) * (j - 1)).toNat
  let lo := min base (x.length + 1)
  (x.drop lo).take (3 * b)

private lemma minNat_inO :
    ComputableInOWithOutput (fun q : ℕ × ℕ => min q.1 q.2) (encProd encNat encNat) encNat
      (fun q => (encProd encNat encNat q).length) (fun q => (encProd encNat encNat q).length) :=
  inO_mono_len (((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).ite
      (ComputableInOWithOutput.fst encNat encNat)
      (ComputableInOWithOutput.snd encNat encNat)).of_enc_eq fun q => by
    simp [min_def]) 4 fun _ => by split_ifs <;> omega

private lemma extractXWin_base_inO :
    ∃ d : ℕ, ComputableInOWithOutput
      (fun p : ExtractXWinIn => ((p.blockWidth : ℤ) * (p.blockIdx - 1)).toNat)
      encExtractXWinIn encNat
      (fun p => (encExtractXWinIn p).length + (p.blockWidth.size + p.blockIdx.natAbs.size + 1) ^ d)
      (fun p => (encExtractXWinIn p).length +
        (p.blockWidth.size + p.blockIdx.natAbs.size + 1) ^ d) := by
  obtain ⟨Tbs, Sbs, hTbs, hSbs, hBs⟩ :=
    (show ComputableInPolyTime (fun p : ℕ × ℤ => ((p.1 : ℤ) * (p.2 - 1)).toNat)
      (encProd encNat encIntBin) encNat by polytime).exists_computableInO
  obtain ⟨c1, d1, hTbs_le⟩ := hTbs.exists_le
  obtain ⟨c2, d2, hSbs_le⟩ := hSbs.exists_le
  let d := max d1 d2 + 1
  let P (p : ExtractXWinIn) := (p.blockWidth.size + p.blockIdx.natAbs.size + 1) ^ d
  have hbd (p : ExtractXWinIn) {f : ℕ × ℤ → ℕ} {c e : ℕ} (hc : c ≤ c1 + c2 + 1) (he : e ≤ d)
      (hf : f (p.blockWidth, p.blockIdx) ≤
        c * ((encProd encNat encIntBin (p.blockWidth, p.blockIdx)).length + 1) ^ e) :
      (encExtractXWinIn p).length + (encExtractXWinIn p).length + f (p.blockWidth, p.blockIdx) ≤
        ((c1 + c2 + 1) * 4 ^ d + 2) * ((encExtractXWinIn p).length + P p + 1) := by
    have hlen : (encProd encNat encIntBin (p.blockWidth, p.blockIdx)).length + 1 ≤
        4 * (p.blockWidth.size + p.blockIdx.natAbs.size + 1) := by
      enc_len [length_encNat_eq_size, length_encIntBin]
    have hpow := ((Nat.pow_le_pow_right (Nat.succ_pos _) he).trans
      (Nat.pow_le_pow_left hlen d)).trans_eq (mul_pow 4 _ d)
    have h1 := (hf.trans (Nat.mul_le_mul_left c hpow)).trans
      (Nat.mul_le_mul_right (4 ^ d * P p) hc)
    nlinarith [Nat.zero_le (encExtractXWinIn p).length, Nat.zero_le (P p),
      Nat.zero_le ((c1 + c2 + 1) * 4 ^ d)]
  exact ⟨d, (hBs.comp (encExtractXWinIn_blockWidth_inO.prod encExtractXWinIn_blockIdx_inO)).mono
    ((c1 + c2 + 1) * 4 ^ d + 2)
    (fun p => hbd p (by omega) (by omega) (hTbs_le _))
    (fun p => hbd p (by omega) (by omega) (hSbs_le _))⟩

/-- Linear-in-`|x|` `ComputableInOWithOutput` bound for `extractXWin`. -/
lemma extractXWin_inO :
    ∃ d : ℕ,
      ComputableInOWithOutput (fun p : ExtractXWinIn => extractXWin p.raw p.blockWidth p.blockIdx)
        encExtractXWinIn encBits
        (fun p => (encExtractXWinIn p).length + p.blockWidth +
          (p.blockWidth.size + p.blockIdx.natAbs.size + 1) ^ d)
        (fun p => (encExtractXWinIn p).length + p.blockWidth +
          (p.blockWidth.size + p.blockIdx.natAbs.size + 1) ^ d) := by
  obtain ⟨d, hbase⟩ := extractXWin_base_inO
  have hx := encExtractXWinIn_raw_inO
  have hxlen1 := (ComputableInOWithOutput.of_linear ComputableInDegree.natSucc).comp_linear
    (ComputableInOWithOutput.lengthNat.comp_linear hx)
  have hloU : ComputableInOWithOutput (fun p : ExtractXWinIn =>
      min ((p.blockWidth : ℤ) * (p.blockIdx - 1)).toNat (p.raw.length + 1))
      encExtractXWinIn encUnary
      (fun p => (encExtractXWinIn p).length + (p.blockWidth.size + p.blockIdx.natAbs.size + 1) ^ d)
      (fun p => (encExtractXWinIn p).length +
        (p.blockWidth.size + p.blockIdx.natAbs.size + 1) ^ d) :=
    inO_mono_same (ComputableInOWithOutput.natToUnary.comp
      (minNat_inO.comp_linear (hbase.prod hxlen1))) 8 fun p => by
        have h1 := Nat.min_le_right ((p.blockWidth : ℤ) * (p.blockIdx - 1)).toNat (p.raw.length + 1)
        enc_len [Function.comp_apply, encExtractXWinIn_apply, encExtractXWinInFields]
  have hbU := ComputableInOWithOutput.natToUnary.comp encExtractXWinIn_blockWidth_inO
  have h2bU : ComputableInOWithOutput (fun p : ExtractXWinIn => 2 * p.blockWidth)
      encExtractXWinIn encUnary _ _ :=
    hbU.append hbU fun p => by
      simp only [encUnary_apply, Function.comp_apply, ← List.replicate_add, two_mul]
  have h3bU :
      ComputableInOWithOutput (fun p : ExtractXWinIn => 3 * p.blockWidth) encExtractXWinIn encUnary
        (fun p => (encExtractXWinIn p).length + p.blockWidth)
        (fun p => (encExtractXWinIn p).length + p.blockWidth) :=
    inO_mono_same (h2bU.append hbU fun p => by
      simp only [encUnary_apply, Function.comp_apply, ← List.replicate_add]
      congr 1
      omega) 4 fun _ => by omega
  exact ⟨d, inO_mono_same ((hx.bitsDrop' hloU).bitsTake' h3bU) 8 fun _ => by omega⟩

end

end Cslib.Complexity.PPST
