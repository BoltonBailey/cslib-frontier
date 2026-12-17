/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SlotPayloadProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Codec
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Large-Regime Physical-Slot Inverse Key Decoder (`SlotDecodeProg`)

This module implements `decodeOccupiedSlotGenProg`, combining `readSlotEKGenProg`
(`SlotPayloadProg`) with a 32-seed stage-1 multiplier guard (`checkSeedsAlphaProg`) and
`decodeKeyGenProg` (`QuotientCodeProg.Codec`) to reconstruct `(uVal, val)` of any occupied Zone-1
or Zone-2 physical slot in `O_c(1)` memory charges (`28 * singleEvalCost c + 64`) under
`SlotDecodeWitness` ([BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`,
Section 5.3), without assuming a specific layout constructor (deferred to `#5186` layout assembly).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotDecodeInput`, `slotDecodeInputWords`:
  57-word register-encoded input `(pcx, qenv, slot)` for `decodeOccupiedSlotGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SeedAlphaEnv`, `SlotDecodeWitness`,
  `SlotDecodePre`: static seed-header envelope, witness linking `pcx : SlotPayloadCtx` and
  `qenv : QEnv` to `(c, U, k, n_max, base)`, and existential `SlotDecodePre` precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.checkSeedsAlphaProg`,
  `decodeOccupiedSlotGenProg`: non-exposed irreducible `O(1)` 32-seed guard and `O_c(1)` physical
  slot inverse key decoder.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_checkSeedsAlpha`,
  `realizes_decodeOccupiedSlotGen`: uniform parameter-free `Realizes .exact` (`¬ReadsWidth`,
  zero auxiliary local work) certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.checkSeedsAlphaProg_framedTriple`,
  `decodeOccupiedSlotGenProg_framedTriple`: read-only `Memory.FramedTriple` specifications (`∅`
  frame, `t = s`, costs `32` and `28 * singleEvalCost c + 64`) refining `slotRecordAt` and
  `decodeKey`.

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.checkSeedsAlphaProg_state_sound`: pure
  `clientState`-preservation and `Seeds 0..31` multiplier bound recovered from
  `checkSeedsAlphaProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.3).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.HashFamily.WordRAM

/-! ### 1. Input encodings, seed-header envelope, and `SlotDecodeWitness` -/

/-- Input record `(pcx, qenv, slot)` for `decodeOccupiedSlotGenProg`. -/
structure SlotDecodeInput where
  /-- Slot-payload runtime context. -/
  pcx : SlotPayloadCtx
  /-- Quotienting runtime environment (`Seeds 0..31`). -/
  qenv : QEnv
  /-- Physical slot index. -/
  slot : ℕ

/-- Explicit 57-word left-associated register encoding of `SlotDecodeInput`. -/
word_enc_structure slotDecodeInputWords : SlotDecodeInput where
  pcx : slotPayloadCtxWords,
  qenv : encQEnv,
  slot : wordWords

instance : WordEncoding SlotDecodeInput := ⟨57, slotDecodeInputWords⟩

/-- Static parameter envelope for `checkSeedsAlphaProg`. -/
inductive SeedAlphaEnv (w : ℕ) (qenv : QEnv) : Prop
  /-- Construct a `SeedAlphaEnv` witness when `Seeds 0..31` fit in `w`-bit addresses. -/
  | mk (c U k n_max base : ℕ)
      (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max))
      (hqenv : qenv = mkQEnv c U w k n_max base)

/-- Parameter witness linking `d.pcx` and `d.qenv` to large-regime `(c, U, k, n_max, base)` under
`SlotPayloadPre w d.pcx s`. -/
structure SlotDecodeWitness (w c U k n_max base : ℕ) (d : SlotDecodeInput)
    (s : Memory.State) : Prop where
  /-- Frontier-bounded slot-payload precondition for `d.pcx`. -/
  payload : SlotPayloadPre w d.pcx s
  /-- Capacity lies in the large quotiented regime. -/
  hth : kickThreshold c ≤ n_max
  /-- Capacity fits in a `w`-bit word. -/
  hn : n_max < 2 ^ w
  /-- Capacity does not exceed the key universe. -/
  hnU : n_max ≤ U
  /-- Key universe fits in `w`-bit keys. -/
  hU : U ≤ 2 ^ w
  /-- Active 32-seed window address range fits in a `w`-bit word. -/
  hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max)
  /-- Quotienting environment matches `mkQEnv c U w k n_max base`. -/
  hqenv : d.qenv = mkQEnv c U w k n_max base
  /-- Total Zone-1 cubbies match `totalCubbies n_max`. -/
  hnumCubbies : d.pcx.rc.numCubbies = totalCubbies n_max
  /-- Per-facility cubbies match `cubbiesPerFac n_max`. -/
  hcPerFac : d.pcx.dims.cPerFac = cubbiesPerFac n_max
  /-- Scale exponent matches `Dynamic.logLogFactor n_max`. -/
  hell : d.pcx.rc.ell = Dynamic.logLogFactor n_max
  /-- Quotient bit-width matches `fullQuotBits U n_max`. -/
  hquotBits : d.pcx.arrs.quotBits = fullQuotBits U n_max

/-- Existential safety precondition for `decodeOccupiedSlotGenProg`. -/
@[expose] def SlotDecodePre (w : ℕ) (d : SlotDecodeInput) (s : Memory.State) : Prop :=
  ∃ c U k n_max base, SlotDecodeWitness w c U k n_max base d s

/-! ### 2. 32-seed stage-1 multiplier guard (`checkSeedsAlphaProg`) -/

private theorem seedAlpha_bounds {w c n_max base : ℕ}
    (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max)) :
    32 < 2 ^ w ∧ 1 < 2 ^ w := by
  have h64 : 64 ≤ base + headerWords + 32 * seedSpace c w n_max := by
    unfold headerWords
    omega
  have hfit' : base + headerWords + 32 * seedSpace c w n_max < 2 ^ w := hfit
  exact ⟨by omega, by omega⟩

private def checkSeedAlphaStepProg : QEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (qenv, (idx, ok)) => do
    let sBase0 ← pure qenv.qp.sBase0
    let stride ← pure qenv.qp.sStride
    let addr ← pure (sBase0 + idx * stride)
    let alpha ← Memory.read addr
    let mHalf ← pure (BitPackedDoubleTabulation.hpMaskM qenv.hp)
    if alpha ≤ mHalf then
      pure (idx + 1, ok)
    else
      pure (idx + 1, 0)

private theorem realizes_checkSeedAlphaStep :
    Realizes .exact checkSeedAlphaStepProg
      (appendWords encQEnv (appendWords wordWords wordWords))
      (appendWords wordWords wordWords)
      (fun w x _ => SeedAlphaEnv w x.1 ∧ x.2.1 < 32)
      (fun _ _ => 0) := by
  unfold checkSeedAlphaStepProg
  realize
  all_goals
    rcases d with ⟨qenv, idx, ok⟩
    obtain ⟨⟨c, U, k, n_max, base, hfit, hqenv⟩, hidx⟩ := h
    dsimp only at *
    subst hqenv
    dsimp only [mkQEnv, mkQuotientParams] at *
    have hfit' : base + headerWords + 32 * seedSpace c w n_max < 2 ^ w := hfit
    obtain ⟨h32_pow, _⟩ := seedAlpha_bounds hfit
    have hw_pow : w < 2 ^ w := Nat.lt_two_pow_self
    unfold Fits
  all_goals first
    | omega
    | (have hm : (idx + 1) * seedSpace c w n_max ≤ 32 * seedSpace c w n_max := by stride_omega
       have hm' : idx * seedSpace c w n_max ≤ (idx + 1) * seedSpace c w n_max :=
         Nat.mul_le_mul_right _ (Nat.le_succ _)
       omega)

private theorem checkSeedAlphaIter_spec (qenv : QEnv) (s : Memory.State) :
    ∀ m idx ok,
      (Memory.spec 0).clientState s (iterate checkSeedAlphaStepProg qenv m (idx, ok)) = s ∧
      (((Memory.spec 0).clientResult s (iterate checkSeedAlphaStepProg qenv m (idx, ok))).2 ≠ 0 →
        ok ≠ 0 ∧ ∀ j, idx ≤ j → j < idx + m →
          s.mem (qenv.qp.sBase0 + j * qenv.qp.sStride) ≤
            BitPackedDoubleTabulation.hpMaskM qenv.hp)
  | 0, idx, ok => by
    simp only [iterate, StateTransitionSpec.clientResult_pure]
    exact ⟨rfl, fun h => ⟨h, fun _ hlo hhi => absurd hhi (not_lt_of_ge hlo)⟩⟩
  | m + 1, idx, ok => by
    have hstep :
        (Memory.spec 0).clientState s (checkSeedAlphaStepProg (qenv, (idx, ok))) = s ∧
        (Memory.spec 0).clientResult s (checkSeedAlphaStepProg (qenv, (idx, ok))) =
          if s.mem (qenv.qp.sBase0 + idx * qenv.qp.sStride) ≤
              BitPackedDoubleTabulation.hpMaskM qenv.hp
          then (idx + 1, ok) else (idx + 1, 0) := by
      unfold checkSeedAlphaStepProg
      dsimp only
      simp only [pure_bind]
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
        clientState_read, clientResult_read]
      split_ifs <;> exact ⟨rfl, rfl⟩
    unfold iterate
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
      hstep.1, hstep.2]
    split_ifs with hal
    · obtain ⟨ih_st, ih_sound⟩ := checkSeedAlphaIter_spec qenv s m (idx + 1) ok
      refine ⟨ih_st, fun hne => ?_⟩
      obtain ⟨hok', hj'⟩ := ih_sound hne
      refine ⟨hok', fun j hj_lo hj_hi => ?_⟩
      rcases eq_or_lt_of_le hj_lo with rfl | hgt
      · exact hal
      · exact hj' j (by omega) (by omega)
    · obtain ⟨ih_st, ih_sound⟩ := checkSeedAlphaIter_spec qenv s m (idx + 1) 0
      exact ⟨ih_st, fun hne => absurd (ih_sound hne).1 (by decide)⟩

private theorem checkSeedAlphaStep_safe {w : ℕ} {qenv : QEnv} (he : SeedAlphaEnv w qenv) :
    ∀ n a s, a.1 + n ≤ 32 →
      iterationSafe checkSeedAlphaStepProg (fun w x _ => SeedAlphaEnv w x.1 ∧ x.2.1 < 32)
        w qenv n a s
  | 0, _, _, _ => trivial
  | n + 1, a, s, hle => by
    have hstep :
        ((Memory.spec 0).clientResult s (checkSeedAlphaStepProg (qenv, a))).1 = a.1 + 1 := by
      unfold checkSeedAlphaStepProg
      dsimp only
      simp only [pure_bind]
      rw [StateTransitionSpec.clientResult_bind]
      split_ifs <;> rfl
    refine ⟨⟨he, ?_⟩, checkSeedAlphaStep_safe he n _ _ ?_⟩
    · dsimp only
      omega
    · rw [hstep]
      omega

private def checkSeedAlphaLoopProg : (QEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((qenv, acc), fuel) => iterate checkSeedAlphaStepProg qenv fuel acc

private theorem realizes_checkSeedAlphaLoop :
    Realizes .exact checkSeedAlphaLoopProg
      (appendWords (appendWords encQEnv (appendWords wordWords wordWords)) wordWords)
      (appendWords wordWords wordWords)
      (fun w ((qenv, acc), fuel) s =>
        iterationSafe checkSeedAlphaStepProg (fun w x _ => SeedAlphaEnv w x.1 ∧ x.2.1 < 32)
          w qenv fuel acc s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ encQEnv (appendWords wordWords wordWords) realizes_checkSeedAlphaStep
    fun x s => by
      unfold checkSeedAlphaStepProg
      dsimp only
      simp only [pure_bind, memoryCost_bind', memoryCost_read]
      split_ifs <;> omega

/-- Non-exposed irreducible `O(1)` Word-RAM subroutine checking that all 32 `alpha` header words
in `qenv` lie within `BitPackedDoubleTabulation.hpMaskM qenv.hp`. -/
def checkSeedsAlphaProg (qenv : QEnv) : Memory.Prog ℕ := do
  let n32 ← pure 32
  let z0 ← pure 0
  let c1 ← pure 1
  let res ← checkSeedAlphaLoopProg ((qenv, (z0, c1)), n32)
  pure res.2

attribute [irreducible] checkSeedAlphaStepProg checkSeedAlphaLoopProg

/-- Uniform parameter-free `Realizes .exact` (`¬ReadsWidth`, zero auxiliary local work)
certificate for `checkSeedsAlphaProg`. -/
theorem realizes_checkSeedsAlpha :
    Realizes .exact checkSeedsAlphaProg encQEnv wordWords
      (fun w qenv _ => SeedAlphaEnv w qenv)
      (fun _ _ => 0) := by
  unfold checkSeedsAlphaProg
  realize [realizes_checkSeedAlphaLoop]
  all_goals
    obtain ⟨c, U, k, n_max, base, hfit, hqenv⟩ := h
    have he : SeedAlphaEnv w d := ⟨c, U, k, n_max, base, hfit, hqenv⟩
    obtain ⟨h32_pow, h1_pow⟩ := seedAlpha_bounds hfit
    try unfold Fits
  all_goals first
    | exact h32_pow
    | exact h1_pow
    | exact checkSeedAlphaStep_safe he 32 (0, 1) s (by decide)

/-- `checkSeedsAlphaProg` preserves `s` under `Memory.spec 0` and guarantees all 32 stage-1
multipliers fit in `hpMaskM qenv.hp` whenever it returns nonzero. -/
theorem checkSeedsAlphaProg_state_sound (qenv : QEnv) (s : Memory.State) :
    (Memory.spec 0).clientState s (checkSeedsAlphaProg qenv) = s ∧
      ((Memory.spec 0).clientResult s (checkSeedsAlphaProg qenv) ≠ 0 →
        ∀ j < 32, s.mem (qenv.qp.sBase0 + j * qenv.qp.sStride) ≤
          BitPackedDoubleTabulation.hpMaskM qenv.hp) := by
  obtain ⟨hst, hsound⟩ := checkSeedAlphaIter_spec qenv s 32 0 1
  unfold checkSeedsAlphaProg checkSeedAlphaLoopProg
  simp only [pure_bind]
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure, hst,
    StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  exact ⟨rfl, fun hne j hj => (hsound hne).2 j (Nat.zero_le j) (by omega)⟩

/-- Read-only `Memory.FramedTriple` specification of `checkSeedsAlphaProg`: preserves `s`,
issues empty-frame read-only steps (`cost ≤ 32`), and returns `1` under `SeedPrefixRep`. -/
theorem checkSeedsAlphaProg_framedTriple {c U w k n_max base : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hseeds : SeedPrefixRep base c U w n_max 32 θ s.mem) :
    Memory.FramedTriple w s (checkSeedsAlphaProg (mkQEnv c U w k n_max base)) 32 ∅
      fun res t => res = 1 ∧ t = s := by
  set qenv := mkQEnv c U w k n_max base
  have hloop :
      Memory.FramedTriple w s (iterate checkSeedAlphaStepProg qenv 32 (0, 1)) 32 ∅
        fun st t => st = (32, 1) ∧ t = s := by
    refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True) (c := 1)
      (fun m st t => st = (m, 1) ∧ t = s) ⟨rfl, rfl⟩ ?_ fun _ _ h _ => h).2
    intro j hj st t ⟨hst, ht⟩ _
    subst hst
    rcases ht with rfl
    refine ⟨trivial, ?_⟩
    have hseed_bd := seed_in_frontier hfr hj
    have hs_pos : 0 < seedSpace c w n_max := BitPackedDoubleTabulation.space_pos _ _ _ _ _
    have haddr : qenv.qp.sBase0 + j * qenv.qp.sStride < t.frontier := by
      dsimp only [qenv, mkQEnv, mkQuotientParams]
      unfold seedBase at hseed_bd
      omega
    have hal : t.mem (qenv.qp.sBase0 + j * qenv.qp.sStride) ≤
        BitPackedDoubleTabulation.hpMaskM qenv.hp := by
      dsimp only [qenv, mkQEnv, mkQuotientParams, BitPackedDoubleTabulation.hpMaskM_mk]
      simpa only [seedBase] using (hseeds ⟨j, hj⟩).1 ▸ Nat.le_sub_one_of_lt (θ ⟨j, hj⟩).alpha.isLt
    unfold checkSeedAlphaStepProg
    dsimp only
    simp only [pure_bind]
    framed_triple
  unfold checkSeedsAlphaProg checkSeedAlphaLoopProg
  simp only [pure_bind]
  refine Memory.FramedTriple.call_eq hloop (Set.empty_subset _) (c₂ := 0) ?_
  framed_triple

attribute [irreducible] checkSeedsAlphaProg

/-! ### 3. Physical-slot inverse key decoder (`decodeOccupiedSlotGenProg`) -/

/-- Non-exposed irreducible `O_c(1)` Word-RAM subroutine decoding `(uVal, val)` of an occupied
physical slot `d.slot` (`none` when empty or out of range, when `readSlotEKGenProg` rejects a slot
on Zone-1 `co > D` or Zone-2 `fc ≥ numCubbies`, or when `checkSeedsAlphaProg` returns `0`). -/
def decodeOccupiedSlotGenProg (d : SlotDecodeInput) : Memory.Prog (Option (ℕ × ℕ)) := do
  let res ← readSlotEKGenProg (d.pcx, d.slot)
  if res.found = 0 then
    pure none
  else do
    let ok ← checkSeedsAlphaProg d.qenv
    if ok = 0 then
      pure none
    else do
      let uRaw ← decodeKeyGenProg (d.qenv, res.ek)
      pure (some (uRaw, res.val))

private theorem ek_valid_of_readSlot {w c U k n_max base : ℕ} {d : SlotDecodeInput}
    {s : Memory.State} (hw : SlotDecodeWitness w c U k n_max base d s)
    (hfound : ((Memory.spec 0).clientResult s (readSlotEKGenProg (d.pcx, d.slot))).found ≠ 0) :
    ((Memory.spec 0).clientResult s (readSlotEKGenProg (d.pcx, d.slot))).ek.Valid U n_max := by
  obtain ⟨hfac_mul, hcLoc, hbWrap, hsPref, hquot⟩ :=
    clientResult_readSlotEKGenProg_bounds hfound
  refine ⟨?_, hw.hcPerFac ▸ hcLoc, hbWrap, ?_, hw.hquotBits ▸ hquot⟩
  · rw [hw.hnumCubbies, hw.hcPerFac] at hfac_mul
    have hmul : _ * cubbiesPerFac n_max < SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max :=
      (Nat.le_add_right _ _).trans_lt hfac_mul
    exact Nat.lt_of_mul_lt_mul_right hmul
  · rw [hw.hell] at hsPref
    exact hsPref

/-- Uniform parameter-free `Realizes .exact` (`¬ReadsWidth`, zero auxiliary local work)
certificate for `decodeOccupiedSlotGenProg`. -/
theorem realizes_decodeOccupiedSlotGen :
    Realizes .exact decodeOccupiedSlotGenProg
      (WordEncoding.encode (α := SlotDecodeInput))
      (WordEncoding.encode (α := Option (ℕ × ℕ)))
      SlotDecodePre
      (fun _ _ => 0) := by
  unfold decodeOccupiedSlotGenProg
  realize [realizesBounded_readSlotEKGen.toRealizes, realizes_checkSeedsAlpha,
    realizes_decodeKeyGen]
  all_goals
    rcases d with ⟨pcx_d, qenv_d, slot_d⟩
    obtain ⟨c, U, k, n_max, base, hpay, hth, hn, hnU, hU, hfit, hqenv,
      hnc, hcPF, hell, hqb⟩ := h
    dsimp only at hqenv ⊢
    have hw : SlotDecodeWitness w c U k n_max base ⟨pcx_d, qenv_d, slot_d⟩ s :=
      ⟨hpay, hth, hn, hnU, hU, hfit, hqenv, hnc, hcPF, hell, hqb⟩
    have hw_pos : 0 < w := hpay.env.rcEnv.w_pos
    try unfold Fits
  all_goals first
    | exact hpay
    | exact SeedAlphaEnv.mk c U k n_max base hfit hqenv
    | exact Nat.one_lt_two_pow hw_pos.ne'
    | (have hek_val := ek_valid_of_readSlot hw (by assumption)
       obtain ⟨hst_chk, hsound_chk⟩ := checkSeedsAlphaProg_state_sound qenv_d
         ((Memory.spec 0).clientState s (readSlotEKGenProg (pcx_d, slot_d)))
       rw [hst_chk]
       have hall := hsound_chk (by assumption)
       rw [hqenv] at hall
       dsimp only [mkQEnv, mkQuotientParams, BitPackedDoubleTabulation.hpMaskM_mk] at hall
       exact ⟨c, U, k, n_max, base, ⟨hth, hn, hnU, hU, hfit, hall, hqenv⟩, hek_val⟩)

/-- **Read-only `Memory.FramedTriple` specification of `decodeOccupiedSlotGenProg`**: preserves
`s`, issues empty-frame read-only steps (`Memory.charge ≤ 28 * singleEvalCost c + 64`), and returns
`none` when `slotRecordAt = none` or `some (decodeKey c U n_max θ ek, val)` when
`slotRecordAt = some (ek, val)`. -/
theorem decodeOccupiedSlotGenProg_framedTriple {c U w k n_max base slot : ℕ}
    {pcx : SlotPayloadCtx} {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : SlotDecodeWitness w c U k n_max base ⟨pcx, mkQEnv c U w k n_max base, slot⟩ s)
    (hfr_seeds : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hseeds : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr_rep : FRTablesRep pcx.frp s.mem)
    (hlvl_rep : LevelTabsRep pcx.ltp k s.mem)
    {coArr : ℕ → MiniArray ℕ pcx.dims.coDepthG}
    {offArr : ℕ → MiniArray ℕ pcx.dims.baseG}
    (hco_rep : VarBitArrayRep pcx.coVBA coArr s.mem)
    (hoff_rep : VarBitArrayRep pcx.offVBA offArr s.mem) :
    Memory.FramedTriple w s
      (decodeOccupiedSlotGenProg ⟨pcx, mkQEnv c U w k n_max base, slot⟩)
      (28 * singleEvalCost c + 64) ∅ fun res t =>
        t = s ∧
        match slotRecordAt pcx k s.mem coArr offArr slot with
        | none => res = none
        | some (ek, val) => res = some (decodeKey c U n_max θ ek, val) := by
  obtain ⟨res_rd, t_rd, hres_rd, _, hft_rd, _, ht_rd, hres_rec, _⟩ :=
    (readSlotEKGenProg_framedTriple hw.payload hfr_rep hlvl_rep hco_rep hoff_rep).exists_eq
  rw [ht_rd] at hft_rd
  unfold decodeOccupiedSlotGenProg
  dsimp only
  rw [show 28 * singleEvalCost c + 64 = 32 + (28 * singleEvalCost c + 32) by omega]
  cases hrec : slotRecordAt pcx k s.mem coArr offArr slot with
  | none =>
    rw [hrec] at hres_rec
    refine Memory.FramedTriple.call_eq hft_rd (Set.empty_subset _)
      (c₂ := 28 * singleEvalCost c + 32) ?_
    simp only [hres_rec, SlotReadOut.ofRecord, ↓reduceIte]
    framed_triple
  | some pair =>
    rcases pair with ⟨ek, val⟩
    have hfound : ((Memory.spec 0).clientResult s (readSlotEKGenProg (pcx, slot))).found ≠ 0 := by
      rw [hres_rd, hres_rec, hrec]
      exact one_ne_zero
    have hek_val : ek.Valid U n_max := by
      have hv := ek_valid_of_readSlot hw hfound
      rwa [hres_rd, hres_rec, hrec] at hv
    have hqw := quotientWitness_of_seedPrefixRep (k := k) hw.hth hw.hn hw.hnU hw.hU hw.hfit hseeds
    have hft_chk := checkSeedsAlphaProg_framedTriple (k := k) hfr_seeds hseeds
    have hft_dec := decodeKeyProg_spec hqw hseeds hfr_seeds hek_val
    refine Memory.FramedTriple.call_eq hft_rd (Set.empty_subset _)
      (c₂ := 28 * singleEvalCost c + 32) ?_
    simp only [hres_rec, hrec, SlotReadOut.ofRecord, one_ne_zero, ↓reduceIte]
    rw [show 28 * singleEvalCost c + 32 = 32 + 28 * singleEvalCost c by omega]
    refine Memory.FramedTriple.call_eq hft_chk (Set.empty_subset _)
      (c₂ := 28 * singleEvalCost c) ?_
    simp only [one_ne_zero, ↓reduceIte]
    refine Memory.FramedTriple.call_eq hft_dec (Set.empty_subset _) (c₂ := 0) ?_
    framed_triple

attribute [irreducible] decodeOccupiedSlotGenProg

/-! ### 4. Closed non-vacuity and concrete execution witness -/

private abbrev witM : ℕ := bMinKick 1
private abbrev witNMax : ℕ := kickThreshold 1
private abbrev witEll : ℕ := Dynamic.logLogFactor witNMax
private abbrev witB : ℕ := 64 * witEll + 1
private abbrev witW : ℕ := 2 * witM + 100
private abbrev witRegW : ℕ := 2 * witNMax
private abbrev witOffAux0 : ℕ := headerWords + 32 * seedSpace 1 witW witNMax
private abbrev witOffPop : ℕ := witOffAux0 + 32 * witRegW
private abbrev witP1 : ℕ := packedWords (2 ^ witB) witB witW
private abbrev witP2 : ℕ := packedWords (2 ^ witB * witB) witB witW
private abbrev witP3 : ℕ := packedWords (2 ^ (witB / 2) * witB * witB) witB witW
private abbrev witOffQuot : ℕ := witOffPop + witP1 + witP2 + witP3
private abbrev witOffVal : ℕ := witOffQuot + (witNMax + 2)
private abbrev witOffOcc : ℕ := witOffVal + (witNMax + 2)
private abbrev witOffMeta : ℕ := witOffOcc + (witNMax + 2)
private abbrev witF : ℕ := witOffMeta + (3 * 1 * vbaPageBits witEll) / witW + 2

private abbrev witFRP : FRTablesParams :=
  ⟨0, witOffPop, witOffPop + witP1, witOffPop + witP1 + witP2, witB, 2 ^ witB, 2 ^ (witB / 2), witW⟩

private abbrev witRC : SlotRouterCtx :=
  ⟨0, witW, witNMax, witEll, witM + 1, witOffAux0, witRegW, totalCubbies witNMax⟩

private abbrev witPCX : SlotPayloadCtx :=
  ⟨witFRP, witRC, ⟨cubbiesPerFac witNMax, 2, 2, 1⟩,
    ⟨witOffQuot, fullQuotBits witNMax witNMax, witOffVal, 1, witOffOcc, witOffMeta⟩⟩

private theorem witness_packedWords_le {N k : ℕ} (hk : k ≤ witW) :
    packedWords N k witW ≤ N + 2 := by
  have hw_def : witW = 2 * witM + 100 := rfl
  have hw_pos : 0 < witW := by omega
  unfold packedWords
  have hlt : N * k + witW - 1 < witW * (N + 1) := by
    rw [Nat.mul_add, mul_one]
    stride_omega
  exact Nat.add_le_add_right (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)) 2

private theorem witness_two_le_nMax : 2 ≤ witNMax := by
  have hm26 : 26224640 ≤ witM := le_bMinKick 1
  have hn_eq : witNMax = 2 ^ witM := rfl
  exact hn_eq ▸ (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by omega))

private theorem witness_reg_le {N k' : ℕ} (hk' : k' ≤ witW) (hN : N ≤ witNMax) :
    packedWords N k' witW ≤ witRegW :=
  (witness_packedWords_le hk').trans (by
    have hreg_def : witRegW = 2 * witNMax := rfl
    have := witness_two_le_nMax
    omega)

private theorem witness_two_nMax_lt : 2 * witNMax < 2 ^ witW := by
  have hw_def : witW = 2 * witM + 100 := rfl
  have hm26 : 26224640 ≤ witM := le_bMinKick 1
  have hn_eq : witNMax = 2 ^ witM := rfl
  rw [hn_eq, show 2 * 2 ^ witM = 2 ^ (witM + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

private theorem witness_b_le_pow_div : witB ≤ 2 ^ witEll / 64 := by
  have hb_def : witB = 64 * witEll + 1 := rfl
  have hell : 65 ≤ witEll := sixtyFive_le_logLogFactor (c := 1) le_rfl
  have h4096 : ∀ e, 65 ≤ e → 4096 * e + 128 ≤ 2 ^ e := fun e he => by
    induction e, he using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      rw [Nat.pow_succ]
      omega
  have h4096_wit := h4096 witEll hell
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 64)]
  omega

private theorem witness_F_bounds : 2560 * witEll ≤ witM ∧ witF < 2 ^ witW := by
  have hw_def : witW = 2 * witM + 100 := rfl
  have hb_def : witB = 64 * witEll + 1 := rfl
  have hell : 65 ≤ witEll := sixtyFive_le_logLogFactor (c := 1) le_rfl
  have h640 : 640 * witEll ≤ SuccinctWhp.bCharWhp witNMax := bCharWhp_ge_mul_ell (c := 1) le_rfl
  have h4b : 4 * SuccinctWhp.bCharWhp witNMax ≤ Nat.log 2 witNMax := Nat.mul_div_le _ 4
  have hn_eq : witNMax = 2 ^ witM := rfl
  have hm_log : Nat.log 2 witNMax = witM := by rw [hn_eq, Nat.log_pow Nat.one_lt_two]
  have hm26 : 26224640 ≤ witM := le_bMinKick 1
  have hell2560 : 2560 * witEll ≤ witM := by omega
  have h32s : 32 * seedSpace 1 witW witNMax ≤ witNMax + 224 :=
    (mul_seedSpace_le (c := 1) (w := witW) (by omega) le_rfl
      ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds 1))).trans
      (Nat.add_le_add (Nat.div_le_self _ _) (by decide))
  have hp123 : witP1 + witP2 + witP3 ≤ 3 * witNMax + 6 := by
    have hb_lt : witB < 2 ^ witB := Nat.lt_two_pow_self
    have hpb : 2 ^ witB * witB ≤ 2 ^ (2 * witB) :=
      (Nat.mul_le_mul_left _ hb_lt.le).trans_eq (by rw [← Nat.pow_add, Nat.two_mul])
    have hbh : 2 ^ (witB / 2) * witB * witB ≤ 2 ^ (3 * witB) :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _))
        hb_lt.le) hb_lt.le).trans_eq (by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          omega)
    have hpow3 : 2 ^ (3 * witB) ≤ witNMax := hn_eq ▸ Nat.pow_le_pow_right two_pos (by omega)
    have hpow1 : 2 ^ witB ≤ witNMax := (Nat.pow_le_pow_right two_pos (by omega)).trans hpow3
    have hpow2 : 2 ^ (2 * witB) ≤ witNMax := (Nat.pow_le_pow_right two_pos (by omega)).trans hpow3
    have hp1 : witP1 ≤ 2 ^ witB + 2 := witness_packedWords_le (by omega)
    have hp2 : witP2 ≤ 2 ^ (2 * witB) + 2 :=
      (witness_packedWords_le (by omega)).trans (Nat.add_le_add_right hpb 2)
    have hp3 : witP3 ≤ 2 ^ (3 * witB) + 2 :=
      (witness_packedWords_le (by omega)).trans (Nat.add_le_add_right hbh 2)
    omega
  have hmeta : (3 * 1 * vbaPageBits witEll) / witW + 2 ≤ witNMax := by
    unfold vbaPageBits
    have hdiv := Nat.div_le_self (3 * 1 * 2 ^ (3 * witEll)) witW
    have h4 : 4 * 2 ^ (3 * witEll) ≤ witNMax := by
      rw [show 4 * 2 ^ (3 * witEll) = 2 ^ (3 * witEll + 2) by rw [Nat.pow_add, Nat.mul_comm]]
      exact hn_eq ▸ Nat.pow_le_pow_right two_pos (by omega)
    have hpos : 2 ≤ 2 ^ (3 * witEll) := (by decide : 2 ≤ 2 ^ 2).trans
      (Nat.pow_le_pow_right two_pos (by omega))
    omega
  have hF_lt : witF < 2 ^ witW := by
    have hle : witF ≤ 72 * witNMax + 300 := by
      dsimp only [witF, witOffMeta, witOffOcc, witOffVal, witOffQuot, witOffPop, witOffAux0,
        witRegW]
      unfold headerWords
      omega
    have hm10 : 72 * witNMax + 300 < 2 ^ (witM + 10) := by
      have hn9 : 512 ≤ 2 ^ witM := Nat.pow_le_pow_right two_pos (by omega : 9 ≤ witM)
      have hlt74 : 74 * 2 ^ witM < 2 ^ (witM + 10) := by
        rw [Nat.add_comm witM 10, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
      have h300 : 300 ≤ 2 * 2 ^ witM := (by decide : 300 ≤ 2 * 512).trans
        (Nat.mul_le_mul_left 2 hn9)
      have hle74 : 72 * 2 ^ witM + 300 ≤ 74 * 2 ^ witM :=
        (Nat.add_le_add_left h300 _).trans_eq (by rw [← Nat.add_mul])
      rw [hn_eq]
      exact hle74.trans_lt hlt74
    exact hle.trans_lt (hm10.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨hell2560, hF_lt⟩

private theorem witness_vbaEnv {offAux inst : ℕ} (hinst : inst < 3)
    (hfitA : Fits witW (offAux + 3 * witRegW))
    (hfitM : Fits witW (witOffMeta + (((inst + 1) * 1) * vbaPageBits witEll) / witW + 2)) :
    VBAEnv witW
      ⟨witFRP, 2, witEll, totalCubbies witNMax, offAux, witRegW, witOffMeta, inst, 1⟩ := by
  have hw_def : witW = 2 * witM + 100 := rfl
  have hb_def : witB = 64 * witEll + 1 := rfl
  have hell : 65 ≤ witEll := sixtyFive_le_logLogFactor (c := 1) le_rfl
  obtain ⟨hell2560, _⟩ := witness_F_bounds
  have hn_eq : witNMax = 2 ^ witM := rfl
  have hm26 : 26224640 ≤ witM := le_bMinKick 1
  have h2_6e : 2 ∣ 2 ^ (6 * witEll) := dvd_pow_self 2 (by omega)
  have hz1 := numFac_mul_cubbies_mul_cubbySize_le witNMax
  have h6e_lt : 2 ^ (6 * witEll) ≤ witNMax := hn_eq ▸ Nat.pow_le_pow_right two_pos (by omega)
  have hdir_n : vbaNumSc ⟨witFRP, 2, witEll, totalCubbies witNMax, offAux, witRegW, witOffMeta,
      inst, 1⟩ ≤ witNMax := by
    unfold vbaNumSc vbaScPerCubby
    exact (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans hz1
  have h2p_le : 2 * vbaPLocal witEll ≤ 2 ^ (6 * witEll) := by
    unfold vbaPLocal
    have h1 : 2 * 2 ^ (4 * witEll) = 2 ^ (4 * witEll + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h1]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have haux1_n : totalCubbies witNMax * (2 * vbaPLocal witEll) ≤ witNMax :=
    (Nat.mul_le_mul_left _ h2p_le).trans hz1
  have hpg_n : totalCubbies witNMax * vbaPLocal witEll ≤ witNMax :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))).trans haux1_n
  have hcub_w : (totalCubbies witNMax + 1) * 2 ^ (6 * witEll) < 2 ^ witW := by
    rw [Nat.add_mul, one_mul]
    have h2n := witness_two_nMax_lt
    exact (Nat.add_le_add hz1 h6e_lt).trans_lt (by omega)
  have hn2 := witness_two_le_nMax
  refine ⟨rfl, hell, ?_, ?_, witness_b_le_pow_div, le_rfl, ?_, h2_6e,
    hinst, ?_, hcub_w, witness_reg_le ?_ hdir_n, witness_reg_le ?_ haux1_n,
    witness_reg_le (by
      unfold vbaPtrBits
      dsimp only [witFRP]
      omega) hpg_n, by simpa only [witFRP, Nat.zero_add] using hfitA,
    by simpa only [witFRP, Nat.zero_add] using hfitM⟩
  all_goals dsimp only
  all_goals try dsimp only [witFRP]
  all_goals try omega
  unfold vbaPtrBits
  dsimp only [witFRP]
  exact (by decide : 1 + 1 < 2 ^ 64).trans_le (Nat.pow_le_pow_right two_pos (by omega))

private theorem witOffMeta_le_witF : witOffMeta ≤ witF := by
  dsimp only [witF]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

private theorem witOffPop_le_witF : witOffPop ≤ witF := by
  have h1 : witOffPop ≤ witOffQuot := by
    dsimp only [witOffQuot]
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have h2 : witOffQuot ≤ witOffMeta := by
    dsimp only [witOffMeta, witOffOcc, witOffVal]
    exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  exact (h1.trans h2).trans witOffMeta_le_witF

private theorem witness_rcEnv : SlotRouterEnv witW witRC := by
  obtain ⟨hell2560, hF_lt⟩ := witness_F_bounds
  have hw_def : witW = 2 * witM + 100 := rfl
  have hn_eq : witNMax = 2 ^ witM := rfl
  have hm26 : 26224640 ≤ witM := le_bMinKick 1
  have hell : 65 ≤ witEll := sixtyFive_le_logLogFactor (c := 1) le_rfl
  have hz1 := numFac_mul_cubbies_mul_cubbySize_le witNMax
  have h6e_le : 2 ^ (6 * witEll) ≤ witNMax := hn_eq ▸ Nat.pow_le_pow_right two_pos (by omega)
  have hcub_le : totalCubbies witNMax ≤ witNMax :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (6 * witEll))).trans hz1
  have hn2 := witness_two_le_nMax
  refine ⟨rfl, hell, ?_, ?_, ?_, ?_, hz1, ?_, ?_,
    hF_lt.trans_le' (witOffPop_le_witF.trans' (by
      dsimp only [witRC, witOffPop, witOffAux0]
      omega)),
    witness_reg_le ?_ le_rfl, witness_reg_le ?_ hcub_le,
    witness_reg_le ?_ hcub_le, witness_reg_le ?_ (Nat.sub_le _ _),
    witness_reg_le ?_ (Nat.sub_le _ _)⟩
  · dsimp only [witRC]
    omega
  · dsimp only [witRC]
    omega
  · dsimp only [witRC]
    omega
  · dsimp only [witRC]
    exact hn_eq ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  · rw [Nat.add_mul, one_mul]
    have h2n := witness_two_nMax_lt
    exact (Nat.add_le_add hz1 h6e_le).trans_lt (by omega)
  · dsimp only [witRC, witOffAux0]
    unfold headerWords
    omega
  all_goals try dsimp only [witRC]
  all_goals omega

private theorem witness_payload_pre :
    let s0 : Memory.State := ⟨fun _ => 0, witF⟩
    SlotDecodeWitness witW 1 witNMax 1 witNMax 0 ⟨witPCX, mkQEnv 1 witNMax witW 1 witNMax 0, 0⟩
      s0 ∧
    0 + headerWords + 32 * seedSpace 1 witW witNMax ≤ witF ∧
    Memory.WellFormed witW s0 := by
  have hrc := witness_rcEnv
  obtain ⟨hell2560, hF_lt⟩ := witness_F_bounds
  have hw_def : witW = 2 * witM + 100 := rfl
  have hm26 : 26224640 ≤ witM := le_bMinKick 1
  have hn_eq : witNMax = 2 ^ witM := rfl
  have hb_def : witB = 64 * witEll + 1 := rfl
  have hell : 65 ≤ witEll := hrc.ell_ge
  have hle_pop {x : ℕ} (hx : x ≤ witOffPop) : Fits witW x :=
    hF_lt.trans_le' (hx.trans witOffPop_le_witF)
  have hqb : fullQuotBits witNMax witNMax ≤ witW := by
    unfold fullQuotBits bucketIndexBits
    have h1 : keyBits witNMax ≤ witM + 1 := Nat.clog_le_of_le_pow
      (hn_eq ▸ Nat.pow_le_pow_right two_pos (by omega))
    omega
  have hco := witness_vbaEnv (offAux := witRC.offReg 14) (inst := 0) (by decide)
    (hle_pop (by
      dsimp only [witOffPop, witOffAux0, witRC, SlotRouterCtx.offReg]
      omega))
    (hF_lt.trans_le' (by
      have := Nat.div_le_div_right (c := witW) (Nat.mul_le_mul_right (vbaPageBits witEll)
        (by decide : (0 + 1) * 1 ≤ 3 * 1))
      dsimp only [witF]
      omega))
  have hoff := witness_vbaEnv (offAux := witRC.offReg 17) (inst := 2) (by decide)
    (hle_pop (by
      dsimp only [witOffPop, witOffAux0, witRC, SlotRouterCtx.offReg]
      omega)) hF_lt
  have hfr_valid : witFRP.Valid witF := by
    have hmeta := witOffMeta_le_witF
    have h2n := witness_two_le_nMax
    refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
    all_goals dsimp only [witFRP, witOffMeta, witOffOcc, witOffVal, witOffQuot, witOffPop,
      witP1, witP2, witP3] at hmeta ⊢
    all_goals omega
  have hpay : SlotPayloadPre witW witPCX ⟨fun _ => 0, witF⟩ := by
    have hmeta := witOffMeta_le_witF
    have hpop := witOffPop_le_witF
    have hpq := witness_packedWords_le hqb (N := witNMax)
    have hp1 := witness_packedWords_le (by omega : 1 ≤ witW) (N := witNMax)
    refine ⟨⟨hrc, hco, hoff, rfl, (cubbiesPerFac_bounds (c := 1) le_rfl).bot_lt, hqb, by
        dsimp only [witPCX]
        omega⟩,
      hfr_valid, ?_, ?_, ?_, ?_, by
        dsimp only [witPCX, witRC, witF]
        rw [Nat.zero_add]⟩
    all_goals dsimp only [witPCX, witRC, witOffMeta, witOffOcc, witOffVal, witOffQuot,
      witOffPop] at hmeta hpop ⊢
    all_goals omega
  refine ⟨⟨hpay, le_rfl, hn_eq ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega), le_rfl,
      hn_eq ▸ Nat.pow_le_pow_right two_pos (by omega), hle_pop (by
        dsimp only [witOffPop, witOffAux0]
        omega), rfl, rfl, rfl, rfl, rfl⟩,
    ?_, ⟨hF_lt, fun _ => Nat.two_pow_pos _⟩⟩
  exact (Nat.le_add_right _ _).trans witOffPop_le_witF

private theorem witness_init_state :
    ∃ t₂ : Memory.State, Memory.WellFormed witW t₂ ∧ t₂.frontier = witF ∧
      FRTablesRep witFRP t₂.mem ∧ LevelTabsRep witPCX.ltp 1 t₂.mem ∧
      ∀ a, (16 ≤ a ∧ a < witOffAux0) ∨ (witOffAux0 + 14 * witRegW ≤ a ∧ a < witOffPop) ∨
        (witRC.base + witOffOcc ≤ a ∧ a ≤ witRC.base + witOffOcc + 1) → t₂.mem a = 0 := by
  obtain ⟨hw0, _, hwf0⟩ := witness_payload_pre
  obtain ⟨_, t₁, _, _, _, hmod₁, hfr₁, hwf₁, hrep₁⟩ :=
    (framedTriple_initFRTablesGen witFRP ⟨fun _ => 0, witF⟩ hwf0 hw0.payload.frpValid).exists_eq
  have hnc_pos : 0 < witPCX.rc.numCubbies := by
    dsimp only [witPCX, witRC]
    unfold totalCubbies SuccinctWhp.numBucketsWhp
    exact Nat.mul_pos (Nat.two_pow_pos _) (cubbiesPerFac_bounds (c := 1) le_rfl).bot_lt
  have hltp_pw : packedWords (witEll + 2) witEll witW ≤ witRegW :=
    ltp_packedWords_le witness_rcEnv hnc_pos
  obtain ⟨_, _, hltp_env, hltp_frp, hltp_ha⟩ := vbaPre_of_pre hw0.payload hnc_pos
  have hdisj₁ : Disjoint witPCX.ltp.region witPCX.ltp.frp.allRegion :=
    Set.disjoint_left.mpr fun a ha hfrp => by
      dsimp only [witPCX, SlotPayloadCtx.ltp, witRC, witFRP, SlotRouterCtx.offReg,
        witOffPop] at ha hfrp
      region_omega
  obtain ⟨_, t₂, _, _, _, hmod₂, hlvl₂, hfr₂, hwf₂, hrep₂⟩ :=
    (framedTriple_initLevelTabsGen (k := 1) ⟨hltp_env, hfr₁ ▸ hltp_frp, hfr₁ ▸ hltp_ha⟩
      hrep₁ hwf₁ hdisj₁).exists_eq
  refine ⟨t₂, hwf₂, hfr₂.trans hfr₁, hrep₂, hlvl₂, fun a ha => ?_⟩
  have hlt_F : a < witF := by
    rcases ha with ⟨_, hlt⟩ | ⟨_, hlt⟩ | ⟨_, hle⟩
    · exact hlt.trans_le ((Nat.le_add_right _ _).trans witOffPop_le_witF)
    · exact hlt.trans_le witOffPop_le_witF
    · have hmeta := witOffMeta_le_witF
      dsimp only [witRC, witOffMeta] at hle hmeta ⊢
      omega
  have hltp_pw' : packedWords (witEll + 2) witEll witW ≤ 2 * witNMax := hltp_pw
  refine (hmod₂.2 a (hfr₁.symm ▸ hlt_F) ?_).trans (hmod₁.2 a hlt_F ?_)
  · dsimp only [witPCX, SlotPayloadCtx.ltp, witRC, SlotRouterCtx.offReg, witOffOcc, witOffVal,
      witOffQuot, witOffPop, witOffAux0, witRegW] at ha ⊢
    rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> region_omega
  · dsimp only [witFRP, witOffOcc, witOffVal, witOffQuot, witOffPop, witOffAux0, witRegW,
      witRC, witP1, witP2, witP3] at ha ⊢
    rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> region_omega

private example :
    ∃ (c U w k n_max base : ℕ) (pcx : SlotPayloadCtx) (s : Memory.State),
      SlotDecodeWitness w c U k n_max base ⟨pcx, mkQEnv c U w k n_max base, 0⟩ s ∧
      Memory.WellFormed w s ∧
      Memory.FramedTriple w s
        (decodeOccupiedSlotGenProg ⟨pcx, mkQEnv c U w k n_max base, 0⟩)
        (28 * singleEvalCost c + 64) ∅ (fun res t => res = none ∧ t = s) := by
  obtain ⟨hw0, hfr0, _⟩ := witness_payload_pre
  obtain ⟨t₂, hwf₂, hfr_eq, hrep₂, hlvl₂, ht₂_clean⟩ := witness_init_state
  have hfr0' : witF ≤ t₂.frontier := hfr_eq.ge
  let co0 : ℕ → MiniArray ℕ witPCX.dims.coDepthG := fun _ => MiniArray.init 0
  let off0 : ℕ → MiniArray ℕ witPCX.dims.baseG := fun _ => MiniArray.init 0
  have hvba0 (vp : VBAParams) (henv : VBAEnv vp.frp.w vp) (h16 : vp.frp.base = 0)
      (hinst : 16 + 2 * vp.instIdx + 1 < witOffAux0)
      (haux : witOffAux0 + 14 * witRegW ≤ vp.offAux ∧ vp.offAux + 3 * vp.regWords ≤ witOffPop) :
      VarBitArrayRep vp (fun _ => MiniArray.init 0) t₂.mem :=
    vbaRep_of_zero henv
      ⟨ht₂_clean _ (Or.inl (by omega)), ht₂_clean _ (Or.inl (by omega))⟩
      fun a ⟨ha1, ha2⟩ => ht₂_clean a (Or.inr (Or.inl (by omega)))
  have hco_rep : VarBitArrayRep witPCX.coVBA co0 t₂.mem :=
    hvba0 witPCX.coVBA hw0.payload.env.coEnv rfl (by
      dsimp only [witPCX, SlotPayloadCtx.coVBA, witOffAux0]
      unfold headerWords
      omega) (by
      dsimp only [witPCX, SlotPayloadCtx.coVBA, witRC, SlotRouterCtx.offReg, witOffPop]
      omega)
  have hoff_rep : VarBitArrayRep witPCX.offVBA off0 t₂.mem :=
    hvba0 witPCX.offVBA hw0.payload.env.offEnv rfl (by
      dsimp only [witPCX, SlotPayloadCtx.offVBA, witOffAux0]
      unfold headerWords
      omega) (by
      dsimp only [witPCX, SlotPayloadCtx.offVBA, witRC, SlotRouterCtx.offReg, witOffPop]
      omega)
  have hseeds0 : SeedPrefixRep 0 1 witNMax witW witNMax 32
      (extractSeedPrefix 0 1 witNMax witW witNMax 32 (fun _ => 0)) (fun _ => 0) := fun _ =>
    BitPackedDoubleTabulation.seedRep_extractSeed (Nat.two_pow_pos _)
  have hseeds2 : SeedPrefixRep 0 1 witNMax witW witNMax 32
      (extractSeedPrefix 0 1 witNMax witW witNMax 32 (fun _ => 0)) t₂.mem :=
    SeedPrefixRep.congr_mem hw0.payload.env.rcEnv.w_pos hseeds0 fun a ha1 ha2 => by
      unfold headerWords at ha1
      exact ht₂_clean a (Or.inl ⟨by omega, ha2⟩)
  have hwo : wordOffset 1 witW 0 = 0 := by
    unfold wordOffset
    simp only [Nat.zero_mul, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
  have hocc0 : readPacked (witRC.base + witOffOcc) 1 witW t₂.mem 0 = 0 :=
    readPacked_zero (ht₂_clean _ (Or.inr (Or.inr (by omega))))
      (ht₂_clean _ (Or.inr (Or.inr (by omega))))
  have hw2 : SlotDecodeWitness witW 1 witNMax 1 witNMax 0
      ⟨witPCX, mkQEnv 1 witNMax witW 1 witNMax 0, 0⟩ t₂ :=
    ⟨slotPayloadPre_mono hfr0' hw0.payload,
      hw0.hth, hw0.hn, hw0.hnU, hw0.hU, hw0.hfit, hw0.hqenv,
      hw0.hnumCubbies, hw0.hcPerFac, hw0.hell, hw0.hquotBits⟩
  have hrec : slotRecordAt witPCX 1 t₂.mem co0 off0 0 = none := by
    unfold slotRecordAt
    dsimp only
    rw [hocc0]
    simp only [↓reduceIte, dite_eq_ite, ite_self]
  have hft := decodeOccupiedSlotGenProg_framedTriple hw2 (hfr0.trans hfr0') hseeds2 hrep₂ hlvl₂
    hco_rep hoff_rep
  rw [hrec] at hft
  exact ⟨1, witNMax, witW, 1, witNMax, 0, witPCX, t₂, hw2, hwf₂,
    hft.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
