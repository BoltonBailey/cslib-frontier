/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SlotPayloadProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Codec
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildBaseProg
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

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
    | stride_omega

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
      prog_cost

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

/-- Closed source-level non-vacuity witness on the all-zero `SaltBuildEnv.exists_init_witness`
arena: inhabits `SlotDecodeWitness` and `Memory.WellFormed` and exercises
`decodeOccupiedSlotGenProg_framedTriple` on the unoccupied slot `0` (yielding `none`). Does not
invoke native compiled execution or exercise an occupied slot. -/
private example :
    ∃ (c U w k n_max base : ℕ) (pcx : SlotPayloadCtx) (s : Memory.State),
      SlotDecodeWitness w c U k n_max base ⟨pcx, mkQEnv c U w k n_max base, 0⟩ s ∧
      Memory.WellFormed w s ∧
      Memory.FramedTriple w s
        (decodeOccupiedSlotGenProg ⟨pcx, mkQEnv c U w k n_max base, 0⟩)
        (28 * singleEvalCost c + 64) ∅ (fun res t => res = none ∧ t = s) := by
  let n := kickThreshold 1
  let w := 2 * bMinKick 1 + 100
  let p := largeParams 1 n n w 1 n
  let pcx := mkSlotPayloadCtx 1 n n w 1 n 0
  have hn : n < 2 ^ w :=
    Nat.pow_lt_pow_right Nat.one_lt_two (show bMinKick 1 < 2 * bMinKick 1 + 100 by omega)
  obtain ⟨s, hwf, hfr, hfr_r, hlvl, hco, hoff, _, hseeds, hclr⟩ :=
    SaltBuildEnv.exists_init_witness (fun _ => 0) (fun _ => Nat.two_pow_pos _) (fun _ _ => rfl)
  have hfr0 : 0 + totalSpace p ≤ s.frontier := ((Nat.zero_add _).trans hfr.symm).le
  have hfit : Fits w (0 + totalSpace p) := hwf.frontier_fits.of_le hfr0
  have hpay : SlotPayloadPre w pcx s :=
    slotPayloadPre_mkSlotPayloadCtx (c := 1) (U := n) (V := n) (k := 1) (n_max := n)
      le_rfl hn hn.le hn.le hfit hfr0
  have hseeds_le := first32Seeds_le_totalSpace 1 n n w 1 n 0
  have hw : SlotDecodeWitness w 1 n 1 n 0 ⟨pcx, mkQEnv 1 n w 1 n 0, 0⟩ s :=
    ⟨hpay, le_rfl, hn, le_rfl, hn.le, hfit.of_le hseeds_le, rfl, rfl, rfl, rfl, rfl⟩
  have hocc0 : readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w s.mem 0 = 0 := by
    change readPacked (0 + offOcc p) 1 w s.mem 0 = 0
    have hwo : wordOffset 1 w 0 = 0 := by
      rw [wordOffset, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_div]
    have h4_occ : offAuxRegion 1 w n 4 ≤ offOcc p :=
      (offAuxRegion_mono (by decide : 4 ≤ 32)).trans
        (show offAuxRegion 1 w n 32 ≤ offOcc p from
          (Nat.le_add_right p.hSpace (quotWords p)).trans
            (Nat.le_add_right (offVal p) (valWords p)))
    have hocc_hi : offOcc p + 2 ≤ totalSpace p :=
      (Nat.add_le_add_left (show 2 ≤ occWords p from Nat.le_add_left 2 _) _).trans
        (occ_end_le_totalSpace p)
    have hz {x : ℕ} (hlo : offOcc p ≤ x) (hhi : x < offOcc p + 2) : s.mem x = 0 :=
      hclr x (hhi.trans_le hocc_hi) (Or.inr (h4_occ.trans hlo))
    exact readPacked_zero (hz (by omega) (by omega)) (hz (by omega) (by omega))
  let co0 : ℕ → MiniArray ℕ pcx.dims.coDepthG := fun _ => MiniArray.init 0
  let off0 : ℕ → MiniArray ℕ pcx.dims.baseG := fun _ => MiniArray.init 0
  have hft := decodeOccupiedSlotGenProg_framedTriple (coArr := co0) (offArr := off0)
    hw (hseeds_le.trans hfr0) hseeds hfr_r hlvl hco hoff
  rw [show slotRecordAt pcx 1 s.mem co0 off0 0 = none by
    simp only [slotRecordAt, hocc0, ↓reduceIte, dite_eq_ite, ite_self]] at hft
  exact ⟨1, n, w, 1, n, 0, pcx, s, hw, hwf, hft.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
