/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildBaseProg
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SlotDecodeProg
import CslibFrontier.Tactic.Realize

/-!
# Early-Exit Salted Intra-Bucket Table Builder (`SaltBuildProg`)

This module implements and verifies `probeSaltItemsProg` and `buildSaltedTableGenProg`, the
single-salt probe pass and early-exit salted intra-bucket mini-table builder over `AuxRegion 27`
for the large-capacity quotiented `k`-kick tree (`kickThreshold c ≤ n_max`,
[BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Sections 4.2–4.3 and 5.1–5.3).

Given `m ≤ z2CapKick c n_max` occupied physical slot indices staged in
`AuxRegion 27[z2PageCells n_max .. z2PageCells n_max + m)` holding distinct encoded keys `keys`,
`buildSaltedTableGenProg` tests salts `0, 1, …` up to `sMaxKick c n_max` via `boundedWhile`:
each trial clears `AuxRegion 27[0 .. bktTableCells m)` with `forRangeProg` (`4` charges per cell),
then runs `probeSaltItemsProg` (`forRangeFoldProg` over the `m` staged slots, decoding each key via
`decodeOccupiedSlotGenProg`, hashing `(salt, u)` under `Seed idx` via `evalSaltedAtProg`, and
writing `1 + slots j` into the masked cell if empty or flagging a collision otherwise, in at most
`29 * singleEvalCost c + 73` charges per slot). It returns
`minS := kickMinValidSalt c U n_max idx θ (Finset.univ.image keys)` in at most
`(minS + 1) * (4 * bktTableCells m + m * (29 * singleEvalCost c + 73) + 1)` memory charges
(`O_c((1 + m ^ 3) * (minS + 1))`, since `bktTableCells 0 = 32` and `bktTableCells m ≤ 32 * m ^ 3`
for `1 ≤ m`), covering both collision-free (`minS < sMaxKick c n_max`, where the mini-table is
populated) and collision-exhausted (`minS = sMaxKick c n_max`) outcomes while leaving all words
outside `Aux27Footprint` and all `AuxRegion 27` packed cells at index `≥ bktTableCells m` unchanged.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.Aux27Frame`: shared postcondition frame bundling
  `Memory.WellFormed`, unchanged frontier, unbounded equality outside `Aux27Footprint`, and
  preservation of `AuxRegion 27` packed cells at index `≥ lo`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildPre`: named `Memory.FramedTriple`
  precondition shared by `probeSaltItemsProg_framedTriple` and
  `buildSaltedTableGenProg_framedTriple`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SaltProbePost`, `SaltBuildPost`: named
  postconditions extending `Aux27Frame` for a single candidate salt (`coll = 0 ↔
  kickSaltCollisionFree`) and for the full early-exit search (`res = kickMinValidSalt`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.probeSaltItemsProg`,
  `buildSaltedTableGenProg`: non-exposed irreducible single-salt probe pass and early-exit salted
  intra-bucket mini-table builder over `AuxRegion 27`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_probeSaltItems`,
  `realizes_buildSaltedTableGen`: uniform parameter-free `Realizes .exact` (`¬ReadsWidth`, zero
  auxiliary local work) certificates under `SaltBuildEnv` and `SlotPayloadPre`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.probeSaltItemsProg_framedTriple`,
  `buildSaltedTableGenProg_framedTriple`: `Memory.FramedTriple` specifications over
  `Aux27Footprint` refining `kickSaltCollisionFree` and `kickMinValidSalt` (for both valid and
  collision-exhausted salts).

## Implementation notes

* Both realization certificates yield `Realizes .exact` (rather than `RealizesBounded .exact`)
  because `decodeOccupiedSlotGenProg` (`SlotDecodeProg`, via `QuotientCodeProg.Codec`,
  `MultiLimbDoubleTabulation`, and `ForRangeFold`) exposes `Realizes .exact`. Their safety
  preconditions omit all representation invariants (`SeedPrefixRep`, `FRTablesRep`, `LevelTabsRep`,
  `VarBitArrayRep`), keeping only `SaltBuildEnv` and the frontier-bounded `SlotPayloadPre` required
  by `realizes_decodeOccupiedSlotGen`.
* `SaltBuildPre` omits `0 < w`, `Fits w (base + totalSpace ...)`, `slots j < n_max`, `2 ≤ m`, and
  salt-existence assumptions: the first three follow from `hth`/`hn`, `hwf.frontier_fits`/`hfr_tot`,
  and `slotRecordAt = some`, while the last two are unnecessary for the framed specifications.
* `Aux27Frame.outside` records unbounded equality outside `Aux27Footprint` (not gated by
  `a < s₀.frontier`) so `FramedTriple.call` continuations can pass it directly to
  `slotDecodeInvs_of_outside_aux27`.
* A closed source-level `private example` builds on `SaltBuildEnv.exists_init_witness` with one
  occupied Zone-1 slot (`slot = 0`, `u = 0`) under the zero seed, checking `SaltBuildEnv` and
  `SlotPayloadPre` at `m = 2` and `buildSaltedTableGenProg_framedTriple` at `m = 1` (`res = 0`,
  cell `0` equal to `1`, cell `1` equal to `0`); it does not invoke native realization or a
  multi-key (`m ≥ 2`) bucket.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation (seedRep_extractSeed)

/-! ### 1. Shared `AuxRegion 27` geometry and framing -/

private abbrev aux27Cap (c n_max : ℕ) : ℕ :=
  z2PageCells n_max + z2CapKick c n_max + 2

private theorem le_aux27Cap {c n_max x : ℕ} (h : x ≤ z2PageCells n_max) :
    x ≤ aux27Cap c n_max := by
  unfold aux27Cap
  omega

private theorem lt_aux27Cap {c n_max x : ℕ} (h : x < z2PageCells n_max + z2CapKick c n_max + 2) :
    x < aux27Cap c n_max :=
  h

private abbrev aux27At (c w n_max base : ℕ) (mem : ℕ → ℕ) (j : ℕ) : ℕ :=
  readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w mem j

private abbrev saltHashAt (c U n_max : ℕ) (idx : Fin 32) (θ : KickSeedPrefix c U n_max 32)
    (m salt : ℕ) (u : Fin U) : ℕ :=
  evalSingleSeed c U n_max idx θ salt u.val (bktTableExp m)

private theorem offReg_eq (c w n_max r : ℕ) :
    offAuxRegion c w n_max 0 + r * auxRegionWords w n_max = offAuxRegion c w n_max r :=
  offAuxRegion_add.trans (congrArg (offAuxRegion c w n_max) (Nat.zero_add r))

private theorem offReg_succ_le {c w n_max r x : ℕ} (hr : r + 1 ≤ 32)
    (hx : x ≤ auxRegionWords w n_max) :
    offAuxRegion c w n_max r + x ≤ offAuxRegion c w n_max 32 :=
  (Nat.add_le_add_left hx _).trans (offAuxRegion_succ_le hr)

private structure Aux27Geom (c w n_max base : ℕ) : Prop where
  w_pos : 0 < w
  ell_ge : 65 ≤ Dynamic.logLogFactor n_max
  e6p2_lt : 6 * Dynamic.logLogFactor n_max + 2 < w
  ptrB_le : ptrBits n_max ≤ w
  pw_le : packedWords (aux27Cap c n_max) (ptrBits n_max) w ≤ auxRegionWords w n_max
  fit27 : Fits w (base + (offAuxRegion c w n_max 0 + 27 * auxRegionWords w n_max) +
    packedWords (aux27Cap c n_max) (ptrBits n_max) w)
  fit_cap : Fits w (aux27Cap c n_max)
  seeds_le_aux0 : headerWords + 32 * seedSpace c w n_max ≤ offAuxRegion c w n_max 0
  fit_seeds : Fits w (base + headerWords + 32 * seedSpace c w n_max)
  sMax_lt_w : sMaxKick c n_max < 2 ^ w

private theorem aux27Geom_of {c U V w k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    Aux27Geom c w n_max base := by
  have hrc := (slotPayloadEnv_mkSlotPayloadCtx hth hn hU hV hfit).rcEnv
  have hfit_h : Fits w (base + headerWords + hashTotalWords c w n_max + auxTotalWords w n_max) :=
    hrc.auxEnd_fits.of_le (by
      have haux : auxTotalWords w n_max = 32 * auxRegionWords w n_max := rfl
      dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx]
      unfold offAuxRegion
      omega)
  obtain ⟨hpw, hfit27, _, hfit_cap⟩ := aux27_cap_fit hth hn hfit_h
  have h32 : 32 * seedSpace c w n_max ≤ hashTotalWords c w n_max :=
    Nat.mul_le_mul_right _ ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds c))
  have hs_aux0 : headerWords + 32 * seedSpace c w n_max ≤ offAuxRegion c w n_max 0 := by
    unfold offAuxRegion
    omega
  have hlog_lt : Nat.log 2 n_max < w :=
    Nat.log_lt_of_lt_pow ((Nat.two_pow_pos _).trans_le hth).ne' hn
  have hb_lt : SuccinctWhp.bCharWhp n_max < w := (Nat.div_le_self _ 4).trans_lt hlog_lt
  have hell : 65 ≤ Dynamic.logLogFactor n_max := hrc.ell_ge
  have h16 : 16 * Dynamic.logLogFactor n_max < w := hrc.ell16_lt
  exact ⟨hrc.w_pos, hell, by omega, hrc.ptrB_le, hpw, hfit27, hfit_cap, hs_aux0,
    hfit_h.of_le (by omega),
    (sMaxKick_lt_two_pow_bCharWhp hth).trans (Nat.pow_lt_pow_right Nat.one_lt_two hb_lt)⟩

private theorem Aux27Geom.packed_safe {c w n_max base idx : ℕ}
    (g : Aux27Geom c w n_max base) (hidx : idx < aux27Cap c n_max) :
    ∃ N, w = w ∧ 0 < w ∧ ptrBits n_max ≤ w ∧ idx < N ∧
      Fits w (base + (offAuxRegion c w n_max 0 + 27 * auxRegionWords w n_max) +
        packedWords N (ptrBits n_max) w) :=
  ⟨aux27Cap c n_max, rfl, g.w_pos, g.ptrB_le, hidx, g.fit27⟩

/-- Shared postcondition frame for transitions writing only `AuxRegion 27` packed cells at indices
strictly below `lo`: preserves `Memory.WellFormed`, `frontier`, every word outside
`Aux27Footprint` (including above `s₀.frontier`), and every `AuxRegion 27` packed cell at index
`≥ lo`. -/
structure Aux27Frame (c w n_max base lo : ℕ) (s₀ t : Memory.State) : Prop where
  /-- Final memory state remains word-bounded. -/
  wf : Memory.WellFormed w t
  /-- Allocation frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Every word outside `Aux27Footprint` is unchanged (including above `s₀.frontier`). -/
  outside : ∀ a ∉ Aux27Footprint (mkSlotRouterCtx c w n_max base), t.mem a = s₀.mem a
  /-- Every `AuxRegion 27` packed cell at index `≥ lo` is unchanged. -/
  cells_ge : ∀ j, lo ≤ j →
    readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w t.mem j =
      readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w s₀.mem j

private theorem Aux27Frame.write_ft {c w n_max base lo idx val : ℕ} {s₀ t : Memory.State}
    (hf : Aux27Frame c w n_max base lo s₀ t) (g : Aux27Geom c w n_max base)
    (ha27 : base + offAuxRegion c w n_max 27 +
      packedWords (aux27Cap c n_max) (ptrBits n_max) w ≤ s₀.frontier)
    (hidx : idx < lo) (hlo : lo ≤ aux27Cap c n_max) :
    Memory.FramedTriple w t
      (writePackedGenProg ((((base, offAuxRegion c w n_max 27), (ptrBits n_max, w)), idx), val))
      4 (Aux27Footprint (mkSlotRouterCtx c w n_max base))
      fun _ t' =>
        t'.mem = writePacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w t.mem idx val ∧
        Aux27Frame c w n_max base lo s₀ t' := by
  have hcap : idx < aux27Cap c n_max := hidx.trans_le hlo
  have hsub : Set.Ico (base + offAuxRegion c w n_max 27)
      (base + offAuxRegion c w n_max 27 + packedWords (aux27Cap c n_max) (ptrBits n_max) w) ⊆
      Aux27Footprint (mkSlotRouterCtx c w n_max base) := fun _ ⟨h1, h2⟩ => by
    simp only [Aux27Footprint, Set.mem_Ico, mkSlotRouterCtx, SlotRouterCtx.offReg, offReg_eq]
    have := g.pw_le
    omega
  refine (framedTriple_writePackedGen g.w_pos g.ptrB_le hcap hf.wf
    (ha27.trans_eq hf.frontier_eq.symm) hsub).mono le_rfl ?_
  rintro _ _ ⟨_, rfl⟩
  exact ⟨rfl, wellFormed_writePacked g.ptrB_le hf.wf, hf.frontier_eq,
    fun a ha => (writePacked_outside g.w_pos t.mem hcap val fun hin => ha (hsub hin)).trans
      (hf.outside a ha),
    fun j hj => (readPacked_writePacked_of_ne g.w_pos t.mem (by omega) val).trans
      (hf.cells_ge j hj)⟩

/-! ### 2. Word-RAM programs and `Realizes .exact` compilation -/

private def clearAux27Body : SlotRouterCtx × ℕ → Memory.Prog Unit
  | (rc, i) => do
    let off27 ← pure (rc.offAux0 + 27 * rc.regWords)
    writePackedGenProg ((((rc.base, off27), (rc.ptrB, rc.w)), i), 0)

private theorem realizes_clearAux27Body :
    Realizes .exact clearAux27Body WordEncoding.encode WordEncoding.encode
      (fun w (rc, i) _ => SlotRouterEnv w rc ∧
        ∃ N, i < N ∧ Fits w (rc.base + rc.offReg 27 + packedWords N rc.ptrB w))
      (fun _ _ => 0) := by
  unfold clearAux27Body
  realize [realizes_writePackedGen]
  all_goals
    rcases d with ⟨rc, i⟩
    obtain ⟨hrc, N, hi, hfit⟩ := h
    have haux : rc.base + rc.offAux0 + 32 * rc.regWords < 2 ^ w := hrc.auxEnd_fits
    have h64 : 64 ≤ rc.offAux0 := hrc.offAux0_ge
    dsimp only
    unfold Fits
  all_goals first
    | exact ⟨N, hrc.w_eq.symm, hrc.w_pos, hrc.ptrB_le, hi, hfit⟩
    | omega

private def probeSaltBody : ((SaltBuildInput × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((d, salt), j), collided) => do
    let rc := d.pcx.rc
    let e6p2 ← pure (6 * rc.ell + 2)
    let pCells ← pure (1 <<< e6p2)
    let scrIdx ← pure (pCells + j)
    let off27 ← pure (rc.offAux0 + 27 * rc.regWords)
    let slotJ ← readPackedGenProg (((rc.base, off27), (rc.ptrB, rc.w)), scrIdx)
    if slotJ < rc.nMax then
      let opt ← decodeOccupiedSlotGenProg ⟨d.pcx, d.qenv, slotJ⟩
      match opt with
      | none => pure 1
      | some p =>
        let raw ← evalSaltedAtProg ⟨d.qenv, d.dims.sIdx, salt, p.1⟩
        let maskT ← pure (d.dims.tCells - 1)
        let h ← pure (raw &&& maskT)
        let cur ← readPackedGenProg (((rc.base, off27), (rc.ptrB, rc.w)), h)
        if cur = 0 then
          let val1 ← pure (1 + slotJ)
          writePackedGenProg ((((rc.base, off27), (rc.ptrB, rc.w)), h), val1)
          pure collided
        else pure 1
    else pure 1

private theorem realizes_probeSaltBody :
    Realizes .exact probeSaltBody WordEncoding.encode WordEncoding.encode
      (fun w (((d, _salt), j), _coll) s =>
        SaltBuildEnv w d ∧ SlotPayloadPre w d.pcx s ∧ j < d.dims.m)
      (fun _ _ => 0) := by
  unfold probeSaltBody
  realize [realizes_readPackedGen, realizes_decodeOccupiedSlotGen,
    realizesBounded_evalSaltedAt.toRealizes, realizes_writePackedGen]
  all_goals
    rcases d with ⟨⟨⟨⟨pcx_d, qenv_d, dims_d⟩, salt⟩, j⟩, coll⟩
    obtain ⟨henv, hpay, hj⟩ := h
    have hse := henv.saltedEvalEnv
    obtain ⟨c, U, V, k, n_max, base, hth, hn, hnU, hU, hV, hfit, hpcx, hqenv, _, hmCap, _, htc,
      _, _⟩ := henv
    dsimp only at *
    subst hpcx
    have g := aux27Geom_of hth hn hU hV hfit
    have htc_eq : dims_d.tCells = 2 ^ bktTableExp dims_d.m := htc
    have htc_le : 2 ^ bktTableExp dims_d.m ≤ z2PageCells n_max :=
      (bktTableCells_le_z2PageCells hth hmCap).2
    have htc_pos : 1 ≤ dims_d.tCells := htc_eq.symm ▸ Nat.two_pow_pos _
    have hand (r : ℕ) : r &&& (dims_d.tCells - 1) < aux27Cap c n_max := by
      rw [htc_eq]
      exact (Nat.and_two_pow_sub_one_lt r _).trans_le (le_aux27Cap htc_le)
    have hsh : 1 <<< (6 * Dynamic.logLogFactor n_max + 2) = z2PageCells n_max :=
      Nat.one_shiftLeft _
    have ⟨_, hell, he6, _, _, hfit27, hcap, _, _, _⟩ := g
    have hw_pow : w < 2 ^ w := Nat.lt_two_pow_self
    unfold Fits at hfit27 hcap
    dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx, aux27Cap] at *
    try unfold Fits
  all_goals first
    | exact hse
    | omega
    | (rw [hsh] at *
       omega)
    | (exact g.packed_safe (lt_aux27Cap (by
         rw [hsh]
         omega)))
    | exact g.packed_safe (hand _)
    | (exact ⟨c, U, k, n_max, base,
         ⟨slotPayloadPre_mono le_rfl hpay,
           hth, hn, hnU, hU, g.fit_seeds, hqenv, rfl, rfl, rfl, rfl⟩⟩)

/-- Non-exposed irreducible single-salt probe pass over `AuxRegion 27`: decodes and hashes each of
the `d.dims.m` staged slots at `AuxRegion 27[z2PageCells .. z2PageCells + d.dims.m)` under
`(d.dims.sIdx, salt)`, storing `1 + slot` in each empty target cell and returning `0` iff no
collision (or invalid/empty slot) occurred. -/
def probeSaltItemsProg : SaltBuildInput × ℕ → Memory.Prog ℕ
  | (d, salt) => forRangeFoldProg probeSaltBody (d, salt) d.dims.m 0

/-- Uniform parameter-free `Realizes .exact` (`¬ReadsWidth`, zero auxiliary local work) certificate
for `probeSaltItemsProg` under `SaltBuildEnv` and `SlotPayloadPre`. -/
theorem realizes_probeSaltItems :
    Realizes .exact probeSaltItemsProg WordEncoding.encode WordEncoding.encode
      (fun w x s => SaltBuildEnv w x.1 ∧ SlotPayloadPre w x.1.pcx s)
      (fun _ _ => 0) := by
  have hpr := realizes_forRangeFoldProg realizes_probeSaltBody fun ⟨⟨⟨_, _⟩, _⟩, _⟩ _ => by
    simp only [probeSaltBody, pure_bind]
    rw [memoryCost_bind', memoryCost_readPackedGen]
    omega
  unfold probeSaltItemsProg
  realize [hpr]
  exact forRangeFoldSafe_of_inv (fun _ _ t => SlotPayloadPre w d.1.pcx t) h.2 fun _ hk _ _ hp =>
    ⟨⟨h.1, hp, hk⟩, slotPayloadPre_mono (Memory.frontier_le_clientState (w := 0) _ _) hp⟩

private def saltTrialStepProg (x : SaltBuildInput × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let _ ← Memory.read x.1.pcx.rc.base
  let d := x.1
  let st := x.2
  if st.2 < d.dims.sMax then
    forRangeProg clearAux27Body d.pcx.rc d.dims.tCells
    let collided ← probeSaltItemsProg (d, st.2)
    if collided = 0 then pure (0, st.2) else pure (1, st.2 + 1)
  else pure (0, d.dims.sMax)

private theorem realizes_saltTrialStep :
    Realizes .exact saltTrialStepProg WordEncoding.encode WordEncoding.encode
      (fun w x s => SaltBuildEnv w x.1 ∧ SlotPayloadPre w x.1.pcx s)
      (fun _ _ => 0) := by
  have hclr := realizes_forRangeProg_stateless
    (pre := fun w (rc, n) _ => SlotRouterEnv w rc ∧
      ∃ N, n ≤ N ∧ Fits w (rc.base + rc.offReg 27 + packedWords N rc.ptrB w))
    realizes_clearAux27Body
    (fun ⟨_, _⟩ _ => by
      simp only [clearAux27Body, pure_bind, memoryCost_writePackedGen]
      omega)
    fun _ _ _ _ _ ⟨hrc, N, hn, hfit⟩ _ hk _ => ⟨hrc, N, hk.trans_le hn, hfit⟩
  unfold saltTrialStepProg
  realize [hclr, realizes_probeSaltItems]
  all_goals
    rcases d with ⟨inp, cont, salt⟩
    have henv := h.1
    obtain ⟨⟨c, U, V, k, n_max, base, hth, hn, _, hU, hV, hfit, hpcx, _, _, hmCap, _, htc,
      _, hsm⟩, hpay⟩ := h
    have g := aux27Geom_of hth hn hU hV hfit
    have htc_le := (bktTableCells_le_z2PageCells hth hmCap).2
    have hsMax := g.sMax_lt_w
    have := Nat.one_lt_two_pow g.w_pos.ne'
    dsimp only at *
    try unfold Fits
  all_goals first
    | exact hpay.env.rcEnv
    | exact henv
    | omega
    | (refine ⟨aux27Cap c n_max, le_aux27Cap (htc.trans_le htc_le), ?_⟩
       rw [hpcx]
       exact g.fit27)
    | exact slotPayloadPre_mono (Memory.frontier_le_clientState (w := 0) s _) hpay

/-- Non-exposed irreducible early-exit salted intra-bucket mini-table builder over `AuxRegion 27`.
Tests salts `0, 1, …` below `d.dims.sMax` until a collision-free placement of the `d.dims.m`
staged slots is found, returning that salt (or `d.dims.sMax` if every trial collides). -/
def buildSaltedTableGenProg (d : SaltBuildInput) : Memory.Prog ℕ := do
  let res ← boundedWhile (fun _ (st : ℕ × ℕ) => st.1 ≠ 0)
    saltTrialStepProg d (d.dims.sMax + 1) (1, 0)
  pure res.2

/-- Uniform parameter-free `Realizes .exact` (`¬ReadsWidth`, zero auxiliary local work) certificate
for `buildSaltedTableGenProg` under `SaltBuildEnv` and the frontier-bounded `SlotPayloadPre`. -/
theorem realizes_buildSaltedTableGen :
    Realizes .exact buildSaltedTableGenProg saltBuildInputWords (WordEncoding.encode (α := ℕ))
      (fun w d s => SaltBuildEnv w d ∧ SlotPayloadPre w d.pcx s)
      (fun _ _ => 0) := by
  have hstep (d : SaltBuildInput) (st : ℕ × ℕ) (s : Memory.State) :
      ((Memory.spec 0).clientResult s (saltTrialStepProg (d, st))).1 = 0 ∨
        (st.2 < d.dims.sMax ∧
          (Memory.spec 0).clientResult s (saltTrialStepProg (d, st)) = (1, st.2 + 1)) := by
    simp only [saltTrialStepProg, StateTransitionSpec.clientResult_bind, clientState_read]
    split_ifs with hs
    · simp only [StateTransitionSpec.clientResult_bind]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨hs, rfl⟩
    · exact Or.inl rfl
  unfold buildSaltedTableGenProg
  realize [realizes_saltTrialStep]
  all_goals first
    | exact Nat.one_lt_two_pow h.2.env.rcEnv.w_pos.ne'
    | (intro hv
       refine whileSafe_of_measure (fun _ (st : ℕ × ℕ) => st.1 ≠ 0) saltTrialStepProg _ w d
         (fun (st : ℕ × ℕ) t => SlotPayloadPre w d.pcx t ∧ (st.1 ≠ 0 → st.2 ≤ d.dims.sMax))
         (fun (st : ℕ × ℕ) _ => if st.1 = 0 then 0 else d.dims.sMax + 1 - st.2)
         (fun st _ ⟨_, hle⟩ hr0 hg => by
           simp only [hg, ↓reduceIte] at hr0
           have := hle hg
           omega)
         (fun st t ⟨hp, hle⟩ hg _ => ?_) ⟨h.2, fun _ => Nat.zero_le _⟩
         (by simp only [one_ne_zero, ↓reduceIte, Nat.sub_zero, le_refl]) hv
       have hst := hle hg
       have hp' := slotPayloadPre_mono
         (Memory.frontier_le_clientState (w := 0) t (saltTrialStepProg (d, st))) hp
       rcases hstep d st t with h0 | ⟨hlt, h1⟩
       · refine ⟨⟨h.1, hp⟩, ⟨hp', fun hne => absurd h0 hne⟩, ?_⟩
         simp only [hg, h0, ↓reduceIte]
         omega
       · refine ⟨⟨h.1, hp⟩, ⟨hp', fun _ => ?_⟩, ?_⟩
         · simp only [h1]
           omega
         · simp only [hg, h1, one_ne_zero, ↓reduceIte]
           omega)

/-! ### 3. `Memory.FramedTriple` specifications -/

/-- Named `Memory.FramedTriple` precondition shared by `probeSaltItemsProg_framedTriple` and
`buildSaltedTableGenProg_framedTriple`: valid large-regime parameters, a well-formed arena covering
`totalSpace (largeParams ...)`, active 32-seed, Four-Russians, level-table, and `coVBA`/`offVBA`
invariants, and `m ≤ z2CapKick c n_max` staged occupied physical slots in
`AuxRegion 27[z2PageCells n_max .. z2PageCells n_max + m)` holding distinct encoded keys `keys`. -/
structure SaltBuildPre (c U V w k n_max base m : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max)))
    (offArr : ℕ → MiniArray ℕ (baseSubChunk n_max))
    (slots : Fin m → ℕ) (keys : Fin m → Fin U) (s : Memory.State) : Prop where
  /-- Capacity lies in the large quotiented regime. -/
  hth : kickThreshold c ≤ n_max
  /-- Capacity fits strictly in a `w`-bit word. -/
  hn : n_max < 2 ^ w
  /-- Capacity does not exceed the key universe. -/
  hnU : n_max ≤ U
  /-- Key universe fits in `w`-bit keys. -/
  hU : U ≤ 2 ^ w
  /-- Value universe fits in `w`-bit values. -/
  hV : V ≤ 2 ^ w
  /-- Full `largeParams` arena lies below `s.frontier`. -/
  hfr_tot : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier
  /-- Initial memory state is word-bounded. -/
  hwf : Memory.WellFormed w s
  /-- Active 32-seed prefix is represented at `base`. -/
  hseeds : SeedPrefixRep base c U w n_max 32 θ s.mem
  /-- Four-Russians lookup tables are represented in `AuxRegions 0, 2, 3`. -/
  hfr_rep : FRTablesRep (mkFRTablesParams c w n_max base) s.mem
  /-- Kick-tree level tables for parameter `k` are represented in `AuxRegion 1`. -/
  hlvl_rep : LevelTabsRep (mkSlotPayloadCtx c U V w k n_max base).ltp k s.mem
  /-- Co-depth `VarBitArray` represents `coArr`. -/
  hco_rep : VarBitArrayRep (mkSlotPayloadCtx c U V w k n_max base).coVBA coArr s.mem
  /-- In-bin offset `VarBitArray` represents `offArr`. -/
  hoff_rep : VarBitArrayRep (mkSlotPayloadCtx c U V w k n_max base).offVBA offArr s.mem
  /-- Bucket cardinality fits within the Zone-2 bucket cap. -/
  hmCap : m ≤ z2CapKick c n_max
  /-- Staged keys are pairwise distinct. -/
  hkeys_inj : Function.Injective keys
  /-- Each staged slot index sits at `AuxRegion 27[z2PageCells n_max + j]` and stores
  `encodeKey c U n_max θ (keys j)` with some value. -/
  hscr : ∀ j : Fin m,
    readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w s.mem
      (z2PageCells n_max + j.val) = slots j ∧
    ∃ val, slotRecordAt (mkSlotPayloadCtx c U V w k n_max base) k s.mem coArr offArr (slots j) =
      some (encodeKey c U n_max θ (keys j), val)

/-- Named postcondition for `probeSaltItemsProg_framedTriple`: preserves `Aux27Frame` relative to
`s₀`, returns `0` iff `salt` is collision-free on `Finset.univ.image keys`, and populates
`AuxRegion 27[0 .. bktTableCells m)` with `1 + slots j` at each key's masked hash (`0` elsewhere)
whenever `coll = 0`. -/
structure SaltProbePost (c U w n_max base m : ℕ) (idx : Fin 32) (θ : KickSeedPrefix c U n_max 32)
    (slots : Fin m → ℕ) (keys : Fin m → Fin U) (salt : ℕ) (s₀ : Memory.State) (coll : ℕ)
    (t : Memory.State) : Prop extends Aux27Frame c w n_max base (bktTableCells m) s₀ t where
  /-- Return flag vanishes iff `salt` avoids all distinct-key collisions on the staged keys. -/
  coll_iff : coll = 0 ↔ kickSaltCollisionFree c U n_max idx θ (Finset.univ.image keys) salt
  /-- When no collision occurred, every unhit mini-table cell holds `0`. -/
  cell_zero : coll = 0 → ∀ h < bktTableCells m,
    (∀ j : Fin m, evalSingleSeed c U n_max idx θ salt (keys j).val (bktTableExp m) ≠ h) →
    readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w t.mem h = 0
  /-- When no collision occurred, each staged key's cell holds `1 + slots j`. -/
  cell_hit : coll = 0 → ∀ j : Fin m,
    readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w t.mem
      (evalSingleSeed c U n_max idx θ salt (keys j).val (bktTableExp m)) = 1 + slots j

/-- Named postcondition for `buildSaltedTableGenProg_framedTriple`: preserves `Aux27Frame` relative
to `s₀` (including the staged input slots at `z2PageCells n_max + j`), returns
`kickMinValidSalt c U n_max idx θ (Finset.univ.image keys)`, and populates
`AuxRegion 27[0 .. bktTableCells m)` with `1 + slots j` at each key's masked hash (`0` elsewhere)
whenever `res < sMaxKick c n_max`. -/
structure SaltBuildPost (c U w n_max base m : ℕ) (idx : Fin 32) (θ : KickSeedPrefix c U n_max 32)
    (slots : Fin m → ℕ) (keys : Fin m → Fin U) (s₀ : Memory.State) (res : ℕ)
    (t : Memory.State) : Prop extends Aux27Frame c w n_max base (bktTableCells m) s₀ t where
  /-- Returned salt equals `kickMinValidSalt` on the staged key set. -/
  res_eq : res = kickMinValidSalt c U n_max idx θ (Finset.univ.image keys)
  /-- When a valid salt was found, every unhit mini-table cell holds `0`. -/
  cell_zero : res < sMaxKick c n_max → ∀ h < bktTableCells m,
    (∀ j : Fin m, evalSingleSeed c U n_max idx θ res (keys j).val (bktTableExp m) ≠ h) →
    readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w t.mem h = 0
  /-- When a valid salt was found, each staged key's cell holds `1 + slots j`. -/
  cell_hit : res < sMaxKick c n_max → ∀ j : Fin m,
    readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w t.mem
      (evalSingleSeed c U n_max idx θ res (keys j).val (bktTableExp m)) = 1 + slots j

private theorem SaltBuildPre.geom_and_bounds {c U V w k n_max base m : ℕ}
    {θ : KickSeedPrefix c U n_max 32}
    {coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max))}
    {offArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    {slots : Fin m → ℕ} {keys : Fin m → Fin U} {s₀ : Memory.State}
    (hpre : SaltBuildPre c U V w k n_max base m θ coArr offArr slots keys s₀) :
    Fits w (base + totalSpace (largeParams c U V w k n_max)) ∧
      Aux27Geom c w n_max base ∧
      SlotPayloadPre w (mkSlotPayloadCtx c U V w k n_max base) s₀ ∧
      base + offAuxRegion c w n_max 27 +
        packedWords (aux27Cap c n_max) (ptrBits n_max) w ≤ s₀.frontier ∧
      base + headerWords + 32 * seedSpace c w n_max ≤ s₀.frontier ∧
      bktTableCells m ≤ z2PageCells n_max := by
  have hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)) :=
    hpre.hwf.frontier_fits.of_le hpre.hfr_tot
  have g := aux27Geom_of hpre.hth hpre.hn hpre.hU hpre.hV hfit
  have hpay := slotPayloadPre_mkSlotPayloadCtx hpre.hth hpre.hn hpre.hU hpre.hV hfit hpre.hfr_tot
  have haAux : base + offAuxRegion c w n_max 0 + 32 * auxRegionWords w n_max ≤ s₀.frontier :=
    hpay.haAux
  have h27 := offReg_succ_le (c := c) (r := 27) (by decide) g.pw_le
  have hs := g.seeds_le_aux0
  rw [Nat.add_assoc, offReg_eq] at haAux
  exact ⟨hfit, g, hpay, by omega,
    by
      have := offAuxRegion_mono (c := c) (w := w) (n_max := n_max) (by decide : 0 ≤ 32)
      omega,
    (bktTableCells_le_z2PageCells hpre.hth hpre.hmCap).2⟩

private theorem clearAux27_framedTriple {c w n_max base n : ℕ} {s₀ s : Memory.State}
    (g : Aux27Geom c w n_max base)
    (ha27 : base + offAuxRegion c w n_max 27 +
      packedWords (aux27Cap c n_max) (ptrBits n_max) w ≤ s₀.frontier)
    (hn_cap : n ≤ aux27Cap c n_max) (hf : Aux27Frame c w n_max base n s₀ s) :
    Memory.FramedTriple w s (forRangeProg clearAux27Body (mkSlotRouterCtx c w n_max base) n)
      (4 * n) (Aux27Footprint (mkSlotRouterCtx c w n_max base))
      fun () t => Aux27Frame c w n_max base n s₀ t ∧ ∀ j < n, aux27At c w n_max base t.mem j = 0 :=
  forRangeProg_framed_triple
    (fun i t => Aux27Frame c w n_max base n s₀ t ∧ ∀ j < i, aux27At c w n_max base t.mem j = 0)
    ⟨hf, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    (fun i hi t ⟨hft, hz⟩ _ => by
      simp only [clearAux27Body, pure_bind, mkSlotRouterCtx, offReg_eq]
      refine (hft.write_ft g ha27 hi hn_cap).mono le_rfl fun _ t' ⟨hm, hft'⟩ =>
        ⟨hft', fun j hj => ?_⟩
      dsimp only [aux27At]
      rw [hm]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · exact readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _)
      · exact (readPacked_writePacked_of_ne g.w_pos t.mem hlt.ne 0).trans (hz j hlt))
    fun _ h _ => h

private structure ProbeInv (c U w n_max base m : ℕ) (idx : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) (slots : Fin m → ℕ) (keys : Fin m → Fin U)
    (salt : ℕ) (s₀ : Memory.State) (i coll : ℕ) (t : Memory.State) : Prop where
  frame : Aux27Frame c w n_max base (bktTableCells m) s₀ t
  coll_iff : coll = 0 ↔ ∀ a b : Fin m, a.val < i → b.val < i → a ≠ b →
    saltHashAt c U n_max idx θ m salt (keys a) ≠ saltHashAt c U n_max idx θ m salt (keys b)
  cell_zero : ∀ h < bktTableCells m,
    (∀ a : Fin m, a.val < i → saltHashAt c U n_max idx θ m salt (keys a) ≠ h) →
    aux27At c w n_max base t.mem h = 0
  cell_hit : coll = 0 → ∀ a : Fin m, a.val < i →
    aux27At c w n_max base t.mem (saltHashAt c U n_max idx θ m salt (keys a)) = 1 + slots a

private theorem ProbeInv.step_write {c U w n_max base m salt i coll : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {slots : Fin m → ℕ} {keys : Fin m → Fin U}
    {s₀ t t' : Memory.State} (hw : 0 < w) (hi : i < m) (hslot : slots ⟨i, hi⟩ < n_max)
    (hinv : ProbeInv c U w n_max base m idx θ slots keys salt s₀ i coll t)
    (hcur : aux27At c w n_max base t.mem
      (saltHashAt c U n_max idx θ m salt (keys ⟨i, hi⟩)) = 0)
    (hm : t'.mem = writePacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w t.mem
      (saltHashAt c U n_max idx θ m salt (keys ⟨i, hi⟩)) (1 + slots ⟨i, hi⟩))
    (hf' : Aux27Frame c w n_max base (bktTableCells m) s₀ t') :
    ProbeInv c U w n_max base m idx θ slots keys salt s₀ (i + 1) coll t' := by
  have hfresh (hc0 : coll = 0) (a : Fin m) (ha : a.val < i)
      (heq : saltHashAt c U n_max idx θ m salt (keys a) =
        saltHashAt c U n_max idx θ m salt (keys ⟨i, hi⟩)) : False :=
    Nat.succ_ne_zero (slots a) ((Nat.add_comm _ 1).trans ((hinv.cell_hit hc0 a ha).symm.trans
      ((congrArg (aux27At c w n_max base t.mem) heq).trans hcur)))
  refine ⟨hf', ⟨fun hc0 a b ha hb hne => ?_,
    fun h => hinv.coll_iff.mpr fun a b ha hb => h a b (by omega) (by omega)⟩,
    fun h hh hno => ?_, fun hc0 a ha => ?_⟩
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ha) with ha' | ha' <;>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hb) with hb' | hb'
    · exact (hne (Fin.ext (ha'.trans hb'.symm))).elim
    · exact fun heq => hfresh hc0 b hb' ((Fin.ext ha' : a = ⟨i, hi⟩) ▸ heq.symm)
    · exact fun heq => hfresh hc0 a ha' ((Fin.ext hb' : b = ⟨i, hi⟩) ▸ heq)
    · exact hinv.coll_iff.mp hc0 a b ha' hb' hne
  · rw [aux27At, hm]
    exact (readPacked_writePacked_of_ne hw t.mem (hno ⟨i, hi⟩ (Nat.lt_succ_self i)).symm _).trans
      (hinv.cell_zero h hh fun a ha => hno a (by omega))
  · rw [aux27At, hm]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ha) with ha' | ha'
    · rw [show a = ⟨i, hi⟩ from Fin.ext ha']
      exact readPacked_writePacked_self _ _ _ _ _
        (lt_of_le_of_lt (by omega) (nMax_lt_two_pow_ptrBits n_max))
    · exact (readPacked_writePacked_of_ne hw t.mem (hfresh hc0 a ha') _).trans
        (hinv.cell_hit hc0 a ha')

private theorem probeSaltBody_framedTriple {c U V w k n_max base m salt i coll : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32}
    {coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max))}
    {offArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    {slots : Fin m → ℕ} {keys : Fin m → Fin U} {s₀ t : Memory.State}
    (hpre : SaltBuildPre c U V w k n_max base m θ coArr offArr slots keys s₀)
    (hsalt : salt < sMaxKick c n_max) (hi : i < m)
    (hinv : ProbeInv c U w n_max base m idx θ slots keys salt s₀ i coll t) :
    Memory.FramedTriple w t
      (probeSaltBody (((⟨mkSlotPayloadCtx c U V w k n_max base, mkQEnv c U w k n_max base,
        ⟨m, bktTableExp m, bktTableCells m, idx.val, sMaxKick c n_max⟩⟩, salt), i), coll))
      (29 * singleEvalCost c + 73) (Aux27Footprint (mkSlotRouterCtx c w n_max base))
      (ProbeInv c U w n_max base m idx θ slots keys salt s₀ (i + 1)) := by
  set pcx := mkSlotPayloadCtx c U V w k n_max base
  obtain ⟨hfit, g, hpay, ha27, hfr_s, hT_le⟩ := hpre.geom_and_bounds
  obtain ⟨hsd, hfr', hlv', hco', hof', _, hrec'⟩ := slotDecodeInvs_of_outside_aux27 (θ := θ)
    (coArr := coArr) (offArr := offArr) (spArr := offArr) hpre.hth hpre.hn hfit hinv.frame.outside
  obtain ⟨hscr_j, val, hrec_j⟩ := hpre.hscr ⟨i, hi⟩
  have hslot_lt : slots ⟨i, hi⟩ < n_max := by
    by_contra hge
    simp only [slotRecordAt, mkSlotPayloadCtx, mkSlotRouterCtx, hge, false_and, ↓reduceDIte,
      reduceCtorEq] at hrec_j
  have ⟨hfr_st, hmCap⟩ := And.intro (hfr_s.trans_eq hinv.frame.frontier_eq.symm) hpre.hmCap
  have hrd {x} (hx : x < aux27Cap c n_max) :=
    framedTriple_readPackedGen g.w_pos hx (ha27.trans_eq hinv.frame.frontier_eq.symm)
  have hd := (decodeOccupiedSlotGenProg_framedTriple (pcx := mkSlotPayloadCtx c U V w k n_max base)
    (slot := slots ⟨i, hi⟩) ⟨slotPayloadPre_mono hinv.frame.frontier_eq.ge hpay, hpre.hth, hpre.hn,
      hpre.hnU, hpre.hU, g.fit_seeds, rfl, rfl, rfl, rfl, rfl⟩ hfr_st (hsd hpre.hseeds)
    (hfr' hpre.hfr_rep) (hlv' hpre.hlvl_rep) (hco' hpre.hco_rep) (hof' hpre.hoff_rep)).mono le_rfl
    fun r t' ⟨ht', hr'⟩ => show r = some ((keys ⟨i, hi⟩).val, val) ∧ t' = t from
      ⟨by simpa only [(hrec' (slots ⟨i, hi⟩)).trans hrec_j, decodeKey_encodeKey] using hr', ht'⟩
  have heval := evalSaltedAtProg_framedTriple (idx := idx)
    (quotientWitness_of_seedPrefixRep (k := k) hpre.hth hpre.hn hpre.hnU hpre.hU g.fit_seeds
      (hsd hpre.hseeds)) (hsd hpre.hseeds) hfr_st
    (hsalt.trans (sMaxKick_lt_two_pow_bCharWhp hpre.hth))
    ((keys ⟨i, hi⟩).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U))
  have hj_lt : saltHashAt c U n_max idx θ m salt (keys ⟨i, hi⟩) < bktTableCells m :=
    Nat.and_two_pow_sub_one_lt _ _
  have hoff : pcx.rc.offAux0 + 27 * pcx.rc.regWords = offAuxRegion c w n_max 27 := offReg_eq ..
  have hsh : 1 <<< (6 * pcx.rc.ell + 2) = z2PageCells n_max := Nat.one_shiftLeft _
  simp only [probeSaltBody, pure_bind, hoff, hsh]
  rw [show 29 * singleEvalCost c + 73 =
    2 + (28 * singleEvalCost c + 64 + (singleEvalCost c + 1 + (2 + 4))) by omega]
  refine (hrd (lt_aux27Cap (x := z2PageCells n_max + i) (by omega))).call_eq (Set.empty_subset _) ?_
  simp only [(hinv.frame.cells_ge (z2PageCells n_max + i) (by omega)).trans hscr_j,
    show slots ⟨i, hi⟩ < pcx.rc.nMax from hslot_lt, ↓reduceIte]
  refine FramedTriple.call_eq hd (Set.empty_subset _)
    (FramedTriple.call_eq heval (Set.empty_subset _) ?_)
  simp only [show evalSingleSeed c U n_max idx θ salt (keys ⟨i, hi⟩).val
    (SuccinctWhp.bCharWhp n_max) &&& (bktTableCells m - 1) =
    saltHashAt c U n_max idx θ m salt (keys ⟨i, hi⟩) from evalSingleSeed_and_mask_self]
  refine FramedTriple.call_eq (hrd (hj_lt.trans_le (le_aux27Cap hT_le))) (Set.empty_subset _) ?_
  by_cases hc : readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w t.mem
      (saltHashAt c U n_max idx θ m salt (keys ⟨i, hi⟩)) = 0
  · simp only [hc, ↓reduceIte]
    exact FramedTriple.call (hinv.frame.write_ft (val := 1 + slots ⟨i, hi⟩) g ha27 hj_lt
      (le_aux27Cap hT_le)) subset_rfl (c₂ := 0)
      fun _ _ ⟨hm, hf'⟩ _ => .pure (hinv.step_write g.w_pos hi hslot_lt hc hm hf')
  · simp only [hc, ↓reduceIte]
    exact .pure ⟨hinv.frame, ⟨fun h => (one_ne_zero h).elim, fun hinj =>
      (hc (hinv.cell_zero _ hj_lt fun a ha => hinj a ⟨i, hi⟩ (by omega) (Nat.lt_succ_self i)
        fun heq => ha.ne (congrArg Fin.val heq))).elim⟩,
      fun h hh hno => hinv.cell_zero h hh fun a ha => hno a (by omega),
      fun h => (one_ne_zero h).elim⟩

/-- **`Memory.FramedTriple` specification of `probeSaltItemsProg`**: starting from a state `s`
framed by `Aux27Frame` relative to `s₀` (satisfying `SaltBuildPre`) with
`AuxRegion 27[0 .. bktTableCells m)` zeroed, probes all `m` staged slots under
`salt < sMaxKick c n_max` in at most `m * (29 * singleEvalCost c + 73)` memory charges and
establishes `SaltProbePost`. -/
theorem probeSaltItemsProg_framedTriple {c U V w k n_max base m salt : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32}
    {coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max))}
    {offArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    {slots : Fin m → ℕ} {keys : Fin m → Fin U} {s₀ s : Memory.State}
    (hpre : SaltBuildPre c U V w k n_max base m θ coArr offArr slots keys s₀)
    (hsalt : salt < sMaxKick c n_max)
    (hf : Aux27Frame c w n_max base (bktTableCells m) s₀ s)
    (hz : ∀ h < bktTableCells m,
      readPacked (base + offAuxRegion c w n_max 27) (ptrBits n_max) w s.mem h = 0) :
    Memory.FramedTriple w s
      (probeSaltItemsProg
        (⟨mkSlotPayloadCtx c U V w k n_max base, mkQEnv c U w k n_max base,
          ⟨m, bktTableExp m, bktTableCells m, idx.val, sMaxKick c n_max⟩⟩, salt))
      (m * (29 * singleEvalCost c + 73)) (Aux27Footprint (mkSlotRouterCtx c w n_max base))
      (SaltProbePost c U w n_max base m idx θ slots keys salt s₀) := by
  unfold probeSaltItemsProg
  rw [Nat.mul_comm m]
  refine forRangeFoldProg_framed_triple (ProbeInv c U w n_max base m idx θ slots keys salt s₀)
    ⟨hf, ⟨fun _ _ _ ha => (Nat.not_lt_zero _ ha).elim, fun _ => rfl⟩,
      fun h hh _ => hz h hh, fun _ _ ha => (Nat.not_lt_zero _ ha).elim⟩
    (fun i hi coll t hinv _ => probeSaltBody_framedTriple hpre hsalt hi hinv)
    fun coll t hinv _ => ⟨hinv.frame, ?_,
      fun _ h hh hno => hinv.cell_zero h hh fun a _ => hno a,
      fun hc0 j => hinv.cell_hit hc0 j j.isLt⟩
  have hcard :=
    (Finset.card_image_of_injective Finset.univ hpre.hkeys_inj).trans (Finset.card_fin m)
  have hval (u : Fin U) : (kickSaltHash c U n_max idx θ m (salt, u)).val =
      saltHashAt c U n_max idx θ m salt u := evalSingleSeed_and_mask_self
  rw [hinv.coll_iff, kickSaltCollisionFree, hcard, Probability.SaltCollisionFree]
  refine ⟨fun hinj u hu v hv huv heq => ?_, fun hcf a b _ _ hab heq =>
    hcf _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      (fun h => hab (hpre.hkeys_inj h)) (Fin.ext ((hval _).trans (heq.trans (hval _).symm)))⟩
  obtain ⟨⟨a, _, rfl⟩, ⟨b, _, rfl⟩⟩ := And.intro (Finset.mem_image.mp hu) (Finset.mem_image.mp hv)
  exact hinj a b a.isLt b.isLt (fun h => huv (congrArg keys h))
    ((hval _).symm.trans ((congrArg Fin.val heq).trans (hval _)))

attribute [irreducible] probeSaltItemsProg

private theorem saltTrialStep_framedTriple {c U V w k n_max base m : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32}
    {coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max))}
    {offArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    {slots : Fin m → ℕ} {keys : Fin m → Fin U} {s₀ s : Memory.State} {st : ℕ × ℕ}
    (hpre : SaltBuildPre c U V w k n_max base m θ coArr offArr slots keys s₀)
    (hle : st.2 ≤ kickMinValidSalt c U n_max idx θ (Finset.univ.image keys))
    (hleast : ∀ t < kickMinValidSalt c U n_max idx θ (Finset.univ.image keys),
      ¬kickSaltCollisionFree c U n_max idx θ (Finset.univ.image keys) t)
    (hf : Aux27Frame c w n_max base (bktTableCells m) s₀ s) :
    Memory.FramedTriple w s
      (saltTrialStepProg (⟨mkSlotPayloadCtx c U V w k n_max base, mkQEnv c U w k n_max base,
        ⟨m, bktTableExp m, bktTableCells m, idx.val, sMaxKick c n_max⟩⟩, st))
      (4 * bktTableCells m + m * (29 * singleEvalCost c + 73) + 1)
      (Aux27Footprint (mkSlotRouterCtx c w n_max base))
      fun st' t =>
        (st'.1 = 0 ∧ SaltBuildPost c U w n_max base m idx θ slots keys s₀ st'.2 t) ∨
        (st' = (1, st.2 + 1) ∧
          st.2 < kickMinValidSalt c U n_max idx θ (Finset.univ.image keys) ∧
          Aux27Frame c w n_max base (bktTableCells m) s₀ t) := by
  obtain ⟨_, g, _, ha27, hfr_s, hT_le⟩ := hpre.geom_and_bounds
  have hbase_lt : base < s.frontier := by
    have := hf.frontier_eq
    unfold headerWords at hfr_s
    omega
  unfold saltTrialStepProg
  dsimp only
  refine FramedTriple.read_bind hbase_lt ?_
  by_cases hsalt : st.2 < sMaxKick c n_max
  · rw [ite_eq_left hsalt, ← Nat.add_zero (m * (29 * singleEvalCost c + 73))]
    refine FramedTriple.call (clearAux27_framedTriple g ha27 (le_aux27Cap hT_le) hf) subset_rfl ?_
    rintro ⟨⟩ _ ⟨hf₁, hz₁⟩ _
    have hpr := probeSaltItemsProg_framedTriple (idx := idx) hpre hsalt hf₁ hz₁
    refine FramedTriple.call (c₁ := m * (29 * singleEvalCost c + 73)) (c₂ := 0)
      (Q₁ := SaltProbePost c U w n_max base m idx θ slots keys st.2 s₀) hpr subset_rfl ?_
    intro coll _ hp _
    by_cases hc0 : coll = 0
    · simp only [hc0, ↓reduceIte]
      exact .pure (Or.inl ⟨rfl, hp.toAux27Frame,
        le_antisymm hle (not_lt.mp fun hlt => hleast st.2 hlt (hp.coll_iff.mp hc0)),
        fun _ => hp.cell_zero hc0, fun _ => hp.cell_hit hc0⟩)
    · simp only [hc0, ↓reduceIte]
      refine .pure (Or.inr ⟨rfl, lt_of_le_of_ne hle fun heq => ?_, hp.toAux27Frame⟩)
      have hiff := hp.coll_iff
      rw [heq] at hsalt hiff
      exact hc0 (hiff.mpr (Probability.saltCollisionFree_minValidSalt _ _ hsalt))
  · rw [ite_eq_right hsalt]
    exact .pure (Or.inl ⟨rfl, hf,
      le_antisymm ((not_lt.mp hsalt).trans hle) (Probability.minValidSalt_le _ _ _),
      fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩)

/-- **Early-exit `Memory.FramedTriple` specification of `buildSaltedTableGenProg`**: under
`SaltBuildPre`, returns `minS := kickMinValidSalt c U n_max idx θ (Finset.univ.image keys)` in at
most `(minS + 1) * (4 * bktTableCells m + m * (29 * singleEvalCost c + 73) + 1)` memory charges,
modifying only `Aux27Footprint` and establishing `SaltBuildPost` (populating
`AuxRegion 27[0 .. bktTableCells m)` whenever `minS < sMaxKick c n_max`, and returning
`sMaxKick c n_max` when no valid salt exists). -/
theorem buildSaltedTableGenProg_framedTriple {c U V w k n_max base m : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32}
    {coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max))}
    {offArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    {slots : Fin m → ℕ} {keys : Fin m → Fin U} {s₀ : Memory.State}
    (hpre : SaltBuildPre c U V w k n_max base m θ coArr offArr slots keys s₀) :
    Memory.FramedTriple w s₀
      (buildSaltedTableGenProg
        ⟨mkSlotPayloadCtx c U V w k n_max base, mkQEnv c U w k n_max base,
          ⟨m, bktTableExp m, bktTableCells m, idx.val, sMaxKick c n_max⟩⟩)
      ((kickMinValidSalt c U n_max idx θ (Finset.univ.image keys) + 1) *
        (4 * bktTableCells m + m * (29 * singleEvalCost c + 73) + 1))
      (Aux27Footprint (mkSlotRouterCtx c w n_max base))
      (SaltBuildPost c U w n_max base m idx θ slots keys s₀) := by
  classical
  set minS := kickMinValidSalt c U n_max idx θ (Finset.univ.image keys)
  set B := 4 * bktTableCells m + m * (29 * singleEvalCost c + 73) + 1
  have hmin_le : minS ≤ sMaxKick c n_max := Probability.minValidSalt_le _ _ _
  have hleast : ∀ t < minS,
      ¬kickSaltCollisionFree c U n_max idx θ (Finset.univ.image keys) t := fun t ht hcf => by
    dsimp only [minS, kickMinValidSalt, Probability.minValidSalt] at ht
    split_ifs at ht with hex
    · exact Nat.find_min hex ht ⟨ht.trans (Nat.find_spec hex).1, hcf⟩
    · exact hex ⟨t, ht, hcf⟩
  let d : SaltBuildInput := ⟨mkSlotPayloadCtx c U V w k n_max base, mkQEnv c U w k n_max base,
    ⟨m, bktTableExp m, bktTableCells m, idx.val, sMaxKick c n_max⟩⟩
  let I (st : ℕ × ℕ) (t : Memory.State) : Prop :=
    if st.1 = 0 then SaltBuildPost c U w n_max base m idx θ slots keys s₀ st.2 t
    else st.2 ≤ minS ∧ Aux27Frame c w n_max base (bktTableCells m) s₀ t
  let rank (st : ℕ × ℕ) (_ : Memory.State) : ℕ := if st.1 = 0 then 0 else minS + 1 - st.2
  obtain ⟨_, hv, hstop, hI, hmod, hcost⟩ := boundedWhile_spec
    (fun _ (st : ℕ × ℕ) => st.1 ≠ 0) saltTrialStepProg (fun _ _ _ => True) w d B I rank
    (Aux27Footprint (mkSlotRouterCtx c w n_max base))
    (fun st _ hi hr0 hg => by
      simp only [I, rank, hg, ↓reduceIte] at hi hr0
      omega)
    (fun st t hi hg => by
      simp only [I, hg, ↓reduceIte] at hi
      obtain ⟨hv', hc', hm', hq⟩ := framedTriple_iff_realization.mp
        (saltTrialStep_framedTriple hpre hi.1 hleast hi.2)
      refine ⟨trivial, hv', hc', hm', ?_⟩
      rcases hq with ⟨h0, hpost⟩ | ⟨h1, hlt, hf'⟩
      · simp only [I, rank, d, h0, hg, ↓reduceIte]
        exact ⟨hpost, by omega⟩
      · change st.2 < minS at hlt
        simp only [I, rank, d, h1, hg, one_ne_zero, ↓reduceIte]
        exact ⟨⟨by omega, hf'⟩, by omega⟩)
    (sMaxKick c n_max + 1) (1, 0) s₀
    (by
      simp only [I, one_ne_zero, ↓reduceIte]
      exact ⟨Nat.zero_le _, hpre.hwf, rfl, fun _ _ => rfl, fun _ _ => rfl⟩)
    (by
      simp only [rank, one_ne_zero, ↓reduceIte]
      omega)
  simp only [I, not_not.mp hstop, ↓reduceIte] at hI
  simp only [rank, one_ne_zero, ↓reduceIte, Nat.sub_zero, Nat.mul_comm B] at hcost
  unfold buildSaltedTableGenProg
  exact FramedTriple.call
    (Q₁ := fun st t => SaltBuildPost c U w n_max base m idx θ slots keys s₀ st.2 t)
    (framedTriple_iff_realization.mpr ⟨hv, hcost, hmod, hI⟩)
    subset_rfl (c₂ := 0) fun _ _ h _ => .pure h

attribute [irreducible] buildSaltedTableGenProg

/-! ### 4. Closed source-level non-vacuity witness -/

/-- Closed source-level non-vacuity witness on the zero-seed `SaltBuildEnv.exists_init_witness`
arena with one occupied Zone-1 slot (`slot = 0`, `u = 0`): checks `SaltBuildEnv` and
`SlotPayloadPre` at `m = 2`, and `buildSaltedTableGenProg_framedTriple` at `m = 1` (`res = 0`,
cell `0` equal to `1`, cell `1` equal to `0`). Does not invoke native realization or a multi-key
(`m ≥ 2`) bucket. -/
private example :
    let n_max := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let pcx := mkSlotPayloadCtx 1 n_max n_max w 1 n_max 0
    let qenv := mkQEnv 1 n_max w 1 n_max 0
    let θ := extractSeedPrefix 0 1 n_max w n_max 32 (fun _ => 0)
    ∃ (s : Memory.State) (keys : Fin 1 → Fin n_max),
      let d₂ : SaltBuildInput :=
        ⟨pcx, qenv, ⟨2, bktTableExp 2, bktTableCells 2, 25, sMaxKick 1 n_max⟩⟩
      let d₁ : SaltBuildInput :=
        ⟨pcx, qenv, ⟨1, bktTableExp 1, bktTableCells 1, 25, sMaxKick 1 n_max⟩⟩
      SaltBuildEnv w d₂ ∧ SlotPayloadPre w d₂.pcx s ∧
      Memory.FramedTriple w s (buildSaltedTableGenProg d₁)
        ((kickMinValidSalt 1 n_max n_max 25 θ (Finset.univ.image keys) + 1) *
          (4 * bktTableCells 1 + 1 * (29 * singleEvalCost 1 + 73) + 1))
        (Aux27Footprint (mkSlotRouterCtx 1 w n_max 0))
        (fun res t => SaltBuildPost 1 n_max w n_max 0 1 25 θ (fun _ => 0) keys s res t ∧
          res = 0 ∧
          readPacked (0 + offAuxRegion 1 w n_max 27) (ptrBits n_max) w t.mem 0 = 1 ∧
          readPacked (0 + offAuxRegion 1 w n_max 27) (ptrBits n_max) w t.mem 1 = 0) := by
  intro n w cx qenv θ
  set p := largeParams 1 n n w 1 n
  have hp2 {e : ℕ} : 0 < 2 ^ e := Nat.two_pow_pos e
  have ⟨hw, hn0⟩ : 0 < w ∧ 0 < n := ⟨Nat.add_pos_right _ (by decide), hp2⟩
  have hn : n < 2 ^ w :=
    Nat.pow_lt_pow_right Nat.one_lt_two (show bMinKick 1 < 2 * bMinKick 1 + 100 by omega)
  have hcf : 0 < cubbiesPerFac n := (cubbiesPerFac_bounds (c := 1) le_rfl).bot_lt
  have hz1 : 0 < cx.rc.z1Slots := Nat.mul_pos (Nat.mul_pos hp2 hcf) hp2
  have h4_q : offAuxRegion 1 w n 4 ≤ offQuot p := offAuxRegion_mono (by decide : 4 ≤ 32)
  have ⟨hq, hv⟩ : offQuot p ≤ offVal p ∧ offVal p ≤ offOcc p := ⟨le_self_add, le_self_add⟩
  have h32 : offAuxRegion 1 w n 32 ≤ offOcc p := hq.trans hv
  have ho_t : offOcc p + packedWords (occLen p) 1 w ≤ totalSpace p := occ_end_le_totalSpace p
  let m₀ := writePacked (0 + offOcc p) 1 w (fun _ => 0) 0 1
  have h0 {a} (ha : a < offOcc p) : m₀ a = 0 := writePacked_outside hw _ hn0 1 (by omega)
  obtain ⟨t, hwf, hfr, hfr_r, hlvl, hco, hoff, _, hsd, hclr⟩ := SaltBuildEnv.exists_init_witness m₀
    (writePacked_lt_two_pow hw (fun _ => hp2) 0 1) fun _ ha => h0 (ha.trans_le h32)
  have hfr0 : 0 + totalSpace p ≤ t.frontier := ((Nat.zero_add _).trans hfr.symm).le
  have hfit : Fits w (0 + totalSpace p) := hwf.frontier_fits.of_le hfr0
  have hpay := slotPayloadPre_mkSlotPayloadCtx (c := 1) le_rfl hn hn.le hn.le hfit hfr0
  have hc {a} (h : offAuxRegion 1 w n 4 ≤ a ∧ a < totalSpace p) := hclr a h.2 (Or.inr h.1)
  have hrz {b N k' i} (hi : i < N) (hlo : offAuxRegion 1 w n 4 ≤ b)
      (hhi : b + packedWords N k' w ≤ offOcc p) : readPacked (0 + b) k' w t.mem i = 0 :=
    readPacked_eq_zero_of_zero_range hw hi fun _ _ _ => (hc (by omega)).trans (h0 (by omega))
  have hocc : readPacked (cx.rc.base + cx.arrs.offOcc) 1 cx.rc.w t.mem 0 = 1 := (readPacked_congr
    (base := 0 + offOcc p) (N := occLen p) (k := 1) hw (fun _ _ => hc (by omega))
    (Nat.mul_pos (by decide) hn0)).trans (readPacked_writePacked_self _ _ _ _ _ Nat.one_lt_two)
  have ⟨hq0, hv0⟩ : readPacked (cx.rc.base + cx.arrs.offQuot) cx.arrs.quotBits cx.rc.w t.mem 0 = 0 ∧
      readPacked (cx.rc.base + cx.arrs.offVal) cx.arrs.valBits cx.rc.w t.mem 0 = 0 :=
    ⟨hrz hn0 h4_q hv, hrz hn0 (h4_q.trans hq) le_rfl⟩
  have hbw0 : bWrapAt cx.rc t.mem 0 = 0 := hrz hn0 (offReg_eq 1 w n 4).ge
    ((Nat.add_le_add_right (offReg_eq 1 w n 4).le _).trans
      ((offReg_succ_le (r := 4) (by decide) hpay.env.rcEnv.reg_nMax_1).trans h32))
  have hsd0 : SeedPrefixRep 0 1 n w n 32 θ (fun _ => 0) := fun _ => seedRep_extractSeed hp2
  have hb (i) : (θ i).bot = 0 := funext fun j => funext fun y =>
    Fin.ext (((And.right (hsd0 i)).2 j y).symm.trans (readPacked_zero (mem := fun _ => 0) rfl rfl))
  have hm4 : 4 ≤ z2CapKick 1 n := (bktCapKick_le_z2CapKick le_rfl).trans' (Nat.le_add_left 4 _)
  have hsMax : 0 < sMaxKick 1 n := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
    ((by decide : 0 < 26224640).trans_le (log_ge_of_kickThreshold (c := 1) le_rfl))
  refine ⟨t, fun _ => ⟨0, hn0⟩, .mk 1 n n 1 n 0 le_rfl hn le_rfl hn.le hn.le hfit rfl rfl le_rfl
      (hm4.trans' (by decide)) rfl rfl (by decide) rfl, hpay, (buildSaltedTableGenProg_framedTriple
      (c := 1) (m := 1) (idx := 25) (θ := θ) (slots := fun _ => 0) (keys := fun _ => ⟨0, hn0⟩)
      ⟨le_rfl, hn, le_rfl, hn.le, hn.le, hfr0, hwf, hsd, hfr_r, hlvl, hco, hoff, by omega,
      fun _ _ _ => Subsingleton.elim _ _, fun j => ⟨hrz (N := aux27Cap 1 n) (lt_aux27Cap (by omega))
        (offAuxRegion_mono (by decide)) ((offReg_succ_le (r := 27) (by decide)
          (aux27Geom_of (c := 1) le_rfl hn hn.le hn.le hfit).pw_le).trans h32), 0, by
        change slotRecordAt cx 1 t.mem (fun _ => MiniArray.init 0) (fun _ => MiniArray.init 0) 0 = _
        unfold slotRecordAt encodeKey reconstructZ1SPref MiniArray.read MiniArray.init
        rw [dite_eq_left (show 0 < cx.rc.nMax ∧ 0 < cx.dims.coDepthG ∧ 0 < cx.dims.baseG ∧
          0 < cx.dims.cPerFac from ⟨hn0, hp2, hp2, hcf⟩)]
        simp only [hocc, one_ne_zero, ↓reduceIte, hz1, hq0, hv0, hbw0, Nat.zero_le, ↓reduceDIte,
          Nat.shiftRight_eq_div_pow, Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
          ite_self, Nat.zero_and, Nat.xor_zero, Equiv.refl_apply, evalFacSeed_eq_zero_of_bot (hb 0),
          evalSingleSeed_eq_zero_of_bot (hb 1), evalSingleSeed_eq_zero_of_bot (hb 2),
          intraNREquiv_eq_refl_of_bot (fun i _ _ => hb i)]⟩⟩).mono le_rfl fun _ _ hp => ?_⟩
  have hr0 := hp.res_eq.trans (Probability.minValidSalt_eq_of_first _ _ hsMax (fun _ hu _ hv h =>
    (Finset.mem_image.mp hu).elim fun _ ⟨_, h1⟩ => (Finset.mem_image.mp hv).elim fun _ ⟨_, h2⟩ =>
      (h (h1.symm.trans h2)).elim) fun _ h => (Nat.not_lt_zero _ h).elim)
  refine ⟨hp, hr0, ?_, hp.cell_zero (hr0.trans_lt hsMax) 1 (Nat.one_lt_two_pow (Nat.succ_ne_zero _))
    fun _ h => Nat.zero_ne_one ((evalSingleSeed_eq_zero_of_bot (hb 25) _ _ _).symm.trans h)⟩
  simpa only [evalSingleSeed_eq_zero_of_bot (hb 25)] using hp.cell_hit (hr0.trans_lt hsMax) 0

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
