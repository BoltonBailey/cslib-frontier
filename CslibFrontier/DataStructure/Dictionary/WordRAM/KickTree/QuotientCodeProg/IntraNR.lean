/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Env
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Intra-Cubby 7-Block Naor–Reingold Permutation Loop for `QuotientCodeProg`

This module compiles and verifies the 7-block (21-step) intra-cubby Naor–Reingold permutation
loop (`nrIntraLoopGenProg`) used in forward key quotienting (`encodeKeyGenProg`) and inverse key
reconstruction (`decodeKeyGenProg`), supporting Sections 5.1 and 5.3 of
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`) and [NaorReingold1999].

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.NrIntraLoopInput`, `encNrIntraLoopInput`,
  `NrIntraLoopPre`: 34-word input record, register encoding, and safety precondition for the
  intra-cubby Naor–Reingold loop.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.nrIntraLoopGenProg`: parameter-free
  `Memory.Prog ℕ` implementing both forward (`dir = 0`) and inverse (`dir ≠ 0`) 7-block
  intra-cubby permutations.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_nrIntraLoopGen`: uniform width-free
  (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for `nrIntraLoopGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.clientState_nrIntraLoopGenProg`,
  `clientResult_nrIntraLoopGenProg_lt`, `memoryCost_nrIntraLoop_mkQEnv`: read-only state
  preservation, output range bound (`< 2 ^ sixEll`), and exact memory charge
  (`n * singleEvalCost c`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.nrIntraLoop_framedTriple`: read-only
  `Memory.FramedTriple` refinement against `intraNREquiv` (forward) and `(intraNREquiv ...).symm`
  (inverse).

## Implementation notes

The 21-step loop is compiled once via `Realizes.iterate₀` over a private single-step program
`nrIntraStepGenProg`, keeping the per-step state (`NrIntraEnv`, `NrIntraState`), loop invariant
(`NrIntraLoopInv`), and per-block Feistel composition (`nrComposedPair`) private to this module.
Direction-indexed seed lookup (`nrIntraSeedIdx`) and block selection (`nrIntraBlocksForDir`)
factor out the shared forward/inverse indexing across both realization and framed-triple proofs.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Sections 5.1 and 5.3).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelPerm
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM

private structure NrInBounds (U w n_max pfx inHalf : ℕ) : Prop where
  halfShiftLt : inHalf <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) < 2 ^ Nat.log 2 n_max
  packedLt :
    pfx ||| (inHalf <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) < 2 ^ Nat.log 2 n_max

private theorem nrInBounds_of_geom {U w n_max pfx inHalf : ℕ} (g : KickGeom U w n_max)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))
    (hin : inHalf < 2 ^ (3 * Dynamic.logLogFactor n_max)) :
    NrInBounds U w n_max pfx inHalf := by
  have hadd := g.hadd_m
  have hell := g.hell1
  constructor
  all_goals
    unfold cubbyExp at *
    fits

private structure NrIntraEnv where
  qenv : QEnv
  pfx : ℕ
  dir : ℕ

private word_enc_structure encNrIntraEnv : NrIntraEnv where
  qenv : encQEnv,
  pfx : wordWords,
  dir : wordWords

private structure NrIntraState where
  j : ℕ
  lo : ℕ
  hi : ℕ

private word_enc_structure encNrIntraState : NrIntraState where
  j : wordWords,
  lo : wordWords,
  hi : wordWords

private instance : WordEncoding NrIntraState := ⟨3, encNrIntraState⟩

/-- Input record for the parameter-free intra-cubby 7-block Naor–Reingold loop (`34` words). -/
structure NrIntraLoopInput where
  /-- Runtime quotienting and double-tabulation environment (`30` words). -/
  qenv : QEnv
  /-- Packed facility/cubby prefix `fac ||| (cLocal <<< fBits)`. -/
  pfx : ℕ
  /-- Direction flag (`0` for forward `intraNREquiv`, nonzero for inverse). -/
  dir : ℕ
  /-- Initial `cubbyExp n_max`-bit intra-cubby slot coordinate. -/
  sIn : ℕ
  /-- Number of Feistel rounds to execute (`21` for 7 three-round blocks). -/
  nRounds : ℕ

/-- Faithful 34-word register encoding of `NrIntraLoopInput`:
* words `0..29`: `qenv` (`QEnv`, see `encQEnv`),
* word `30`: `pfx`,
* word `31`: `dir`,
* word `32`: `sIn`,
* word `33`: `nRounds`. -/
word_enc_structure encNrIntraLoopInput : NrIntraLoopInput where
  qenv : encQEnv,
  pfx : wordWords,
  dir : wordWords,
  sIn : wordWords,
  nRounds : wordWords

private abbrev nrIntraSeedIdx (dir j : ℕ) : ℕ :=
  if dir = 0 then 3 + j else 23 - j

private theorem nrIntraSeedIdx_lt {dir j : ℕ} (hj : j < 21) : nrIntraSeedIdx dir j < 32 := by
  by_cases hd : dir = 0 <;> simp only [nrIntraSeedIdx, hd, ↓reduceIte] <;> omega

private def nrIntraStepGenProg (d : NrIntraEnv × NrIntraState) : Memory.Prog NrIntraState := do
  let env := d.1
  let st := d.2
  let hp := env.qenv.hp
  let qp := env.qenv.qp
  let idx ←
    if env.dir = 0 then
      let c3 ← pure 3
      pure (c3 + st.j)
    else
      let c23 ← pure 23
      pure (c23 - st.j)
  let off ← pure (idx * qp.sStride)
  let sBase ← pure (qp.sBase0 + off)
  let c3 ← pure 3
  let rem ← pure (st.j % c3)
  let c1 ← pure 1
  let inHalf ← if rem = c1 then pure st.hi else pure st.lo
  let shHalf ← pure (inHalf <<< qp.shPfxHi)
  let uVal ← pure (env.pfx ||| shHalf)
  let c0 ← pure 0
  let raw ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase, c0), uVal))
  let mVal ← pure (raw &&& qp.maskHalf)
  let jNext ← pure (st.j + c1)
  if rem = c1 then
    let loNext ← pure (st.lo ^^^ mVal)
    pure ⟨jNext, loNext, st.hi⟩
  else
    let hiNext ← pure (st.hi ^^^ mVal)
    pure ⟨jNext, st.lo, hiNext⟩

private structure NrIntraStepPre (w : ℕ) (d : NrIntraEnv × NrIntraState)
    (s : Memory.State) : Prop where
  env : QuotientEnv w d.1.qenv s
  jLt : d.2.j < 21
  dirFit : Fits w d.1.dir
  pfxLt : d.1.pfx < 2 ^ d.1.qenv.qp.shPfxHi
  loLt : d.2.lo < 2 ^ d.1.qenv.qp.threeEll
  hiLt : d.2.hi < 2 ^ d.1.qenv.qp.threeEll

private theorem memoryCost_nrIntraStepGenProg (d : NrIntraEnv × NrIntraState) (s : Memory.State) :
    memoryCost (nrIntraStepGenProg d) s =
      1 + 2 * BitPackedDoubleTabulation.hpD d.1.qenv.hp *
        (BitPackedDoubleTabulation.hpCTab d.1.qenv.hp + 2) := by
  by_cases hdir : d.1.dir = 0 <;> by_cases hrem : d.2.j % 3 = 1 <;>
    simp only [nrIntraStepGenProg, hdir, hrem, ↓reduceIte, pure_bind, memoryCost_bind',
      memoryCost_pure, BitPackedDoubleTabulation.memoryCost_evalGenProg, Nat.add_zero]

private theorem clientState_nrIntraStepGenProg (d : NrIntraEnv × NrIntraState)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (nrIntraStepGenProg d) = s := by
  by_cases hdir : d.1.dir = 0 <;> by_cases hrem : d.2.j % 3 = 1 <;>
    simp only [nrIntraStepGenProg, hdir, hrem, ↓reduceIte, pure_bind,
      StateTransitionSpec.clientState_bind, BitPackedDoubleTabulation.clientState_evalGenProg,
      StateTransitionSpec.clientState_pure]

private theorem realizes_nrIntraStepGen :
    Realizes .exact nrIntraStepGenProg
      (appendWords encNrIntraEnv encNrIntraState) encNrIntraState
      NrIntraStepPre (fun _ _ => 0) := by
  unfold nrIntraStepGenProg
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes]
  all_goals
    obtain ⟨⟨_, _, _, _, _, hw⟩, hj, _, hpfx, hlo, hhi⟩ := h
    have g := hw.geom
    have hnr {half : ℕ} (hh : half < 2 ^ d.1.qenv.qp.threeEll) :=
      nrInBounds_of_geom g (hw.shPfxHi_eq ▸ hpfx) (hw.threeEll_eq ▸ hh)
    first
    | omega
    | exact fits_of_lt_pow64 hw (by omega)
    | exact (hw.seedSlot (by omega)).offFits
    | exact (hw.seedSlot (by omega)).baseFits
    | exact g.fits_of_lt_log (hw.shPfxHi_eq.symm ▸ (hnr (by assumption)).halfShiftLt)
    | exact hw.shPfxHi_eq.symm ▸ fits_of_lt_keyBits hw (hnr (by assumption)).packedLt g.hm_le_a
    | exact evalGenPre_of_witness hw (by omega) (by decide)
        (hw.shPfxHi_eq.symm ▸ le_maskM_of_lt_keyBits hw (hnr (by assumption)).packedLt g.hm_le_a)
    | exact (Nat.xor_lt_two_pow (by assumption)
        (hw.maskHalf_eq ▸ Nat.and_two_pow_sub_one_lt _ _)).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two (hw.threeEll_eq.symm ▸ g.threeEll_lt_w))

private def nrIntraLoopInnerGenProg (p : (NrIntraEnv × NrIntraState) × ℕ) :
    Memory.Prog NrIntraState :=
  iterate nrIntraStepGenProg p.1.1 p.2 p.1.2

private theorem realizes_nrIntraLoopInnerGen :
    Realizes .exact nrIntraLoopInnerGenProg
      (appendWords (appendWords encNrIntraEnv encNrIntraState) wordWords) encNrIntraState
      (fun w p s => iterationSafe nrIntraStepGenProg NrIntraStepPre w p.1.1 p.2 p.1.2 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ encNrIntraEnv encNrIntraState realizes_nrIntraStepGen
    fun _ _ => memoryCost_nrIntraStepGenProg _ _ ▸ Nat.le_add_right 1 _

/-- Parameter-free `Memory.Prog ℕ` executing `d.nRounds` steps of the intra-cubby Naor–Reingold
Feistel permutation in direction `d.dir` (`0` forward, nonzero inverse). -/
def nrIntraLoopGenProg (d : NrIntraLoopInput) : Memory.Prog ℕ := do
  let qp := d.qenv.qp
  let lo0 ← pure (d.sIn &&& qp.maskHalf)
  let hi0 ← pure (d.sIn >>> qp.threeEll)
  let c0 ← pure 0
  let res ← nrIntraLoopInnerGenProg ((⟨d.qenv, d.pfx, d.dir⟩, ⟨c0, lo0, hi0⟩), d.nRounds)
  let shHi ← pure (res.hi <<< qp.threeEll)
  pure (res.lo ||| shHi)

/-- Safety precondition for `nrIntraLoopGenProg`. -/
structure NrIntraLoopPre (w : ℕ) (d : NrIntraLoopInput) (s : Memory.State) : Prop where
  /-- Well-formed runtime quotienting environment in `s`. -/
  env : QuotientEnv w d.qenv s
  /-- Round count does not exceed the `21` steps of 7 three-round blocks. -/
  nLe : d.nRounds ≤ 21
  /-- Direction flag fits in a `w`-bit word. -/
  dirFit : Fits w d.dir
  /-- Packed facility/cubby prefix fits below `2 ^ shPfxHi`. -/
  pfxLt : d.pfx < 2 ^ d.qenv.qp.shPfxHi
  /-- Input slot index fits below `2 ^ sixEll`. -/
  sInLt : d.sIn < 2 ^ d.qenv.qp.sixEll

private abbrev nrIntraLoopEnv (d : NrIntraLoopInput) : NrIntraEnv :=
  ⟨d.qenv, d.pfx, d.dir⟩

private abbrev nrIntraInitState (d : NrIntraLoopInput) : NrIntraState :=
  ⟨0, d.sIn &&& d.qenv.qp.maskHalf, d.sIn >>> d.qenv.qp.threeEll⟩

private structure NrIntraLoopInv (d : NrIntraLoopInput) (s : Memory.State)
    (rem : ℕ) (st : NrIntraState) (t : Memory.State) : Prop where
  stepRemEq : st.j + rem = d.nRounds
  loLt : st.lo < 2 ^ d.qenv.qp.threeEll
  hiLt : st.hi < 2 ^ d.qenv.qp.threeEll
  stateEq : t = s

private theorem nrIntraLoop_stepInv {w : ℕ} {d : NrIntraLoopInput} {s : Memory.State}
    (hpre : NrIntraLoopPre w d s)
    (hmask : d.qenv.qp.maskHalf = 2 ^ d.qenv.qp.threeEll - 1)
    (rem : ℕ) (st : NrIntraState) (t : Memory.State)
    (hI : NrIntraLoopInv d s (rem + 1) st t) :
    NrIntraStepPre w (nrIntraLoopEnv d, st) t ∧
    NrIntraLoopInv d s rem
      ((Memory.spec 0).clientResult t (nrIntraStepGenProg (nrIntraLoopEnv d, st)))
      ((Memory.spec 0).clientState t (nrIntraStepGenProg (nrIntraLoopEnv d, st))) := by
  rcases hI with ⟨hsum, hlo, hhi, rfl⟩
  refine ⟨⟨hpre.env, Nat.lt_of_lt_of_le (show st.j < d.nRounds by omega) hpre.nLe,
    hpre.dirFit, hpre.pfxLt, hlo, hhi⟩, ?_⟩
  rw [clientState_nrIntraStepGenProg]
  by_cases hdir : d.dir = 0 <;> by_cases hrem : st.j % 3 = 1 <;>
    simp only [nrIntraStepGenProg, hdir, hrem, ↓reduceIte, pure_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure] <;>
    exact ⟨show st.j + 1 + rem = d.nRounds by omega,
      by first | exact hlo | exact hmask ▸ Nat.xor_lt_two_pow hlo (Nat.and_two_pow_sub_one_lt _ _),
      by first | exact hhi | exact hmask ▸ Nat.xor_lt_two_pow hhi (Nat.and_two_pow_sub_one_lt _ _),
      rfl⟩

private abbrev nrIntraLoopRes (d : NrIntraLoopInput) (s : Memory.State) : NrIntraState :=
  (Memory.spec 0).clientResult s
    (iterate nrIntraStepGenProg (nrIntraLoopEnv d) d.nRounds (nrIntraInitState d))

private structure NrIntraLoopBounds (w : ℕ) (d : NrIntraLoopInput) (s : Memory.State) : Prop where
  safe : iterationSafe nrIntraStepGenProg NrIntraStepPre w
    (nrIntraLoopEnv d) d.nRounds (nrIntraInitState d) s
  outLt : (nrIntraLoopRes d s).lo ||| ((nrIntraLoopRes d s).hi <<< d.qenv.qp.threeEll) <
    2 ^ d.qenv.qp.sixEll
  shHiFits : Fits w ((nrIntraLoopRes d s).hi <<< d.qenv.qp.threeEll)
  outFits : Fits w ((nrIntraLoopRes d s).lo ||| ((nrIntraLoopRes d s).hi <<< d.qenv.qp.threeEll))

private theorem nrIntraLoop_safe_and_bounds {w : ℕ} {d : NrIntraLoopInput} {s : Memory.State}
    (hpre : NrIntraLoopPre w d s) : NrIntraLoopBounds w d s := by
  obtain ⟨c, U, k, n_max, base, hw⟩ := hpre.env
  have h33 : d.qenv.qp.threeEll + d.qenv.qp.threeEll = d.qenv.qp.sixEll := by
    rw [hw.threeEll_eq, hw.sixEll_eq, cubbyExp]
    omega
  have h0 : NrIntraLoopInv d s d.nRounds (nrIntraInitState d) s :=
    ⟨Nat.zero_add _, by simpa only [hw.maskHalf_eq] using Nat.and_two_pow_sub_one_lt _ _,
      by simpa only [Nat.shiftRight_eq_div_pow] using
        Nat.div_lt_of_lt_mul (Nat.pow_add 2 _ _ ▸ h33 ▸ hpre.sInLt), rfl⟩
  have hst := nrIntraLoop_stepInv hpre hw.maskHalf_eq
  have hinv := iterate_invariant_of _ _ _ (fun _ _ _ hi => (hst _ _ _ hi).2) h0
  have hsh := shiftLeft_lt_two_pow_of_lt hinv.hiLt h33.le
  have hor := Nat.or_lt_two_pow (hinv.loLt.trans_le (Nat.pow_le_pow_right two_pos (by omega))) hsh
  have hpow := Nat.pow_lt_pow_right Nat.one_lt_two (hw.sixEll_eq ▸ hw.geom.sixEll_lt_w)
  exact ⟨iterationSafe_of_stepInv _ _ _ _ _ hst h0, hor, hsh.trans hpow, hor.trans hpow⟩

/-- Uniform width-free `Realizes .exact` certificate for `nrIntraLoopGenProg`. -/
theorem realizes_nrIntraLoopGen :
    Realizes .exact nrIntraLoopGenProg
      encNrIntraLoopInput wordWords NrIntraLoopPre (fun _ _ => 0) := by
  unfold nrIntraLoopGenProg
  realize [realizes_nrIntraLoopInnerGen]
  all_goals
    have hb := nrIntraLoop_safe_and_bounds h
    first | exact hb.safe | exact hb.shHiFits | exact hb.outFits

/-- `nrIntraLoopGenProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_nrIntraLoopGenProg (d : NrIntraLoopInput) (s : Memory.State) :
    (Memory.spec 0).clientState s (nrIntraLoopGenProg d) = s := by
  simp only [nrIntraLoopGenProg, nrIntraLoopInnerGenProg, pure_bind,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
    clientState_iterate_eq_of nrIntraStepGenProg _ fun _ => clientState_nrIntraStepGenProg _]

/-- Under `NrIntraLoopPre`, the output of `nrIntraLoopGenProg` fits strictly below `2 ^ sixEll`. -/
theorem clientResult_nrIntraLoopGenProg_lt {w : ℕ} {d : NrIntraLoopInput}
    {s : Memory.State} (hpre : NrIntraLoopPre w d s) :
    (Memory.spec 0).clientResult s (nrIntraLoopGenProg d) < 2 ^ d.qenv.qp.sixEll := by
  simpa only [nrIntraLoopGenProg, nrIntraLoopInnerGenProg, pure_bind,
    StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure] using
    (nrIntraLoop_safe_and_bounds hpre).outLt

/-- Exact memory charge of `nrIntraLoopGenProg` under `mkQEnv`: `n * singleEvalCost c`. -/
theorem memoryCost_nrIntraLoop_mkQEnv (c U w k n_max base pfx dir sIn n : ℕ)
    (s : Memory.State) :
    memoryCost (nrIntraLoopGenProg ⟨mkQEnv c U w k n_max base, pfx, dir, sIn, n⟩) s =
      n * singleEvalCost c := by
  simp only [nrIntraLoopGenProg, nrIntraLoopInnerGenProg, pure_bind, memoryCost_bind',
    memoryCost_pure, Nat.add_zero]
  rw [memoryCost_iterate_eq_of nrIntraStepGenProg (singleEvalCost c) _
    (fun _ => memoryCost_nrIntraStepGenProg _) n _ s, Nat.mul_comm]

section Refinement

variable {c U w k n_max base : ℕ} {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}

private def nrComposedPair (a' : ℕ) (t : ℕ) (blks : Fin t → NRBlockFuncs a') :
    Equiv.Perm (Fin (2 ^ nrHalfLow a') × Fin (2 ^ nrHalfHigh a')) :=
  match t with
  | 0 => Equiv.refl _
  | t + 1 =>
    (nrComposedPair a' t (fun i => blks i.castSucc)).trans (nrPairBlock (blks (Fin.last t)))

private theorem nrSplit_nrComposedPair (a' : ℕ) :
    ∀ (t : ℕ) (blks : Fin t → NRBlockFuncs a') (x : Fin (2 ^ a')),
      (nrSplitEquiv a').symm (nrComposedPair a' t blks (nrSplitEquiv a' x)) =
        nrComposedEquiv a' t blks x
  | 0, _, _ => by simp [nrComposedEquiv_zero, nrComposedPair]
  | t + 1, _, _ => by
    simp [nrComposedEquiv_succ, ← nrSplit_nrComposedPair a' t, nrComposedPair, nrBlockEquiv]

private abbrev nrIntraBlocksForDir (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (pfx dir : ℕ) : Fin 7 → NRBlockFuncs (cubbyExp n_max) :=
  if dir = 0 then intraNRBlocks c U n_max θ pfx
  else fun i => (intraNRBlocks c U n_max θ pfx (Fin.rev i)).rev

private theorem nrIntraStep_framedTriple {pfx dir j : ℕ}
    {lo : Fin (2 ^ nrHalfLow (cubbyExp n_max))} {hi : Fin (2 ^ nrHalfHigh (cubbyExp n_max))}
    {outSt : NrIntraState}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) (hj : j < 21)
    (hout :
      (let m := evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir j, nrIntraSeedIdx_lt hj⟩ θ 0
          (pfx ||| ((if j % 3 = 1 then hi.val else lo.val) <<<
            (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))) (3 * Dynamic.logLogFactor n_max)
       if j % 3 = 1 then ⟨j + 1, lo.val ^^^ m, hi.val⟩ else ⟨j + 1, lo.val, hi.val ^^^ m⟩) =
        outSt) :
    Memory.FramedTriple w s
      (nrIntraStepGenProg (⟨mkQEnv c U w k n_max base, pfx, dir⟩, ⟨j, lo.val, hi.val⟩))
      (singleEvalCost c) ∅ fun res t => res = outSt ∧ t = s := by
  have g := hw.geom
  have hin : (if j % 3 = 1 then hi.val else lo.val) < 2 ^ (3 * Dynamic.logLogFactor n_max) := by
    split_ifs
    · exact (nrHalfHigh_six_mul _ : nrHalfHigh (cubbyExp n_max) = _) ▸ hi.isLt
    · exact (nrHalfLow_six_mul _ : nrHalfLow (cubbyExp n_max) = _) ▸ lo.isLt
  have hft := evalGen_framedTriple (idx := ⟨nrIntraSeedIdx dir j, nrIntraSeedIdx_lt hj⟩)
    (salt := 0) hw hrep hfr (Nat.two_pow_pos _)
    ((nrInBounds_of_geom g hpfx hin).packedLt.trans_le (Nat.pow_le_pow_right two_pos g.hm_le_a))
  have h640 := g.h640
  unfold nrIntraStepGenProg
  unfold nrIntraSeedIdx at hft hout
  by_cases hd : dir = 0 <;> by_cases hrem : j % 3 = 1 <;>
    simp only [hd, hrem, ↓reduceIte, pure_bind, mkQEnv_hp, mkQEnv_qp,
      mkQuotientParams] at hft hout ⊢ <;>
    subst hout <;>
    framed_triple
  all_goals exact ⟨by rw [evalSingleSeed_and_mask (by omega)], rfl⟩

private theorem nrIntra_round_seeds_eq {r : ℕ}
    (θ : KickSeedPrefix c U n_max 32) (pfx dir : ℕ) (hr : r < 7)
    (x₀ : Fin (2 ^ nrHalfLow (cubbyExp n_max)))
    (x₁ : Fin (2 ^ nrHalfHigh (cubbyExp n_max)))
    (x₂ : Fin (2 ^ nrHalfLow (cubbyExp n_max))) :
    evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir (3 * r), nrIntraSeedIdx_lt (by omega)⟩ θ 0
        (pfx ||| (x₀.val <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)))
        (3 * Dynamic.logLogFactor n_max) =
      ((nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩).f₀ x₀).val ∧
    evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir (3 * r + 1), nrIntraSeedIdx_lt (by omega)⟩ θ 0
        (pfx ||| (x₁.val <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)))
        (3 * Dynamic.logLogFactor n_max) =
      ((nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩).f₁ x₁).val ∧
    evalSingleSeed c U n_max ⟨nrIntraSeedIdx dir (3 * r + 2), nrIntraSeedIdx_lt (by omega)⟩ θ 0
        (pfx ||| (x₂.val <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)))
        (3 * Dynamic.logLogFactor n_max) =
      ((nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩).f₂ x₂).val := by
  by_cases hd : dir = 0 <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp only [nrIntraBlocksForDir, nrIntraSeedIdx, hd, ↓reduceIte, intraNRBlocks,
      NRBlockFuncs.rev, Fin.val_rev] <;>
    exact congrArg (fun i => evalSingleSeed c U n_max i θ 0 _ _) ((Fin.mk.injEq ..).mpr (by omega))

private theorem nrIntra_block_framedTriple {pfx dir r : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) (hr : r < 7)
    (p : Fin (2 ^ nrHalfLow (cubbyExp n_max)) × Fin (2 ^ nrHalfHigh (cubbyExp n_max))) :
    Memory.FramedTriple w s
      (iterate nrIntraStepGenProg ⟨mkQEnv c U w k n_max base, pfx, dir⟩ 3
        ⟨3 * r, p.1.val, p.2.val⟩)
      (3 * singleEvalCost c) ∅ fun res t =>
        res = ⟨3 * (r + 1),
          (nrPairBlock (nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩) p).1.val,
          (nrPairBlock (nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩) p).2.val⟩ ∧
        t = s := by
  let blk := nrIntraBlocksForDir c U n_max θ pfx dir ⟨r, hr⟩
  let h1 := FeistelPerm.recoverLeft blk.f₀ p.2 p.1
  let l2 := FeistelPerm.recoverLeft blk.f₁ p.1 h1
  let h3 := FeistelPerm.recoverLeft blk.f₂ h1 l2
  obtain ⟨hs0, hs1, hs2⟩ := nrIntra_round_seeds_eq θ pfx dir hr p.1 h1 l2
  have hstep {j lo hi out} hj hout :=
    nrIntraStep_framedTriple (dir := dir) (j := j) (lo := lo) (hi := hi) (outSt := out)
      hw hrep hfr hpfx hj hout
  simp only [iterate]
  exact ((hstep (j := 3 * r) (lo := p.1) (hi := p.2) (by omega)
      (by simp [Nat.mul_mod_right, h1, blk, hs0])).call_eq subset_rfl
    ((hstep (j := 3 * r + 1) (lo := p.1) (hi := h1) (by omega)
        (by simp [show (3 * r + 1) % 3 = 1 by omega, l2, blk, hs1])).call_eq subset_rfl
      ((hstep (j := 3 * r + 2) (lo := l2) (hi := h1) (out := ⟨3 * (r + 1), l2.val, h3.val⟩)
          (by omega) (by simp [show (3 * r + 2) % 3 = 2 by omega, h3, blk, hs2,
            show 3 * r + 2 + 1 = 3 * (r + 1) by omega])).call_eq subset_rfl
        (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩)))).mono (by omega) fun _ _ h => h

private theorem nrIntra_blocks_framedTriple {pfx dir : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))
    (p0 : Fin (2 ^ nrHalfLow (cubbyExp n_max)) × Fin (2 ^ nrHalfHigh (cubbyExp n_max)))
    (t : ℕ) (ht : t ≤ 7) :
    Memory.FramedTriple w s
      (iterate nrIntraStepGenProg ⟨mkQEnv c U w k n_max base, pfx, dir⟩ (3 * t)
        ⟨0, p0.1.val, p0.2.val⟩)
      (3 * t * singleEvalCost c) ∅ fun res t' =>
        res = ⟨3 * t,
          (nrComposedPair (cubbyExp n_max) t
            (fun i => nrIntraBlocksForDir c U n_max θ pfx dir ⟨i.val, i.isLt.trans_le ht⟩)
            p0).1.val,
          (nrComposedPair (cubbyExp n_max) t
            (fun i => nrIntraBlocksForDir c U n_max θ pfx dir ⟨i.val, i.isLt.trans_le ht⟩)
            p0).2.val⟩ ∧
        t' = s := by
  induction t with
  | zero => exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | succ t ih =>
    rw [Nat.mul_succ, iterate_add]
    exact ((ih (Nat.le_of_succ_le ht)).call_eq subset_rfl
      (nrIntra_block_framedTriple (dir := dir) hw hrep hfr hpfx ht _)).mono
      (by rw [Nat.add_mul]) fun _ _ h => h

/-- Read-only `Memory.FramedTriple` refinement of the 21-step `nrIntraLoopGenProg` against
`intraNREquiv` (when `dir = 0`) and `(intraNREquiv ...).symm` (when `dir ≠ 0`). -/
theorem nrIntraLoop_framedTriple {pfx dir : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hpfx : pfx < 2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))
    (sIn : Fin (cubbySize n_max)) :
    Memory.FramedTriple w s
      (nrIntraLoopGenProg ⟨mkQEnv c U w k n_max base, pfx, dir, sIn.val, 21⟩)
      (21 * singleEvalCost c) ∅ fun r t =>
        r = (if dir = 0 then (intraNREquiv c U n_max θ pfx sIn).val
             else ((intraNREquiv c U n_max θ pfx).symm sIn).val) ∧ t = s := by
  let sIn' : Fin (2 ^ cubbyExp n_max) := ⟨sIn.val, sIn.isLt⟩
  let p0 := nrSplitEquiv (cubbyExp n_max) sIn'
  have hlow : _ = nrHalfLow (cubbyExp n_max) := (nrHalfLow_six_mul _).symm
  have hblks := nrIntra_blocks_framedTriple (dir := dir) hw hrep hfr hpfx p0 7 le_rfl
  simp only [nrIntraLoopGenProg, nrIntraLoopInnerGenProg, pure_bind, mkQEnv_qp, mkQuotientParams,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, hlow]
  framed_triple
  refine ⟨?_, rfl⟩
  rw [Nat.or_shiftLeft_eq_add_mul (Fin.isLt _),
    show ∀ p, p.1.val + 2 ^ nrHalfLow (cubbyExp n_max) * p.2.val =
      ((nrSplitEquiv (cubbyExp n_max)).symm p).val from fun _ => rfl,
    congrArg Fin.val (nrSplit_nrComposedPair (cubbyExp n_max) 7 _ sIn')]
  by_cases hdir : dir = 0 <;> simp only [hdir, ↓reduceIte, nrIntraBlocksForDir, intraNREquiv]
  · rfl
  · exact congrArg (fun e : Equiv.Perm _ => (e sIn').val) (nrComposedEquiv_symm ..).symm

end Refinement

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
