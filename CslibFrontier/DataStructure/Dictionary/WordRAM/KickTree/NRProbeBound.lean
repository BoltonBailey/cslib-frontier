/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BallsToSlots.KickTree
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect.Chebyshev
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Foundations.Probability.CoordinateExpectation
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Cubby 7-Block Naor–Reingold `UniformEmbedding` Probe Expectation Bound

Pure mathematical building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (no `Memory.Prog` compilation and no `n_max ≤ U` assumption). This module establishes:

1. Heterogeneous `7`-block intra-cubby Naor–Reingold tuple-event approximation
   (`abs_dens_nrIntra_sub_uniform_embedding_le`) on `Fin (2 ^ (6 * ell))` within `1 / (2 ^ (6 *
   ell)) ^ 3` of `PMF.uniformOfFintype (T ↪ Fin (2 ^ (6 * ell)))` for `Fintype.card T ≤ 3` and
   `10 ≤ ell`, via `SmallUniversePerm.dist_permTupleKernel_nrBlock_le` and
   `UniformEmbedding.dist_permTupleKernel_composePermDist_le`.
2. Pure `23`-seed bottom-seed restriction `bot23Equiv`, `botCubbyHash`, and the composition bridge
   `cubbyKickHash_eq_composed` relating `QuotientCode.cubbyKickHash` on `KickSeedPrefix c U n_max
   32` to `nrComposedEquiv` and `BitPackedDoubleTabulation.evalSalted` whenever
   `SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
   FeistelQuotient.keyBits U`.
3. Single-cubby expected `BallsToSlots.KickTree.Params.snapshotProbeBound` bound
   `expect_cubbySnapshotProbeBound_bot_le`: `𝔼 θ, (standardParams (6 * ell) k').snapshotProbeBound
   (botCubbyHash ...) S x ≤ 164 * max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1` via
   `UniformEmbedding.uniform_embedding_two_sameBin_bounds`,
   `UniformEmbedding.uniform_embedding_sameBin_le`, second-moment Chebyshev concentration, and
   `BallsToSlots.KickTree.expect_snapshotProbeBound_standardParams_of_dens_le`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bot23Equiv`: canonical decomposition of
  `Fin 23 → Bot` into `(Seed 2, 7 NR blocks, Seed 24)`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.nrBlocksSalted`: salted `7`-block
  `NRBlockFuncs` evaluated at fixed cubby prefix `(f, cl)` across `Seeds 3..23`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.botCubbyHash`: abstract bottom-seed intra-cubby
  hash pairing `Seed 2` pre-whitening, `7` NR blocks, and `Seed 24` depth-cap hash.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.abs_dens_nrIntra_sub_uniform_embedding_le`:
  `7`-block NR tuple-event statistical-distance bound `≤ 1 / (2 ^ (6 * ell)) ^ 3`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyKickHash_eq_composed`: rewrites
  `cubbyKickHash` into `(nrComposedEquiv, evalSalted)` for sufficiently wide
  `FeistelQuotient.keyBits U`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.expect_cubbySnapshotProbeBound_bot_le`:
  single-cubby `≤ 164 * max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1` probe expectation bound.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.nrPrefix_lt_two_pow_sh`:
  packed cubby prefix bound
  `(f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) <`
  `2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.3).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure
open Cslib.DataStructure.BallsToSlots
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open scoped Cslib.Probability.PMF
open Finset Fintype
open scoped BigOperators

/-! ### Section 1: Heterogeneous NR composition and tuple-event approximation -/

private theorem composePermDist_nrBlockSeedDist_eq {Bot : Type*} [Fintype Bot] [Nonempty Bot]
    (a' : ℕ) :
    ∀ (t : ℕ)
      (h₀ : Fin t → Bot → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a'))
      (h₁ : Fin t → Bot → Fin (2 ^ nrHalfHigh a') → Fin (2 ^ nrHalfLow a'))
      (h₂ : Fin t → Bot → Fin (2 ^ nrHalfLow a') → Fin (2 ^ nrHalfHigh a')),
      composePermDist t (fun r => nrBlockSeedDist a' (h₀ r) (h₁ r) (h₂ r)) =
        (PMF.uniformOfFintype (Fin t → NRBlockSeed Bot Bot Bot)).map fun s =>
          nrComposedEquiv a' t (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)
  | 0, _, _, _ => by
    rw [composePermDist_zero]
    simp only [nrComposedEquiv_zero]
    exact (PMF.map_const _ (Equiv.refl (Fin (2 ^ a')))).symm
  | t + 1, h₀, h₁, h₂ => by
    rw [composePermDist_succ,
      composePermDist_nrBlockSeedDist_eq a' t
        (fun i => h₀ i.castSucc) (fun i => h₁ i.castSucc) (fun i => h₂ i.castSucc),
      nrBlockSeedDist_eq]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
    relabel_uniform ((Equiv.prodComm _ _).trans (Fin.snocEquiv _)) with p
    simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      Fin.snocEquiv_apply, nrComposedEquiv_succ, Fin.snoc_castSucc, Fin.snoc_last]

/-- `7`-block Naor–Reingold tuple-event approximation on `Fin (2 ^ (6 * ell))` (`10 ≤ ell`): for
`Fintype.card T ≤ 3`, `emb : T ↪ Fin (2 ^ (6 * ell))`, and any event `E`, seed density under `7`
heterogeneous `(2, 3, 3)`-wise independent NR blocks is within `1 / (2 ^ (6 * ell)) ^ 3` of
uniform on `T ↪ Fin (2 ^ (6 * ell))`. -/
theorem abs_dens_nrIntra_sub_uniform_embedding_le {Bot T : Type*}
    [Fintype Bot] [Fintype T] {ell : ℕ} (hell : 10 ≤ ell)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r))
    (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (hT : Fintype.card T ≤ 3) (emb : T ↪ Fin (2 ^ (6 * ell)))
    (E : Set (T ↪ Fin (2 ^ (6 * ell))))
    [inst : DecidablePred (fun s : Fin 7 → NRBlockSeed Bot Bot Bot =>
      (Equiv.refl T).embeddingCongr
        (nrComposedEquiv (6 * ell) 7
          (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb ∈ E)] :
    haveI : Nonempty (T ↪ Fin (2 ^ (6 * ell))) := ⟨emb⟩
    |(dens ({s : Fin 7 → NRBlockSeed Bot Bot Bot |
        (Equiv.refl T).embeddingCongr
          (nrComposedEquiv (6 * ell) 7
            (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb ∈ E} :
        Finset _) : ℝ) -
      ((PMF.uniformOfFintype (T ↪ Fin (2 ^ (6 * ell)))).toOuterMeasure E).toReal| ≤
      1 / ((2 ^ (6 * ell) : ℝ) ^ 3) := by
  have : Nonempty (T ↪ Fin (2 ^ (6 * ell))) := ⟨emb⟩
  have : Nonempty Bot := (hh₀ 0).nonempty
  let ρs (r : Fin 7) := nrBlockSeedDist (6 * ell) (h₀ r) (h₁ r) (h₂ r)
  have hcomp := dist_permTupleKernel_composePermDist_le (by decide : 1 ≤ 7) ρs
    (δ := 9 / (2 ^ (3 * ell) : ℝ)) (fun r y => by
      refine (dist_permTupleKernel_nrBlock_le (hh₀ r) (hh₁ r) (hh₂ r) hT y).trans ?_
      rw [nrHalfLow_six_mul ell]
      have hc6 : Fintype.card T * (Fintype.card T - 1) ≤ 6 :=
        Nat.mul_le_mul hT (by omega : Fintype.card T - 1 ≤ 2)
      refine le_of_le_of_eq (b := 3 * (6 : ℝ) / (2 * (2 ^ (3 * ell) : ℝ))) ?_ (by ring)
      gcongr
      exact_mod_cast hc6) emb
  have hprob : ((permTupleKernel (composePermDist 7 ρs) emb).toOuterMeasure E).toReal =
      (dens ({s : Fin 7 → NRBlockSeed Bot Bot Bot |
        (Equiv.refl T).embeddingCongr (nrComposedEquiv (6 * ell) 7
          (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb ∈ E} :
        Finset _) : ℝ) := by
    classical
    dsimp only [ρs]
    rw [permTupleKernel_eq, composePermDist_nrBlockSeedDist_eq (6 * ell) 7 h₀ h₁ h₂,
      PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal,
      nnratCast_dens]
    congr 3
    exact Finset.filter_congr fun _ _ => Iff.rfl
  rw [← hprob]
  refine (PMF.abs_toOuterMeasure_toReal_sub_le_dist _ _ E).trans (hcomp.trans ?_)
  have hpow21 : ((2 ^ (3 * ell) : ℝ) ^ 7) = (2 ^ (3 * ell) : ℝ) * ((2 ^ (6 * ell) : ℝ) ^ 3) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, show 3 * ell * 7 = 3 * ell + 6 * ell * 3 by omega]
  have h18 : (18 : ℝ) ^ 7 ≤ 2 * (2 ^ (3 * ell) : ℝ) := by
    exact_mod_cast (by decide : (18 : ℕ) ^ 7 ≤ 2 * 2 ^ (3 * 10)).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos (by omega)))
  rw [show (2 : ℝ) * (9 / (2 ^ (3 * ell) : ℝ)) = 18 / (2 ^ (3 * ell) : ℝ) by ring, div_pow,
    hpow21, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h18, show (0 : ℝ) < (2 ^ (6 * ell) : ℝ) ^ 3 by positivity]

/-! ### Section 2: Bottom-seed hash and `cubbyKickHash` composition bridge -/

/-- Canonical equivalence splitting `Fin 23 → Bot` into
`Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot` (`Seed 2`, `7` NR blocks `Seeds 3..23`,
and `Seed 24`). -/
@[expose] def bot23Equiv (Bot : Type*) :
    (Fin 23 → Bot) ≃ Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot where
  toFun θ :=
    (θ ⟨0, by decide⟩,
     (fun r =>
       ⟨θ ⟨1 + 3 * r.val, by omega⟩,
        θ ⟨1 + 3 * r.val + 1, by omega⟩,
        θ ⟨1 + 3 * r.val + 2, by omega⟩⟩),
     θ ⟨22, by decide⟩)
  invFun
    | (b2, blks, b24) => fun j =>
      if j.val = 0 then b2
      else if hj22 : j.val < 22 then
        let r : Fin 7 := ⟨(j.val - 1) / 3, by omega⟩
        match (j.val - 1) % 3 with
        | 0 => (blks r).s₀
        | 1 => (blks r).s₁
        | _ => (blks r).s₂
      else b24
  left_inv θ := by
    funext j
    fin_cases j <;> rfl
  right_inv := by
    rintro ⟨b2, blks, b24⟩
    refine Prod.ext rfl (Prod.ext (funext fun r => ?_) rfl)
    fin_cases r <;> rfl

/-- Abstract bottom-seed intra-cubby hash pairing `Seed 2` XOR pre-whitening, `7` heterogeneous
NR blocks, and `Seed 24` depth-cap evaluation into `standardParams (6 * ell) k'`. -/
@[expose] def botCubbyHash {Bot α X₂ X₂₄ : Type*} (ell k' : ℕ)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell))) (capArgOf : α → X₂₄)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (θ : Fin 23 → Bot) (a : α) :
    Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').hashBits) :=
  let ⟨b2, blks, b24⟩ := bot23Equiv Bot θ
  let s1 : Fin (2 ^ (6 * ell)) :=
    ⟨(uSlotOf a).val ^^^ (h2 b2 (inPreOf a)).val,
     Nat.xor_lt_two_pow (uSlotOf a).isLt (h2 b2 (inPreOf a)).isLt⟩
  let sPref := nrComposedEquiv (6 * ell) 7
    (fun r => ⟨h₀ r (blks r).s₀, h₁ r (blks r).s₁, h₂ r (blks r).s₂⟩) s1
  (BallsToSlots.KickTree.standardParams (6 * ell) k').hashEquiv.symm
    (sPref, hCap b24 (capArgOf a))

/-- Packed cubby prefix `f ||| (cl <<< bWhp n_max)` fits strictly in
`SuccinctWhp.bWhp n_max + cubbyExp n_max + 1` bits. -/
theorem nrPrefix_lt_two_pow_sh {n_max : ℕ}
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :
    (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) <
      2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) :=
  Nat.or_lt_two_pow
    (f.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    ((Nat.shiftLeft_lt (cl.isLt.trans (cubbiesPerFac_lt n_max))).trans_eq
      (congrArg (2 ^ ·) (by omega)))

/-- Bounds the packed `Seed 3..23` evaluation input word below `2 ^ SuccinctWhp.w0Whp U` when
`SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
FeistelQuotient.keyBits U`. -/
theorem nr_word_lt_w0Whp {U n_max : ℕ}
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    {f : Fin (SuccinctWhp.numBucketsWhp n_max)} {cl : Fin (cubbiesPerFac n_max)} {v : ℕ}
    (hv : v < 2 ^ (3 * Dynamic.logLogFactor n_max)) :
    ((f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) |||
        (v <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))) <
      2 ^ SuccinctWhp.w0Whp U := by
  let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  have hv_sh : v <<< sh < 2 ^ (sh + 3 * Dynamic.logLogFactor n_max) :=
    (Nat.shiftLeft_lt hv).trans_eq (congrArg (2 ^ ·) (Nat.add_comm _ _))
  have hcut : sh + 3 * Dynamic.logLogFactor n_max ≤ FeistelQuotient.keyBits U := by
    dsimp only [sh]
    omega
  exact (Nat.or_lt_two_pow
    ((nrPrefix_lt_two_pow_sh f cl).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    hv_sh).trans_le (Nat.pow_le_pow_right two_pos (hcut.trans (le_max_right 1 _)))

/-- Salted `7`-block `NRBlockFuncs` evaluated at fixed cubby prefix `(f, cl)` across `Seeds 3..23`.
-/
@[expose] def nrBlocksSalted {c U n_max : ℕ}
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (θ : KickSeedPrefix c U n_max 32) (f : Fin (SuccinctWhp.numBucketsWhp n_max))
    (cl : Fin (cubbiesPerFac n_max)) :
    Fin 7 → NRBlockFuncs (6 * Dynamic.logLogFactor n_max) := fun r =>
  let ell := Dynamic.logLogFactor n_max
  let pfx := f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)
  let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  let jr (d : Fin 3) : Fin 32 := ⟨3 + 3 * r.val + d.val, by omega⟩
  have hlow := nrHalfLow_six_mul ell
  have hhigh := nrHalfHigh_six_mul ell
  { f₀ := fun lo =>
      ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ (jr 0))
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨pfx ||| (lo.val <<< sh), nr_word_lt_w0Whp hkey (hlow ▸ lo.isLt)⟩)).val &&&
        (2 ^ nrHalfHigh (6 * ell) - 1), Nat.and_two_pow_sub_one_lt _ _⟩
    f₁ := fun hi =>
      ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ (jr 1))
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨pfx ||| (hi.val <<< sh), nr_word_lt_w0Whp hkey (hhigh ▸ hi.isLt)⟩)).val &&&
        (2 ^ nrHalfLow (6 * ell) - 1), Nat.and_two_pow_sub_one_lt _ _⟩
    f₂ := fun lo =>
      ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ (jr 2))
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨pfx ||| (lo.val <<< sh), nr_word_lt_w0Whp hkey (hlow ▸ lo.isLt)⟩)).val &&&
        (2 ^ nrHalfHigh (6 * ell) - 1), Nat.and_two_pow_sub_one_lt _ _⟩ }

/-- Rewrites `cubbyKickHash` into `(nrComposedEquiv, evalSalted)` on a fixed cubby `(f, cl)`
whenever `SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
FeistelQuotient.keyBits U` (with no `n_max ≤ U` premise). -/
theorem cubbyKickHash_eq_composed {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (θ : KickSeedPrefix c U n_max 32)
    {f : Fin (SuccinctWhp.numBucketsWhp n_max)} {cl : Fin (cubbiesPerFac n_max)} {u : Fin U}
    (hfac : facOfSeed0 (bkt_hs5 hth) (θ 0) u = f.val)
    (hcLoc : cLoc01Seed (bkt_hs5 hth) (θ 0) (θ 1) u = cl.val) :
    let ell := Dynamic.logLogFactor n_max
    let hkey01 : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ FeistelQuotient.keyBits U := by
      have := Dynamic.one_le_logLogFactor n_max
      omega
    cubbyKickHash c U k n_max θ u =
      (cubbyKickParams k n_max).hashEquiv.symm
        (nrComposedEquiv (6 * ell) 7 (nrBlocksSalted hkey θ f cl)
          ⟨uSlotOf n_max u ^^^
            ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
              (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
              (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
              (⟨0, Nat.two_pow_pos _⟩,
               ⟨inPre01Seed (bkt_hs5 hth) (θ 0) (θ 1) u,
                inPre01Seed_lt hth hkey01 (θ 0) (θ 1) u⟩)).val &&&
                (cubbySize n_max - 1)),
           Nat.xor_lt_two_pow (uSlotOf_lt n_max u)
             (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))⟩,
         ⟨(BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 24)
            (⟨0, Nat.two_pow_pos _⟩, toW0 u)).val &&&
          (2 ^ cubbyCapBits k n_max - 1), Nat.and_two_pow_sub_one_lt _ _⟩) := by
  intro ell hkey01
  unfold cubbyKickHash
  refine congrArg (cubbyKickParams k n_max).hashEquiv.symm (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · obtain ⟨_, _, _, hsPref, _⟩ := valid_encodeKey hth θ u
    dsimp only
    rw [Nat.mod_eq_of_lt hsPref, encodeKey_sPref_eq_prePerm hth θ u, hfac, hcLoc,
      evalSingleSeed_eq_evalSalted 2 θ (Nat.two_pow_pos _)
        (inPre01Seed_lt hth hkey01 (θ 0) (θ 1) u) (cubbyExp n_max)]
    have hlow := nrHalfLow_six_mul ell
    have hhigh := nrHalfHigh_six_mul ell
    have hblk (j : Fin 32) {v m : ℕ} (hv : v < 2 ^ (3 * ell)) (hm : m = 3 * ell) :
        evalSingleSeed c U n_max j θ 0
          ((f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) |||
            (v <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))) (3 * ell) =
        (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ j)
          (⟨0, Nat.two_pow_pos _⟩,
            ⟨_, nr_word_lt_w0Whp (f := f) (cl := cl) hkey hv⟩)).val &&& (2 ^ m - 1) := by
      rw [hm]
      exact evalSingleSeed_eq_evalSalted j θ (Nat.two_pow_pos _) (nr_word_lt_w0Whp hkey hv) _
    have hnr : intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) =
        nrComposedEquiv (6 * ell) 7 (nrBlocksSalted hkey θ f cl) :=
      congrArg (nrComposedEquiv (6 * ell) 7) <| funext fun r => (NRBlockFuncs.mk.injEq ..).mpr
        ⟨funext fun lo => Fin.ext (hblk ⟨3 + 3 * r.val, by omega⟩ (hlow ▸ lo.isLt) hhigh),
         funext fun hi => Fin.ext (hblk ⟨3 + 3 * r.val + 1, by omega⟩ (hhigh ▸ hi.isLt) hlow),
         funext fun lo => Fin.ext (hblk ⟨3 + 3 * r.val + 2, by omega⟩ (hlow ▸ lo.isLt) hhigh)⟩
    rw [hnr]
    exact congrArg (fun x => (nrComposedEquiv (6 * ell) 7 (nrBlocksSalted hkey θ f cl) x).val)
      (Fin.ext (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (uSlotOf_lt n_max u)
        (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)))))
  · exact evalSingleSeed_eq_evalSalted 24 θ (Nat.two_pow_pos _) (toW0 u).isLt (cubbyCapBits k n_max)

/-! ### Section 3: Second-moment Chebyshev concentration for indicator sums -/

private theorem indicator_sum_dens_ge_le {Ω α : Type*} [Fintype Ω]
    (S : Finset α) (Z : α → Ω → ℝ) {K Q : ℝ} (hK_pos : 0 < K) (hQ4 : 4 ≤ Q)
    (hS_K : (#S : ℝ) ≤ K) (hZ_sq : ∀ y ∈ S, ∀ ω, Z y ω * Z y ω = Z y ω)
    (hZ_bd : ∀ y ∈ S, (1 - 1 / Q) * ((Q ^ 3 - 2) / K) ≤ 𝔼 ω, Z y ω ∧
      𝔼 ω, Z y ω ≤ (1 - 1 / Q) * ((Q ^ 3 + 2) / K))
    (hZ_pair : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ →
      𝔼 ω, Z y₁ ω * Z y₂ ω ≤ (1 - 1 / Q) ^ 2 * (((Q ^ 3) ^ 2 + 4 * Q ^ 3) / K ^ 2)) :
    (dens ({ω : Ω | Q ^ 3 ≤ ∑ y ∈ S, Z y ω} : Finset Ω) : ℝ) ≤ 12 / Q := by
  set B : ℝ := Q ^ 3
  set q : ℝ := 1 - 1 / Q
  set s : ℝ := (#S : ℝ)
  have hB64 : 64 ≤ B := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hQ4 3)
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hq1 : q ≤ 1 := sub_le_self 1 (by positivity)
  have hμ_lo : s * (q * ((B - 2) / K)) ≤ 𝔼 ω, ∑ y ∈ S, Z y ω := by
    simpa only [Finset.expect_sum_comm, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun y hy => (hZ_bd y hy).1
  have hμ_hi : (𝔼 ω, ∑ y ∈ S, Z y ω) ≤ B - (7 / 8 : ℝ) * Q ^ 2 := by
    have h1 : (𝔼 ω, ∑ y ∈ S, Z y ω) ≤ s * (q * ((B + 2) / K)) := by
      simpa only [Finset.expect_sum_comm, Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum fun y hy => (hZ_bd y hy).2
    have h2 : s * (q * ((B + 2) / K)) ≤ K * (q * ((B + 2) / K)) := by gcongr
    have h3 : K * (q * ((B + 2) / K)) = B - Q ^ 2 + 2 - 2 / Q := by
      dsimp only [B, q]
      field_simp
      ring
    nlinarith [show (0 : ℝ) ≤ 2 / Q by positivity]
  have hsq : (𝔼 ω, (∑ y ∈ S, Z y ω) ^ 2) ≤
      s * ((B + 2) / K) + s ^ 2 * (q ^ 2 * ((B ^ 2 + 4 * B) / K ^ 2)) := by
    classical
    simp_rw [sq (∑ y ∈ S, _), Finset.sum_mul_sum, Finset.expect_sum_comm]
    refine le_of_le_of_eq (Finset.sum_le_sum
      (g := fun _ => (B + 2) / K + s * (q ^ 2 * ((B ^ 2 + 4 * B) / K ^ 2))) fun y₁ hy₁ => ?_)
      (by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring)
    refine le_of_le_of_eq (Finset.sum_le_sum
      (g := fun y₂ => (if y₁ = y₂ then (B + 2) / K else 0) + q ^ 2 * ((B ^ 2 + 4 * B) / K ^ 2))
      fun y₂ hy₂ => ?_) ?_
    · split_ifs with h
      · subst y₂
        simp_rw [hZ_sq y₁ hy₁]
        nlinarith [(hZ_bd y₁ hy₁).2, show (0 : ℝ) ≤ (B + 2) / K by positivity,
          show (0 : ℝ) ≤ q ^ 2 * ((B ^ 2 + 4 * B) / K ^ 2) by positivity]
      · linarith [hZ_pair y₁ hy₁ y₂ hy₂ h]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hy₁, Finset.sum_const,
        nsmul_eq_mul]
  have hvar : (𝔼 ω, (∑ y ∈ S, Z y ω - 𝔼 ω', ∑ y ∈ S, Z y ω') ^ 2) ≤ 9 * B + 2 := by
    rw [Fintype.expect_sub_expect_sq]
    have hμ_sq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hq0 (div_nonneg (by linarith) hK_pos.le))) hμ_lo 2
    have hdiff : s * ((B + 2) / K) + s ^ 2 * (q ^ 2 * ((B ^ 2 + 4 * B) / K ^ 2)) -
        (s * (q * ((B - 2) / K))) ^ 2 ≤ 9 * B + 2 := by
      field_simp
      have hsqK : s ^ 2 * q ^ 2 ≤ K ^ 2 :=
        (mul_le_of_le_one_right (sq_nonneg s) (pow_le_one₀ hq0 hq1)).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hS_K 2)
      nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg q), mul_le_mul_of_nonneg_right hS_K hK_pos.le]
    linarith
  refine le_trans ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun ω hω =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (by linarith [(Finset.mem_filter.mp hω).2]) (le_abs_self _)⟩))
    ((Fintype.dens_le_abs_le_expect_sq_div_sq _
      (by positivity : (0 : ℝ) < (7 / 8 : ℝ) * Q ^ 2)).trans
      ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans ?_))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h147 : 12 * ((7 / 8 : ℝ) * Q ^ 2) ^ 2 = (147 / 16 : ℝ) * Q ^ 3 * Q := by ring
  nlinarith [show (147 / 16 : ℝ) * Q ^ 3 * Q = (147 / 16 : ℝ) * B * Q from rfl]

/-! ### Section 4: Single-cubby expected `snapshotProbeBound` bound -/

section BotProbe

private def botS1Fn {Bot α X₂ : Type*} {m₀ : ℕ} (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ m₀))
    (h2 : Bot → X₂ → Fin (2 ^ m₀)) (b2 : Bot) (a : α) : Fin (2 ^ m₀) :=
  ⟨(uSlotOf a).val ^^^ (h2 b2 (inPreOf a)).val,
    Nat.xor_lt_two_pow (uSlotOf a).isLt (h2 b2 (inPreOf a)).isLt⟩

private def botPiFn {Bot : Type*} (m₀ : ℕ)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow m₀) → Fin (2 ^ nrHalfHigh m₀))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh m₀) → Fin (2 ^ nrHalfLow m₀))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow m₀) → Fin (2 ^ nrHalfHigh m₀))
    (blks : Fin 7 → NRBlockSeed Bot Bot Bot) : Equiv.Perm (Fin (2 ^ m₀)) :=
  nrComposedEquiv m₀ 7 (fun r => ⟨h₀ r (blks r).s₀, h₁ r (blks r).s₁, h₂ r (blks r).s₂⟩)

private theorem bot_s1_forall_eq_le {Bot α X₂ : Type*} [Fintype Bot] {m₀ : ℕ}
    {U T : Finset α} {a : α} (ha : a ∈ U) (hT : T ⊆ U) (haT : a ∉ T) (hcard : #T ≤ 2)
    {inPreOf : α → X₂} {uSlotOf : α → Fin (2 ^ m₀)}
    (hinj : ∀ u ∈ U, ∀ v ∈ U, inPreOf u = inPreOf v → uSlotOf u = uSlotOf v → u = v)
    {h2 : Bot → X₂ → Fin (2 ^ m₀)} (hh2 : IsKWiseIndependentHash 3 h2) :
    (dens ({b2 : Bot | ∀ y ∈ T,
      botS1Fn inPreOf uSlotOf h2 b2 y = botS1Fn inPreOf uSlotOf h2 b2 a} : Finset Bot) : ℝ) ≤
      1 / ((2 : ℝ) ^ m₀) ^ #T := by
  classical
  by_cases hdist : Set.InjOn inPreOf (insert a T : Finset α)
  · refine dens_le_of_hash_fiber hh2 (inPreOf a) _ fun v₀ _ hind2 => ?_
    let e (y : T) : {z : X₂ // z ≠ inPreOf a} :=
      ⟨inPreOf y.val, fun h => haT (hdist (Finset.mem_insert_of_mem y.property)
        (Finset.mem_insert_self a T) h ▸ y.property)⟩
    have he : Function.Injective e := fun y₁ y₂ h => Subtype.ext (hdist
      (Finset.mem_insert_of_mem y₁.property) (Finset.mem_insert_of_mem y₂.property)
      (congrArg Subtype.val h))
    let tgt (y : (Finset.univ : Finset T)) : Fin (2 ^ m₀) :=
      ⟨(uSlotOf y.val.val).val ^^^ ((uSlotOf a).val ^^^ v₀.val),
        Nat.xor_lt_two_pow (uSlotOf _).isLt (Nat.xor_lt_two_pow (uSlotOf _).isLt v₀.isLt)⟩
    have hres := (hind2.comp he).dens_filter_restrict_eq (T := Finset.univ)
      (by simpa only [Finset.card_univ, Fintype.card_coe] using hcard) tgt
    refine le_of_le_of_eq ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens
      (t := {θf | Finset.univ.restrict (fun y : T => h2 θf.val (e y).val) = tgt})
      fun θf hθ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun y => Fin.ext ?_⟩)) ?_
    · have hy := congrArg (fun z : Fin (2 ^ m₀) => (uSlotOf y.val.val).val ^^^ z.val)
        ((Finset.mem_filter.mp hθ).2 y.val.val y.val.property)
      simpa only [botS1Fn, θf.property, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor,
        Finset.restrict, e, tgt] using hy
    · simp only [hres, Fintype.card_fin, Finset.card_univ, Fintype.card_coe, NNRat.cast_inv,
        NNRat.cast_pow, NNRat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, one_div]
  · rw [Finset.filter_eq_empty_iff.mpr fun b2 _ hall => hdist fun u hu v hv hinp => ?_,
      Finset.dens_empty, NNRat.cast_zero]
    · positivity
    · have hto {z} (hz : z ∈ insert a T) :
          z ∈ U ∧ botS1Fn inPreOf uSlotOf h2 b2 z = botS1Fn inPreOf uSlotOf h2 b2 a :=
        (Finset.mem_insert.mp hz).elim (fun h => h.symm ▸ ⟨ha, rfl⟩) fun h => ⟨hT h, hall z h⟩
      obtain ⟨huU, hua⟩ := hto hu
      obtain ⟨hvU, hva⟩ := hto hv
      refine hinj u huU v hvU hinp (Fin.ext ?_)
      simpa only [botS1Fn, hinp, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using
        congrArg (fun z : Fin (2 ^ m₀) => z.val ^^^ (h2 b2 (inPreOf v)).val) (hua.trans hva.symm)

private theorem bot_s1_coll_le {Bot α X₂ : Type*} [Fintype Bot] {m₀ : ℕ}
    {U : Finset α} {a b : α} (ha : a ∈ U) (hb : b ∈ U) (hne : b ≠ a)
    {inPreOf : α → X₂} {uSlotOf : α → Fin (2 ^ m₀)}
    (hinj : ∀ u ∈ U, ∀ v ∈ U, inPreOf u = inPreOf v → uSlotOf u = uSlotOf v → u = v)
    {h2 : Bot → X₂ → Fin (2 ^ m₀)} (hh2 : IsKWiseIndependentHash 3 h2) :
    (dens ({b2 : Bot | botS1Fn inPreOf uSlotOf h2 b2 b =
      botS1Fn inPreOf uSlotOf h2 b2 a} : Finset Bot) : ℝ) ≤ 1 / (2 : ℝ) ^ m₀ := by
  simpa only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] using
    bot_s1_forall_eq_le (T := {b}) ha (Finset.singleton_subset_iff.mpr hb)
      (Finset.notMem_singleton.mpr hne.symm) ((Finset.card_singleton b).le.trans (by decide))
      hinj hh2

variable {Bot α X₂ X₂₄ : Type*} [Fintype Bot] {ell k' : ℕ}
variable {inPreOf : α → X₂} {uSlotOf : α → Fin (2 ^ (6 * ell))} {capArgOf : α → X₂₄}
variable {h2 : Bot → X₂ → Fin (2 ^ (6 * ell))}
variable {h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell))}
variable {h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell))}
variable {h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell))}
variable {hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits)}

private def botBinInd (bExp : ℕ) (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (x : α) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (y : α) (p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot)) : ℝ :=
  if (botPiFn (6 * ell) h₀ h₁ h₂ p.2 (botS1Fn inPreOf uSlotOf h2 p.1 y)).val / 2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ p.2 (botS1Fn inPreOf uSlotOf h2 p.1 x)).val / 2 ^ bExp
    then 1 else 0

private theorem bot_nr_sameBin_le (hell : 10 ≤ ell) {bExp t : ℕ}
    (hbExp_le : bExp ≤ 6 * ell) (ht1 : 1 ≤ t) (ht3 : t ≤ 3)
    (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r)) (emb : Fin t ↪ Fin (2 ^ (6 * ell)))
    (P : (Fin 7 → NRBlockSeed Bot Bot Bot) → Prop) [DecidablePred P]
    (hP : ∀ blks, P blks → ∀ j : Fin t,
      (botPiFn (6 * ell) h₀ h₁ h₂ blks (emb j)).val / 2 ^ bExp =
        (botPiFn (6 * ell) h₀ h₁ h₂ blks (emb ⟨0, ht1⟩)).val / 2 ^ bExp) :
    (𝔼 blks, if P blks then (1 : ℝ) else 0) ≤
      (((2 : ℝ) ^ bExp) ^ (t - 1) + 1) / ((2 : ℝ) ^ (6 * ell)) ^ (t - 1) := by
  classical
  have : Nonempty (Fin t ↪ Fin (2 ^ (6 * ell))) := ⟨emb⟩
  let Ev : Set (Fin t ↪ Fin (2 ^ (6 * ell))) :=
    {e | ∀ j : Fin t, (e j).val / 2 ^ bExp = (e ⟨0, ht1⟩).val / 2 ^ bExp}
  have habs := (abs_sub_le_iff.mp (abs_dens_nrIntra_sub_uniform_embedding_le hell h₀ h₁ h₂
    hh₀ hh₁ hh₂ (by rwa [Fintype.card_fin]) emb Ev)).1
  have htm : t ≤ 2 ^ (6 * ell) :=
    ht3.trans ((by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega)))
  have hub := uniform_embedding_sameBin_le ht1 htm hbExp_le
  have htail : 1 / ((2 : ℝ) ^ (6 * ell)) ^ 3 ≤ 1 / ((2 : ℝ) ^ (6 * ell)) ^ (t - 1) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (by omega))
  rw [Fintype.expect_boole, add_div, ← div_pow]
  refine le_trans ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens
    (t := {s : Fin 7 → NRBlockSeed Bot Bot Bot |
      (Equiv.refl (Fin t)).embeddingCongr (nrComposedEquiv (6 * ell) 7
        (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb ∈ Ev})
    fun blks hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP blks (Finset.mem_filter.mp hb).2⟩))
    ?_
  dsimp only [Ev] at habs ⊢
  linarith [habs, hub, htail]

private theorem bot_nr_pair_le (hell : 10 ≤ ell) {bExp : ℕ} (hbExp_le : bExp ≤ 6 * ell)
    (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    {u v : Fin (2 ^ (6 * ell))} (hne : v ≠ u) :
    (𝔼 blks, if (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / 2 ^ bExp =
        (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / 2 ^ bExp then (1 : ℝ) else 0) ≤
      ((2 : ℝ) ^ bExp + 1) / (2 : ℝ) ^ (6 * ell) := by
  let emb2 : Fin 2 ↪ Fin (2 ^ (6 * ell)) :=
    ⟨fun j => if j = 0 then u else v, fun i j h => by fin_cases i <;> fin_cases j <;> grind⟩
  simpa only [Nat.add_one_sub_one, pow_one] using
    bot_nr_sameBin_le hell hbExp_le (by decide) (by decide) hh₀ hh₁ hh₂ emb2 _
      (fun _ h j => by fin_cases j <;> first | rfl | exact h)

private theorem bot_expect_cap_prod {capBits capExp : ℕ} (hce : capExp ≤ capBits)
    {hCap : Bot → X₂₄ → Fin (2 ^ capBits)} (hhCap : IsKWiseIndependentHash 2 hCap)
    (T : Finset X₂₄) (hT : #T ≤ 2) :
    (𝔼 b24 : Bot, ∏ z ∈ T, if (hCap b24 z).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
      (1 - 1 / (2 ^ capExp : ℝ)) ^ #T := by
  rw [hhCap.expect_prod hT (fun _ c => if c.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0),
    Finset.prod_const]
  congr 1
  have hcompl (c : Fin (2 ^ capBits)) :
      (if c.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
        1 - if c.val % 2 ^ capExp = 0 then 1 else 0 := by
    split_ifs <;> first | contradiction | norm_num
  simp_rw [hcompl, Finset.expect_sub_distrib, Fintype.expect_const,
    BallsToSlots.expect_fin_mod_two_pow_eq_zero hce]

private theorem bot_p_y_bounds [DecidableEq α] (hell : 10 ≤ ell) {bExp : ℕ}
    (hbExp_le : bExp ≤ 6 * ell) {S : Finset α} {x : α} (hx : x ∉ S)
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (hh2 : IsKWiseIndependentHash 3 h2) (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r))
    (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r)) (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    {y : α} (hy : y ∈ S) :
    ((2 : ℝ) ^ bExp - 2) / (2 : ℝ) ^ (6 * ell) ≤
      (𝔼 p, botBinInd bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y p) ∧
    (𝔼 p, botBinInd bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y p) ≤
      ((2 : ℝ) ^ bExp + 2) / (2 : ℝ) ^ (6 * ell) := by
  have : Nonempty Bot := hh2.nonempty
  set B : ℝ := (2 : ℝ) ^ bExp
  set K : ℝ := (2 : ℝ) ^ (6 * ell)
  have hb2 (b2 : Bot) :
      (B - 2) / K ≤ (𝔼 blks, botBinInd bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y (b2, blks)) ∧
      (𝔼 blks, botBinInd bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y (b2, blks)) ≤
        (if botS1Fn inPreOf uSlotOf h2 b2 y = botS1Fn inPreOf uSlotOf h2 b2 x then (1 : ℝ)
          else 0) + (B + 1) / K := by
    dsimp only [botBinInd]
    by_cases heq : botS1Fn inPreOf uSlotOf h2 b2 y = botS1Fn inPreOf uSlotOf h2 b2 x
    · simp only [heq, ↓reduceIte, Fintype.expect_const]
      have hBK : B ≤ K := pow_le_pow_right₀ one_le_two hbExp_le
      exact ⟨(div_le_one (by positivity)).mpr (by linarith),
        le_add_of_nonneg_right (by positivity)⟩
    · let emb2 : Fin 2 ↪ Fin (2 ^ (6 * ell)) :=
        ⟨fun j => if j = 0 then botS1Fn inPreOf uSlotOf h2 b2 x
          else botS1Fn inPreOf uSlotOf h2 b2 y,
         fun i j h => by fin_cases i <;> fin_cases j <;> grind⟩
      refine ⟨?_, ?_⟩
      · classical
        have : Nonempty (Fin 2 ↪ Fin (2 ^ (6 * ell))) := ⟨emb2⟩
        let Ev2 : Set (Fin 2 ↪ Fin (2 ^ (6 * ell))) :=
          {e | (e 0).val / 2 ^ bExp = (e 1).val / 2 ^ bExp}
        have habs := (abs_sub_le_iff.mp (abs_dens_nrIntra_sub_uniform_embedding_le hell h₀ h₁ h₂
          hh₀ hh₁ hh₂ ((Fintype.card_fin 2).le.trans (by decide)) emb2 Ev2)).2
        have hlo := (uniform_embedding_two_sameBin_bounds (m := 6 * ell) (e := bExp)
          (by omega) hbExp_le).1
        have htail : 1 / K ^ 3 ≤ 1 / K := one_div_le_one_div_of_le (by positivity)
          (le_self_pow₀ (one_le_pow₀ one_le_two) (by decide))
        rw [Fintype.expect_boole]
        refine le_trans ?_ ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens
          (s := {s : Fin 7 → NRBlockSeed Bot Bot Bot |
            (Equiv.refl (Fin 2)).embeddingCongr (nrComposedEquiv (6 * ell) 7
              (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb2 ∈ Ev2})
          fun blks hb => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.symm⟩))
        dsimp only [Ev2, B, K] at habs hlo htail ⊢
        linarith [habs, hlo, htail,
          show ((2 : ℝ) ^ bExp - 2) / (2 : ℝ) ^ (6 * ell) =
            (2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell) - 1 / (2 : ℝ) ^ (6 * ell) -
              1 / (2 : ℝ) ^ (6 * ell) by ring]
      · simp only [heq, ↓reduceIte, zero_add]
        exact bot_nr_pair_le hell hbExp_le hh₀ hh₁ hh₂ heq
  rw [Fintype.expect_prod_type]
  refine ⟨(Fintype.expect_const _).symm.le.trans (Finset.expect_le_expect fun b2 _ => (hb2 b2).1),
    (Finset.expect_le_expect fun b2 _ => (hb2 b2).2).trans ?_⟩
  rw [Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_boole]
  have hcoll := bot_s1_coll_le (Finset.mem_insert_self x S) (Finset.mem_insert_of_mem hy)
    (fun h => hx (h ▸ hy)) hinj_pair hh2
  linarith [hcoll, show 1 / K + (B + 1) / K = (B + 2) / K by ring]

private theorem bot_p_pair_le [DecidableEq α] (hell : 10 ≤ ell) {bExp : ℕ}
    (hbExp_le : bExp ≤ 6 * ell) (hB64 : (64 : ℝ) ≤ (2 : ℝ) ^ bExp) {S : Finset α} {x : α}
    (hx : x ∉ S) (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (hh2 : IsKWiseIndependentHash 3 h2) (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r))
    (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r)) (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne12 : y₁ ≠ y₂) :
    (𝔼 p, botBinInd bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y₁ p *
      botBinInd bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y₂ p) ≤
      (((2 : ℝ) ^ bExp) ^ 2 + 4 * (2 : ℝ) ^ bExp) / ((2 : ℝ) ^ (6 * ell)) ^ 2 := by
  have : Nonempty Bot := hh2.nonempty
  set B : ℝ := (2 : ℝ) ^ bExp
  set K : ℝ := (2 : ℝ) ^ (6 * ell)
  let s1 := botS1Fn inPreOf uSlotOf h2
  let π := botPiFn (6 * ell) h₀ h₁ h₂
  have hp0 : (0 : ℝ) ≤ (B + 1) / K := by positivity
  have ht0 : (0 : ℝ) ≤ (B ^ 2 + 1) / K ^ 2 := by positivity
  have hpt (b2 : Bot) :
      (𝔼 blks, botBinInd bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y₁ (b2, blks) *
        botBinInd bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y₂ (b2, blks)) ≤
      (if s1 b2 y₁ = s1 b2 x ∧ s1 b2 y₂ = s1 b2 x then 1 else 0) +
      ((B + 1) / K) * ((if s1 b2 y₁ = s1 b2 x then 1 else 0) +
        (if s1 b2 y₂ = s1 b2 x then 1 else 0) + (if s1 b2 y₁ = s1 b2 y₂ then 1 else 0)) +
      (B ^ 2 + 1) / K ^ 2 := by
    change (𝔼 blks, (if (π blks (s1 b2 y₁)).val / 2 ^ bExp = (π blks (s1 b2 x)).val / 2 ^ bExp
        then (1 : ℝ) else 0) * (if (π blks (s1 b2 y₂)).val / 2 ^ bExp =
          (π blks (s1 b2 x)).val / 2 ^ bExp then 1 else 0)) ≤ _
    by_cases h1 : s1 b2 y₁ = s1 b2 x <;> by_cases h2' : s1 b2 y₂ = s1 b2 x
    · simp only [h1, h2', and_self, ↓reduceIte, one_mul, Fintype.expect_const]
      linarith
    · simp only [h1, h2', Ne.symm h2', and_false, ↓reduceIte, one_mul, add_zero, mul_one, zero_add]
      linarith [bot_nr_pair_le (bExp := bExp) hell hbExp_le hh₀ hh₁ hh₂ h2']
    · simp only [h1, h2', false_and, ↓reduceIte, mul_one, zero_add, add_zero]
      linarith [bot_nr_pair_le (bExp := bExp) hell hbExp_le hh₀ hh₁ hh₂ h1]
    · by_cases h12 : s1 b2 y₁ = s1 b2 y₂
      · simp only [h12, h2', and_self, ↓reduceIte, boole_mul, ← ite_and, zero_add, mul_one]
        linarith [bot_nr_pair_le (bExp := bExp) hell hbExp_le hh₀ hh₁ hh₂ h2']
      · simp only [h1, h2', h12, and_self, ↓reduceIte, boole_mul, ← ite_and, add_zero, mul_zero,
          zero_add]
        let emb3 : Fin 3 ↪ Fin (2 ^ (6 * ell)) :=
          ⟨fun j => match j.val with | 0 => s1 b2 x | 1 => s1 b2 y₁ | _ => s1 b2 y₂,
           fun i j h => by fin_cases i <;> fin_cases j <;> grind⟩
        simpa only [Nat.add_one_sub_one, B, K, π] using
          bot_nr_sameBin_le hell hbExp_le (by decide) (by decide) hh₀ hh₁ hh₂ emb3 _
            (fun _ ⟨ha, hb⟩ j => by fin_cases j <;> first | rfl | exact ha | exact hb)
  rw [Fintype.expect_prod_type]
  refine (Finset.expect_le_expect fun b2 _ => hpt b2).trans ?_
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Fintype.expect_boole]
  have hx1 : y₁ ≠ x := fun h => hx (h ▸ hy₁)
  have hx2 : y₂ ≠ x := fun h => hx (h ▸ hy₂)
  have h4 : (dens {b2 : Bot | s1 b2 y₁ = s1 b2 x ∧ s1 b2 y₂ = s1 b2 x} : ℝ) ≤ 1 / K ^ 2 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Finset.card_pair hne12, K, s1] using
      bot_s1_forall_eq_le (T := {y₁, y₂}) (Finset.mem_insert_self x S)
        (Finset.insert_subset (Finset.mem_insert_of_mem hy₁)
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hy₂)))
        (by simp only [Finset.mem_insert, Finset.mem_singleton, hx1.symm, hx2.symm, or_self,
          not_false_eq_true]) (Finset.card_pair hne12).le hinj_pair hh2
  have hmul := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (bot_s1_coll_le (Finset.mem_insert_self x S) (Finset.mem_insert_of_mem hy₁) hx1 hinj_pair hh2)
    (bot_s1_coll_le (Finset.mem_insert_self x S) (Finset.mem_insert_of_mem hy₂) hx2 hinj_pair hh2))
    (bot_s1_coll_le (Finset.mem_insert_of_mem hy₂) (Finset.mem_insert_of_mem hy₁) hne12
      hinj_pair hh2)) hp0
  have hfin : (B ^ 2 + 3 * B + 5) / K ^ 2 ≤ (B ^ 2 + 4 * B) / K ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg K)
  linarith [h4, hmul, hfin, show 1 / K ^ 2 + (B + 1) / K * (1 / K + 1 / K + 1 / K) +
    (B ^ 2 + 1) / K ^ 2 = (B ^ 2 + 3 * B + 5) / K ^ 2 by ring]

private theorem bot_sat_dens_le [DecidableEq α] (hell : 10 ≤ ell) {S : Finset α}
    (hS_le : #S ≤ 2 ^ (6 * ell)) {x : α} (hx : x ∉ S)
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (hinj_cap : Set.InjOn capArgOf (S : Set α))
    (hh2 : IsKWiseIndependentHash 3 h2) (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r))
    (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r)) (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (hhCap : IsKWiseIndependentHash 2 hCap)
    (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth)
    (hLi1 : 1 ≤ Nat.iterLog (i.val + 2) (2 ^ (6 * ell))) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    (dens ({θ : Fin 23 → Bot | P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ} :
      Finset _) : ℝ) ≤ 12 / (2 : ℝ) ^ P.capExp i := by
  intro P hFull
  let A := botBinInd (P.binExp i.succ) inPreOf uSlotOf x h2 h₀ h₁ h₂
  let C (y : α) (b24 : Bot) : ℝ :=
    if (hCap b24 (capArgOf y)).val % 2 ^ P.capExp i ≠ 0 then 1 else 0
  let Z (y : α) (q : (Bot × (Fin 7 → NRBlockSeed Bot Bot Bot)) × Bot) : ℝ := C y q.2 * A y q.1
  set Q : ℝ := (2 : ℝ) ^ P.capExp i
  have hQ4 : (4 : ℝ) ≤ Q := (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
    (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left 2 hLi1))
  have hBQ3 : (2 : ℝ) ^ P.binExp i.succ = Q ^ 3 := by
    have hb : P.binExp i.succ = P.capExp i * 3 := by
      change (if i.val + 1 = 0 then 6 * ell else 6 * Nat.iterLog (i.val + 2) (2 ^ (6 * ell))) =
        2 * Nat.iterLog (i.val + 2) (2 ^ (6 * ell)) * 3
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      ring
    rw [hb, pow_mul]
  have hB64 : (64 : ℝ) ≤ (2 : ℝ) ^ P.binExp i.succ := hBQ3.symm ▸
    (by norm_num : (64 : ℝ) ≤ 4 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hQ4 3)
  have hq0 : 0 ≤ 1 - 1 / Q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hdens : dens {θ | P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ} =
      dens {q | Q ^ 3 ≤ ∑ y ∈ S, Z y q} := by
    rw [← Fintype.dens_filter_comp_equiv ((bot23Equiv Bot).trans (Equiv.prodAssoc _ _ _).symm)]
    refine congrArg dens (Finset.filter_congr fun θ _ => ?_)
    rw [← Nat.cast_le (α := ℝ), ← hBQ3]
    simp only [BallsToSlots.KickTree.Params.binSize, Nat.cast_pow, Nat.cast_ofNat,
      BallsToSlots.KickTree.Params.binLoad, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    refine Eq.to_iff (congrArg _ (Finset.sum_congr rfl fun y _ => ?_))
    simp only [Z, C, A, botBinInd, botPiFn, botS1Fn, boole_mul,
      BallsToSlots.KickTree.Params.InBin, BallsToSlots.KickTree.Params.binSize,
      ← not_lt (b := i.succ), ← Fin.val_fin_lt, Fin.val_succ, P.depthCap_lt_succ_iff,
      BallsToSlots.KickTree.Params.preferredSlot, BallsToSlots.KickTree.Params.capHash,
      hFull, botCubbyHash, P, Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.prodAssoc_symm_apply]
    exact (if_congr (and_comm.trans (and_congr_right' eq_comm)) rfl rfl).trans (ite_and ..)
  have hb_le := P.binExp_le_slotBits i.succ
  rw [hdens]
  refine indicator_sum_dens_ge_le (K := (2 : ℝ) ^ (6 * ell)) S Z (by positivity) hQ4
    (by exact_mod_cast hS_le) (fun _ _ _ => by
      dsimp only [Z, C, A, botBinInd]
      split_ifs <;> norm_num) (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ hne => ?_)
  · have hc1 : (𝔼 b24, C y b24) = 1 - 1 / Q := by
      simpa only [Finset.prod_singleton, Finset.card_singleton, pow_one, C, Q] using
        bot_expect_cap_prod (P.capExp_le_capBits i) hhCap {capArgOf y}
          ((Finset.card_singleton _).le.trans (by decide))
    rw [Fintype.expect_prod_type]
    simp_rw [Z, ← Finset.expect_mul, hc1, ← Finset.mul_expect, ← hBQ3]
    obtain ⟨hlo, hhi⟩ := bot_p_y_bounds hell hb_le hx hinj_pair hh2 hh₀ hh₁ hh₂ hy
    exact ⟨mul_le_mul_of_nonneg_left hlo hq0, mul_le_mul_of_nonneg_left hhi hq0⟩
  · classical
    have hcne : capArgOf y₁ ≠ capArgOf y₂ := fun h => hne (hinj_cap hy₁ hy₂ h)
    have hc2 : (𝔼 b24, C y₁ b24 * C y₂ b24) = (1 - 1 / Q) ^ 2 := by
      simpa only [Finset.prod_pair hcne, Finset.card_pair hcne, C, Q] using
        bot_expect_cap_prod (P.capExp_le_capBits i) hhCap {capArgOf y₁, capArgOf y₂}
          (Finset.card_pair hcne).le
    have hcomm (p) (b) : Z y₁ (p, b) * Z y₂ (p, b) = C y₁ b * C y₂ b * (A y₁ p * A y₂ p) :=
      mul_mul_mul_comm ..
    rw [Fintype.expect_prod_type]
    simp_rw [hcomm, ← Finset.expect_mul, hc2, ← Finset.mul_expect, ← hBQ3]
    exact mul_le_mul_of_nonneg_left
      (bot_p_pair_le hell hb_le hB64 hx hinj_pair hh2 hh₀ hh₁ hh₂ hy₁ hy₂ hne) (sq_nonneg _)

end BotProbe

/-- Core bottom-seed `snapshotProbeBound` expectation bound (`≤ 164 * max (iterLog (k' + 1) K) 1`)
for a single cubby under `3`-wise independent `Seed 2` (`h2`), `7` heterogeneous `(2, 3, 3)`-wise
independent NR blocks (`h₀, h₁, h₂`), and `2`-wise independent `Seed 24` (`hCap`). -/
theorem expect_cubbySnapshotProbeBound_bot_le {Bot α X₂ X₂₄ : Type*}
    [Fintype Bot] [DecidableEq α] {ell : ℕ} (hell : 10 ≤ ell) (k' : ℕ)
    {S : Finset α} (hS_le : #S ≤ 2 ^ (6 * ell)) {x : α} (hx : x ∉ S)
    (inPreOf : α → X₂) (uSlotOf : α → Fin (2 ^ (6 * ell)))
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (capArgOf : α → X₂₄) (hinj_cap : Set.InjOn capArgOf (S : Set α))
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell))) (hh2 : IsKWiseIndependentHash 3 h2)
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (hhCap : IsKWiseIndependentHash 2 hCap) :
    𝔼 θ : Fin 23 → Bot,
      ((BallsToSlots.KickTree.standardParams (6 * ell) k').snapshotProbeBound
        (botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap θ) S x : ℝ) ≤
      164 * (max (Nat.iterLog (k' + 1) (2 ^ (6 * ell))) 1 : ℝ) := by
  have : Nonempty Bot := hh2.nonempty
  let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
  let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
  refine (BallsToSlots.KickTree.expect_snapshotProbeBound_standardParams_of_dens_le (6 * ell) k'
    hFull S x (C := 12) (by norm_num)
    (fun i hLi1 => bot_sat_dens_le hell hS_le hx hinj_pair hinj_cap hh2 hh₀ hh₁ hh₂ hhCap i hLi1)
    fun i => ?_).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [← Fintype.expect_boole]
  have hpt (θ : Fin 23 → Bot) :
      (if (P.depthCap (hFull θ x)).val < i.val + 1 then (1 : ℝ) else 0) =
        if (hCap (θ ⟨22, by decide⟩) (capArgOf x)).val % 2 ^ P.capExp i = 0 then 1 else 0 := by
    refine if_congr ?_ rfl rfl
    rw [P.depthCap_lt_succ_iff]
    dsimp only [hFull, botCubbyHash, P, BallsToSlots.KickTree.Params.capHash]
    rw [Equiv.apply_symm_apply]
    rfl
  dsimp only [P] at hpt
  simp_rw [hpt]
  rw [Finset.expect_pi_eval (⟨22, by decide⟩ : Fin 23)
    (fun b24 => if (hCap b24 (capArgOf x)).val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0)]
  have h1 := hhCap.expect_prod (T := {capArgOf x}) ((Finset.card_singleton _).le.trans (by decide))
    (fun _ cVal => if cVal.val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0)
  simp only [Finset.prod_singleton] at h1
  rw [h1, BallsToSlots.expect_fin_mod_two_pow_eq_zero (P.capExp_le_capBits i)]

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
