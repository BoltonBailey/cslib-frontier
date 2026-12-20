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
import CslibFrontier.Foundations.Data.Finset.Expect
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

private theorem nrBlock_dist_le {Bot T : Type*} [Fintype Bot] [Fintype T] {ell : ℕ}
    (h₀ : Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hh₀ : IsKWiseIndependentHash 2 h₀) (hh₁ : IsKWiseIndependentHash 3 h₁)
    (hh₂ : IsKWiseIndependentHash 3 h₂) (hT : Fintype.card T ≤ 3)
    (y : T ↪ Fin (2 ^ (6 * ell))) :
    haveI : Nonempty Bot := hh₀.nonempty
    haveI : Nonempty (T ↪ Fin (2 ^ (6 * ell))) := ⟨y⟩
    dist (permTupleKernel (nrBlockSeedDist (6 * ell) h₀ h₁ h₂) y)
      (PMF.uniformOfFintype (T ↪ Fin (2 ^ (6 * ell)))) ≤ 9 / (2 ^ (3 * ell) : ℝ) := by
  have : Nonempty Bot := hh₀.nonempty
  have : Nonempty (T ↪ Fin (2 ^ (6 * ell))) := ⟨y⟩
  refine (dist_permTupleKernel_nrBlock_le hh₀ hh₁ hh₂ hT y).trans ?_
  rw [nrHalfLow_six_mul ell]
  have hc6 : Fintype.card T * (Fintype.card T - 1) ≤ 6 := by
    have : Fintype.card T ≤ 3 := hT
    interval_cases Fintype.card T <;> decide
  calc 3 * ((Fintype.card T * (Fintype.card T - 1) : ℕ) : ℝ) / (2 * (2 ^ (3 * ell) : ℝ))
      ≤ 3 * (6 : ℝ) / (2 * (2 ^ (3 * ell) : ℝ)) := by
        gcongr
        exact_mod_cast hc6
    _ = 9 / (2 ^ (3 * ell) : ℝ) := by ring

private theorem nrIntra_tail_calc {ell : ℕ} (hell : 10 ≤ ell) :
    (1 / 2 : ℝ) * (2 * (9 / (2 ^ (3 * ell) : ℝ))) ^ 7 ≤ 1 / ((2 ^ (6 * ell) : ℝ) ^ 3) := by
  have hpow21 : ((2 ^ (3 * ell) : ℝ) ^ 7) = (2 ^ (3 * ell) : ℝ) * ((2 ^ (6 * ell) : ℝ) ^ 3) := by
    norm_cast
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  have h18 : (18 : ℝ) ^ 7 ≤ 2 * (2 ^ (3 * ell) : ℝ) := by
    exact_mod_cast (by decide : (18 : ℕ) ^ 7 ≤ 2 * 2 ^ (3 * 10)).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos (by omega)))
  rw [show (2 : ℝ) * (9 / (2 ^ (3 * ell) : ℝ)) = 18 / (2 ^ (3 * ell) : ℝ) by ring, div_pow,
    hpow21, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show (0 : ℝ) < (2 ^ (6 * ell) : ℝ) ^ 3 by positivity]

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
  classical
  have : Nonempty Bot := (hh₀ ⟨0, by decide⟩).nonempty
  let ρs (r : Fin 7) : PMF (Equiv.Perm (Fin (2 ^ (6 * ell)))) :=
    nrBlockSeedDist (6 * ell) (h₀ r) (h₁ r) (h₂ r)
  have hblk (r : Fin 7) (y : T ↪ Fin (2 ^ (6 * ell))) :
      dist (permTupleKernel (ρs r) y) (PMF.uniformOfFintype (T ↪ Fin (2 ^ (6 * ell)))) ≤
        9 / (2 ^ (3 * ell) : ℝ) :=
    nrBlock_dist_le (h₀ r) (h₁ r) (h₂ r) (hh₀ r) (hh₁ r) (hh₂ r) hT y
  have hcomp := dist_permTupleKernel_composePermDist_le (by decide : 1 ≤ 7) ρs hblk emb
  let fEmb (s : Fin 7 → NRBlockSeed Bot Bot Bot) : T ↪ Fin (2 ^ (6 * ell)) :=
    (Equiv.refl T).embeddingCongr
      (nrComposedEquiv (6 * ell) 7
        (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb
  have hker_eq : permTupleKernel (composePermDist 7 ρs) emb =
      (PMF.uniformOfFintype (Fin 7 → NRBlockSeed Bot Bot Bot)).map fEmb := by
    dsimp only [ρs]
    rw [permTupleKernel_eq, composePermDist_nrBlockSeedDist_eq (6 * ell) 7 h₀ h₁ h₂,
      PMF.map_comp]
    rfl
  have hprob_eq : ((permTupleKernel (composePermDist 7 ρs) emb).toOuterMeasure E).toReal =
      (dens (@Finset.filter _ (fun s : Fin 7 → NRBlockSeed Bot Bot Bot =>
        (Equiv.refl T).embeddingCongr (nrComposedEquiv (6 * ell) 7
          (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb ∈ E)
        inst Finset.univ) : ℝ) := by
    rw [hker_eq, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal,
      nnratCast_dens]
    congr 3
    ext s
    simp [Set.mem_preimage, fEmb]
  have hdist_ev := PMF.abs_toOuterMeasure_toReal_sub_le_dist
    (permTupleKernel (composePermDist 7 ρs) emb) (PMF.uniformOfFintype _) E
  rw [hprob_eq] at hdist_ev
  exact hdist_ev.trans (hcomp.trans (nrIntra_tail_calc hell))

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

private theorem intraNREquiv_eq_salted {c U n_max : ℕ}
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (θ : KickSeedPrefix c U n_max 32) {f : Fin (SuccinctWhp.numBucketsWhp n_max)}
    {cl : Fin (cubbiesPerFac n_max)} :
    intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) =
      nrComposedEquiv (6 * Dynamic.logLogFactor n_max) 7 (nrBlocksSalted hkey θ f cl) := by
  let ell := Dynamic.logLogFactor n_max
  let pfx := f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)
  let sh := SuccinctWhp.bWhp n_max + cubbyExp n_max + 1
  have hlow := nrHalfLow_six_mul ell
  have hhigh := nrHalfHigh_six_mul ell
  unfold intraNREquiv
  refine congrArg (nrComposedEquiv (6 * ell) 7) (funext fun r => ?_)
  unfold intraNRBlocks nrBlocksSalted cubbyExp
  rw [NRBlockFuncs.mk.injEq]
  refine ⟨funext fun lo => Fin.ext ?_, funext fun hi => Fin.ext ?_,
    funext fun lo => Fin.ext ?_⟩
  · have h0 := evalSingleSeed_eq_evalSalted ⟨3 + 3 * r.val, by omega⟩ θ
      (Nat.two_pow_pos _)
      (nr_word_lt_w0Whp (f := f) (cl := cl) hkey (lo.isLt.trans_eq (congrArg (2 ^ ·) hlow)))
      (3 * ell)
    simpa only [ell, cubbyExp, hhigh, show ((0 : Fin 3) : ℕ) = 0 from rfl, Nat.add_zero] using h0
  · have h1 := evalSingleSeed_eq_evalSalted ⟨3 + 3 * r.val + 1, by omega⟩ θ
      (Nat.two_pow_pos _)
      (nr_word_lt_w0Whp (f := f) (cl := cl) hkey (hi.isLt.trans_eq (congrArg (2 ^ ·) hhigh)))
      (3 * ell)
    simpa only [ell, cubbyExp, hlow, show ((1 : Fin 3) : ℕ) = 1 from rfl] using h1
  · have h2e := evalSingleSeed_eq_evalSalted ⟨3 + 3 * r.val + 2, by omega⟩ θ
      (Nat.two_pow_pos _)
      (nr_word_lt_w0Whp (f := f) (cl := cl) hkey (lo.isLt.trans_eq (congrArg (2 ^ ·) hlow)))
      (3 * ell)
    simpa only [ell, cubbyExp, hhigh, show ((2 : Fin 3) : ℕ) = 2 from rfl] using h2e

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
  let hs5 := bkt_hs5 hth
  unfold cubbyKickHash
  congr 1
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp only
    rw [Nat.mod_eq_of_lt (valid_encodeKey hth θ u).2.2.2.1,
      encodeKey_sPref_eq_prePerm hth θ u, hfac, hcLoc,
      evalSingleSeed_eq_evalSalted 2 θ (Nat.two_pow_pos _)
        (inPre01Seed_lt hth hkey01 (θ 0) (θ 1) u) (cubbyExp n_max),
      intraNREquiv_eq_salted hkey θ]
    have hlt : uSlotOf n_max u ^^^
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
          (⟨0, Nat.two_pow_pos _⟩,
           ⟨inPre01Seed hs5 (θ 0) (θ 1) u,
            inPre01Seed_lt hth hkey01 (θ 0) (θ 1) u⟩)).val &&&
          (cubbySize n_max - 1)) < cubbySize n_max :=
      Nat.xor_lt_two_pow (uSlotOf_lt n_max u) (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))
    dsimp only [cubbySize] at hlt ⊢
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt hlt)
  · unfold evalAuxKey
    exact evalSingleSeed_eq_evalSalted 24 θ (Nat.two_pow_pos _) (toW0 u).isLt (cubbyCapBits k n_max)

/-! ### Section 3: Second-moment Chebyshev concentration for indicator sums -/

private theorem indicator_sum_expect_le {Ω α : Type*} [Fintype Ω]
    (S : Finset α) (Z : α → Ω → ℝ) {B K Q : ℝ} (hB64 : 64 ≤ B) (hK64 : 64 ≤ K)
    (hQ_ge1 : 1 ≤ Q) (hBQ_ge16 : 16 ≤ B / Q) (hS_K : (#S : ℝ) ≤ K)
    (p_y : α → ℝ) (hexp_Z : ∀ y ∈ S, (𝔼 ω : Ω, Z y ω) = (1 - 1 / Q) * p_y y)
    (hp_y_ub : ∀ y ∈ S, p_y y ≤ (B + 1) / K + 1 / K ^ 3) :
    (𝔼 ω : Ω, ∑ y ∈ S, Z y ω) ≤ B - (7 / 8 : ℝ) * (B / Q) := by
  have hK_pos : 0 < K := by linarith
  have hQ_pos : 0 < Q := by linarith
  let q_prob : ℝ := 1 - 1 / Q
  have hq_nn : 0 ≤ q_prob := sub_nonneg.mpr ((div_le_one hQ_pos).mpr hQ_ge1)
  have h1K2 : 1 / K ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  have hstep : (𝔼 ω : Ω, ∑ y ∈ S, Z y ω) ≤ B - B / Q + 2 :=
    calc (𝔼 ω : Ω, ∑ y ∈ S, Z y ω)
        = ∑ y ∈ S, 𝔼 ω : Ω, Z y ω := Finset.expect_sum_comm _ _ _
      _ ≤ ∑ _y ∈ S, q_prob * ((B + 1) / K + 1 / K ^ 3) := Finset.sum_le_sum fun y hy => by
            rw [hexp_Z y hy]
            gcongr
            exact hp_y_ub y hy
      _ = (#S : ℝ) * (q_prob * ((B + 1) / K + 1 / K ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ K * (q_prob * ((B + 1) / K + 1 / K ^ 3)) := by gcongr
      _ = q_prob * (B + 1 + 1 / K ^ 2) := by field_simp
      _ ≤ q_prob * (B + 2) := mul_le_mul_of_nonneg_left (by linarith) hq_nn
      _ = B - B / Q + 2 - 2 / Q := by
            dsimp only [q_prob]
            ring
      _ ≤ B - B / Q + 2 := by linarith [show (0 : ℝ) ≤ 2 / Q by positivity]
  linarith

private theorem cov_term_off_diag_le {B K q_prob p1 p2 p12 : ℝ} (hB64 : 64 ≤ B) (hK64 : 64 ≤ K)
    (hq_nn : 0 ≤ q_prob) (hq_le1 : q_prob ≤ 1)
    (hp1_lo : B / K - 1 / K - 1 / K ^ 3 ≤ p1) (hp2_lo : B / K - 1 / K - 1 / K ^ 3 ≤ p2)
    (hpp_ub : p12 ≤ (B / K) ^ 2 + 4 * B / K ^ 2) :
    q_prob ^ 2 * p12 - (q_prob * p1) * (q_prob * p2) ≤ 7 * B / K ^ 2 := by
  have hK_pos : 0 < K := by linarith
  have hlo_pos : 0 ≤ B / K - 1 / K - 1 / K ^ 3 := by
    rw [show B / K - 1 / K - 1 / K ^ 3 = ((B - 1) * K ^ 2 - 1) / K ^ 3 by field_simp]
    exact div_nonneg (by nlinarith) (by positivity)
  have hprod_lo : B ^ 2 / K ^ 2 - 3 * B / K ^ 2 ≤ p1 * p2 := by
    have hsq_le : (B / K - 1 / K - 1 / K ^ 3) ^ 2 ≤ p1 * p2 := by
      rw [sq]
      exact mul_le_mul hp1_lo hp2_lo hlo_pos (hlo_pos.trans hp1_lo)
    refine le_trans ?_ hsq_le
    have hhalf : 2 / K ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hexp_sq :
        (B / K - 1 / K - 1 / K ^ 3) ^ 2 =
          B ^ 2 / K ^ 2 - (2 + 2 / K ^ 2) * (B / K ^ 2) + (1 / K + 1 / K ^ 3) ^ 2 := by
      field_simp
      ring
    have h3_le : (2 + 2 / K ^ 2) * (B / K ^ 2) ≤ 3 * B / K ^ 2 := by
      rw [mul_div_assoc]
      gcongr
      linarith
    nlinarith [sq_nonneg (1 / K + 1 / K ^ 3)]
  rw [div_pow B K 2] at hpp_ub
  have hdiff : p12 - p1 * p2 ≤ 7 * B / K ^ 2 := by
    linarith [show 4 * B / K ^ 2 + 3 * B / K ^ 2 = 7 * B / K ^ 2 by ring]
  rw [show q_prob ^ 2 * p12 - (q_prob * p1) * (q_prob * p2) = q_prob ^ 2 * (p12 - p1 * p2) by ring]
  by_cases hpos_d : 0 ≤ p12 - p1 * p2
  · exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hq_nn hq_le1) hpos_d).trans (by linarith)
  · have : q_prob ^ 2 * (p12 - p1 * p2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hpos_d)
    linarith [show (0 : ℝ) ≤ 7 * B / K ^ 2 by positivity]

private theorem indicator_sum_var_le {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset α) (Z : α → Ω → ℝ) {B K Q : ℝ} (hB64 : 64 ≤ B) (hK64 : 64 ≤ K)
    (hQ_ge1 : 1 ≤ Q) (hS_K : (#S : ℝ) ≤ K) (p_y : α → ℝ) (p_pair : α → α → ℝ)
    (hZ_sq : ∀ y ∈ S, ∀ ω : Ω, Z y ω * Z y ω = Z y ω) (hp_nn : ∀ y ∈ S, 0 ≤ p_y y)
    (hexp_Z : ∀ y ∈ S, (𝔼 ω : Ω, Z y ω) = (1 - 1 / Q) * p_y y)
    (hexp_Z_pair : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ →
      (𝔼 ω : Ω, Z y₁ ω * Z y₂ ω) = (1 - 1 / Q) ^ 2 * p_pair y₁ y₂)
    (hp_y_bounds : ∀ y ∈ S, B / K - 1 / K - 1 / K ^ 3 ≤ p_y y ∧ p_y y ≤ (B + 1) / K + 1 / K ^ 3)
    (hp_pair_le : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → p_pair y₁ y₂ ≤ (B / K) ^ 2 + 4 * B / K ^ 2) :
    (𝔼 ω : Ω, (∑ y ∈ S, Z y ω - 𝔼 q, ∑ y ∈ S, Z y q) ^ 2) ≤ 9 * B := by
  classical
  have hK_pos : 0 < K := by linarith
  have hQ_pos : 0 < Q := by linarith
  let q_prob : ℝ := 1 - 1 / Q
  have hq_nn : 0 ≤ q_prob := sub_nonneg.mpr ((div_le_one hQ_pos).mpr hQ_ge1)
  have hq_le1 : q_prob ≤ 1 := by
    dsimp only [q_prob]
    linarith [show (0 : ℝ) < 1 / Q by positivity]
  have h1K2 : 1 / K ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  have hexpand (ω : Ω) : (∑ y ∈ S, Z y ω - 𝔼 q, ∑ y ∈ S, Z y q) ^ 2 =
      ∑ y₁ ∈ S, ∑ y₂ ∈ S, (Z y₁ ω - 𝔼 q, Z y₁ q) * (Z y₂ ω - 𝔼 q, Z y₂ q) := by
    rw [Finset.expect_sum_comm Finset.univ S (fun q y => Z y q), ← Finset.sum_sub_distrib, sq,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun y₁ _ => Finset.mul_sum _ _ _
  simp_rw [hexpand, Finset.expect_sum_comm]
  have hterm_cov (y₁ : α) (hy₁ : y₁ ∈ S) (y₂ : α) (hy₂ : y₂ ∈ S) :
      (𝔼 ω : Ω, (Z y₁ ω - 𝔼 q, Z y₁ q) * (Z y₂ ω - 𝔼 q, Z y₂ q)) ≤
        if y₁ = y₂ then ((B + 1) / K + 1 / K ^ 3) else 7 * B / K ^ 2 := by
    have hcov : (𝔼 ω : Ω, (Z y₁ ω - 𝔼 q, Z y₁ q) * (Z y₂ ω - 𝔼 q, Z y₂ q)) =
        (𝔼 ω, Z y₁ ω * Z y₂ ω) - (𝔼 q, Z y₁ q) * (𝔼 q, Z y₂ q) := by
      simp_rw [sub_mul, mul_sub, Finset.expect_sub_distrib, Fintype.expect_const,
        ← Finset.mul_expect, ← Finset.expect_mul]
      ring
    rw [hcov]
    split_ifs with heq12
    · subst heq12
      simp_rw [hZ_sq y₁ hy₁]
      have hexp1 : 𝔼 ω, Z y₁ ω ≤ (B + 1) / K + 1 / K ^ 3 := by
        rw [hexp_Z y₁ hy₁]
        exact (mul_le_mul_of_nonneg_right hq_le1 (hp_nn y₁ hy₁)).trans
          ((one_mul _).trans_le (hp_y_bounds y₁ hy₁).2)
      linarith [mul_self_nonneg (𝔼 q, Z y₁ q)]
    · rw [hexp_Z_pair y₁ hy₁ y₂ hy₂ heq12, hexp_Z y₁ hy₁, hexp_Z y₂ hy₂]
      exact cov_term_off_diag_le hB64 hK64 hq_nn hq_le1 (hp_y_bounds y₁ hy₁).1
        (hp_y_bounds y₂ hy₂).1 (hp_pair_le y₁ hy₁ y₂ hy₂ heq12)
  have hrow (y₁ : α) (hy₁ : y₁ ∈ S) :
      (∑ y₂ ∈ S, 𝔼 ω : Ω, (Z y₁ ω - 𝔼 q, Z y₁ q) * (Z y₂ ω - 𝔼 q, Z y₂ q)) ≤
        (B + 1) / K + 1 / K ^ 3 + K * (7 * B / K ^ 2) := by
    refine (Finset.sum_le_sum fun y₂ hy₂ => hterm_cov y₁ hy₁ y₂ hy₂).trans ?_
    rw [← Finset.add_sum_erase S _ hy₁]
    simp only [↓reduceIte]
    rw [Finset.sum_congr rfl fun y₂ hy₂ =>
        ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hy₂).1.symm,
      Finset.sum_const, nsmul_eq_mul]
    have hc : (#(S.erase y₁) : ℝ) ≤ K := (Nat.cast_le.mpr Finset.card_erase_le).trans hS_K
    gcongr
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hmul_K : (#S : ℝ) * (((B + 1) / K + 1 / K ^ 3) + K * (7 * B / K ^ 2)) ≤
      K * (((B + 1) / K + 1 / K ^ 3) + K * (7 * B / K ^ 2)) := by gcongr
  have heq : K * (((B + 1) / K + 1 / K ^ 3) + K * (7 * B / K ^ 2)) =
      B + 1 + 1 / K ^ 2 + 7 * B := by field_simp
  linarith

private theorem indicator_sum_dens_ge_le {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset α) (Z : α → Ω → ℝ) {B K Q : ℝ} (hB64 : 64 ≤ B) (hK64 : 64 ≤ K)
    (hQ_ge1 : 1 ≤ Q) (hBQ_ge16 : 16 ≤ B / Q) (hS_K : (#S : ℝ) ≤ K)
    (p_y : α → ℝ) (p_pair : α → α → ℝ)
    (hZ_sq : ∀ y ∈ S, ∀ ω : Ω, Z y ω * Z y ω = Z y ω) (hp_nn : ∀ y ∈ S, 0 ≤ p_y y)
    (hexp_Z : ∀ y ∈ S, (𝔼 ω : Ω, Z y ω) = (1 - 1 / Q) * p_y y)
    (hexp_Z_pair : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ →
      (𝔼 ω : Ω, Z y₁ ω * Z y₂ ω) = (1 - 1 / Q) ^ 2 * p_pair y₁ y₂)
    (hp_y_bounds : ∀ y ∈ S, B / K - 1 / K - 1 / K ^ 3 ≤ p_y y ∧ p_y y ≤ (B + 1) / K + 1 / K ^ 3)
    (hp_pair_le : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → p_pair y₁ y₂ ≤ (B / K) ^ 2 + 4 * B / K ^ 2)
    [inst : DecidablePred (fun ω : Ω => B ≤ ∑ y ∈ S, Z y ω)] :
    (dens ({ω : Ω | B ≤ ∑ y ∈ S, Z y ω} : Finset Ω) : ℝ) ≤ 12 * Q ^ 2 / B := by
  classical
  have hB_pos : 0 < B := by linarith
  have hQ_pos : 0 < Q := by linarith
  let X_sum (ω : Ω) : ℝ := ∑ y ∈ S, Z y ω
  let μ_X : ℝ := 𝔼 ω : Ω, X_sum ω
  have hμ_le := indicator_sum_expect_le S Z hB64 hK64 hQ_ge1 hBQ_ge16 hS_K p_y hexp_Z
    (fun y hy => (hp_y_bounds y hy).2)
  have hvar_le := indicator_sum_var_le S Z hB64 hK64 hQ_ge1 hS_K p_y p_pair hZ_sq hp_nn hexp_Z
    hexp_Z_pair hp_y_bounds hp_pair_le
  let Δ_gap : ℝ := (7 / 8 : ℝ) * (B / Q)
  have hΔ_pos : 0 < Δ_gap := by positivity
  have hmarkov := Fintype.mul_dens_filter_le_expect
    (f := fun ω : Ω => (X_sum ω - μ_X) ^ 2) (fun _ => sq_nonneg _) (Δ_gap ^ 2)
  have hsub_ev : (@Finset.filter Ω _ inst Finset.univ) ⊆
      ({ω : Ω | Δ_gap ^ 2 ≤ (X_sum ω - μ_X) ^ 2} : Finset Ω) := by
    intro ω hω
    rw [Finset.mem_filter] at hω ⊢
    refine ⟨Finset.mem_univ _, pow_le_pow_left₀ hΔ_pos.le ?_ 2⟩
    dsimp only [Δ_gap, X_sum]
    linarith [hω.2, hμ_le]
  have hdens_sub : (dens (@Finset.filter Ω _ inst Finset.univ) : ℝ) ≤
      (dens ({ω : Ω | Δ_gap ^ 2 ≤ (X_sum ω - μ_X) ^ 2} : Finset Ω) : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsub_ev
  have hcheb : (dens (@Finset.filter Ω _ inst Finset.univ) : ℝ) ≤ 9 * B / Δ_gap ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left hdens_sub (by positivity)).trans (hmarkov.trans hvar_le)
  refine hcheb.trans ?_
  dsimp only [Δ_gap]
  rw [div_le_div_iff₀ (by positivity) hB_pos,
    show 12 * Q ^ 2 * ((7 / 8 : ℝ) * (B / Q)) ^ 2 = (588 / 64 : ℝ) * B ^ 2 by
      field_simp
      ring]
  nlinarith [sq_nonneg B]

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

private theorem botS1Fn_eq_of_inPreOf_eq {Bot α X₂ : Type*} {m₀ : ℕ}
    {inPreOf : α → X₂} {uSlotOf : α → Fin (2 ^ m₀)} {h2 : Bot → X₂ → Fin (2 ^ m₀)} {b2 : Bot}
    {a b : α} (heq : botS1Fn inPreOf uSlotOf h2 b2 a = botS1Fn inPreOf uSlotOf h2 b2 b)
    (hinp : inPreOf a = inPreOf b) : uSlotOf a = uSlotOf b := by
  have hv := congrArg (fun x : Fin (2 ^ m₀) => x.val ^^^ (h2 b2 (inPreOf b)).val) heq
  dsimp only [botS1Fn] at hv
  rw [hinp, Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_zero] at hv
  exact Fin.ext hv

private theorem botS1Fn_eq_iff {Bot α X₂ : Type*} {m₀ : ℕ}
    {inPreOf : α → X₂} {uSlotOf : α → Fin (2 ^ m₀)} {h2 : Bot → X₂ → Fin (2 ^ m₀)} {b2 : Bot}
    {x y : α} {v₀ : Fin (2 ^ m₀)} (hx : h2 b2 (inPreOf x) = v₀) :
    botS1Fn inPreOf uSlotOf h2 b2 y = botS1Fn inPreOf uSlotOf h2 b2 x ↔
      h2 b2 (inPreOf y) = ⟨(uSlotOf y).val ^^^ ((uSlotOf x).val ^^^ v₀.val),
        Nat.xor_lt_two_pow (uSlotOf y).isLt (Nat.xor_lt_two_pow (uSlotOf x).isLt v₀.isLt)⟩ := by
  have hva : (h2 b2 (inPreOf x)).val = v₀.val := congrArg Fin.val hx
  simp only [botS1Fn, Fin.ext_iff, hva]
  constructor <;> intro heq <;>
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using
      congrArg ((uSlotOf y).val ^^^ ·) heq

private theorem bot_s1_coll_le {Bot α X₂ : Type*} [Fintype Bot] [DecidableEq α] {m₀ : ℕ}
    {S : Finset α} {x : α} {inPreOf : α → X₂} {uSlotOf : α → Fin (2 ^ m₀)}
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    {h2 : Bot → X₂ → Fin (2 ^ m₀)} (hh2 : IsKWiseIndependentHash 3 h2)
    {a b : α} (ha : a ∈ insert x S) (hb : b ∈ insert x S) (hne : a ≠ b) :
    (dens ({b2 : Bot | botS1Fn inPreOf uSlotOf h2 b2 a =
      botS1Fn inPreOf uSlotOf h2 b2 b} : Finset Bot) : ℝ) ≤ 1 / (2 ^ m₀ : ℝ) := by
  classical
  have : Nonempty Bot := hh2.nonempty
  by_cases hinp : inPreOf a = inPreOf b
  · have hemp : ({b2 : Bot | botS1Fn inPreOf uSlotOf h2 b2 a =
        botS1Fn inPreOf uSlotOf h2 b2 b} : Finset Bot) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun b2 hmem => hne
        (hinj_pair a ha b hb hinp (botS1Fn_eq_of_inPreOf_eq (Finset.mem_filter.mp hmem).2 hinp))
    rw [hemp, Finset.dens_empty, NNRat.cast_zero]
    positivity
  · refine dens_le_of_hash_fiber (hh2.mono (by decide : 1 + 1 ≤ 3)) (inPreOf a) _
      fun v₀ _ hind1 => ?_
    let zb : {z : X₂ // z ≠ inPreOf a} := ⟨inPreOf b, Ne.symm hinp⟩
    rw [← Fintype.expect_boole]
    have hpt (θf : {b2 : Bot // h2 b2 (inPreOf a) = v₀}) :
        (if botS1Fn inPreOf uSlotOf h2 θf.val a =
            botS1Fn inPreOf uSlotOf h2 θf.val b then (1 : ℝ) else 0) =
          if h2 θf.val zb.val = ⟨(uSlotOf b).val ^^^ ((uSlotOf a).val ^^^ v₀.val),
            Nat.xor_lt_two_pow (uSlotOf b).isLt
              (Nat.xor_lt_two_pow (uSlotOf a).isLt v₀.isLt)⟩ then 1 else 0 :=
      if_congr (eq_comm.trans (botS1Fn_eq_iff θf.property)) rfl rfl
    simp_rw [hpt]
    have h1 := hind1.expect_prod (T := {zb}) (by simp)
      (fun _ v => if v = ⟨(uSlotOf b).val ^^^ ((uSlotOf a).val ^^^ v₀.val),
        Nat.xor_lt_two_pow (uSlotOf b).isLt
          (Nat.xor_lt_two_pow (uSlotOf a).isLt v₀.isLt)⟩ then (1 : ℝ) else 0)
    simp only [Finset.prod_singleton] at h1
    rw [h1, Fintype.expect_ite_eq']
    simp

private theorem bot_s1_allEq_le {Bot α X₂ : Type*} [Fintype Bot] [DecidableEq α] {m₀ : ℕ}
    {S : Finset α} {x : α} (hx : x ∉ S) {inPreOf : α → X₂} {uSlotOf : α → Fin (2 ^ m₀)}
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    {h2 : Bot → X₂ → Fin (2 ^ m₀)} (hh2 : IsKWiseIndependentHash 3 h2)
    {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne12 : y₁ ≠ y₂) :
    (dens ({b2 : Bot | botS1Fn inPreOf uSlotOf h2 b2 y₁ = botS1Fn inPreOf uSlotOf h2 b2 x ∧
      botS1Fn inPreOf uSlotOf h2 b2 y₂ = botS1Fn inPreOf uSlotOf h2 b2 x} :
      Finset Bot) : ℝ) ≤ 1 / (2 ^ m₀ : ℝ) ^ 2 := by
  classical
  have : Nonempty Bot := hh2.nonempty
  by_cases hdist_inp : inPreOf x ≠ inPreOf y₁ ∧ inPreOf x ≠ inPreOf y₂ ∧ inPreOf y₁ ≠ inPreOf y₂
  · obtain ⟨hxy1, hxy2, hy12⟩ := hdist_inp
    refine dens_le_of_hash_fiber hh2 (inPreOf x) _ fun v₀ _ hind2 => ?_
    let z1 : {z : X₂ // z ≠ inPreOf x} := ⟨inPreOf y₁, hxy1.symm⟩
    let z2 : {z : X₂ // z ≠ inPreOf x} := ⟨inPreOf y₂, hxy2.symm⟩
    have hz12 : z1 ≠ z2 := fun h => hy12 (Subtype.mk.inj h)
    let tgt (y : α) : Fin (2 ^ m₀) :=
      ⟨(uSlotOf y).val ^^^ ((uSlotOf x).val ^^^ v₀.val),
       Nat.xor_lt_two_pow (uSlotOf y).isLt (Nat.xor_lt_two_pow (uSlotOf x).isLt v₀.isLt)⟩
    have hpt (θf : {b2 : Bot // h2 b2 (inPreOf x) = v₀}) :
        (if botS1Fn inPreOf uSlotOf h2 θf.val y₁ = botS1Fn inPreOf uSlotOf h2 θf.val x ∧
            botS1Fn inPreOf uSlotOf h2 θf.val y₂ = botS1Fn inPreOf uSlotOf h2 θf.val x then
            (1 : ℝ) else 0) =
          (if h2 θf.val z1.val = tgt y₁ then (1 : ℝ) else 0) *
          (if h2 θf.val z2.val = tgt y₂ then 1 else 0) := by
      by_cases c1 : h2 θf.val z1.val = tgt y₁ <;>
        by_cases c2 : h2 θf.val z2.val = tgt y₂ <;>
        simp [botS1Fn_eq_iff θf.property, z1, z2, tgt, c1, c2]
    rw [← Fintype.expect_boole]
    simp_rw [hpt]
    have hprod2 := hind2.expect_prod (T := {z1, z2}) (by rw [Finset.card_pair hz12])
      (fun z v => if z = z1 then (if v = tgt y₁ then (1 : ℝ) else 0)
        else (if v = tgt y₂ then 1 else 0))
    have hne21 : (z2 = z1) = False := propext ⟨hz12.symm, False.elim⟩
    simp only [Finset.prod_pair hz12, hne21, ↓reduceIte] at hprod2
    rw [hprod2, Fintype.expect_ite_eq', Fintype.expect_ite_eq']
    simp [NNRat.smul_def, sq]
  · have hemp : ({b2 : Bot | botS1Fn inPreOf uSlotOf h2 b2 y₁ =
          botS1Fn inPreOf uSlotOf h2 b2 x ∧
        botS1Fn inPreOf uSlotOf h2 b2 y₂ = botS1Fn inPreOf uSlotOf h2 b2 x} :
        Finset Bot) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b2 hmem => by
      obtain ⟨_, heq1, heq2⟩ := Finset.mem_filter.mp hmem
      exact hdist_inp
        ⟨fun h => hx (hinj_pair y₁ (Finset.mem_insert_of_mem hy₁) x
          (Finset.mem_insert_self x S) h.symm (botS1Fn_eq_of_inPreOf_eq heq1 h.symm) ▸ hy₁),
         fun h => hx (hinj_pair y₂ (Finset.mem_insert_of_mem hy₂) x
          (Finset.mem_insert_self x S) h.symm (botS1Fn_eq_of_inPreOf_eq heq2 h.symm) ▸ hy₂),
         fun h => hne12 (hinj_pair y₁ (Finset.mem_insert_of_mem hy₁) y₂
          (Finset.mem_insert_of_mem hy₂) h (botS1Fn_eq_of_inPreOf_eq (heq1.trans heq2.symm) h))⟩
    rw [hemp, Finset.dens_empty, NNRat.cast_zero]
    positivity

variable {Bot α X₂ X₂₄ : Type*} [Fintype Bot] {ell k' : ℕ}
variable {inPreOf : α → X₂} {uSlotOf : α → Fin (2 ^ (6 * ell))} {capArgOf : α → X₂₄}
variable {h2 : Bot → X₂ → Fin (2 ^ (6 * ell))}
variable {h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell))}
variable {h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell))}
variable {h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell))}
variable {hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits)}

private theorem bot_cap_fail_dens_eq (hhCap : IsKWiseIndependentHash 2 hCap)
    (x : α) (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    (dens ({θ : Fin 23 → Bot | (P.depthCap (hFull θ x)).val < i.val + 1} : Finset _) : ℝ) =
      1 / (2 : ℝ) ^ P.capExp i := by
  classical
  have : Nonempty Bot := hhCap.nonempty
  intro P hFull
  rw [← Fintype.expect_boole]
  have hpt2 (θ : Fin 23 → Bot) :
      (if (P.depthCap (hFull θ x)).val < i.val + 1 then (1 : ℝ) else 0) =
        if (hCap (bot23Equiv Bot θ).2.2 (capArgOf x)).val % 2 ^ P.capExp i = 0 then 1 else 0 := by
    refine if_congr ?_ rfl rfl
    dsimp only [hFull, botCubbyHash]
    rw [P.depthCap_lt_succ_iff]
    dsimp only [P, BallsToSlots.KickTree.Params.capHash]
    rw [Equiv.apply_symm_apply]
  simp_rw [hpt2]
  rw [Fintype.expect_equiv (bot23Equiv Bot) _
      (fun p => if (hCap p.2.2 (capArgOf x)).val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0)
      (fun _ => rfl),
    Fintype.expect_comp_snd (fun q : (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot =>
      if (hCap q.2 (capArgOf x)).val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0),
    Fintype.expect_comp_snd (fun b24 : Bot =>
      if (hCap b24 (capArgOf x)).val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0)]
  have h1w := (hhCap.mono (by decide : 1 ≤ 2)).expect_prod (T := {capArgOf x}) (by simp)
    (fun _ cVal => if cVal.val % 2 ^ P.capExp i = 0 then (1 : ℝ) else 0)
  simp only [Finset.prod_singleton] at h1w
  rw [h1w, BallsToSlots.expect_fin_mod_two_pow_eq_zero (P.capExp_le_capBits i)]

private theorem bot_nr_pair_bounds (hell : 10 ≤ ell) {bExp : ℕ} (hbExp_le : bExp ≤ 6 * ell)
    (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r)) (u v : Fin (2 ^ (6 * ell))) (hne : u ≠ v) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    (B : ℝ) / (K : ℝ) - 1 / (K : ℝ) - 1 / (K : ℝ) ^ 3 ≤
      (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
        (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B =
          (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B} : Finset _) : ℝ) ∧
    (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
        (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B =
          (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B} : Finset _) : ℝ) ≤
      (B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3 := by
  classical
  intro K B
  let emb2 : Fin 2 ↪ Fin (2 ^ (6 * ell)) :=
    { toFun := fun j => if j = 0 then u else v
      inj' := fun j₁ j₂ hj => by fin_cases j₁ <;> fin_cases j₂ <;> grind }
  let Ev2 : Set (Fin 2 ↪ Fin (2 ^ (6 * ell))) := {e | (e 0).val / B = (e 1).val / B}
  have habs := abs_dens_nrIntra_sub_uniform_embedding_le hell h₀ h₁ h₂ hh₀ hh₁ hh₂
    (by simp) emb2 Ev2
  have : Nonempty (Fin 2 ↪ Fin (2 ^ (6 * ell))) := ⟨emb2⟩
  have hub := uniform_embedding_two_sameBin_bounds (m := 6 * ell) (e := bExp) (by omega) hbExp_le
  have heq_d : (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
      (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B =
        (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B} : Finset _) : ℝ) =
      (dens ({s : Fin 7 → NRBlockSeed Bot Bot Bot |
        (Equiv.refl (Fin 2)).embeddingCongr
          (nrComposedEquiv (6 * ell) 7
            (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb2 ∈ Ev2} :
        Finset _) : ℝ) := by
    congr 2
  rw [heq_d]
  obtain ⟨hlo_abs, hhi_abs⟩ := abs_sub_le_iff.mp habs
  dsimp only [K, B, Ev2] at hub hlo_abs hhi_abs ⊢
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨by linarith [hlo_abs, hub.1], by linarith [hhi_abs, hub.2]⟩

private theorem bot_nr_triple_le (hell : 10 ≤ ell) {bExp : ℕ} (hbExp_le : bExp ≤ 6 * ell)
    (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (u v w : Fin (2 ^ (6 * ell))) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
        (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B = (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B ∧
        (botPiFn (6 * ell) h₀ h₁ h₂ blks w).val / B =
          (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B} : Finset _) : ℝ) ≤
      ((B : ℝ) / (K : ℝ)) ^ 2 + 1 / (K : ℝ) ^ 3 := by
  classical
  intro K B
  let emb3 : Fin 3 ↪ Fin (2 ^ (6 * ell)) :=
    { toFun := fun j => match j.val with | 0 => u | 1 => v | _ => w
      inj' := fun j₁ j₂ hj => by
        fin_cases j₁ <;> fin_cases j₂
        all_goals
          dsimp only at hj
          first
          | rfl
          | exact absurd hj huv
          | exact absurd hj huw
          | exact absurd hj hvw
          | exact absurd hj.symm huv
          | exact absurd hj.symm huw
          | exact absurd hj.symm hvw }
  let Ev3 : Set (Fin 3 ↪ Fin (2 ^ (6 * ell))) :=
    {e | ∀ j : Fin 3, (e j).val / B = (e ⟨0, by decide⟩).val / B}
  have habs := abs_dens_nrIntra_sub_uniform_embedding_le hell h₀ h₁ h₂ hh₀ hh₁ hh₂
    (by simp) emb3 Ev3
  have h3m : 3 ≤ 2 ^ (6 * ell) :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by omega))
  have : Nonempty (Fin 3 ↪ Fin (2 ^ (6 * ell))) := ⟨emb3⟩
  have hub_ev : ((PMF.uniformOfFintype (Fin 3 ↪ Fin (2 ^ (6 * ell)))).toOuterMeasure Ev3).toReal ≤
      ((2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell)) ^ 2 := by
    dsimp only [B, Ev3]
    simpa only [show (3 - 1 : ℕ) = 2 from rfl] using
      uniform_embedding_sameBin_le (t := 3) (m := 6 * ell) (e := bExp) (by decide) h3m hbExp_le
  have heq_d : (dens ({blks : Fin 7 → NRBlockSeed Bot Bot Bot |
      (botPiFn (6 * ell) h₀ h₁ h₂ blks v).val / B =
        (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B ∧
      (botPiFn (6 * ell) h₀ h₁ h₂ blks w).val / B =
        (botPiFn (6 * ell) h₀ h₁ h₂ blks u).val / B} : Finset _) : ℝ) =
      (dens ({s : Fin 7 → NRBlockSeed Bot Bot Bot |
        (Equiv.refl (Fin 3)).embeddingCongr
          (nrComposedEquiv (6 * ell) 7
            (fun r => ⟨h₀ r (s r).s₀, h₁ r (s r).s₁, h₂ r (s r).s₂⟩)) emb3 ∈ Ev3} :
        Finset _) : ℝ) := by
    refine congrArg (fun s : Finset _ => (dens s : ℝ)) (Finset.filter_congr fun blks _ => ?_)
    change _ ↔ ∀ j : Fin 3, ((botPiFn (6 * ell) h₀ h₁ h₂ blks) (emb3 j)).val / B =
      ((botPiFn (6 * ell) h₀ h₁ h₂ blks) (emb3 ⟨0, by decide⟩)).val / B
    refine ⟨fun ⟨h1, h2⟩ j => by fin_cases j <;> first | rfl | exact h1 | exact h2, fun h => ?_⟩
    have h1 := h ⟨1, by decide⟩
    have h2 := h ⟨2, by decide⟩
    dsimp only [emb3] at h1 h2
    exact ⟨h1, h2⟩
  rw [heq_d]
  dsimp only [K, B]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  linarith [hub_ev, (abs_sub_le_iff.mp habs).1]

private noncomputable def botPY (bExp : ℕ) (inPreOf : α → X₂)
    (uSlotOf : α → Fin (2 ^ (6 * ell))) (x : α) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (y : α) : ℝ :=
  𝔼 p12 : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot),
    if (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 y)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 x)).val /
        2 ^ bExp then (1 : ℝ) else 0

private noncomputable def botPPair (bExp : ℕ) (inPreOf : α → X₂)
    (uSlotOf : α → Fin (2 ^ (6 * ell))) (x : α) (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (y₁ y₂ : α) : ℝ :=
  𝔼 p12 : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot),
    if (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 y₁)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 x)).val /
        2 ^ bExp ∧
      (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 y₂)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 x)).val /
        2 ^ bExp then (1 : ℝ) else 0

private theorem bot_p_y_bounds [DecidableEq α] (hell : 10 ≤ ell) {bExp : ℕ}
    (hbExp_le : bExp ≤ 6 * ell) {S : Finset α} {x : α} (hx : x ∉ S)
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (hh2 : IsKWiseIndependentHash 3 h2) (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r))
    (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r)) (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    {y : α} (hy : y ∈ S) :
    ((2 : ℝ) ^ bExp) / (2 : ℝ) ^ (6 * ell) - 1 / (2 : ℝ) ^ (6 * ell) -
        1 / ((2 : ℝ) ^ (6 * ell)) ^ 3 ≤
      botPY bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y ∧
    botPY bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y ≤
      ((2 : ℝ) ^ bExp + 1) / (2 : ℝ) ^ (6 * ell) + 1 / ((2 : ℝ) ^ (6 * ell)) ^ 3 := by
  have hBot := hh2.nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) := ⟨⟨hBot.some, hBot.some, hBot.some⟩⟩
  have hb2 (b2 : Bot) :
      ((2 : ℝ) ^ bExp) / (2 : ℝ) ^ (6 * ell) - 1 / (2 : ℝ) ^ (6 * ell) -
          1 / ((2 : ℝ) ^ (6 * ell)) ^ 3 ≤
        (𝔼 blks : Fin 7 → NRBlockSeed Bot Bot Bot,
          if (botPiFn (6 * ell) h₀ h₁ h₂ blks (botS1Fn inPreOf uSlotOf h2 b2 y)).val / 2 ^ bExp =
            (botPiFn (6 * ell) h₀ h₁ h₂ blks (botS1Fn inPreOf uSlotOf h2 b2 x)).val / 2 ^ bExp
            then (1 : ℝ) else 0) ∧
      (𝔼 blks : Fin 7 → NRBlockSeed Bot Bot Bot,
          if (botPiFn (6 * ell) h₀ h₁ h₂ blks (botS1Fn inPreOf uSlotOf h2 b2 y)).val / 2 ^ bExp =
            (botPiFn (6 * ell) h₀ h₁ h₂ blks (botS1Fn inPreOf uSlotOf h2 b2 x)).val / 2 ^ bExp
            then (1 : ℝ) else 0) ≤
        (if botS1Fn inPreOf uSlotOf h2 b2 y = botS1Fn inPreOf uSlotOf h2 b2 x then (1 : ℝ)
          else 0) + (((2 : ℝ) ^ bExp) / (2 : ℝ) ^ (6 * ell) + 1 / ((2 : ℝ) ^ (6 * ell)) ^ 3) := by
    by_cases heq_s1 : botS1Fn inPreOf uSlotOf h2 b2 y = botS1Fn inPreOf uSlotOf h2 b2 x
    · simp only [heq_s1, ↓reduceIte, Fintype.expect_const]
      have hBK1 : (2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.pow_le_pow_right two_pos hbExp_le)
      have hpos1 : (0 : ℝ) < 1 / (2 : ℝ) ^ (6 * ell) := by positivity
      have hpos3 : (0 : ℝ) < 1 / ((2 : ℝ) ^ (6 * ell)) ^ 3 := by positivity
      exact ⟨by linarith, le_add_of_nonneg_right (by positivity)⟩
    · simp only [heq_s1, ↓reduceIte, zero_add, Fintype.expect_boole]
      have hbd := bot_nr_pair_bounds hell hbExp_le hh₀ hh₁ hh₂
        (botS1Fn inPreOf uSlotOf h2 b2 y) (botS1Fn inPreOf uSlotOf h2 b2 x) heq_s1
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbd
  dsimp only [botPY]
  rw [Fintype.expect_prod_type]
  refine ⟨(Fintype.expect_const _).symm.le.trans (Finset.expect_le_expect fun b2 _ => (hb2 b2).1),
    (Finset.expect_le_expect fun b2 _ => (hb2 b2).2).trans ?_⟩
  rw [Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_boole]
  have hcoll : (dens ({i : Bot | botS1Fn inPreOf uSlotOf h2 i y =
      botS1Fn inPreOf uSlotOf h2 i x} : Finset Bot) : ℝ) ≤ 1 / (2 : ℝ) ^ (6 * ell) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      bot_s1_coll_le hinj_pair hh2 (Finset.mem_insert_of_mem hy)
        (Finset.mem_insert_self x S) (fun h => hx (h ▸ hy))
  have hsplit : ((2 : ℝ) ^ bExp + 1) / (2 : ℝ) ^ (6 * ell) =
      (2 : ℝ) ^ bExp / (2 : ℝ) ^ (6 * ell) + 1 / (2 : ℝ) ^ (6 * ell) := by ring
  linarith [hcoll, hsplit]

private theorem bot_p_pair_pt_b2 (hell : 10 ≤ ell) {bExp : ℕ} (hbExp_le : bExp ≤ 6 * ell)
    (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r)) (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r))
    (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r)) (x y₁ y₂ : α) (b2 : Bot) :
    let K : ℕ := 2 ^ (6 * ell)
    let B : ℕ := 2 ^ bExp
    let s1Fn := botS1Fn inPreOf uSlotOf h2
    let πFn := botPiFn (6 * ell) h₀ h₁ h₂
    (𝔼 blks : Fin 7 → NRBlockSeed Bot Bot Bot,
      if (πFn blks (s1Fn b2 y₁)).val / B = (πFn blks (s1Fn b2 x)).val / B ∧
         (πFn blks (s1Fn b2 y₂)).val / B = (πFn blks (s1Fn b2 x)).val / B then (1 : ℝ) else 0) ≤
      (if s1Fn b2 y₁ = s1Fn b2 x ∧ s1Fn b2 y₂ = s1Fn b2 x then 1 else 0) +
      ((B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3) *
        ((if s1Fn b2 y₁ = s1Fn b2 x then 1 else 0) + (if s1Fn b2 y₂ = s1Fn b2 x then 1 else 0) +
         (if s1Fn b2 y₁ = s1Fn b2 y₂ then 1 else 0)) +
      (((B : ℝ) / (K : ℝ)) ^ 2 + 1 / (K : ℝ) ^ 3) := by
  have : Nonempty Bot := (hh₀ ⟨0, by decide⟩).nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) :=
    ⟨⟨Classical.arbitrary Bot, Classical.arbitrary Bot, Classical.arbitrary Bot⟩⟩
  intro K B s1Fn πFn
  have hub_prob : (0 : ℝ) ≤ (B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3 := by positivity
  have hub_tri : (0 : ℝ) ≤ ((B : ℝ) / (K : ℝ)) ^ 2 + 1 / (K : ℝ) ^ 3 := by positivity
  by_cases hall : s1Fn b2 y₁ = s1Fn b2 x ∧ s1Fn b2 y₂ = s1Fn b2 x
  · simp only [hall.1, hall.2, and_self, ↓reduceIte, Fintype.expect_const]
    have hsum_ind : (0 : ℝ) ≤ 1 + 1 + (if s1Fn b2 y₁ = s1Fn b2 y₂ then 1 else 0) := by
      split_ifs <;> norm_num
    nlinarith [mul_nonneg hub_prob hsum_ind, hub_tri]
  · simp only [hall, ↓reduceIte, zero_add]
    by_cases hany : s1Fn b2 y₁ = s1Fn b2 x ∨ s1Fn b2 y₂ = s1Fn b2 x ∨ s1Fn b2 y₁ = s1Fn b2 y₂
    · have hind_ge1 : (1 : ℝ) ≤ (if s1Fn b2 y₁ = s1Fn b2 x then 1 else 0) +
          (if s1Fn b2 y₂ = s1Fn b2 x then 1 else 0) +
          (if s1Fn b2 y₁ = s1Fn b2 y₂ then 1 else 0) := by
        rcases hany with h | h | h <;> simp only [h, ↓reduceIte] <;> split_ifs <;> norm_num
      let cSlot : Fin K := if s1Fn b2 y₁ ≠ s1Fn b2 x then s1Fn b2 y₁ else s1Fn b2 y₂
      have hc_ne : cSlot ≠ s1Fn b2 x := by
        dsimp only [cSlot]
        split_ifs with hne1
        · exact hne1
        · exact fun heq2 => hall ⟨not_ne_iff.mp hne1, heq2⟩
      have hle_c : (𝔼 blks : Fin 7 → NRBlockSeed Bot Bot Bot,
          if (πFn blks (s1Fn b2 y₁)).val / B = (πFn blks (s1Fn b2 x)).val / B ∧
             (πFn blks (s1Fn b2 y₂)).val / B = (πFn blks (s1Fn b2 x)).val / B then (1 : ℝ) else 0) ≤
          (B : ℝ) / (K : ℝ) + 1 / (K : ℝ) ^ 3 := by
        refine (Finset.expect_le_expect (g := fun blks =>
            if (πFn blks cSlot).val / B = (πFn blks (s1Fn b2 x)).val / B then (1 : ℝ)
            else 0) fun blks _ => ?_).trans ?_
        · split_ifs with hboth hc_ok
          · exact le_rfl
          · exfalso
            apply hc_ok
            dsimp only [cSlot]
            split_ifs
            exacts [hboth.1, hboth.2]
          · norm_num
          · exact le_rfl
        · rw [Fintype.expect_boole]
          exact (bot_nr_pair_bounds hell hbExp_le hh₀ hh₁ hh₂ cSlot (s1Fn b2 x) hc_ne).2
      nlinarith [hle_c, hind_ge1, hub_prob, hub_tri]
    · push Not at hany
      obtain ⟨hne1x, hne2x, hne12_s1⟩ := hany
      simp only [hne1x, hne2x, hne12_s1, ↓reduceIte, add_zero, mul_zero, zero_add,
        Fintype.expect_boole]
      exact bot_nr_triple_le hell hbExp_le hh₀ hh₁ hh₂
        (s1Fn b2 x) (s1Fn b2 y₁) (s1Fn b2 y₂) hne1x.symm hne2x.symm hne12_s1

private theorem bot_p_pair_le [DecidableEq α] (hell : 10 ≤ ell) {bExp : ℕ}
    (hbExp_le : bExp ≤ 6 * ell) (hB64 : 64 ≤ 2 ^ bExp) {S : Finset α} {x : α} (hx : x ∉ S)
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (hh2 : IsKWiseIndependentHash 3 h2) (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r))
    (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r)) (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne12 : y₁ ≠ y₂) :
    botPPair bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y₁ y₂ ≤
      (((2 : ℝ) ^ bExp) / (2 : ℝ) ^ (6 * ell)) ^ 2 +
        4 * (2 : ℝ) ^ bExp / ((2 : ℝ) ^ (6 * ell)) ^ 2 := by
  have hBot := hh2.nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) := ⟨⟨hBot.some, hBot.some, hBot.some⟩⟩
  dsimp only [botPPair]
  rw [Fintype.expect_prod_type]
  refine (Finset.expect_le_expect fun b2 _ =>
    bot_p_pair_pt_b2 hell hbExp_le hh₀ hh₁ hh₂ x y₁ y₂ b2).trans ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, Finset.expect_add_distrib, Finset.expect_add_distrib,
    Fintype.expect_boole, Fintype.expect_boole, Fintype.expect_boole, Fintype.expect_boole]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  set B : ℝ := (2 : ℝ) ^ bExp
  set K : ℝ := (2 : ℝ) ^ (6 * ell)
  have hcoll {a b : α} (ha : a ∈ insert x S) (hb : b ∈ insert x S) (hne : a ≠ b) :
      (dens {i : Bot | botS1Fn inPreOf uSlotOf h2 i a =
        botS1Fn inPreOf uSlotOf h2 i b} : ℝ) ≤ 1 / K := by
    simpa only [K, Nat.cast_pow, Nat.cast_ofNat] using bot_s1_coll_le hinj_pair hh2 ha hb hne
  have h1 := hcoll (Finset.mem_insert_of_mem hy₁) (Finset.mem_insert_self x S)
    (fun h => hx (h ▸ hy₁))
  have h2' := hcoll (Finset.mem_insert_of_mem hy₂) (Finset.mem_insert_self x S)
    (fun h => hx (h ▸ hy₂))
  have h3 := hcoll (Finset.mem_insert_of_mem hy₁) (Finset.mem_insert_of_mem hy₂) hne12
  have h4 : (dens {i : Bot | botS1Fn inPreOf uSlotOf h2 i y₁ = botS1Fn inPreOf uSlotOf h2 i x ∧
      botS1Fn inPreOf uSlotOf h2 i y₂ = botS1Fn inPreOf uSlotOf h2 i x} : ℝ) ≤ 1 / K ^ 2 := by
    simpa only [K, Nat.cast_pow, Nat.cast_ofNat] using
      bot_s1_allEq_le hx hinj_pair hh2 hy₁ hy₂ hne12
  have hK64 : (64 : ℝ) ≤ K := by
    dsimp only [K]
    exact_mod_cast hB64.trans (Nat.pow_le_pow_right two_pos hbExp_le)
  have hB64_r : (64 : ℝ) ≤ B := by
    dsimp only [B]
    exact_mod_cast hB64
  have hsmall : 1 / K ^ 2 + 1 / K ^ 3 + 3 / K ^ 4 ≤ B / K ^ 2 := by
    rw [show 1 / K ^ 2 + 1 / K ^ 3 + 3 / K ^ 4 = (K ^ 2 + K + 3) / K ^ 4 by field_simp,
      show B / K ^ 2 = (B * K ^ 2) / K ^ 4 by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hmul : (B / K + 1 / K ^ 3) * ((dens {i : Bot | botS1Fn inPreOf uSlotOf h2 i y₁ =
        botS1Fn inPreOf uSlotOf h2 i x} : ℝ) +
      (dens {i : Bot | botS1Fn inPreOf uSlotOf h2 i y₂ = botS1Fn inPreOf uSlotOf h2 i x} : ℝ) +
      (dens {i : Bot | botS1Fn inPreOf uSlotOf h2 i y₁ = botS1Fn inPreOf uSlotOf h2 i y₂} : ℝ)) ≤
      3 * B / K ^ 2 + 3 / K ^ 4 :=
    calc _ ≤ (B / K + 1 / K ^ 3) * (3 / K) := by
            gcongr
            linarith [show 1 / K + 1 / K + 1 / K = 3 / K by ring]
      _ = 3 * B / K ^ 2 + 3 / K ^ 4 := by field_simp
  linarith [show 3 * B / K ^ 2 + B / K ^ 2 = 4 * B / K ^ 2 by ring]

private theorem bot_cap_one_eq {capBits capExp : ℕ} (hce_le : capExp ≤ capBits)
    (hCap : Bot → X₂₄ → Fin (2 ^ capBits)) (hhCap : IsKWiseIndependentHash 2 hCap) (y : α) :
    (𝔼 b24 : Bot, if (hCap b24 (capArgOf y)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
      1 - 1 / (2 ^ capExp : ℝ) := by
  classical
  have h1 := (hhCap.mono (by decide : 1 ≤ 2)).expect_prod (T := {capArgOf y}) (by simp)
    (fun _ cVal => if cVal.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0)
  simp only [Finset.prod_singleton] at h1
  rw [h1]
  have hcompl (cVal : Fin (2 ^ capBits)) :
      (if cVal.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
        1 - if cVal.val % 2 ^ capExp = 0 then 1 else 0 := by
    by_cases hc : cVal.val % 2 ^ capExp = 0 <;> simp [hc]
  simp_rw [hcompl, Finset.expect_sub_distrib, Fintype.expect_const,
    BallsToSlots.expect_fin_mod_two_pow_eq_zero hce_le]

private theorem bot_cap_two_eq {capBits capExp : ℕ} (hce_le : capExp ≤ capBits)
    {S : Finset α} (hinj_cap : Set.InjOn capArgOf (S : Set α))
    (hCap : Bot → X₂₄ → Fin (2 ^ capBits)) (hhCap : IsKWiseIndependentHash 2 hCap)
    {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne12 : y₁ ≠ y₂) :
    (𝔼 b24 : Bot, if (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
        (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
      (1 - 1 / (2 ^ capExp : ℝ)) ^ 2 := by
  classical
  have hc_ne : capArgOf y₁ ≠ capArgOf y₂ := fun h =>
    hne12 (hinj_cap (Finset.mem_coe.mpr hy₁) (Finset.mem_coe.mpr hy₂) h)
  have hpt (b24 : Bot) :
      (if (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
          (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) =
        (if (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 then 1 else 0) *
        (if (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then 1 else 0) := by
    by_cases c1 : (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 <;>
      by_cases c2 : (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 <;> simp [c1, c2]
  simp_rw [hpt]
  have h2w := hhCap.expect_prod (T := {capArgOf y₁, capArgOf y₂}) (by rw [Finset.card_pair hc_ne])
    (fun _ cVal => if cVal.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0)
  simp only [Finset.prod_pair hc_ne] at h2w
  rw [h2w]
  have h1 := (hhCap.mono (by decide : 1 ≤ 2)).expect_prod (T := {capArgOf y₁}) (by simp)
    (fun _ cVal => if cVal.val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0)
  simp only [Finset.prod_singleton] at h1
  rw [← h1, bot_cap_one_eq hce_le hCap hhCap y₁, sq]

private def botZInd (capExp bExp : ℕ) (inPreOf : α → X₂)
    (uSlotOf : α → Fin (2 ^ (6 * ell))) (capArgOf : α → X₂₄) (x : α)
    (h2 : Bot → X₂ → Fin (2 ^ (6 * ell)))
    (h₀ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (h₁ : Fin 7 → Bot → Fin (2 ^ nrHalfHigh (6 * ell)) → Fin (2 ^ nrHalfLow (6 * ell)))
    (h₂ : Fin 7 → Bot → Fin (2 ^ nrHalfLow (6 * ell)) → Fin (2 ^ nrHalfHigh (6 * ell)))
    (hCap : Bot → X₂₄ → Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits))
    (y : α) (p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot) : ℝ :=
  if (botPiFn (6 * ell) h₀ h₁ h₂ p.2.1 (botS1Fn inPreOf uSlotOf h2 p.1 y)).val /
        2 ^ bExp =
      (botPiFn (6 * ell) h₀ h₁ h₂ p.2.1 (botS1Fn inPreOf uSlotOf h2 p.1 x)).val /
        2 ^ bExp ∧
      (hCap p.2.2 (capArgOf y)).val % 2 ^ capExp ≠ 0 then 1 else 0

private theorem bot_exp_Z_eq [Nonempty Bot] (capExp bExp : ℕ)
    (hce_le : capExp ≤ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits)
    (x : α) (hhCap : IsKWiseIndependentHash 2 hCap) (y : α) :
    (𝔼 p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot,
      botZInd capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y p) =
      (1 - 1 / (2 ^ capExp : ℝ)) * botPY bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y := by
  have : Nonempty (NRBlockSeed Bot Bot Bot) :=
    ⟨⟨Classical.arbitrary Bot, Classical.arbitrary Bot, Classical.arbitrary Bot⟩⟩
  have hpt (p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot) :
      botZInd capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y p =
        (if (botPiFn (6 * ell) h₀ h₁ h₂ p.2.1 (botS1Fn inPreOf uSlotOf h2 p.1 y)).val /
            2 ^ bExp =
          (botPiFn (6 * ell) h₀ h₁ h₂ p.2.1 (botS1Fn inPreOf uSlotOf h2 p.1 x)).val /
            2 ^ bExp then (1 : ℝ) else 0) *
        (if (hCap p.2.2 (capArgOf y)).val % 2 ^ capExp ≠ 0 then 1 else 0) := by
    dsimp only [botZInd]
    split_ifs <;> simp_all
  rw [Fintype.expect_equiv (Equiv.prodAssoc _ _ _).symm _ (fun q =>
      (if (botPiFn (6 * ell) h₀ h₁ h₂ q.1.2 (botS1Fn inPreOf uSlotOf h2 q.1.1 y)).val /
          2 ^ bExp =
        (botPiFn (6 * ell) h₀ h₁ h₂ q.1.2 (botS1Fn inPreOf uSlotOf h2 q.1.1 x)).val /
          2 ^ bExp then (1 : ℝ) else 0) *
      (if (hCap q.2 (capArgOf y)).val % 2 ^ capExp ≠ 0 then 1 else 0)) hpt,
    Fintype.expect_prod_type]
  have hinner (q : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot)) :
      (𝔼 b24 : Bot,
        (if (botPiFn (6 * ell) h₀ h₁ h₂ q.2 (botS1Fn inPreOf uSlotOf h2 q.1 y)).val /
            2 ^ bExp =
          (botPiFn (6 * ell) h₀ h₁ h₂ q.2 (botS1Fn inPreOf uSlotOf h2 q.1 x)).val /
            2 ^ bExp then (1 : ℝ) else 0) *
        (if (hCap b24 (capArgOf y)).val % 2 ^ capExp ≠ 0 then 1 else 0)) =
      (1 - 1 / (2 ^ capExp : ℝ)) *
        (if (botPiFn (6 * ell) h₀ h₁ h₂ q.2 (botS1Fn inPreOf uSlotOf h2 q.1 y)).val /
            2 ^ bExp =
          (botPiFn (6 * ell) h₀ h₁ h₂ q.2 (botS1Fn inPreOf uSlotOf h2 q.1 x)).val /
            2 ^ bExp then (1 : ℝ) else 0) := by
    rw [← Finset.mul_expect, bot_cap_one_eq hce_le hCap hhCap y, mul_comm]
  simp_rw [hinner, ← Finset.mul_expect]
  rfl

private theorem bot_exp_Z_pair_eq [Nonempty Bot] (capExp bExp : ℕ)
    (hce_le : capExp ≤ (BallsToSlots.KickTree.standardParams (6 * ell) k').capBits)
    (x : α) {S : Finset α} (hinj_cap : Set.InjOn capArgOf (S : Set α))
    (hhCap : IsKWiseIndependentHash 2 hCap) {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S)
    (hne12 : y₁ ≠ y₂) :
    (𝔼 p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot,
      botZInd capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y₁ p *
      botZInd capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y₂ p) =
      (1 - 1 / (2 ^ capExp : ℝ)) ^ 2 * botPPair bExp inPreOf uSlotOf x h2 h₀ h₁ h₂ y₁ y₂ := by
  have : Nonempty (NRBlockSeed Bot Bot Bot) :=
    ⟨⟨Classical.arbitrary Bot, Classical.arbitrary Bot, Classical.arbitrary Bot⟩⟩
  let indPair (p12 : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot)) : ℝ :=
    if (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 y₁)).val / 2 ^ bExp =
        (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 x)).val / 2 ^ bExp ∧
        (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 y₂)).val / 2 ^ bExp =
        (botPiFn (6 * ell) h₀ h₁ h₂ p12.2 (botS1Fn inPreOf uSlotOf h2 p12.1 x)).val / 2 ^ bExp
      then 1 else 0
  have hsplit (p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot) :
      botZInd capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y₁ p *
      botZInd capExp bExp inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap y₂ p =
        (if (hCap p.2.2 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
            (hCap p.2.2 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) *
        indPair (p.1, p.2.1) := by
    dsimp only [botZInd, indPair]
    split_ifs <;> simp_all
  rw [Fintype.expect_equiv (Equiv.prodAssoc _ _ _).symm _ (fun q =>
      (if (hCap q.2 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
          (hCap q.2 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) *
      indPair q.1) hsplit, Fintype.expect_prod_type]
  have hinner (q : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot)) :
      (𝔼 b24 : Bot,
        (if (hCap b24 (capArgOf y₁)).val % 2 ^ capExp ≠ 0 ∧
            (hCap b24 (capArgOf y₂)).val % 2 ^ capExp ≠ 0 then (1 : ℝ) else 0) * indPair q) =
      (1 - 1 / (2 ^ capExp : ℝ)) ^ 2 * indPair q := by
    rw [← Finset.expect_mul, bot_cap_two_eq hce_le hinj_cap hCap hhCap hy₁ hy₂ hne12]
  simp_rw [hinner, ← Finset.mul_expect]
  rfl

private theorem bot_sat_dens_eq (S : Finset α) (x : α)
    (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    let Z := botZInd (P.capExp i) (P.binExp i.succ) inPreOf uSlotOf capArgOf x
      h2 h₀ h₁ h₂ hCap
    (dens ({θ : Fin 23 → Bot | P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ} :
      Finset _) : ℝ) =
      (dens ({p : Bot × (Fin 7 → NRBlockSeed Bot Bot Bot) × Bot |
        (2 ^ P.binExp i.succ : ℝ) ≤ ∑ y ∈ S, Z y p} : Finset _) : ℝ) := by
  classical
  intro P hFull Z
  have hsum_eq (θ : Fin 23 → Bot) :
      (P.binLoad (hFull θ) S (hFull θ x) i.succ : ℝ) = ∑ y ∈ S, Z y (bot23Equiv Bot θ) := by
    unfold BallsToSlots.KickTree.Params.binLoad
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
    rcases h_eq : bot23Equiv Bot θ with ⟨b2, blks, b24⟩
    have hslot_eq (a : α) : P.preferredSlot (hFull θ a) = botPiFn (6 * ell) h₀ h₁ h₂ blks
        (botS1Fn inPreOf uSlotOf h2 b2 a) := by
      dsimp only [hFull, botCubbyHash, P, BallsToSlots.KickTree.Params.preferredSlot]
      rw [Equiv.apply_symm_apply, h_eq]
      rfl
    have hcap_iff : i.succ ≤ P.depthCap (hFull θ y) ↔
        (hCap b24 (capArgOf y)).val % 2 ^ P.capExp i ≠ 0 := by
      rw [← not_lt, ← Fin.val_fin_lt, Fin.val_succ, P.depthCap_lt_succ_iff]
      dsimp only [hFull, botCubbyHash, P, BallsToSlots.KickTree.Params.capHash]
      rw [Equiv.apply_symm_apply, h_eq]
    dsimp only [BallsToSlots.KickTree.Params.InBin, Z, botZInd]
    rw [show P.binSize i.succ = 2 ^ P.binExp i.succ from rfl, hslot_eq y, hslot_eq x, hcap_iff]
    exact and_congr_left' eq_comm
  rw [← Fintype.expect_boole, ← Fintype.expect_boole]
  have hpt (θ : Fin 23 → Bot) :
      (if P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ then (1 : ℝ) else 0) =
        if (2 ^ P.binExp i.succ : ℝ) ≤ ∑ y ∈ S, Z y (bot23Equiv Bot θ) then 1 else 0 := by
    refine if_congr ?_ rfl rfl
    rw [show P.binSize i.succ = 2 ^ P.binExp i.succ from rfl, ← Nat.cast_le (α := ℝ), hsum_eq θ]
    push_cast
    rfl
  simp_rw [hpt]
  convert Fintype.expect_equiv (bot23Equiv Bot) _
    (fun p => if (2 ^ P.binExp i.succ : ℝ) ≤ ∑ y ∈ S, Z y p then (1 : ℝ) else 0) (fun _ => rfl)

private theorem bot_sat_dens_le [DecidableEq α] {e_i : ℕ} (hell : 10 ≤ ell) {S : Finset α}
    (hS_le : #S ≤ 2 ^ (6 * ell)) (hLi_ge1 : 1 ≤ e_i) {x : α} (hx : x ∉ S)
    (hinj_pair : ∀ a ∈ insert x S, ∀ b ∈ insert x S,
      inPreOf a = inPreOf b → uSlotOf a = uSlotOf b → a = b)
    (hinj_cap : Set.InjOn capArgOf (S : Set α))
    (hh2 : IsKWiseIndependentHash 3 h2) (hh₀ : ∀ r, IsKWiseIndependentHash 2 (h₀ r))
    (hh₁ : ∀ r, IsKWiseIndependentHash 3 (h₁ r)) (hh₂ : ∀ r, IsKWiseIndependentHash 3 (h₂ r))
    (hhCap : IsKWiseIndependentHash 2 hCap)
    (i : Fin (BallsToSlots.KickTree.standardParams (6 * ell) k').depth)
    (hce : (BallsToSlots.KickTree.standardParams (6 * ell) k').capExp i = 2 * e_i)
    (hbExp_raw : (BallsToSlots.KickTree.standardParams (6 * ell) k').binExp i.succ = 6 * e_i) :
    let P := BallsToSlots.KickTree.standardParams (6 * ell) k'
    let hFull := botCubbyHash ell k' inPreOf uSlotOf capArgOf h2 h₀ h₁ h₂ hCap
    (dens ({θ : Fin 23 → Bot | P.binSize i.succ ≤ P.binLoad (hFull θ) S (hFull θ x) i.succ} :
      Finset _) : ℝ) ≤ 12 / (2 : ℝ) ^ (2 * e_i) := by
  classical
  have hBot := hh2.nonempty
  have : Nonempty (NRBlockSeed Bot Bot Bot) := ⟨⟨hBot.some, hBot.some, hBot.some⟩⟩
  intro P hFull
  have hB_ge64 : 64 ≤ 2 ^ P.binExp i.succ :=
    (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos (hbExp_raw ▸ by omega))
  have hK_ge64 : 64 ≤ 2 ^ (6 * ell) :=
    hB_ge64.trans (Nat.pow_le_pow_right two_pos (P.binExp_le_slotBits i.succ))
  have hBQ : (16 : ℝ) ≤ (2 ^ P.binExp i.succ : ℝ) / (2 ^ P.capExp i : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (by
      rw [hbExp_raw, hce]
      calc 16 * 2 ^ (2 * e_i) = 2 ^ 4 * 2 ^ (2 * e_i) := rfl
        _ ≤ 2 ^ (4 * e_i) * 2 ^ (2 * e_i) := by
            gcongr
            omega
        _ = 2 ^ (6 * e_i) := by
            rw [← Nat.pow_add]
            congr 1
            omega)
  rw [bot_sat_dens_eq S x i]
  refine (indicator_sum_dens_ge_le S
    (botZInd (P.capExp i) (P.binExp i.succ) inPreOf uSlotOf capArgOf x h2 h₀ h₁ h₂ hCap)
    (B := (2 : ℝ) ^ P.binExp i.succ) (K := (2 : ℝ) ^ (6 * ell)) (Q := (2 : ℝ) ^ P.capExp i)
    (by exact_mod_cast hB_ge64) (by exact_mod_cast hK_ge64)
    (by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ P.capExp i))
    hBQ (by exact_mod_cast hS_le)
    (botPY (P.binExp i.succ) inPreOf uSlotOf x h2 h₀ h₁ h₂)
    (botPPair (P.binExp i.succ) inPreOf uSlotOf x h2 h₀ h₁ h₂)
    (fun y _ p => by
      dsimp only [botZInd]
      split_ifs <;> norm_num)
    (fun y _ => Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num)
    (fun y _ => bot_exp_Z_eq (P.capExp i) (P.binExp i.succ)
      (P.capExp_le_capBits i) x hhCap y)
    (fun y₁ hy₁ y₂ hy₂ hne => bot_exp_Z_pair_eq (P.capExp i) (P.binExp i.succ)
      (P.capExp_le_capBits i) x hinj_cap hhCap hy₁ hy₂ hne)
    (fun y hy => bot_p_y_bounds hell (P.binExp_le_slotBits i.succ) hx hinj_pair hh2 hh₀ hh₁ hh₂ hy)
    (fun y₁ hy₁ y₂ hy₂ hne => bot_p_pair_le hell (P.binExp_le_slotBits i.succ) hB_ge64 hx
      hinj_pair hh2 hh₀ hh₁ hh₂ hy₁ hy₂ hne)).trans_eq ?_
  have hp_ne : (2 : ℝ) ^ (2 * e_i) ≠ 0 := by positivity
  simp only [P, hbExp_raw, hce]
  rw [show 6 * e_i = (2 * e_i) * 3 by omega, pow_mul (2 : ℝ) (2 * e_i) 3, pow_mul]
  generalize (2 : ℝ) ^ (2 * e_i) = X at hp_ne ⊢
  field_simp [hp_ne]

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
    (fun i hLi1 => by
      have hb : (BallsToSlots.KickTree.standardParams (6 * ell) k').binExp i.succ =
          6 * Nat.iterLog (i.val + 2) (2 ^ (6 * ell)) := by
        rw [show (BallsToSlots.KickTree.standardParams (6 * ell) k').binExp i.succ =
          if i.succ.val = 0 then 6 * ell else
            6 * Nat.iterLog (i.succ.val + 1) (2 ^ (6 * ell)) from rfl]
        simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hsub := bot_sat_dens_le (e_i := Nat.iterLog (i.val + 2) (2 ^ (6 * ell)))
        hell hS_le hLi1 hx hinj_pair hinj_cap hh2 hh₀ hh₁ hh₂ hhCap i rfl hb
      simpa only [show (BallsToSlots.KickTree.standardParams (6 * ell) k').capExp i =
        2 * Nat.iterLog (i.val + 2) (2 ^ (6 * ell)) from rfl] using hsub)
    fun i => by
      convert (bot_cap_fail_dens_eq hhCap x i).le).trans ?_
  have hmax : max (33 : ℝ) (19 + 12 * 12) ≤ 164 := by norm_num
  exact mul_le_mul_of_nonneg_right hmax (by positivity)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
