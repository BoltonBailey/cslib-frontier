/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCode
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.NRProbeBound
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Cubby Snapshot Probe-Complexity Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint). Building on the single-cubby 7-block Naor–Reingold
probe expectation bound in `NRProbeBound`, `toOuterMeasure_snapshotProbeSum_gt_le` is an
**original** explicit-seed intermediate concentration lemma across `Seed 2 .. Seed 24`
conditioned on `(Seed 0, Seed 1)` over uniformly sampled 32-seed prefixes
`KickSeedPrefix c U n_max 32`, for all key universes `U` (with no `n_max ≤ U` restriction).

Unlike Section 3.1 and Theorem 21 of Section 5.3 of [BenderFarachColtonKuszmaulKuszmaulLiu2022]
(`arXiv:2111.00602v2`), which establish negative-dependence / history-level probe-complexity
and dynamic dictionary guarantees across full operation histories,
`toOuterMeasure_snapshotProbeSum_gt_le` handles a single-snapshot `snapshotProbeBound` sum over
caller-routed, `(Seed 0, Seed 1)`-determined active sets `AOf` and insertion-time snapshots
`SOf`, leaving the history-level reduction (`slotBinExpSum`, `totalProbeComplexity`) and full
epoch/dictionary guarantees to follow-ups under #5186.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_snapshotProbeSum_gt_le`:
  cross-cubby `snapshotProbeBound` sum concentration `≤ 1300 * n_max * max (Nat.iterLog (k + 1)
  n_max) 1` outside probability `1 / (16 * n_max ^ (SuccinctWhp.cEff c + 3))`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.3).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure
open Cslib.DataStructure.BallsToSlots
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset Fintype
open scoped BigOperators ENNReal

/-! ### Section 1: Seed-bundle projection, `GoodTop` union bound, and shared scale bounds -/

private abbrev ProbeCubbyIdx (n_max : ℕ) : Type :=
  Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)

private abbrev probeIdxOf (j : Fin 23) : Fin 32 := ⟨2 + j.val, by omega⟩

private abbrev nrSeedIdx (r : Fin 7) (d : Fin 3) : Fin 23 := ⟨1 + 3 * r.val + d.val, by omega⟩

private abbrev ProbeTops (c U n_max : ℕ) : Type :=
  Fin 23 →
    Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
      DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)

private abbrev ProbeBot (c n_max : ℕ) : Type :=
  DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)

private abbrev ProbeBots (c n_max : ℕ) : Type := Fin 23 → ProbeBot c n_max

private abbrev ProbeGoodTop {c U n_max : ℕ}
    (W : Fin 23 → Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (tops : ProbeTops c U n_max) : Prop :=
  ∀ j : Fin 23,
    BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) (W j) (tops j).1 (tops j).2

private def overSeeds01 (c U n_max : ℕ) (s0 s1 : SingleKickSeed c U n_max)
    (τ : Fin 23 → SingleKickSeed c U n_max) : KickSeedPrefix c U n_max 32 := fun idx =>
  if idx.val = 0 then s0
  else if idx.val = 1 then s1
  else if h25 : idx.val < 25 then τ ⟨idx.val - 2, by omega⟩
  else s0

private theorem overSeeds01_probeIdxOf {c U n_max : ℕ} (s0 s1 : SingleKickSeed c U n_max)
    (τ : Fin 23 → SingleKickSeed c U n_max) (j : Fin 23) :
    overSeeds01 c U n_max s0 s1 τ (probeIdxOf j) = τ j := by
  dsimp only [overSeeds01, probeIdxOf]
  simp only [show 2 + j.val ≠ 0 by omega, show 2 + j.val ≠ 1 by omega,
    show 2 + j.val < 25 by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem cubbyKickHash_overSeeds01_proj {c U k n_max : ℕ}
    (θ : KickSeedPrefix c U n_max 32) :
    cubbyKickHash c U k n_max θ =
      cubbyKickHash c U k n_max
        (overSeeds01 c U n_max (θ 0) (θ 1) (fun j => θ (probeIdxOf j))) := by
  funext u
  have hek := encodeKey_congr_seeds24 θ
    (overSeeds01 c U n_max (θ 0) (θ 1) (fun j => θ (probeIdxOf j))) (fun idx h24 => by
      dsimp only [overSeeds01]
      split_ifs with h0 h1
      · exact congrArg θ (Fin.ext h0)
      · exact congrArg θ (Fin.ext h1)
      · exact congrArg θ (Fin.ext (by
          change idx.val = 2 + (idx.val - 2)
          omega))
      · omega) u
  have h24 : overSeeds01 c U n_max (θ 0) (θ 1) (fun j => θ (probeIdxOf j)) 24 = θ 24 :=
    overSeeds01_probeIdxOf (θ 0) (θ 1) (fun j => θ (probeIdxOf j)) ⟨22, by decide⟩
  simp only [cubbyKickHash, evalAuxKey, evalSingleSeed, hek, h24]

private def probeEquiv23 (c U n_max : ℕ) :
    (Fin 23 → SingleKickSeed c U n_max) ≃ ProbeTops c U n_max × ProbeBots c n_max :=
  (Equiv.piCongrRight fun _ => BitPackedDoubleTabulation.Seed.equivTopBot).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

private theorem toOuterMeasure_not_goodGlob_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Fin 23 → Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : ∀ j, #(W j) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (ProbeTops c U n_max)).toOuterMeasure {tops | ¬ ProbeGoodTop W tops} ≤
      23 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
  rw [← Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst (probeEquiv23 c U n_max)]
  refine le_trans (MeasureTheory.measure_mono (t := ⋃ j ∈ (Finset.univ : Finset (Fin 23)),
      {τ : Fin 23 → SingleKickSeed c U n_max |
        ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) (W j) (τ j).alpha (τ j).top}) fun τ hτ => by
      obtain ⟨j, hj⟩ := not_forall.mp hτ
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩)
    (le_trans (MeasureTheory.measure_biUnion_finset_le _ _)
      (le_of_le_of_eq (Finset.sum_le_sum
        (g := fun _ => (1 : ℝ≥0∞) / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞))
        fun j _ => ?_) ?_))
  · have hm := toOuterMeasure_not_goodTop_single_le hth (W j) (hW j)
    rwa [← Cslib.Probability.PMF.uniformOfFintype_pi_map_eval
      (π := fun _ : Fin 23 => SingleKickSeed c U n_max) j, PMF.toOuterMeasure_map_apply] at hm
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      Nat.cast_ofNat]

private theorem two_pow_three_ell_eq (n_max : ℕ) :
    2 ^ (3 * Dynamic.logLogFactor n_max) = slabScale n_max ^ 3 := by
  rw [slabScale, ← Nat.pow_mul, Nat.mul_comm]

private theorem one_add_cubbyExp_le (n_max : ℕ) :
    1 + cubbyExp n_max ≤ 7 * slabScale n_max := by
  have h1 : Dynamic.logLogFactor n_max ≤ slabScale n_max := Nat.lt_two_pow_self.le
  have h2 := two_le_slabScale n_max
  unfold cubbyExp
  omega

private theorem sum_snapshotProbeBound_le {U k n_max : ℕ} (A : Finset (Fin U))
    (S : A → Finset (Fin U)) (h : Fin U → Fin (2 ^ (cubbyKickParams k n_max).hashBits)) :
    (∑ x ∈ A.attach, (cubbyKickParams k n_max).snapshotProbeBound h (S x) x.val) ≤
      #A * (1 + cubbyExp n_max) :=
  le_of_le_of_eq (Finset.sum_le_sum fun x _ =>
    (cubbyKickParams k n_max).snapshotProbeBound_le h (S x) x.val) <| by
    rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
    rfl

private theorem hk3_indep (n_max : ℕ) : 3 ≤ kIndepKick n_max :=
  (by decide : 3 ≤ 2 ^ 28).trans (Nat.pow_le_pow_left (two_le_slabScale n_max) 28)

/-! ### Section 2: Salted bottom-table evaluation and single-cubby expectation -/

private def nrPackedWord {n_max : ℕ} (fc : ProbeCubbyIdx n_max) (v : ℕ) : ℕ :=
  (fc.1.val ||| (fc.2.val <<< SuccinctWhp.bWhp n_max)) |||
    (v <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))

private structure SnapOpsCtx (c U n_max : ℕ) (s0 s1 : SingleKickSeed c U n_max) where
  hth : kickThreshold c ≤ n_max
  hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤ keyBits U
  /-- Per-cubby surviving active key sets. -/
  A : ProbeCubbyIdx n_max → Finset (Fin U)
  /-- Per-key insertion-time active-set upper bounds `S fc x` (`x.val ∉ S fc x`). -/
  S : ∀ fc, A fc → Finset (Fin U)
  hA_card : ∀ fc, #(A fc) ≤ cubbySize n_max
  hS_spec : ∀ fc (x : A fc), x.val ∉ S fc x ∧ #(S fc x) < cubbySize n_max
  hcubby : ∀ fc (x : A fc), ∀ u ∈ insert x.val (S fc x),
    facOfSeed0 (bkt_hs5 hth) s0 u = fc.1.val ∧ cLoc01Seed (bkt_hs5 hth) s0 s1 u = fc.2.val

section SnapCtx

variable {c U k n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}

private theorem SnapOpsCtx.snapKey01 (ctx : SnapOpsCtx c U n_max s0 s1) :
    SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U := by
  have := Dynamic.one_le_logLogFactor n_max
  have := ctx.hkey
  omega

private def SnapOpsCtx.snapSupp (ctx : SnapOpsCtx c U n_max s0 s1) (fc : ProbeCubbyIdx n_max) :
    Finset (Fin U) :=
  (ctx.A fc).attach.biUnion fun x => insert x.val (ctx.S fc x)

private theorem SnapOpsCtx.snapSupp_sub (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max) (x : ctx.A fc) :
    insert x.val (ctx.S fc x) ⊆ ctx.snapSupp fc :=
  Finset.subset_biUnion_of_mem (fun y : ctx.A fc => insert y.val (ctx.S fc y))
    (Finset.mem_attach _ x)

private theorem SnapOpsCtx.hcubby_snapSupp (ctx : SnapOpsCtx c U n_max s0 s1)
    {fc : ProbeCubbyIdx n_max} {u : Fin U}
    (hu : u ∈ ctx.snapSupp fc) :
    facOfSeed0 (bkt_hs5 ctx.hth) s0 u = fc.1.val ∧
      cLoc01Seed (bkt_hs5 ctx.hth) s0 s1 u = fc.2.val := by
  obtain ⟨x, _, hux⟩ := Finset.mem_biUnion.mp hu
  exact ctx.hcubby fc x u hux

private noncomputable def SnapOpsCtx.probeWGlob (ctx : SnapOpsCtx c U n_max s0 s1) (j : Fin 23) :
    Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) :=
  let allU : Finset (Fin U) := Finset.univ.biUnion ctx.snapSupp
  if j.val = 0 then
    allU.image fun u =>
      ⟨inPre01Seed (bkt_hs5 ctx.hth) s0 s1 u, inPre01Seed_lt ctx.hth ctx.snapKey01 s0 s1 u⟩
  else if j.val < 22 then
    (Finset.univ : Finset (ProbeCubbyIdx n_max × Fin (2 ^ (3 * Dynamic.logLogFactor n_max)))).image
      fun p => ⟨nrPackedWord p.1 p.2.val, nr_word_lt_w0Whp ctx.hkey p.2.isLt⟩
  else allU.image toW0

private noncomputable def SnapOpsCtx.wgW0Arg (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max) (u : ctx.snapSupp fc) :
    ctx.probeWGlob 0 :=
  ⟨⟨inPre01Seed (bkt_hs5 ctx.hth) s0 s1 u.val, inPre01Seed_lt ctx.hth ctx.snapKey01 s0 s1 u.val⟩,
    by
      simp only [SnapOpsCtx.probeWGlob, Fin.val_zero, ↓reduceIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨fc, Finset.mem_univ _, u.property⟩)⟩

private def SnapOpsCtx.wgNrArg (ctx : SnapOpsCtx c U n_max s0 s1) (fc : ProbeCubbyIdx n_max)
    (r : Fin 7) (d : Fin 3)
    (v : Fin (2 ^ (3 * Dynamic.logLogFactor n_max))) : ctx.probeWGlob (nrSeedIdx r d) :=
  ⟨⟨nrPackedWord fc v.val, nr_word_lt_w0Whp ctx.hkey v.isLt⟩, by
    simp only [SnapOpsCtx.probeWGlob, show 1 + 3 * r.val + d.val ≠ 0 by omega,
      show 1 + 3 * r.val + d.val < 22 by omega, ↓reduceIte]
    exact Finset.mem_image.mpr ⟨(fc, v), Finset.mem_univ _, rfl⟩⟩

private noncomputable def SnapOpsCtx.wgW22Arg (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max) (u : ctx.snapSupp fc) :
    ctx.probeWGlob ⟨22, by decide⟩ :=
  ⟨toW0 u.val, by
    simp only [SnapOpsCtx.probeWGlob, show (22 : ℕ) ≠ 0 by decide,
      show ¬ (22 : ℕ) < 22 by decide, ↓reduceIte]
    exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨fc, Finset.mem_univ _, u.property⟩)⟩

private noncomputable def saltedBotEval (ctx : SnapOpsCtx c U n_max s0 s1)
    (tops : ProbeTops c U n_max) (j : Fin 23)
    (b : ProbeBot c n_max) (z : ctx.probeWGlob j) : Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
  BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
    (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
    (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max)
    ⟨(tops j).1, (tops j).2, b⟩ (⟨0, Nat.two_pow_pos _⟩, z.val)

private theorem isKWise_saltedBotEval (ctx : SnapOpsCtx c U n_max s0 s1)
    (tops : ProbeTops c U n_max)
    (hg : ProbeGoodTop ctx.probeWGlob tops) (j : Fin 23) :
    IsKWiseIndependentHash (kIndepKick n_max) (saltedBotEval ctx tops j) :=
  (evalSalted_goodTop_kWise ctx.hth le_rfl (ctx.probeWGlob j) (hg j)).comp
    (e := fun z : ctx.probeWGlob j => (⟨0, Nat.two_pow_pos _⟩, z))
    (fun _ _ h => (Prod.mk.inj h).2)

private theorem isKWise_nrBotMaskFn (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max) (tops : ProbeTops c U n_max)
    (hg : ProbeGoodTop ctx.probeWGlob tops) (r : Fin 7) (d : Fin 3) {m_in m_out : ℕ}
    (hm_in : m_in = 3 * Dynamic.logLogFactor n_max)
    (hm_out : m_out ≤ SuccinctWhp.bCharWhp n_max) :
    IsKWiseIndependentHash 3 (fun (b : ProbeBot c n_max) (half : Fin (2 ^ m_in)) =>
      maskLowBits m_out (saltedBotEval ctx tops (nrSeedIdx r d) b
        (ctx.wgNrArg fc r d ⟨half.val, hm_in ▸ half.isLt⟩))) :=
  (((isKWise_saltedBotEval ctx tops hg (nrSeedIdx r d)).mono (hk3_indep n_max)).comp
    (fun _ _ heq => Fin.ext (or_shift_inj (nrPrefix_lt_two_pow_sh fc.1 fc.2)
      (nrPrefix_lt_two_pow_sh fc.1 fc.2) (Fin.mk.inj (Subtype.mk.inj heq))).2)).maskLowBits hm_out

private noncomputable def botInPre (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max) (x0 : ctx.probeWGlob 0) (u : Fin U) :
    ctx.probeWGlob 0 :=
  if hu : u ∈ ctx.snapSupp fc then ctx.wgW0Arg fc ⟨u, hu⟩ else x0

private noncomputable def botCapArg (ctx : SnapOpsCtx c U n_max s0 s1) (fc : ProbeCubbyIdx n_max)
    (x22 : ctx.probeWGlob ⟨22, by decide⟩) (u : Fin U) : ctx.probeWGlob ⟨22, by decide⟩ :=
  if hu : u ∈ ctx.snapSupp fc then ctx.wgW22Arg fc ⟨u, hu⟩ else x22

private noncomputable def cubbyHashFromEval (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max)
    (x0 : ctx.probeWGlob 0) (x22 : ctx.probeWGlob ⟨22, by decide⟩)
    (ev : ∀ j : Fin 23, ctx.probeWGlob j → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) :
    Fin U → Fin (2 ^ (cubbyKickParams k n_max).hashBits) :=
  botCubbyHash (Dynamic.logLogFactor n_max) (cubbyKickDepth k)
    (botInPre ctx fc x0) (fun u => ⟨uSlotOf n_max u, uSlotOf_lt n_max u⟩) (botCapArg ctx fc x22)
    (fun _ z => maskLowBits _ (ev 0 z))
    (fun r _ h => maskLowBits _ (ev (nrSeedIdx r 0)
      (ctx.wgNrArg fc r 0 ⟨h.val, nrHalfLow_six_mul _ ▸ h.isLt⟩)))
    (fun r _ h => maskLowBits _ (ev (nrSeedIdx r 1)
      (ctx.wgNrArg fc r 1 ⟨h.val, nrHalfHigh_six_mul _ ▸ h.isLt⟩)))
    (fun r _ h => maskLowBits _ (ev (nrSeedIdx r 2)
      (ctx.wgNrArg fc r 2 ⟨h.val, nrHalfLow_six_mul _ ▸ h.isLt⟩)))
    (fun _ z => maskLowBits _ (ev ⟨22, by decide⟩ z))
    (fun _ => ())

private theorem cubbyKickHash_overSeeds01_eq_botCubbyHash (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max)
    (tops : ProbeTops c U n_max) (bots : ProbeBots c n_max)
    (x0 : ctx.probeWGlob 0) (x22 : ctx.probeWGlob ⟨22, by decide⟩)
    {u : Fin U} (hu : u ∈ ctx.snapSupp fc) :
    cubbyKickHash c U k n_max
        (overSeeds01 c U n_max s0 s1 (fun j => ⟨(tops j).1, (tops j).2, bots j⟩)) u =
      cubbyHashFromEval ctx fc x0 x22 (fun j => saltedBotEval ctx tops j (bots j)) u := by
  let τ : Fin 23 → SingleKickSeed c U n_max := fun j => ⟨(tops j).1, (tops j).2, bots j⟩
  obtain ⟨hf, hc⟩ := ctx.hcubby_snapSupp hu
  rw [cubbyKickHash_eq_composed (k := k) ctx.hth ctx.hkey (overSeeds01 c U n_max s0 s1 τ)
    (f := fc.1) (cl := fc.2) hf hc]
  dsimp only [cubbyHashFromEval, botCubbyHash]
  refine congrArg (cubbyKickParams k n_max).hashEquiv.symm (Prod.ext ?_ ?_)
  · refine congr_arg₂ (fun b x => nrComposedEquiv (6 * Dynamic.logLogFactor n_max) 7 b x)
      (funext fun r => ?_) (Fin.ext ?_)
    · have hnr (d : Fin 3) :
          overSeeds01 c U n_max s0 s1 τ ⟨3 + 3 * r.val + d.val, by omega⟩ = τ (nrSeedIdx r d) := by
        rw [show (⟨3 + 3 * r.val + d.val, by omega⟩ : Fin 32) = probeIdxOf (nrSeedIdx r d) from
          Fin.ext (by
            change 3 + 3 * r.val + d.val = 2 + (1 + 3 * r.val + d.val)
            omega)]
        exact overSeeds01_probeIdxOf s0 s1 τ _
      refine (NRBlockFuncs.mk.injEq ..).mpr
        ⟨funext fun _ => Fin.ext ?_, funext fun _ => Fin.ext ?_, funext fun _ => Fin.ext ?_⟩
      all_goals
        dsimp only [nrBlocksSalted, saltedBotEval, maskLowBits, bot23Equiv]
        rw [hnr]
        rfl
    · simp only [botInPre, hu, ↓reduceDIte, maskLowBits, saltedBotEval,
        show overSeeds01 c U n_max s0 s1 τ 2 = τ 0 from overSeeds01_probeIdxOf s0 s1 τ 0]
      rfl
  · apply Fin.ext
    simp only [botCapArg, hu, ↓reduceDIte, maskLowBits, saltedBotEval,
      show overSeeds01 c U n_max s0 s1 τ 24 = τ ⟨22, by decide⟩ from
        overSeeds01_probeIdxOf s0 s1 τ ⟨22, by decide⟩]
    rfl

private theorem expect_snapCubby_bot_le (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max) (tops : ProbeTops c U n_max)
    (hg : ProbeGoodTop ctx.probeWGlob tops) (x : ctx.A fc) :
    𝔼 bots : ProbeBots c n_max,
      ((cubbyKickParams k n_max).snapshotProbeBound
        (cubbyKickHash c U k n_max
          (overSeeds01 c U n_max s0 s1 (fun j => ⟨(tops j).1, (tops j).2, bots j⟩)))
        (ctx.S fc x) x.val : ℝ) ≤
      1148 * ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ) := by
  have hsub := ctx.snapSupp_sub fc x
  have hx_fc : x.val ∈ ctx.snapSupp fc := hsub (Finset.mem_insert_self _ _)
  let x0 := ctx.wgW0Arg fc ⟨x.val, hx_fc⟩
  let x22 := ctx.wgW22Arg fc ⟨x.val, hx_fc⟩
  have h640 := bCharWhp_ge_mul_ell ctx.hth
  have hell10 : 10 ≤ Dynamic.logLogFactor n_max := by linarith [sixtyFive_le_logLogFactor ctx.hth]
  have hhl := nrHalfLow_six_mul (Dynamic.logLogFactor n_max)
  have hhh := nrHalfHigh_six_mul (Dynamic.logLogFactor n_max)
  have hcb : (BallsToSlots.KickTree.standardParams (6 * Dynamic.logLogFactor n_max)
      (cubbyKickDepth k)).capBits ≤ SuccinctWhp.bCharWhp n_max := by
    have h := cubbyCapBits_le_cubbyExp k n_max
    change cubbyCapBits k n_max ≤ SuccinctWhp.bCharWhp n_max
    unfold cubbyExp at h
    omega
  obtain ⟨_, hinj_u01⟩ := inPre01Seed_disj_and_inj ctx.hth ctx.snapKey01 s0 s1
  have hbot := expect_cubbySnapshotProbeBound_bot_le hell10 (cubbyKickDepth k)
    (S := ctx.S fc x) (ctx.hS_spec fc x).2.le (x := x.val) (ctx.hS_spec fc x).1
    (botInPre ctx fc x0) (fun u => ⟨uSlotOf n_max u, uSlotOf_lt n_max u⟩)
    (fun a ha b hb hinp hus => by
      simp only [botInPre, hsub ha, hsub hb, ↓reduceDIte] at hinp
      exact hinj_u01 a b (Subtype.mk.inj hinp) (Fin.mk.inj hus))
    (botCapArg ctx fc x22)
    (fun a ha b hb h => by
      simp only [botCapArg, hsub (Finset.mem_insert_of_mem ha),
        hsub (Finset.mem_insert_of_mem hb), ↓reduceDIte] at h
      exact Fin.ext (Fin.mk.inj (Subtype.mk.inj h)))
    (fun b z => maskLowBits _ (saltedBotEval ctx tops 0 b z))
    (((isKWise_saltedBotEval ctx tops hg 0).mono (hk3_indep n_max)).maskLowBits (by omega))
    _ _ _
    (fun r => (isKWise_nrBotMaskFn ctx fc tops hg r 0 hhl (by omega)).mono (by decide))
    (fun r => isKWise_nrBotMaskFn ctx fc tops hg r 1 hhh (by omega))
    (fun r => isKWise_nrBotMaskFn ctx fc tops hg r 2 hhl (by omega))
    (fun b z => maskLowBits _ (saltedBotEval ctx tops ⟨22, by decide⟩ b z))
    ((((isKWise_saltedBotEval ctx tops hg ⟨22, by decide⟩).mono
      (hk3_indep n_max)).maskLowBits hcb).mono (by decide))
  have h1148 : 164 * (max (Nat.iterLog (cubbyKickDepth k + 1)
        (2 ^ (6 * Dynamic.logLogFactor n_max))) 1 : ℝ) ≤
      1148 * ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left 164
      (max_iterLog_cubbySize_le_seven_mul ctx.hth k)).trans_eq (Nat.mul_assoc 164 7 _).symm
  refine le_of_eq_of_le (Finset.expect_congr rfl fun bots _ => congrArg (Nat.cast : ℕ → ℝ) <|
    (cubbyKickParams k n_max).snapshotProbeBound_congr fun _ ha =>
      cubbyKickHash_overSeeds01_eq_botCubbyHash ctx fc tops bots x0 x22 (hsub ha))
    (hbot.trans h1148)

/-! ### Section 3: Disjoint cubby domains and cross-cubby fiber concentration -/

private noncomputable def probeDomainFc (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max) :
    Finset (Σ j : Fin 23, ctx.probeWGlob j) :=
  (ctx.snapSupp fc).attach.image (fun u => ⟨0, ctx.wgW0Arg fc u⟩) ∪
    (Finset.univ : Finset (Fin 7 × Fin 3 × Fin (2 ^ (3 * Dynamic.logLogFactor n_max)))).image
      (fun ⟨r, d, v⟩ => ⟨nrSeedIdx r d, ctx.wgNrArg fc r d v⟩) ∪
    (ctx.snapSupp fc).attach.image (fun u => ⟨⟨22, by decide⟩, ctx.wgW22Arg fc u⟩)

private theorem card_probeDomainFc_le (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max) :
    #(probeDomainFc ctx fc) ≤ 3 * slabScale n_max ^ 12 := by
  set L := slabScale n_max
  have hL_ge := le_slabScale_of_kickThreshold ctx.hth
  have hU : #(ctx.snapSupp fc) ≤ L ^ 12 := by
    refine Finset.card_biUnion_le.trans (le_trans (Finset.sum_le_sum (g := fun _ => cubbySize n_max)
      fun x _ => (Finset.card_insert_le _ _).trans (ctx.hS_spec fc x).2) ?_)
    rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (ctx.hA_card fc)).trans_eq (by
      rw [cubbySize_eq_slabScale_pow]
      ring)
  have hcU {f : ctx.snapSupp fc → Σ j : Fin 23, ctx.probeWGlob j} :
      #((ctx.snapSupp fc).attach.image f) ≤ L ^ 12 :=
    Finset.card_image_le.trans (Finset.card_attach.le.trans hU)
  have hc2 : #((Finset.univ : Finset (Fin 7 × Fin 3 ×
      Fin (2 ^ (3 * Dynamic.logLogFactor n_max)))).image
      (fun ⟨r, d, v⟩ => (⟨nrSeedIdx r d, ctx.wgNrArg fc r d v⟩ :
        Σ j : Fin 23, ctx.probeWGlob j))) ≤ L ^ 12 :=
    Finset.card_image_le.trans <| by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, two_pow_three_ell_eq]
      exact (by ring : 7 * (3 * L ^ 3) = 21 * L ^ 3).le.trans
        ((Nat.mul_le_mul (by omega : 21 ≤ L)
          (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 11))).trans_eq (by ring))
  unfold probeDomainFc
  exact ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hcU hc2)) hcU)).trans_eq
    (by ring)

private theorem pairwise_disjoint_probeDomainFc (ctx : SnapOpsCtx c U n_max s0 s1) :
    Pairwise fun f₁ f₂ => Disjoint (probeDomainFc ctx f₁) (probeDomainFc ctx f₂) := by
  obtain ⟨hdisj_inPre, _⟩ := inPre01Seed_disj_and_inj ctx.hth ctx.snapKey01 s0 s1
  intro fc₁ fc₂ hne
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
  simp only [probeDomainFc, Finset.mem_union, Finset.mem_image] at hp₁ hp₂
  rcases hp₁ with (⟨u₁, _, rfl⟩ | ⟨⟨r₁, d₁, v₁⟩, _, rfl⟩) | ⟨u₁, _, rfl⟩ <;>
    rcases hp₂ with (⟨u₂, _, heq⟩ | ⟨⟨r₂, d₂, v₂⟩, _, heq⟩) | ⟨u₂, _, heq⟩
  any_goals
    have hj := congrArg (fun x => x.1.val) heq
    dsimp only [nrSeedIdx] at hj
    omega
  · have hval := congrArg (fun x : Σ j : Fin 23, ctx.probeWGlob j => x.2.val.val) heq
    obtain ⟨hf₁, hc₁⟩ := ctx.hcubby_snapSupp u₁.property
    obtain ⟨hf₂, hc₂⟩ := ctx.hcubby_snapSupp u₂.property
    by_contra hne'
    refine hdisj_inPre u₂.val u₁.val ?_ (Fin.ext hval)
    by_contra hsame
    push Not at hsame
    exact hne' (Prod.ext (Fin.ext (hf₁.symm.trans (hsame.1.symm.trans hf₂)))
      (Fin.ext (hc₁.symm.trans (hsame.2.symm.trans hc₂))))
  · have hval := congrArg (fun x : Σ j : Fin 23, ctx.probeWGlob j => x.2.val.val) heq
    have hpfx := (or_shift_inj (nrPrefix_lt_two_pow_sh fc₂.1 fc₂.2)
      (nrPrefix_lt_two_pow_sh fc₁.1 fc₁.2) hval).1
    obtain ⟨hf, hc⟩ := or_shift_inj fc₂.1.isLt fc₁.1.isLt hpfx
    exact Prod.ext (Fin.ext hf.symm) (Fin.ext hc.symm)
  · have hu : u₂.val = u₁.val :=
      Fin.ext (congrArg (fun x : Σ j : Fin 23, ctx.probeWGlob j => x.2.val.val) heq)
    obtain ⟨hf₁, hc₁⟩ := ctx.hcubby_snapSupp u₁.property
    obtain ⟨hf₂, hc₂⟩ := ctx.hcubby_snapSupp (hu ▸ u₂.property)
    exact Prod.ext (Fin.ext (hf₁.symm.trans hf₂)) (Fin.ext (hc₁.symm.trans hc₂))

private noncomputable def restrEval (ctx : SnapOpsCtx c U n_max s0 s1) (fc : ProbeCubbyIdx n_max)
    (ρ : probeDomainFc ctx fc → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (j : Fin 23) (z : ctx.probeWGlob j) : Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
  if h : (⟨j, z⟩ : Σ j : Fin 23, ctx.probeWGlob j) ∈ probeDomainFc ctx fc then ρ ⟨⟨j, z⟩, h⟩
  else ⟨0, Nat.two_pow_pos _⟩

private noncomputable def hashFromRestr (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max)
    (ρ : probeDomainFc ctx fc → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) (u : Fin U) :
    Fin (2 ^ (cubbyKickParams k n_max).hashBits) :=
  if hu : u ∈ ctx.snapSupp fc then
    cubbyHashFromEval ctx fc (ctx.wgW0Arg fc ⟨u, hu⟩) (ctx.wgW22Arg fc ⟨u, hu⟩)
      (restrEval ctx fc ρ) u
  else ⟨0, Nat.two_pow_pos _⟩

private noncomputable def snapCubbyScore (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max)
    (h : Fin U → Fin (2 ^ (cubbyKickParams k n_max).hashBits)) : ℕ :=
  ∑ x ∈ (ctx.A fc).attach, (cubbyKickParams k n_max).snapshotProbeBound h (ctx.S fc x) x.val

private theorem snapCubbyScore_hashFromRestr_eq (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : ProbeCubbyIdx n_max)
    (tops : ProbeTops c U n_max) (bots : ProbeBots c n_max) :
    snapCubbyScore (k := k) ctx fc (hashFromRestr ctx fc
        ((probeDomainFc ctx fc).restrict
          (fun p => saltedBotEval ctx tops p.1 (bots p.1) p.2))) =
      snapCubbyScore ctx fc (cubbyKickHash c U k n_max (overSeeds01 c U n_max s0 s1
        ((probeEquiv23 c U n_max).symm (tops, bots)))) := by
  refine Finset.sum_congr rfl fun x _ => (cubbyKickParams k n_max).snapshotProbeBound_congr
    fun u hu' => ?_
  have hu := ctx.snapSupp_sub fc x hu'
  let ρ := (probeDomainFc ctx fc).restrict fun p => saltedBotEval ctx tops p.1 (bots p.1) p.2
  have hagree {j : Fin 23} {z : ctx.probeWGlob j}
      (hp : (⟨j, z⟩ : Σ j : Fin 23, ctx.probeWGlob j) ∈ probeDomainFc ctx fc) :
      restrEval ctx fc ρ j z = saltedBotEval ctx tops j (bots j) z := dite_eq_left hp
  have h0 := hagree (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)))
  have hnr (r : Fin 7) (d : Fin 3) (v : Fin (2 ^ (3 * Dynamic.logLogFactor n_max))) :=
    hagree (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(r, d, v), Finset.mem_univ _, rfl⟩)))
  have h22 := hagree (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩))
  refine Eq.trans ?_ (cubbyKickHash_overSeeds01_eq_botCubbyHash ctx fc tops bots
    (ctx.wgW0Arg fc ⟨u, hu⟩) (ctx.wgW22Arg fc ⟨u, hu⟩) hu).symm
  simp only [hashFromRestr, hu, ↓reduceDIte, cubbyHashFromEval, botCubbyHash, botInPre, botCapArg]
  simp only [ρ] at h0 hnr h22
  simp only [h0, hnr, h22]
  rfl

private theorem toOuterMeasure_evSnap_fiber_le (ctx : SnapOpsCtx c U n_max s0 s1)
    (tops : ProbeTops c U n_max)
    (hg : ProbeGoodTop ctx.probeWGlob tops) :
    (PMF.uniformOfFintype (ProbeBots c n_max)).toOuterMeasure
      {bots : ProbeBots c n_max |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc, snapCubbyScore ctx fc (cubbyKickHash c U k n_max
            (overSeeds01 c U n_max s0 s1 ((probeEquiv23 c U n_max).symm (tops, bots))))} ≤
      1 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
  classical
  let K := cubbySize n_max
  let D := K * (1 + cubbyExp n_max)
  let M := max (Nat.iterLog (k + 1) n_max) 1
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le ctx.hth
  have hM1 : 1 ≤ M := le_max_right _ 1
  have hD_pos : 0 < D := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have h6 : 6 * mConc c n_max * (1148 * n_max * M) * D ≤ (152 * n_max * M) ^ 2 := by
    have hmD : mConc c n_max * D ≤ n_max := by
      have hD7 : D ≤ slabScale n_max ^ 6 * (7 * slabScale n_max) := by
        dsimp only [D, K]
        rw [cubbySize_eq_slabScale_pow]
        exact Nat.mul_le_mul_left _ (one_add_cubbyExp_le n_max)
      refine ((Nat.mul_le_mul_left _ hD7).trans_eq (by ring)).trans
        (((Nat.mul_le_mul_right (slabScale n_max ^ 7)
            (mConc_scaled_le_slabScale_sq ctx.hth (k := 7) (by decide))).trans_eq
          (by ring : _ = slabScale n_max ^ 9)).trans
          ((Nat.pow_le_pow_right (slabScale_pos n_max) (by decide)).trans
            (slabScale_pow12_le_nMax ctx.hth)))
    have hmDM : mConc c n_max * D ≤ n_max * M := hmD.trans (Nat.le_mul_of_pos_right _ hM1)
    nlinarith [Nat.zero_le (n_max * M)]
  let F : Finset (ProbeBots c n_max) := {bots | 1300 * n_max * M <
    ∑ fc, snapCubbyScore ctx fc (cubbyKickHash c U k n_max
      (overSeeds01 c U n_max s0 s1 ((probeEquiv23 c U n_max).symm (tops, bots))))}
  have hdens : (F.dens : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
    refine le_trans (dens_sum_nat_restrict_gt_le (blkCap := 3 * slabScale n_max ^ 12)
      (D := D) (p := 1148 * K * M) (μ := 1148 * n_max * M) (a := 152 * n_max * M) ctx.hth
      (IsKWiseIndependentHash.pi_sigma (isKWise_saltedBotEval ctx tops hg))
      (mConc_mul_scale_pow_le_kIndepKick ctx.hth (a := 3) (p := 12) (by decide) (by decide))
      (probeDomainFc ctx) (card_probeDomainFc_le ctx) (pairwise_disjoint_probeDomainFc ctx)
      (fun fc ρ => snapCubbyScore (k := k) ctx fc (hashFromRestr ctx fc ρ))
      (fun fc ρ => (sum_snapshotProbeBound_le _ _ _).trans
        (Nat.mul_le_mul_right _ (ctx.hA_card fc)))
      (fun fc => ?_) ?_ hD_pos (by positivity)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) h6 F
      (fun bots hb => ?_)) (inv_256_pow_five_le_four ctx.hth)
    · simp_rw [snapCubbyScore_hashFromRestr_eq ctx fc tops, snapCubbyScore, Nat.cast_sum]
      rw [Finset.expect_sum_comm]
      refine le_trans (Finset.sum_le_sum fun x _ => expect_snapCubby_bot_le ctx fc tops hg x) ?_
      rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      exact_mod_cast (by nlinarith [ctx.hA_card fc] : #(ctx.A fc) * (1148 * M) ≤ 1148 * K * M)
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [numFac_mul_cubbies_mul_cubbySize_le n_max]
    · rw [show 1148 * n_max * M + 152 * n_max * M = 1300 * n_max * M by ring]
      simp_rw [snapCubbyScore_hashFromRestr_eq ctx _ tops bots]
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact hb
  refine le_of_le_of_eq (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_dens_le _ F
    (fun bots h => by
      simpa only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, M] using
        Set.mem_ofPred.mp h)
    hdens) ?_
  simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    ENNReal.ofReal_div_natCast 1 (256 * n_max ^ (SuccinctWhp.cEff c + 4)) (by positivity)

private theorem toOuterMeasure_overSeeds01_snapshotProbeSum_gt_le
    (ctx : SnapOpsCtx c U n_max s0 s1)
    (hballs : #(Finset.univ.biUnion ctx.snapSupp) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (Fin 23 → SingleKickSeed c U n_max)).toOuterMeasure
      {τ | 1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
        ∑ fc, snapCubbyScore ctx fc (cubbyKickHash c U k n_max (overSeeds01 c U n_max s0 s1 τ))} ≤
      23 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) +
        1 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (probeEquiv23 c U n_max)
    (ProbeGoodTop ctx.probeWGlob) _
    (toOuterMeasure_not_goodGlob_le ctx.hth ctx.probeWGlob fun j => ?_)
    (fun tops hg => toOuterMeasure_evSnap_fiber_le (k := k) ctx tops hg)
  dsimp only [SnapOpsCtx.probeWGlob]
  split_ifs
  · exact Finset.card_image_le.trans hballs
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have h3 : 2 ^ (3 * Dynamic.logLogFactor n_max) ≤ cubbySize n_max :=
      Nat.pow_le_pow_right two_pos (by
        unfold cubbyExp
        omega)
    exact ((Nat.mul_le_mul_left _ h3).trans (numFac_mul_cubbies_mul_cubbySize_le n_max)).trans
      (by omega)
  · exact Finset.card_image_le.trans hballs

end SnapCtx

/-! ### Section 4: `keyBits` dispatch and cross-cubby concentration -/

private def proj25Equiv (c U n_max : ℕ) : KickSeedPrefix c U n_max 25 ≃
    (SingleKickSeed c U n_max × SingleKickSeed c U n_max) ×
      (Fin 23 → SingleKickSeed c U n_max) :=
  ((Equiv.arrowCongr (finSumFinEquiv (m := 2) (n := 23)).symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (finTwoArrowEquiv _) (Equiv.refl _))

private theorem snapshotProbeSum_le_of_lt_keyBits {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hlt : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1)
    (A : ProbeCubbyIdx n_max → Finset (Fin U)) (S : ∀ fc, A fc → Finset (Fin U))
    (θ : KickSeedPrefix c U n_max 32)
    (hcubby : ∀ fc, ∀ u ∈ A fc,
      (encodeKey c U n_max θ u).fac = fc.1.val ∧ (encodeKey c U n_max θ u).cLocal = fc.2.val) :
    (∑ fc, ∑ x ∈ (A fc).attach,
      (cubbyKickParams k n_max).snapshotProbeBound (cubbyKickHash c U k n_max θ) (S fc x) x.val) ≤
      1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 := by
  have hdisj : ((Finset.univ : Finset (ProbeCubbyIdx n_max)) : Set _).PairwiseDisjoint A :=
    fun fc₁ _ fc₂ _ hne => Finset.disjoint_left.mpr fun u hu₁ hu₂ => hne <|
      Prod.ext (Fin.ext ((hcubby fc₁ u hu₁).1.symm.trans (hcubby fc₂ u hu₂).1))
        (Fin.ext ((hcubby fc₁ u hu₁).2.symm.trans (hcubby fc₂ u hu₂).2))
  have hsum_A : (∑ fc, #(A fc)) ≤ U :=
    (Finset.card_biUnion hdisj).symm.le.trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin U))
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hkey_le : keyBits U + 3 * Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max := by
    unfold cubbyExp at hlt
    wram_omega [hlt]
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hslot : 1 + cubbyExp n_max ≤ 2 ^ (3 * Dynamic.logLogFactor n_max) :=
    (one_add_cubbyExp_le n_max).trans <| (two_pow_three_ell_eq n_max).symm ▸
      (Nat.mul_le_mul_right _ ((by omega : 7 ≤ slabScale n_max).trans
        (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans_eq (by ring)
  have hU_mul : U * 2 ^ (3 * Dynamic.logLogFactor n_max) ≤ n_max :=
    ((Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two U)).trans_eq
      (Nat.pow_add _ _ _).symm).trans
      ((Nat.pow_le_pow_right two_pos hkey_le).trans
        (Nat.pow_log_le_self 2 ((Nat.two_pow_pos _).trans_le hth).ne'))
  calc (∑ fc, ∑ x ∈ (A fc).attach,
          (cubbyKickParams k n_max).snapshotProbeBound (cubbyKickHash c U k n_max θ) (S fc x) x.val)
      ≤ (∑ fc, #(A fc)) * (1 + cubbyExp n_max) :=
        le_of_le_of_eq (Finset.sum_le_sum fun fc _ => sum_snapshotProbeBound_le _ _ _)
          (Finset.sum_mul _ _ _).symm
    _ ≤ U * 2 ^ (3 * Dynamic.logLogFactor n_max) := Nat.mul_le_mul hsum_A hslot
    _ ≤ n_max := hU_mul
    _ ≤ 1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 := by
        nlinarith [le_max_right (Nat.iterLog (k + 1) n_max) 1]

/-- **Cross-cubby `snapshotProbeBound` sum concentration**:
for any `(Seed 0, Seed 1)`-determined active sets `AOf s0 s1 fc : Finset (Fin U)` and per-key
insertion-time active-set upper bounds `SOf s0 s1 fc : AOf s0 s1 fc → Finset (Fin U)` such that
`#(AOf s0 s1 fc) ≤ cubbySize n_max`, `x.val ∉ SOf s0 s1 fc x`,
`#(SOf s0 s1 fc x) < cubbySize n_max`, every key in `AOf s0 s1 fc` or `SOf s0 s1 fc x` maps to
cubby `fc` under `(s0, s1)`, and the global union across `fc` has size `≤ 8 * n_max`, the sum of
`snapshotProbeBound` across all `fc` and `x ∈ AOf s0 s1 fc` is at most
`1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1` outside probability
`1 / (16 * n_max ^ (SuccinctWhp.cEff c + 3))`. -/
theorem toOuterMeasure_snapshotProbeSum_gt_le {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (AOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max →
      Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U))
    (SOf : ∀ s0 s1 fc, AOf s0 s1 fc → Finset (Fin U))
    (hA_card : ∀ s0 s1 fc, #(AOf s0 s1 fc) ≤ cubbySize n_max)
    (hS_spec : ∀ s0 s1 fc (x : AOf s0 s1 fc),
      x.val ∉ SOf s0 s1 fc x ∧ #(SOf s0 s1 fc x) < cubbySize n_max)
    (hcubby : ∀ s0 s1 fc (x : AOf s0 s1 fc),
      ∀ u ∈ insert x.val (SOf s0 s1 fc x),
        ∀ θ : KickSeedPrefix c U n_max 32,
          θ 0 = s0 → θ 1 = s1 →
          (encodeKey c U n_max θ u).fac = fc.1.val ∧
            (encodeKey c U n_max θ u).cLocal = fc.2.val)
    (hballs_sum : ∀ s0 s1,
      #(Finset.univ.biUnion fun fc =>
          (AOf s0 s1 fc).attach.biUnion fun x => insert x.val (SOf s0 s1 fc x)) ≤
        8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ : KickSeedPrefix c U n_max 32 |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
            let h := cubbyKickHash c U k n_max θ
            ∑ x ∈ (AOf (θ 0) (θ 1) fc).attach,
              (cubbyKickParams k n_max).snapshotProbeBound h (SOf (θ 0) (θ 1) fc x) x.val} ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U
  · let emb25 : Fin 25 ↪ Fin 32 := Fin.castLEEmb (by decide : 25 ≤ 32)
    let bad25 (σ : KickSeedPrefix c U n_max 25) : Prop :=
      let ((s0, s1), τ) := proj25Equiv c U n_max σ
      1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
        ∑ fc, ∑ x ∈ (AOf s0 s1 fc).attach,
          (cubbyKickParams k n_max).snapshotProbeBound
            (cubbyKickHash c U k n_max (overSeeds01 c U n_max s0 s1 τ)) (SOf s0 s1 fc x) x.val
    let D4 : ℝ≥0∞ := ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞)
    have h25 : (PMF.uniformOfFintype (KickSeedPrefix c U n_max 25)).toOuterMeasure {σ | bad25 σ} ≤
        0 + (23 / D4 + 1 / D4) := by
      refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (proj25Equiv c U n_max)
        (fun _ => True) bad25 (by simp only [not_true_eq_false, Set.ofPred_false,
          MeasureTheory.measure_empty, le_refl]) ?_
      rintro ⟨s0, s1⟩ _
      let θBase := overSeeds01 c U n_max s0 s1 (fun _ => s0)
      let ctx : SnapOpsCtx c U n_max s0 s1 :=
        ⟨hth, hkey, AOf s0 s1, SOf s0 s1, hA_card s0 s1, hS_spec s0 s1, fun fc x u hu =>
          let ⟨hf, hc⟩ := hcubby s0 s1 fc x u hu θBase rfl rfl
          ⟨(encodeKey_fac_eq_facOfSeed0 (bkt_hs5 hth) θBase u).symm.trans hf,
           (encodeKey_cLocal_eq_cLoc01Seed hth θBase u).symm.trans hc⟩⟩
      simp only [bad25, Equiv.apply_symm_apply]
      exact toOuterMeasure_overSeeds01_snapshotProbeSum_gt_le (k := k) ctx (hballs_sum s0 s1)
    rw [← Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb25,
      PMF.toOuterMeasure_map_apply, zero_add, ← ENNReal.add_div] at h25
    refine le_trans (MeasureTheory.measure_mono fun θ hθ => ?_) (h25.trans ?_)
    · change 1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 < _ at hθ
      rwa [cubbyKickHash_overSeeds01_proj θ] at hθ
    · have hn2 : 2 ≤ n_max := (Nat.pow_le_pow_right two_pos
        (by linarith [le_bMinKick c] : 1 ≤ bMinKick c)).trans hth
      have hdiv : ((24 : ℕ) : ℝ≥0∞) / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) ≤
          ((1 : ℕ) : ℝ≥0∞) / ((16 * n_max ^ (SuccinctWhp.cEff c + 3) : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.natCast_div_le_natCast_div_iff (by positivity) (by positivity), one_mul,
          show n_max ^ (SuccinctWhp.cEff c + 4) = n_max * n_max ^ (SuccinctWhp.cEff c + 3) from
            pow_succ' _ _]
        nlinarith [Nat.zero_le (n_max ^ (SuccinctWhp.cEff c + 3))]
      simpa only [D4, show (23 : ℝ≥0∞) + 1 = 24 by norm_num, Nat.cast_one, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat] using hdiv
  · exact le_trans (MeasureTheory.measure_mono (t := ∅) fun θ (hgt : _ < _) =>
      hgt.not_ge (snapshotProbeSum_le_of_lt_keyBits hth (not_le.mp hkey)
        (AOf (θ 0) (θ 1)) (SOf (θ 0) (θ 1)) θ fun fc u hu =>
          hcubby (θ 0) (θ 1) fc ⟨u, hu⟩ u (Finset.mem_insert_self _ _) θ rfl rfl))
      (MeasureTheory.measure_empty.trans_le zero_le)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
