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
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.FieldSimp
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

/-! ### Section 1: Seed-bundle projection, congruence, and `GoodTop` failure union bound -/

private abbrev probeIdxOf (j : Fin 23) : Fin 32 :=
  ⟨2 + j.val, by omega⟩

private abbrev j22Fin : Fin 23 :=
  ⟨22, by decide⟩

private def overSeeds01 (c U n_max : ℕ) (s0 s1 : SingleKickSeed c U n_max)
    (τ : Fin 23 → SingleKickSeed c U n_max) : KickSeedPrefix c U n_max 32 := fun idx =>
  if idx.val = 0 then s0
  else if idx.val = 1 then s1
  else if h25 : idx.val < 25 then τ ⟨idx.val - 2, by omega⟩
  else s0

@[simp] private theorem overSeeds01_zero {c U n_max : ℕ} (s0 s1 : SingleKickSeed c U n_max)
    (τ : Fin 23 → SingleKickSeed c U n_max) :
    overSeeds01 c U n_max s0 s1 τ 0 = s0 := rfl

@[simp] private theorem overSeeds01_one {c U n_max : ℕ} (s0 s1 : SingleKickSeed c U n_max)
    (τ : Fin 23 → SingleKickSeed c U n_max) :
    overSeeds01 c U n_max s0 s1 τ 1 = s1 := rfl

@[simp] private theorem overSeeds01_probeIdxOf {c U n_max : ℕ} (s0 s1 : SingleKickSeed c U n_max)
    (τ : Fin 23 → SingleKickSeed c U n_max) (j : Fin 23) :
    overSeeds01 c U n_max s0 s1 τ (probeIdxOf j) = τ j := by
  have hj := j.isLt
  dsimp only [overSeeds01, probeIdxOf]
  simp only [show (2 + j.val : ℕ) ≠ 0 by omega, show (2 + j.val : ℕ) ≠ 1 by omega,
    show (2 + j.val : ℕ) < 25 by omega, ↓reduceIte, ↓reduceDIte]
  exact congrArg τ (Fin.ext (Nat.add_sub_cancel_left 2 j.val))

private theorem cubbyKickHash_congr_seeds25 {c U k n_max : ℕ}
    (θ₁ θ₂ : KickSeedPrefix c U n_max 32)
    (h25 : ∀ idx : Fin 32, idx.val < 25 → θ₁ idx = θ₂ idx) :
    cubbyKickHash c U k n_max θ₁ = cubbyKickHash c U k n_max θ₂ := by
  funext u
  have hek := encodeKey_congr_seeds24 θ₁ θ₂ (fun idx hi => h25 idx (by omega)) u
  have hs24 (salt xWord sOut : ℕ) :
      evalSingleSeed c U n_max 24 θ₁ salt xWord sOut =
        evalSingleSeed c U n_max 24 θ₂ salt xWord sOut := by
    unfold evalSingleSeed
    dsimp only
    rw [h25 24 (by decide)]
  unfold cubbyKickHash evalAuxKey
  simp only [hek, hs24]

private abbrev ProbeTops (c U n_max : ℕ) : Type :=
  Fin 23 →
    Fin (2 ^ (SuccinctWhp.w0Whp U - 1)) ×
      DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)

private abbrev ProbeBots (c n_max : ℕ) : Type :=
  Fin 23 → DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)

private def probeEquiv23 (c U n_max : ℕ) :
    (Fin 23 → SingleKickSeed c U n_max) ≃ ProbeTops c U n_max × ProbeBots c n_max :=
  (Equiv.piCongrRight fun _ => BitPackedDoubleTabulation.Seed.equivTopBot).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

private theorem map_uniform_projProbeJ {c U n_max : ℕ} (j : Fin 23) :
    (PMF.uniformOfFintype (ProbeTops c U n_max × ProbeBots c n_max)).map
        (fun p => (⟨(p.1 j).1, (p.1 j).2, p.2 j⟩ : SingleKickSeed c U n_max)) =
      PMF.uniformOfFintype (SingleKickSeed c U n_max) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_pi_map_eval
    (π := fun _ : Fin 23 => SingleKickSeed c U n_max) j]
  relabel_uniform (probeEquiv23 c U n_max).symm

private theorem toOuterMeasure_not_goodGlob_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (W_glob : Fin 23 → Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    (hWglob_card : ∀ j : Fin 23, #(W_glob j) ≤ 8 * n_max) :
    (PMF.uniformOfFintype (ProbeTops c U n_max × ProbeBots c n_max)).toOuterMeasure
      {p : ProbeTops c U n_max × ProbeBots c n_max |
        ¬ ∀ j : Fin 23,
          BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (kIndepKick n_max) (W_glob j) (p.1 j).1 (p.1 j).2} ≤
      23 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have hsub :
      {p : ProbeTops c U n_max × ProbeBots c n_max |
        ¬ ∀ j : Fin 23,
          BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (kIndepKick n_max) (W_glob j) (p.1 j).1 (p.1 j).2} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin 23)),
        {p : ProbeTops c U n_max × ProbeBots c n_max |
          ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (kIndepKick n_max) (W_glob j) (p.1 j).1 (p.1 j).2} := fun p hp => by
    obtain ⟨j, hj⟩ := not_forall.mp hp
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, hj⟩
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((MeasureTheory.measure_biUnion_finset_le
      (μ := (PMF.uniformOfFintype (ProbeTops c U n_max × ProbeBots c n_max)).toOuterMeasure)
      Finset.univ _).trans ?_)
  refine (Finset.sum_le_sum
    (g := fun _ => (1 : ℝ≥0∞) / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)))
    fun j _ => ?_).trans_eq ?_
  · have hm := toOuterMeasure_not_goodTop_single_le hth (W_glob j) (hWglob_card j)
    rw [← map_uniform_projProbeJ (c := c) (U := U) (n_max := n_max) j,
      PMF.toOuterMeasure_map_apply] at hm
    simpa [Nat.cast_mul, Nat.cast_pow] using hm
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    norm_num

/-! ### Section 2: Shared salted bottom-table evaluation on `ProbeWGlob` -/

/-- Packed Naor–Reingold evaluation word for cubby prefix `fc` and half-block value `v`. -/
private def nrPackedWord {n_max : ℕ}
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (v : ℕ) : ℕ :=
  (fc.1.val ||| (fc.2.val <<< SuccinctWhp.bWhp n_max)) |||
    (v <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))

private structure ProbeWGlob (c U n_max : ℕ) (s0 s1 : SingleKickSeed c U n_max)
    (U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U))
    where
  /-- Per-seed evaluation subset `W_glob j ⊆ Fin (2 ^ SuccinctWhp.w0Whp U)`. -/
  W_glob : Fin 23 → Finset (Fin (2 ^ SuccinctWhp.w0Whp U))
  hth : kickThreshold c ≤ n_max
  hkey01 : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ FeistelQuotient.keyBits U
  hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max
  hmem_w0 : ∀ fc, ∀ u ∈ U_fc fc,
    (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey01 s0 s1 u⟩ :
      Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W_glob 0
  hnr_arg_lt : ∀ (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (v : ℕ), v < 2 ^ (3 * Dynamic.logLogFactor n_max) →
    nrPackedWord fc v < 2 ^ SuccinctWhp.w0Whp U
  hmem_wnr : ∀ fc (j : Fin 23), j.val ≠ 0 → j.val < 22 →
    ∀ (v : ℕ) (hv : v < 2 ^ (3 * Dynamic.logLogFactor n_max)),
      (⟨nrPackedWord fc v, hnr_arg_lt fc v hv⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) ∈ W_glob j
  hmem_w22 : ∀ fc, ∀ u ∈ U_fc fc, toW0 u ∈ W_glob j22Fin

private noncomputable def wgW0Arg {c U n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (u : U_fc fc) : wg.W_glob 0 :=
  ⟨⟨inPre01Seed wg.hs5 s0 s1 u.val, inPre01Seed_lt wg.hth wg.hkey01 s0 s1 u.val⟩,
    wg.hmem_w0 fc u.val u.property⟩

private def wgNrArg {c U n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (j : Fin 23) (hj0 : j.val ≠ 0) (hj22 : j.val < 22)
    (v : Fin (2 ^ (3 * Dynamic.logLogFactor n_max))) : wg.W_glob j :=
  ⟨⟨nrPackedWord fc v.val, wg.hnr_arg_lt fc v.val v.isLt⟩,
    wg.hmem_wnr fc j hj0 hj22 v.val v.isLt⟩

private noncomputable def wgW22Arg {c U n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (u : U_fc fc) : wg.W_glob j22Fin :=
  ⟨toW0 u.val, wg.hmem_w22 fc u.val u.property⟩

private noncomputable def saltedBotEval {c U n_max : ℕ}
    (W_glob : Fin 23 → Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (tops : ProbeTops c U n_max)
    (j : Fin 23) (b : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (z : W_glob j) : Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
  BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
    (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
    (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max)
    ⟨(tops j).1, (tops j).2, b⟩ (⟨0, Nat.two_pow_pos _⟩, z.val)

private theorem isKWise_saltedBotEval {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W_glob : Fin 23 → Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (tops : ProbeTops c U n_max)
    (hg : ∀ j : Fin 23,
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) (W_glob j) (tops j).1 (tops j).2) (j : Fin 23) :
    IsKWiseIndependentHash (kIndepKick n_max) (saltedBotEval W_glob tops j) :=
  (evalSalted_goodTop_kWise hth le_rfl (W_glob j) (hg j)).comp
    (e := fun z : W_glob j => (⟨0, Nat.two_pow_pos _⟩, z))
    (fun _ _ h => (Prod.mk.inj h).2)

private theorem hk3_indep (n_max : ℕ) : 3 ≤ kIndepKick n_max := by
  unfold kIndepKick
  exact (by decide : 3 ≤ 2 ^ 2).trans
    ((Nat.pow_le_pow_right two_pos (by decide : 2 ≤ 28)).trans
      (Nat.pow_le_pow_left (two_le_slabScale n_max) 28))

private theorem inj_nrArg {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (j : Fin 23) (hj0 : j.val ≠ 0) (hj22 : j.val < 22)
    {m_in : ℕ} (hm_in : m_in = 3 * Dynamic.logLogFactor n_max) :
    Function.Injective (fun half : Fin (2 ^ m_in) =>
      wgNrArg wg fc j hj0 hj22 ⟨half.val, hm_in ▸ half.isLt⟩) := by
  have hpfx := nrPrefix_lt_two_pow_sh fc.1 fc.2
  intro a b heq
  exact Fin.ext (or_shift_inj hpfx hpfx (Fin.mk.inj (Subtype.mk.inj heq))).2

/-! ### Section 3: Single-cubby `ProbeBots` expectation via `NRProbeBound` -/

private noncomputable def evalMaskNR {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (r : Fin 7) (d : Fin 3) {m_in m_out : ℕ}
    (hm_in : m_in = 3 * Dynamic.logLogFactor n_max)
    (ev : wg.W_glob ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩ →
      Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (half : Fin (2 ^ m_in)) : Fin (2 ^ m_out) :=
  maskLowBits m_out
    (ev (wgNrArg wg fc ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩
      (by
        change 1 + 3 * r.val + d.val ≠ 0
        omega)
      (by
        have hr := r.isLt
        have hd := d.isLt
        change 1 + 3 * r.val + d.val < 22
        omega)
      ⟨half.val, hm_in ▸ half.isLt⟩))

private noncomputable def nrBotMaskFn {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (tops : ProbeTops c U n_max) (r : Fin 7) (d : Fin 3) {m_in m_out : ℕ}
    (hm_in : m_in = 3 * Dynamic.logLogFactor n_max)
    (b : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)) :
    Fin (2 ^ m_in) → Fin (2 ^ m_out) :=
  evalMaskNR wg fc r d hm_in
    (saltedBotEval wg.W_glob tops ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩ b)

private theorem isKWise_nrBotMaskFn {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (tops : ProbeTops c U n_max)
    (hg : ∀ j : Fin 23,
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) (wg.W_glob j) (tops j).1 (tops j).2)
    (r : Fin 7) (d : Fin 3) {m_in m_out : ℕ} (hm_in : m_in = 3 * Dynamic.logLogFactor n_max)
    (hm_out : m_out ≤ SuccinctWhp.bCharWhp n_max) :
    IsKWiseIndependentHash 3
      (nrBotMaskFn wg fc tops r d hm_in (m_out := m_out)) := by
  have hr := r.isLt
  have hd := d.isLt
  have h1 := ((isKWise_saltedBotEval hth wg.W_glob tops hg
    ⟨1 + 3 * r.val + d.val, by omega⟩).mono (hk3_indep n_max)).comp
    (inj_nrArg wg fc ⟨1 + 3 * r.val + d.val, by omega⟩
      (by
        change 1 + 3 * r.val + d.val ≠ 0
        omega)
      (by
        change 1 + 3 * r.val + d.val < 22
        omega) hm_in)
  exact h1.maskLowBits hm_out

private theorem overSeeds01_nrIdx {c U n_max : ℕ}
    (s0 s1 : SingleKickSeed c U n_max) (τ : Fin 23 → SingleKickSeed c U n_max)
    (r : Fin 7) (d : Fin 3) :
    overSeeds01 c U n_max s0 s1 τ
        ⟨3 + 3 * r.val + d.val, by have := r.isLt; have := d.isLt; omega⟩ =
      τ ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩ := by
  rw [show (⟨3 + 3 * r.val + d.val, by have := r.isLt; have := d.isLt; omega⟩ : Fin 32) =
      probeIdxOf ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩ from
    Fin.ext (by dsimp only [probeIdxOf]; omega)]
  exact overSeeds01_probeIdxOf s0 s1 τ _

private noncomputable def botInPre {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (x0 : wg.W_glob 0) (u : Fin U) : wg.W_glob 0 :=
  open scoped Classical in
  if hu : u ∈ U_fc fc then
    ⟨⟨inPre01Seed wg.hs5 s0 s1 u, inPre01Seed_lt wg.hth wg.hkey01 s0 s1 u⟩,
      wg.hmem_w0 fc u hu⟩
  else x0

private def botUSlot {U n_max : ℕ} (u : Fin U) : Fin (2 ^ (6 * Dynamic.logLogFactor n_max)) :=
  ⟨uSlotOf n_max u, uSlotOf_lt n_max u⟩

private noncomputable def botCapArg {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (x22 : wg.W_glob j22Fin) (u : Fin U) : wg.W_glob j22Fin :=
  open scoped Classical in
  if hu : u ∈ U_fc fc then ⟨toW0 u, wg.hmem_w22 fc u hu⟩ else x22

private noncomputable def evalMask2 {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (ev : wg.W_glob 0 → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (z : wg.W_glob 0) : Fin (2 ^ (6 * Dynamic.logLogFactor n_max)) :=
  maskLowBits (6 * Dynamic.logLogFactor n_max) (ev z)

private noncomputable def evalMaskCap {c U k n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (ev : wg.W_glob j22Fin → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (z : wg.W_glob j22Fin) :
    Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * Dynamic.logLogFactor n_max)
      (cubbyKickDepth k)).capBits) :=
  maskLowBits (BallsToSlots.KickTree.standardParams (6 * Dynamic.logLogFactor n_max)
      (cubbyKickDepth k)).capBits (ev z)

private noncomputable def botH2 {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc) (tops : ProbeTops c U n_max)
    (b2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)) :
    wg.W_glob 0 → Fin (2 ^ (6 * Dynamic.logLogFactor n_max)) :=
  evalMask2 wg (saltedBotEval wg.W_glob tops 0 b2)

private noncomputable def botHCap {c U k n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc) (tops : ProbeTops c U n_max)
    (b24 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) :
    wg.W_glob j22Fin →
      Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * Dynamic.logLogFactor n_max)
        (cubbyKickDepth k)).capBits) :=
  evalMaskCap wg (saltedBotEval wg.W_glob tops j22Fin b24)

private noncomputable def botH₀ {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (tops : ProbeTops c U n_max) (r : Fin 7) :
    DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) →
      Fin (2 ^ nrHalfLow (6 * Dynamic.logLogFactor n_max)) →
      Fin (2 ^ nrHalfHigh (6 * Dynamic.logLogFactor n_max)) :=
  nrBotMaskFn wg fc tops r 0 (nrHalfLow_six_mul _)

private noncomputable def botH₁ {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (tops : ProbeTops c U n_max) (r : Fin 7) :
    DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) →
      Fin (2 ^ nrHalfHigh (6 * Dynamic.logLogFactor n_max)) →
      Fin (2 ^ nrHalfLow (6 * Dynamic.logLogFactor n_max)) :=
  nrBotMaskFn wg fc tops r 1 (nrHalfHigh_six_mul _)

private noncomputable def botH₂ {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (tops : ProbeTops c U n_max) (r : Fin 7) :
    DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) →
      Fin (2 ^ nrHalfLow (6 * Dynamic.logLogFactor n_max)) →
      Fin (2 ^ nrHalfHigh (6 * Dynamic.logLogFactor n_max)) :=
  nrBotMaskFn wg fc tops r 2 (nrHalfLow_six_mul _)

private noncomputable def cubbyHashFromEval {c U k n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (x0 : wg.W_glob 0) (x22 : wg.W_glob j22Fin)
    (ev : ∀ j : Fin 23, wg.W_glob j → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) :
    Fin U →
      Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * Dynamic.logLogFactor n_max)
        (cubbyKickDepth k)).hashBits) :=
  botCubbyHash (Dynamic.logLogFactor n_max) (cubbyKickDepth k)
    (botInPre wg fc x0) (botUSlot (n_max := n_max)) (botCapArg wg fc x22)
    (fun _ => evalMask2 wg (ev 0))
    (fun r _ => evalMaskNR wg fc r 0 (nrHalfLow_six_mul _) (ev _))
    (fun r _ => evalMaskNR wg fc r 1 (nrHalfHigh_six_mul _) (ev _))
    (fun r _ => evalMaskNR wg fc r 2 (nrHalfLow_six_mul _) (ev _))
    (fun _ => evalMaskCap wg (ev j22Fin))
    (fun _ => Unit.unit)

private noncomputable def botHashFromWg {c U k n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (tops : ProbeTops c U n_max) (x0 : wg.W_glob 0) (x22 : wg.W_glob j22Fin)
    (bots : ProbeBots c n_max) :
    Fin U →
      Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * Dynamic.logLogFactor n_max)
        (cubbyKickDepth k)).hashBits) :=
  cubbyHashFromEval wg fc x0 x22 (fun j z => saltedBotEval wg.W_glob tops j (bots j) z)

private theorem botInPre_of_mem {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (x0 : wg.W_glob 0) {u : Fin U} (hu : u ∈ U_fc fc) :
    botInPre wg fc x0 u =
      ⟨⟨inPre01Seed wg.hs5 s0 s1 u, inPre01Seed_lt wg.hth wg.hkey01 s0 s1 u⟩,
        wg.hmem_w0 fc u hu⟩ :=
  dite_eq_left hu

private theorem botCapArg_of_mem {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (x22 : wg.W_glob j22Fin) {u : Fin U} (hu : u ∈ U_fc fc) :
    botCapArg wg fc x22 u = ⟨toW0 u, wg.hmem_w22 fc u hu⟩ :=
  dite_eq_left hu

private theorem cubbyHashFromEval_congr {c U k n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (x0₁ x0₂ : wg.W_glob 0) (x22₁ x22₂ : wg.W_glob j22Fin)
    {ev₁ ev₂ : ∀ j : Fin 23, wg.W_glob j → Fin (2 ^ SuccinctWhp.bCharWhp n_max)}
    {u : Fin U} (hu : u ∈ U_fc fc)
    (h0 : ev₁ 0 ⟨⟨inPre01Seed wg.hs5 s0 s1 u,
        inPre01Seed_lt wg.hth wg.hkey01 s0 s1 u⟩, wg.hmem_w0 fc u hu⟩ =
      ev₂ 0 ⟨⟨inPre01Seed wg.hs5 s0 s1 u,
        inPre01Seed_lt wg.hth wg.hkey01 s0 s1 u⟩, wg.hmem_w0 fc u hu⟩)
    (hNR : ∀ (r : Fin 7) (d : Fin 3) (v : ℕ) (hv : v < 2 ^ (3 * Dynamic.logLogFactor n_max)),
      ev₁ ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩
        ⟨⟨(fc.1.val ||| (fc.2.val <<< SuccinctWhp.bWhp n_max)) |||
            (v <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)),
          wg.hnr_arg_lt fc v hv⟩,
         wg.hmem_wnr fc ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩
           (Nat.ne_of_gt (by linarith)) (by linarith [r.isLt, d.isLt]) v hv⟩ =
      ev₂ ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩
        ⟨⟨(fc.1.val ||| (fc.2.val <<< SuccinctWhp.bWhp n_max)) |||
            (v <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)),
          wg.hnr_arg_lt fc v hv⟩,
         wg.hmem_wnr fc ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩
           (Nat.ne_of_gt (by linarith)) (by linarith [r.isLt, d.isLt]) v hv⟩)
    (h22 : ev₁ j22Fin ⟨toW0 u, wg.hmem_w22 fc u hu⟩ =
      ev₂ j22Fin ⟨toW0 u, wg.hmem_w22 fc u hu⟩) :
    cubbyHashFromEval (k := k) wg fc x0₁ x22₁ ev₁ u =
      cubbyHashFromEval (k := k) wg fc x0₂ x22₂ ev₂ u := by
  have hevNR (r : Fin 7) (d : Fin 3) {m_in m_out : ℕ}
      (hm_in : m_in = 3 * Dynamic.logLogFactor n_max) :
      evalMaskNR wg fc r d hm_in (m_out := m_out)
          (ev₁ ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩) =
        evalMaskNR wg fc r d hm_in (m_out := m_out)
          (ev₂ ⟨1 + 3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩) := by
    funext half
    exact congrArg (maskLowBits m_out) (hNR r d half.val (hm_in ▸ half.isLt))
  have h2 : evalMask2 wg (ev₁ 0) ⟨⟨inPre01Seed wg.hs5 s0 s1 u,
        inPre01Seed_lt wg.hth wg.hkey01 s0 s1 u⟩, wg.hmem_w0 fc u hu⟩ =
      evalMask2 wg (ev₂ 0) ⟨⟨inPre01Seed wg.hs5 s0 s1 u,
        inPre01Seed_lt wg.hth wg.hkey01 s0 s1 u⟩, wg.hmem_w0 fc u hu⟩ :=
    congrArg (maskLowBits _) h0
  have hcap : evalMaskCap (k := k) wg (ev₁ j22Fin) ⟨toW0 u, wg.hmem_w22 fc u hu⟩ =
      evalMaskCap (k := k) wg (ev₂ j22Fin) ⟨toW0 u, wg.hmem_w22 fc u hu⟩ :=
    congrArg (maskLowBits _) h22
  dsimp only [cubbyHashFromEval, botCubbyHash]
  simp only [botInPre_of_mem wg fc x0₁ hu, botInPre_of_mem wg fc x0₂ hu,
    botCapArg_of_mem wg fc x22₁ hu, botCapArg_of_mem wg fc x22₂ hu]
  simp only [h2, hcap, hevNR]

private theorem cubbyKickHash_overSeeds01_eq_botCubbyHash {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (hcubby_fc : ∀ u ∈ U_fc fc,
      facOfSeed0 wg.hs5 s0 u = fc.1.val ∧ cLoc01Seed wg.hs5 s0 s1 u = fc.2.val)
    (tops : ProbeTops c U n_max) (bots : ProbeBots c n_max)
    (x0 : wg.W_glob 0) (x22 : wg.W_glob j22Fin) {u : Fin U} (hu_fc : u ∈ U_fc fc) :
    cubbyKickHash c U k n_max (overSeeds01 c U n_max s0 s1 (fun j =>
        ⟨(tops j).1, (tops j).2, bots j⟩)) u =
      botHashFromWg wg fc tops x0 x22 bots u := by
  let ell := Dynamic.logLogFactor n_max
  let τ : Fin 23 → SingleKickSeed c U n_max := fun j => ⟨(tops j).1, (tops j).2, bots j⟩
  let θ_cur := overSeeds01 c U n_max s0 s1 τ
  have hcomp := cubbyKickHash_eq_composed (k := k) hth hkey θ_cur (f := fc.1) (cl := fc.2)
    (u := u) (by dsimp only [θ_cur]; rw [overSeeds01_zero]; exact (hcubby_fc u hu_fc).1)
    (by
      dsimp only [θ_cur]; rw [overSeeds01_zero, overSeeds01_one]
      exact (hcubby_fc u hu_fc).2)
  rw [hcomp]
  dsimp only [botHashFromWg, cubbyHashFromEval, botCubbyHash, botUSlot, evalMask2,
    evalMaskNR, evalMaskCap]
  refine congrArg (cubbyKickParams k n_max).hashEquiv.symm (Prod.ext ?_ ?_)
  · refine congr_arg₂ (fun b x => nrComposedEquiv (6 * ell) 7 b x) (funext fun r => ?_) ?_
    · dsimp only [nrBlocksSalted, saltedBotEval, maskLowBits, bot23Equiv, θ_cur]
      rw [NRBlockFuncs.mk.injEq]
      refine ⟨funext fun _ => Fin.ext ?_, funext fun _ => Fin.ext ?_,
        funext fun _ => Fin.ext ?_⟩
      all_goals
        dsimp only
        rw [overSeeds01_nrIdx s0 s1 τ r]
        rfl
    · apply Fin.ext
      dsimp only [maskLowBits, saltedBotEval, uSlotOf, θ_cur, bot23Equiv]
      rw [botInPre_of_mem wg fc x0 hu_fc]
      have hin_eq : (⟨inPre01Seed wg.hs5 (θ_cur 0) (θ_cur 1) u,
          inPre01Seed_lt hth wg.hkey01 (θ_cur 0) (θ_cur 1) u⟩ :
          Fin (2 ^ SuccinctWhp.w0Whp U)) =
          ⟨inPre01Seed wg.hs5 s0 s1 u, inPre01Seed_lt hth wg.hkey01 s0 s1 u⟩ := by
        simp only [θ_cur, overSeeds01_zero, overSeeds01_one]
      rw [hin_eq, show overSeeds01 c U n_max s0 s1 τ 2 = τ 0 from
        overSeeds01_probeIdxOf s0 s1 τ 0]
      rfl
  · apply Fin.ext
    dsimp only [maskLowBits, saltedBotEval, cubbyCapBits, cubbyKickParams, cubbyExp,
      θ_cur, bot23Equiv]
    rw [botCapArg_of_mem wg fc x22 hu_fc,
      show overSeeds01 c U n_max s0 s1 τ 24 = τ j22Fin from
        overSeeds01_probeIdxOf s0 s1 τ j22Fin]
    rfl

private theorem cubbyCapBits_le_bCharWhp {c k n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (BallsToSlots.KickTree.standardParams
        (6 * Dynamic.logLogFactor n_max) (cubbyKickDepth k)).capBits ≤
      SuccinctWhp.bCharWhp n_max := by
  have h640 := bCharWhp_ge_mul_ell hth
  have hcb := cubbyCapBits_le_cubbyExp k n_max
  change cubbyCapBits k n_max ≤ SuccinctWhp.bCharWhp n_max
  unfold cubbyExp at hcb
  omega

private theorem expect_botHashFromWg_le {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (tops : ProbeTops c U n_max)
    (hg : ∀ j : Fin 23,
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) (wg.W_glob j) (tops j).1 (tops j).2)
    (Sx : Finset (Fin U)) (x : Fin U)
    (hx_pre : x ∉ Sx) (hlt_pre : #Sx < cubbySize n_max) (hsub_Sx : insert x Sx ⊆ U_fc fc)
    (x0 : wg.W_glob 0) (x22 : wg.W_glob j22Fin) :
    𝔼 bots : ProbeBots c n_max,
      ((BallsToSlots.KickTree.standardParams (6 * Dynamic.logLogFactor n_max)
          (cubbyKickDepth k)).snapshotProbeBound
        (botHashFromWg wg fc tops x0 x22 bots) Sx x : ℝ) ≤
      164 * ((max (Nat.iterLog (cubbyKickDepth k + 1)
        (2 ^ (6 * Dynamic.logLogFactor n_max))) 1 : ℕ) : ℝ) := by
  have h640 := bCharWhp_ge_mul_ell hth
  have hell10 : 10 ≤ Dynamic.logLogFactor n_max := by
    have := sixtyFive_le_logLogFactor hth
    omega
  have hhl := nrHalfLow_six_mul (Dynamic.logLogFactor n_max)
  have hhh := nrHalfHigh_six_mul (Dynamic.logLogFactor n_max)
  obtain ⟨_, hinj_u01⟩ := inPre01Seed_disj_and_inj hth wg.hkey01 s0 s1
  change 𝔼 bots : ProbeBots c n_max,
      ((BallsToSlots.KickTree.standardParams (6 * Dynamic.logLogFactor n_max)
          (cubbyKickDepth k)).snapshotProbeBound
        (botCubbyHash (Dynamic.logLogFactor n_max) (cubbyKickDepth k)
          (botInPre wg fc x0) (botUSlot (n_max := n_max)) (botCapArg wg fc x22)
          (botH2 wg tops) (botH₀ wg fc tops) (botH₁ wg fc tops) (botH₂ wg fc tops)
          (botHCap wg tops) bots) Sx x : ℝ) ≤
      164 * ((max (Nat.iterLog (cubbyKickDepth k + 1)
        (2 ^ (6 * Dynamic.logLogFactor n_max))) 1 : ℕ) : ℝ)
  refine (expect_cubbySnapshotProbeBound_bot_le hell10 (cubbyKickDepth k)
    (S := Sx) hlt_pre.le (x := x) hx_pre
    (botInPre wg fc x0) (botUSlot (n_max := n_max))
    (fun a ha b hb hinp hus => by
      rw [botInPre_of_mem wg fc x0 (hsub_Sx ha), botInPre_of_mem wg fc x0 (hsub_Sx hb)] at hinp
      exact hinj_u01 a b (Subtype.mk.inj hinp) (Fin.mk.inj hus))
    (botCapArg wg fc x22)
    (fun a ha b hb h => by
      have ha' : a ∈ insert x Sx := Finset.mem_insert_of_mem ha
      have hb' : b ∈ insert x Sx := Finset.mem_insert_of_mem hb
      rw [botCapArg_of_mem wg fc x22 (hsub_Sx ha'), botCapArg_of_mem wg fc x22 (hsub_Sx hb')] at h
      exact Fin.ext (Fin.mk.inj (Subtype.mk.inj h)))
    (botH2 wg tops)
    (((isKWise_saltedBotEval hth wg.W_glob tops hg 0).mono (hk3_indep n_max)).maskLowBits
      (show 6 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bCharWhp n_max by omega))
    (botH₀ wg fc tops) (botH₁ wg fc tops) (botH₂ wg fc tops)
    (fun r => (isKWise_nrBotMaskFn hth wg fc tops hg r 0 hhl (by omega)).mono (by decide))
    (fun r => isKWise_nrBotMaskFn hth wg fc tops hg r 1 hhh (by omega))
    (fun r => isKWise_nrBotMaskFn hth wg fc tops hg r 2 hhl (by omega))
    (botHCap wg tops)
    ((((isKWise_saltedBotEval hth wg.W_glob tops hg j22Fin).mono
      (hk3_indep n_max)).maskLowBits (cubbyCapBits_le_bCharWhp hth)).mono
        (by decide))).trans_eq ?_
  rw [Nat.cast_max, Nat.cast_one]

private theorem expect_snapCubby_bot_le {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (hcubby_fc : ∀ u ∈ U_fc fc,
      facOfSeed0 wg.hs5 s0 u = fc.1.val ∧ cLoc01Seed wg.hs5 s0 s1 u = fc.2.val)
    (tops : ProbeTops c U n_max)
    (hg : ∀ j : Fin 23,
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) (wg.W_glob j) (tops j).1 (tops j).2)
    (Sx : Finset (Fin U)) (x : Fin U)
    (hx_pre : x ∉ Sx) (hlt_pre : #Sx < cubbySize n_max) (hsub_Sx : insert x Sx ⊆ U_fc fc) :
    𝔼 bots : ProbeBots c n_max,
      ((cubbyKickParams k n_max).snapshotProbeBound
        (cubbyKickHash c U k n_max
          (overSeeds01 c U n_max s0 s1 (fun j => ⟨(tops j).1, (tops j).2, bots j⟩)))
        Sx x : ℝ) ≤
      1148 * ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ) := by
  have hx_fc : x ∈ U_fc fc := hsub_Sx (Finset.mem_insert_self _ _)
  let x0 : wg.W_glob 0 :=
    ⟨⟨inPre01Seed wg.hs5 s0 s1 x, inPre01Seed_lt wg.hth wg.hkey01 s0 s1 x⟩,
      wg.hmem_w0 fc x hx_fc⟩
  let x22 : wg.W_glob j22Fin := ⟨toW0 x, wg.hmem_w22 fc x hx_fc⟩
  have hbot_x := expect_botHashFromWg_le hth (k := k) wg fc tops hg Sx x hx_pre hlt_pre hsub_Sx
    x0 x22
  have h1148 : 164 * ((max (Nat.iterLog (cubbyKickDepth k + 1)
        (2 ^ (6 * Dynamic.logLogFactor n_max))) 1 : ℕ) : ℝ) ≤
      1148 * ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ) := by
    have hb := max_iterLog_cubbySize_le_seven_mul hth k
    unfold cubbySize cubbyExp at hb
    exact_mod_cast (by omega :
      164 * max (Nat.iterLog (cubbyKickDepth k + 1) (2 ^ (6 * Dynamic.logLogFactor n_max))) 1 ≤
        1148 * max (Nat.iterLog (k + 1) n_max) 1)
  refine (le_of_eq ?_).trans (hbot_x.trans h1148)
  refine Finset.expect_congr rfl fun bots _ => congrArg (Nat.cast : ℕ → ℝ) ?_
  exact (cubbyKickParams k n_max).snapshotProbeBound_congr fun _ ha =>
    cubbyKickHash_overSeeds01_eq_botCubbyHash hth hkey wg fc hcubby_fc tops bots x0 x22
      (hsub_Sx ha)

/-! ### Section 4: Cross-cubby `2m`-th moment probe-sum concentration -/

private theorem cubbyCap_le_seven_pow7 (n_max : ℕ) :
    (cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ) ≤ 7 * (slabScale n_max : ℝ) ^ 7 := by
  have hce_le_L : 1 + cubbyExp n_max ≤ 7 * slabScale n_max := by
    unfold cubbyExp
    have h1 : Dynamic.logLogFactor n_max ≤ slabScale n_max := (@Nat.lt_two_pow_self _).le
    have h2L := two_le_slabScale n_max
    omega
  have hnat : cubbySize n_max * (1 + cubbyExp n_max) ≤ 7 * (slabScale n_max) ^ 7 := by
    rw [cubbySize_eq_slabScale_pow]
    calc (slabScale n_max) ^ 6 * (1 + cubbyExp n_max)
        ≤ (slabScale n_max) ^ 6 * (7 * slabScale n_max) := Nat.mul_le_mul_left _ hce_le_L
      _ = 7 * (slabScale n_max) ^ 7 := by ring
  exact_mod_cast hnat

private theorem sixtyFour_le_nMax_of_th {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    64 ≤ n_max :=
  have hbm := le_bMinKick c
  (by decide : 64 ≤ 2 ^ 6).trans
    ((Nat.pow_le_pow_right two_pos (by omega : 6 ≤ bMinKick c)).trans hth)

private theorem mCap_pos (n_max : ℕ) :
    0 < (cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ) :=
  mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) (by positivity)

private theorem mConc_le_slabScale_sq_real {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (mConc c n_max : ℝ) ≤ (slabScale n_max : ℝ) ^ 2 := by
  have hm := mConc_scaled_le_slabScale_sq hth (k := 1) (by decide)
  exact_mod_cast (by omega : mConc c n_max ≤ (slabScale n_max) ^ 2)

private theorem nat_mul_slabScale_pow9_le_nMax_mul {c n_max M_n k : ℕ}
    (hth : kickThreshold c ≤ n_max) (hM_n_pos : 0 < M_n) (hk : k ≤ slabScale n_max) :
    (k : ℝ) * (slabScale n_max : ℝ) ^ 9 ≤ (n_max : ℝ) * (M_n : ℝ) := by
  have h3 : k ≤ (slabScale n_max) ^ 3 := hk.trans (Nat.le_self_pow (by decide) _)
  have hr : (k : ℝ) * (slabScale n_max : ℝ) ^ 9 ≤ (n_max : ℝ) := by
    exact_mod_cast ((Nat.mul_le_mul_right _ h3).trans_eq (by ring)).trans
      (slabScale_pow12_le_nMax hth)
  exact hr.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hM_n_pos))

private theorem conc_algebra_mean {c n_max M_n : ℕ} (hth : kickThreshold c ≤ n_max)
    (hM_n_pos : 0 < M_n) :
    2 * (mConc c n_max : ℝ) ≤
      3 * (1148 * (n_max : ℝ) * (M_n : ℝ) /
        ((cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ))) := by
  let M_cap : ℝ := (cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ)
  have hM_cap_pos : 0 < M_cap := mCap_pos n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  have h2 := nat_mul_slabScale_pow9_le_nMax_mul hth hM_n_pos (k := 14) (by omega)
  change 2 * (mConc c n_max : ℝ) ≤ 3 * (1148 * (n_max : ℝ) * (M_n : ℝ) / M_cap)
  rw [← mul_div_assoc, le_div_iff₀ hM_cap_pos]
  have hmul : 2 * (mConc c n_max : ℝ) * M_cap ≤ (14 : ℕ) * (slabScale n_max : ℝ) ^ 9 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (mConc_le_slabScale_sq_real hth) zero_le_two)
      (cubbyCap_le_seven_pow7 n_max) (by positivity) (by positivity)).trans_eq <| by
        push_cast
        ring
  linarith [show (0 : ℝ) ≤ (n_max : ℝ) * (M_n : ℝ) by positivity]

private theorem conc_algebra_ratio {c n_max M_n : ℕ} (hth : kickThreshold c ≤ n_max)
    (hM_n_pos : 0 < M_n) :
    3 * (mConc c n_max : ℝ) * (1148 * (n_max : ℝ) * (M_n : ℝ) /
        ((cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ))) /
      (152 * (n_max : ℝ) * (M_n : ℝ) /
        ((cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ))) ^ 2 ≤ (1 : ℝ) / 2 := by
  let M_cap : ℝ := (cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ)
  have hM_cap_pos : 0 < M_cap := mCap_pos n_max
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hprod1 : (mConc c n_max : ℝ) * M_cap ≤ 7 * (slabScale n_max : ℝ) ^ 9 :=
    (mul_le_mul (mConc_le_slabScale_sq_real hth) (cubbyCap_le_seven_pow7 n_max)
      (by positivity) (by positivity)).trans_eq (by ring)
  have h2 : 24108 * (slabScale n_max : ℝ) ^ 9 ≤ 11552 * ((n_max : ℝ) * (M_n : ℝ)) := by
    have hr := nat_mul_slabScale_pow9_le_nMax_mul hth hM_n_pos (k := 24108) (by omega)
    norm_num at hr
    linarith [show (0 : ℝ) ≤ (n_max : ℝ) * (M_n : ℝ) by positivity]
  change 3 * (mConc c n_max : ℝ) * (1148 * (n_max : ℝ) * (M_n : ℝ) / M_cap) /
      (152 * (n_max : ℝ) * (M_n : ℝ) / M_cap) ^ 2 ≤ (1 : ℝ) / 2
  rw [div_le_iff₀ (by positivity),
    show 3 * (mConc c n_max : ℝ) * (1148 * (n_max : ℝ) * (M_n : ℝ) / M_cap) =
      (3444 * ((mConc c n_max : ℝ) * M_cap) * ((n_max : ℝ) * (M_n : ℝ))) / M_cap ^ 2 by
      field_simp [hM_cap_pos.ne']
      ring,
    show (1 : ℝ) / 2 * (152 * (n_max : ℝ) * (M_n : ℝ) / M_cap) ^ 2 =
      (11552 * ((n_max : ℝ) * (M_n : ℝ)) * ((n_max : ℝ) * (M_n : ℝ))) / M_cap ^ 2 by
      rw [div_pow]
      ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hstep : 3444 * ((mConc c n_max : ℝ) * M_cap) ≤ 11552 * ((n_max : ℝ) * (M_n : ℝ)) := by
    linarith
  gcongr

private noncomputable def wgW0Sigma {c U n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (u : U_fc fc) : Σ j : Fin 23, wg.W_glob j :=
  ⟨0, wgW0Arg wg fc u⟩

private def wgNrSigma {c U n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (q : Fin 21 × Fin (2 ^ (3 * Dynamic.logLogFactor n_max))) : Σ j : Fin 23, wg.W_glob j :=
  ⟨⟨1 + q.1.val, by
      have hq := q.1.isLt
      omega⟩,
    wgNrArg wg fc ⟨1 + q.1.val, by
        have hq := q.1.isLt
        omega⟩
      (by
        change 1 + q.1.val ≠ 0
        omega)
      (by
        have hq := q.1.isLt
        change 1 + q.1.val < 22
        omega) q.2⟩

private noncomputable def wgW22Sigma {c U n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (u : U_fc fc) : Σ j : Fin 23, wg.W_glob j :=
  ⟨j22Fin, wgW22Arg wg fc u⟩

private noncomputable def probeDomainFc {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) :
    Finset (Σ j : Fin 23, wg.W_glob j) :=
  ((U_fc fc).attach.image (wgW0Sigma wg fc)) ∪
    (((Finset.univ : Finset (Fin 21 × Fin (2 ^ (3 * Dynamic.logLogFactor n_max))))).image
      (wgNrSigma wg fc)) ∪
    ((U_fc fc).attach.image (wgW22Sigma wg fc))

private theorem card_probeDomainFc_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (hU_card : ∀ fc, #(U_fc fc) ≤ cubbySize n_max * cubbySize n_max)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) :
    #(probeDomainFc wg fc) ≤ 3 * (slabScale n_max) ^ 12 := by
  classical
  set L := slabScale n_max
  have hL3 : 2 ^ (3 * Dynamic.logLogFactor n_max) = L ^ 3 := by
    dsimp only [L, slabScale]
    rw [← Nat.pow_mul, Nat.mul_comm _ 3]
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hU_L12 : #(U_fc fc) ≤ L ^ 12 :=
    (hU_card fc).trans_eq <| by
      rw [cubbySize_eq_slabScale_pow]
      ring
  have hcU {f : U_fc fc → Σ j : Fin 23, wg.W_glob j} : #((U_fc fc).attach.image f) ≤ L ^ 12 :=
    Finset.card_image_le.trans ((Finset.card_attach (s := U_fc fc)).le.trans hU_L12)
  have hc2 : #(((Finset.univ : Finset (Fin 21 × Fin (2 ^ (3 * Dynamic.logLogFactor n_max))))).image
      (wgNrSigma wg fc)) ≤ L ^ 12 :=
    Finset.card_image_le.trans <| by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hL3]
      exact (Nat.mul_le_mul (by omega : 21 ≤ L)
        (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 11))).trans_eq (by ring)
  unfold probeDomainFc
  exact ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hcU hc2)) hcU)).trans_eq
    (by ring)

private theorem mem_probeDomainFc_w0 {c U n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    {wg : ProbeWGlob c U n_max s0 s1 U_fc}
    {fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)}
    {p : Σ j : Fin 23, wg.W_glob j} (hp : p ∈ probeDomainFc wg fc) (hp0 : p.1.val = 0) :
    ∃ u : U_fc fc, wgW0Sigma wg fc u = p := by
  classical
  simp only [probeDomainFc, Finset.mem_union, Finset.mem_image] at hp
  rcases hp with (⟨u, _, rfl⟩ | ⟨q, _, rfl⟩) | ⟨_, _, rfl⟩
  · exact ⟨u, rfl⟩
  all_goals
    dsimp only [wgNrSigma, wgW22Sigma] at hp0
    omega

private theorem mem_probeDomainFc_nr {c U n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    {wg : ProbeWGlob c U n_max s0 s1 U_fc}
    {fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)}
    {p : Σ j : Fin 23, wg.W_glob j} (hp : p ∈ probeDomainFc wg fc)
    (hp0 : p.1.val ≠ 0) (hp22 : p.1.val < 22) :
    ∃ q : Fin 21 × Fin (2 ^ (3 * Dynamic.logLogFactor n_max)), wgNrSigma wg fc q = p := by
  classical
  simp only [probeDomainFc, Finset.mem_union, Finset.mem_image] at hp
  rcases hp with (⟨_, _, rfl⟩ | ⟨q, _, rfl⟩) | ⟨_, _, rfl⟩
  · exact absurd rfl hp0
  · exact ⟨q, rfl⟩
  · dsimp only [wgW22Sigma] at hp22
    omega

private theorem mem_probeDomainFc_w22 {c U n_max : ℕ} {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    {wg : ProbeWGlob c U n_max s0 s1 U_fc}
    {fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)}
    {p : Σ j : Fin 23, wg.W_glob j} (hp : p ∈ probeDomainFc wg fc)
    (hp0 : p.1.val ≠ 0) (hp22 : ¬ p.1.val < 22) :
    ∃ u : U_fc fc, wgW22Sigma wg fc u = p := by
  classical
  simp only [probeDomainFc, Finset.mem_union, Finset.mem_image] at hp
  rcases hp with (⟨_, _, rfl⟩ | ⟨q, _, rfl⟩) | ⟨u, _, rfl⟩
  · exact absurd rfl hp0
  · have := q.1.isLt
    dsimp only [wgNrSigma] at hp22
    omega
  · exact ⟨u, rfl⟩

private theorem pairwise_disjoint_probeDomainFc {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (hcubby_fc : ∀ fc, ∀ u ∈ U_fc fc,
      facOfSeed0 wg.hs5 s0 u = fc.1.val ∧ cLoc01Seed wg.hs5 s0 s1 u = fc.2.val)
    (hU_disj : ((Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max) ×
        Fin (cubbiesPerFac n_max))) : Set _).Pairwise fun f₁ f₂ => Disjoint (U_fc f₁) (U_fc f₂)) :
    ((Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max) ×
        Fin (cubbiesPerFac n_max))) : Set _).Pairwise fun f₁ f₂ =>
      Disjoint (probeDomainFc wg f₁) (probeDomainFc wg f₂) := by
  obtain ⟨hdisj_inPre, _⟩ := inPre01Seed_disj_and_inj hth wg.hkey01 s0 s1
  intro fc₁ _ fc₂ _ hne
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
  by_cases hp0 : p.1.val = 0
  · obtain ⟨u₁, hu₁⟩ := mem_probeDomainFc_w0 hp₁ hp0
    obtain ⟨u₂, hu₂⟩ := mem_probeDomainFc_w0 hp₂ hp0
    have hinp := Fin.mk.inj (Subtype.mk.inj (eq_of_heq (Sigma.mk.inj (hu₁.trans hu₂.symm)).2))
    obtain ⟨hf₁, hc₁⟩ := hcubby_fc fc₁ u₁.val u₁.property
    obtain ⟨hf₂, hc₂⟩ := hcubby_fc fc₂ u₂.val u₂.property
    have hsame : ¬ (facOfSeed0 wg.hs5 s0 u₁.val ≠ facOfSeed0 wg.hs5 s0 u₂.val ∨
        cLoc01Seed wg.hs5 s0 s1 u₁.val ≠ cLoc01Seed wg.hs5 s0 s1 u₂.val) :=
      fun hd => hdisj_inPre u₁.val u₂.val hd (Fin.ext hinp)
    push Not at hsame
    exact Prod.ext (Fin.ext (hf₁.symm.trans (hsame.1.trans hf₂)))
      (Fin.ext (hc₁.symm.trans (hsame.2.trans hc₂)))
  · by_cases hp22 : p.1.val < 22
    · obtain ⟨_, hq₁⟩ := mem_probeDomainFc_nr hp₁ hp0 hp22
      obtain ⟨_, hq₂⟩ := mem_probeDomainFc_nr hp₂ hp0 hp22
      have hval := congrArg (fun x : Σ j : Fin 23, wg.W_glob j => x.2.val.val)
        (hq₁.trans hq₂.symm)
      dsimp only [wgNrSigma, wgNrArg, nrPackedWord] at hval
      have hpfx := (or_shift_inj (nrPrefix_lt_two_pow_sh fc₁.1 fc₁.2)
        (nrPrefix_lt_two_pow_sh fc₂.1 fc₂.2) hval).1
      have hpair := or_shift_inj fc₁.1.isLt fc₂.1.isLt hpfx
      exact Prod.ext (Fin.ext hpair.1) (Fin.ext hpair.2)
    · obtain ⟨u₁, hu₁⟩ := mem_probeDomainFc_w22 hp₁ hp0 hp22
      obtain ⟨u₂, hu₂⟩ := mem_probeDomainFc_w22 hp₂ hp0 hp22
      have hu_eq : u₁.val = u₂.val :=
        Fin.ext (Fin.mk.inj (Subtype.mk.inj (eq_of_heq (Sigma.mk.inj (hu₁.trans hu₂.symm)).2)))
      exact False.elim (Finset.disjoint_left.mp
        (hU_disj (Finset.mem_univ _) (Finset.mem_univ _) hne) u₁.property
        (hu_eq ▸ u₂.property))

private noncomputable def restrEval {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (ρ : probeDomainFc wg fc → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (j : Fin 23) (z : wg.W_glob j) : Fin (2 ^ SuccinctWhp.bCharWhp n_max) :=
  open scoped Classical in
  if h : (⟨j, z⟩ : Σ j : Fin 23, wg.W_glob j) ∈ probeDomainFc wg fc then
    ρ ⟨⟨j, z⟩, h⟩
  else ⟨0, Nat.two_pow_pos _⟩

private noncomputable def hashFromRestr {c U k n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (ρ : probeDomainFc wg fc → Fin (2 ^ SuccinctWhp.bCharWhp n_max))
    (u : Fin U) : Fin (2 ^ (cubbyKickParams k n_max).hashBits) :=
  open scoped Classical in
  if hu : u ∈ U_fc fc then
    cubbyHashFromEval wg fc (wgW0Arg wg fc ⟨u, hu⟩) (wgW22Arg wg fc ⟨u, hu⟩)
      (restrEval wg fc ρ) u
  else ⟨0, Nat.two_pow_pos _⟩

private theorem sigma_wg_ext {c U n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    {wg : ProbeWGlob c U n_max s0 s1 U_fc}
    {j₁ j₂ : Fin 23} (hj : j₁ = j₂)
    {w₁ : wg.W_glob j₁} {w₂ : wg.W_glob j₂} (hw : w₁.val = w₂.val) :
    (⟨j₁, w₁⟩ : Σ j : Fin 23, wg.W_glob j) = ⟨j₂, w₂⟩ := by
  subst hj
  exact congrArg (Sigma.mk j₁) (Subtype.ext hw)

private theorem hashFromRestr_restrict_eq {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    {s0 s1 : SingleKickSeed c U n_max}
    {U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)}
    (wg : ProbeWGlob c U n_max s0 s1 U_fc)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (hcubby_fc : ∀ u ∈ U_fc fc,
      facOfSeed0 wg.hs5 s0 u = fc.1.val ∧ cLoc01Seed wg.hs5 s0 s1 u = fc.2.val)
    (tops : ProbeTops c U n_max) (bots : ProbeBots c n_max) {u : Fin U} (hu : u ∈ U_fc fc) :
    let H_pi (b : ProbeBots c n_max) (p : Σ j : Fin 23, wg.W_glob j) :=
      saltedBotEval wg.W_glob tops p.1 (b p.1) p.2
    hashFromRestr wg fc ((probeDomainFc wg fc).restrict (H_pi bots)) u =
      cubbyKickHash c U k n_max (overSeeds01 c U n_max s0 s1
        ((probeEquiv23 c U n_max).symm (tops, bots))) u := by
  intro H_pi
  let x0 : wg.W_glob 0 := wgW0Arg wg fc ⟨u, hu⟩
  let x22 : wg.W_glob j22Fin := wgW22Arg wg fc ⟨u, hu⟩
  have hagree {j : Fin 23} {z : wg.W_glob j}
      (hp : (⟨j, z⟩ : Σ j : Fin 23, wg.W_glob j) ∈ probeDomainFc wg fc) :
      restrEval wg fc ((probeDomainFc wg fc).restrict (H_pi bots)) j z =
        saltedBotEval wg.W_glob tops j (bots j) z :=
    dite_eq_left hp
  dsimp only [hashFromRestr]
  simp only [hu, ↓reduceDIte]
  refine (cubbyHashFromEval_congr
    (ev₁ := restrEval wg fc ((probeDomainFc wg fc).restrict (H_pi bots)))
    (ev₂ := fun j z => saltedBotEval wg.W_glob tops j (bots j) z)
    wg fc _ x0 _ x22 hu
    (hagree (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩))))
    (fun r d v hv => hagree (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(⟨3 * r.val + d.val, by linarith [r.isLt, d.isLt]⟩, ⟨v, hv⟩),
        Finset.mem_univ _,
        sigma_wg_ext (Fin.ext (Nat.add_assoc 1 (3 * r.val) d.val).symm) rfl⟩))))
    (hagree (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩)))).trans
    (cubbyKickHash_overSeeds01_eq_botCubbyHash hth hkey wg fc hcubby_fc tops bots x0 x22 hu).symm

private theorem sum_card_le_nMax_of_le_cubbySize {U n_max : ℕ}
    (A : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U))
    (hA_card : ∀ fc, #(A fc) ≤ cubbySize n_max) :
    (∑ fc, #(A fc)) ≤ n_max := by
  calc (∑ fc, #(A fc))
      ≤ ∑ _ : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
          cubbySize n_max := Finset.sum_le_sum fun fc _ => hA_card fc
    _ = SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul, mul_assoc]
    _ ≤ n_max := numFac_mul_cubbies_mul_cubbySize_le n_max

private structure SnapOpsCtx (c U n_max : ℕ) (s0 s1 : SingleKickSeed c U n_max) where
  /-- Per-cubby surviving active key sets. -/
  A : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)
  /-- Per-key insertion-time active-set upper bounds `S fc x` (`x.val ∉ S fc x`). -/
  S : ∀ fc, A fc → Finset (Fin U)
  /-- Per-cubby universe support containing `insert x.val (S fc x)`. -/
  U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)
  /-- Global active double-tabulation evaluation support across `Seeds 2..24`. -/
  wg : ProbeWGlob c U n_max s0 s1 U_fc
  hA_card : ∀ fc, #(A fc) ≤ cubbySize n_max
  hS_spec : ∀ fc (x : A fc), x.val ∉ S fc x ∧ #(S fc x) < cubbySize n_max
  hU_sub_x : ∀ fc (x : A fc), insert x.val (S fc x) ⊆ U_fc fc
  hU_card : ∀ fc, #(U_fc fc) ≤ cubbySize n_max * cubbySize n_max
  hcubby_fc : ∀ fc, ∀ u ∈ U_fc fc,
    facOfSeed0 wg.hs5 s0 u = fc.1.val ∧ cLoc01Seed wg.hs5 s0 s1 u = fc.2.val
  hU_disj : ((Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max) ×
      Fin (cubbiesPerFac n_max))) : Set _).Pairwise fun f₁ f₂ => Disjoint (U_fc f₁) (U_fc f₂)

private noncomputable def snapCubbyScore {c U k n_max : ℕ}
    {s0 s1 : SingleKickSeed c U n_max} (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (h : Fin U → Fin (2 ^ (cubbyKickParams k n_max).hashBits)) : ℕ :=
  ∑ x ∈ (ctx.A fc).attach,
    (cubbyKickParams k n_max).snapshotProbeBound h (ctx.S fc x) x.val

private theorem snapCubbyScore_hashFromRestr_eq {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    {s0 s1 : SingleKickSeed c U n_max} (ctx : SnapOpsCtx c U n_max s0 s1)
    (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max))
    (tops : ProbeTops c U n_max) (bots : ProbeBots c n_max) :
    snapCubbyScore (k := k) ctx fc (hashFromRestr ctx.wg fc
        ((probeDomainFc ctx.wg fc).restrict
          (fun p => saltedBotEval ctx.wg.W_glob tops p.1 (bots p.1) p.2))) =
      snapCubbyScore ctx fc (cubbyKickHash c U k n_max (overSeeds01 c U n_max s0 s1
        ((probeEquiv23 c U n_max).symm (tops, bots)))) :=
  Finset.sum_congr rfl fun x _ => (cubbyKickParams k n_max).snapshotProbeBound_congr fun _ hu =>
    hashFromRestr_restrict_eq hth hkey ctx.wg fc (ctx.hcubby_fc fc) tops bots
      (ctx.hU_sub_x fc x hu)

private theorem snapCubby_score_mean_le {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    {s0 s1 : SingleKickSeed c U n_max} (ctx : SnapOpsCtx c U n_max s0 s1)
    (tops : ProbeTops c U n_max)
    (hg : ∀ j : Fin 23,
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) (ctx.wg.W_glob j) (tops j).1 (tops j).2) :
    let M_cap : ℝ := (cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ)
    let H_pi (b : ProbeBots c n_max) (p : Σ j : Fin 23, ctx.wg.W_glob j) :=
      saltedBotEval ctx.wg.W_glob tops p.1 (b p.1) p.2
    ∑ fc, (𝔼 bots : ProbeBots c n_max, (snapCubbyScore (k := k) ctx fc
        (hashFromRestr ctx.wg fc ((probeDomainFc ctx.wg fc).restrict (H_pi bots))) : ℝ) / M_cap) ≤
      1148 * (n_max : ℝ) * ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ) / M_cap := by
  intro M_cap H_pi
  have hM_cap_pos : 0 < M_cap := mCap_pos n_max
  rw [le_div_iff₀ hM_cap_pos, Finset.sum_mul]
  have hfc_exp fc :
      (𝔼 bots : ProbeBots c n_max, (snapCubbyScore (k := k) ctx fc
          (hashFromRestr ctx.wg fc ((probeDomainFc ctx.wg fc).restrict (H_pi bots))) : ℝ) /
          M_cap) * M_cap ≤
        1148 * (#(ctx.A fc) : ℝ) * ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ) := by
    rw [← Finset.expect_div, div_mul_cancel₀ _ hM_cap_pos.ne']
    dsimp only [H_pi]
    simp_rw [snapCubbyScore_hashFromRestr_eq hth hkey ctx fc tops, snapCubbyScore, Nat.cast_sum]
    rw [Finset.expect_sum_comm Finset.univ (ctx.A fc).attach]
    refine (Finset.sum_le_sum fun x _ => expect_snapCubby_bot_le hth hkey ctx.wg fc
      (ctx.hcubby_fc fc) tops hg (ctx.S fc x) x.val
      (ctx.hS_spec fc x).1
      (ctx.hS_spec fc x).2 (ctx.hU_sub_x fc x)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, Nat.cast_max, Nat.cast_one]
    ring
  refine (Finset.sum_le_sum fun fc _ => hfc_exp fc).trans ?_
  have hact_r : (∑ fc, (#(ctx.A fc) : ℝ)) ≤ n_max := by
    exact_mod_cast sum_card_le_nMax_of_le_cubbySize ctx.A ctx.hA_card
  rw [show (∑ fc, 1148 * (#(ctx.A fc) : ℝ) *
        ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ)) =
      1148 * (∑ fc, (#(ctx.A fc) : ℝ)) *
        ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ) by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]]
  gcongr

private theorem snapCubby_dens_abs_le {c U k n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    {s0 s1 : SingleKickSeed c U n_max} (ctx : SnapOpsCtx c U n_max s0 s1)
    (tops : ProbeTops c U n_max)
    (hg : ∀ j : Fin 23,
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) (ctx.wg.W_glob j) (tops j).1 (tops j).2)
    (hmean : ∑ fc, (𝔼 bots : ProbeBots c n_max, (snapCubbyScore (k := k) ctx fc
        (hashFromRestr ctx.wg fc ((probeDomainFc ctx.wg fc).restrict
          (fun p => saltedBotEval ctx.wg.W_glob tops p.1 (bots p.1) p.2))) : ℝ) /
        ((cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ))) ≤
      1148 * (n_max : ℝ) * ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ) /
        ((cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ))) :
    (Finset.dens {bots : ProbeBots c n_max |
        152 * (n_max : ℝ) * ((max (Nat.iterLog (k + 1) n_max) 1 : ℕ) : ℝ) /
          ((cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ)) ≤
        |∑ fc, ((snapCubbyScore (k := k) ctx fc (hashFromRestr ctx.wg fc
            ((probeDomainFc ctx.wg fc).restrict
              (fun p => saltedBotEval ctx.wg.W_glob tops p.1 (bots p.1) p.2))) : ℝ) /
            ((cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ)) -
          𝔼 bots' : ProbeBots c n_max, (snapCubbyScore (k := k) ctx fc (hashFromRestr ctx.wg fc
            ((probeDomainFc ctx.wg fc).restrict
              (fun p => saltedBotEval ctx.wg.W_glob tops p.1 (bots' p.1) p.2))) : ℝ) /
            ((cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ)))|} : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have hn64 : 64 ≤ n_max := sixtyFour_le_nMax_of_th hth
  let M_n := max (Nat.iterLog (k + 1) n_max) 1
  have hM_n_pos : 0 < M_n := by dsimp only [M_n]; positivity
  let M_cap : ℝ := (cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ)
  have hM_cap_pos : 0 < M_cap := mCap_pos n_max
  have hscore_Icc : ∀ fc ∈ (Finset.univ : Finset _), ∀ ρ,
      (snapCubbyScore (k := k) ctx fc (hashFromRestr ctx.wg fc ρ) : ℝ) / M_cap ∈ Set.Icc 0 1 := by
    intro fc _ ρ
    refine ⟨by positivity, (div_le_one hM_cap_pos).mpr ?_⟩
    rw [snapCubbyScore, Nat.cast_sum]
    refine (Finset.sum_le_sum (g := fun _ => ((1 + cubbyExp n_max : ℕ) : ℝ)) fun x _ => by
      exact_mod_cast (cubbyKickParams k n_max).snapshotProbeBound_le _ _ x.val).trans ?_
    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ctx.hA_card fc) (by positivity)
  have hconc := dens_abs_sum_restrict_sub_expect_le (one_le_mConc c n_max)
    (IsKWiseIndependentHash.pi_sigma (isKWise_saltedBotEval hth ctx.wg.W_glob tops hg))
    (mConc_mul_scale_pow_le_kIndepKick hth (a := 3) (p := 12) (by decide) (by decide))
    Finset.univ (probeDomainFc ctx.wg)
    (fun fc _ => card_probeDomainFc_le hth ctx.wg ctx.hU_card fc)
    (pairwise_disjoint_probeDomainFc hth ctx.wg ctx.hcubby_fc ctx.hU_disj)
    (fun fc ρ => (snapCubbyScore (k := k) ctx fc (hashFromRestr ctx.wg fc ρ) : ℝ) / M_cap)
    hscore_Icc hmean (conc_algebra_mean hth hM_n_pos) (a := 152 * (n_max : ℝ) * (M_n : ℝ) / M_cap)
    (by positivity)
  have hpow_m : 2 * ((1 : ℝ) / 2) ^ mConc c n_max ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) :=
    (two_mul_half_pow_mConc_le hth).trans (inv_256_pow_five_le_four hth)
  refine hconc.trans (le_trans ?_ hpow_m)
  refine mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (conc_algebra_ratio hth hM_n_pos) _) (by positivity)

private theorem toOuterMeasure_evSnap_fiber_ofReal {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    {s0 s1 : SingleKickSeed c U n_max} (ctx : SnapOpsCtx c U n_max s0 s1)
    (tops : ProbeTops c U n_max)
    (hg : ∀ j : Fin 23,
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) (ctx.wg.W_glob j) (tops j).1 (tops j).2) :
    (PMF.uniformOfFintype (ProbeBots c n_max)).toOuterMeasure
      {bots : ProbeBots c n_max |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc, snapCubbyScore ctx fc (cubbyKickHash c U k n_max
            (overSeeds01 c U n_max s0 s1 ((probeEquiv23 c U n_max).symm (tops, bots))))} ≤
      ENNReal.ofReal (1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  classical
  have hmean := snapCubby_score_mean_le (k := k) hth hkey ctx tops hg
  have habs := snapCubby_dens_abs_le hth ctx tops hg hmean
  let M_n := max (Nat.iterLog (k + 1) n_max) 1
  let M_cap : ℝ := (cubbySize n_max : ℝ) * ((1 + cubbyExp n_max : ℕ) : ℝ)
  have hM_cap_pos : 0 < M_cap := mCap_pos n_max
  let F : Finset (ProbeBots c n_max) := {bots : ProbeBots c n_max | 1300 * n_max * M_n <
    ∑ fc, snapCubbyScore ctx fc (cubbyKickHash c U k n_max (overSeeds01 c U n_max s0 s1
      ((probeEquiv23 c U n_max).symm (tops, bots))))}
  have hdens_le : (F.dens : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
    refine (NNRat.cast_le.mpr (Finset.dens_le_dens fun bots hlt => ?_)).trans habs
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hlt ⊢
    have hgt : 1300 * (n_max : ℝ) * (M_n : ℝ) <
        ∑ fc, (snapCubbyScore (k := k) ctx fc (hashFromRestr ctx.wg fc
          ((probeDomainFc ctx.wg fc).restrict (fun p => saltedBotEval ctx.wg.W_glob tops p.1
            (bots p.1) p.2))) : ℝ) := by
      simp_rw [snapCubbyScore_hashFromRestr_eq hth hkey ctx _ tops bots]
      exact_mod_cast hlt
    have hsum_sc : 1148 * (n_max : ℝ) * (M_n : ℝ) / M_cap +
        152 * (n_max : ℝ) * (M_n : ℝ) / M_cap <
        ∑ fc, (snapCubbyScore (k := k) ctx fc (hashFromRestr ctx.wg fc
          ((probeDomainFc ctx.wg fc).restrict (fun p => saltedBotEval ctx.wg.W_glob tops p.1
            (bots p.1) p.2))) : ℝ) / M_cap := by
      rw [← add_div, ← Finset.sum_div]
      exact (div_lt_div_iff_of_pos_right hM_cap_pos).mpr (by linarith)
    rw [Finset.sum_sub_distrib]
    exact (by linarith [hmean, hsum_sc] : 152 * (n_max : ℝ) * (M_n : ℝ) / M_cap ≤ _).trans
      (le_abs_self _)
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_dens_le _ F ?_ hdens_le
  intro bots h
  simpa only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, M_n] using
    Set.mem_ofPred.mp h

private theorem toOuterMeasure_evSnap_fiber_le {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    {s0 s1 : SingleKickSeed c U n_max} (ctx : SnapOpsCtx c U n_max s0 s1)
    (tops : ProbeTops c U n_max)
    (hg : ∀ j : Fin 23,
      BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) (ctx.wg.W_glob j) (tops j).1 (tops j).2) :
    (PMF.uniformOfFintype (ProbeBots c n_max)).toOuterMeasure
      {bots : ProbeBots c n_max |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc, snapCubbyScore ctx fc (cubbyKickHash c U k n_max
            (overSeeds01 c U n_max s0 s1 ((probeEquiv23 c U n_max).symm (tops, bots))))} ≤
      1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  refine (toOuterMeasure_evSnap_fiber_ofReal hth hkey ctx tops hg).trans_eq ?_
  have hn64 : 64 ≤ n_max := sixtyFour_le_nMax_of_th hth
  simpa using ENNReal.ofReal_div_natCast 1 (256 * n_max ^ (SuccinctWhp.cEff c + 4)) (by positivity)

/-! ### Section 5: Witness construction, `keyBits` dispatch, and cross-cubby bounds -/

private theorem wglob_card_nr_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    #(Finset.univ : Finset ((Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) ×
        Fin (2 ^ (3 * Dynamic.logLogFactor n_max)))) ≤ 8 * n_max := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  have hFL12 := numFac_mul_scale_pow12_le hth
  set L := slabScale n_max
  have hL3 : 2 ^ (3 * Dynamic.logLogFactor n_max) = L ^ 3 := by
    dsimp only [L, slabScale]
    rw [← Nat.pow_mul, Nat.mul_comm _ 3]
  have hcf_ub : cubbiesPerFac n_max ≤ 2 * L ^ 6 :=
    (cubbiesPerFac_lt n_max).le.trans_eq (by
      rw [Nat.pow_succ, Nat.mul_comm, ← cubbySize, cubbySize_eq_slabScale_pow])
  rw [hL3]
  have hL_pos : 0 < L := slabScale_pos n_max
  have h9 : SuccinctWhp.numBucketsWhp n_max * L ^ 9 ≤ n_max :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL_pos (by decide : 9 ≤ 12))).trans hFL12
  calc SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * L ^ 3
      ≤ SuccinctWhp.numBucketsWhp n_max * (2 * L ^ 6) * L ^ 3 := by gcongr
    _ = 2 * (SuccinctWhp.numBucketsWhp n_max * L ^ 9) := by ring
    _ ≤ 8 * n_max := by omega

private noncomputable def mkProbeWGlob {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (s0 s1 : SingleKickSeed c U n_max)
    (U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U)) :
    ProbeWGlob c U n_max s0 s1 U_fc :=
  let hs5 := bkt_hs5 hth
  let hkey01 : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ FeistelQuotient.keyBits U := by
    have := Dynamic.one_le_logLogFactor n_max
    omega
  let AllU : Finset (Fin U) := Finset.univ.biUnion U_fc
  let W_glob (j : Fin 23) : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) :=
    if j.val = 0 then
      AllU.image fun u => ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey01 s0 s1 u⟩
    else if j.val < 22 then
      (Finset.univ : Finset ((Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) ×
          Fin (2 ^ (3 * Dynamic.logLogFactor n_max)))).image fun p =>
        ⟨nrPackedWord p.1 p.2.val, nr_word_lt_w0Whp hkey p.2.isLt⟩
    else AllU.image toW0
  { W_glob := W_glob
    hth := hth
    hkey01 := hkey01
    hs5 := hs5
    hmem_w0 := fun fc u hu => by
      dsimp only [W_glob]
      simp only [Fin.val_zero, ↓reduceIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨fc, Finset.mem_univ _, hu⟩)
    hnr_arg_lt := fun _ _ hv => nr_word_lt_w0Whp hkey hv
    hmem_wnr := fun fc j h0 h22 v hv => by
      dsimp only [W_glob]
      simp only [h0, h22, ↓reduceIte]
      exact Finset.mem_image.mpr ⟨(fc, ⟨v, hv⟩), Finset.mem_univ _, rfl⟩
    hmem_w22 := fun fc u hu => by
      dsimp only [W_glob, j22Fin]
      simp only [show (22 : ℕ) ≠ 0 by decide, show ¬ (22 : ℕ) < 22 by decide, ↓reduceIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨fc, Finset.mem_univ _, hu⟩) }

private theorem mkProbeWGlob_card_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (s0 s1 : SingleKickSeed c U n_max)
    (U_fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U))
    (hAllU : #(Finset.univ.biUnion U_fc) ≤ 8 * n_max) (j : Fin 23) :
    #((mkProbeWGlob hth hkey s0 s1 U_fc).W_glob j) ≤ 8 * n_max := by
  dsimp only [mkProbeWGlob]
  split_ifs
  · exact Finset.card_image_le.trans hAllU
  · exact Finset.card_image_le.trans (wglob_card_nr_le hth)
  · exact Finset.card_image_le.trans hAllU

private noncomputable def mkSnapOpsCtx {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (s0 s1 : SingleKickSeed c U n_max)
    (A : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U))
    (S : ∀ fc, A fc → Finset (Fin U))
    (hA_card : ∀ fc, #(A fc) ≤ cubbySize n_max)
    (hS_spec : ∀ fc (x : A fc), x.val ∉ S fc x ∧ #(S fc x) < cubbySize n_max)
    (hcubby_u : ∀ fc (x : A fc), ∀ u ∈ insert x.val (S fc x),
      ∀ θ : KickSeedPrefix c U n_max 32,
        θ 0 = s0 → θ 1 = s1 →
        (encodeKey c U n_max θ u).fac = fc.1.val ∧
          (encodeKey c U n_max θ u).cLocal = fc.2.val) :
    SnapOpsCtx c U n_max s0 s1 :=
  open scoped Classical in
  let K := cubbySize n_max
  let U_fc fc : Finset (Fin U) := (A fc).attach.biUnion fun x => insert x.val (S fc x)
  let wg := mkProbeWGlob hth hkey s0 s1 U_fc
  let θBase := overSeeds01 c U n_max s0 s1 (fun _ => s0)
  let hcubby_fc fc u (hu : u ∈ U_fc fc) :
      facOfSeed0 wg.hs5 s0 u = fc.1.val ∧ cLoc01Seed wg.hs5 s0 s1 u = fc.2.val := by
    obtain ⟨x, _, hux⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hf, hc⟩ := hcubby_u fc x u hux θBase rfl rfl
    exact ⟨(encodeKey_fac_eq_facOfSeed0 wg.hs5 θBase u).symm.trans hf,
      (encodeKey_cLocal_eq_cLoc01Seed hth θBase u).symm.trans hc⟩
  { A := A
    S := S
    U_fc := U_fc
    wg := wg
    hA_card := hA_card
    hS_spec := hS_spec
    hU_sub_x := fun fc x =>
      Finset.subset_biUnion_of_mem (fun y : A fc => insert y.val (S fc y)) (Finset.mem_attach _ x)
    hU_card := fun fc => Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => K)
      fun x _ => (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt (hS_spec fc x).2)).trans
      (by
        rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
        exact Nat.mul_le_mul_right K (hA_card fc)))
    hcubby_fc := hcubby_fc
    hU_disj := fun f₁ _ f₂ _ hne => Finset.disjoint_left.mpr fun u hu₁ hu₂ => hne (by
      obtain ⟨hf₁, hc₁⟩ := hcubby_fc f₁ u hu₁
      obtain ⟨hf₂, hc₂⟩ := hcubby_fc f₂ u hu₂
      exact Prod.ext (Fin.ext (hf₁.symm.trans hf₂)) (Fin.ext (hc₁.symm.trans hc₂))) }

private theorem toOuterMeasure_overSeeds01_snapshotProbeSum_gt_le {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
    (s0 s1 : SingleKickSeed c U n_max)
    (A : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U))
    (S : ∀ fc, A fc → Finset (Fin U))
    (hA_card : ∀ fc, #(A fc) ≤ cubbySize n_max)
    (hS_spec : ∀ fc (x : A fc), x.val ∉ S fc x ∧ #(S fc x) < cubbySize n_max)
    (hcubby_u : ∀ fc (x : A fc), ∀ u ∈ insert x.val (S fc x),
      ∀ θ : KickSeedPrefix c U n_max 32,
        θ 0 = s0 → θ 1 = s1 →
        (encodeKey c U n_max θ u).fac = fc.1.val ∧
          (encodeKey c U n_max θ u).cLocal = fc.2.val)
    (hballs_le :
      #(Finset.univ.biUnion fun fc => (A fc).attach.biUnion fun x => insert x.val (S fc x)) ≤
        8 * n_max) :
    (PMF.uniformOfFintype (Fin 23 → SingleKickSeed c U n_max)).toOuterMeasure
      {τ | 1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
        ∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
          let h := cubbyKickHash c U k n_max (overSeeds01 c U n_max s0 s1 τ)
          ∑ x ∈ (A fc).attach, (cubbyKickParams k n_max).snapshotProbeBound h (S fc x) x.val} ≤
      23 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) +
        1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  let ctx := mkSnapOpsCtx hth hkey s0 s1 A S hA_card hS_spec hcubby_u
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (probeEquiv23 c U n_max)
    (fun tops => ∀ j : Fin 23, BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U)
      (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
      (SuccinctWhp.bCharWhp n_max) (kIndepKick n_max) (ctx.wg.W_glob j) (tops j).1 (tops j).2)
    _ ?_ ?_
  · rw [← Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst
      (Equiv.refl (ProbeTops c U n_max × ProbeBots c n_max))]
    exact toOuterMeasure_not_goodGlob_le hth ctx.wg.W_glob
      (mkProbeWGlob_card_le hth hkey s0 s1 ctx.U_fc hballs_le)
  · intro tops hg
    exact toOuterMeasure_evSnap_fiber_le (k := k) hth hkey ctx tops hg

private def proj25Equiv (c U n_max : ℕ) : KickSeedPrefix c U n_max 25 ≃
    (SingleKickSeed c U n_max × SingleKickSeed c U n_max) ×
      (Fin 23 → SingleKickSeed c U n_max) :=
  ((Equiv.arrowCongr (finSumFinEquiv (m := 2) (n := 23)).symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (finTwoArrowEquiv _) (Equiv.refl _))

private theorem ennreal_24_div_256_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (23 : ℝ≥0∞) / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) +
      1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  have hn64 : 64 ≤ n_max := sixtyFour_le_nMax_of_th hth
  rw [← ENNReal.add_div]
  have hlhs : ((23 : ℝ≥0∞) + 1) / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) =
      ((24 : ℕ) : ℝ≥0∞) / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
    push_cast
    norm_num
  have hrhs : (1 : ℝ≥0∞) / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) =
      ((1 : ℕ) : ℝ≥0∞) / ((16 * n_max ^ (SuccinctWhp.cEff c + 3) : ℕ) : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hlhs, hrhs, ENNReal.natCast_div_le_natCast_div_iff (by positivity) (by positivity), one_mul]
  have hpow : n_max ^ (SuccinctWhp.cEff c + 4) = n_max * n_max ^ (SuccinctWhp.cEff c + 3) := by
    rw [show SuccinctWhp.cEff c + 4 = (SuccinctWhp.cEff c + 3) + 1 from rfl, pow_succ']
  rw [hpow]
  have : 24 * 16 ≤ 256 * n_max := by omega
  nlinarith [Nat.zero_le (n_max ^ (SuccinctWhp.cEff c + 3))]

private theorem cubbyKickHash_overSeeds01_proj {c U k n_max : ℕ}
    (θ : KickSeedPrefix c U n_max 32) :
    cubbyKickHash c U k n_max θ =
      cubbyKickHash c U k n_max (overSeeds01 c U n_max (θ 0) (θ 1) (fun j => θ (probeIdxOf j))) :=
  cubbyKickHash_congr_seeds25 θ _ fun idx h25 => by
    have hidx := idx.isLt
    dsimp only [overSeeds01]
    split_ifs with h0 h1
    · exact congrArg θ (Fin.ext h0)
    · exact congrArg θ (Fin.ext h1)
    · exact congrArg θ (Fin.ext <| by
        dsimp only [probeIdxOf]
        omega)

private theorem toOuterMeasure_snapshotProbeSum_gt_le_of_keyBits {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1 ≤
      FeistelQuotient.keyBits U)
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
  classical
  let emb25 : Fin 25 ↪ Fin 32 := Fin.castLEEmb (by decide : 25 ≤ 32)
  let proj25 (θ : KickSeedPrefix c U n_max 32) := ((θ 0, θ 1), fun j => θ (probeIdxOf j))
  have hmap25 : (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).map proj25 =
      PMF.uniformOfFintype _ := by
    have hcomp : proj25 = proj25Equiv c U n_max ∘ fun θ i => θ (emb25 i) := rfl
    rw [hcomp, ← PMF.map_comp,
      Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb25,
      PMF.uniformOfFintype_map_equiv (proj25Equiv c U n_max)]
  have hpre_eq :
      {θ : KickSeedPrefix c U n_max 32 |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc, ∑ x ∈ (AOf (θ 0) (θ 1) fc).attach,
            (cubbyKickParams k n_max).snapshotProbeBound (cubbyKickHash c U k n_max θ)
              (SOf (θ 0) (θ 1) fc x) x.val} =
      proj25 ⁻¹' {q | 1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
        ∑ fc, ∑ x ∈ (AOf q.1.1 q.1.2 fc).attach,
          (cubbyKickParams k n_max).snapshotProbeBound
            (cubbyKickHash c U k n_max (overSeeds01 c U n_max q.1.1 q.1.2 q.2))
            (SOf q.1.1 q.1.2 fc x) x.val} := by
    ext θ; simp only [Set.mem_preimage, proj25]; dsimp only [Set.mem_ofPred_eq]
    rw [← cubbyKickHash_overSeeds01_proj θ]
  rw [hpre_eq, ← PMF.toOuterMeasure_map_apply, hmap25]
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
    (fun _ => True) _ (p_top := 0)
    (p_bot := 23 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) +
      1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4))) (by simp) ?_).trans
    (by rw [zero_add]; exact ennreal_24_div_256_le hth)
  rintro ⟨s0, s1⟩ _
  exact toOuterMeasure_overSeeds01_snapshotProbeSum_gt_le hth hkey s0 s1 (AOf s0 s1) (SOf s0 s1)
    (hA_card s0 s1) (hS_spec s0 s1) (hcubby s0 s1) (hballs_sum s0 s1)

private theorem universe_mul_slot_le_nMax_of_lt_keyBits {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hlt : FeistelQuotient.keyBits U <
      SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1) :
    U * (1 + cubbyExp n_max) ≤ n_max := by
  have hn64 : 64 ≤ n_max := sixtyFour_le_nMax_of_th hth
  have hn_pos : 0 < n_max := by omega
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hell := sixtyFive_le_logLogFactor hth
  set ell := Dynamic.logLogFactor n_max
  have hkey_le : FeistelQuotient.keyBits U + 3 * ell ≤ Nat.log 2 n_max := by
    unfold cubbyExp at hlt
    wram_omega [hlt]
  have hU_mul : U * 2 ^ (3 * ell) ≤ n_max :=
    ((Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two U)).trans_eq
      (Nat.pow_add _ _ _).symm).trans
      ((Nat.pow_le_pow_right two_pos hkey_le).trans (Nat.pow_log_le_self 2 hn_pos.ne'))
  have hslot_lt : 1 + cubbyExp n_max ≤ 2 ^ (3 * ell) := by
    unfold cubbyExp
    have h2 : 2 ^ 3 * ell ≤ 2 ^ (3 + ell) :=
      (Nat.mul_le_mul_left _ (@Nat.lt_two_pow_self ell).le).trans_eq (Nat.pow_add 2 3 ell).symm
    exact ((by omega : 1 + 6 * ell ≤ 2 ^ 3 * ell).trans h2).trans
      (Nat.pow_le_pow_right two_pos (by omega))
  exact (Nat.mul_le_mul_left U hslot_lt).trans hU_mul

private theorem snapshotProbeSum_le_of_lt_keyBits {c U k n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hlt : FeistelQuotient.keyBits U <
      SuccinctWhp.bWhp n_max + cubbyExp n_max + 3 * Dynamic.logLogFactor n_max + 1)
    (AOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max →
      Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max) → Finset (Fin U))
    (SOf : ∀ s0 s1 fc, AOf s0 s1 fc → Finset (Fin U))
    (hcubby : ∀ s0 s1 fc (x : AOf s0 s1 fc),
      ∀ u ∈ insert x.val (SOf s0 s1 fc x),
        ∀ θ : KickSeedPrefix c U n_max 32,
          θ 0 = s0 → θ 1 = s1 →
          (encodeKey c U n_max θ u).fac = fc.1.val ∧
            (encodeKey c U n_max θ u).cLocal = fc.2.val)
    (θ : KickSeedPrefix c U n_max 32) :
    (∑ fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max),
        ∑ x ∈ (AOf (θ 0) (θ 1) fc).attach,
          (cubbyKickParams k n_max).snapshotProbeBound (cubbyKickHash c U k n_max θ)
            (SOf (θ 0) (θ 1) fc x) x.val) ≤
      1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 := by
  classical
  have hdisj : ((Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max) ×
      Fin (cubbiesPerFac n_max))) : Set _).PairwiseDisjoint (AOf (θ 0) (θ 1)) := by
    intro fc₁ _ fc₂ _ hne
    refine Finset.disjoint_left.mpr fun u hu₁ hu₂ => hne ?_
    obtain ⟨hf₁, hc₁⟩ := hcubby (θ 0) (θ 1) fc₁ ⟨u, hu₁⟩ u (Finset.mem_insert_self _ _) θ rfl rfl
    obtain ⟨hf₂, hc₂⟩ := hcubby (θ 0) (θ 1) fc₂ ⟨u, hu₂⟩ u (Finset.mem_insert_self _ _) θ rfl rfl
    exact Prod.ext (Fin.ext (hf₁.symm.trans hf₂)) (Fin.ext (hc₁.symm.trans hc₂))
  have hsum_A : (∑ fc, #(AOf (θ 0) (θ 1) fc)) ≤ U := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin U)
  have hterm : (∑ fc, ∑ x ∈ (AOf (θ 0) (θ 1) fc).attach,
      (cubbyKickParams k n_max).snapshotProbeBound (cubbyKickHash c U k n_max θ)
        (SOf (θ 0) (θ 1) fc x) x.val) ≤
      (∑ fc, #(AOf (θ 0) (θ 1) fc)) * (1 + cubbyExp n_max) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun fc _ => ?_
    refine (Finset.sum_le_sum fun x _ =>
      (cubbyKickParams k n_max).snapshotProbeBound_le _ _ x.val).trans ?_
    rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
    rfl
  have hm_1 : 1 ≤ max (Nat.iterLog (k + 1) n_max) 1 := le_max_right _ 1
  calc _ ≤ U * (1 + cubbyExp n_max) := hterm.trans (Nat.mul_le_mul_right _ hsum_A)
    _ ≤ n_max := universe_mul_slot_le_nMax_of_lt_keyBits hth hlt
    _ ≤ 1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 := by nlinarith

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
  · exact toOuterMeasure_snapshotProbeSum_gt_le_of_keyBits hth hkey AOf SOf hA_card hS_spec hcubby
      hballs_sum
  · have hlt := not_le.mp hkey
    have hemp : {θ : KickSeedPrefix c U n_max 32 |
        1300 * n_max * max (Nat.iterLog (k + 1) n_max) 1 <
          ∑ fc, ∑ x ∈ (AOf (θ 0) (θ 1) fc).attach,
            (cubbyKickParams k n_max).snapshotProbeBound (cubbyKickHash c U k n_max θ)
              (SOf (θ 0) (θ 1) fc x) x.val} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun θ (hgt : _ < _) =>
        hgt.not_ge (snapshotProbeSum_le_of_lt_keyBits hth hlt AOf SOf hcubby θ)
    rw [hemp, MeasureTheory.measure_empty]
    exact zero_le


end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
