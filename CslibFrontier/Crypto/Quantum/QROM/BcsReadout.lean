/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.BcsTrace
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# BCS Verifier Readout Interface and Intermediate Readout-Level QROM Soundness

This module defines the `BcsVerifierReadout` interface linking a two-channel quantum algorithm's
output basis register to `Cslib.Crypto.Protocols.BCS.iopVerify`, and proves intermediate
readout-level adaptive QROM soundness and single-shot, terminal/post-readout straight-line
(zero-rewinding) deterministic-RBR QROM knowledge soundness via
`CslibFrontier.Crypto.Quantum.QROM.BcsTrace` ([CMS2019]; [Zhandry2019]; [CFHL2021]).

**Scope note:** Both theorems are intermediate readout-level steps lifted to end-to-end `bcsVerify`
theorems in `CslibFrontier.Crypto.Quantum.QROM.BcsQrom` (with the soundness theorem registered in
`CslibFrontierResults.Entries.CryptoAtlasQROMUC`; tracked under `#4987` and `#643`). They abstract
over a `BcsVerifierReadout` whose readout registers match the oracles on accepting branches
(`hsupp`) and assume a fixed deterministic channel-interleaving schedule `A.sched`. Moreover,
`bcs_readout_qrom_deterministic_rbr_knowledge_soundness` assumes the deterministic-extraction
predicate `IOPDeterministicRoundByRoundKnowledgeSoundness` (a strictly stronger special case than
general probabilistic or state-restoration knowledge soundness, which remains open in `#6042` and
`#5293` and is not registered; compare `CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness`),
and operates in the state-level, full-table `OracleDB` query model with no sparse-database
simulation, circuit-size, or running-time bound and no post-extraction continuation or
oracle-disturbance bound.

## Main definitions

* `Cslib.Crypto.QROM.BcsVerifierReadout`: readout interface linking a two-channel quantum
  algorithm's output register to verifier queries and `Cslib.Crypto.Protocols.BCS.iopVerify`.

## Main results

* `Cslib.Crypto.QROM.bcs_goodSteps_of_not_bcsBadDB`: round-by-round persistence along recorded
  Fiat–Shamir challenges outside `bcsBadDB`.
* `Cslib.Crypto.QROM.bcs_readout_qrom_soundness`: intermediate readout-level adaptive QROM
  soundness step for the BCS transform under a fixed deterministic channel schedule `A.sched`.
* `Cslib.Crypto.QROM.twoChannel_readout_measureProb_le`: generic two-channel compressed-oracle
  readout covering bound for an arbitrary bad-database event `Bad` with norm bound `B`.
* `Cslib.Crypto.QROM.bcs_readout_qrom_deterministic_rbr_knowledge_soundness`: intermediate
  readout-level adaptive single-shot, terminal/post-readout straight-line (zero-rewinding) QROM
  knowledge-soundness step under deterministic round-by-round extraction, a fixed deterministic
  channel schedule `A.sched`, and the state-level full-table `OracleDB` query model (exact marginal
  output equivalence; no sparse-database, circuit-size, running-time, or post-extraction
  continuation/oracle-disturbance bound).

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
* [K.-M. Chung, S. Fehr, Y.-H. Huang, T.-N. Liao, *On the Compressed-Oracle Technique, and
  Post-Quantum Security of Proofs of Sequential Work*][CFHL2021], EUROCRYPT 2021 (full version
  `arXiv:2010.11658v4`: Section 4.2, Lemma 4.1 and Corollary 4.2, PDF p. 10; Section 5.1,
  Lemma 5.6 and Theorems 5.7 and 5.9, PDF pp. 14-15).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open scoped BigOperators

/-! ### Verifier readout interface & readout-level CMS19 QROM soundness / knowledge soundness -/

section BcsReadout

variable {r d σ q_V : ℕ} {Stmt Wit Sym Chal : Type}
variable {ι_MT ι_FS W : Type*}
variable [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
variable [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal] [Fintype W]

/-- Readout interface tying a two-channel QROM algorithm's output basis register to BCS verifier
queries and `Cslib.Crypto.Protocols.BCS.iopVerify`. -/
structure BcsVerifierReadout (r d σ q_V : ℕ) (Stmt Wit Sym Chal : Type)
    (ι_MT ι_FS W : Type*) [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (decSym : List Bool → Sym) (defaultSym : Sym)
    (toBits : ι_MT → List Bool) (fsDecode : ι_FS → BCSFSQuery Stmt Chal) where
  /-- Adaptive statement output by the adversary. -/
  stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt
  /-- BCS proof output by the adversary. -/
  prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym
  /-- Claimed round challenges read out by the verifier. -/
  chals : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → Chal
  /-- Fiat–Shamir oracle input queried in each round `j : Fin r`. -/
  fsSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → ι_FS
  /-- Active mask for the `q_V` verifier Merkle hash queries. -/
  mtActive : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → Prop
  /-- Merkle oracle input for verifier query `m : Fin q_V`. -/
  mtSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → ι_MT
  /-- Claimed Merkle digest for verifier query `m : Fin q_V`. -/
  mtVal : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → BitString σ
  /-- Verifier acceptance predicate computed purely from the readout register. -/
  accept : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop
  /-- Each Fiat–Shamir slot decodes to the transcript-chained BCS round-`j` query. -/
  hfs_decode : ∀ a (j : Fin r),
    fsDecode (fsSlot a j) =
      (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges (chals a) j))
  /-- When `accept a` holds, the compressed Merkle trace is collision-free, and every active
  verifier Merkle query is recorded in `D_MT`, the IOP verifier accepts `bcsExtractOracles`. -/
  haccept_iop : ∀ a (D_MT : OracleDB ι_MT (BitString σ)),
    accept a →
    TraceCollisionFree (dbToTrace toBits D_MT) →
    (∀ m : Fin q_V, mtActive a m → D_MT (mtSlot a m) = some (mtVal a m)) →
    iopVerify iop (stmt a) (chals a)
      (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (prf a).roots) = true

omit [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS] [Fintype Chal] [DecidableEq Chal]
  [AddCommGroup Chal] [Fintype W] in
private theorem bcs_goodStep_at_of_doomed
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W}
    {D_MT : OracleDB ι_MT (BitString σ)} {D_FS : OracleDB ι_FS Chal}
    (hnoBad : ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep (D_MT, D_FS))
    (hfs : ∀ j : Fin r, D_FS (R.fsSlot a j) = some (R.chals a j))
    (j : Fin r)
    (hdom : doomed (R.stmt a)
      ((List.ofFn fun i : Fin r =>
        (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (R.prf a).roots i,
          R.chals a i)).take j.val)) :
    let oracles := bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (R.prf a).roots
    goodStep (R.stmt a)
      ((List.ofFn fun i : Fin r => (oracles i, R.chals a i)).take j.val)
      (oracles j) (R.chals a j) := by
  by_contra hng
  refine hnoBad (Or.inr ⟨R.fsSlot a j, R.chals a j, hfs j, ?_⟩)
  have hrt : rootPrefix (R.prf a).roots j =
      (List.ofFn (R.prf a).roots).take j.val ++ [(R.prf a).roots j] := by
    rw [rootPrefix_eq_take_ofFn, List.take_succ_eq_append_getElem (by simp [j.isLt]),
      List.getElem_ofFn]
  have hprev : List.ofFn (prefixChallenges (R.chals a) j) = (List.ofFn (R.chals a)).take j.val :=
    List.ext_getElem (by simp [Nat.le_of_lt j.isLt]) fun _ _ _ => by simp [prefixChallenges]
  unfold bcsBadFSAt
  rw [R.hfs_decode]
  dsimp only
  rw [length_rootPrefix, List.length_ofFn, hrt, List.dropLast_concat, List.getLastD_concat,
    hprev, bcsExtractTranscript_take_ofFn]
  exact ⟨by omega, j.isLt, rfl, hdom, hng⟩

omit [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS] [Fintype Chal] [DecidableEq Chal]
  [AddCommGroup Chal] [Fintype W] in
/-- If `¬ bcsBadDB` holds and all `r` round Fiat–Shamir queries are recorded in `D_FS`, then
`doomed` persists through all `r` rounds and every round satisfies `goodStep`. -/
theorem bcs_goodSteps_of_not_bcsBadDB
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W}
    (hinit_d : doomed (R.stmt a) [])
    (hstep_d : ∀ pref π c, doomed (R.stmt a) pref → goodStep (R.stmt a) pref π c →
      doomed (R.stmt a) (pref ++ [(π, c)]))
    {D_MT : OracleDB ι_MT (BitString σ)} {D_FS : OracleDB ι_FS Chal}
    (hnoBad : ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep (D_MT, D_FS))
    (hfs : ∀ j : Fin r, D_FS (R.fsSlot a j) = some (R.chals a j)) :
    ∀ j : Fin r,
      let oracles := bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (R.prf a).roots
      goodStep (R.stmt a)
        ((List.ofFn fun i : Fin r => (oracles i, R.chals a i)).take j.val)
        (oracles j) (R.chals a j) := by
  let oracles := bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (R.prf a).roots
  let fullTr := List.ofFn fun i : Fin r => (oracles i, R.chals a i)
  have hprefix_good : ∀ m ≤ r, doomed (R.stmt a) (fullTr.take m) := by
    intro m hm
    induction m with
    | zero => exact hinit_d
    | succ m ih =>
      have hdom := ih (Nat.le_of_lt hm)
      rw [List.take_succ_eq_append_getElem (by simpa [fullTr] using Nat.lt_of_succ_le hm)]
      simpa only [fullTr, List.getElem_ofFn] using
        hstep_d _ _ _ hdom (bcs_goodStep_at_of_doomed R hnoBad hfs ⟨m, hm⟩ hdom)
  exact fun j => bcs_goodStep_at_of_doomed R hnoBad hfs j (hprefix_good j.val (Nat.le_of_lt j.isLt))

/-- Pointwise sum-of-squares covering bound on `TwoJointState`: if every basis state in the support
of `v` triggers `Bad`, some `E_fs j`, or some `E_mt m`, then `‖v‖²` is bounded by the sum of the
corresponding projected squared norms. -/
private theorem norm_sq_le_sum_cover {κ : Type*} [Fintype κ]
    (v : EuclideanSpace ℂ κ)
    (P0 : κ → Prop) [DecidablePred P0]
    (P1 : Fin r → κ → Prop) [∀ j, DecidablePred (P1 j)]
    (P2 : Fin q_V → κ → Prop) [∀ m, DecidablePred (P2 m)]
    (hcover : ∀ p : κ, v.ofLp p ≠ 0 → P0 p ∨ (∃ j, P1 j p) ∨ (∃ m, P2 m p)) :
    ‖v‖ ^ 2 ≤
      ‖projOutcomes P0 v‖ ^ 2 +
        ∑ j : Fin r, ‖projOutcomes (P1 j) v‖ ^ 2 +
        ∑ m : Fin q_V, ‖projOutcomes (P2 m) v‖ ^ 2 := by
  simp_rw [norm_projOutcomes_sq, EuclideanSpace.norm_sq_eq, measureProb, sum_filter]
  rw [sum_comm (s := (univ : Finset (Fin r))), sum_comm (s := (univ : Finset (Fin q_V))),
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases h0 : v.ofLp p = 0
  · simp [h0]
  · have hnn (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then ‖v.ofLp p‖ ^ 2 else 0 :=
      ite_nonneg (sq_nonneg _) le_rfl
    have h1 := sum_nonneg fun j (_ : j ∈ univ) => hnn (P1 j p)
    have h2 := sum_nonneg fun m (_ : m ∈ univ) => hnn (P2 m p)
    rcases hcover p h0 with hp | ⟨j, hp⟩ | ⟨m, hp⟩
    · linarith [show ‖v.ofLp p‖ ^ 2 = if P0 p then ‖v.ofLp p‖ ^ 2 else 0 by simp [hp]]
    · linarith [hnn (P0 p), show ‖v.ofLp p‖ ^ 2 ≤ _ from by
        simpa [hp] using single_le_sum (fun j' _ => hnn (P1 j' p)) (mem_univ j)]
    · linarith [hnn (P0 p), show ‖v.ofLp p‖ ^ 2 ≤ _ from by
        simpa [hp] using single_le_sum (fun m' _ => hnn (P2 m' p)) (mem_univ m)]

private theorem projOutcomes_norm_sq_mono_vec {κ : Type*} [Fintype κ]
    (P : κ → Prop) [DecidablePred P] (v w : EuclideanSpace ℂ κ)
    (hle : ∀ p : κ, ‖v.ofLp p‖ ≤ ‖w.ofLp p‖) :
    ‖projOutcomes P v‖ ^ 2 ≤ ‖projOutcomes P w‖ ^ 2 := by
  rw [norm_projOutcomes_sq, norm_projOutcomes_sq, measureProb, measureProb]
  exact sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hle p) 2

private theorem sum_projOutcomes_norm_sq_le {κ : Type*} [Fintype κ] {n : ℕ}
    (v w : EuclideanSpace ℂ κ) (hv_le : ∀ p, ‖v.ofLp p‖ ≤ ‖w.ofLp p‖)
    (P : Fin n → κ → Prop) [∀ i, DecidablePred (P i)] {c b : ℝ} (hc : 0 ≤ c) (hb : b ≤ 1)
    (hstep : ∀ i : Fin n, ‖projOutcomes (P i) w‖ ≤ Real.sqrt (2 / c) * b) :
    ∑ i : Fin n, ‖projOutcomes (P i) v‖ ^ 2 ≤ 2 * (n : ℝ) / c := by
  calc ∑ i : Fin n, ‖projOutcomes (P i) v‖ ^ 2
      ≤ ∑ _i : Fin n, (2 / c) := sum_le_sum fun i _ =>
        (projOutcomes_norm_sq_mono_vec (P i) v w hv_le).trans <| by
          have := (hstep i).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hb)
          nlinarith [Real.sq_sqrt (show 0 ≤ 2 / c by positivity),
            norm_nonneg (projOutcomes (P i) w)]
    _ = 2 * (n : ℝ) / c := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Generic two-channel compressed-oracle readout covering bound: if every `Target` outcome implies
`accept`, and no `Target` outcome can simultaneously avoid `Bad` and match all `r` Fiat–Shamir
readout slots and all active `q_V` Merkle readout slots, then `measureProb (compTwoRun A k)` on
`Target` is at most `B ^ 2 + 2 * r / |Chal| + 2 * q_V / 2 ^ σ` whenever
`‖projTwoDB Bad (compTwoRun A k)‖ ≤ B` and `A` records the readout slots on `accept`. -/
theorem twoChannel_readout_measureProb_le
    (Bad : OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal → Prop) [DecidablePred Bad] {B : ℝ}
    (accept : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop)
    (fsSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → ι_FS)
    (chals : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin r → Chal)
    (mtActive : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → Prop)
    (mtSlot : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → ι_MT)
    (mtVal : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Fin q_V → BitString σ)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (k : ℕ)
    (hbad : ‖projTwoDB Bad (compTwoRun A k)‖ ≤ B)
    (hsupp : ∀ H₁ H₂ a, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → accept a →
      (∀ j : Fin r, H₂ (fsSlot a j) = chals a j) ∧
      (∀ m : Fin q_V, mtActive a m → H₁ (mtSlot a m) = mtVal a m))
    (Target : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W ×
      (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) → Prop) [DecidablePred Target]
    (htarget_acc : ∀ a Ds, Target (a, Ds) → accept a)
    (htarget_bad : ∀ a D_MT D_FS, Target (a, (D_MT, D_FS)) →
      ¬ Bad (D_MT, D_FS) →
      (∀ j : Fin r, D_FS (fsSlot a j) = some (chals a j)) →
      (∀ m : Fin q_V, mtActive a m → D_MT (mtSlot a m) = some (mtVal a m)) → False) :
    measureProb (compTwoRun A k) (univ.filter Target) ≤
      B ^ 2 + 2 * (r : ℝ) / (Fintype.card Chal : ℝ) + 2 * (q_V : ℝ) / (2 : ℝ) ^ σ := by
  classical
  let E_fs (j : Fin r) (p : _ × (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal)) : Prop :=
    True ∧ p.2.2 (fsSlot p.1 j) ≠ some (chals p.1 j)
  let E_mt (m : Fin q_V) (p : _ × (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal)) : Prop :=
    mtActive p.1 m ∧ p.2.1 (mtSlot p.1 m) ≠ some (mtVal p.1 m)
  let v := projOutcomes Target (compTwoRun A k)
  let φ_acc := projOutcomes (fun p : _ × _ => accept p.1) (stdTwoRun A k)
  have hnorm_φ : ‖φ_acc‖ ≤ 1 := (norm_projOutcomes_le _ _).trans <| by
    rwa [stdTwoRun_eq_decompBoth_compTwoRun, LinearIsometryEquiv.norm_map, norm_compTwoRun]
  have hv_le_acc : ∀ p, ‖v.ofLp p‖ ≤ ‖(decompBoth φ_acc).ofLp p‖ := fun ⟨a, Ds⟩ => by
    rw [show decompBoth φ_acc = projOutcomes (fun q : _ × _ => accept q.1) (compTwoRun A k) by
        dsimp only [φ_acc]
        rw [stdTwoRun_eq_decompBoth_compTwoRun, decompBoth_comm_projAdv accept,
          decompBoth_involutive],
      projOutcomes_apply, projOutcomes_apply]
    by_cases hT : Target (a, Ds)
    · simp [hT, htarget_acc a Ds hT]
    · simp [hT]
  have hφ_zero {a D₁ D₂} {P : Prop} (hnp : ¬ P)
      (h : ∀ H₁ H₂, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → accept a →
        (∀ x, D₁ x = some (H₁ x)) → (∀ z, D₂ z = some (H₂ z)) → P) :
      φ_acc.ofLp (a, (D₁, D₂)) = 0 := by
    simp only [φ_acc, projOutcomes_apply, stdTwoRun_ofLp_eq]
    split_ifs with ha hfull <;> try rfl
    exact Classical.byContradiction fun hnz => hnp (h _ _ (fun h0 => hnz (by simp [h0])) ha
      (fun x => (Option.some_get (hfull.1 x)).symm) (fun z => (Option.some_get (hfull.2 z)).symm))
  have hcover : ∀ p, v.ofLp p ≠ 0 → Bad p.2 ∨ (∃ j, E_fs j p) ∨ (∃ m, E_mt m p) := by
    rintro ⟨a, D_MT, D_FS⟩ hv0
    by_contra hnone
    simp only [not_or, not_exists, E_fs, E_mt, true_and, not_and, not_not] at hnone
    exact htarget_bad a D_MT D_FS (Classical.byContradiction fun hn => hv0 (by simp [v, hn]))
      hnone.1 hnone.2.1 hnone.2.2
  rw [← norm_projOutcomes_sq]
  refine (norm_sq_le_sum_cover v (fun p => Bad p.2) E_fs E_mt hcover).trans
    (add_le_add (add_le_add ?_ ?_) ?_)
  · exact (projOutcomes_norm_sq_mono_vec _ v (compTwoRun A k) fun p => by
      rw [projOutcomes_apply]
      split_ifs <;> simp).trans (pow_le_pow_left₀ (norm_nonneg _) hbad 2)
  · exact sum_projOutcomes_norm_sq_le v (decompBoth φ_acc) hv_le_acc E_fs (by positivity) hnorm_φ
      fun j => norm_mismatch_chan2_decompBoth_le (fun _ => True) (fun a => fsSlot a j)
        (fun a => chals a j) φ_acc fun a D₁ D₂ _ hne => hφ_zero hne fun H₁ H₂ hnz ha _ h2 =>
          (h2 _).trans (congrArg some ((hsupp H₁ H₂ a hnz ha).1 j))
  · exact sum_projOutcomes_norm_sq_le v (decompBoth φ_acc) hv_le_acc E_mt (by positivity) hnorm_φ
      fun m => (by simp : (Fintype.card (BitString σ) : ℝ) = (2 : ℝ) ^ σ) ▸
        norm_mismatch_chan1_decompBoth_le (fun a => mtActive a m) (fun a => mtSlot a m)
          (fun a => mtVal a m) φ_acc fun a D₁ D₂ hm hne => hφ_zero hne fun H₁ H₂ hnz ha h1 _ =>
            (h1 _).trans (congrArg some ((hsupp H₁ H₂ a hnz ha).2 m hm))

open Classical in
/-- Core compressed-oracle readout bounding lemma shared by adaptive QROM soundness and
single-shot, terminal/post-readout straight-line (zero-rewinding) deterministic-RBR QROM knowledge
soundness. -/
private theorem bcs_readout_measureProb_le
    (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (k : ℕ)
    (hsupp : ∀ H₁ H₂ a, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → R.accept a →
      (∀ j : Fin r, H₂ (R.fsSlot a j) = R.chals a j) ∧
      (∀ m : Fin q_V, R.mtActive a m → H₁ (R.mtSlot a m) = R.mtVal a m))
    (Target : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W ×
      (OracleDB ι_MT (BitString σ) × OracleDB ι_FS Chal) → Prop) [DecidablePred Target]
    (htarget_acc : ∀ a Ds, Target (a, Ds) → R.accept a)
    (htarget_bad : ∀ a D_MT D_FS, Target (a, (D_MT, D_FS)) →
      ¬ bcsBadDB r d decSym defaultSym toBits fsDecode doomed goodStep (D_MT, D_FS) →
      (∀ j : Fin r, D_FS (R.fsSlot a j) = some (R.chals a j)) →
      (∀ m : Fin q_V, R.mtActive a m → D_MT (R.mtSlot a m) = some (R.mtVal a m)) → False) :
    measureProb (compTwoRun A k) (univ.filter Target) ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * (q_V : ℝ) / (2 : ℝ) ^ σ :=
  twoChannel_readout_measureProb_le _ R.accept R.fsSlot R.chals R.mtActive R.mtSlot R.mtVal
    A hinit k
    ((norm_projTwoDB_bcsBadDB_le (r := r) R_FS decSym defaultSym toBits fsDecode doomed
      goodStep hε0 hε A k).trans (mul_le_of_le_one_right (by positivity) hinit))
    hsupp Target htarget_acc htarget_bad

omit [DecidableEq Chal] in
open Classical in
/-- Intermediate readout-level adaptive QROM soundness step lifted to end-to-end `bcsVerify` in
`CslibFrontier.Crypto.Quantum.QROM.BcsQrom` (after [CMS2019], locator not verified; abstracting
over `BcsVerifierReadout` and `hsupp`; tracked under `#4987` and `#643`): for any two-channel
quantum algorithm `A` with fixed deterministic channel schedule `A.sched`
(`Q_MT = schedCountChan1 A.sched k`, `Q_FS = schedCountChan2 A.sched k`), any
`IOPRoundByRoundSoundness` with per-round escape probability `≤ ε` on false statements `x ∉ lang`,
and any `BcsVerifierReadout R` whose readout registers match the oracles on accepting branches
(`hsupp`), the expected probability that `A` outputs an accepted proof for `R.stmt a ∉ lang` is
bounded by
`(Q_MT * √(6 * (3 * Q_MT + r * Q_FS) / 2^σ) + Q_FS * √(6 * ε))² + 2 * r / |Chal| + 2 * q_V / 2^σ`.
-/
theorem bcs_readout_qrom_soundness
    (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {lang : Set Stmt}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ x ∉ lang, ∀ (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (k : ℕ)
    (hsupp : ∀ H₁ H₂ a, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → R.accept a →
      (∀ j : Fin r, H₂ (R.fsSlot a j) = R.chals a j) ∧
      (∀ m : Fin q_V, R.mtActive a m → H₁ (R.mtSlot a m) = R.mtVal a m)) :
    (𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
      measureProb (A.runAt H.1 H.2 k)
        (univ.filter fun a => R.stmt a ∉ lang ∧ R.accept a)) ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * (q_V : ℝ) / (2 : ℝ) ^ σ := by
  rw [← measureProb_compTwoRun_adv_eq_expect]
  refine bcs_readout_measureProb_le R_FS (doomed := fun x pref => x ∉ lang ∧ doomed x pref)
    (goodStep := goodStep) hε0 (fun x pref π h => hε x h.1 pref π h.2) R A hinit k hsupp
    (fun p => R.stmt p.1 ∉ lang ∧ R.accept p.1) (fun _ _ h => h.2)
    fun a D_MT D_FS ⟨hnotlang, hacc⟩ hnoBad hfs hmt =>
      Bool.false_ne_true ((hrbr.iopVerify_eq_false hnotlang _ (R.chals a)
        (bcs_goodSteps_of_not_bcsBadDB R (doomed := fun x pref => x ∉ lang ∧ doomed x pref)
          ⟨hnotlang, hrbr.init_doomed _ hnotlang⟩
          (fun _ _ _ hd hg => ⟨hd.1, hrbr.step_doomed _ _ _ _ hd.2 hg⟩) hnoBad hfs)).symm.trans
        (R.haccept_iop a D_MT hacc
          (traceCollisionFree_dbToTrace_of_not_bcsBadColl toBits fun hc => hnoBad (Or.inl hc)) hmt))

open Classical in
/-- Intermediate readout-level adaptive single-shot, terminal/post-readout straight-line
(zero-rewinding) deterministic-RBR QROM knowledge-soundness step lifted to end-to-end `bcsVerify` in
`CslibFrontier.Crypto.Quantum.QROM.BcsQrom` (after [CMS2019], locator not verified; abstracting
over `BcsVerifierReadout` and `hsupp`; tracked under `#4987` and `#643`). Assumes a fixed
deterministic channel schedule `A.sched` (`Q_MT = schedCountChan1 A.sched k`,
`Q_FS = schedCountChan2 A.sched k`) and the deterministic-extraction round-by-round predicate
`IOPDeterministicRoundByRoundKnowledgeSoundness` (a strictly stronger special case than general
probabilistic or state-restoration knowledge soundness, which remains open in `#6042` and `#5293`;
compare `CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness`). Operates in the state-level,
full-table `OracleDB` query model with no sparse-database simulation, circuit-size, or running-time
bound (on `compTwoRun`, `dbToTrace`, `bcsExtractOracles`, or the caller-supplied `iopExtract`) and
no post-extraction continuation or oracle-disturbance bound: measuring `compTwoRun A k` once upon
termination preserves the exact marginal distribution of the adversary's output register `a` and
satisfies
`Pr[accept ∧ ¬ rel (stmt a) (iopExtract (stmt a) (bcsExtractOracles ... D_MT))] ≤
  (Q_MT * √(6 * (3 * Q_MT + r * Q_FS) / 2^σ) + Q_FS * √(6 * ε))² + 2 * r / |Chal| + 2 * q_V / 2^σ`.
-/
theorem bcs_readout_qrom_deterministic_rbr_knowledge_soundness
    (R_FS : QromRange Chal)
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {rel : Stmt → Wit → Prop}
    {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (OracleTable d Sym × Chal)) (π : OracleTable d Sym),
      doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref π c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    {decSym : List Bool → Sym} {defaultSym : Sym}
    {toBits : ι_MT → List Bool} {fsDecode : ι_FS → BCSFSQuery Stmt Chal}
    (R : BcsVerifierReadout r d σ q_V Stmt Wit Sym Chal ι_MT ι_FS W
      iop decSym defaultSym toBits fsDecode)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (k : ℕ)
    (hsupp : ∀ H₁ H₂ a, (A.runAt H₁ H₂ k).ofLp a ≠ 0 → R.accept a →
      (∀ j : Fin r, H₂ (R.fsSlot a j) = R.chals a j) ∧
      (∀ m : Fin q_V, R.mtActive a m → H₁ (R.mtSlot a m) = R.mtVal a m)) :
    (∀ (P : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Prop) [DecidablePred P],
      measureProb (compTwoRun A k) (univ.filter fun p => P p.1) =
        𝔼 H : (ι_MT → BitString σ) × (ι_FS → Chal),
          measureProb (A.runAt H.1 H.2 k) (univ.filter P)) ∧
    measureProb (compTwoRun A k)
      (univ.filter fun ⟨a, D_MT, _⟩ =>
        R.accept a ∧
          ¬ rel (R.stmt a)
            (iopExtract (R.stmt a)
              (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d
                (R.prf a).roots))) ≤
      ((schedCountChan1 A.sched k : ℝ) *
          Real.sqrt (6 * (3 * (schedCountChan1 A.sched k : ℝ) +
            (r : ℝ) * (schedCountChan2 A.sched k : ℝ)) / (2 : ℝ) ^ σ) +
        (schedCountChan2 A.sched k : ℝ) * Real.sqrt (6 * ε)) ^ 2 +
        2 * (r : ℝ) / (Fintype.card Chal : ℝ) +
        2 * (q_V : ℝ) / (2 : ℝ) ^ σ := by
  refine ⟨fun P _ => measureProb_compTwoRun_adv_eq_expect A k P, ?_⟩
  refine bcs_readout_measureProb_le R_FS hε0 hε R A hinit k hsupp _ ?_ ?_
  · exact fun _ _ h => h.1
  · intro a D_MT D_FS ⟨hacc, hnotrel⟩ hnoBad hfs hmt
    exact hnotrel (hks.rel_iopExtract_of_goodSteps (R.stmt a) _ (R.chals a)
      (bcs_goodSteps_of_not_bcsBadDB R (hks.init_doomed _) (hks.step_doomed _) hnoBad hfs)
      (R.haccept_iop a D_MT hacc
        (traceCollisionFree_dbToTrace_of_not_bcsBadColl toBits fun hc => hnoBad (Or.inl hc)) hmt))

end BcsReadout

open Classical in
-- Concrete non-vacuous 1-round witness for `bcs_readout_qrom_soundness` (`r = 1`, `d = 0`,
-- `σ = 4`, `q_V = 0`, `Chal = ZMod 16`, `Q_MT = 0`, `Q_FS = 1`): exact acceptance probability on
-- false statement `() ∉ ∅` is `1 / 16 > 0`, bounded strictly below `1` by
-- `(1 * √(6 * (1 / 16)))² + 2 / 16 = 1 / 2 < 1`.
private example :
    let A : TwoChannelQromAlg Unit (BitString 4) Unit (ZMod 16) Unit :=
      { sched := [true], init := ket (((), 0), ((), 0), ()), unitary := fun _ => LinearIsometry.id }
    let rhs := ((0 : ℝ) * Real.sqrt (6 * (3 * 0 + 1 * 1) / (2 : ℝ) ^ 4) +
      1 * Real.sqrt (6 * (1 / 16 : ℝ))) ^ 2 + 2 * 1 / 16 + 2 * 0 / (2 : ℝ) ^ 4
    (𝔼 H : (Unit → BitString 4) × (Unit → ZMod 16),
      measureProb (A.runAt H.1 H.2 1) (univ.filter fun a => a.2.1.2 = 0)) = 1 / 16 ∧
      (1 / 16 : ℝ) ≤ rhs ∧ rhs < 1 := by
  intro A rhs
  let iop : PublicCoinIOP 1 0 Unit Unit Bool (ZMod 16) :=
    { proveRound := fun _ _ _ _ _ => false, queries := fun _ _ => []
      decide := fun _ chals _ => decide (chals 0 = 0) }
  let doomed : Unit → List (OracleTable 0 Bool × ZMod 16) → Prop := fun _ tr => ∀ p ∈ tr, p.2 ≠ 0
  have hrbr : IOPRoundByRoundSoundness iop ∅ doomed (fun _ _ _ c => c ≠ 0) :=
    { init_doomed := fun _ _ _ hp => absurd hp List.not_mem_nil
      step_doomed := fun _ _ _ _ hd hg p hp =>
        (List.mem_append.mp hp).elim (hd p) fun h => (List.mem_singleton.mp h) ▸ hg
      reject_of_doomed := fun _ oracles chals hd => by
        simp [iopVerify, iop, hd (oracles 0, chals 0) (by simp)] }
  let R : BcsVerifierReadout 1 0 4 0 Unit Unit Bool (ZMod 16) Unit Unit Unit iop
      (fun _ => false) false (fun _ => []) (fun _ => ((), [[]], [])) :=
    { stmt := fun _ => (), prf := fun _ => { roots := fun _ => [], openings := [] }
      chals := fun a _ => a.2.1.2, fsSlot := fun _ _ => (), mtActive := fun _ m => m.elim0
      mtSlot := fun _ m => m.elim0, mtVal := fun _ m => m.elim0, accept := fun a => a.2.1.2 = 0
      hfs_decode := fun _ j => by cases Subsingleton.elim j 0; rfl
      haccept_iop := fun a _ hacc _ _ => by simp [iopVerify, iop, hacc] }
  have hrun (H₁ : Unit → BitString 4) (H₂ : Unit → ZMod 16) :
      A.runAt H₁ H₂ 1 = ket (((), 0), ((), H₂ ()), ()) := by
    ext ⟨⟨⟨⟩, y₁⟩, ⟨⟨⟩, y₂⟩, ⟨⟩⟩
    change (advOracleChan2 H₂ (ket (((), 0), ((), 0), ()))).ofLp (((), y₁), ((), y₂), ()) = _
    simp only [advOracleChan2_apply, ket_apply, Prod.mk.injEq, true_and, and_true, sub_eq_zero]
  have hcardY : (Fintype.card (ZMod 16) : ℝ) = 16 := by simp [ZMod.card]
  have hlhs : (𝔼 H : (Unit → BitString 4) × (Unit → ZMod 16),
      measureProb (A.runAt H.1 H.2 1) (univ.filter fun a => a.2.1.2 = 0)) = 1 / 16 := by
    simp_rw [hrun, measureProb_ket, mem_filter, mem_univ, true_and]
    rw [Fintype.expect_comp_snd (f := fun b : Unit → ZMod 16 => if b () = 0 then (1 : ℝ) else 0),
      Fintype.expect_eq_sum_div_card]
    rw [sum_eq_single (fun _ => (0 : ZMod 16))
      (fun f _ hne => ite_eq_right fun h0 => absurd (funext fun () => h0) hne)
      (fun h => absurd (mem_univ _) h)]
    simp [ZMod.card]
  have hbound := bcs_readout_qrom_soundness (zModQromRange 16) hrbr (ε := 1 / 16) (by norm_num)
    (fun _ _ _ _ _ => calc
      _ ≤ (1 : ℝ) := by
        exact_mod_cast Finset.card_le_one.mpr fun a ha b hb => by
          simp only [mem_filter, not_not] at ha hb; exact ha.2.trans hb.2.symm
      _ ≤ (1 / 16 : ℝ) * (Fintype.card (ZMod 16) : ℝ) := by rw [hcardY]; norm_num)
    R A (norm_ket _).le 1 (fun H₁ H₂ a hnz _ => by
      rw [hrun, ket_apply] at hnz
      have ha : a = (((), 0), ((), H₂ ()), ()) := by by_contra hne; simp [hne] at hnz
      exact ⟨fun _ => by rw [ha], fun m => m.elim0⟩)
  simp only [R, Set.mem_empty_iff_false, not_false_eq_true, true_and, hlhs, hcardY,
    show schedCountChan1 A.sched 1 = 0 from rfl, show schedCountChan2 A.sched 1 = 1 from rfl,
    Nat.cast_zero, Nat.cast_one] at hbound
  exact ⟨hlhs, hbound, by
    simp only [rhs, zero_mul, zero_add, one_mul]; rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

end Cslib.Crypto.QROM
