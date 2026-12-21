/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracle
public import CslibFrontier.Crypto.Quantum.QROM.FiatShamirQromAugment
public import CslibFrontier.Crypto.Quantum.QROM.GamePlaying
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.SumSubadd

/-!
# Single-Channel Multi-Round Fiat–Shamir QROM Soundness

This module proves a self-contained single-channel adaptive Quantum Random Oracle Model (QROM)
soundness theorem for the transcript-chained Fiat–Shamir transform of message-carrying `r`-round
public-coin interactive proofs (`PublicCoinIP`) satisfying round-by-round (RBR) soundness.
Round-by-round soundness was introduced for classical-ROM / correlation-intractable Fiat–Shamir
in [CanettiCHLRRW2019]; the compressed-oracle QROM proof here follows the compressed-oracle
methodology of [Zhandry2019] and the adaptive multi-round QROM Fiat–Shamir paradigm of [CMS2019].

The proof works directly on a single-channel `QuantumOracleAlg ι_FS Chal W` via
`CslibFrontier.Crypto.Quantum.QROM.{GamePlaying,CompressedOracle,FiatShamirQromAugment}`: the
adversary is coherently augmented with `r` sequential Fiat–Shamir verifier queries (`ipFsAugment`),
the uniform random-oracle game (`uniformROGame`) is switched to the compressed-oracle view via
`uniformROGameAt_eq_compOracle`, the unordered escape event `ipFsBadDB` is bounded by
`succProbability_compBadDBGame_le` with budget `ε * |Chal|`, and recording mismatches across the
`r` verifier slots are bounded by Zhandry's Recording Lemma (`norm_mismatch_decompAll_le`).

**Model scope:** Adversaries are modeled as `QuantumOracleAlg ι_FS Chal W`: purely unitary,
sequential, single-query oracle algorithms with a fixed query count `queries`, table-independent
step isometries, and a single final computational-basis measurement (`measureProb`). Intermediate
measurements, parallel query rounds, and oracle-dependent quantum advice are not modeled.

## Main definitions

* `Cslib.Crypto.QROM.ipFsBadAt`, `Cslib.Crypto.QROM.ipFsBadDB`: compressed-database RBR escape
  events.

## Main results

* `Cslib.Crypto.QROM.ipFsBadDB_stable`, `Cslib.Crypto.QROM.norm_projDB_ipFsBadDB_le`: single-slot
  stability (with `pref.length < r` guard) and compressed-oracle norm bound for `ipFsBadDB`.
* `Cslib.Crypto.QROM.ip_decide_false_of_not_ipFsBadDB`: round-by-round persistence and rejection
  on recorded transcripts outside `ipFsBadDB`.
* `Cslib.Crypto.QROM.fiat_shamir_rbr_qrom_soundness`: single-channel adaptive QROM soundness bound
  `6 * (q + r)² * ε + 2 * r / |Chal|` for any `A` with `‖A.init‖ ≤ 1` and `A.queries ≤ q`.

## References

* [R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, D. Wichs,
  *Fiat–Shamir: From Practice to Theory*][CanettiCHLRRW2019], STOC 2019 (round-by-round soundness
  definition; locator not verified).
* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, adaptive QROM Fiat–Shamir; locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, compressed oracles; locator
  not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Crypto Cslib.Quantum
open scoped BigOperators NNReal

/-! ### Compressed-database RBR bad event, stability, and persistence -/

section BadDB

variable {Stmt Msg Chal ι_FS : Type*}

/-- Single-slot round-by-round escape predicate for a recorded Fiat–Shamir entry `(z, c)`. -/
@[expose] def ipFsBadAt (r : ℕ) (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop) (z : ι_FS) (c : Chal) : Prop :=
  let (x, ms, cs) := fsDecode z
  ∃ hpos : 0 < ms.length, ms.length ≤ r ∧ cs.length + 1 = ms.length ∧
    doomed x (ms.dropLast.zip cs) ∧
    ¬ goodStep x (ms.dropLast.zip cs) (ms.getLast (List.ne_nil_of_length_pos hpos)) c

/-- Unordered compressed-database bad event: some recorded entry `(z, c)` in `D` escapes a doomed
proper transcript prefix of length `< r`. -/
@[expose] def ipFsBadDB (r : ℕ) (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop) (D : OracleDB ι_FS Chal) : Prop :=
  ∃ z : ι_FS, ∃ c : Chal, D z = some c ∧ ipFsBadAt r fsDecode doomed goodStep z c

/-- The empty compressed database does not satisfy `ipFsBadDB`. -/
theorem not_ipFsBadDB_empty (r : ℕ) (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop) :
    ¬ ipFsBadDB r fsDecode doomed goodStep (fun _ => none) :=
  fun ⟨_, _, hD, _⟩ => nomatch hD

open Classical in
/-- Single-slot stability of `ipFsBadDB` with budget `ε * |Chal|`, requiring `hε` only on proper
doomed prefixes (`pref.length < r`). -/
theorem ipFsBadDB_stable [DecidableEq ι_FS] [Fintype Chal] (r : ℕ)
    (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (Msg × Chal)) (m : Msg), pref.length < r → doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref m c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (z₀ : ι_FS) (D : OracleDB ι_FS Chal) :
    ∃ F : Finset Chal, (F.card : ℝ) ≤ ε * (Fintype.card Chal : ℝ) ∧
      ((∀ d : Option Chal, (∀ c ∈ F, d ≠ some c) →
          ¬ ipFsBadDB r fsDecode doomed goodStep (Function.update D z₀ d)) ∨
       (∀ d : Option Chal, (∀ c ∈ F, d ≠ some c) →
          ipFsBadDB r fsDecode doomed goodStep (Function.update D z₀ d))) := by
  let D₀ := Function.update D z₀ none
  by_cases hbase : ipFsBadDB r fsDecode doomed goodStep D₀
  · obtain ⟨z, c, hDz, hat⟩ := hbase
    have hne : z ≠ z₀ := fun h => by simp only [D₀, h, Function.update_self, reduceCtorEq] at hDz
    exact ⟨∅, by simpa only [card_empty, Nat.cast_zero] using mul_nonneg hε0 (Nat.cast_nonneg _),
      Or.inr fun d _ => ⟨z, c, by simpa only [D₀, Function.update_of_ne hne] using hDz, hat⟩⟩
  · refine ⟨univ.filter (ipFsBadAt r fsDecode doomed goodStep z₀), ?_,
      Or.inl fun d hav ⟨z, c, hDz, hat⟩ => ?_⟩
    · rcases (univ.filter (ipFsBadAt r fsDecode doomed goodStep z₀)).eq_empty_or_nonempty with
        hemp | ⟨c₀, hc₀⟩
      · rw [hemp, card_empty, Nat.cast_zero]
        positivity
      · rcases hdec : fsDecode z₀ with ⟨x, ms, cs⟩
        have hdec' (c) (hc : ipFsBadAt r fsDecode doomed goodStep z₀ c) := by
          unfold ipFsBadAt at hc
          rwa [hdec] at hc
        have h0 := hdec' c₀ (mem_filter.mp hc₀).2
        refine (Nat.cast_le.mpr (card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _,
          (hdec' c (mem_filter.mp hc).2).2.2.2.2⟩)).trans
          (hε x _ (ms.getLast (List.ne_nil_of_length_pos h0.1))
            (by rw [List.length_zip, List.length_dropLast]
                omega) h0.2.2.2.1)
    · exact if hzz : z = z₀ then
        hav c (mem_filter.mpr ⟨mem_univ _, hzz ▸ hat⟩)
          (by simpa only [hzz, Function.update_self] using hDz)
      else hbase ⟨z, c, by simpa only [D₀, Function.update_of_ne hzz] using hDz, hat⟩

open Classical in
/-- Compressed-oracle amplitude bound on `ipFsBadDB` after `t` queries:
`‖projDB (ipFsBadDB ...) (compJointRun A t)‖ ≤ t * √(6 * ε) * ‖A.init‖`. -/
theorem norm_projDB_ipFsBadDB_le {W : Type*} [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype Chal] [DecidableEq Chal] [AddCommGroup Chal] [Fintype W]
    (R_FS : QromRange Chal) (r : ℕ) (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal)
    (doomed : Stmt → List (Msg × Chal) → Prop)
    (goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ (x : Stmt) (pref : List (Msg × Chal)) (m : Msg), pref.length < r → doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref m c).card : ℝ) ≤
        ε * (Fintype.card Chal : ℝ))
    (A : QuantumOracleAlg ι_FS Chal W) (t : ℕ) :
    ‖projDB (ipFsBadDB r fsDecode doomed goodStep) (compJointRun A t)‖ ≤
      (t : ℝ) * Real.sqrt (6 * ε) * ‖A.init‖ := by
  simpa only [← mul_assoc,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Chal)) :
      (Fintype.card Chal : ℝ) ≠ 0),
    sum_const, card_range, nsmul_eq_mul] using
    norm_projDB_compJointRun_le R_FS (ipFsBadDB r fsDecode doomed goodStep)
      (not_ipFsBadDB_empty r fsDecode doomed goodStep) (fun _ => ε * (Fintype.card Chal : ℝ))
      (fun _ z D _ => ipFsBadDB_stable r fsDecode doomed goodStep hε0 hε z D) A t

/-- If `¬ ipFsBadDB` holds and all `r` round Fiat–Shamir queries are recorded in `D`, then
`ip.decide` rejects any false statement `x ∉ lang`. -/
theorem ip_decide_false_of_not_ipFsBadDB {r : ℕ}
    {ip : PublicCoinIP r Stmt Msg Chal} {lang : Set Stmt}
    {doomed : Stmt → List (Msg × Chal) → Prop}
    {goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop}
    (hrbr : IPRoundByRoundSoundness ip lang doomed goodStep)
    {fsDecode : ι_FS → IPFSQuery Stmt Msg Chal} {D : OracleDB ι_FS Chal}
    {x : Stmt} (hx : x ∉ lang) (ms : Fin r → Msg) (cs : Fin r → Chal) (slot : Fin r → ι_FS)
    (hdec : ∀ j : Fin r, fsDecode (slot j) = (x, msgPrefix ms j, prevChals cs j))
    (hnoBad : ¬ ipFsBadDB r fsDecode doomed goodStep D)
    (hrec : ∀ j : Fin r, D (slot j) = some (cs j)) :
    ip.decide x ms cs = false := by
  let fullTr := List.ofFn fun i : Fin r => (ms i, cs i)
  refine hrbr.reject_of_doomed x ms cs <| by
    simpa only [fullTr, List.take_of_length_le (List.length_ofFn ..).le] using
      (Nat.rec (motive := fun k => k ≤ r → doomed x (fullTr.take k))
        (fun _ => by simpa only [List.take_zero] using hrbr.init_doomed x hx) (fun k ih hk => by
          let j : Fin r := ⟨k, hk⟩
          have hd := ih (Nat.le_of_lt hk)
          have hzip : (msgPrefix ms j).dropLast.zip (prevChals cs j) = fullTr.take k :=
            List.ext_getElem (by simp only [dropLast_msgPrefix, prevChals, fullTr, j,
              List.length_zip, List.length_take, List.length_ofFn, min_self]) fun _ _ _ => by
                simp only [dropLast_msgPrefix, prevChals, fullTr, List.getElem_zip,
                  List.getElem_take, List.getElem_ofFn]
          rw [List.take_succ_eq_append_getElem (List.length_ofFn ▸ hk)]
          simp only [fullTr, List.getElem_ofFn]
          exact hrbr.step_doomed x (fullTr.take k) (ms j) (cs j)
            ((List.length_take_le k fullTr).trans_lt hk) hd
            (Classical.byContradiction fun hng => hnoBad ⟨slot j, cs j, hrec j, by
              unfold ipFsBadAt
              rw [hdec j]
              exact ⟨(length_msgPrefix ms j).symm ▸ Nat.succ_pos _,
                (length_msgPrefix ms j).symm ▸ hk,
                by simp only [length_prevChals, length_msgPrefix], hzip.symm ▸ hd, by
                  rw [hzip]
                  simpa only [msgPrefix_eq_take_append, List.getLast_concat] using hng⟩⟩))
        r le_rfl)

end BadDB

/-! ### Single-channel compressed-oracle readout and headline soundness theorem -/

private theorem measureProb_le_add_sum_cover {κ : Type*} [Fintype κ] {r : ℕ}
    (ψ : EuclideanSpace ℂ κ) (Win P0 : κ → Prop) [DecidablePred Win] [DecidablePred P0]
    (P1 : Fin r → κ → Prop) [∀ j, DecidablePred (P1 j)]
    (hcover : ∀ p : κ, Win p → P0 p ∨ ∃ j : Fin r, P1 j p) :
    measureProb ψ (univ.filter Win) ≤
      measureProb ψ (univ.filter P0) + ∑ j : Fin r, measureProb ψ (univ.filter (P1 j)) := by
  classical
  refine ((measureProb_mono ψ fun p hp => ?_).trans
      (Finset.sum_union_le_of_nonneg fun _ _ => sq_nonneg _)).trans
    (add_le_add_right (Finset.sum_biUnion_le_of_nonneg univ _ fun _ _ => sq_nonneg _) _)
  simpa only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and] using
    hcover p (mem_filter.mp hp).2

section Soundness

variable {r : ℕ} {Stmt Msg Chal ι_FS W : Type*}
  [Fintype ι_FS] [DecidableEq ι_FS] [Fintype Chal] [AddCommGroup Chal] [Fintype W]

open Classical in
private theorem ipFsAugment_mismatch_sum_le (x₀ : ι_FS) (w₀ : W)
    (stmt : ι_FS × Chal × W → Stmt) (msgs : ι_FS × Chal × W → Fin r → Msg)
    (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS) (A : QuantumOracleAlg ι_FS Chal W)
    (hinit : ‖A.init‖ ≤ 1) :
    ∑ j : Fin r, measureProb (compJointRun (ipFsAugment x₀ w₀ stmt msgs fsEnc A) (A.queries + r))
        (univ.filter fun p =>
          p.2 (ipFsQuerySlot stmt msgs fsEnc (seqAugOrig p.1) (seqAugAcc p.1) j) ≠
            some (seqAugAcc p.1 j)) ≤
      2 * (r : ℝ) / (Fintype.card Chal : ℝ) := by
  let A_aug := ipFsAugment x₀ w₀ stmt msgs fsEnc A
  let slotOf (j : Fin r) (e : SeqAugReg r ι_FS Chal W) :=
    ipFsQuerySlot stmt msgs fsEnc (seqAugOrig e) (seqAugAcc e) j
  refine (sum_le_sum (g := fun _ => 2 / (Fintype.card Chal : ℝ)) fun j _ => ?_).trans_eq (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring)
  have hrec := (norm_mismatch_decompAll_le (slotOf j) (fun e => seqAugAcc e j)
    (stdJointRun A_aug (A.queries + r)) fun e D hne => by
      rw [stdJointRun_apply_eq]
      split_ifs with hfull
      · exact mul_eq_zero_of_right _ (by_contra fun hnz => hne (by
          rw [← Option.some_get (hfull (slotOf j e)),
            ipFsAugment_run_support x₀ w₀ stmt msgs fsEnc A _ hnz j]))
      · rfl).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (by
        rw [stdJointRun_eq_decompAll_compJointRun, decompAll.norm_map, norm_compJointRun]
        exact (norm_ipFsAugment_init x₀ w₀ stmt msgs fsEnc A).le.trans hinit))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hrec 2
  rw [stdJointRun_eq_decompAll_compJointRun, decompAll_involutive, norm_projOutcomes_sq,
    Real.sq_sqrt (by positivity)] at hsq
  convert hsq

open Classical in
/-- **Single-Channel Adaptive Multi-Round Fiat–Shamir QROM Soundness (from RBR Soundness)**:
for any `r`-round message-carrying `PublicCoinIP` with RBR escape probability at most `ε : ℝ≥0` on
proper doomed prefixes and any single-channel `QuantumOracleAlg ι_FS Chal W` adversary `A` with
`‖A.init‖ ≤ 1` and `A.queries ≤ q`, the `Game.succProbability` of `uniformROGame` that `A` outputs
a false statement `stmt a ∉ lang` and accepting messages `msgs a` is at most
`6 * (q + r)² * ε + 2 * r / |Chal|`.

**Model scope:** `A` is a purely unitary, sequential, single-query oracle algorithm with fixed
`queries`, table-independent step isometries, and a single final measurement (`measureProb`),
excluding intermediate measurements, parallel queries, and oracle-dependent quantum advice. -/
theorem fiat_shamir_rbr_qrom_soundness
    (R_FS : QromRange Chal)
    {ip : PublicCoinIP r Stmt Msg Chal} {lang : Set Stmt}
    {doomed : Stmt → List (Msg × Chal) → Prop}
    {goodStep : Stmt → List (Msg × Chal) → Msg → Chal → Prop}
    (hrbr : IPRoundByRoundSoundness ip lang doomed goodStep)
    {ε : ℝ≥0}
    (hε : ∀ (x : Stmt) (pref : List (Msg × Chal)) (m : Msg), pref.length < r → doomed x pref →
      ((univ.filter fun c : Chal => ¬ goodStep x pref m c).card : ℝ) ≤
        (ε : ℝ) * (Fintype.card Chal : ℝ))
    (stmt : ι_FS × Chal × W → Stmt) (msgs : ι_FS × Chal × W → Fin r → Msg)
    (fsDecode : ι_FS → IPFSQuery Stmt Msg Chal) (fsEnc : IPFSQuery Stmt Msg Chal → ι_FS)
    (hfs_inv : ∀ a (j : Fin r) (chals : Fin r → Chal),
      fsDecode (fsEnc (stmt a, msgPrefix (msgs a) j, prevChals chals j)) =
        (stmt a, msgPrefix (msgs a) j, prevChals chals j))
    (A : QuantumOracleAlg ι_FS Chal W) (hinit : ‖A.init‖ ≤ 1) (q : ℕ) (hq : A.queries ≤ q) :
    Game.succProbability (uniformROGame addStep A hinit fun H =>
        univ.filter fun a => stmt a ∉ lang ∧
          ipFSVerify ip (H ∘ fsEnc) (stmt a) (msgs a) = true) ≤
      6 * ((q + r : ℕ) : ℝ≥0) ^ 2 * ε + 2 * (r : ℝ≥0) / (Fintype.card Chal : ℝ≥0) := by
  rw [← NNReal.coe_le_coe, succProbability_uniformROGameAt,
    Real.coe_toNNReal _ (expect_nonneg fun _ _ => measureProb_nonneg _ _)]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast,
    NNReal.coe_div]
  rcases isEmpty_or_nonempty (ι_FS × Chal × W) with _ | ⟨⟨x₀, _, w₀⟩⟩
  · simp only [measureProb, Finset.univ_eq_empty, filter_empty, sum_empty, Fintype.expect_const]
    positivity
  · let A_aug := ipFsAugment x₀ w₀ stmt msgs fsEnc A
    let Win (e : SeqAugReg r ι_FS Chal W) := stmt (seqAugOrig e) ∉ lang ∧
      ip.decide (stmt (seqAugOrig e)) (msgs (seqAugOrig e)) (seqAugAcc e) = true
    refine (((expect_congr rfl fun H _ => (measureProb_ipFsAugment_run_eq x₀ w₀ stmt msgs fsEnc A H
        (fun a c => stmt a ∉ lang ∧ ip.decide (stmt a) (msgs a) c = true)).symm).trans
      (measureProb_compJointRun_adv_eq_expect A_aug (A.queries + r) Win).symm).trans_le ?_)
    refine (measureProb_le_add_sum_cover (compJointRun A_aug (A.queries + r)) (fun p => Win p.1)
      (fun p => ipFsBadDB r fsDecode doomed goodStep p.2)
      (fun j p => p.2 (ipFsQuerySlot stmt msgs fsEnc (seqAugOrig p.1) (seqAugAcc p.1) j) ≠
        some (seqAugAcc p.1 j)) fun ⟨e, D⟩ ⟨hnl, hacc⟩ => Classical.byContradiction fun hnone => by
        push Not at hnone
        exact Bool.false_ne_true <| (ip_decide_false_of_not_ipFsBadDB hrbr hnl
          (msgs (seqAugOrig e)) (seqAugAcc e)
          (ipFsQuerySlot stmt msgs fsEnc (seqAugOrig e) (seqAugAcc e))
          (hfs_inv (seqAugOrig e) · (seqAugAcc e)) hnone.1 hnone.2).symm.trans hacc).trans
      (add_le_add ?_ (by convert ipFsAugment_mismatch_sum_le x₀ w₀ stmt msgs fsEnc A hinit))
    simpa only [projDB, norm_projOutcomes_sq, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 6 * ε), ← mul_assoc,
      mul_comm (((q + r : ℕ) : ℝ) ^ 2) 6] using pow_le_pow_left₀ (norm_nonneg _)
        ((norm_projDB_ipFsBadDB_le R_FS r fsDecode doomed goodStep ε.coe_nonneg hε A_aug
          (A.queries + r)).trans <| (mul_le_of_le_one_right (by positivity)
            ((norm_ipFsAugment_init x₀ w₀ stmt msgs fsEnc A).le.trans hinit)).trans
          (by gcongr : _ ≤ ((q + r : ℕ) : ℝ) * Real.sqrt (6 * (ε : ℝ)))) 2

end Soundness

/-! ### Concrete 2-round Sumcheck non-vacuity witness -/

section Witness

private abbrev Sumcheck2Msg := ZMod 101 × ZMod 101

private abbrev Sumcheck2FSQuery :=
  (ZMod 101 × Sumcheck2Msg) ⊕ (ZMod 101 × Sumcheck2Msg × Sumcheck2Msg × ZMod 101)

private def sumcheck2IP : PublicCoinIP 2 (ZMod 101) Sumcheck2Msg (ZMod 101) where
  decide s msgs chals :=
    let p₀ := msgs 0
    let p₁ := msgs 1
    decide (p₀.1 + (p₀.1 + p₀.2) = s ∧
      p₁.1 + (p₁.1 + p₁.2) = p₀.1 + p₀.2 * chals 0 ∧
      p₁.1 + p₁.2 * chals 1 = 0)

-- `sumcheck2IP.decide` genuinely depends on the prover's messages in both rounds.
private example (c : Fin 2 → ZMod 101) :
    sumcheck2IP.decide 0 (fun _ => (0, 0)) c = true ∧
      sumcheck2IP.decide 0 (fun _ => (1, 0)) c = false ∧
      sumcheck2IP.decide 0 (fun j => if j = 0 then (0, 0) else (1, 0)) c = false := by
  have h2 : (1 + (1 + 0) : ZMod 101) ≠ 0 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [sumcheck2IP, add_zero, zero_mul, and_self, decide_true]
  · simp only [sumcheck2IP, decide_eq_false_iff_not, not_and]
    intro h
    exact absurd h h2
  · simp only [sumcheck2IP, ↓reduceIte, h10, add_zero, zero_mul, decide_eq_false_iff_not, not_and]
    intro _ h
    exact absurd h h2

private def sumcheck2Doomed (s : ZMod 101) : List (Sumcheck2Msg × ZMod 101) → Prop
  | [] => s ≠ 0
  | [(p₀, c₀)] => p₀.1 + (p₀.1 + p₀.2) ≠ s ∨ p₀.1 + p₀.2 * c₀ ≠ 0
  | [(p₀, c₀), (p₁, c₁)] =>
      p₀.1 + (p₀.1 + p₀.2) ≠ s ∨ p₁.1 + (p₁.1 + p₁.2) ≠ p₀.1 + p₀.2 * c₀ ∨
        p₁.1 + p₁.2 * c₁ ≠ 0
  | _ => False

private def sumcheck2GoodStep (s : ZMod 101) (pref : List (Sumcheck2Msg × ZMod 101))
    (m : Sumcheck2Msg) (c : ZMod 101) : Prop :=
  sumcheck2Doomed s (pref ++ [(m, c)])

private theorem sumcheck2_rbr :
    IPRoundByRoundSoundness sumcheck2IP ({0} : Set (ZMod 101))
      sumcheck2Doomed sumcheck2GoodStep where
  init_doomed _ hx h0 := hx (Set.mem_singleton_iff.mpr h0)
  step_doomed _ _ _ _ _ _ hg := hg
  reject_of_doomed s msgs chals hdom := by
    simp only [List.ofFn_succ, Fin.succ_zero_eq_one, List.ofFn_zero, sumcheck2Doomed] at hdom
    simpa only [sumcheck2IP, decide_eq_false_iff_not, not_and_or] using hdom

private theorem linear_sumcheck_root_unique (a b t c₁ c₂ : ZMod 101) (ht : t ≠ 0)
    (hsum : a + (a + b) = t) (h1 : a + b * c₁ = 0) (h2 : a + b * c₂ = 0) :
    c₁ = c₂ := by
  have : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hb : b ≠ 0 := fun hb0 => ht (by grind)
  exact mul_left_cancel₀ hb ((add_eq_zero_iff_eq_neg'.mp h1).trans
    (add_eq_zero_iff_eq_neg'.mp h2).symm)

open Classical in
private theorem sumcheck2_bad_card_le (s : ZMod 101) (pref : List (Sumcheck2Msg × ZMod 101))
    (m : Sumcheck2Msg) (hlen : pref.length < 2) (hdom : sumcheck2Doomed s pref) :
    ((univ.filter fun c : ZMod 101 => ¬ sumcheck2GoodStep s pref m c).card : ℝ) ≤
      (1 / 101 : ℝ) * (Fintype.card (ZMod 101) : ℝ) := by
  suffices (univ.filter fun c : ZMod 101 => ¬ sumcheck2GoodStep s pref m c).card ≤ 1 by
    simpa only [ZMod.card, Nat.cast_ofNat, Nat.cast_one,
      one_div_mul_cancel (by norm_num : (101 : ℝ) ≠ 0)] using (Nat.cast_le (α := ℝ)).mpr this
  refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => match pref with
    | [] => by
      simp only [mem_filter, sumcheck2GoodStep, List.nil_append, sumcheck2Doomed, not_or,
        not_not] at hc₁ hc₂
      exact linear_sumcheck_root_unique m.1 m.2 s c₁ c₂ hdom hc₁.2.1 hc₁.2.2 hc₂.2.2
    | [(p₀, c₀)] => by
      simp only [mem_filter, sumcheck2GoodStep, List.singleton_append, sumcheck2Doomed,
        not_or, not_not] at hc₁ hc₂
      exact linear_sumcheck_root_unique m.1 m.2 _ c₁ c₂ (hdom.resolve_left (· hc₁.2.1))
        hc₁.2.2.1 hc₁.2.2.2 hc₂.2.2.2
    | _ :: _ :: _ => absurd hlen (Nat.not_lt_of_ge (Nat.le_add_left 2 _))

private def sumcheck2FsEnc :
    IPFSQuery (ZMod 101) Sumcheck2Msg (ZMod 101) → Sumcheck2FSQuery
  | (s, [m₀], []) => Sum.inl (s, m₀)
  | (s, [m₀, m₁], [c₀]) => Sum.inr (s, m₀, m₁, c₀)
  | _ => Sum.inl (0, (0, 0))

private def sumcheck2FsDecode :
    Sumcheck2FSQuery → IPFSQuery (ZMod 101) Sumcheck2Msg (ZMod 101)
  | Sum.inl (s, m₀) => (s, [m₀], [])
  | Sum.inr (s, m₀, m₁, c₀) => (s, [m₀, m₁], [c₀])

private def sumcheck2WitnessMsgs : Fin 2 → Sumcheck2Msg
  | 0 => (1, -1)
  | 1 => (0, 0)

open Classical in
private noncomputable def sumcheck2WitnessAlg :
    QuantumOracleAlg Sumcheck2FSQuery (ZMod 101) Unit where
  queries := 1
  init := ket (Sum.inl (1, (1, -1)), 0, ())
  unitary _ := LinearIsometry.id

open Classical in
private theorem sumcheck2WitnessAlg_init : ‖sumcheck2WitnessAlg.init‖ ≤ 1 :=
  (norm_ket _).le

open Classical in
private theorem sumcheck2WitnessAlg_run (H : Sumcheck2FSQuery → ZMod 101) :
    sumcheck2WitnessAlg.run addStep H =
      ket (Sum.inl (1, (1, -1)), H (Sum.inl (1, (1, -1))), ()) := by
  simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, runValue, sumcheck2WitnessAlg,
    LinearIsometry.id_apply]
  convert (valueOracle_addStep_ket H (Sum.inl (1, (1, -1))) 0 ()).trans (by rw [zero_add])

private theorem sumcheck2Witness_verify_iff (H : Sumcheck2FSQuery → ZMod 101) :
    ipFSVerify sumcheck2IP (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs = true ↔
      H (Sum.inl (1, (1, -1))) = 1 := by
  have hc0 : ipFSChallenge (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs 0 =
      H (Sum.inl (1, (1, -1))) := rfl
  simp only [ipFSVerify, sumcheck2IP, sumcheck2WitnessMsgs, hc0, decide_eq_true_eq,
    add_neg_cancel, add_zero, zero_mul, neg_one_mul, true_and, and_true, ← sub_eq_add_neg]
  rw [eq_comm (a := (0 : ZMod 101)), sub_eq_zero, eq_comm]

-- Concrete 2-round Sumcheck non-vacuity witness (`r = 2`, `q = 1`, `ε = 1/101`):
-- `0 < 1/101 = LHS ≤ RHS = 58/101 < 1`.
open Classical in
private example :
    let lhs := Game.succProbability
      (uniformROGame addStep sumcheck2WitnessAlg sumcheck2WitnessAlg_init fun H =>
        univ.filter fun _ => (1 : ZMod 101) ∉ ({0} : Set (ZMod 101)) ∧
          ipFSVerify sumcheck2IP (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs = true)
    let rhs : ℝ≥0 := 6 * ((1 + 2 : ℕ) : ℝ≥0) ^ 2 * ((1 : ℝ≥0) / 101) +
      2 * ((2 : ℕ) : ℝ≥0) / (Fintype.card (ZMod 101) : ℝ≥0)
    0 < lhs ∧ lhs = 1 / 101 ∧ lhs ≤ rhs ∧ rhs = 58 / 101 ∧ rhs < 1 := by
  have h1ne0 : (1 : ZMod 101) ∉ ({0} : Set (ZMod 101)) := by
    simp only [Set.mem_singleton_iff]
    decide
  have hlhs :
      Game.succProbability
        (uniformROGame addStep sumcheck2WitnessAlg sumcheck2WitnessAlg_init fun H =>
          univ.filter fun _ => (1 : ZMod 101) ∉ ({0} : Set (ZMod 101)) ∧
            ipFSVerify sumcheck2IP (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs = true) =
        (1 / 101 : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [uniformROGame, succProbability_uniformROGameAt,
      Real.coe_toNNReal _ (expect_nonneg fun _ _ => measureProb_nonneg _ _)]
    have hpt (H : Sumcheck2FSQuery → ZMod 101) :
        measureProb (sumcheck2WitnessAlg.run addStep H)
            (univ.filter fun _ => (1 : ZMod 101) ∉ ({0} : Set (ZMod 101)) ∧
              ipFSVerify sumcheck2IP (H ∘ sumcheck2FsEnc) 1 sumcheck2WitnessMsgs = true) =
          if H (Sum.inl (1, (1, -1))) = 1 then (1 : ℝ) else 0 := by
      rw [sumcheck2WitnessAlg_run, measureProb_ket]
      simp only [mem_filter, mem_univ, true_and, h1ne0, not_false_eq_true,
        sumcheck2Witness_verify_iff]
    change (𝔼 H : Sumcheck2FSQuery → ZMod 101,
      measureProb (sumcheck2WitnessAlg.run addStep H) _) = _
    rw [expect_congr rfl fun H _ => hpt H,
      ← Fintype.expect_expect_update
        (fun H : Sumcheck2FSQuery → ZMod 101 =>
          if H (Sum.inl (1, (1, -1))) = 1 then (1 : ℝ) else 0) (Sum.inl (1, (1, -1)))]
    simp_rw [Function.update_self]
    rw [Fintype.expect_const, Fintype.expect_eq_sum_div_card, sum_ite_eq',
      ite_eq_left (mem_univ _), ZMod.card]
    norm_num
  have hbound := fiat_shamir_rbr_qrom_soundness (zModQromRange 101) sumcheck2_rbr
    (ε := (1 : ℝ≥0) / 101) (by simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      sumcheck2_bad_card_le)
    (fun _ => (1 : ZMod 101)) (fun _ => sumcheck2WitnessMsgs)
    sumcheck2FsDecode sumcheck2FsEnc (fun _ j _ => by fin_cases j <;> rfl)
    sumcheck2WitnessAlg sumcheck2WitnessAlg_init 1 le_rfl
  have hrhs : 6 * ((1 + 2 : ℕ) : ℝ≥0) ^ 2 * ((1 : ℝ≥0) / 101) +
      2 * ((2 : ℕ) : ℝ≥0) / (Fintype.card (ZMod 101) : ℝ≥0) = (58 / 101 : ℝ≥0) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat, ZMod.card]
    norm_num
  exact ⟨hlhs ▸ by norm_num, hlhs,
    (le_of_eq (congrArg Game.succProbability
      (congrArg (uniformROGame addStep sumcheck2WitnessAlg sumcheck2WitnessAlg_init)
        (funext fun _ => Finset.ext fun _ => by simp only [mem_filter])))).trans hbound,
    hrhs, hrhs ▸ by norm_num⟩

end Witness

end Cslib.Crypto.QROM
