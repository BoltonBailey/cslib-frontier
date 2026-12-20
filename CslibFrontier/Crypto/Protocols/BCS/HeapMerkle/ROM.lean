/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.Proto
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.UntilBad.TwoCost
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive ROM Soundness and Knowledge Soundness for Unpadded Heap-BCS

Proves original explicit non-asymptotic adaptive two-channel random-oracle soundness and
straight-line (zero-rewinding) deterministic round-by-round knowledge-soundness bounds for the
unpadded `2 * n` binary-heap BCS transform (`CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.Proto`)
over arbitrary per-round leaf counts `sizes : Fin r → ℕ` (with no `n = 2 ^ d` power-of-two
requirement; compare fixed-depth `2 ^ d` BCS in [BenSassonChiesaSpooner2016] and
[ChiesaYogev2024], Theorems 25.2.1, 26.1.1 / Construction 26.1.3, and Chapter 31).

Augmenting `bcsMemoize σ` with a monotone bad flag (`OracleComp.withBadFlag`) that latches whenever
a fresh Merkle query collides with `bcsForbiddenDigests` or a fresh Fiat–Shamir query escapes
`goodStep` yields both bounds through a single `OracleComp.toOuterMeasure_bad_le_two` application:
`(t_FS + r) * ε_rbr + Q_MT * ((3 * Q_MT + r * (t_FS + r)) * (1 / 2 ^ σ))` (without an extra
`(t_FS + r) ^ 2 / |Chal|` out-of-order state-restoration penalty). The knowledge-soundness bound
uses the deterministic-extraction predicate `IOPDeterministicRoundByRoundKnowledgeSoundness`
(matching `CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness`, strictly stronger hypothesis
than [ChiesaYogev2024], Definition 31.1.6; not a formalization of Theorem 31.3.1, which remains
open in #6042 and #5293).

## Main definitions

* `heapBcsExtractWitness`: straight-line witness extractor from the prover's Merkle trace.
* `heapBcsSoundnessProg`, `heapBcsSoundnessGame`: adaptive two-channel ROM soundness program and
  experiment.
* `heapBcsExecROM`, `heapBcsKnowledgeSoundnessGame`: combined execution and straight-line ROM
  knowledge-soundness experiment (extracting from the prover's Merkle trace before verification).

## Main results

* `heapBcsSoundnessGame_eq_run_bcsMemoize`: equivalence with `bcsMemoize σ`.
* `heapBcs_rom_soundness_bound`, `heapBcs_rom_soundness_bound_of_prover_verifier`: original
  adaptive ROM soundness bounds for unpadded heap-BCS under combined or separate prover/verifier
  Merkle budgets.
* `heapBcs_rom_knowledgeSoundness_bound`,
  `heapBcs_rom_knowledgeSoundness_bound_of_prover_verifier`: original deterministic-extraction
  round-by-round specialization of straight-line ROM knowledge soundness for unpadded heap-BCS.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (fixed-depth `2 ^ d` BCS background/comparator; unpadded `2 * n` heap-BCS bounds here are
  original).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapters 25, 26, and 31 (fixed-depth `2 ^ d` comparators: Theorem 25.2.1, pp. 276–278; Theorem
  26.1.1 and Construction 26.1.3, pp. 288–291; Definitions 31.1.1–31.1.2, Definition 31.1.6, and
  Theorem 31.2.1, pp. 382–388; unpadded `2 * n` heap-BCS bounds here are original).
-/

public section

namespace Cslib.Crypto.Protocols.BCS.HeapMerkle

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability Cslib.OracleComp
open Turing.MultiTapeTM
open scoped ENNReal

/-! ### 1. Straight-line trace extractors and two-channel ROM games -/

section ROMGames

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Straight-line witness extractor applying `iopExtract` to the prover's heap-extracted oracles. -/
@[expose] def heapBcsExtractWitness (sizes : Fin r → ℕ)
    (iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit) (decSym : List Bool → Sym)
    (defaultSym : Sym) (trMT : List (List Bool × List Bool)) (x : Stmt)
    (roots : Fin r → List Bool) : Wit :=
  iopExtract x (heapBcsExtractOracles sizes decSym defaultSym trMT d roots)

open Classical in
/-- Two-channel ROM soundness program for `heapBcsVerifyROM`. -/
@[expose] noncomputable def heapBcsSoundnessProg (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    OracleComp (BCSROMSpec Stmt Chal) Bool := do
  let (x, prf) ← P
  let ok ← heapBcsVerifyROM iop sizes encSym x prf
  return decide (x ∉ lang) && ok

/-- Adaptive two-channel ROM soundness game for `heapBcsVerifyROM`. -/
@[expose] noncomputable def heapBcsSoundnessGame [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) : PMF Bool :=
  (OracleComp.runWith (RandomOracle.answer (bcsOracleDist Stmt Chal σ))
    (heapBcsSoundnessProg iop sizes encSym lang P) (fun _ => none)).map Prod.fst

/-- `heapBcsSoundnessGame` equals the output marginal of `bcsMemoize σ` from `([], [])`. -/
theorem heapBcsSoundnessGame_eq_run_bcsMemoize [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) :
    heapBcsSoundnessGame iop sizes encSym lang P σ =
      ((OracleComp.interpret (bcsMemoize σ)
        (heapBcsSoundnessProg iop sizes encSym lang P)).run ([], [])).map Prod.fst := by
  rw [heapBcsSoundnessGame, show bcsOracleDist Stmt Chal σ =
      sumHandler (spec₁ := MerkleHashSpec) (spec₂ := BCSFSSpec Stmt Chal)
        (fun _ => BitString.uniformList σ) (fun _ => PMF.uniformOfFintype Chal) from
    funext fun | .inl _ => rfl | .inr _ => rfl]
  exact (RandomOracle.map_fst_run_interpret_memoizeSum_nil _ _ _).symm

/-- Combined prover-and-verifier ROM execution returning `((x, prf), ok)`. -/
@[expose] def heapBcsExecROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    OracleComp (BCSROMSpec Stmt Chal) ((Stmt × BCSProof r Sym) × Bool) := do
  let (x, prf) ← P
  let ok ← heapBcsVerifyROM iop sizes encSym x prf
  return ((x, prf), ok)

open Classical in
/-- Straight-line ROM knowledge-soundness game: extracts `w` from the prover's own Merkle trace
`trP` before running `heapBcsVerifyROM`, and returns `true` iff `ok = true ∧ ¬ rel x w`. -/
@[expose] noncomputable def heapBcsKnowledgeSoundnessGame [BEq Stmt] [BEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (rel : Stmt → Wit → Prop) (iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym) (defaultSym : Sym)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) : PMF Bool :=
  StateT.run' (s := (([], []) : BCSTraceState Stmt Chal)) do
    let (x, prf) ← OracleComp.interpret (bcsMemoize σ) P
    let (trP, _) ← get
    let w := heapBcsExtractWitness sizes iopExtract decSym defaultSym trP x prf.roots
    let ok ← OracleComp.interpret (bcsMemoize σ) (heapBcsVerifyROM iop sizes encSym x prf)
    return ok && decide (¬ rel x w)

end ROMGames

/-! ### 2. Flagged two-channel trace invariant and shared `toOuterMeasure_bad_le_two` bound -/

section TraceInvariant

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Prefix IOP transcript extracted from a Merkle trace `trMT`, root list `rts`, and challenge list
`chals`, using round-`i` heap size `sizes ⟨i, _⟩` (defaulting to `0` for `i ≥ r`). -/
@[expose] def heapBcsExtractTranscript (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (trMT : List (List Bool × List Bool))
    (rts : List (List Bool)) (chals : List Chal) : List (OracleTable d Sym × Chal) :=
  (rts.zip chals).mapIdx fun i (rt, c) =>
    (heapBcsExtractTable decSym defaultSym trMT d (if hi : i < r then sizes ⟨i, hi⟩ else 0) rt, c)

private theorem heapBcsExtractTable_cons_of_ne (decSym : List Bool → Sym) (defaultSym : Sym)
    (trMT : List (List Bool × List Bool)) (q : List Bool) {ans rt : List Bool} (d n : ℕ)
    (hrt : ans ≠ rt) (hch : ∀ p ∈ trMT, ans ≠ undelimit p.1 ∧ ans ≠ dropDelimited p.1) :
    heapBcsExtractTable decSym defaultSym ((q, ans) :: trMT) d n rt =
      heapBcsExtractTable decSym defaultSym trMT d n rt := by
  funext idx
  simp only [heapBcsExtractTable, heapExtractLeafFromTrace,
    extractLeafFromTrace_cons_of_ne trMT q (heapDepth n idx.val) (heapPos n idx.val) hrt hch]

private theorem heapBcsExtractTranscript_cons_of_ne (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (trMT : List (List Bool × List Bool)) (q : List Bool)
    {ans : List Bool} {rts : List (List Bool)} (chals : List Chal)
    (hrts : ∀ rt ∈ rts, ans ≠ rt)
    (hch : ∀ p ∈ trMT, ans ≠ undelimit p.1 ∧ ans ≠ dropDelimited p.1) :
    heapBcsExtractTranscript sizes decSym defaultSym d ((q, ans) :: trMT) rts chals =
      heapBcsExtractTranscript sizes decSym defaultSym d trMT rts chals := by
  refine List.ext_getElem (by simp only [heapBcsExtractTranscript, List.length_mapIdx])
    fun i hi₁ _ => ?_
  simp only [heapBcsExtractTranscript, List.getElem_mapIdx, List.getElem_zip]
  have hmem : rts[i]'(by
      simp only [heapBcsExtractTranscript, List.length_mapIdx, List.length_zip] at hi₁
      omega) ∈ rts := List.getElem_mem _
  rw [heapBcsExtractTable_cons_of_ne decSym defaultSym trMT q d _ (hrts _ hmem) hch]

private theorem heapBcsExtractTranscript_append_singleton (sizes : Fin r → ℕ)
    (decSym : List Bool → Sym) (defaultSym : Sym) (d : ℕ) (trMT : List (List Bool × List Bool))
    {rts : List (List Bool)} {chals : List Chal} (hlen : rts.length = chals.length)
    (hlt : rts.length < r) (rt : List Bool) (c : Chal) :
    heapBcsExtractTranscript sizes decSym defaultSym d trMT (rts ++ [rt]) (chals ++ [c]) =
      heapBcsExtractTranscript sizes decSym defaultSym d trMT rts chals ++
        [(heapBcsExtractTable decSym defaultSym trMT d (sizes ⟨rts.length, hlt⟩) rt, c)] := by
  have hzlen : (rts.zip chals).length = rts.length := by
    rw [List.length_zip, ← hlen, Nat.min_self]
  refine List.ext_getElem ?_ fun i hi₁ _ => ?_
  · simp only [heapBcsExtractTranscript, List.length_mapIdx, List.length_append, List.length_zip,
      List.length_singleton, ← hlen, Nat.min_self]
  · simp only [heapBcsExtractTranscript, List.length_mapIdx, List.length_zip, List.length_append,
      List.length_singleton, ← hlen, Nat.min_self] at hi₁
    by_cases hi : i < rts.length
    · simp only [heapBcsExtractTranscript, List.getElem_mapIdx, List.getElem_zip,
        List.getElem_append_left hi, List.getElem_append_left (hlen ▸ hi)]
      rw [List.getElem_append_left (by rw [List.length_mapIdx, hzlen]; exact hi)]
      simp only [List.getElem_mapIdx, List.getElem_zip]
    · obtain rfl : i = rts.length := by omega
      simp only [heapBcsExtractTranscript, List.getElem_mapIdx, List.getElem_zip, hlt, ↓reduceDIte]
      rw [List.getElem_append_right (le_refl rts.length), List.getElem_append_right hlen.ge,
        List.getElem_append_right (by rw [List.length_mapIdx, hzlen])]
      simp only [List.getElem_singleton]

private theorem heapBcsExtractTranscript_ofFn (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (trMT : List (List Bool × List Bool))
    (roots : Fin r → List Bool) (chals : Fin r → Chal) :
    heapBcsExtractTranscript sizes decSym defaultSym d trMT (List.ofFn roots) (List.ofFn chals) =
      List.ofFn fun j : Fin r =>
        (heapBcsExtractOracles sizes decSym defaultSym trMT d roots j, chals j) := by
  refine List.ext_getElem (by simp only [heapBcsExtractTranscript, List.length_mapIdx,
      List.length_zip, List.length_ofFn, Nat.min_self]) fun i _ hi => ?_
  simp only [List.length_ofFn] at hi
  simp only [heapBcsExtractTranscript, heapBcsExtractOracles, List.getElem_mapIdx,
    List.getElem_zip, List.getElem_ofFn, hi, ↓reduceDIte]

/-- Single-entry RBR non-escape condition on a recorded Fiat–Shamir pair `(q, c)`. -/
@[expose] def heapFSEntryGood (sizes : Fin r → ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (guard : Stmt → Prop) (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (trMT : List (List Bool × List Bool)) (e : BCSFSQuery Stmt Chal × Chal) : Prop :=
  match e with
  | ((x, rts, prev), c) =>
    ∀ (h1 : 0 < rts.length) (h2 : rts.length ≤ r), prev.length + 1 = rts.length → guard x →
      let pref := heapBcsExtractTranscript sizes decSym defaultSym d trMT rts.dropLast prev
      let π := heapBcsExtractTable decSym defaultSym trMT d (sizes ⟨rts.length - 1, by omega⟩)
        (rts.getLast (List.ne_nil_of_length_pos h1))
      doomed x pref → goodStep x pref π c

/-- Two-channel trace invariant with root-extraction stability relative to snapshot `snap`. -/
private def heapGoodState (sizes : Fin r → ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (guard : Stmt → Prop) (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (snap st : BCSTraceState Stmt Chal) : Prop :=
  TraceCollisionFree st.1 ∧
    (∀ e ∈ st.2, heapFSEntryGood sizes decSym defaultSym guard doomed goodStep st.1 e) ∧
    (∀ e ∈ snap.2, e ∈ st.2) ∧
    (∀ rt ∈ snap.2.flatMap (fun ((_, rts, _), _) => rts.take r), ∀ n idx,
      heapExtractLeafFromTrace st.1 n rt idx = heapExtractLeafFromTrace snap.1 n rt idx)

/-- Prepending a fresh MT answer outside `bcsForbiddenDigests` preserves `heapGoodState`. -/
private theorem heapGoodState_cons_mt {sizes : Fin r → ℕ} {decSym : List Bool → Sym}
    {defaultSym : Sym} {guard : Stmt → Prop}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {snap : BCSTraceState Stmt Chal} {trMT : List (List Bool × List Bool)}
    {trFS : List (BCSFSQuery Stmt Chal × Chal)} (q : List Bool) {ans : List Bool}
    (hg : heapGoodState sizes decSym defaultSym guard doomed goodStep snap (trMT, trFS))
    (hnot : ans ∉ bcsForbiddenDigests r (trMT, trFS)) :
    heapGoodState sizes decSym defaultSym guard doomed goodStep snap ((q, ans) :: trMT, trFS) := by
  rcases hg with ⟨hfree, hfs, hsub, hstab⟩
  obtain ⟨hnoOut, hnoCh, hnoRt⟩ := mem_bcsForbiddenDigests_not_elim hnot
  refine ⟨traceCollisionFree_cons_iff.mpr ⟨hfree, fun p hp heq => absurd heq (hnoOut p hp)⟩,
    fun e he => ?_, hsub, fun rt hrt n idx => ?_⟩
  · rcases e with ⟨⟨x, rts, prev⟩, c⟩
    intro h1 h2 hpl hgx
    have hneRt : ∀ u ∈ rts, ans ≠ u := fun u hu heq => hnoRt (List.mem_flatMap.mpr
      ⟨((x, rts, prev), c), he, by dsimp only; rwa [List.take_of_length_le h2, heq]⟩)
    dsimp only
    rw [heapBcsExtractTranscript_cons_of_ne sizes decSym defaultSym d trMT q prev
        (fun u hu => hneRt u (List.dropLast_subset _ hu)) hnoCh,
      heapBcsExtractTable_cons_of_ne decSym defaultSym trMT q d _
        (hneRt _ (List.getLast_mem _)) hnoCh]
    exact hfs _ he h1 h2 hpl hgx
  · obtain ⟨e, he, hrtE⟩ := List.mem_flatMap.mp hrt
    have hne : ans ≠ rt := fun heq => hnoRt (List.mem_flatMap.mpr ⟨e, hsub e he, heq ▸ hrtE⟩)
    rw [heapExtractLeafFromTrace,
      extractLeafFromTrace_cons_of_ne trMT q (heapDepth n idx) (heapPos n idx) hne hnoCh]
    exact hstab rt hrt n idx

/-- Under `heapFSEntryGood`, any `ValidFSChain` for a guarded statement stays `doomed`. -/
theorem doomed_of_validFSChain {sizes : Fin r → ℕ} {decSym : List Bool → Sym}
    {defaultSym : Sym} {guard : Stmt → Prop}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hstep : ∀ x pref π c, doomed x pref → goodStep x pref π c → doomed x (pref ++ [(π, c)]))
    {trMT : List (List Bool × List Bool)} {trFS : List (BCSFSQuery Stmt Chal × Chal)}
    (hfs : ∀ e ∈ trFS, heapFSEntryGood sizes decSym defaultSym guard doomed goodStep trMT e)
    {x : Stmt} (hgx : guard x) (hinit : doomed x [])
    {roots : Fin r → List Bool} {chals : Fin r → Chal}
    (hchain : ValidFSChain trFS x (List.ofFn roots) (List.ofFn chals)) :
    doomed x (List.ofFn fun j : Fin r =>
      (heapBcsExtractOracles sizes decSym defaultSym trMT d roots j, chals j)) := by
  have haux : ∀ (k : ℕ), k ≤ r → doomed x (heapBcsExtractTranscript sizes decSym defaultSym d trMT
      ((List.ofFn roots).take k) ((List.ofFn chals).take k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, heapBcsExtractTranscript, List.zip_nil_left, List.mapIdx_nil]
      exact hinit
    | succ k ih =>
      intro hk
      have hkr : k < r := hk
      have hmem := hchain.2 k (by rwa [List.length_ofFn])
      have hrtT : (List.ofFn roots).take (k + 1) = (List.ofFn roots).take k ++ [roots ⟨k, hkr⟩] :=
        by rw [List.take_succ_eq_append_getElem (by rwa [List.length_ofFn]), List.getElem_ofFn]
      have hchT : (List.ofFn chals).take (k + 1) = (List.ofFn chals).take k ++ [chals ⟨k, hkr⟩] :=
        by rw [List.take_succ_eq_append_getElem (by rwa [List.length_ofFn]), List.getElem_ofFn]
      have hlenR : ((List.ofFn roots).take k).length = k := by
        rw [List.length_take, List.length_ofFn, Nat.min_eq_left hkr.le]
      have hlenC : ((List.ofFn chals).take k).length = k := by
        rw [List.length_take, List.length_ofFn, Nat.min_eq_left hkr.le]
      have hlenR1 : ((List.ofFn roots).take (k + 1)).length = k + 1 := by
        rw [hrtT, List.length_append, hlenR, List.length_singleton]
      simp only [List.getElem_ofFn] at hmem
      have hgs := hfs _ hmem (by omega) (by omega) (by omega) hgx
      simp only [hrtT, List.dropLast_concat, List.getLast_concat, List.length_append, hlenR,
        List.length_singleton, Nat.add_sub_cancel] at hgs
      rw [hrtT, hchT, heapBcsExtractTranscript_append_singleton sizes decSym defaultSym d trMT
        (hlenR.trans hlenC.symm) (by omega)]
      simp only [hlenR]
      exact hstep x _ _ _ (ih hkr.le) (hgs (ih hkr.le))
  have hfull := haux r le_rfl
  rw [List.take_of_length_le (by rw [List.length_ofFn]),
    List.take_of_length_le (by rw [List.length_ofFn]), heapBcsExtractTranscript_ofFn] at hfull
  exact hfull

open Classical in
/-- Per-step flagged kernel augmenting `bcsMemoize σ` with a Boolean bad indicator that fires when a
fresh MT query hits `bcsForbiddenDigests` or a fresh FS query violates `heapFSEntryGood`. -/
private noncomputable def heapBcsStep [BEq Stmt] [BEq Chal] [Fintype Chal] [Nonempty Chal]
    (sizes : Fin r → ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (guard : Stmt → Prop) (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (σ : ℕ) : (q : List Bool ⊕ BCSFSQuery Stmt Chal) → BCSTraceState Stmt Chal →
    PMF (BCSROMSpec Stmt Chal q × (BCSTraceState Stmt Chal × Bool))
  | .inl q, (trMT, trFS) =>
    (memoize (fun _ => BitString.uniformList σ) q trMT).map fun (a, trMT') =>
      (a, ((trMT', trFS), decide (trMT.lookup q = none ∧ a ∈ bcsForbiddenDigests r (trMT, trFS))))
  | .inr q, (trMT, trFS) =>
    (memoize (fun _ => PMF.uniformOfFintype Chal) q trFS).map fun (c, trFS') =>
      (c, ((trMT, trFS'), decide (trFS.lookup q = none ∧
        ¬ heapFSEntryGood sizes decSym defaultSym guard doomed goodStep trMT (q, c))))

/-- Dropping the bad indicator from `heapBcsStep` recovers `bcsMemoize σ`. -/
private theorem heapBcsStep_map_fst [BEq Stmt] [BEq Chal] [Fintype Chal] [Nonempty Chal]
    (sizes : Fin r → ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (guard : Stmt → Prop) (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (σ : ℕ) (q : List Bool ⊕ BCSFSQuery Stmt Chal) (st : BCSTraceState Stmt Chal) :
    (heapBcsStep sizes decSym defaultSym guard doomed goodStep σ q st).map (Prod.map id Prod.fst) =
      bcsMemoize σ q st := by
  cases q <;> rcases st with ⟨trMT, trFS⟩ <;>
    simp only [heapBcsStep, bcsMemoize, RandomOracle.memoizeSum_inl, RandomOracle.memoizeSum_inr,
      PMF.map_comp] <;> rfl

/-- Dropping the bad flag from an execution of `withBadFlag (heapBcsStep ...)` recovers
`bcsMemoize σ`. -/
private theorem run_interpret_heapBcsFlagged_map_fst [BEq Stmt] [BEq Chal] [Fintype Chal]
    [Nonempty Chal] {α : Type} (sizes : Fin r → ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (guard : Stmt → Prop) (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (σ : ℕ) (prog : OracleComp (BCSROMSpec Stmt Chal) α) (st : BCSTraceState Stmt Chal)
    (b : Bool) :
    ((OracleComp.interpret
        (withBadFlag (heapBcsStep sizes decSym defaultSym guard doomed goodStep σ)) prog).run
        (st, b)).map (Prod.map id Prod.fst) =
      (OracleComp.interpret (bcsMemoize σ) prog).run st :=
  run_interpret_withBadFlag_map_fst _ (bcsMemoize σ)
    (heapBcsStep_map_fst sizes decSym defaultSym guard doomed goodStep σ) prog st b

/-- Any supported outcome of `withBadFlag (heapBcsStep ...)` projects to the support of
`bcsMemoize σ`. -/
private theorem mem_support_bcsMemoize_of_flagged [BEq Stmt] [BEq Chal] [Fintype Chal]
    [Nonempty Chal] {α : Type} {sizes : Fin r → ℕ} {decSym : List Bool → Sym} {defaultSym : Sym}
    {guard : Stmt → Prop} {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {σ : ℕ} {prog : OracleComp (BCSROMSpec Stmt Chal) α} {st st' : BCSTraceState Stmt Chal}
    {a : α} {b b' : Bool}
    (h : (a, (st', b')) ∈ ((OracleComp.interpret
      (withBadFlag (heapBcsStep sizes decSym defaultSym guard doomed goodStep σ)) prog).run
      (st, b)).support) :
    (a, st') ∈ ((OracleComp.interpret (bcsMemoize σ) prog).run st).support := by
  rw [← run_interpret_heapBcsFlagged_map_fst sizes decSym defaultSym guard doomed goodStep σ prog
    st b, PMF.mem_support_map_iff]
  exact ⟨(a, (st', b')), h, rfl⟩

/-- Every unflagged execution of `withBadFlag (heapBcsStep ...)` preserves `heapGoodState`. -/
private theorem heapGoodState_of_mem_support_flagged [BEq Stmt] [BEq Chal] [Fintype Chal]
    [Nonempty Chal] {α : Type} {sizes : Fin r → ℕ} {decSym : List Bool → Sym} {defaultSym : Sym}
    {guard : Stmt → Prop} {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (σ : ℕ) (snap : BCSTraceState Stmt Chal) {prog : OracleComp (BCSROMSpec Stmt Chal) α}
    {st st' : BCSTraceState Stmt Chal} {a : α}
    (hg : heapGoodState sizes decSym defaultSym guard doomed goodStep snap st)
    (h : (a, (st', false)) ∈ ((OracleComp.interpret
      (withBadFlag (heapBcsStep sizes decSym defaultSym guard doomed goodStep σ)) prog).run
      (st, false)).support) :
    heapGoodState sizes decSym defaultSym guard doomed goodStep snap st' :=
  OracleComp.run_interpret_invariant
    (withBadFlag (heapBcsStep sizes decSym defaultSym guard doomed goodStep σ))
    (fun p => p.2 = false → heapGoodState sizes decSym defaultSym guard doomed goodStep snap p.1)
    (fun q ⟨⟨trMT, trFS⟩, b₀⟩ hinv _ ⟨_, b₁⟩ h₁ hb₁ => by
      subst hb₁
      obtain rfl : b₀ = false := Bool.eq_false_iff.mpr fun hb =>
        Bool.false_ne_true (isFlagMonotone_withBadFlag _ q (trMT, trFS) _ (hb ▸ h₁))
      have hg₀ := hinv rfl
      rw [withBadFlag_false] at h₁
      cases q with
      | inl qMT =>
        supp_cases h₁ [heapBcsStep] with ⟨⟨a', trMT'⟩, hm, rfl, ⟨rfl, rfl⟩, hdec⟩
        cases hlk : trMT.lookup qMT with
        | some _ =>
          rw [memoize_of_some _ _ _ _ hlk, Probability.PMF.monad_pure_eq_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          exact hm.2 ▸ hg₀
        | none =>
          rw [memoize_of_none _ _ _ hlk] at hm
          supp_cases hm with ⟨_, _, rfl, rfl⟩
          simp only [hlk, true_and, decide_eq_false_iff_not] at hdec
          exact heapGoodState_cons_mt qMT hg₀ hdec
      | inr qFS =>
        supp_cases h₁ [heapBcsStep] with ⟨⟨c', trFS'⟩, hm, rfl, ⟨rfl, rfl⟩, hdec⟩
        cases hlk : trFS.lookup qFS with
        | some _ =>
          rw [memoize_of_some _ _ _ _ hlk, Probability.PMF.monad_pure_eq_pure,
            PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          exact hm.2 ▸ hg₀
        | none =>
          rw [memoize_of_none _ _ _ hlk] at hm
          simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hm
          rcases hm with ⟨_, _, rfl, rfl⟩
          simp only [hlk, true_and, decide_eq_false_iff_not, not_not] at hdec
          rcases hg₀ with ⟨hfree, hfs, hsub, hstab⟩
          exact ⟨hfree, fun e he => (List.mem_cons.mp he).elim (fun h => h.symm ▸ hdec) (hfs e),
            fun e he => List.mem_cons_of_mem _ (hsub e he), hstab⟩)
    prog (st, false) (fun _ => hg) a (st', false) h rfl

/-- Single-step bad-flag probability bound for `withBadFlag (heapBcsStep ...)`. -/
private theorem heapBcsFlagged_step_bad_le [BEq Stmt] [BEq Chal] [Fintype Chal] [Nonempty Chal]
    {sizes : Fin r → ℕ} {decSym : List Bool → Sym} {defaultSym : Sym} {guard : Stmt → Prop}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {ε_rbr : ℝ≥0∞}
    (hesc : ∀ x, guard x → ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    (σ : ℕ) (q : List Bool ⊕ BCSFSQuery Stmt Chal) (p : BCSTraceState Stmt Chal × Bool)
    (hp : ¬ FlagBad p) :
    (withBadFlag (heapBcsStep sizes decSym defaultSym guard doomed goodStep σ) q p).toOuterMeasure
        {x | FlagBad x.2} ≤
      (bcsMTCost q : ℝ≥0∞) *
          (((3 * p.1.1.length + r * p.1.2.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) +
        (bcsFSCost q : ℝ≥0∞) * ε_rbr := by
  classical
  rcases p with ⟨⟨trMT, trFS⟩, b⟩
  obtain rfl : b = false := Bool.eq_false_iff.mpr hp
  rw [withBadFlag_false]
  cases q with
  | inl qMT =>
    simp only [heapBcsStep, bcsMTCost, bcsFSCost, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
      add_zero, PMF.toOuterMeasure_map_apply]
    cases hlk : trMT.lookup qMT with
    | some _ =>
      rw [memoize_of_some _ _ _ _ hlk, Probability.PMF.monad_pure_eq_pure,
        PMF.toOuterMeasure_pure_apply]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, FlagBad, reduceCtorEq, false_and,
        decide_false, Bool.false_eq_true, ↓reduceIte, zero_le]
    | none =>
      rw [memoize_of_none _ _ _ hlk]
      change ((BitString.uniformList σ).map fun a => (a, (qMT, a) :: trMT)).toOuterMeasure _ ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      refine ((BitString.uniformList σ).toOuterMeasure.mono fun ans hans => ?_).trans
        ((PMF.toOuterMeasure_uniformList_mem_list_le σ
          (bcsForbiddenDigests r (trMT, trFS))).trans ?_)
      · simpa only [Set.mem_preimage, Set.mem_ofPred_eq, FlagBad, true_and,
          decide_eq_true_eq] using hans
      · gcongr
        exact_mod_cast length_bcsForbiddenDigests_le r (trMT, trFS)
  | inr qFS =>
    simp only [heapBcsStep, bcsMTCost, bcsFSCost, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one,
      one_mul, PMF.toOuterMeasure_map_apply]
    cases hlk : trFS.lookup qFS with
    | some _ =>
      rw [memoize_of_some _ _ _ _ hlk, Probability.PMF.monad_pure_eq_pure,
        PMF.toOuterMeasure_pure_apply]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, FlagBad, reduceCtorEq, false_and,
        decide_false, Bool.false_eq_true, ↓reduceIte, zero_le]
    | none =>
      rw [memoize_of_none _ _ _ hlk]
      change ((PMF.uniformOfFintype Chal).map fun c => (c, (qFS, c) :: trFS)).toOuterMeasure _ ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      rcases qFS with ⟨x, rts, prev⟩
      by_cases hcond : 0 < rts.length ∧ rts.length ≤ r ∧ prev.length + 1 = rts.length ∧ guard x ∧
          doomed x (heapBcsExtractTranscript sizes decSym defaultSym d trMT rts.dropLast prev)
      · rcases hcond with ⟨h1, h2, hpl, hgx, hdm⟩
        let π := heapBcsExtractTable decSym defaultSym trMT d (sizes ⟨rts.length - 1, by omega⟩)
          (rts.getLast (List.ne_nil_of_length_pos h1))
        refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono fun c hc => ?_).trans
          (hesc x hgx _ π hdm)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, FlagBad, true_and,
          decide_eq_true_eq] at hc
        exact fun hgs => hc fun _ _ _ _ _ => hgs
      · refine ((PMF.uniformOfFintype Chal).toOuterMeasure.mono (s₂ := ∅) fun c hc => ?_).trans ?_
        · simp only [Set.mem_preimage, Set.mem_ofPred_eq, FlagBad, true_and,
            decide_eq_true_eq] at hc
          exact hc fun h1 h2 hpl hgx hdm => (hcond ⟨h1, h2, hpl, hgx, hdm⟩).elim
        · rw [MeasureTheory.OuterMeasure.empty]
          exact zero_le

/-- Shared two-channel union bound for `withBadFlag (heapBcsStep ...)` via
`OracleComp.toOuterMeasure_bad_le_two`. -/
private theorem toOuterMeasure_heapBcsFlagged_bad_le [BEq Stmt] [BEq Chal] [Fintype Chal]
    [Nonempty Chal] {α : Type} {sizes : Fin r → ℕ} {decSym : List Bool → Sym} {defaultSym : Sym}
    {guard : Stmt → Prop} {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {ε_rbr : ℝ≥0∞}
    (hesc : ∀ x, guard x → ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    (σ : ℕ) {prog : OracleComp (BCSROMSpec Stmt Chal) α} {Q_MT Q_FS : ℕ}
    (hMT : IsCostBounded bcsMTCost prog Q_MT) (hFS : IsCostBounded bcsFSCost prog Q_FS) :
    ((OracleComp.interpret
      (withBadFlag (heapBcsStep sizes decSym defaultSym guard doomed goodStep σ)) prog).run
      (([], []), false)).toOuterMeasure {y | FlagBad y.2} ≤
      (Q_FS : ℝ≥0∞) * ε_rbr +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * Q_FS : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  refine (OracleComp.toOuterMeasure_bad_le_two
    (handler := withBadFlag (heapBcsStep sizes decSym defaultSym guard doomed goodStep σ))
    (bad := FlagBad) bcsMTCost bcsFSCost
    (fun p => ((3 * p.1.1.length + r * p.1.2.length : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ))
    (3 * ((1 : ℝ≥0∞) / 2 ^ σ)) ((r : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) ε_rbr
    (heapBcsFlagged_step_bad_le hesc σ)
    (fun q ⟨⟨trMT, trFS⟩, b⟩ hp ⟨a, ⟨trMT', trFS'⟩, b'⟩ hx _ => by
      obtain rfl : b = false := Bool.eq_false_iff.mpr hp
      rw [withBadFlag_false] at hx
      have hnat : 3 * trMT'.length + r * trFS'.length ≤
          3 * trMT.length + r * trFS.length + 3 * bcsMTCost q + r * bcsFSCost q := by
        cases q with
        | inl qMT =>
          supp_cases hx [heapBcsStep] with ⟨⟨_, _⟩, hm, rfl, ⟨rfl, rfl⟩, _⟩
          have hl := RandomOracle.length_le_of_mem_support_memoize _ qMT trMT hm
          simp only [bcsMTCost, bcsFSCost]
          dsimp only at hl
          omega
        | inr qFS =>
          supp_cases hx [heapBcsStep] with ⟨⟨_, _⟩, hm, rfl, ⟨rfl, rfl⟩, _⟩
          have hl := RandomOracle.length_le_of_mem_support_memoize _ qFS trFS hm
          have hmul := Nat.mul_le_mul_left r hl
          rw [Nat.mul_add] at hmul
          simp only [bcsMTCost, bcsFSCost]
          dsimp only at hmul
          omega
      refine (mul_le_mul_left (Nat.cast_le.mpr hnat) _).trans_eq ?_
      push_cast
      ring)
    hMT hFS (s := (([], []), false)) Bool.false_ne_true).trans_eq ?_
  simp only [List.length_nil, mul_zero, add_zero]
  push_cast
  ring

end TraceInvariant

/-! ### 3. Adaptive ROM soundness and straight-line RBR knowledge soundness -/

section ROMBounds

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- **Adaptive two-channel ROM soundness** of `heapBcsVerifyROM` for arbitrary per-round heap sizes
`sizes : Fin r → ℕ` (no power-of-two requirement). -/
theorem heapBcs_rom_soundness_bound [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal]
    [Nonempty Chal] {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ)
    {lang : Set Stmt} {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep) {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (heapBcsSoundnessProg iop sizes encSym lang P) Q_MT) :
    heapBcsSoundnessGame iop sizes encSym lang P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) * ε_rbr +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hFS_tot :
      IsCostBounded bcsFSCost (heapBcsSoundnessProg iop sizes encSym lang P) (t_FS + r) :=
    hFS.bind fun (x, prf) =>
      (isCostBounded_bcsFSCost_heapBcsVerifyROM iop sizes encSym x prf).bind fun _ => .pure _ 0
  rw [heapBcsSoundnessGame_eq_run_bcsMemoize,
    ← run_interpret_heapBcsFlagged_map_fst sizes decSym defaultSym (· ∉ lang) doomed goodStep σ
      (heapBcsSoundnessProg iop sizes encSym lang P) ([], []) false,
    PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ fun y hy => ?_).trans
    (toOuterMeasure_heapBcsFlagged_bad_le hescape σ hMT hFS_tot)
  rcases y with ⟨b, st, flag⟩
  rcases hy with ⟨hb, hsupp⟩
  simp only [Set.mem_preimage, Function.comp_apply, Prod.map_fst, id_eq,
    Set.mem_singleton_iff] at hb
  subst hb
  cases flag with
  | true => rfl
  | false =>
    obtain ⟨hfree, hfs, -, -⟩ := heapGoodState_of_mem_support_flagged σ ([], [])
      ⟨traceCollisionFree_nil, (fun _ h => by cases h), (fun _ h => h), (fun _ _ _ _ => rfl)⟩ hsupp
    have hmem := mem_support_bcsMemoize_of_flagged hsupp
    supp_cases hmem [heapBcsSoundnessProg, run_interpret_bind, run_interpret_pure] with
      ⟨⟨⟨x, prf⟩, st₁⟩, -, ⟨ok, st₂⟩, hver, hret, rfl⟩
    have hret' := hret.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hret'
    rcases hret' with ⟨hx, rfl⟩
    obtain ⟨chals, hchain, hiop⟩ :=
      exists_validFSChain_and_iopVerify_of_mem_support_heapBcsVerifyROM iop sizes hdec
        defaultSym σ x prf hver hfree
    have hdm := doomed_of_validFSChain hrbr.step_doomed hfs hx (hrbr.init_doomed x hx) hchain
    exact (Bool.false_ne_true ((hrbr.reject_of_doomed x _ chals hdm).symm.trans hiop)).elim

/-- Separate prover/verifier Merkle-budget form of `heapBcs_rom_soundness_bound`. -/
theorem heapBcs_rom_soundness_bound_of_prover_verifier [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ)
    {lang : Set Stmt} {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep) {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (heapBcsVerifyROM iop sizes encSym x prf) q_V) :
    heapBcsSoundnessGame iop sizes encSym lang P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) * ε_rbr +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  heapBcs_rom_soundness_bound sizes hrbr hescape hdec defaultSym σ hFS
    (hMT.bind_on_support fun (x, prf) hm => (hV x prf hm).bind fun _ => .pure _ 0)

/-- Deterministic-extraction round-by-round specialization of straight-line ROM knowledge soundness
for the unpadded `2 * n` binary-heap BCS transform over arbitrary per-round heap sizes
`sizes : Fin r → ℕ` (original unpadded-heap extension; strictly stronger hypothesis than
[ChiesaYogev2024], Definition 31.1.6; not a formalization of Theorem 31.3.1, which remains open in
#6042 and #5293; compare fixed-depth `2 ^ d` BCS in [BenSassonChiesaSpooner2016] and
[ChiesaYogev2024], Theorem 26.1.1 and Construction 26.1.3, printed pp. 288–291): extracts from
`trP` before the verifier runs under `IOPDeterministicRoundByRoundKnowledgeSoundness`. -/
theorem heapBcs_rom_knowledgeSoundness_bound [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal]
    [Fintype Chal] [Nonempty Chal] {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ)
    {rel : Stmt → Wit → Prop} {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (heapBcsExecROM iop sizes encSym P) Q_MT) :
    heapBcsKnowledgeSoundnessGame iop sizes rel iopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) * ε_rbr +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  classical
  let step := heapBcsStep sizes decSym defaultSym (fun _ => True) doomed goodStep σ
  let ksFlagged : PMF (Bool × Bool) :=
    ((OracleComp.interpret (withBadFlag step) P).run (([], []), false)).bind fun ((x, prf), stP,
      bP) => ((OracleComp.interpret (withBadFlag step) (heapBcsVerifyROM iop sizes encSym x
        prf)).run (stP, bP)).map fun (ok, _, b₃) => (ok && decide (¬ rel x
          (heapBcsExtractWitness sizes iopExtract decSym defaultSym stP.1 x prf.roots)), b₃)
  have hFst : ksFlagged.map Prod.fst =
      heapBcsKnowledgeSoundnessGame iop sizes rel iopExtract encSym decSym defaultSym P σ := by
    simp only [ksFlagged, heapBcsKnowledgeSoundnessGame, StateT.run'_eq, StateT.run_get,
      interp_norm, pmf_norm, PMF.monad_map_eq_map,
      ← run_interpret_heapBcsFlagged_map_fst sizes decSym defaultSym (fun _ => True) doomed
        goodStep σ P ([], []) false, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨x, prf⟩, ⟨stP, bP⟩⟩ => ?_)
    dsimp only [Prod.map_apply, id_eq]
    rw [← run_interpret_heapBcsFlagged_map_fst sizes decSym defaultSym (fun _ => True) doomed
      goodStep σ (heapBcsVerifyROM iop sizes encSym x prf) stP bP, PMF.bind_map]
    rfl
  rw [← hFst, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ (t := Prod.snd ⁻¹' {true}) ?_).trans ?_
  · rintro ⟨_, _ | _⟩ ⟨rfl, hsupp⟩
    · supp_cases hsupp [ksFlagged] with
        ⟨⟨⟨x, prf⟩, ⟨trP, trFS₁⟩, bP⟩, hP, ⟨ok, ⟨trMT₃, trFS₃⟩, _⟩, hver, hret, rfl⟩
      obtain ⟨rfl, hnrel⟩ : ok = true ∧ ¬ rel x _ := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq] using hret
      supp_cases hver [heapBcsVerifyROM, run_interpret_bind] with
        ⟨⟨chals, ⟨trMT₂, trFS₂⟩, b₂⟩, hch, hmt⟩
      obtain rfl : b₂ = false := Bool.eq_false_iff.mpr fun hb => Bool.false_ne_true
        (OracleComp.bad_of_mem_support_run (isFlagMonotone_withBadFlag step).absorb _ hb _ hmt)
      obtain rfl : bP = false := Bool.eq_false_iff.mpr fun hb => Bool.false_ne_true
        (OracleComp.bad_of_mem_support_run (isFlagMonotone_withBadFlag step).absorb _ hb _ hch)
      obtain ⟨hfree₂, hfs₂, -, -⟩ := heapGoodState_of_mem_support_flagged σ ([], [])
        (heapGoodState_of_mem_support_flagged σ ([], []) ⟨traceCollisionFree_nil,
          (fun _ h => by cases h), (fun _ h => h), (fun _ _ _ _ => rfl)⟩ hP) hch
      obtain ⟨hfree₃, hfs₃, -, hstab⟩ := heapGoodState_of_mem_support_flagged σ (trMT₂, trFS₂)
        ⟨hfree₂, hfs₂, fun _ h => h, fun _ _ _ _ => rfl⟩ hmt
      have hch' := mem_support_bcsMemoize_of_flagged hch
      supp_cases hch' [bcsMemoize, RandomOracle.run_interpret_memoizeSum_liftRight] with
        ⟨⟨chals', trFS₂'⟩, hfsRun, rfl, rfl, rfl⟩
      have hmt' := mem_support_bcsMemoize_of_flagged hmt
      supp_cases hmt' [bcsMemoize, RandomOracle.run_interpret_memoizeSum_liftLeft] with
        ⟨⟨_, trMT₃'⟩, hmtRun, rfl, rfl, rfl⟩
      have hchain := validFSChain_of_mem_support_bcsChallengesProg x prf.roots hfsRun
      have horac : heapBcsExtractOracles sizes decSym defaultSym trMT₃' d prf.roots =
          heapBcsExtractOracles sizes decSym defaultSym trP d prf.roots := funext fun j =>
        funext fun idx => by simp only [heapBcsExtractOracles, heapBcsExtractTable,
          hstab (prf.roots j) (mem_flatMap_take_of_validFSChain hchain j) (sizes j) idx.val]
      rw [heapBcsExtractWitness, ← horac] at hnrel
      exact (hnrel (hks.extract_of_doomed x _ _
        (doomed_of_validFSChain hks.step_doomed hfs₃ trivial (hks.init_doomed x) hchain)
        (iopVerify_of_mem_support_heapBcsVerifyOpeningsProg iop sizes hdec defaultSym σ x prf
          chals' hmtRun hfree₃))).elim
    · rfl
  · rw [← PMF.toOuterMeasure_map_apply, show ksFlagged.map Prod.snd = ((OracleComp.interpret
      (withBadFlag step) (heapBcsExecROM iop sizes encSym P)).run (([], []), false)).map (·.2.2) by
      simp only [ksFlagged, heapBcsExecROM, interp_norm, pmf_norm, PMF.map, Function.comp_def],
      PMF.toOuterMeasure_map_apply]
    exact toOuterMeasure_heapBcsFlagged_bad_le (fun x _ => hescape x) σ hMT
      (hFS.bind fun (x, prf) =>
        (isCostBounded_bcsFSCost_heapBcsVerifyROM iop sizes encSym x prf).bind fun _ => .pure _ 0)

/-- Separate prover/verifier Merkle-budget form of `heapBcs_rom_knowledgeSoundness_bound`. -/
theorem heapBcs_rom_knowledgeSoundness_bound_of_prover_verifier [BEq Stmt] [LawfulBEq Stmt]
    [BEq Chal] [LawfulBEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ)
    {rel : Stmt → Wit → Prop} {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (heapBcsVerifyROM iop sizes encSym x prf) q_V) :
    heapBcsKnowledgeSoundnessGame iop sizes rel iopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) * ε_rbr +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  heapBcs_rom_knowledgeSoundness_bound sizes hks hescape hdec defaultSym σ hFS
    (hMT.bind_on_support fun (x, prf) hm => (hV x prf hm).bind fun _ => .pure _ 0)

end ROMBounds

/-! ### 4. Closed non-vacuous odd-`n` concrete witness (`n = 5`, mixed depths `2` and `3`) -/

section OddWitness

private def heapWitness5IOP : PublicCoinIOP 1 3 Bool (Fin 5 → Bool) Bool (Fin 5) where
  proveRound _ _ w _ idx := if h : idx.val < 5 then w ⟨idx.val, h⟩ else false
  queries _ c := [(0, ⟨(c 0).val, by have := (c 0).isLt; omega⟩)]
  decide x c ans := (x || c 0 == 0) && (ans == [true])

private def heapWitness5Rel (x : Bool) (w : Fin 5 → Bool) : Prop :=
  x = true ∧ ∀ i : Fin 5, w i = true

private def heapWitness5Good (x : Bool) (_ : List (OracleTable 3 Bool × Fin 5))
    (π : OracleTable 3 Bool) (c : Fin 5) : Prop :=
  if x = true then (π ⟨c.val, by omega⟩ = true → ∀ i : Fin 5, π ⟨i.val, by omega⟩ = true)
  else c ≠ 0

private def heapWitness5Doomed (x : Bool) (pref : List (OracleTable 3 Bool × Fin 5)) : Prop :=
  ∀ p ∈ pref, heapWitness5Good x [] p.1 p.2

private theorem heapWitness5_escape (x : Bool) (pref : List (OracleTable 3 Bool × Fin 5))
    (π : OracleTable 3 Bool) (_ : heapWitness5Doomed x pref) :
    (PMF.uniformOfFintype (Fin 5)).toOuterMeasure {c | ¬ heapWitness5Good x pref π c} ≤ 4 / 5 := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 5, heapWitness5Good x pref π c₀ := by
    cases x with
    | false => exact ⟨1, by simp only [heapWitness5Good, Bool.false_eq_true, ↓reduceIte, ne_eq,
        one_ne_zero, not_false_eq_true]⟩
    | true =>
      by_cases hall : ∀ i : Fin 5, π ⟨i.val, by omega⟩ = true
      · exact ⟨0, fun _ => hall⟩
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
        exact ⟨i₀, fun h => (hi₀ h).elim⟩
  refine (PMF.toOuterMeasure_mono _ (t := (Finset.univ.erase c₀ : Finset (Fin 5))) fun c hc => by
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl
    exact hc.1 hc₀).trans ?_
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin, ← div_eq_mul_inv]
  simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, Nat.reduceSub, Nat.cast_ofNat,
    le_refl]

private theorem heapWitness5_rbr :
    IOPDeterministicRoundByRoundKnowledgeSoundness heapWitness5IOP heapWitness5Rel
      (fun _ o i => o 0 ⟨i.val, by omega⟩) heapWitness5Doomed heapWitness5Good where
  init_doomed _ _ h := by cases h
  step_doomed _ _ _ _ hd hg p hp :=
    (List.mem_append.mp hp).elim (hd p) (fun h => by rw [List.mem_singleton.mp h]; exact hg)
  extract_of_doomed x o cs hd hv := by
    have hg := hd (o 0, cs 0) (List.mem_ofFn.mpr ⟨0, rfl⟩)
    simp only [iopVerify, iopAnswers, heapWitness5IOP, List.map_cons, List.map_nil,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hv
    cases x with
    | false =>
      simp only [heapWitness5Good, Bool.false_eq_true, ↓reduceIte] at hg
      exact (hg (hv.1.resolve_left Bool.false_ne_true)).elim
    | true =>
      simp only [heapWitness5Good, ↓reduceIte] at hg
      exact ⟨rfl, hg hv.2⟩

/-- Zero-query false-statement prover on `n = 5` outputting an all-zero root and depth-2 opening at
leaf `0`, accepted whenever the random oracles sample `0 : Fin 5` and all-zero digests. -/
private def heapWitness5Prover : OracleComp (BCSROMSpec Bool (Fin 5)) (Bool × BCSProof 1 Bool) :=
  let sib : List Bool := List.replicate 16 false
  pure (false, { roots := fun _ => sib, openings := [⟨true, [sib, sib]⟩] })

/-- Concrete execution trace showing `heapBcsVerifyROM` accepts `heapWitness5Prover`'s output with
positive probability (so `0 < LHS` holds for both soundness and knowledge soundness). -/
private theorem heapWitness5Verify_mem_support :
    let sib : List Bool := List.replicate 16 false
    let q₂ : List Bool := encProd encBits encBits (sib, sib)
    let trMT : List (List Bool × List Bool) := [(q₂, sib), ([true], sib)]
    let prf : BCSProof 1 Bool := { roots := fun _ => sib, openings := [⟨true, [sib, sib]⟩] }
    (true, (trMT, [((false, [sib], []), (0 : Fin 5))])) ∈
      ((OracleComp.interpret (bcsMemoize 16)
        (heapBcsVerifyROM heapWitness5IOP (fun _ => 5) (fun b => [b]) false prf)).run
        ([], [])).support := by
  intro sib q₂ trMT prf
  have hunif {α : Type} [Fintype α] [Nonempty α] (a : α) : a ∈ (PMF.uniformOfFintype α).support :=
    by simp only [PMF.mem_support_iff, PMF.uniformOfFintype_apply, ne_eq, ENNReal.inv_eq_zero,
      ENNReal.natCast_ne_top, not_false_eq_true]
  have hsib : sib ∈ (BitString.uniformList 16).support := by
    rw [BitString.uniformList, PMF.mem_support_map_iff]
    exact ⟨fun _ => false, hunif _, by decide⟩
  have hnone {q : List Bool} {tr : List (List Bool × List Bool)} (h : tr.lookup q = none) :
      (sib, (q, sib) :: tr) ∈ (memoize (fun _ => BitString.uniformList 16) q tr).support := by
    rw [memoize_of_none _ _ _ h]
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨sib, hsib, rfl⟩
  simp only [heapBcsVerifyROM, bcsMemoize, interp_norm,
    RandomOracle.run_interpret_memoizeSum_liftRight, pmf_norm, PMF.mem_support_bind_iff]
  refine ⟨(fun _ => 0, [((false, [sib], []), 0)]), ?_, ?_⟩
  · simp only [bcsChallengesProg_succ, bcsChallengesProg_zero, interp_norm, pmf_norm,
      List.ofFn_zero, List.ofFn_succ, Fin.snoc_zero, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    dsimp only [StateT.run]
    refine ⟨(0, [((false, [sib], []), 0)]), ?_,
      Prod.ext (funext fun i => Fin.eq_zero i ▸ rfl) rfl⟩
    rw [memoize_nil]
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨0, hunif 0, rfl⟩
  · simp only [RandomOracle.run_interpret_memoizeSum_liftLeft, heapBcsVerifyOpeningsProg, prf,
      heapWitness5IOP, heapMerkleVerifyProg, merkleVerifyProg, merkleRootOfPathProg,
      merkleInputsProg, merkleInputsStepProg, List.zip_cons_cons, List.zip_nil_right,
      List.mapM_cons, List.mapM_nil, List.foldlM, Fin.val_zero,
      show heapDepth 5 0 = 2 from by decide, show heapPos 5 0 = 1 from by decide, interp_norm,
      pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, List.length_cons,
      List.length_nil, List.headD_cons, show (0 < 5 ∧ 0 + 1 + 1 = 2) by decide,
      show (0 + 1 + 1 = 2 ∧ 1 < 2 ^ 2) by decide, and_self, ↓reduceIte]
    dsimp only [StateT.run]
    exact ⟨(sib, [([true], sib)]), hnone rfl, (sib, trMT), hnone (q := q₂) (by decide),
      (sib, trMT), by rw [memoize_of_some _ _ _ sib (by decide),
        Probability.PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff], Prod.ext (by decide) rfl⟩

/-- Closed, non-vacuous odd-`n = 5` witness (not a power of two, mixed leaf depths `2` and `3`):
both `heapBcs_rom_soundness_bound` and `heapBcs_rom_knowledgeSoundness_bound` hold at `σ = 16`
with strict `0 < LHS ≤ rhs < 1` for `heapWitness5Prover`. -/
private example :
    let sizes : Fin 1 → ℕ := fun _ => 5
    let enc : Bool → List Bool := fun b => [b]
    let dec : List Bool → Bool := fun l => l.headD false
    let ext : Bool → (Fin 1 → OracleTable 3 Bool) → (Fin 5 → Bool) :=
      fun _ o i => o 0 ⟨i.val, by omega⟩
    let rhs : ℝ≥0∞ := ((0 + 1 : ℕ) : ℝ≥0∞) * (4 / 5) +
      ((0 + 4 : ℕ) : ℝ≥0∞) * (((3 * (0 + 4) + 1 * (0 + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ 16))
    (¬ ∃ m : ℕ, 5 = 2 ^ m) ∧ heapDepth 5 0 = 2 ∧ heapDepth 5 3 = 3 ∧
    0 < heapBcsSoundnessGame heapWitness5IOP sizes enc {x | ∃ w, heapWitness5Rel x w}
      heapWitness5Prover 16 true ∧
    heapBcsSoundnessGame heapWitness5IOP sizes enc {x | ∃ w, heapWitness5Rel x w}
      heapWitness5Prover 16 true ≤ rhs ∧
    0 < heapBcsKnowledgeSoundnessGame heapWitness5IOP sizes heapWitness5Rel ext enc dec false
      heapWitness5Prover 16 true ∧
    heapBcsKnowledgeSoundnessGame heapWitness5IOP sizes heapWitness5Rel ext enc dec false
      heapWitness5Prover 16 true ≤ rhs ∧
    rhs < 1 := by
  have hV : ∀ x prf, (x, prf) ∈ heapWitness5Prover.support → IsCostBounded bcsMTCost
      (heapBcsVerifyROM heapWitness5IOP (fun _ => 5) (fun b => [b]) x prf) 4 := fun x prf _ => by
    simpa only [show Nat.clog 2 5 = 3 by decide, Nat.one_mul] using
      isCostBounded_bcsMTCost_heapBcsVerifyROM_of_queries_le heapWitness5IOP (fun _ => 5)
        (fun b => [b]) x prf (K := 1) (nMax := 5) (fun _ => le_rfl) (fun _ => le_rfl)
  have hnotpow : ¬ ∃ m : ℕ, 5 = 2 ^ m := fun ⟨m, hm⟩ => by
    match m with
    | 0 | 1 | 2 => norm_num at hm
    | m + 3 =>
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 3 m)
      omega
  refine ⟨hnotpow, by decide, by decide, ?_,
    heapBcs_rom_soundness_bound_of_prover_verifier (fun _ => 5)
      heapWitness5_rbr.toRoundByRoundSoundness (fun x _ pref π hd => heapWitness5_escape x pref π
        hd.2) (decSym := fun l => l.headD false) (fun _ => rfl) false 16 (.pure _ 0) (.pure _ 0) hV,
    ?_,
    heapBcs_rom_knowledgeSoundness_bound_of_prover_verifier (fun _ => 5) heapWitness5_rbr
      heapWitness5_escape (fun _ => rfl) false 16 (.pure _ 0) (.pure _ 0) hV, by
      ennreal_to_real
      norm_num⟩
  · rw [heapBcsSoundnessGame_eq_run_bcsMemoize, pos_iff_ne_zero, ← PMF.mem_support_iff]
    simp only [heapBcsSoundnessProg, heapWitness5Prover, interp_norm, pmf_norm,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨_, heapWitness5Verify_mem_support, by simp only [Set.mem_ofPred_eq, heapWitness5Rel,
      Bool.false_eq_true, false_and, exists_false, not_false_eq_true, decide_true, Bool.and_self]⟩
  · rw [pos_iff_ne_zero, ← PMF.mem_support_iff]
    simp only [heapBcsKnowledgeSoundnessGame, heapWitness5Prover, StateT.run'_eq, StateT.run_get,
      interp_norm, pmf_norm, PMF.monad_map_eq_map, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨_, heapWitness5Verify_mem_support, by simp only [heapWitness5Rel, Bool.false_eq_true,
      false_and, not_false_eq_true, decide_true, Bool.and_self]⟩

end OddWitness

end Cslib.Crypto.Protocols.BCS.HeapMerkle
