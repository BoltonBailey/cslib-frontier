/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.Base
public import CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Tactic.SuppCases

/-!
# Heap-BCS Protocol, Completeness, Query Costs, and Trace Extraction

Defines the BCS compilation of any `r`-round `PublicCoinIOP` with arbitrary per-round leaf counts
`sizes : Fin r → ℕ` (no `sizes j = 2 ^ d` requirement) using the unpadded flat `2 * n` binary-heap
Merkle tree from `CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.Base`. Provides pure and
two-channel ROM prover/verifier programs, completeness, exact and uniform verifier query costs, and
straight-line trace extraction with consistency theorems.

## Main definitions

* `HeapQueriesInRange`: query-range predicate for arbitrary per-round leaf counts
  `sizes : Fin r → ℕ`.
* `heapBcsProve`, `heapBcsVerify`: pure heap-BCS prover and verifier over `BCSProof r Sym`.
* `heapBcsProveROM`, `heapBcsVerifyOpeningsProg`, `heapBcsVerifyROM`, `heapBcsHonestROMGame`:
  two-channel ROM programs and honest experiment.
* `heapBcsQueryDepthSum`, `heapBcsMTCost`: exact depth sum and Merkle query cost.
* `heapBcsExtractTable`, `heapBcsExtractOracles`: straight-line trace extractors for arbitrary
  per-round heap sizes.

## Main results

* `heapBcsVerify_two_pow_eq`: exact reduction to `bcsVerify` at `sizes = 2 ^ d`.
* `heapBcsVerify_heapBcsProve_eq_true`, `heapBcsHonestROMGame_eq_pure_true`: pure and lazy-ROM
  perfect completeness.
* `heapBcsQueryDepthSum_le`, `heapBcsMTCost_le`, `isCostBounded_bcsFSCost_heapBcsVerifyROM`,
  `isQueryBounded_heapBcsVerifyOpeningsProg`, `isCostBounded_bcsMTCost_heapBcsVerifyROM_of_le`,
  `isCostBounded_bcsMTCost_heapBcsVerifyROM_of_queries_le`: verifier cost bounds.
* `heapBcsExtractTable_eq_of_heapMerkleVerify`,
  `iopVerify_of_mem_support_heapBcsVerifyOpeningsProg`,
  `exists_validFSChain_and_iopVerify_of_mem_support_heapBcsVerifyROM`: straight-line trace
  extraction consistency.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  v1.2 (2026-03-25), Chapter 25 (Section 25.1 Construction 25.1.1, printed pp. 274-275 / PDF
  pp. 290-291; Section 25.2 Theorem 25.2.1, printed p. 278 / PDF p. 294) and Chapter 29,
  Section 29.1 (Any message length, Definitions 29.1.1-29.1.4, printed pp. 322-326 / PDF
  pp. 338-342).
-/

public section

namespace Cslib.Crypto.Protocols.BCS.HeapMerkle

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability Cslib.OracleComp
open Turing.MultiTapeTM

/-! ### 1. Pure protocol and completeness -/

/-- Every query `(j, idx)` issued by `iop` satisfies `idx.val < sizes j`. -/
@[expose] def HeapQueriesInRange {r d : ℕ} {Stmt Wit Sym Chal : Type}
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ) : Prop :=
  ∀ x chals j idx, (j, idx) ∈ iop.queries x chals → idx.val < sizes j

section PureProtocol

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Accumulated round state of the honest heap-BCS prover after `m` rounds. -/
private structure HeapProveState (d m : ℕ) (Sym Chal : Type) where
  tables : Fin m → OracleTable d Sym
  roots : Fin m → List Bool
  chals : Fin m → Chal

/-- Encode an `OracleTable d Sym` as a leaf function `ℕ → List Bool` for `heapMerkleRoot`. -/
private def heapOracleLeaves (encSym : Sym → List Bool) (π : OracleTable d Sym) (i : ℕ) :
    List Bool := if hi : i < 2 ^ d then encSym (π ⟨i, hi⟩) else []

/-- Evaluating `heapOracleLeaves` at any `idx : Fin (2 ^ d)` returns `encSym (π idx)`. -/
private theorem heapOracleLeaves_val (encSym : Sym → List Bool) (π : OracleTable d Sym)
    (idx : Fin (2 ^ d)) : heapOracleLeaves encSym π idx.val = encSym (π idx) := by
  simp only [heapOracleLeaves, idx.isLt, ↓reduceDIte, Fin.eta]

/-- Pure `m`-round commit-and-challenge loop for `heapBcsProve`. -/
private def heapBcsProveRounds (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (H : List Bool → List Bool → List Bool) (key : List Bool) (encSym : Sym → List Bool)
    (hFS : Stmt → List (List Bool) → Chal) (x : Stmt) (w : Wit) : (m : ℕ) → m ≤ r →
      HeapProveState d m Sym Chal
  | 0, _ => ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  | m + 1, hm =>
    let st := heapBcsProveRounds iop sizes H key encSym hFS x w m (Nat.le_of_succ_le hm)
    let π := iop.proveRound ⟨m, hm⟩ x w st.chals
    let rt := heapMerkleRoot H key (sizes ⟨m, hm⟩) (heapOracleLeaves encSym π)
    let roots' : Fin (m + 1) → List Bool := Fin.snoc st.roots rt
    ⟨Fin.snoc st.tables π, roots', Fin.snoc st.chals (hFS x (List.ofFn roots'))⟩

/-- Pure honest BCS prover over unpadded `2 * n` binary-heap Merkle trees. -/
def heapBcsProve (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (H : List Bool → List Bool → List Bool) (key : List Bool) (encSym : Sym → List Bool)
    (hFS : Stmt → List (List Bool) → Chal) (x : Stmt) (w : Wit) : BCSProof r Sym :=
  let st := heapBcsProveRounds iop sizes H key encSym hFS x w r le_rfl
  { roots := st.roots
    openings := (iop.queries x st.chals).map fun (j, idx) =>
      ⟨st.tables j idx,
        heapMerkleProve H key (sizes j) (heapOracleLeaves encSym (st.tables j)) idx.val⟩ }

/-- Pure BCS verifier over unpadded `2 * n` binary-heap Merkle trees with round sizes `sizes`. -/
@[expose] def heapBcsVerify (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (H : List Bool → List Bool → List Bool) (key : List Bool) (encSym : Sym → List Bool)
    (hFS : Stmt → List (List Bool) → Chal) (x : Stmt) (prf : BCSProof r Sym) : Bool :=
  let chals := bcsChallenge hFS x prf.roots
  let qs := iop.queries x chals
  prf.openings.length == qs.length &&
    (qs.zip prf.openings).all (fun ((j, idx), o) =>
      heapMerkleVerify H key (sizes j) (prf.roots j) idx.val (encSym o.leaf) o.path) &&
    iop.decide x chals (prf.openings.map MerkleOpening.leaf)

/-- At uniform power-of-two sizes `fun _ => 2 ^ d`, `heapBcsVerify` equals `bcsVerify`. -/
theorem heapBcsVerify_two_pow_eq (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (H : List Bool → List Bool → List Bool) (key : List Bool) (encSym : Sym → List Bool)
    (hFS : Stmt → List (List Bool) → Chal) (x : Stmt) (prf : BCSProof r Sym) :
    heapBcsVerify iop (fun _ => 2 ^ d) H key encSym hFS x prf =
      bcsVerify iop H key encSym hFS x prf := by
  simp only [heapBcsVerify, bcsVerify, heapMerkleVerify_two_pow_eq, MerkleOpening.verify]

/-- Invariant of `heapBcsProveRounds`: tables, roots, and challenges match honest IOP/FS rules. -/
private theorem heapBcsProveRounds_spec (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (H : List Bool → List Bool → List Bool) (key : List Bool)
    (encSym : Sym → List Bool) (hFS : Stmt → List (List Bool) → Chal) (x : Stmt) (w : Wit) :
    ∀ (m : ℕ) (hm : m ≤ r),
      let st := heapBcsProveRounds iop sizes H key encSym hFS x w m hm
      (∀ i : Fin m, st.roots i = heapMerkleRoot H key (sizes ⟨i.val, i.isLt.trans_le hm⟩)
        (heapOracleLeaves encSym (st.tables i))) ∧
      (∀ i : Fin m, st.chals i = hFS x (rootPrefix st.roots i)) ∧
      (∀ i : Fin m, st.tables i = iop.proveRound ⟨i.val, i.isLt.trans_le hm⟩ x w
        (prefixChallenges st.chals i))
  | 0, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, hm => by
    obtain ⟨hrt, hch, htab⟩ :=
      heapBcsProveRounds_spec iop sizes H key encSym hFS x w m (Nat.le_of_succ_le hm)
    simp only [heapBcsProveRounds]
    refine ⟨Fin.lastCases (by simp only [Fin.snoc_last, Fin.val_last])
        (fun i => by simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hrt i),
      Fin.lastCases ?_ (fun i => ?_), Fin.lastCases ?_ (fun i => ?_)⟩
    · simp only [Fin.snoc_last, rootPrefix_eq_take_ofFn, Fin.val_last]
      rw [List.take_of_length_le (by rw [List.length_ofFn])]
    · simp only [Fin.snoc_castSucc, hch i, rootPrefix_eq_take_ofFn, Fin.val_castSucc,
        List.ofFn_succ_last, Fin.snoc_last]
      rw [List.take_append_of_le_length (by rw [List.length_ofFn]; exact i.isLt)]
    · simp only [Fin.snoc_last, Fin.val_last]
      exact congrArg (iop.proveRound ⟨m, hm⟩ x w)
        (funext fun j => (Fin.snoc_castSucc (α := fun _ => Chal) _ _ j).symm)
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc, htab i]
      exact congrArg (iop.proveRound _ x w)
        (funext fun j =>
          (Fin.snoc_castSucc (α := fun _ => Chal) _ _ ⟨j.val, j.isLt.trans i.isLt⟩).symm)

/-- **Pure completeness of `heapBcsVerify`**: accepts `heapBcsProve` for any `sizes` with
`HeapQueriesInRange iop sizes` whenever `H key` has fixed digest length `ℓ`. -/
theorem heapBcsVerify_heapBcsProve_eq_true {iop : PublicCoinIOP r d Stmt Wit Sym Chal}
    {sizes : Fin r → ℕ} {rel : Stmt → Wit → Prop} (hcomp : IOPCompleteness iop rel)
    (hrng : HeapQueriesInRange iop sizes) (H : List Bool → List Bool → List Bool) (key : List Bool)
    {ℓ : ℕ} (hlen : ∀ y, (H key y).length = ℓ) (encSym : Sym → List Bool)
    (hFS : Stmt → List (List Bool) → Chal) {x : Stmt} {w : Wit} (hrel : rel x w) :
    heapBcsVerify iop sizes H key encSym hFS x
      (heapBcsProve iop sizes H key encSym hFS x w) = true := by
  obtain ⟨hrt, hch, htab⟩ := heapBcsProveRounds_spec iop sizes H key encSym hFS x w r le_rfl
  unfold heapBcsProve heapBcsVerify
  set st := heapBcsProveRounds iop sizes H key encSym hFS x w r le_rfl
  have hchEq : bcsChallenge hFS x st.roots = st.chals := funext fun j => (hch j).symm
  simp only [hchEq, Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true, true_and]
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp he
    have htq : t < (iop.queries x st.chals).length := by
      simpa only [List.length_zip, List.length_map, Nat.min_self] using ht
    simp only [List.getElem_zip, List.getElem_map]
    rcases hq : (iop.queries x st.chals)[t] with ⟨j, idx⟩
    have hmem : (j, idx) ∈ iop.queries x st.chals := hq ▸ List.getElem_mem htq
    rw [hrt j, ← heapOracleLeaves_val encSym (st.tables j) idx]
    exact heapMerkleVerify_heapMerkleProve hlen (sizes j) _ (hrng x st.chals j idx hmem)
  · rw [show ((iop.queries x st.chals).map (fun (j, idx) =>
        (⟨st.tables j idx, heapMerkleProve H key (sizes j)
          (heapOracleLeaves encSym (st.tables j)) idx.val⟩ : MerkleOpening Sym))).map
        MerkleOpening.leaf = iopAnswers iop x st.chals st.tables from by
        simp only [List.map_map, iopAnswers]
        rfl,
      show st.tables = iopProverOracles iop x w st.chals from funext htab]
    exact hcomp x w hrel st.chals

end PureProtocol

/-! ### 2. Two-channel ROM programs, completeness, and exact query-cost bounds -/

section ROMProtocol

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Two-channel ROM round loop for `heapBcsProveROM`. -/
private def heapBcsProveRoundsProg (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool) (x : Stmt) (w : Wit) : (m : ℕ) → m ≤ r →
      OracleComp (BCSROMSpec Stmt Chal) (HeapProveState d m Sym Chal)
  | 0, _ => return ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  | m + 1, hm => do
    let st ← heapBcsProveRoundsProg iop sizes encSym x w m (Nat.le_of_succ_le hm)
    let π := iop.proveRound ⟨m, hm⟩ x w st.chals
    let rt ← OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
      (heapMerkleRootProg (sizes ⟨m, hm⟩) (heapOracleLeaves encSym π))
    let roots' : Fin (m + 1) → List Bool := Fin.snoc st.roots rt
    let c ← OracleComp.liftRight (spec₁ := MerkleHashSpec)
      (OracleComp.query (spec := BCSFSSpec Stmt Chal) (x, List.ofFn roots', List.ofFn st.chals))
    return ⟨Fin.snoc st.tables π, roots', Fin.snoc st.chals c⟩

/-- Honest heap-BCS prover in the two-channel random-oracle model. -/
def heapBcsProveROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool) (x : Stmt) (w : Wit) :
    OracleComp (BCSROMSpec Stmt Chal) (BCSProof r Sym) := do
  let st ← heapBcsProveRoundsProg iop sizes encSym x w r le_rfl
  let openings ← OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
    ((iop.queries x st.chals).mapM fun (j, idx) => do
      let path ← heapMerkleProveProg (sizes j) (heapOracleLeaves encSym (st.tables j)) idx.val
      return ⟨st.tables j idx, path⟩)
  return { roots := st.roots, openings := openings }

/-- Verify all unpadded heap-Merkle openings and `iop.decide` for already-derived `chals`. -/
@[expose] def heapBcsVerifyOpeningsProg (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym)
    (chals : Fin r → Chal) : OracleComp MerkleHashSpec Bool := do
  let qs := iop.queries x chals
  let checks ← (qs.zip prf.openings).mapM fun ((j, idx), o) =>
    heapMerkleVerifyProg (sizes j) (prf.roots j) idx.val (encSym o.leaf) o.path
  return prf.openings.length == qs.length && checks.all id &&
    iop.decide x chals (prf.openings.map MerkleOpening.leaf)

/-- Heap-BCS verifier in the two-channel random-oracle model. -/
@[expose] def heapBcsVerifyROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) :
    OracleComp (BCSROMSpec Stmt Chal) Bool := do
  let chals ← OracleComp.liftRight (spec₁ := MerkleHashSpec) (bcsChallengesProg x prf.roots)
  OracleComp.liftLeft (spec₂ := BCSFSSpec Stmt Chal)
    (heapBcsVerifyOpeningsProg iop sizes encSym x prf chals)

/-- Pure simulation of `heapBcsProveRoundsProg` against `bcsOracle hTree f`. -/
private theorem evalPure_heapBcsProveRoundsProg (hTree : List Bool → List Bool)
    (f : BCSFSQuery Stmt Chal → Chal) (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (encSym : Sym → List Bool) (x : Stmt) (w : Wit) :
    ∀ (m : ℕ) (hm : m ≤ r),
      let pureOut := heapBcsProveRounds iop sizes (fun _ => hTree) [] encSym (chainedFS f) x w m hm
      evalPure (bcsOracle hTree f) (heapBcsProveRoundsProg iop sizes encSym x w m hm) = pureOut ∧
        List.ofFn pureOut.chals = chainedFSChallenges f x (List.ofFn pureOut.roots)
  | 0, _ => by
    simp only [heapBcsProveRoundsProg, heapBcsProveRounds, evalPure_pure, List.ofFn_zero,
      chainedFSChallenges_nil, and_self]
  | m + 1, hm => by
    obtain ⟨heq, hch⟩ := evalPure_heapBcsProveRoundsProg hTree f iop sizes encSym x w m
      (Nat.le_of_succ_le hm)
    simp only [heapBcsProveRoundsProg, heapBcsProveRounds, evalPure_bind, heq,
      evalPure_liftLeft, evalPure_heapMerkleRootProg, evalPure_liftRight, evalPure_query,
      evalPure_pure]
    set st := heapBcsProveRounds iop sizes (fun _ => hTree) [] encSym (chainedFS f) x w m
      (Nat.le_of_succ_le hm)
    set rt := heapMerkleRoot (fun _ => hTree) [] (sizes ⟨m, hm⟩)
      (heapOracleLeaves encSym (iop.proveRound ⟨m, hm⟩ x w st.chals))
    have hofFn : List.ofFn (Fin.snoc st.roots rt : Fin (m + 1) → List Bool) =
        List.ofFn st.roots ++ [rt] := by
      simp only [List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last]
    have hc : f (x, List.ofFn (Fin.snoc st.roots rt : Fin (m + 1) → List Bool),
        List.ofFn st.chals) =
        chainedFS f x (List.ofFn (Fin.snoc st.roots rt : Fin (m + 1) → List Bool)) := by
      rw [chainedFS, hofFn, List.dropLast_concat, hch]
    refine ⟨by rw [hc], ?_⟩
    simp only [List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, hch,
      chainedFSChallenges_concat]

/-- Pure simulation of `heapBcsProveROM` by `heapBcsProve`. -/
@[simp] theorem evalPure_heapBcsProveROM (hTree : List Bool → List Bool)
    (f : BCSFSQuery Stmt Chal → Chal) (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (encSym : Sym → List Bool) (x : Stmt) (w : Wit) :
    evalPure (bcsOracle hTree f) (heapBcsProveROM iop sizes encSym x w) =
      heapBcsProve iop sizes (fun _ => hTree) [] encSym (chainedFS f) x w := by
  have heq := (evalPure_heapBcsProveRoundsProg hTree f iop sizes encSym x w r le_rfl).1
  simp only [heapBcsProveROM, heapBcsProve, evalPure_bind, heq, evalPure_liftLeft,
    evalPure_mapM, evalPure_heapMerkleProveProg, evalPure_pure]

/-- Pure simulation of `heapBcsVerifyOpeningsProg`. -/
@[simp] theorem evalPure_heapBcsVerifyOpeningsProg (hTree : List Bool → List Bool)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ) (encSym : Sym → List Bool)
    (x : Stmt) (prf : BCSProof r Sym) (chals : Fin r → Chal) :
    evalPure hTree (heapBcsVerifyOpeningsProg iop sizes encSym x prf chals) =
      (prf.openings.length == (iop.queries x chals).length &&
        ((iop.queries x chals).zip prf.openings).all (fun ((j, idx), o) =>
          heapMerkleVerify (fun _ => hTree) [] (sizes j) (prf.roots j) idx.val
            (encSym o.leaf) o.path) &&
        iop.decide x chals (prf.openings.map MerkleOpening.leaf)) := by
  simp only [heapBcsVerifyOpeningsProg, evalPure_bind, evalPure_mapM, evalPure_pure, List.all_map]
  exact congrArg (fun b => _ && b && _) (List.all_congr rfl fun ⟨⟨_, _⟩, _⟩ => by
    simp only [Function.comp_apply, id_eq, evalPure_heapMerkleVerifyProg])

/-- Pure simulation of `heapBcsVerifyROM` by `heapBcsVerify`. -/
@[simp] theorem evalPure_heapBcsVerifyROM (hTree : List Bool → List Bool)
    (f : BCSFSQuery Stmt Chal → Chal) (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) :
    evalPure (bcsOracle hTree f) (heapBcsVerifyROM iop sizes encSym x prf) =
      heapBcsVerify iop sizes (fun _ => hTree) [] encSym (chainedFS f) x prf := by
  simp only [heapBcsVerifyROM, heapBcsVerify, evalPure_bind, evalPure_liftRight,
    evalPure_bcsChallengesProg, evalPure_liftLeft, evalPure_heapBcsVerifyOpeningsProg]

/-- Honest heap-BCS execution in the lazy two-channel random-oracle model. -/
@[expose] noncomputable def heapBcsHonestROMGame [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool) (x : Stmt) (w : Wit) (σ : ℕ) : PMF Bool :=
  (OracleComp.runWith (RandomOracle.answer (bcsOracleDist Stmt Chal σ)) (do
    let prf ← heapBcsProveROM iop sizes encSym x w
    heapBcsVerifyROM iop sizes encSym x prf) (fun _ => none)).map Prod.fst

/-- **Perfect lazy-ROM completeness** of the heap-BCS transform. -/
theorem heapBcsHonestROMGame_eq_pure_true [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {sizes : Fin r → ℕ}
    {rel : Stmt → Wit → Prop} (hcomp : IOPCompleteness iop rel)
    (hrng : HeapQueriesInRange iop sizes) (encSym : Sym → List Bool)
    {x : Stmt} {w : Wit} (hrel : rel x w) (σ : ℕ) :
    heapBcsHonestROMGame iop sizes encSym x w σ = PMF.pure true := by
  refine OracleComp.map_fst_runWith_answer_eq_pure (bcsOracleDist Stmt Chal σ) _ true fun h hh => ?_
  rw [show h = bcsOracle (fun m => h (.inl m)) (fun q => h (.inr q)) from
    funext fun | .inl _ => rfl | .inr _ => rfl]
  simp only [evalPure_bind, evalPure_heapBcsProveROM, evalPure_heapBcsVerifyROM]
  exact heapBcsVerify_heapBcsProve_eq_true hcomp hrng _ []
    (fun y => BitString.length_of_mem_support_uniformList (hh (.inl y))) encSym _ hrel

/-- Sum of internal-node authentication-path depths across query list `qs`. -/
@[expose] def heapBcsQueryDepthSum (sizes : Fin r → ℕ) (qs : List (Fin r × Fin (2 ^ d))) : ℕ :=
  (qs.map fun (j, idx) => heapDepth (sizes j) idx.val).sum

/-- Exact Merkle hash query budget for verifying query list `qs` (depth plus one leaf hash each). -/
@[expose] def heapBcsMTCost (sizes : Fin r → ℕ) (qs : List (Fin r × Fin (2 ^ d))) : ℕ :=
  (qs.map fun (j, idx) => heapDepth (sizes j) idx.val + 1).sum

/-- `heapBcsMTCost` equals the sum of query depths plus the number of leaf hashes `qs.length`. -/
theorem heapBcsMTCost_eq_depthSum_add_length (sizes : Fin r → ℕ)
    (qs : List (Fin r × Fin (2 ^ d))) :
    heapBcsMTCost sizes qs = heapBcsQueryDepthSum sizes qs + qs.length := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨j, idx⟩
    simp only [heapBcsMTCost, heapBcsQueryDepthSum, List.map_cons, List.sum_cons,
      List.length_cons] at ih ⊢
    omega

/-- Internal-node depth sum is at most `K * Nat.clog 2 nMax` for in-range queries. -/
theorem heapBcsQueryDepthSum_le {sizes : Fin r → ℕ} {qs : List (Fin r × Fin (2 ^ d))}
    {K nMax : ℕ} (hK : qs.length ≤ K) (hsz : ∀ j, sizes j ≤ nMax)
    (hrng : ∀ j idx, (j, idx) ∈ qs → idx.val < sizes j) :
    heapBcsQueryDepthSum sizes qs ≤ K * Nat.clog 2 nMax := by
  have hle : heapBcsQueryDepthSum sizes qs ≤ qs.length * Nat.clog 2 nMax := by
    clear hK
    induction qs with
    | nil => simp only [heapBcsQueryDepthSum, List.map_nil, List.sum_nil, List.length_nil,
        Nat.zero_mul, le_refl]
    | cons q rest ih =>
      rcases q with ⟨j, idx⟩
      have hd : heapDepth (sizes j) idx.val ≤ Nat.clog 2 nMax :=
        (heapDepth_le_clog (hrng j idx List.mem_cons_self)).trans (Nat.clog_mono_right 2 (hsz j))
      have htl := ih fun j' i' hm => hrng j' i' (List.mem_cons_of_mem _ hm)
      simp only [heapBcsQueryDepthSum, List.map_cons, List.sum_cons, List.length_cons,
        Nat.add_mul, Nat.one_mul] at htl ⊢
      omega
  exact hle.trans (Nat.mul_le_mul_right _ hK)

/-- Total Merkle verifier cost is at most `K * (Nat.clog 2 nMax + 1)` for in-range queries. -/
theorem heapBcsMTCost_le {sizes : Fin r → ℕ} {qs : List (Fin r × Fin (2 ^ d))}
    {K nMax : ℕ} (hK : qs.length ≤ K) (hsz : ∀ j, sizes j ≤ nMax)
    (hrng : ∀ j idx, (j, idx) ∈ qs → idx.val < sizes j) :
    heapBcsMTCost sizes qs ≤ K * (Nat.clog 2 nMax + 1) := by
  rw [heapBcsMTCost_eq_depthSum_add_length, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add (heapBcsQueryDepthSum_le hK hsz hrng) hK

/-- `heapBcsVerifyROM` makes at most `r` Fiat–Shamir queries. -/
theorem isCostBounded_bcsFSCost_heapBcsVerifyROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) :
    IsCostBounded bcsFSCost (heapBcsVerifyROM iop sizes encSym x prf) r :=
  ((isQueryBounded_bcsChallengesProg x prf.roots).liftRight fun _ => le_rfl).bind_zero_right
    fun chals => IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl)
      (heapBcsVerifyOpeningsProg iop sizes encSym x prf chals)

/-- Helper bounding `mapM` of `heapMerkleVerifyProg` by a per-query budget `b`. -/
private theorem isQueryBounded_zip_heapVerify (sizes : Fin r → ℕ) (encSym : Sym → List Bool)
    (roots : Fin r → List Bool) (b : Fin r × Fin (2 ^ d) → ℕ)
    (hb : ∀ j idx (o : MerkleOpening Sym), IsQueryBounded
      (heapMerkleVerifyProg (sizes j) (roots j) idx.val (encSym o.leaf) o.path) (b (j, idx))) :
    ∀ (qs : List (Fin r × Fin (2 ^ d))) (ops : List (MerkleOpening Sym)),
      IsQueryBounded ((qs.zip ops).mapM fun ((j, idx), o) =>
        heapMerkleVerifyProg (sizes j) (roots j) idx.val (encSym o.leaf) o.path)
        ((qs.map b).sum)
  | [], _ => .pure [] 0
  | _ :: _, [] => .pure [] _
  | (j, idx) :: qs, o :: ops => by
    simp only [List.zip_cons_cons, List.mapM_cons, List.map_cons, List.sum_cons]
    exact (hb j idx o).bind fun _ =>
      (isQueryBounded_zip_heapVerify sizes encSym roots b hb qs ops).bind_pure

/-- `heapBcsVerifyOpeningsProg` makes at most `heapBcsMTCost sizes (iop.queries x chals)` queries,
unconditionally on adversarial opening-path lengths. -/
theorem isQueryBounded_heapBcsVerifyOpeningsProg (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym)
    (chals : Fin r → Chal) :
    IsQueryBounded (heapBcsVerifyOpeningsProg iop sizes encSym x prf chals)
      (heapBcsMTCost sizes (iop.queries x chals)) := by
  unfold heapBcsVerifyOpeningsProg heapBcsMTCost
  exact (isQueryBounded_zip_heapVerify sizes encSym prf.roots
    (fun (j, idx) => heapDepth (sizes j) idx.val + 1)
    (fun j idx o => isQueryBounded_heapMerkleVerifyProg (sizes j) (prf.roots j) idx.val
      (encSym o.leaf) o.path)
    (iop.queries x chals) prf.openings).bind_pure

/-- `heapBcsVerifyROM` makes at most `B` Merkle queries whenever `heapBcsMTCost ≤ B`. -/
theorem isCostBounded_bcsMTCost_heapBcsVerifyROM_of_le (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (encSym : Sym → List Bool) (x : Stmt) (prf : BCSProof r Sym) {B : ℕ}
    (hB : ∀ chals, heapBcsMTCost sizes (iop.queries x chals) ≤ B) :
    IsCostBounded bcsMTCost (heapBcsVerifyROM iop sizes encSym x prf) B :=
  (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl)
    (bcsChallengesProg x prf.roots)).bind_zero_left fun chals =>
    IsCostBounded.liftLeft (cost₁ := fun _ => 1)
      (program := heapBcsVerifyOpeningsProg iop sizes encSym x prf chals)
      ((isQueryBounded_heapBcsVerifyOpeningsProg iop sizes encSym x prf chals).mono (hB chals))
      fun _ => le_rfl

/-- Unconditional uniform Merkle cost bound `K * (Nat.clog 2 nMax + 1)` for `heapBcsVerifyROM`. -/
theorem isCostBounded_bcsMTCost_heapBcsVerifyROM_of_queries_le
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ) (encSym : Sym → List Bool)
    (x : Stmt) (prf : BCSProof r Sym) {K nMax : ℕ}
    (hK : ∀ chals, (iop.queries x chals).length ≤ K) (hsz : ∀ j, sizes j ≤ nMax) :
    IsCostBounded bcsMTCost (heapBcsVerifyROM iop sizes encSym x prf)
      (K * (Nat.clog 2 nMax + 1)) := by
  refine (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl)
    (bcsChallengesProg x prf.roots)).bind_zero_left fun chals =>
    IsCostBounded.liftLeft (cost₁ := fun _ => 1)
      (program := heapBcsVerifyOpeningsProg iop sizes encSym x prf chals) ?_ (fun _ => le_rfl)
  refine ((isQueryBounded_zip_heapVerify sizes encSym prf.roots
    (fun _ => Nat.clog 2 nMax + 1)
    (fun j idx o => (isQueryBounded_heapMerkleVerifyProg_clog (sizes j) _ idx.val _ o.path).mono
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (hsz j)) 1))
    (iop.queries x chals) prf.openings).mono ?_).bind_pure
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hK chals)

end ROMProtocol

/-! ### 3. Straight-line trace extraction and consistency -/

section Extraction

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Straight-line extraction of a padded `OracleTable d Sym` from an unpadded `2 * n` heap root `rt`
in Merkle trace `trMT`, defaulting to `defaultSym` outside `[0, n)` or on unqueried leaves. -/
@[expose] def heapBcsExtractTable (decSym : List Bool → Sym) (defaultSym : Sym)
    (trMT : List (List Bool × List Bool)) (d n : ℕ) (rt : List Bool) : OracleTable d Sym :=
  fun idx => if idx.val < n then
    match heapExtractLeafFromTrace trMT n rt idx.val with
    | some bits => decSym bits
    | none => defaultSym
  else defaultSym

/-- Straight-line extraction of all `r` round oracle tables using per-round heap sizes `sizes`. -/
@[expose] def heapBcsExtractOracles (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (trMT : List (List Bool × List Bool)) (d : ℕ) (roots : Fin r → List Bool) :
    Fin r → OracleTable d Sym :=
  fun j => heapBcsExtractTable decSym defaultSym trMT d (sizes j) (roots j)

/-- On a collision-free trace, `heapBcsExtractTable` agrees with every accepted queried opening. -/
theorem heapBcsExtractTable_eq_of_heapMerkleVerify {H : List Bool → List Bool → List Bool}
    {key : List Bool} {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    {trMT : List (List Bool × List Bool)} {n : ℕ} {rt : List Bool} {idx : Fin (2 ^ d)}
    {val : Sym} {path : List (List Bool)} (hfree : TraceCollisionFree trMT)
    (hpath : PathQueriedInTrace H key trMT (heapPos n idx.val) (encSym val) path)
    (hver : heapMerkleVerify H key n rt idx.val (encSym val) path = true) :
    heapBcsExtractTable decSym defaultSym trMT d n rt idx = val := by
  have hlt : idx.val < n := (heapMerkleVerify_eq_true_iff.mp hver).1
  simp only [heapBcsExtractTable, hlt, ↓reduceIte,
    heapExtractLeafFromTrace_eq_some_of_heapMerkleVerify hfree hpath hver, hdec val]

/-- If all opened paths verify and are recorded in a collision-free trace `trMT`, then `iopVerify`
accepts `heapBcsExtractOracles`. -/
theorem iopVerify_heapBcsExtractOracles_of_openings {H : List Bool → List Bool → List Bool}
    {key : List Bool} {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {sizes : Fin r → ℕ}
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    {trMT : List (List Bool × List Bool)} {x : Stmt} {chals : Fin r → Chal}
    {prf : BCSProof r Sym} (hfree : TraceCollisionFree trMT)
    (hlen : prf.openings.length = (iop.queries x chals).length)
    (hall : ∀ j idx o, ((j, idx), o) ∈ (iop.queries x chals).zip prf.openings →
      heapMerkleVerify H key (sizes j) (prf.roots j) idx.val (encSym o.leaf) o.path = true ∧
      PathQueriedInTrace H key trMT (heapPos (sizes j) idx.val) (encSym o.leaf) o.path)
    (hdecOk : iop.decide x chals (prf.openings.map MerkleOpening.leaf) = true) :
    iopVerify iop x chals (heapBcsExtractOracles sizes decSym defaultSym trMT d prf.roots) =
      true := by
  unfold iopVerify
  have hans : iopAnswers iop x chals
      (heapBcsExtractOracles sizes decSym defaultSym trMT d prf.roots) =
      prf.openings.map MerkleOpening.leaf := by
    refine List.ext_getElem (by simp only [iopAnswers, List.length_map, hlen]) fun i hi _ => ?_
    simp only [iopAnswers, List.length_map] at hi
    simp only [iopAnswers, List.getElem_map, heapBcsExtractOracles]
    have hmem : ((iop.queries x chals)[i], prf.openings[i]'(hlen.symm ▸ hi)) ∈
        (iop.queries x chals).zip prf.openings := by
      have hz : i < ((iop.queries x chals).zip prf.openings).length := by
        rw [List.length_zip, hlen, Nat.min_self]
        exact hi
      have hm := List.getElem_mem hz
      rwa [List.getElem_zip] at hm
    rcases hq : (iop.queries x chals)[i] with ⟨j, idx⟩
    rw [hq] at hmem
    obtain ⟨hv, hp⟩ := hall j idx _ hmem
    exact heapBcsExtractTable_eq_of_heapMerkleVerify hdec defaultSym hfree hp hv
  rwa [hans]

/-- Accepting memoized run of `heapBcsVerifyOpeningsProg` on a collision-free trace implies
`iopVerify` accepts `heapBcsExtractOracles`. -/
theorem iopVerify_of_mem_support_heapBcsVerifyOpeningsProg
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    (x : Stmt) (prf : BCSProof r Sym) (chals : Fin r → Chal)
    {tr₁ tr₂ : List (List Bool × List Bool)}
    (hmem : (true, tr₂) ∈ ((OracleComp.interpret
      (memoize (fun _ : List Bool => BitString.uniformList σ))
      (heapBcsVerifyOpeningsProg iop sizes encSym x prf chals)).run tr₁).support)
    (hfree : TraceCollisionFree tr₂) :
    iopVerify iop x chals (heapBcsExtractOracles sizes decSym defaultSym tr₂ d prf.roots) =
      true := by
  let h : List Bool → List Bool := fun q => (tr₂.lookup q).getD []
  have hh : ∀ k v, tr₂.lookup k = some v → h k = v := fun k v hv => by
    simp only [h, hv, Option.getD_some]
  obtain ⟨-, -, heval, -⟩ := RandomOracle.mem_support_run_memoize_lookup _ _ hmem
  have hv := (heval h hh).symm
  rw [evalPure_heapBcsVerifyOpeningsProg] at hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hv
  rcases hv with ⟨⟨hlen, hverAll⟩, hdecOk⟩
  supp_cases hmem [heapBcsVerifyOpeningsProg, run_interpret_bind, run_interpret_pure] with
    ⟨⟨checks, tr₂'⟩, hchecks, hret, rfl⟩
  have hret' := hret.symm
  simp only [Bool.and_eq_true] at hret'
  rcases hret' with ⟨⟨-, hchkAll⟩, -⟩
  have hpaths := pathQueriedInTrace_of_mem_support_mapM_heapMerkleVerifyProg hchecks hchkAll
    (fun ((j, _), _) => sizes j) (fun ((j, _), _) => prf.roots j)
    (fun ((_, idx), _) => idx.val) (fun (_, o) => encSym o.leaf) (fun (_, o) => o.path)
    (fun ⟨⟨_, _⟩, _⟩ => rfl) hh
  exact iopVerify_heapBcsExtractOracles_of_openings (H := fun _ => h) (key := []) hdec defaultSym
    hfree hlen (fun j idx o he => ⟨hverAll _ he, hpaths _ he⟩) hdecOk

/-- Accepting memoized run of `heapBcsVerifyROM` on a collision-free trace yields a valid FS chain
and an accepting `iopVerify` evaluation on `heapBcsExtractOracles`. -/
theorem exists_validFSChain_and_iopVerify_of_mem_support_heapBcsVerifyROM
    [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    (x : Stmt) (prf : BCSProof r Sym)
    {trMT₁ trMT₃ : List (List Bool × List Bool)}
    {trFS₁ trFS₂ : List (BCSFSQuery Stmt Chal × Chal)}
    (hmem : (true, (trMT₃, trFS₂)) ∈ ((OracleComp.interpret (bcsMemoize σ)
      (heapBcsVerifyROM iop sizes encSym x prf)).run (trMT₁, trFS₁)).support)
    (hfree : TraceCollisionFree trMT₃) :
    ∃ chals : Fin r → Chal, ValidFSChain trFS₂ x (List.ofFn prf.roots) (List.ofFn chals) ∧
      iopVerify iop x chals
        (heapBcsExtractOracles sizes decSym defaultSym trMT₃ d prf.roots) = true := by
  supp_cases hmem [heapBcsVerifyROM, run_interpret_bind,
    RandomOracle.run_interpret_memoizeSum_liftRight] with
    ⟨_, ⟨⟨chals', trFS₂'⟩, hch, rfl⟩, hmt⟩
  supp_cases hmt [RandomOracle.run_interpret_memoizeSum_liftLeft] with
    ⟨⟨_, trMT₃'⟩, hmt', rfl, rfl, rfl⟩
  exact ⟨chals', validFSChain_of_mem_support_bcsChallengesProg x prf.roots hch,
    iopVerify_of_mem_support_heapBcsVerifyOpeningsProg iop sizes hdec defaultSym σ x prf chals'
      hmt' hfree⟩

end Extraction

end Cslib.Crypto.Protocols.BCS.HeapMerkle
