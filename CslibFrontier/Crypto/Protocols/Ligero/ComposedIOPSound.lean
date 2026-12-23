/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Ligero.ComposedIOP
public import CslibFrontier.Crypto.Protocols.Ligero.ColBound
public import CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness

/-!
# Composed `(μ + 3)`-Round Sumcheck + Ligero RBR Knowledge Soundness & BCS ROM Bound

Proves deterministic `IOPDeterministicRoundByRoundKnowledgeSoundness`
(`composedSumcheckLigeroIOP_rbr_knowledgeSoundness`), exact per-round challenge escape probability
(`composedSumcheckLigeroIOP_rbr_escape_le`:
`≤ max (dSc / |F|) (max ((n / |F|) ^ rRep) ((gMax / n) ^ t))`), and the adaptive straight-line
BCS ROM knowledge soundness bound (`composed_sumcheck_ligero_bcs_rom_bound`) for arbitrary
left-invertible symbol codecs and discharged verifier Merkle query cost
`q_V = (μ + 1 + t) * (d + 1)`.

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.scStepsOfTail`, `scChalsOfTail`: extract the Sumcheck round steps
  and challenge vector from a composed transcript tail.
* `Cslib.Crypto.Protocols.Ligero.scPrefixDoomed`, `composedRepSafe`, `composedColSafe`: phase-wise
  round-by-round soundness predicates for Sumcheck rounds `1..μ`, Ligero repetition batching
  (Round `μ + 1`), and Ligero column queries (Round `μ + 2`).
* `Cslib.Crypto.Protocols.Ligero.composedDoomed`, `composedGoodStep`: joint round-by-round
  soundness state and step predicates for `composedSumcheckLigeroIOP`.

## Main results

* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_rbr_knowledgeSoundness`: deterministic
  `IOPDeterministicRoundByRoundKnowledgeSoundness` with Round-0 extractor `composedIopExtract`.
* `Cslib.Crypto.Protocols.Ligero.composed_escape_sumcheck_le`, `composed_escape_ligeroRep_le`,
  `composed_escape_colQuery_le`: per-phase uniform challenge escape bounds.
* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_rbr_escape_le`: unified per-round
  escape bound `≤ max (dSc / |F|) (max ((n / |F|) ^ rRep) ((gMax / n) ^ t))`.
* `Cslib.Crypto.Protocols.Ligero.composed_sumcheck_ligero_bcs_rom_bound`: adaptive straight-line
  BCS ROM knowledge soundness bound with discharged `q_V = (μ + 1 + t) * (d + 1)`.

## References

* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic Methods for Interactive Proof
  Systems*][LundFortnowKarloffNisan1992], J. ACM, 1992 (locator not verified).
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016],
  TCC 2016 (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 26, Section 26.1 (Theorem 26.1.1 and Lemma 26.1.2,
  printed pp. 288-297 / PDF pp. 304-313) and Chapter 31, Sections 31.1-31.3 (Definitions 31.1.1,
  31.1.2, and 31.1.6, Theorem 31.2.1, and Theorem 31.3.1, printed pp. 382-394 / PDF pp. 398-410).
* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017 (locator not verified;
  step toward #643).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Finset Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.Probability.PMF
open scoped ENNReal

section ComposedRbr

/-- Extract the list of `(optional univariate polynomial, Sumcheck challenge)` pairs from a
composed transcript tail (Rounds `1..`). -/
@[expose] def scStepsOfTail {F : Type} {dSc m nLin nQuad n rRep t d : ℕ}
    (tail : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t)) :
    List (Option (Fin (dSc + 1) → F) × F) :=
  tail.map fun p => (scPolyOfSym (p.1 ⟨0, Nat.two_pow_pos d⟩), p.2.scChal)

/-- Extract the `μ`-tuple of Sumcheck challenges from the first `μ` entries of a transcript tail
(defaulting to `0` beyond the tail length). -/
@[expose] def scChalsOfTail {F : Type} [Zero F] {μ dSc m nLin nQuad n rRep t d : ℕ}
    (tail : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t)) : Fin μ → F :=
  fun i => (tail[i.val]?.map fun p => p.2.scChal).getD 0

/-- Sumcheck state invariant on a prefix of `j ≤ μ` Sumcheck rounds after Round `0`. -/
@[expose] noncomputable def scPrefixDoomed {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d) (e : ℕ)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (π₀ : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (scTail : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t)) : Prop :=
  let V := ligeroExtractFromTable α k hnd e (projLigeroTable π₀)
  let steps := scStepsOfTail scTail
  let res := scTraceFold x.claimedSum steps
  res.1 = false ∨
  composedRel x V ∨
  ¬ ((∀ row, V row ∈ reedSolomon α k) ∧ x.baseRel V) ∨
  res.2 ≠ Cslib.Interactive.Sumcheck.partialSum (x.scPoly V) (steps.map Prod.snd).get

/-- Round-`(μ + 1)` non-escaping predicate: either Sumcheck already failed, or at least one
repetition challenge avoids `ligeroRepBadSet` for the derived Ligero statement. -/
@[expose] noncomputable def composedRepSafe {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (π₀ : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (scTail : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t))
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad) : Prop :=
  let res := scTraceFold x.claimedSum (scStepsOfTail scTail)
  let xLig := x.derivedLigero (scChalsOfTail scTail) res.2
  res.1 = false ∨ ∃ r₀ : Fin rRep,
    cRep r₀ ∉ ligeroRepBadSet hα he hnd xLig (projLigeroTable π₀) r₀

/-- Round-`(μ + 2)` non-escaping predicate: either Sumcheck already failed, the response oracle is
malformed/invalid, the extracted witness satisfies the derived Ligero statement, or at least one
column query lands outside `passingColsOfResp`. -/
@[expose] noncomputable def composedColSafe {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d) (e : ℕ)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (π₀ : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (scTail : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t))
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad)
    (π : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (colQuery : Fin t → Fin n) : Prop :=
  let res := scTraceFold x.claimedSum (scStepsOfTail scTail)
  let xLig := x.derivedLigero (scChalsOfTail scTail) res.2
  res.1 = false ∨
    match π ⟨0, Nat.two_pow_pos d⟩ with
    | .respSym resp =>
        ¬ ligeroRespValid xLig cRep resp ∨
        ligeroFullRel xLig (ligeroExtractFromTable α k hnd e (projLigeroTable π₀)) ∨
        ∃ q : Fin t, colQuery q ∉
          passingColsOfResp hnd xLig (projLigeroTable π₀) cRep resp
    | _ => True

/-- Joint round-by-round doomed-prefix state predicate for `composedSumcheckLigeroIOP`. -/
@[expose] noncomputable def composedDoomed {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) :
    List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t) → Prop
  | [] => True
  | (π₀, _) :: tail =>
    if hle : tail.length ≤ μ then
      scPrefixDoomed hnd e x π₀ tail
    else if h1 : tail.length = μ + 1 then
      scPrefixDoomed hnd e x π₀ (tail.take μ) ∧
      composedRepSafe hα he hnd x π₀ (tail.take μ) (tail[μ]'(by omega)).2.ligRep
    else
      let cSync := (tail[μ]'(by omega)).2.ligRep
      let pResp := tail[μ + 1]'(by omega)
      scPrefixDoomed hnd e x π₀ (tail.take μ) ∧
      composedRepSafe hα he hnd x π₀ (tail.take μ) cSync ∧
      composedColSafe hnd e x π₀ (tail.take μ) cSync pResp.1 pResp.2.colQuery

/-- Joint round-by-round non-escaping step predicate for `composedSumcheckLigeroIOP`: appending
`(π, c)` preserves `composedDoomed`. -/
@[expose] noncomputable def composedGoodStep {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (pref : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t))
    (π : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (c : ComposedChal F m nLin nQuad n rRep t) : Prop :=
  composedDoomed hα he hnd x (pref ++ [(π, c)])

private lemma partialSum_congr_len {F : Type} [Field F] {μ k₁ k₂ : ℕ}
    (P : MvPolynomial (Fin μ) F) (ρ₁ : Fin k₁ → F) (ρ₂ : Fin k₂ → F)
    (hk : k₁ = k₂) (h : ∀ i : Fin k₁, ρ₁ i = ρ₂ ⟨i.val, hk ▸ i.isLt⟩) :
    Cslib.Interactive.Sumcheck.partialSum P ρ₁ = Cslib.Interactive.Sumcheck.partialSum P ρ₂ := by
  subst hk
  exact congrArg _ (funext h)

private lemma partialSum_get_append_singleton {F : Type} [Field F] {μ : ℕ}
    (P : MvPolynomial (Fin μ) F) (l : List F) (z : F) :
    Cslib.Interactive.Sumcheck.partialSum P (l ++ [z]).get =
      (Cslib.Interactive.Sumcheck.roundPoly P l.get).eval z := by
  rw [Cslib.Interactive.Sumcheck.eval_roundPoly_eq]
  refine partialSum_congr_len P _ (Fin.snoc l.get z) (by simp) fun i => ?_
  simp only [List.get_eq_getElem]
  by_cases hi : i.val < l.length
  · rw [List.getElem_append_left hi, show ⟨i.val, _⟩ = Fin.castSucc ⟨i.val, hi⟩ from rfl,
      Fin.snoc_castSucc]
    rfl
  · have hiEq : i.val = l.length := by
      have := i.isLt
      simp only [List.length_append, List.length_singleton] at this
      omega
    rw [List.getElem_append_right (Nat.le_of_eq hiEq.symm),
      show ⟨i.val, _⟩ = Fin.last l.length from Fin.ext hiEq, Fin.snoc_last]
    simp [hiEq]

private lemma toOuterMeasure_le_of_forall_not {α : Type*} [Fintype α] [Nonempty α]
    {P : α → Prop} (b : ℝ≥0∞) (h : ∀ a, ¬ P a) :
    (uniformOfFintype α).toOuterMeasure {a | P a} ≤ b := by
  rw [Set.eq_empty_of_forall_notMem h]
  simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, zero_le]

/-- Explicit decomposition of `iopAnswers` for `composedSumcheckLigeroIOP` into the `μ` Sumcheck
polynomial symbols, the Round-`(μ + 2)` response symbol, and the `t` Round-`0` column symbols. -/
theorem composedSumcheckLigeroIOP_answers {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (oracles : Fin (μ + 3) → OracleTable d (ComposedOracleSym F dSc m n rRep))
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) :
    iopAnswers (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
      x chals oracles =
      (List.ofFn fun i : Fin μ => oracles ⟨i.val + 1, by omega⟩ ⟨0, Nat.two_pow_pos d⟩) ++
      [oracles ⟨μ + 2, by omega⟩ ⟨0, Nat.two_pow_pos d⟩] ++
      (List.ofFn fun q : Fin t =>
        oracles ⟨0, by omega⟩ ⟨((chals ⟨μ + 2, by omega⟩).colQuery q).val,
          lt_of_lt_of_le ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt hnd⟩) := by
  simp only [iopAnswers, composedSumcheckLigeroIOP, List.map_append, List.map_ofFn,
    List.map_cons, List.map_nil, Function.comp_def]

/-- Round-0 commitment always establishes `composedDoomed` (a singleton prefix is doomed for every
Round-0 table and challenge). -/
theorem composedDoomed_singleton {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (π : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (c : ComposedChal F m nLin nQuad n rRep t) :
    composedDoomed hα he hnd x [(π, c)] := by
  simp only [composedDoomed, List.length_nil, Nat.zero_le, ↓reduceDIte, scPrefixDoomed,
    scStepsOfTail, List.map_nil, scTraceFold]
  set V := ligeroExtractFromTable α k hnd e (projLigeroTable π)
  by_cases hrel : composedRel x V
  · exact Or.inr (Or.inl hrel)
  · by_cases hbase : (∀ row, V row ∈ reedSolomon α k) ∧ x.baseRel V
    · exact Or.inr (Or.inr (Or.inr fun hsum => hrel ⟨hbase.1,
        (congrArg _ (Subsingleton.elim Fin.elim0 _)).trans hsum.symm, hbase.2⟩))
    · exact Or.inr (Or.inr (Or.inl hbase))

/-- Unpack `iopVerify (composedSumcheckLigeroIOP α hnd masks) x chals oracles = true` into the
Sumcheck trace check, the Round-`(μ + 2)` response validity, and the `t` Round-`0` column checks. -/
theorem composedSumcheckLigeroIOP_verify_eq_true {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (oracles : Fin (μ + 3) → OracleTable d (ComposedOracleSym F dSc m n rRep))
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t)
    (hacc : iopVerify (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
      x chals oracles = true) :
    let scSteps := scStepsOfTail (List.ofFn fun i : Fin μ =>
      (oracles ⟨i.val + 1, by omega⟩, chals ⟨i.val + 1, by omega⟩))
    let scRes := scTraceFold x.claimedSum scSteps
    let ρ : Fin μ → F := fun i => (chals ⟨i.val + 1, by omega⟩).scChal
    scRes.1 = true ∧ ∃ resp : LigeroRespSym F n rRep,
      oracles ⟨μ + 2, by omega⟩ ⟨0, Nat.two_pow_pos d⟩ = .respSym resp ∧
      ligeroRespValid (x.derivedLigero ρ scRes.2) (chals ⟨μ + 1, by omega⟩).ligRep resp ∧
      ∀ q : Fin t, ∃ col : LigeroColSym F m rRep,
        oracles ⟨0, by omega⟩ ⟨((chals ⟨μ + 2, by omega⟩).colQuery q).val,
          lt_of_lt_of_le ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt hnd⟩ = .colSym col ∧
        ligeroColCheck (x.derivedLigero ρ scRes.2)
          (chals ⟨μ + 1, by omega⟩).ligRep resp col ((chals ⟨μ + 2, by omega⟩).colQuery q) := by
  classical
  rw [iopVerify, composedSumcheckLigeroIOP_answers] at hacc
  set scAns := List.ofFn fun i : Fin μ => oracles ⟨i.val + 1, by omega⟩ ⟨0, Nat.two_pow_pos d⟩
  set colAns := List.ofFn fun q : Fin t =>
    oracles ⟨0, by omega⟩ ⟨((chals ⟨μ + 2, by omega⟩).colQuery q).val,
      lt_of_lt_of_le ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt hnd⟩
  set ans := scAns ++ [oracles ⟨μ + 2, by omega⟩ ⟨0, Nat.two_pow_pos d⟩] ++ colAns
  have hlen : ans.length = μ + 1 + t := by
    simp only [ans, List.length_append, List.length_ofFn, List.length_singleton, scAns, colAns]
  have hstepsEq : (List.ofFn fun i : Fin μ => (scPolyOfSym (ans[i.val]'(by omega)),
      (chals ⟨i.val + 1, by omega⟩).scChal)) = scStepsOfTail (List.ofFn fun i : Fin μ =>
        (oracles ⟨i.val + 1, by omega⟩, chals ⟨i.val + 1, by omega⟩)) := by
    refine List.ext_getElem (by simp only [scStepsOfTail, List.length_ofFn, List.length_map])
      fun i hi _ => ?_
    simp only [List.length_ofFn] at hi
    rw [List.getElem_ofFn, show ans[i]'(by omega) = scAns[i]'(by simp [scAns]; omega) by
      dsimp only [ans]
      rw [List.getElem_append_left (by simp [scAns]; omega),
        List.getElem_append_left (by simp [scAns]; omega)]]
    simp only [scAns, scStepsOfTail, List.getElem_map, List.getElem_ofFn]
  have hrespEq : ans[μ]'(by omega) = oracles ⟨μ + 2, by omega⟩ ⟨0, Nat.two_pow_pos d⟩ := by
    dsimp only [ans]
    rw [List.getElem_append_left (by simp [scAns]), List.getElem_append_right (by simp [scAns])]
    simp [scAns]
  dsimp only [composedSumcheckLigeroIOP] at hacc
  rw [dite_eq_left_of_eq_true (eq_true hlen), hstepsEq, hrespEq] at hacc
  cases hres : (scTraceFold x.claimedSum (scStepsOfTail (List.ofFn fun i : Fin μ =>
      (oracles ⟨i.val + 1, by omega⟩, chals ⟨i.val + 1, by omega⟩)))).1
  · rw [hres] at hacc; simp at hacc
  · rw [hres] at hacc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
    cases hsym : oracles ⟨μ + 2, by omega⟩ ⟨0, Nat.two_pow_pos d⟩ with
    | colSym _ | scPolySym _ | syncSym => rw [hsym] at hacc; simp at hacc
    | respSym resp =>
      rw [hsym] at hacc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
      refine ⟨hres, resp, rfl, hacc.1, fun q => ?_⟩
      have hcq := hacc.2 q
      have hcolEq : ans[μ + 1 + q.val]'(by omega) = colAns[q.val]'(by simp [colAns]) := by
        dsimp only [ans]
        rw [List.getElem_append_right (by simp [scAns])]
        simp only [List.length_append, List.length_ofFn, List.length_singleton,
          Nat.add_sub_cancel_left, scAns]
      rw [hcolEq] at hcq
      simp only [colAns, List.getElem_ofFn] at hcq
      cases hcol : oracles ⟨0, by omega⟩ ⟨((chals ⟨μ + 2, by omega⟩).colQuery q).val,
          lt_of_lt_of_le ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt hnd⟩ <;>
        simp only [hcol] at hcq
      exact ⟨_, rfl, hcq⟩

/-- **Deterministic `IOPDeterministicRoundByRoundKnowledgeSoundness`** for
`composedSumcheckLigeroIOP` with straight-line Round-0 extractor `composedIopExtract` (for
arbitrary honest blinding masks `masks`). -/
theorem composedSumcheckLigeroIOP_rbr_knowledgeSoundness
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep) :
    IOPDeterministicRoundByRoundKnowledgeSoundness
      (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin) (nQuad := nQuad)
        (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
      composedRel (composedIopExtract hnd e)
      (composedDoomed hα he hnd) (composedGoodStep hα he hnd) where
  init_doomed _ := trivial
  step_doomed _ _ _ _ _ hgood := hgood
  extract_of_doomed x oracles chals hdom hacc := by
    classical
    set tail := List.ofFn fun j : Fin (μ + 2) =>
      (oracles ⟨j.val + 1, by omega⟩, chals ⟨j.val + 1, by omega⟩)
    rw [show (List.ofFn fun j : Fin (μ + 3) => (oracles j, chals j)) =
      (oracles ⟨0, by omega⟩, chals ⟨0, by omega⟩) :: tail from by rw [List.ofFn_succ]; rfl] at hdom
    simp only [composedDoomed, show tail.length = μ + 2 from List.length_ofFn,
      show ¬ (μ + 2 ≤ μ) by omega, show ¬ (μ + 2 = μ + 1) by omega, ↓reduceDIte] at hdom
    rcases hdom with ⟨hScDom, _, hColDom⟩
    have htake : tail.take μ =
        List.ofFn fun i : Fin μ => (oracles ⟨i.val + 1, by omega⟩, chals ⟨i.val + 1, by omega⟩) :=
      List.ext_getElem (by simp only [List.length_take, tail, List.length_ofFn]; omega)
        fun i hi _ => by simp only [List.getElem_take, tail, List.getElem_ofFn]
    have hρEq : scChalsOfTail (List.ofFn fun i : Fin μ =>
          (oracles ⟨i.val + 1, by omega⟩, chals ⟨i.val + 1, by omega⟩)) =
        fun i : Fin μ => (chals ⟨i.val + 1, by omega⟩).scChal :=
      funext fun i => by
        dsimp only [scChalsOfTail]
        rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact i.isLt)]
        simp only [List.getElem_ofFn, Option.map_some, Option.getD_some]
    have htailμ : (tail[μ]'(by simp [tail])).2.ligRep = (chals ⟨μ + 1, by omega⟩).ligRep := by
      simp only [tail, List.getElem_ofFn]
    have htailμ1 : tail[μ + 1]'(by simp [tail]) =
        (oracles ⟨μ + 2, by omega⟩, chals ⟨μ + 2, by omega⟩) := by
      simp only [tail, List.getElem_ofFn]
    obtain ⟨hres, resp, hsym, hvalid, hcols⟩ :=
      composedSumcheckLigeroIOP_verify_eq_true α hnd masks x oracles chals hacc
    dsimp only [composedColSafe] at hColDom
    simp only [htake, hρEq, htailμ, htailμ1] at hColDom
    rw [hres, hsym] at hColDom
    rcases hColDom with hfalse | hnotValid | hligRel | ⟨q, hqNot⟩
    · exact absurd hfalse (by decide)
    · exact absurd hvalid hnotValid
    · have hbind := x.hBind _ _ _ hligRel
      dsimp only [scPrefixDoomed] at hScDom
      rw [htake, hres] at hScDom
      rcases hScDom with hfalse | hcomp | hnotBase | hneEval
      · exact absurd hfalse (by decide)
      · exact hcomp
      · exact absurd ⟨hligRel.1, hbind.1⟩ hnotBase
      · exact absurd (by
          rw [partialSum_congr_len (x.scPoly _) _
            (fun i : Fin μ => (chals ⟨i.val + 1, by omega⟩).scChal)
            (by simp only [scStepsOfTail, List.length_map, List.length_ofFn])
            (fun i => by
              rw [List.get_eq_getElem]
              simp only [scStepsOfTail, List.getElem_map, List.getElem_ofFn]),
            Cslib.Interactive.Sumcheck.partialSum_self, hbind.2]) hneEval
    · obtain ⟨col, hcol, hchk⟩ := hcols q
      refine False.elim (hqNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
      dsimp only [colOfTable, projLigeroTable]
      rw [hcol]
      exact hchk

private lemma scTraceFold_append_fst_false {F : Type} [Field F] [DecidableEq F] {dSc : ℕ}
    {init : F} {steps : List (Option (Fin (dSc + 1) → F) × F)}
    {step : Option (Fin (dSc + 1) → F) × F}
    (h : (scTraceFold init steps).1 = false) :
    (scTraceFold init (steps ++ [step])).1 = false := by
  rw [scTraceFold_append]
  cases hf : scTraceFold init steps with | mk b _ =>
    rw [hf] at h
    cases h
    rfl

private lemma scTraceFold_append_fst_false_of_none {F : Type} [Field F] [DecidableEq F] {dSc : ℕ}
    {init : F} (steps : List (Option (Fin (dSc + 1) → F) × F)) (ρ : F) :
    (scTraceFold init (steps ++ [(none, ρ)])).1 = false := by
  rw [scTraceFold_append]
  cases scTraceFold init steps with | mk b _ => cases b <;> rfl

private lemma scTraceFold_append_fst_false_of_sum_ne {F : Type} [Field F] [DecidableEq F] {dSc : ℕ}
    {init : F} (steps : List (Option (Fin (dSc + 1) → F) × F)) (g : Fin (dSc + 1) → F) (ρ : F)
    (hne : (Polynomial.ofFn (dSc + 1) g).eval 0 + (Polynomial.ofFn (dSc + 1) g).eval 1 ≠
      (scTraceFold init steps).2) :
    (scTraceFold init (steps ++ [(some g, ρ)])).1 = false := by
  rw [scTraceFold_append]
  cases hf : scTraceFold init steps with | mk b cur =>
    cases b
    · rfl
    · rw [hf] at hne
      dsimp only at hne ⊢
      simp only [hne, ↓reduceIte]

private lemma scTraceFold_append_snd_of_sum_eq {F : Type} [Field F] [DecidableEq F] {dSc : ℕ}
    {init : F} {steps : List (Option (Fin (dSc + 1) → F) × F)} (g : Fin (dSc + 1) → F) (ρ : F)
    (hres1 : (scTraceFold init steps).1 ≠ false)
    (heq : (Polynomial.ofFn (dSc + 1) g).eval 0 + (Polynomial.ofFn (dSc + 1) g).eval 1 =
      (scTraceFold init steps).2) :
    (scTraceFold init (steps ++ [(some g, ρ)])).2 = (Polynomial.ofFn (dSc + 1) g).eval ρ := by
  rw [scTraceFold_append]
  cases hf : scTraceFold init steps with | mk b cur =>
    rw [hf] at hres1 heq
    cases b
    · exact absurd rfl hres1
    · dsimp only at heq ⊢
      simp only [heq, ↓reduceIte]

/-- **Sumcheck phase escape bound (Rounds `1..μ`)**: if a prefix of `< μ` Sumcheck rounds satisfies
`scPrefixDoomed`, then the probability over a uniform `ComposedChal` that appending `(π, c)`
escapes `scPrefixDoomed` is at most `dSc / |F|`. -/
theorem composed_escape_sumcheck_le
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} [NeZero n] {α : Fin n → F}
    (hnd : n ≤ 2 ^ d) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (π₀ π : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (tail : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t))
    (hlt : tail.length < μ) (hdom : scPrefixDoomed hnd e x π₀ tail) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure
        {c | ¬ scPrefixDoomed hnd e x π₀ (tail ++ [(π, c)])} ≤
      (dSc : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  have hsteps_app : ∀ c, scStepsOfTail (tail ++ [(π, c)]) =
      scStepsOfTail tail ++ [(scPolyOfSym (π ⟨0, Nat.two_pow_pos d⟩), c.scChal)] := fun _ => by
    simp only [scStepsOfTail, List.map_append, List.map_singleton]
  by_cases hres1 : (scTraceFold x.claimedSum (scStepsOfTail tail)).1 = false
  · exact toOuterMeasure_le_of_forall_not _ fun _ hc => hc <| Or.inl <|
      (hsteps_app _).symm ▸ scTraceFold_append_fst_false hres1
  · rcases hdom with hfalse | hrel | hnotBase | hneSum
    · exact absurd hfalse hres1
    · exact toOuterMeasure_le_of_forall_not _ fun _ hc => hc (Or.inr (Or.inl hrel))
    · exact toOuterMeasure_le_of_forall_not _ fun _ hc => hc (Or.inr (Or.inr (Or.inl hnotBase)))
    · by_cases hVrs :
          ∀ row, ligeroExtractFromTable α k hnd e (projLigeroTable π₀) row ∈ reedSolomon α k
      · cases hg : scPolyOfSym (π ⟨0, Nat.two_pow_pos d⟩) with
        | none =>
          exact toOuterMeasure_le_of_forall_not _ fun _ hc => hc <| Or.inl <|
            (hsteps_app _).symm ▸ hg.symm ▸ scTraceFold_append_fst_false_of_none _ _
        | some g =>
          set p := Polynomial.ofFn (dSc + 1) g
          by_cases hsumEq : p.eval 0 + p.eval 1 = (scTraceFold x.claimedSum (scStepsOfTail tail)).2
          · set V := ligeroExtractFromTable α k hnd e (projLigeroTable π₀)
            set steps := scStepsOfTail tail
            set q := Cslib.Interactive.Sumcheck.roundPoly (x.scPoly V) (steps.map Prod.snd).get
            have hlenS : (steps.map Prod.snd).length = tail.length := by
              simp only [steps, scStepsOfTail, List.length_map]
            have hpDeg : p.natDegree ≤ dSc :=
              Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (Nat.succ_pos dSc) g)
            have hqDeg : q.natDegree ≤ dSc :=
              Cslib.Interactive.Sumcheck.natDegree_roundPoly_le dSc (x.scPoly V)
                (x.hScDeg V hVrs) (by omega) _
            have hpqNe : p ≠ q := fun heq => hneSum <| by
              rw [← hsumEq, heq]
              exact Cslib.Interactive.Sumcheck.roundPoly_eval_zero_add_one (x.scPoly V) (by omega) _
            have hsub : {c : ComposedChal F m nLin nQuad n rRep t |
                ¬ scPrefixDoomed hnd e x π₀ (tail ++ [(π, c)])} ⊆
                {c | c.scChal ∈ ({z : F | p.eval z = q.eval z} : Set F)} := fun c hc => by
              by_contra hne
              refine hc (Or.inr (Or.inr (Or.inr fun heq => hne ?_)))
              rw [hsteps_app, hg, scTraceFold_append_snd_of_sum_eq g c.scChal hres1 hsumEq,
                List.map_append, List.map_singleton, partialSum_get_append_singleton] at heq
              exact heq
            calc (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure _
                ≤ (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure
                    {c | c.scChal ∈ ({z : F | p.eval z = q.eval z} : Set F)} :=
                  MeasureTheory.OuterMeasure.mono _ hsub
              _ = (uniformOfFintype F).toOuterMeasure {z : F | p.eval z = q.eval z} :=
                  toOuterMeasure_composedChal_sc _
              _ ≤ (dSc : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
                  rw [toOuterMeasure_uniformOfFintype, div_eq_mul_inv]
                  have hcard : (Finset.univ.filter fun z : F =>
                      z ∈ ({z : F | p.eval z = q.eval z} : Set F)).card ≤ dSc := by
                    simpa only [Set.mem_ofPred_eq, id_eq] using
                      card_filter_eval_eq_eval_le (α := id) Function.injective_id hpDeg hqDeg hpqNe
                  gcongr
          · exact toOuterMeasure_le_of_forall_not _ fun c hc => hc <| Or.inl <|
              (hsteps_app _).symm ▸ hg.symm ▸
                scTraceFold_append_fst_false_of_sum_ne _ g c.scChal hsumEq
      · exact toOuterMeasure_le_of_forall_not _ fun _ hc =>
          hc (Or.inr (Or.inr (Or.inl fun h => hVrs h.1)))

/-- **Ligero repetition-batching escape bound (Round `μ + 1`)**: the probability over a uniform
`ComposedChal` that `composedRepSafe` fails is at most `(n / |F|) ^ rRep`. -/
theorem composed_escape_ligeroRep_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e)
    (hnd : n ≤ 2 ^ d) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (π₀ : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (scTail : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t)) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure
        {c | ¬ composedRepSafe hα he hnd x π₀ scTail c.ligRep} ≤
      ((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep := by
  set res := scTraceFold x.claimedSum (scStepsOfTail scTail)
  set xLig := x.derivedLigero (scChalsOfTail scTail) res.2
  have hsub : {c : ComposedChal F m nLin nQuad n rRep t |
        ¬ composedRepSafe hα he hnd x π₀ scTail c.ligRep} ⊆
      {c | c.ligRep ∈ ({cRep : Fin rRep → LigeroRepChal F m nLin nQuad |
        ∀ r, cRep r ∈ ligeroRepBadSet hα he hnd xLig (projLigeroTable π₀) r} : Set _)} := by
    intro c hc r
    by_contra hnot
    exact hc (Or.inr ⟨r, hnot⟩)
  calc (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure _
      ≤ (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure
          {c | c.ligRep ∈ ({cRep : Fin rRep → LigeroRepChal F m nLin nQuad |
            ∀ r, cRep r ∈ ligeroRepBadSet hα he hnd xLig (projLigeroTable π₀) r} : Set _)} :=
        MeasureTheory.OuterMeasure.mono _ hsub
    _ = (uniformOfFintype (Fin rRep → LigeroRepChal F m nLin nQuad)).toOuterMeasure
          {cRep | ∀ r, cRep r ∈ ligeroRepBadSet hα he hnd xLig (projLigeroTable π₀) r} :=
        toOuterMeasure_composedChal_rep _
    _ ≤ ((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep :=
        toOuterMeasure_forall_bad_le_pow (ligeroRepBadSet hα he hnd xLig (projLigeroTable π₀))
          (fun r => ligeroRepBadSet_prob_le hα hk he hSdeg hnd xLig (projLigeroTable π₀) r)

/-- **Ligero column-query escape bound (Round `μ + 2`)**: assuming `composedRepSafe` holds for the
Round-`(μ + 1)` batching challenge `cRep`, the probability over a uniform `ComposedChal` that
`composedColSafe` fails is at most `(gMax / n) ^ t`. -/
theorem composed_escape_colQuery_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e)
    (hnd : n ≤ 2 ^ d) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (π₀ π : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (scTail : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t))
    (cRep : Fin rRep → LigeroRepChal F m nLin nQuad)
    (hrep : composedRepSafe hα he hnd x π₀ scTail cRep) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure
        {c | ¬ composedColSafe hnd e x π₀ scTail cRep π c.colQuery} ≤
      ((((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
        (n : ℝ≥0∞)) ^ t) := by
  set res := scTraceFold x.claimedSum (scStepsOfTail scTail)
  set xLig := x.derivedLigero (scChalsOfTail scTail) res.2
  rcases hrep with hfalse | ⟨r₀, hr₀⟩
  · exact toOuterMeasure_le_of_forall_not _ fun _ hc => hc (Or.inl hfalse)
  · cases hsym : π ⟨0, Nat.two_pow_pos d⟩ with
    | colSym _ | scPolySym _ | syncSym =>
      exact toOuterMeasure_le_of_forall_not _ fun _ hc => hc <| by
        dsimp only [composedColSafe]; rw [hsym]; exact Or.inr trivial
    | respSym resp =>
      by_cases hvalid : ligeroRespValid xLig cRep resp
      · by_cases hrel : ligeroFullRel xLig (ligeroExtractFromTable α k hnd e (projLigeroTable π₀))
        · exact toOuterMeasure_le_of_forall_not _ fun _ hc => hc <| by
            dsimp only [composedColSafe]; rw [hsym]; exact Or.inr (Or.inr (Or.inl hrel))
        · set Pass := passingColsOfResp hnd xLig (projLigeroTable π₀) cRep resp
          have hPass_le := card_passingColsOfResp_le hα he hSdeg hnd xLig (projLigeroTable π₀)
            hrel cRep r₀ hr₀ resp hvalid
          have hq := toOuterMeasure_colQuery_withRep_le Pass hPass_le t
          rw [Fintype.card_fin] at hq
          have hsub : {c : ComposedChal F m nLin nQuad n rRep t |
              ¬ composedColSafe hnd e x π₀ scTail cRep π c.colQuery} ⊆
              {c | c.colQuery ∈ ({qv : Fin t → Fin n | ∀ q, qv q ∈ Pass} : Set _)} := by
            intro c hc q
            by_contra hqNot
            exact hc <| by
              dsimp only [composedColSafe]; rw [hsym]
              exact Or.inr (Or.inr (Or.inr ⟨q, hqNot⟩))
          calc (uniformOfFintype _).toOuterMeasure _
              ≤ (uniformOfFintype _).toOuterMeasure
                  {c | c.colQuery ∈ ({qv : Fin t → Fin n | ∀ q, qv q ∈ Pass} : Set _)} :=
                MeasureTheory.OuterMeasure.mono _ hsub
            _ = (uniformOfFintype _).toOuterMeasure {qv : Fin t → Fin n | ∀ q, qv q ∈ Pass} :=
                toOuterMeasure_composedChal_col _
            _ ≤ _ := hq
      · exact toOuterMeasure_le_of_forall_not _ fun _ hc => hc <| by
          dsimp only [composedColSafe]; rw [hsym]; exact Or.inr (Or.inl hvalid)

/-- **Per-round challenge escape bound for the composed `(μ + 3)`-round IOP**:
`≤ max (dSc / |F|) (max ((n / |F|) ^ rRep) ((gMax / n) ^ t))`. -/
theorem composedSumcheckLigeroIOP_rbr_escape_le {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e)
    (hnd : n ≤ 2 ^ d) (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (pref : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t))
    (π : OracleTable d (ComposedOracleSym F dSc m n rRep))
    (hdom : composedDoomed hα he hnd x pref) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure
        {c | ¬ composedGoodStep hα he hnd x pref π c} ≤
      max ((dSc : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
        (max (((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep)
          ((((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
            (n : ℝ≥0∞)) ^ t)) := by
  cases pref with
  | nil =>
    exact toOuterMeasure_le_of_forall_not _ fun c hc =>
      hc (composedDoomed_singleton hα he hnd x π c)
  | cons hd tail =>
    rcases hd with ⟨π₀, c₀⟩
    by_cases hlt : tail.length < μ
    · simp only [composedDoomed, show tail.length ≤ μ by omega, ↓reduceDIte] at hdom
      have hev : {c | ¬ composedGoodStep hα he hnd x ((π₀, c₀) :: tail) π c} =
          {c | ¬ scPrefixDoomed hnd e x π₀ (tail ++ [(π, c)])} := by
        ext c
        simp [composedGoodStep, composedDoomed, show tail.length + 1 ≤ μ by omega]
      rw [hev]
      exact (composed_escape_sumcheck_le hnd x π₀ π tail hlt hdom).trans (le_max_left _ _)
    · by_cases heq : tail.length = μ
      · dsimp only [composedDoomed] at hdom
        rw [dite_eq_left_of_eq_true (eq_true (by omega))] at hdom
        have hsub : {c | ¬ composedGoodStep hα he hnd x ((π₀, c₀) :: tail) π c} ⊆
            {c | ¬ composedRepSafe hα he hnd x π₀ tail c.ligRep} := fun c hc hrep => hc <| by
          dsimp only [composedGoodStep, List.cons_append, composedDoomed]
          rw [dite_eq_right_of_eq_false (eq_false (by simp; omega)),
            dite_eq_left_of_eq_true (eq_true (by simp; omega))]
          simp only [List.take_append_of_le_length (by omega : μ ≤ tail.length),
            List.take_of_length_le (by omega : tail.length ≤ μ),
            List.getElem_append_right (by omega : tail.length ≤ μ), heq, Nat.sub_self,
            List.getElem_singleton]
          exact ⟨hdom, hrep⟩
        exact ((MeasureTheory.OuterMeasure.mono _ hsub).trans
          (composed_escape_ligeroRep_le hα hk he hSdeg hnd x π₀ tail)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · by_cases heq1 : tail.length = μ + 1
        · dsimp only [composedDoomed] at hdom
          rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_left_of_eq_true (eq_true heq1)] at hdom
          have hsub : {c | ¬ composedGoodStep hα he hnd x ((π₀, c₀) :: tail) π c} ⊆
              {c | ¬ composedColSafe hnd e x π₀ (tail.take μ) (tail[μ]'(by omega)).2.ligRep
                π c.colQuery} := fun c hc hcol => hc <| by
            dsimp only [composedGoodStep, List.cons_append, composedDoomed]
            rw [dite_eq_right_of_eq_false (eq_false (by simp; omega)),
              dite_eq_right_of_eq_false (eq_false (by simp; omega))]
            simp only [List.take_append_of_le_length (by omega : μ ≤ tail.length),
              List.getElem_append_left (by omega : μ < tail.length),
              List.getElem_append_right (by omega : tail.length ≤ μ + 1), heq1, Nat.sub_self,
              List.getElem_singleton]
            exact ⟨hdom.1, hdom.2, hcol⟩
          exact ((MeasureTheory.OuterMeasure.mono _ hsub).trans
            (composed_escape_colQuery_le hα he hSdeg hnd x π₀ π (tail.take μ)
              (tail[μ]'(by omega)).2.ligRep hdom.2)).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        · refine toOuterMeasure_le_of_forall_not _ fun c hc => hc ?_
          dsimp only [composedDoomed] at hdom
          rw [dite_eq_right_of_eq_false (eq_false (by omega)),
            dite_eq_right_of_eq_false (eq_false heq1)] at hdom
          dsimp only [composedGoodStep, List.cons_append, composedDoomed]
          rw [dite_eq_right_of_eq_false (eq_false (by simp; omega)),
            dite_eq_right_of_eq_false (eq_false (by simp; omega))]
          simp only [List.take_append_of_le_length (by omega : μ ≤ tail.length),
            List.getElem_append_left (by omega : μ < tail.length),
            List.getElem_append_left (by omega : μ + 1 < tail.length)]
          exact hdom

/-- **Composed `(μ + 3)`-Round Sumcheck + Full Linear/Copy/Quadratic Ligero → BCS ROM Knowledge
Soundness**: for any left-invertible symbol codec `(encSym, decSym)` and any prover whose proof
openings have path length `≤ d`, discharges `bcsVerifyROM`'s Merkle query cost directly to
`q_V = (μ + 1 + t) * (d + 1)` without rewinding or proximity-gap conjectures. -/
theorem composed_sumcheck_ligero_bcs_rom_bound
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {μ dSc m nLin nQuad w n k d rRep t e : ℕ} [NeZero n] {α : Fin n → F}
    (hα : Function.Injective α) (hk : 1 ≤ k) (he : 2 * e + k ≤ n) (hSdeg : 2 * k - 1 ≤ n - e)
    (hnd : n ≤ 2 ^ d)
    [DecidableEq (ComposedStmt F μ dSc m nLin nQuad w n k α)]
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep)
    {encSym : ComposedOracleSym F dSc m n rRep → List Bool}
    {decSym : List Bool → ComposedOracleSym F dSc m n rRep}
    (hdec : Function.LeftInverse decSym encSym)
    (defaultSym : ComposedOracleSym F dSc m n rRep) (σ : ℕ)
    {P : Cslib.OracleComp
        (BCSROMSpec (ComposedStmt F μ dSc m nLin nQuad w n k α)
          (ComposedChal F m nLin nQuad n rRep t))
        (ComposedStmt F μ dSc m nLin nQuad w n k α ×
          BCSProof (μ + 3) (ComposedOracleSym F dSc m n rRep))}
    {t_MT t_FS : ℕ}
    (hMT : Cslib.OracleComp.IsCostBounded bcsMTCost P t_MT)
    (hFS : Cslib.OracleComp.IsCostBounded bcsFSCost P t_FS)
    (hPath : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ d) :
    let q_V : ℕ := (μ + 1 + t) * (d + 1)
    let ε_rbr : ℝ≥0∞ :=
      max ((dSc : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
        (max (((n : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ rRep)
          ((((max (max (n - e - 1) (e + k - 1)) (johnsonThreshold n k - 1) : ℕ) : ℝ≥0∞) /
            (n : ℝ≥0∞)) ^ t))
    bcsKnowledgeSoundnessGame
        (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin) (nQuad := nQuad)
          (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
        composedRel (composedIopExtract hnd e) encSym decSym defaultSym P σ true ≤
      ((t_FS + (μ + 3) : ℕ) : ℝ≥0∞) *
          (ε_rbr + ((t_FS + (μ + 3) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / Fintype.card (ComposedChal F m nLin nQuad n rRep t))) +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + (μ + 3) * (t_FS + (μ + 3)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMKnowledgeSoundness_bound_of_prover_verifier
    (composedSumcheckLigeroIOP_rbr_knowledgeSoundness hα he hnd masks)
    (composedSumcheckLigeroIOP_rbr_escape_le hα hk he hSdeg hnd)
    hdec defaultSym σ hMT hFS
    (fun x prf hmem => composedSumcheckLigeroIOP_verify_cost α hnd masks encSym x prf
      (hPath x prf hmem))

private lemma witness_rbr_bound_le {F : Type} [Fintype F] (hF : 9 ≤ Fintype.card F) :
    max ((1 : ℝ≥0∞) / Fintype.card F)
      (max (((2 : ℝ≥0∞) / Fintype.card F) ^ 2)
        ((((max (max (2 - 0 - 1) (0 + 1 - 1)) (johnsonThreshold 2 1 - 1) : ℕ) : ℝ≥0∞) / 2) ^ 3))
      ≤ 1 / 8 := by
  have hj : johnsonThreshold 2 1 = 2 := by
    have h1 : johnsonThreshold 2 1 ≤ 2 := johnsonThreshold_le_iff.mpr (by decide)
    have h2 : ¬ johnsonThreshold 2 1 ≤ 1 := johnsonThreshold_le_iff.not.mpr (by decide)
    omega
  have hF0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hj]
  refine max_le (by gcongr; exact_mod_cast (by omega : 8 ≤ Fintype.card F)) (max_le ?_ ?_)
  · rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv,
      show (2 : ℝ≥0∞) ^ 2 = 4 from by norm_num, ENNReal.div_le_iff_le_mul
        (Or.inl (pow_ne_zero 2 hF0)) (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))),
      one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    exact_mod_cast (show 4 * 8 ≤ Fintype.card F ^ 2 by nlinarith)
  · rw [show max (max (2 - 0 - 1) (0 + 1 - 1)) (2 - 1) = 1 by decide, Nat.cast_one,
      div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
    norm_num

-- Checked non-vacuity witness 1: over any finite field `F` with `|F| ≥ 9` (`μ = 1`, `dSc = 1`,
-- `n = 2`, `k = 1`, `d = 1`, `e = 0`, `rRep = 2`, `t = 3`), the per-round escape bound
-- `composedSumcheckLigeroIOP_rbr_escape_le` is at most `1 / 8 < 1`.
private example {F : Type} [Field F] [DecidableEq F] [Fintype F] (hF : 9 ≤ Fintype.card F)
    (x : ComposedStmt F 1 1 1 1 0 1 2 1 (![0, 1] : Fin 2 → F))
    (pref : List (OracleTable 1 (ComposedOracleSym F 1 1 2 2) × ComposedChal F 1 1 0 2 2 3))
    (π : OracleTable 1 (ComposedOracleSym F 1 1 2 2))
    (hdom : composedDoomed (α := (![0, 1] : Fin 2 → F)) (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢) (by decide : 2 * 0 + 1 ≤ 2)
      (by decide : 2 ≤ 2 ^ 1) x pref) :
    (uniformOfFintype (ComposedChal F 1 1 0 2 2 3)).toOuterMeasure
        {c | ¬ composedGoodStep (α := (![0, 1] : Fin 2 → F)) (fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢) (by decide : 2 * 0 + 1 ≤ 2)
          (by decide : 2 ≤ 2 ^ 1) x pref π c} ≤ 1 / 8 := by
  have hrb := composedSumcheckLigeroIOP_rbr_escape_le (n := 2) (α := (![0, 1] : Fin 2 → F))
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (by decide) (by decide : 2 * 0 + 1 ≤ 2) (by decide : 2 * 1 - 1 ≤ 2 - 0)
    (by decide : 2 ≤ 2 ^ 1) x pref π hdom
  exact hrb.trans (by simpa only [Nat.cast_one, Nat.cast_ofNat] using witness_rbr_bound_le hF)

-- Checked non-vacuity witness 2: direct instantiation of `composed_sumcheck_ligero_bcs_rom_bound`
-- over any finite field `F` with `|F| ≥ 9` (`μ = 1`, `n = 2`, `k = 1`, `d = 1`, `e = 0`,
-- `rRep = 2`, `t = 3`, `σ = 16`), with an explicit left-invertible codec and `0 < RHS_BCS < 1`.
private example {F : Type} [Field F] [DecidableEq F] [Fintype F] (hF : 9 ≤ Fintype.card F)
    [DecidableEq (ComposedStmt F 1 1 1 1 0 1 2 1 (![0, 1] : Fin 2 → F))] :
    let α : Fin 2 → F := ![0, 1]
    let hnd : 2 ≤ 2 ^ 1 := by decide
    let iop := composedSumcheckLigeroIOP (μ := 1) (dSc := 1) (m := 1) (nLin := 1) (nQuad := 0)
      (w := 1) (k := 1) (rRep := 2) (t := 3) α hnd
    ∃ (encSym : ComposedOracleSym F 1 1 2 2 → List Bool)
      (decSym : List Bool → ComposedOracleSym F 1 1 2 2)
      (P : Cslib.OracleComp
        (BCSROMSpec (ComposedStmt F 1 1 1 1 0 1 2 1 α) (ComposedChal F 1 1 0 2 2 3))
        (ComposedStmt F 1 1 1 1 0 1 2 1 α × BCSProof 4 (ComposedOracleSym F 1 1 2 2)))
      (rhs : ℝ≥0∞),
      Function.LeftInverse decSym encSym ∧
      bcsKnowledgeSoundnessGame iop composedRel (composedIopExtract hnd 0) encSym decSym .syncSym
        P 16 true ≤ rhs ∧ 0 < rhs ∧ rhs < 1 := by
  intro α hnd iop
  have hα : Function.Injective α := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
  let x0 : ComposedStmt F 1 1 1 1 0 1 2 1 α :=
    { scPoly := fun _ => 0, hScDeg := fun _ _ _ => by simp, claimedSum := 0,
      baseRel := fun _ => True,
      derivedLigero := fun _ claim =>
        { A := fun _ _ _ => 0, hA := fun _ _ => Submodule.zero_mem _, b := fun _ => claim,
          xRow := Fin.elim0, yRow := Fin.elim0, zRow := Fin.elim0,
          slotEval := fun _ => LinearMap.proj (0 : Fin 2) },
      hBind := fun _ _ _ h => ⟨trivial, by simpa [LigeroFullStmt.verTarget] using h.2.1 0⟩,
      hComplete := fun _ hVrs _ _ _ => ⟨hVrs, fun _ => by simp [LigeroFullStmt.verTarget],
        fun q => Fin.elim0 q⟩ }
  let eqv := Fintype.equivFin (ComposedOracleSym F 1 1 2 2)
  let encSym s := List.replicate (eqv s).val true
  let decSym (bs : List Bool) :=
    if h : bs.length < Fintype.card (ComposedOracleSym F 1 1 2 2) then eqv.symm ⟨bs.length, h⟩
    else .syncSym
  have hdec : Function.LeftInverse decSym encSym := fun s => by simp [encSym, decSym]
  let P0 : Cslib.OracleComp
      (BCSROMSpec (ComposedStmt F 1 1 1 1 0 1 2 1 α) (ComposedChal F 1 1 0 2 2 3))
      (ComposedStmt F 1 1 1 1 0 1 2 1 α × BCSProof 4 (ComposedOracleSym F 1 1 2 2)) :=
    pure (x0, { roots := fun _ => [], openings := [] })
  have hPath : ∀ x prf, (x, prf) ∈ P0.support → ∀ op ∈ prf.openings, op.path.length ≤ 1 := by
    intro _ prf hmem op hop
    have hprf : prf = { roots := fun _ => [], openings := [] } := congrArg Prod.snd hmem
    rw [hprf] at hop
    exact nomatch hop
  have hb := composed_sumcheck_ligero_bcs_rom_bound (e := 0) hα (by decide) (by decide) (by decide)
    hnd (zeroBlinding F 2 2) hdec .syncSym 16
    (Cslib.OracleComp.IsCostBounded.pure _ 0) (Cslib.OracleComp.IsCostBounded.pure _ 0) hPath
  have hchal : 64 ≤ Fintype.card (ComposedChal F 1 1 0 2 2 3) := by
    let inj : F × (Fin 3 → Fin 2) → ComposedChal F 1 1 0 2 2 3 :=
      fun p => ⟨p.1, fun _ => ⟨0, 0, Fin.elim0⟩, p.2⟩
    have hinj : Function.Injective inj := fun _ _ h =>
      Prod.ext (congrArg ComposedChal.scChal h) (congrArg ComposedChal.colQuery h)
    calc 64 ≤ Fintype.card F * 2 ^ 3 := by omega
      _ = Fintype.card (F × (Fin 3 → Fin 2)) := by simp
      _ ≤ Fintype.card (ComposedChal F 1 1 0 2 2 3) := Fintype.card_le_of_injective inj hinj
  refine ⟨encSym, decSym, P0, _, hdec, hb, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 10 * (46 * (1 / 2 ^ 16))) (le_add_left le_rfl)
  · have hε_le := witness_rbr_bound_le hF
    have hcinv : (1 : ℝ≥0∞) / Fintype.card (ComposedChal F 1 1 0 2 2 3) ≤ 1 / 64 := by
      gcongr
      exact_mod_cast hchal
    have hnum : (4 : ℝ≥0∞) * (1 / 8 + 4 * (1 / 64)) + 10 * (46 * (1 / 2 ^ 16)) < 1 := by
      have hnn : (4 : NNReal) * (1 / 8 + 4 * (1 / 64)) + 10 * (46 * (1 / 2 ^ 16)) < 1 := by
        norm_num
      simpa only [ENNReal.coe_add, ENNReal.coe_mul,
        ENNReal.coe_div (by norm_num : (8 : NNReal) ≠ 0),
        ENNReal.coe_div (by norm_num : (64 : NNReal) ≠ 0),
        ENNReal.coe_div (by norm_num : (2 : NNReal) ^ 16 ≠ 0),
        ENNReal.coe_ofNat, ENNReal.coe_one, ENNReal.coe_pow] using ENNReal.coe_lt_coe.mpr hnn
    refine lt_of_le_of_lt ?_ hnum
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_ofNat]
    gcongr <;> norm_num

end ComposedRbr

end Cslib.Crypto.Protocols.Ligero
