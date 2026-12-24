/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.EliminationPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import Batteries.Data.List.Scan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.LinearEquivalence
import CslibFrontier.Foundations.Combinatorics.Packing.PrefixSum
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Uniform Polynomial-Time LSSS and Threshold Formula Compilation

This module supplies uniform multi-tape Turing-machine bit-operation complexity certificates and
word-level implementations over prime fields `ZMod q` (and general `FieldOps.IsPolyTime` carriers)
as intermediate steps toward [BonehShoup2023], Section 22.5, Definition 22.20 (p. 976), and
Section 22.5.2 (Construction 22.2, Theorems 22.13 and 22.16, pp. 978-983; tracked in #5293 and
#5684), not those theorems themselves:

* **Word-level prime-field LSSS (intermediate step toward [BonehShoup2023], Section 22.5,
  Definition 22.20 (p. 976), and Section 22.5.2, Construction 22.2 and Theorem 22.13, pp. 978-980;
  #5293):** `linearShareWord` (`IsPPTOn` via
  `ProbComp.sampleModNat`, within total-variation distance `2⁻ⁿ` of `linearUniformAccessScheme`)
  and deterministic `linearCombineWord` (`ComputableInPolyTime` via `WordMSP.recombinationWord`,
  eliminating `Classical.choose`), achieving exact modulo-`q` reconstruction on supported share
  profiles and `2 * 2⁻ⁿ` statistical privacy against unauthorized coalitions rather than Definition
  22.20 / Theorem 22.13's exact equality of unauthorized-view distributions.
* **Deterministic uniform threshold formula compiler (intermediate step toward [BonehShoup2023],
  Theorem 22.16, pp. 982–983; #5684):** `compileThresholdWord` deterministically compiles monotone
  `ThresholdFormula ℕ` formulas (with unary leaf parties, thresholds, and arities via
  `encThresholdFormula`) in uniform `ComputableInPolyTime` over arbitrary `FieldOps.IsPolyTime`,
  yielding a `WordMSP` representing `ThresholdFormula.toMonotoneSpanProgram` over any
  `FieldOps.RingLawful` commutative ring, with exact per-party row counts `φ.leafCountOf p` and
  total row count `φ.leafCount` for arbitrary `FieldOps α`, and total column bound
  `tailDim + 1 ≤ φ.leafCount` whenever `φ.IsValid` (whereas Theorem 22.16 establishes MSP
  recognition and these matrix dimensions under `q > φ.leafCount`, weakened here to
  `φ.maxFanin < q` for acceptance equivalence).
* **Derived threshold LSSS endpoints (`thresholdShareWord`, `thresholdCombineWord`):** compose
  `compileThresholdWord` with `linearShareWord` and `linearCombineWord`, yielding uniform strict-PPT
  sharing (`isPPTOn_thresholdShareWord`) and uniform polynomial-time combining
  (`computableInPolyTime_thresholdCombineWord`,
  `computableInPolyTime_thresholdCombineWord_zmodBin`).
  Over any prime `q` (`[Fact q.Prime]`), `thresholdShareWord` is within total-variation distance
  `2⁻ⁿ` of `linearUniformAccessScheme` on the compiled monotone span program
  (`closeTo_thresholdShareWord_linearUniformAccessScheme`). Additionally assuming `φ.IsValid` and
  `φ.maxFanin < q`, `closeTo_view_thresholdShareWord_of_not_authorized` gives `2 * 2⁻ⁿ` statistical
  privacy for unauthorized coalitions (`φ.eval s ≠ true`)—rather than the exact equality of
  unauthorized-view distributions of Definition 22.20 and Theorem 22.13—and
  `thresholdCombineWord_thresholdShareWord_eq_mod` gives modulo-`q` reconstruction on authorized
  coalitions (`φ.eval s = true`).

## Scope

* Deterministic combining (`linearCombineWord`, `thresholdCombineWord`) and formula compilation
  (`compileThresholdWord`) hold uniformly over any `FieldOps.IsPolyTime` carrier (and specialize to
  binary `encNat` representations of prime fields `ZMod q`). Per-party and total row counts
  (`rowDim_compileThresholdWord`, `sum_rowDim_compileThresholdWord`) assume only
  `(ops : FieldOps α)`, `representsMSP_compileThresholdWord` assumes `ops.RingLawful toRing`, and
  `tailDim_compileThresholdWord_add_one_le` assumes `(ops : FieldOps α)` and `φ.IsValid`.
* Probabilistic sharing (`linearShareWord`, `thresholdShareWord`) uses `ProbComp.sampleModNat` over
  `ZMod q` (`[Fact q.Prime]`) with binary `encNat q`, giving `2⁻ⁿ` total-variation closeness to
  `linearUniformAccessScheme` on the underlying/compiled monotone span program without `φ.IsValid`
  or `φ.maxFanin < q`, and `2 * 2⁻ⁿ` statistical privacy (`CloseTo`) against unauthorized
  coalitions rather than Definition 22.20 / Theorem 22.13's exact equality of unauthorized views;
  infinite fields and non-monotone Boolean formulas with negation are outside scope.
* Formula acceptance equivalence—and hence `2 * 2⁻ⁿ` statistical privacy
  (`closeTo_view_thresholdShareWord_of_not_authorized`) and modulo-`q` reconstruction
  (`thresholdCombineWord_thresholdShareWord_eq_mod`) for sharing from the compiled MSP—separately
  assume `[Fact q.Prime]`, valid monotone gates (`ThresholdFormula.IsValid`:
  `1 ≤ k ≤ args.length`), and strictly enough distinct nonzero field nodes (`φ.maxFanin < q`,
  strictly weaker than Boneh–Shoup Theorem 22.16's `q > φ.leafCount`).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.linearShareWithKey`,
  `Cslib.Crypto.Protocols.SecretSharing.linearShareWord`,
  `Cslib.Crypto.Protocols.SecretSharing.linearCombineWord`: deterministic and strict-PPT
  word-level LSSS sharing and combining endpoints.
* `Cslib.Crypto.Protocols.SecretSharing.maskShares`,
  `Cslib.Crypto.Protocols.SecretSharing.encodeShares`: coalition share-masking and canonical word
  encoding of `LinearShare`.
* `Cslib.Crypto.Protocols.SecretSharing.FormulaToken`,
  `Cslib.Crypto.Protocols.SecretSharing.encFormulaToken`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toPostorder`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toPostorderList`,
  `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toNat`,
  `Cslib.Crypto.Protocols.SecretSharing.encThresholdFormula`: postorder threshold-formula
  serialization, finite-party embedding, and binary/unary encoding.
* `Cslib.Crypto.Protocols.SecretSharing.compileThresholdWord`: deterministic uniform postorder
  threshold-formula MSP compiler.
* `Cslib.Crypto.Protocols.SecretSharing.thresholdShareWord`,
  `Cslib.Crypto.Protocols.SecretSharing.thresholdCombineWord`: derived threshold-formula word-level
  sharing and combining algorithms.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.closeTo_linearShareWord_linearUniformAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.closeTo_view_linearShareWord_of_not_accepts`: `2⁻ⁿ`
  closeness to `linearUniformAccessScheme` and `2 * 2⁻ⁿ` unauthorized-view statistical privacy for
  `linearShareWord`.
* `Cslib.Crypto.Protocols.SecretSharing.toField_linearCombineWord_linearShareWithKey`,
  `Cslib.Crypto.Protocols.SecretSharing.linearCombineWord_linearShareWord_eq_mod`: algebraic and
  modulo-`q` reconstruction correctness of `linearCombineWord`.
* `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_linearShareWithKey`,
  `Cslib.Crypto.Protocols.SecretSharing.isPPTOn_linearShareWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_linearCombineWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_linearCombineWord_zmodBin`: uniform
  complexity certificates for word-level LSSS sharing and combining.
* `Cslib.Crypto.Protocols.SecretSharing.ThresholdFormula.toPostorder_injective`: injectivity of
  postorder formula serialization.
* `Cslib.Crypto.Protocols.SecretSharing.representsMSP_compileThresholdWord`,
  `Cslib.Crypto.Protocols.SecretSharing.rowDim_compileThresholdWord`,
  `Cslib.Crypto.Protocols.SecretSharing.sum_rowDim_compileThresholdWord`,
  `Cslib.Crypto.Protocols.SecretSharing.tailDim_compileThresholdWord_add_one_le`,
  `Cslib.Crypto.Protocols.SecretSharing.allLt_compileThresholdWord`: MSP representation, row/column
  dimensions, and modulo-`q` entry bound for `compileThresholdWord`.
* `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_toPostorder`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_maxFanin`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_compileThresholdWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_compileThresholdWord_zmodBin`: uniform
  polynomial-time certificates for postorder serialization, fan-in, and `compileThresholdWord`.
* `Cslib.Crypto.Protocols.SecretSharing.isPPTOn_thresholdShareWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_thresholdCombineWord`,
  `Cslib.Crypto.Protocols.SecretSharing.computableInPolyTime_thresholdCombineWord_zmodBin`: uniform
  strict-PPT and polynomial-time certificates for `thresholdShareWord` and `thresholdCombineWord`.
* `Cslib.Crypto.Protocols.SecretSharing.closeTo_thresholdShareWord_linearUniformAccessScheme`,
  `Cslib.Crypto.Protocols.SecretSharing.closeTo_view_thresholdShareWord_of_not_authorized`,
  `Cslib.Crypto.Protocols.SecretSharing.thresholdCombineWord_thresholdShareWord_eq_mod`: `2⁻ⁿ`
  closeness to `linearUniformAccessScheme`, `2 * 2⁻ⁿ` statistical privacy, and modulo-`q`
  reconstruction for the compiled threshold LSSS.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Version 0.6, Section 22.5, Definition 22.20 (p. 976), and Section 22.5.2 (Construction 22.2,
  Theorems 22.13 and 22.16, pp. 978-983).
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Circuits Cslib.Circuits.WordMSP
open Cslib.Probability Cslib.Probability.PMF Finset Turing.MultiTapeTM
open scoped Matrix ENNReal

/-! ### Word-level LSSS over prime fields `ZMod q` (step toward Theorem 22.13) -/

section WordLSSS

/-- Deterministic word-level LSSS sharing map for `w` over `ops`, given randomness list `k` and
secret `secret`. Computes party `i`'s row dot products against `secret :: k`. -/
@[expose] def linearShareWithKey {α : Type} (ops : FieldOps α) (w : WordMSP α)
    (k : List α) (secret : α) : List (List α) :=
  let key := secret :: (List.range w.tailDim).map fun j => k.getD j ops.zero
  w.partyRows.map fun mat => mat.map fun row => ops.dot row key

/-- Uniform strict-PPT word-level LSSS sharing over prime field `ZMod q` (step toward
[BonehShoup2023], Theorem 22.13): samples `w.tailDim` residues using `n + w.tailDim + q.size` fair
bits each via `ProbComp.sampleModNat` (yielding `2 * 2⁻ⁿ` statistical privacy) and evaluates
`linearShareWithKey (FieldOps.zmodBinOps q)`. -/
noncomputable def linearShareWord (n q : ℕ) (w : WordMSP ℕ) (secret : ℕ) :
    ProbComp (List (List ℕ)) :=
  (fun k => linearShareWithKey (FieldOps.zmodBinOps q) w k secret) <$>
    OracleComp.replicate w.tailDim (ProbComp.sampleModNat (n + w.tailDim + q.size) q)

/-- Deterministic word-level LSSS combiner (step toward `C` in [BonehShoup2023],
Theorems 22.13 and 22.14(a), pp. 980–981): computes coalition weights via `w.recombinationWord` and
forms the weighted sum of member shares (normalized via `ops.norm`, ignoring non-members). -/
@[expose] def linearCombineWord {α : Type} [DecidableEq α] (ops : FieldOps α) (w : WordMSP α)
    (coal : List ℕ) (shares : List (List α)) : α :=
  let recomb := w.recombinationWord ops coal
  ops.norm (((List.range w.partyRows.length).filter fun i => decide (i ∈ coal)).foldl
    (fun acc i => ops.add acc (ops.dot (recomb.getD i []) (shares.getD i []))) ops.zero)

/-- Mask a word share vector to the coalition `coal` (replacing non-members' shares by `[]`). -/
@[expose] def maskShares (coal : List ℕ) (shares : List (List ℕ)) : List (List ℕ) :=
  shares.zipIdx.map fun p => if decide (p.2 ∈ coal) then p.1 else []

/-- Canonical encoding of typed `LinearShare P` vectors into word lists via `toNat`. -/
@[expose] def encodeShares {F : Type*} {N : ℕ} (P : MonotoneSpanProgram F (Fin N))
    (toNat : F → ℕ) (sh : (i : Fin N) → LinearShare P i) : List (List ℕ) :=
  List.ofFn fun i : Fin N => List.ofFn fun r : Fin (P.rowDim i) => toNat (sh i r)

private def encodeView {F : Type*} {N : ℕ} (P : MonotoneSpanProgram F (Fin N))
    (toNat : F → ℕ) (s : Finset (Fin N)) (v : (i : s) → LinearShare P i.val) :
    List (List ℕ) :=
  List.ofFn fun i : Fin N =>
    if h : i ∈ s then List.ofFn fun r : Fin (P.rowDim i) => toNat (v ⟨i, h⟩ r) else []

private theorem toField_getD_linearShareWithKey {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toRing : α → F} {N : ℕ} (h : ops.RingLawful toRing)
    {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)}
    (hw : RepresentsMSP ops toRing w P) (k : List α) (secret : α) (p : Fin N) :
    ((linearShareWithKey ops w k secret).getD p.val []).length = P.rowDim p ∧
      ∀ r : Fin (P.rowDim p),
        toRing (((linearShareWithKey ops w k secret).getD p.val []).getD r.val ops.zero) =
          linearShare P (fun j => toRing (k.getD j.val ops.zero)) (toRing secret) p r := by
  let key := secret :: (List.range w.tailDim).map fun j => k.getD j ops.zero
  have hkey_len : key.length = P.tailDim + 1 := by simp [key, hw.tailDim_eq]
  have hp : p.val < w.partyRows.length := hw.partyRows_length.symm ▸ p.isLt
  have hrow_p := hw.rowDim_eq p
  rw [List.getD_eq_getElem _ _ hp] at hrow_p
  have hget_p : (linearShareWithKey ops w k secret).getD p.val [] =
      w.partyRows[p.val].map fun row => ops.dot row key := by
    dsimp only [linearShareWithKey]
    rw [List.getD_eq_getElem _ [] (by simpa using hp), List.getElem_map]
  refine ⟨by rw [hget_p, List.length_map, hrow_p], fun r => ?_⟩
  have hrw : r.val < w.partyRows[p.val].length := hrow_p.symm ▸ r.isLt
  rw [hget_p, List.getD_eq_getElem _ ops.zero (by simp [hrw]), List.getElem_map,
    h.toRing_dot _ _ ((Nat.min_le_right _ _).trans hkey_len.le), linearShare, Matrix.mulVec]
  refine congrArg₂ dotProduct (funext fun c => ?_) (funext fun c => Fin.cases (by simp [key])
    (fun j => by simp [key, hw.tailDim_eq]) c)
  have hent := hw.entry_eq p r c
  rwa [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hrw] at hent

private theorem linearShareWithKey_zmodBin_eq_encodeShares {q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P)
    (k : LinearKey P) (secret : ℕ) :
    linearShareWithKey (FieldOps.zmodBinOps q) w (List.ofFn fun j => (k j).val) secret =
      encodeShares P ZMod.val (linearShare P k (secret : ZMod q)) := by
  have hq : q.Prime := Fact.out
  have hkey (r : ℕ) (p : Fin N) (hr : r < P.rowDim p) :
      ((linearShareWithKey (FieldOps.zmodBinOps q) w
        (List.ofFn fun j => (k j).val) secret).getD p.val []).getD r 0 < q := by
    have hp : p.val < w.partyRows.length := hw.partyRows_length.symm ▸ p.isLt
    have hrow := hw.rowDim_eq p
    rw [List.getD_eq_getElem _ _ hp] at hrow
    have hrw : r < w.partyRows[p.val].length := hrow.symm ▸ hr
    dsimp only [linearShareWithKey]
    rw [List.getD_eq_getElem _ [] (by simpa using hp), List.getElem_map,
      List.getD_eq_getElem _ 0 (by simpa using hrw), List.getElem_map]
    exact FieldOps.zmodBinOps_dot_lt hq.pos _ _
  dsimp only [encodeShares]
  refine List.ext_getElem (by simp [linearShareWithKey, hw.partyRows_length])
    fun i hi _ => ?_
  have hiN : i < N := by simpa [linearShareWithKey, hw.partyRows_length] using hi
  let p : Fin N := ⟨i, hiN⟩
  have htp := toField_getD_linearShareWithKey FieldOps.zmodBinOps_ringLawful hw
    (List.ofFn fun j => (k j).val) secret p
  rw [← List.getD_eq_getElem _ [] hi, List.getElem_ofFn]
  refine List.ext_getElem (by simpa using htp.1) fun r hr _ => ?_
  have hrP : r < P.rowDim p := htp.1 ▸ hr
  rw [← List.getD_eq_getElem _ 0 hr, List.getElem_ofFn]
  have hcast := htp.2 ⟨r, hrP⟩
  simp only [List.getD_ofFn, ZMod.natCast_zmod_val] at hcast
  have hval := congrArg ZMod.val hcast
  exact (ZMod.val_natCast_of_lt (hkey r p hrP)).symm.trans hval

private theorem maskShares_encodeShares {F : Type*} {N : ℕ} (P : MonotoneSpanProgram F (Fin N))
    (toNat : F → ℕ) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (sh : (i : Fin N) → LinearShare P i) :
    maskShares coal (encodeShares P toNat sh) = encodeView P toNat s fun i => sh i.val := by
  refine List.ext_getElem (by simp [maskShares, encodeShares, encodeView]) fun i hi _ => ?_
  have hiN : i < N := by simpa [maskShares, encodeShares] using hi
  simp only [maskShares, encodeShares, encodeView, List.getElem_map, List.getElem_zipIdx,
    Nat.zero_add, List.getElem_ofFn]
  by_cases his : (⟨i, hiN⟩ : Fin N) ∈ s
  · rw [ite_eq_left (by simp [decide_eq_true ((hcoal ⟨i, hiN⟩).2 his)]), dite_eq_left his]
  · rw [ite_eq_right (by simp [decide_eq_false (mt (hcoal ⟨i, hiN⟩).1 his)]), dite_eq_right his]

/-- Intermediate statistical closeness step toward [BonehShoup2023], Theorem 22.13 (p. 980): over
any prime field `ZMod q`, `linearShareWord n q w secret` is within total-variation distance `2⁻ⁿ`
of the ideal `linearUniformAccessScheme P` distribution (yielding `2 * 2⁻ⁿ` statistical privacy
rather than Theorem 22.13's exact equality of unauthorized views). -/
theorem closeTo_linearShareWord_linearUniformAccessScheme {n q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P) (secret : ℕ) :
    CloseTo
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (secret : ZMod q)).map (encodeShares P ZMod.val))
      (ProbComp.eval (linearShareWord n q w secret)) ((2 : ℝ≥0∞)⁻¹ ^ n) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hrep := ProbComp.closeTo_replicate_sampleModNat_add_size w.tailDim n q
  rw [one_div, ENNReal.inv_pow] at hrep
  have hmap := hrep.map (fun k => linearShareWithKey (FieldOps.zmodBinOps q) w k secret)
  rw [PMF.map_comp] at hmap
  rw [linearShareWord, ProbComp.eval_map]
  have hid :
      ((uniformOfFintype (Fin w.tailDim → ZMod q)).map
        fun v => linearShareWithKey (FieldOps.zmodBinOps q) w (List.ofFn fun j => (v j).val)
          secret) =
        ((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
          (secret : ZMod q)).map (encodeShares P ZMod.val) := by
    let e : (Fin w.tailDim → ZMod q) ≃ LinearKey P :=
      Equiv.piCongrLeft' (fun _ => ZMod q) (Fin.castOrderIso hw.tailDim_eq).toEquiv
    rw [AccessScheme.shareDist, PMF.map_comp]
    simp only [linearUniformAccessScheme, AccessScheme.monoSources, linearAccessScheme,
      Function.comp_def]
    relabel_uniform e.symm with k
    have hek : List.ofFn (fun j => (e.symm k j).val) =
        List.ofFn (fun j : Fin P.tailDim => (k j).val) :=
      List.ext_getElem (by simp [hw.tailDim_eq]) fun j hj _ => by simp [e, hw.tailDim_eq]
    rw [hek]
    exact (linearShareWithKey_zmodBin_eq_encodeShares hw k secret).symm
  simpa only [Function.comp_def, hid] using hmap

/-- Intermediate statistical privacy step toward [BonehShoup2023], Theorem 22.13 (p. 980): for
every unauthorized coalition `s`, the masked views of any two secrets are within statistical
distance `2 * 2⁻ⁿ` (statistical privacy rather than Definition 22.20 / Theorem 22.13's exact
equality of unauthorized views). -/
theorem closeTo_view_linearShareWord_of_not_accepts {n q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hs : ¬ P.Accepts s) (m₀ m₁ : ℕ) :
    CloseTo
      ((ProbComp.eval (linearShareWord n q w m₀)).map (maskShares coal))
      ((ProbComp.eval (linearShareWord n q w m₁)).map (maskShares coal))
      (2 * (2 : ℝ≥0∞)⁻¹ ^ n) := by
  have h₀ := ((closeTo_linearShareWord_linearUniformAccessScheme (n := n) hw m₀).map
    (maskShares coal)).symm
  have h₁ := (closeTo_linearShareWord_linearUniformAccessScheme (n := n) hw m₁).map
    (maskShares coal)
  have hfactor (m : ℕ) :
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (m : ZMod q)).map (encodeShares P ZMod.val)).map (maskShares coal) =
      ((linearUniformAccessScheme P).viewDist (uniformOfFintype (LinearKey P)) s
        (m : ZMod q)).map (encodeView P ZMod.val s) := by
    rw [AccessScheme.viewDist, AccessStructure.viewDistOf, AccessScheme.shareDist,
      PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext k
    exact maskShares_encodeShares P ZMod.val coal s hcoal _
  have hideal :
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (m₀ : ZMod q)).map (encodeShares P ZMod.val)).map (maskShares coal) =
      (((linearUniformAccessScheme P).shareDist (uniformOfFintype (LinearKey P))
        (m₁ : ZMod q)).map (encodeShares P ZMod.val)).map (maskShares coal) := by
    rw [hfactor m₀, hfactor m₁,
      (linearUniformAccessScheme P).viewDist_eq_of_not_authorized (Set.mem_singleton _) hs
        (m₀ : ZMod q) (m₁ : ZMod q)]
  simpa only [two_mul] using h₀.trans (hideal ▸ h₁)

/-- **Correctness of word-level combining** over any lawful `ops`: for any accepted coalition
`s`, `linearCombineWord` recovers `toField secret` from `linearShareWithKey` shares. -/
theorem toField_linearCombineWord_linearShareWithKey {α : Type} {F : Type*} [Field F]
    [DecidableEq α] {ops : FieldOps α} {toField : α → F} {q N : ℕ}
    (h : ops.Lawful toField q) {w : WordMSP α} {P : MonotoneSpanProgram F (Fin N)}
    (hw : RepresentsMSP ops toField w P) (coal : List ℕ) (s : Finset (Fin N))
    (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s) (hs : P.Accepts s)
    (k : List α) (secret : α) :
    toField (linearCombineWord ops w coal (linearShareWithKey ops w k secret)) =
      toField secret := by
  classical
  have hrec := toField_recombinationWord h hw coal s hcoal
  let kF : LinearKey P := fun j => toField (k.getD j.val ops.zero)
  let term (i : ℕ) : α :=
    ops.dot ((w.recombinationWord ops coal).getD i [])
      ((linearShareWithKey ops w k secret).getD i [])
  dsimp only [linearCombineWord]
  rw [h.toRing_norm,
    ← List.foldl_hom toField (g₂ := fun acc i => acc + toField (term i))
      (fun a i => (h.toRing_add a (term i)).symm),
    h.toRing_zero, ← List.foldl_map (f := fun i => toField (term i)) (g := (· + ·)),
    ← List.sum_eq_foldl]
  let idxs := (List.range w.partyRows.length).filter fun i => decide (i ∈ coal)
  have hidxs_mem (i : ℕ) : i ∈ idxs ↔ ∃ hi : i < N, (⟨i, hi⟩ : Fin N) ∈ s := by
    simp only [idxs, List.mem_filter, List.mem_range, decide_eq_true_eq, hw.partyRows_length]
    exact ⟨fun ⟨hi, hc⟩ => ⟨hi, (hcoal ⟨i, hi⟩).1 hc⟩,
      fun ⟨hi, hs'⟩ => ⟨hi, (hcoal ⟨i, hi⟩).2 hs'⟩⟩
  rw [← List.sum_toFinset _ ((List.nodup_range).filter _)]
  have hsum :
      (∑ i ∈ idxs.toFinset, toField (term i)) =
        ∑ p : s, P.recombination s p.val ⬝ᵥ linearShare P kF (toField secret) p.val := by
    refine Finset.sum_bij (fun i hi => ⟨⟨i, ((hidxs_mem i).1 (List.mem_toFinset.1 hi)).1⟩,
        ((hidxs_mem i).1 (List.mem_toFinset.1 hi)).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => by simpa using congrArg (fun x : s => x.val.val) heq)
      (fun p _ => ⟨p.val.val,
        List.mem_toFinset.2 ((hidxs_mem p.val.val).2 ⟨p.val.isLt, p.property⟩), rfl⟩)
      (fun i hi => ?_)
    have ⟨hiN, _⟩ := (hidxs_mem i).1 (List.mem_toFinset.1 hi)
    let p : Fin N := ⟨i, hiN⟩
    have hsh := toField_getD_linearShareWithKey h.toRingLawful hw k secret p
    have hmin : min ((w.recombinationWord ops coal).getD p.val []).length
        ((linearShareWithKey ops w k secret).getD p.val []).length ≤ P.rowDim p := by
      rw [(hrec.2 p).1, hsh.1, min_self]
    rw [show term i = ops.dot ((w.recombinationWord ops coal).getD p.val [])
      ((linearShareWithKey ops w k secret).getD p.val []) from rfl,
      h.toRingLawful.toRing_dot _ _ hmin]
    exact congrArg₂ dotProduct (funext fun r => (hrec.2 p).2 r) (funext hsh.2)
  rw [hsum]
  exact sum_recombination_dotProduct_linearShare P hs kF (toField secret)

/-- **End-to-end correctness of word-level `ZMod q` LSSS**: for every prime `q`, accepted
coalition `s`, and share profile `sh` supported by `linearShareWord n q w secret`,
`linearCombineWord` recovers `secret % q`. -/
theorem linearCombineWord_linearShareWord_eq_mod {n q N : ℕ} [Fact q.Prime]
    {w : WordMSP ℕ} {P : MonotoneSpanProgram (ZMod q) (Fin N)}
    (hw : RepresentsMSP (FieldOps.zmodBinOps q) Nat.cast w P)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hs : P.Accepts s) (secret : ℕ) {sh : List (List ℕ)}
    (hsh : sh ∈ (ProbComp.eval (linearShareWord n q w secret)).support) :
    linearCombineWord (FieldOps.zmodBinOps q) w coal sh = secret % q := by
  have hq : q.Prime := Fact.out
  rw [linearShareWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hsh
  rcases hsh with ⟨k, _, rfl⟩
  have hcast := toField_linearCombineWord_linearShareWithKey
    (FieldOps.zmodBinOps_lawful (p := q)) hw coal s hcoal hs k secret
  have hlt : linearCombineWord (FieldOps.zmodBinOps q) w coal
      (linearShareWithKey (FieldOps.zmodBinOps q) w k secret) < q :=
    FieldOps.zmodBinOps_norm_lt hq.pos _
  simpa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast] using congrArg ZMod.val hcast

section WordLSSSPolyTime

open ComputableInPolyTime

/-- Uniform polynomial-time certificate for `linearShareWithKey`. -/
theorem computableInPolyTime_linearShareWithKey {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {k : γ → List α} {secret : γ → α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hk : ComputableInPolyTime k encIn (encList encα))
    (hsec : ComputableInPolyTime secret encIn encα) :
    ComputableInPolyTime (fun x => linearShareWithKey (ops (s x)) (w x) (k x) (secret x))
      encIn (encWordMatrix encα) := by
  dsimp only [encWordMatrix]
  have hkey_elem : ComputableInPolyTime (fun p : γ × ℕ => (k p.1).getD p.2 (ops (s p.1)).zero)
      (encProd encIn encUnary) encα :=
    listGetD_dyn (hk.comp (fst encIn encUnary)) (snd encIn encUnary)
      ((h.zero hs).comp (fst encIn encUnary))
  have _ := hkey_elem
  have hkey : ComputableInPolyTime (fun x => secret x :: (List.range (w x).tailDim).map fun j =>
      (k x).getD j (ops (s x)).zero) encIn (encList encα) := by
    realize_ppt
  have hdot : ComputableInPolyTime
      (fun p : (γ × List (List α)) × List α =>
        (ops (s p.1.1)).dot p.2
          (secret p.1.1 :: (List.range (w p.1.1).tailDim).map fun j =>
            (k p.1.1).getD j (ops (s p.1.1)).zero))
      (encProd (encProd encIn (encList (encList encα))) (encList encα)) encα :=
    h.dot (hs.comp ((fst _ _).comp (fst _ _))) (snd _ _) (hkey.comp ((fst _ _).comp (fst _ _)))
  have _ := hdot
  unfold linearShareWithKey
  realize_ppt

/-- Compositional uniform strict-PPT sharing certificate (intermediate step toward [BonehShoup2023],
Theorem 22.13, p. 980; #5293): `linearShareWord` over `ZMod q` runs in uniform strict
probabilistic polynomial time on computed `n` (unary), `q` (binary), `w` (`encWordMSP`), and
`secret` (binary), yielding `2 * 2⁻ⁿ` statistical privacy rather than exact view equality. -/
@[fun_prop]
theorem isPPTOn_linearShareWord {γ : Type} {encIn : γ ↪ List Bool}
    {n q : γ → ℕ} {w : γ → WordMSP ℕ} {secret : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hsec : ComputableInPolyTime secret encIn encNat) :
    IsPPTOn encIn (encWordMatrix encNat)
      (fun x => linearShareWord (n x) (q x) (w x) (secret x)) := by
  unfold linearShareWord
  exact ((isPPTOn_sampleModNat (by realize_ppt) hq).replicate (by realize_ppt)).map_with
    (computableInPolyTime_linearShareWithKey FieldOps.zmodBinOps_isPolyTime
      (hq.comp (fst _ _)) (hw.comp (fst _ _)) (snd _ _) (hsec.comp (fst _ _)))

/-- Uniform polynomial-time combining certificate (intermediate step toward [BonehShoup2023],
Theorem 22.13, p. 980; #5293): `linearCombineWord` is polynomial-time over any
`FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_linearCombineWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {w : γ → WordMSP α} {coal : γ → List ℕ} {sh : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hw : ComputableInPolyTime w encIn (encWordMSP α encα))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encα)) :
    ComputableInPolyTime (fun x => linearCombineWord (ops (s x)) (w x) (coal x) (sh x))
      encIn encα := by
  dsimp only [encWordMatrix] at hsh
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  let B' (x : γ) := B (s x) + (encα (ops (s x)).zero).length
  have hB' : PolyBounded (fun x => (encIn x).length) B' :=
    (hB.comp hs.polyBounded_length).add (h.zero hs).polyBounded_length
  have _ := computableInPolyTime_recombinationWord h hs hw hcoal
  dsimp only [encWordMatrix] at *
  have _ := h.zero hs
  have hstep : ComputableInPolyTime
      (fun q : (γ × α) × ℕ => (ops (s q.1.1)).add q.1.2
        ((ops (s q.1.1)).dot
          (((w q.1.1).recombinationWord (ops (s q.1.1)) (coal q.1.1)).getD q.2 [])
          ((sh q.1.1).getD q.2 [])))
      (encProd (encProd encIn encα) encUnary) encα :=
    h.add (hs.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _))
      (h.dot (hs.comp ((fst _ _).comp (fst _ _))) (by realize_ppt) (by realize_ppt))
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encα) (par := fun x => x)
    (list := fun x => (List.range (w x).partyRows.length).filter fun i => decide (i ∈ coal x))
    (init := fun x => (ops (s x)).zero)
    (step := fun x acc i => (ops (s x)).add acc
      ((ops (s x)).dot (((w x).recombinationWord (ops (s x)) (coal x)).getD i [])
        ((sh x).getD i [])))
    id' (by realize_ppt) (h.zero hs) hstep
    (fun x _ acc => (encα acc).length ≤ B' x)
    (fun x => Nat.le_add_left _ _)
    (fun x _ _ _ _ _ => (hadd_le (s x) _ _).trans (Nat.le_add_right _ _))
    (size := B') hB' (fun _ _ _ _ hacc => hacc)).1
  exact h.norm hs hfold

/-- Uniform binary polynomial-time combining certificate over `ZMod q` (`FieldOps.zmodBinOps`). -/
@[fun_prop]
theorem computableInPolyTime_linearCombineWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → WordMSP ℕ} {coal : γ → List ℕ} {sh : γ → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn (encWordMSP ℕ encNat))
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encNat)) :
    ComputableInPolyTime (fun x =>
        linearCombineWord (FieldOps.zmodBinOps (q x)) (w x) (coal x) (sh x))
      encIn encNat :=
  computableInPolyTime_linearCombineWord FieldOps.zmodBinOps_isPolyTime hq hw hcoal hsh

end WordLSSSPolyTime

end WordLSSS

/-! ### Deterministic uniform threshold formula compiler (step toward Theorem 22.16; #5684) -/

section ThresholdFormulaCompiler

/-- Postorder instruction token for serializing `ThresholdFormula ℕ`: either a leaf party index
(`isGate = false`, `arg1 = p`) or a threshold gate (`isGate = true`, `arg1 = k`, `arg2 = m`). -/
structure FormulaToken where
  /-- `false` for a leaf party, `true` for a threshold gate. -/
  isGate : Bool
  /-- Party label for a leaf, or threshold `k` for a gate. -/
  arg1 : ℕ
  /-- Unused (`0`) for a leaf, or child arity `m` for a gate. -/
  arg2 : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary-compatible framed encoding of `FormulaToken` with unary party/threshold/arity. -/
enc_structure encFormulaToken : FormulaToken where
  isGate : encBool,
  arg1 : encUnary,
  arg2 : encUnary

namespace ThresholdFormula

mutual

/-- Postorder linearization of a `ThresholdFormula ℕ`. -/
@[expose] def toPostorder : ThresholdFormula ℕ → List FormulaToken
  | .leaf p => [{ isGate := false, arg1 := p, arg2 := 0 }]
  | .threshold k args =>
    toPostorderList args ++ [{ isGate := true, arg1 := k, arg2 := args.length }]

/-- Helper linearizing a list of child threshold formulas in order. -/
@[expose] def toPostorderList : List (ThresholdFormula ℕ) → List FormulaToken
  | [] => []
  | c :: cs => c.toPostorder ++ toPostorderList cs

end

private def parsePostorder :
    List (ThresholdFormula ℕ) → List FormulaToken → Option (List (ThresholdFormula ℕ))
  | stk, [] => some stk
  | stk, tok :: rest =>
    if tok.isGate then
      if tok.arg2 ≤ stk.length then
        parsePostorder (.threshold tok.arg1 (stk.take tok.arg2).reverse :: stk.drop tok.arg2) rest
      else
        none
    else
      parsePostorder (.leaf tok.arg1 :: stk) rest

private theorem parsePostorder_toPostorder_append (φ : ThresholdFormula ℕ)
    (stk : List (ThresholdFormula ℕ)) (rest : List FormulaToken) :
    parsePostorder stk (φ.toPostorder ++ rest) = parsePostorder (φ :: stk) rest := by
  induction φ using ThresholdFormula.recOn' generalizing stk rest with
  | leaf p => rfl
  | threshold k args ih =>
    have hlist (xs acc : List (ThresholdFormula ℕ)) (rest' : List FormulaToken)
        (hih : ∀ c ∈ xs, ∀ s r, parsePostorder s (c.toPostorder ++ r) = parsePostorder (c :: s) r) :
        parsePostorder acc (toPostorderList xs ++ rest') =
          parsePostorder (xs.reverse ++ acc) rest' := by
      induction xs generalizing acc with
      | nil => rfl
      | cons c cs ihcs =>
        rw [toPostorderList]
        simp only [List.append_assoc, List.reverse_cons, List.singleton_append]
        rw [hih c (by simp), ihcs (c :: acc) (fun x hx => hih x (by simp [hx]))]
    simp only [toPostorder, List.append_assoc, List.singleton_append]
    rw [hlist args stk (({ isGate := true, arg1 := k, arg2 := args.length } : FormulaToken) :: rest)
      ih]
    simp [parsePostorder, List.length_reverse]

/-- `ThresholdFormula.toPostorder` is injective (uniquely parsable). -/
theorem toPostorder_injective : Function.Injective toPostorder := by
  intro φ₁ φ₂ h
  have hparse : parsePostorder [] φ₁.toPostorder = parsePostorder [] φ₂.toPostorder := by rw [h]
  have h1 : parsePostorder [] φ₁.toPostorder = some [φ₁] := by
    simpa [parsePostorder] using parsePostorder_toPostorder_append φ₁ [] []
  have h2 : parsePostorder [] φ₂.toPostorder = some [φ₂] := by
    simpa [parsePostorder] using parsePostorder_toPostorder_append φ₂ [] []
  rw [h1, h2] at hparse
  simpa using hparse

/-- Embed a finite-party `ThresholdFormula (Fin N)` into `ThresholdFormula ℕ` via `Fin.val`. -/
@[expose] def toNat {N : ℕ} : ThresholdFormula (Fin N) → ThresholdFormula ℕ
  | .leaf p => .leaf p.val
  | .threshold k args => .threshold k (args.map toNat)

@[simp]
private theorem toPostorder_foldl_maxFanin (φ : ThresholdFormula ℕ) :
    φ.toPostorder.foldl (fun acc tok => max acc (if tok.isGate then tok.arg2 else 0)) 0 =
      φ.maxFanin := by
  let arity (tok : FormulaToken) : ℕ := if tok.isGate then tok.arg2 else 0
  have hassoc (ns : List ℕ) (a : ℕ) : ns.foldl max a = max a (ns.foldl max 0) := by
    nth_rw 1 [← Nat.max_zero a]
    exact List.foldl_assoc (l := ns)
  rw [← List.foldl_map (f := arity)]
  induction φ using ThresholdFormula.recOn' with
  | leaf p => rfl
  | threshold k args ih =>
    have hlist : ∀ xs : List (ThresholdFormula ℕ),
        (∀ c ∈ xs, (c.toPostorder.map arity).foldl max 0 = c.maxFanin) →
          ((toPostorderList xs).map arity).foldl max 0 = maxFaninList xs := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons c cs ihcs =>
        rw [toPostorderList, List.map_append, List.foldl_append, hassoc, hxs c (by simp),
          ihcs (fun x hx => hxs x (by simp [hx])), maxFaninList]
    rw [toPostorder, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons,
      List.foldl_nil, hlist args ih, maxFanin]
    simp [arity, max_comm]

end ThresholdFormula

/-- Canonical framed postorder encoding of `ThresholdFormula ℕ` using unary (`encUnary`) leaf
party indices, gate thresholds, and gate arities via `encList encFormulaToken`. -/
@[expose] def encThresholdFormula : ThresholdFormula ℕ ↪ List Bool where
  toFun φ := encList encFormulaToken φ.toPostorder
  inj' := (encList encFormulaToken).injective.comp ThresholdFormula.toPostorder_injective

section WordCompilerDefs

private def ofPartyWord {α : Type} (ops : FieldOps α) (numParties p : ℕ) : WordMSP α where
  tailDim := 0
  partyRows := (List.range numParties).map fun q => if q = p then [[ops.one]] else []

private def thresholdComposeRow {α : Type} (ops : FieldOps α) (k : ℕ) (pts : List α)
    (offsets : List ℕ) (totalSubTail idx : ℕ) (subw : WordMSP α) (row : List α) : List α :=
  ops.norm (row.getD 0 ops.zero) ::
    ((((List.range (k - 1)).map fun j => ops.pow (pts.getD idx ops.zero) (j + 1)).map
      fun pv => ops.mul (row.getD 0 ops.zero) pv) ++
    List.replicate (offsets.getD idx 0) ops.zero ++
    ((List.range subw.tailDim).map fun c => ops.norm (row.getD (c + 1) ops.zero)) ++
    List.replicate (totalSubTail - offsets.getD idx 0 - subw.tailDim) ops.zero)

private def thresholdComposeWord {α : Type} (ops : FieldOps α) (numParties k : ℕ)
    (pts : List α) (subs : List (WordMSP α)) : WordMSP α :=
  let subTails := subs.map WordMSP.tailDim
  let offsets := subTails.partialSums.dropLast
  let totalSubTail := subTails.sum
  { tailDim := (k - 1) + totalSubTail
    partyRows := (List.range numParties).map fun q =>
      subs.zipIdx.flatMap fun sm =>
        (sm.1.partyRows.getD q []).map
          (thresholdComposeRow ops k pts offsets totalSubTail sm.2 sm.1) }

private def compilePostorderStep {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (stk : List (WordMSP α)) (tok : FormulaToken) : List (WordMSP α) :=
  if tok.isGate then
    thresholdComposeWord ops numParties tok.arg1 pts (stk.take tok.arg2).reverse ::
      stk.drop tok.arg2
  else
    ofPartyWord ops numParties tok.arg1 :: stk

private def compilePostorder {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (tokens : List FormulaToken) : List (WordMSP α) :=
  tokens.foldl (compilePostorderStep ops numParties pts) []

/-- Deterministic word-level threshold formula MSP compiler (intermediate step toward
[BonehShoup2023], Theorem 22.16, pp. 982–983; #5684): compiles `φ : ThresholdFormula ℕ` over `ops`
with evaluation points `ops.node (i + 1)` (`i < φ.maxFanin`) into a `WordMSP α` over
`numParties` parties. -/
def compileThresholdWord {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (φ : ThresholdFormula ℕ) : WordMSP α :=
  let pts := (List.range φ.maxFanin).map fun i => ops.node (i + 1)
  (compilePostorder ops numParties pts φ.toPostorder).headD ⟨0, []⟩

private def compileThresholdWordRec {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) : ThresholdFormula ℕ → WordMSP α
  | .leaf p => ofPartyWord ops numParties p
  | .threshold k args =>
    thresholdComposeWord ops numParties k pts
      (args.map (compileThresholdWordRec ops numParties pts))

end WordCompilerDefs

section ThresholdFormulaCorrectness

private theorem compilePostorderStep_append {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) (φ : ThresholdFormula ℕ) (stk : List (WordMSP α)) (rest : List FormulaToken) :
    (φ.toPostorder ++ rest).foldl (compilePostorderStep ops numParties pts) stk =
      rest.foldl (compilePostorderStep ops numParties pts)
        (compileThresholdWordRec ops numParties pts φ :: stk) := by
  induction φ using ThresholdFormula.recOn' generalizing stk rest with
  | leaf p => simp [ThresholdFormula.toPostorder, compilePostorderStep, compileThresholdWordRec]
  | threshold k args ih =>
    have hlist (xs : List (ThresholdFormula ℕ)) (acc : List (WordMSP α))
        (rest' : List FormulaToken)
        (hih : ∀ c ∈ xs, ∀ s r,
          (c.toPostorder ++ r).foldl (compilePostorderStep ops numParties pts) s =
            r.foldl (compilePostorderStep ops numParties pts)
              (compileThresholdWordRec ops numParties pts c :: s)) :
        (ThresholdFormula.toPostorderList xs ++ rest').foldl
            (compilePostorderStep ops numParties pts) acc =
          rest'.foldl (compilePostorderStep ops numParties pts)
            ((xs.map (compileThresholdWordRec ops numParties pts)).reverse ++ acc) := by
      induction xs generalizing acc with
      | nil => simp [ThresholdFormula.toPostorderList]
      | cons c cs ihcs =>
        simp only [ThresholdFormula.toPostorderList, List.append_assoc, List.map_cons,
          List.reverse_cons, List.singleton_append]
        rw [hih c (by simp), ihcs (compileThresholdWordRec ops numParties pts c :: acc)
          (fun x hx => hih x (by simp [hx]))]
    simp only [ThresholdFormula.toPostorder, List.append_assoc, List.singleton_append]
    rw [hlist args stk ({ isGate := true, arg1 := k, arg2 := args.length } :: rest) ih]
    simp [compilePostorderStep, compileThresholdWordRec, List.length_reverse]

private theorem compileThresholdWord_eq_rec {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (φ : ThresholdFormula ℕ) :
    compileThresholdWord ops numParties φ =
      compileThresholdWordRec ops numParties
        ((List.range φ.maxFanin).map fun i => ops.node (i + 1)) φ := by
  unfold compileThresholdWord compilePostorder
  simpa using congrArg (fun l => l.headD ⟨0, []⟩)
    (compilePostorderStep_append ops numParties
      ((List.range φ.maxFanin).map fun i => ops.node (i + 1)) φ [] [])

private theorem length_thresholdComposeWord_row {α : Type} (ops : FieldOps α) (numParties k : ℕ)
    (pts : List α) (subs : List (WordMSP α)) {mat : List (List α)} {row : List α}
    (hmat : mat ∈ (thresholdComposeWord ops numParties k pts subs).partyRows)
    (hrow : row ∈ mat) :
    row.length = (thresholdComposeWord ops numParties k pts subs).tailDim + 1 := by
  rcases List.mem_map.1 hmat with ⟨q, _, rfl⟩
  rcases List.mem_flatMap.1 hrow with ⟨⟨sub, i⟩, hmem, hrow'⟩
  rcases List.mem_iff_getElem.1 hmem with ⟨idx, hidx, heq⟩
  have hidx' : idx < subs.length := by simpa using hidx
  obtain ⟨rfl, rfl⟩ : subs[idx] = sub ∧ idx = i := by simpa [List.getElem_zipIdx] using heq
  rcases List.mem_map.1 hrow' with ⟨r₀, _, rfl⟩
  have htake : ((subs.map WordMSP.tailDim).take idx).sum + subs[idx].tailDim ≤
      (subs.map WordMSP.tailDim).sum := by
    rw [← List.sum_take_add_sum_drop (subs.map WordMSP.tailDim) idx,
      List.drop_eq_getElem_cons (by simp [hidx']), List.sum_cons, List.getElem_map]
    omega
  dsimp only [thresholdComposeRow, thresholdComposeWord]
  simp only [List.length_cons, List.length_append, List.length_map, List.length_range,
    List.length_replicate]
  rw [List.getD_eq_getElem _ _ (by simp [hidx']), List.getElem_dropLast, List.getElem_partialSums]
  omega

private theorem representsMSP_ofPartyWord {α : Type} {R : Type*} [CommRing R] {ops : FieldOps α}
    {toRing : α → R} {N : ℕ} (h : ops.RingLawful toRing) (p : Fin N) :
    RepresentsMSP ops toRing (ofPartyWord ops N p.val) (MonotoneSpanProgram.ofParty R p) := by
  refine ⟨by simp [ofPartyWord], rfl, fun q' => by
    simp only [ofPartyWord, List.getD_map_range _ _ q'.isLt, MonotoneSpanProgram.ofParty,
      Fin.ext_iff]
    split_ifs <;> simp, fun q' r c => ?_⟩
  fin_cases c
  have hqp : q' = p := by_contra fun hne =>
    Nat.not_lt_zero r.val (by simpa [MonotoneSpanProgram.ofParty, hne] using r.isLt)
  subst hqp
  simp [ofPartyWord, MonotoneSpanProgram.ofParty, h.toRing_one,
    Nat.lt_one_iff.1 (by simpa [MonotoneSpanProgram.ofParty] using r.isLt)]

private theorem thresholdComposeWord_entry_inr {α : Type} {R : Type*} [CommRing R]
    {ops : FieldOps α} {toRing : α → R} {N m : ℕ} (h : ops.RingLawful toRing)
    (k : ℕ) (ptsR : Fin m → R)
    {subw : WordMSP α} {sub : Fin m → MonotoneSpanProgram R (Fin N)} {p : Fin N} {i : Fin m}
    {ri : Fin ((sub i).rowDim p)} (hw : RepresentsMSP ops toRing subw (sub i))
    (off totalSubTail : ℕ) (hoff : off = Cslib.Packing.offset (fun x => (sub x).tailDim) id i)
    (htotal : totalSubTail = ∑ x : Fin m, (sub x).tailDim) (row : List α)
    (hrow : row = (subw.partyRows.getD p.val []).getD ri.val []) (powsMul : List α)
    (hpows : powsMul.length = k - 1) (i' : Fin m) (ci' : Fin ((sub i').tailDim)) :
    let rightTail := (List.range subw.tailDim).map fun c => ops.norm (row.getD (c + 1) ops.zero)
    let after := totalSubTail - off - subw.tailDim
    let outRow := ops.norm (row.getD 0 ops.zero) ::
      (powsMul ++ List.replicate off ops.zero ++ rightTail ++ List.replicate after ops.zero)
    let cs : Fin (∑ x : Fin m, (sub x).tailDim) := finSigmaFinEquiv ⟨i', ci'⟩
    toRing (outRow.getD (Fin.succ (finSumFinEquiv (Sum.inr cs :
        Fin (k - 1) ⊕ Fin (∑ x : Fin m, (sub x).tailDim)))).val ops.zero) =
      (MonotoneSpanProgram.thresholdCompose k ptsR sub).matrix p
        (MonotoneSpanProgram.composeRowEquiv k ptsR sub p ⟨i, ri⟩)
        (Fin.succ (MonotoneSpanProgram.composeTailEquiv k ptsR sub (Sum.inr ⟨i', ci'⟩))) := by
  intro rightTail after outRow cs
  have htail_i := hw.tailDim_eq
  have hrt : rightTail.length = subw.tailDim := by simp [rightTail]
  have hcs_eq : (cs : ℕ) = Cslib.Packing.offset (fun x => (sub x).tailDim) id i' + ci'.val := by
    simp only [cs, finSigmaFinEquiv_apply, Cslib.Packing.offset_id_eq_sum]
  simp only [outRow, Fin.val_succ, finSumFinEquiv_apply_right, Fin.val_natAdd, List.getD_cons_succ,
    List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by omega),
    show (k - 1) + (cs : ℕ) - powsMul.length = (cs : ℕ) by omega,
    MonotoneSpanProgram.thresholdCompose_matrix_succ_inr]
  rcases lt_trichotomy i' i with hlt | rfl | hgt
  · have hcs_off : (cs : ℕ) < off := by
      have := Cslib.Packing.offset_add_le_offset (fun x => (sub x).tailDim) id hlt
      omega
    rw [List.getD_append _ _ _ _ (by simpa), List.getD_replicate _ hcs_off, h.toRing_zero,
      dite_eq_right hlt.ne]
  · rw [List.getD_append_right _ _ _ _ (List.length_replicate.symm ▸ (by omega : off ≤ (cs : ℕ))),
      List.length_replicate, show (cs : ℕ) - off = ci'.val by omega,
      List.getD_append _ _ _ _ (by simp [hrt, htail_i, ci'.isLt]), List.getD_map_range _ _
      (by omega), h.toRing_norm, hrow, ← Fin.val_succ ci', hw.entry_eq p ri ci'.succ,
      dite_eq_left rfl]
    rfl
  · have hcs_lt : (cs : ℕ) < totalSubTail := htotal.symm ▸ cs.isLt
    have hcs_ge : off + subw.tailDim ≤ (cs : ℕ) := by
      have := Cslib.Packing.offset_add_le_offset (fun x => (sub x).tailDim) id hgt
      omega
    rw [List.getD_append_right _ _ _ _ ((List.length_replicate (n := off) (a := ops.zero)).symm ▸
      (Nat.le_add_right _ _).trans hcs_ge), List.length_replicate,
      List.getD_append_right _ _ _ _ (hrt ▸ Nat.le_sub_of_add_le' hcs_ge), hrt,
      List.getD_replicate _ (by omega), h.toRing_zero, dite_eq_right hgt.ne']

private theorem representsMSP_thresholdComposeWord {α : Type} {R : Type*} [CommRing R]
    {ops : FieldOps α} {toRing : α → R} {N m : ℕ} (h : ops.RingLawful toRing)
    (k : ℕ) (pts : List α) (ptsR : Fin m → R)
    (hpts : ∀ i : Fin m, toRing (pts.getD i.val ops.zero) = ptsR i)
    (subs : List (WordMSP α)) (sub : Fin m → MonotoneSpanProgram R (Fin N))
    (hsubs_len : subs.length = m)
    (hsubs : ∀ i : Fin m, RepresentsMSP ops toRing (subs.getD i.val ⟨0, []⟩) (sub i)) :
    RepresentsMSP ops toRing (thresholdComposeWord ops N k pts subs)
      (MonotoneSpanProgram.thresholdCompose k ptsR sub) := by
  let subTails := subs.map WordMSP.tailDim
  have hsubTails : subTails = List.ofFn (fun x : Fin m => (sub x).tailDim) :=
    List.ext_getElem (by simp [subTails, hsubs_len]) fun idx hidx _ => by
      have hidx' : idx < m := by simpa [subTails, hsubs_len] using hidx
      rw [List.getElem_map, List.getElem_ofFn, ← List.getD_eq_getElem subs ⟨0, []⟩
        (hsubs_len.symm ▸ hidx'), (hsubs ⟨idx, hidx'⟩).tailDim_eq]
  have htotal : subTails.sum = ∑ x : Fin m, (sub x).tailDim := hsubTails ▸ List.sum_ofFn
  let blocks (p : Fin N) := subs.zipIdx.map fun sm => (sm.1.partyRows.getD p.val []).map
    (thresholdComposeRow ops k pts subTails.partialSums.dropLast subTails.sum sm.2 sm.1)
  have hblocks_len (p : Fin N) : (blocks p).length = m := by simp [blocks, hsubs_len]
  have hblocks_row (p : Fin N) (i : Fin m) :
      ((blocks p)[i.val]'((hblocks_len p).symm ▸ i.isLt)).length = (sub i).rowDim p := by
    simp only [blocks, List.getElem_map, List.getElem_zipIdx, List.length_map]
    rw [← List.getD_eq_getElem subs ⟨0, []⟩ (i.isLt.trans_eq hsubs_len.symm)]
    exact (hsubs i).rowDim_eq p
  have hparty (p : Fin N) : (thresholdComposeWord ops N k pts subs).partyRows.getD p.val [] =
      (blocks p).flatten := by
    rw [thresholdComposeWord, List.getD_map_range _ _ p.isLt, List.flatten_eq_flatMap,
      List.flatMap_map]
    rfl
  refine ⟨by simp [thresholdComposeWord], by simpa [thresholdComposeWord,
      MonotoneSpanProgram.thresholdCompose] using congrArg ((k - 1) + ·) htotal,
    fun p => by
      rw [hparty p, List.length_flatten]
      simpa [MonotoneSpanProgram.thresholdCompose, ← List.sum_ofFn] using congrArg List.sum
        (List.ext_getElem (by simp [hblocks_len p]) fun i hi _ => by
          simpa [List.getElem_ofFn] using hblocks_row p ⟨i, by simpa [hblocks_len p] using hi⟩),
    fun p r c => ?_⟩
  obtain ⟨⟨i, ri⟩, rfl⟩ := (MonotoneSpanProgram.composeRowEquiv k ptsR sub p).surjective r
  obtain ⟨hlt₁, _, heq⟩ := Cslib.ForMathlib.List.getElem_flatten_of_finSigmaFinEquiv _
    (hblocks_len p) (hblocks_row p) ⟨i, ri⟩
  have hsub_at : subs[i.val]'(i.isLt.trans_eq hsubs_len.symm) = subs.getD i.val ⟨0, []⟩ :=
    (List.getD_eq_getElem subs ⟨0, []⟩ _).symm
  rw [hparty p, show (MonotoneSpanProgram.composeRowEquiv k ptsR sub p ⟨i, ri⟩ : ℕ) =
    (finSigmaFinEquiv (n := fun x : Fin m => (sub x).rowDim p) ⟨i, ri⟩ : ℕ) from rfl,
    List.getD_eq_getElem _ _ hlt₁, heq]
  simp only [blocks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, thresholdComposeRow]
  rw [← List.getD_eq_getElem _ [] (hsub_at ▸ ((hsubs i).rowDim_eq p).symm ▸ ri.isLt), hsub_at]
  have h0_eq : toRing ((((subs.getD i.val ⟨0, []⟩).partyRows.getD p.val []).getD ri.val []).getD 0
      ops.zero) = (sub i).matrix p ri 0 := (hsubs i).entry_eq p ri 0
  refine Fin.cases (by rw [Fin.val_zero, List.getD_cons_zero, h.toRing_norm, h0_eq,
      MonotoneSpanProgram.thresholdCompose_matrix_zero]) (fun ct => ?_) c
  obtain ⟨j | ⟨i', ci'⟩, rfl⟩ := (MonotoneSpanProgram.composeTailEquiv k ptsR sub).surjective ct
  · simp only [Fin.val_succ, show (MonotoneSpanProgram.composeTailEquiv k ptsR sub
      (Sum.inl j) : ℕ) = j.val from rfl, List.getD_cons_succ, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by simp [j.isLt]), List.map_map, Function.comp_def,
      List.getD_map_range _ _ j.isLt, h.toRing_mul, h.toRing_pow, hpts i, h0_eq]
    exact (MonotoneSpanProgram.thresholdCompose_matrix_succ_inl k ptsR sub p i ri j).symm
  · exact thresholdComposeWord_entry_inr h k ptsR (hsubs i)
      (subTails.partialSums.dropLast.getD i.val 0) subTails.sum (by
        rw [hsubTails, Cslib.ForMathlib.List.partialSums_dropLast_ofFn,
          List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
        exact (Cslib.Packing.offset_id_eq_sum (fun x => (sub x).tailDim) i).symm)
      htotal _ rfl _ (by simp) i' ci'

private theorem compileThresholdWordRec_toNat_representsMSP {α : Type} {R : Type*} [CommRing R]
    {ops : FieldOps α} {toRing : α → R} {N n : ℕ} (h : ops.RingLawful toRing)
    (pts : List α) (ptsR : Fin n → R)
    (hpts : ∀ i : Fin n, toRing (pts.getD i.val ops.zero) = ptsR i)
    (φ : ThresholdFormula (Fin N)) (hφ : φ.maxFanin ≤ n) :
    RepresentsMSP ops toRing (compileThresholdWordRec ops N pts φ.toNat)
      (φ.toMonotoneSpanProgram ptsR hφ) := by
  induction φ using ThresholdFormula.recOn' with
  | leaf p =>
    unfold ThresholdFormula.toNat compileThresholdWordRec ThresholdFormula.toMonotoneSpanProgram
    exact representsMSP_ofPartyWord h p
  | threshold k args ih =>
    unfold ThresholdFormula.toNat compileThresholdWordRec ThresholdFormula.toMonotoneSpanProgram
    refine representsMSP_thresholdComposeWord h k pts _
      (fun i => hpts (Fin.castLE ((le_max_left _ _).trans hφ) i)) _ _ (by simp) fun i => ?_
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_map,
      ThresholdFormula.compileList_apply]
    exact ih args[i.val] (List.getElem_mem i.isLt)
      (((ThresholdFormula.maxFanin_le_of_mem_maxFaninList (List.getElem_mem i.isLt)).trans
        (le_max_right _ _)).trans hφ)

/-- Uniform correctness of `compileThresholdWord` (intermediate step toward [BonehShoup2023],
Theorem 22.16, pp. 982–983; #5684): over any ring-lawful `ops`, `compileThresholdWord ops N φ.toNat`
represents `φ.toMonotoneSpanProgram (fun i => toRing (ops.node (i + 1))) le_rfl`. -/
theorem representsMSP_compileThresholdWord {α : Type} {R : Type*} [CommRing R]
    {ops : FieldOps α} {toRing : α → R} {N : ℕ} (h : ops.RingLawful toRing)
    (φ : ThresholdFormula (Fin N)) :
    RepresentsMSP ops toRing (compileThresholdWord ops N φ.toNat)
      (φ.toMonotoneSpanProgram (fun i : Fin φ.maxFanin => toRing (ops.node (i.val + 1)))
        le_rfl) := by
  have hmax : φ.toNat.maxFanin = φ.maxFanin := by
    induction φ using ThresholdFormula.recOn' with
    | leaf _ => simp [ThresholdFormula.toNat, ThresholdFormula.maxFanin]
    | threshold k args ih =>
      have hl : ThresholdFormula.maxFaninList (args.map ThresholdFormula.toNat) =
          ThresholdFormula.maxFaninList args := by
        induction args with
        | nil => rfl
        | cons c cs ihcs =>
          simp only [List.map_cons, ThresholdFormula.maxFaninList, ih c (by simp),
            ihcs (fun x hx => ih x (by simp [hx]))]
      simp [ThresholdFormula.toNat, ThresholdFormula.maxFanin, hl]
  rw [compileThresholdWord_eq_rec, hmax]
  refine compileThresholdWordRec_toNat_representsMSP h _ _
    (fun i => by rw [List.getD_map_range _ _ i.isLt]) φ le_rfl

/-- Per-party share row count (intermediate step toward [BonehShoup2023], Theorem 22.16,
pp. 982–983): party `p` receives exactly `φ.leafCountOf p` rows in `compileThresholdWord`. -/
theorem rowDim_compileThresholdWord {α : Type} (ops : FieldOps α) {N : ℕ}
    (φ : ThresholdFormula (Fin N)) (p : Fin N) :
    ((compileThresholdWord ops N φ.toNat).partyRows.getD p.val []).length = φ.leafCountOf p := by
  have htriv : ops.RingLawful (fun _ => (0 : ZMod 1)) := by
    constructor <;> intros <;> exact Subsingleton.elim _ _
  exact ((representsMSP_compileThresholdWord htriv φ).rowDim_eq p).trans
    (ThresholdFormula.rowDim_toMonotoneSpanProgram _ φ le_rfl p)

/-- Total row count (intermediate step toward [BonehShoup2023], Theorem 22.16, pp. 982–983):
the compiled program has total row count `φ.leafCount`. -/
theorem sum_rowDim_compileThresholdWord {α : Type} (ops : FieldOps α) {N : ℕ}
    (φ : ThresholdFormula (Fin N)) :
    ∑ p : Fin N, ((compileThresholdWord ops N φ.toNat).partyRows.getD p.val []).length =
      φ.leafCount := by
  simp_rw [rowDim_compileThresholdWord ops φ]
  exact φ.sum_leafCountOf

/-- Column bound (intermediate step toward [BonehShoup2023], Theorem 22.16, pp. 982–983): for
every valid `φ`, `compileThresholdWord` has at most `φ.leafCount` columns. -/
theorem tailDim_compileThresholdWord_add_one_le {α : Type} (ops : FieldOps α) {N : ℕ}
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) :
    (compileThresholdWord ops N φ.toNat).tailDim + 1 ≤ φ.leafCount := by
  have htriv : ops.RingLawful (fun _ => (0 : ZMod 1)) := by
    constructor <;> intros <;> exact Subsingleton.elim _ _
  exact (congrArg (· + 1) (representsMSP_compileThresholdWord htriv φ).tailDim_eq).trans_le
    (ThresholdFormula.tailDim_toMonotoneSpanProgram_add_one_le _ φ hvalid le_rfl)

private theorem accepts_toMonotoneSpanProgram_node_iff {α : Type} {F : Type*} [Field F]
    {ops : FieldOps α} {toField : α → F} {q N : ℕ} (h : ops.Lawful toField q)
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) (hq : φ.maxFanin < q)
    (s : Finset (Fin N)) :
    (φ.toMonotoneSpanProgram (fun i : Fin φ.maxFanin => toField (ops.node (i.val + 1)))
      le_rfl).Accepts s ↔ φ.eval s = true := by
  let ptsF : Fin φ.maxFanin → F := fun i => toField (ops.node (i.val + 1))
  have hinj : Function.Injective ptsF := fun i j hij => by
    have hi : i.val + 1 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    have hj : j.val + 1 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    exact Fin.ext (Nat.succ.inj (h.node_injOn hi hj hij))
  have hnz : ∀ i : Fin φ.maxFanin, ptsF i ≠ 0 := fun i hi0 => by
    have hi : i.val + 1 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    have h0 : 0 ∈ Finset.range q := Finset.mem_range.2 (by omega)
    have heq := h.node_injOn hi h0 (hi0.trans h.toField_node_zero.symm)
    omega
  exact ThresholdFormula.accepts_toMonotoneSpanProgram_iff hinj hnz φ hvalid le_rfl s

private lemma entry_closure_compilePostorderStep {α : Type} (ops : FieldOps α) (numParties : ℕ)
    (pts : List α) {P : α → Prop} (h0 : P ops.zero) (h1 : P ops.one)
    (hnorm : ∀ a, P (ops.norm a)) (hmul : ∀ a b, P (ops.mul a b))
    {stk : List (WordMSP α)}
    (hstk : ∀ w ∈ stk, ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, P v)
    (tok : FormulaToken) :
    ∀ w ∈ compilePostorderStep ops numParties pts stk tok,
      ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, P v := by
  intro w hw mat hmat row hrow v hv
  by_cases hgate : tok.isGate
  · simp only [compilePostorderStep, hgate, ↓reduceIte, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rcases List.mem_map.1 hmat with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.1 hrow with ⟨⟨_, _⟩, _, hr'⟩
      rcases List.mem_map.1 hr' with ⟨_, _, rfl⟩
      dsimp only [thresholdComposeRow] at hv
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hv
      rcases hv with rfl | (((⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩) <;>
        first | exact hmul _ _ | exact hnorm _ | exact h0
    · exact hstk w (List.mem_of_mem_drop hw) mat hmat row hrow v hv
  · simp only [compilePostorderStep, hgate, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rcases List.mem_map.1 hmat with ⟨_, _, rfl⟩
      split_ifs at hrow <;> simp_all [ofPartyWord]
    · exact hstk w hw mat hmat row hrow v hv

/-- Every matrix entry produced by `compileThresholdWord (FieldOps.zmodBinOps q)` is `< q`. -/
theorem allLt_compileThresholdWord {q N : ℕ} (hq : 0 < q) (φ : ThresholdFormula ℕ) :
    (compileThresholdWord (FieldOps.zmodBinOps q) N φ).AllLt q := by
  let pts := (List.range φ.maxFanin).map fun i => (FieldOps.zmodBinOps q).node (i + 1)
  have hstk : ∀ w ∈ compilePostorder (FieldOps.zmodBinOps q) N pts φ.toPostorder, w.AllLt q :=
    φ.toPostorder.foldlRecOn (motive := fun stk : List (WordMSP ℕ) => ∀ w ∈ stk, w.AllLt q) _
      (fun _ hw => by cases hw)
      (fun _ hrec tok _ => entry_closure_compilePostorderStep (FieldOps.zmodBinOps q) N pts
        (P := (· < q)) (FieldOps.zmodBinOps_zero_lt hq) (FieldOps.zmodBinOps_one_lt hq)
        (fun a => FieldOps.zmodBinOps_norm_lt hq a)
        (fun a b => FieldOps.zmodBinOps_mul_lt hq a b) hrec tok)
  dsimp only [compileThresholdWord]
  cases hl : compilePostorder (FieldOps.zmodBinOps q) N pts φ.toPostorder with
  | nil => simp [WordMSP.AllLt]
  | cons w ws => exact hstk w (by simp [hl])

end ThresholdFormulaCorrectness

section ThresholdFormulaPolyTime

open ComputableInPolyTime

/-- Uniform polynomial-time exposure of `ThresholdFormula.toPostorder` under
`encThresholdFormula`. -/
@[fun_prop]
theorem computableInPolyTime_toPostorder {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → ThresholdFormula ℕ} (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime (fun x => (φ x).toPostorder) encIn (encList encFormulaToken) :=
  (of_eq (f := ThresholdFormula.toPostorder) (encIn := encThresholdFormula)
    (encOut := encList encFormulaToken) fun _ => rfl).comp hφ

/-- Uniform polynomial-time computation of `ThresholdFormula.maxFanin`. -/
@[fun_prop]
theorem computableInPolyTime_maxFanin {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → ThresholdFormula ℕ} (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime (fun x => (φ x).maxFanin) encIn encUnary := by
  have htok := computableInPolyTime_toPostorder hφ
  let B (x : γ) := (encList encFormulaToken (φ x).toPostorder).length + 1
  have hB : PolyBounded (fun x => (encIn x).length) B := htok.polyBounded_length.add (.const 1)
  have hfold := (foldlWith_spec (encA := encFormulaToken) (encL := encList encFormulaToken)
    (encB := encUnary) (encP := encUnary) (par := fun _ => (0 : ℕ))
    (list := fun x => (φ x).toPostorder) (init := fun _ => 0)
    (step := fun _ acc tok => max acc (if tok.isGate then tok.arg2 else 0))
    (const 0) htok (const 0) (by realize_ppt)
    (fun x _ acc => acc ≤ (encList encFormulaToken (φ x).toPostorder).length)
    (fun _ => Nat.zero_le _)
    (fun x _ acc tok hpref hacc => by
      refine max_le hacc ?_
      have htok_le := SizedListEncoding.length_elem_le (encA := encFormulaToken)
        (encL := encList encFormulaToken) (φ x).toPostorder tok (hpref.mem (by simp))
      have harg_le : tok.arg2 ≤ (encFormulaToken tok).length := by
        enc_len [encFormulaToken_apply, encFormulaTokenFields, encProd_apply, encUnary_apply,
          encBool_apply]
      by_cases hg : tok.isGate
      · simp only [hg, ↓reduceIte]
        exact harg_le.trans htok_le
      · simp [hg])
    (size := B) hB fun x _ acc _ hacc => by
      dsimp only [B]
      enc_len).1
  simpa only [ThresholdFormula.toPostorder_foldl_maxFanin] using hfold

@[local fun_prop]
private theorem computableInPolyTime_ofPartyWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties p : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => ofPartyWord (ops (s x)) (numParties x) (p x))
      encIn (encWordMSP α encα) := by
  have _ := h.one hs
  unfold ofPartyWord
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_thresholdComposeWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties k : γ → ℕ} {pts : γ → List α} {subs : γ → List (WordMSP α)}
    (hs : ComputableInPolyTime s encIn encπ) (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (hsubs : ComputableInPolyTime subs encIn (encList (encWordMSP α encα))) :
    ComputableInPolyTime
      (fun x => thresholdComposeWord (ops (s x)) (numParties x) (k x) (pts x) (subs x))
      encIn (encWordMSP α encα) := by
  let E₁ := encProd encIn encUnary
  let E₂ := encProd E₁ (encProd (encWordMSP α encα) encUnary)
  let E₄ := encProd E₂ (encList encα)
  let s₂ : (γ × ℕ) × WordMSP α × ℕ → π := fun p => s p.1.1
  let s₄ : ((γ × ℕ) × WordMSP α × ℕ) × List α → π := fun p => s p.1.1.1
  have hs₂ : ComputableInPolyTime s₂ E₂ encπ := hs.comp ((fst _ _).comp (fst _ _))
  have hs₄ : ComputableInPolyTime s₄ E₄ encπ := hs₂.comp (fst _ _)
  have ha₄ := listGetD_dyn (snd E₂ (encList encα)) (const 0) (h.zero hs₄)
  have hpows := listTabulate (g := fun (p : (γ × ℕ) × WordMSP α × ℕ) j =>
      (ops (s₂ p)).pow ((pts p.1.1).getD p.2.2 (ops (s₂ p)).zero) (j + 1))
    (unary_sub' (hk.comp ((fst _ _).comp (fst _ _))) (const 1))
    (h.pow (hs₂.comp (fst _ _)) (listGetD_dyn (hpts.comp ((fst _ _).comp ((fst _ _).comp
      (fst _ _)))) ((snd _ _).comp ((snd _ _).comp (fst _ _))) (h.zero (hs₂.comp (fst _ _))))
      (unary_to_binary.comp (unary_add.comp ((snd _ _).prod (const 1)))))
  have hpows_mul := mapWithInput (f := fun (p : ((γ × ℕ) × WordMSP α × ℕ) × List α) (pv : α) =>
      (ops (s₄ p)).mul (p.2.getD 0 (ops (s₄ p)).zero) pv)
    (hpows.comp (fst E₂ (encList encα))) (h.mul (hs₄.comp (fst _ _)) (ha₄.comp (fst _ _)) (snd _ _))
  have htd₄ : ComputableInPolyTime (fun p : ((γ × ℕ) × WordMSP α × ℕ) × List α =>
      p.1.2.1.tailDim) E₄ encUnary := by
    dsimp only [E₄, E₂, E₁]
    realize_ppt
  have hright := listTabulate (g := fun (p : ((γ × ℕ) × WordMSP α × ℕ) × List α) c =>
      (ops (s₄ p)).norm (p.2.getD (c + 1) (ops (s₄ p)).zero)) htd₄
    (h.norm (hs₄.comp (fst _ _)) (listGetD_dyn ((snd _ _).comp (fst _ _))
      (unary_add.comp ((snd _ _).prod (const 1))) (h.zero (hs₄.comp (fst _ _)))))
  have hrep1 : ComputableInPolyTime (fun p : ((γ × ℕ) × WordMSP α × ℕ) × List α =>
      ((subs p.1.1.1).map WordMSP.tailDim).partialSums.dropLast.getD p.1.2.2 0) E₄ encUnary := by
    dsimp only [E₄, E₂, E₁]
    realize_ppt
  have hrep2 : ComputableInPolyTime (fun p : ((γ × ℕ) × WordMSP α × ℕ) × List α =>
      ((subs p.1.1.1).map WordMSP.tailDim).sum -
        ((subs p.1.1.1).map WordMSP.tailDim).partialSums.dropLast.getD p.1.2.2 0 -
        p.1.2.1.tailDim) E₄ encUnary := by
    dsimp only [E₄, E₂, E₁]
    realize_ppt
  have hpr₂ : ComputableInPolyTime (fun p : (γ × ℕ) × WordMSP α × ℕ =>
      p.2.1.partyRows.getD p.1.2 []) E₂ (encList (encList encα)) := by
    dsimp only [E₂, E₁]
    realize_ppt
  let rowFn (p : γ × ℕ) (sm : WordMSP α × ℕ) : List α → List α :=
    thresholdComposeRow (ops (s p.1)) (k p.1) (pts p.1)
      ((subs p.1).map WordMSP.tailDim).partialSums.dropLast
      ((subs p.1).map WordMSP.tailDim).sum sm.2 sm.1
  have hz₄ := h.zero hs₄
  have hsm := mapWithInput (f := fun (q : (γ × ℕ) × WordMSP α × ℕ) => rowFn q.1 q.2) hpr₂
    ((ComputableInPolyTime.cons encα).comp ((h.norm hs₄ ha₄).prod ((listAppend encα).comp
      (((listAppend encα).comp (((listAppend encα).comp (hpows_mul.prod
      (ComputableInPolyTime.replicate hrep1 hz₄))).prod hright)).prod
      (ComputableInPolyTime.replicate hrep2 hz₄)))))
  have _ := listTabulate (g := fun x q => (subs x).zipIdx.flatMap fun sm => (sm.1.partyRows.getD
      q []).map (rowFn (x, q) sm)) hnum (flatMapWithInput (f := fun (p : γ × ℕ)
      (sm : WordMSP α × ℕ) => (sm.1.partyRows.getD p.2 []).map (rowFn p sm))
      ((ComputableInPolyTime.zipIdx (encWordMSP α encα)).comp (hsubs.comp (fst _ _))) hsm)
  unfold thresholdComposeWord
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_compilePostorderStep {π α γ : Type}
    {ops : π → FieldOps α} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {pts : γ → List α}
    {stk : γ → List (WordMSP α)} {tok : γ → FormulaToken}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (hstk : ComputableInPolyTime stk encIn (encList (encWordMSP α encα)))
    (htok : ComputableInPolyTime tok encIn encFormulaToken) :
    ComputableInPolyTime
      (fun x => compilePostorderStep (ops (s x)) (numParties x) (pts x) (stk x) (tok x))
      encIn (encList (encWordMSP α encα)) := by
  have _ := computableInPolyTime_thresholdComposeWord h hs hnum
    (k := fun x => (tok x).arg1) (subs := fun x => ((stk x).take (tok x).arg2).reverse)
    (by realize_ppt) hpts (by realize_ppt)
  have _ := computableInPolyTime_ofPartyWord h hs hnum (p := fun x => (tok x).arg1) (by realize_ppt)
  unfold compilePostorderStep
  realize_ppt

private lemma length_encWordMSP_le {α : Type} (encα : α ↪ List Bool) (w : WordMSP α)
    {N R C T B : ℕ} (hN : w.partyRows.length ≤ N) (hT : w.tailDim ≤ T)
    (hR : ∀ mat ∈ w.partyRows, mat.length ≤ R)
    (hC : ∀ mat ∈ w.partyRows, ∀ row ∈ mat, row.length ≤ C)
    (hB : ∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, (encα v).length ≤ B) :
    (encWordMSP α encα w).length ≤
      2 * (T + 1) + 1 + N * (2 * (R * (2 * (C * (2 * B + 1)) + 1)) + 1) := by
  have hrows : (encList (encList (encList encα)) w.partyRows).length ≤
      N * (2 * (R * (2 * (C * (2 * B + 1)) + 1)) + 1) := by
    refine (length_encList_le (encList (encList encα)) w.partyRows fun mat hmat => ?_).trans
      (Nat.mul_le_mul_right _ hN)
    refine (length_encList_le (encList encα) mat fun row hrow => ?_).trans
      (Nat.mul_le_mul_right _ (hR mat hmat))
    exact (length_encList_le encα row (hB mat hmat row hrow)).trans
      (Nat.mul_le_mul_right _ (hC mat hmat row hrow))
  rw [encWordMSP_apply]
  change (encProd encUnary (encList (encList (encList encα))) (w.tailDim, w.partyRows)).length ≤ _
  enc_len

private def WordInv {α : Type} (encα : α ↪ List Bool) (numParties B : ℕ) (w : WordMSP α) : Prop :=
  w.partyRows.length = numParties ∧
  (∀ mat ∈ w.partyRows, ∀ row ∈ mat, row.length = w.tailDim + 1) ∧
  (∀ mat ∈ w.partyRows, ∀ row ∈ mat, ∀ v ∈ row, (encα v).length ≤ B)

private def PostorderInv {α : Type} (encα : α ↪ List Bool) (numParties B : ℕ)
    (pref : List FormulaToken) (stk : List (WordMSP α)) : Prop :=
  stk.length ≤ pref.length ∧
  ((stk.map fun w => (w.partyRows.map List.length).sum).sum ≤ pref.length) ∧
  ((stk.map WordMSP.tailDim).sum ≤
    (pref.map fun tok => if tok.isGate then tok.arg1 else 0).sum) ∧
  ∀ w ∈ stk, WordInv encα numParties B w

private lemma totalRows_ofPartyWord_le_one {α : Type} (ops : FieldOps α) (numParties p : ℕ) :
    ((ofPartyWord ops numParties p).partyRows.map List.length).sum ≤ 1 := by
  have hsum : ((List.range numParties).map fun q => if q = p then 1 else 0).sum ≤ 1 := by
    rw [List.sum_map_range, Finset.sum_boole]
    exact Nat.cast_id _ ▸ Finset.card_le_one.2 fun a ha b hb => Fin.ext (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      omega)
  simpa [ofPartyWord, List.map_map, Function.comp_def, apply_ite List.length] using hsum

private lemma totalRows_thresholdComposeWord {α : Type} (ops : FieldOps α) (numParties k : ℕ)
    (pts : List α) (subs : List (WordMSP α)) (hsubs : ∀ w ∈ subs, w.partyRows.length = numParties) :
    ((thresholdComposeWord ops numParties k pts subs).partyRows.map List.length).sum =
      (subs.map fun w => (w.partyRows.map List.length).sum).sum := by
  have hlen_sum (ws : List (WordMSP α)) (hws : ∀ w ∈ ws, w.partyRows.length = numParties) :
      List.sum ((List.range numParties).map fun q =>
        (ws.map fun w => (w.partyRows.getD q []).length).sum) =
        (ws.map fun w => (w.partyRows.map List.length).sum).sum := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons, List.sum_map_add,
        ih (fun x hx => hws x (by simp [hx]))]
      exact congrArg (· + _) (congrArg List.sum (List.ext_getElem (by simp [hws w (by simp)])
        fun q _ hx => by simp [List.getElem?_eq_getElem (l := w.partyRows) (by simpa using hx)]))
  rw [← hlen_sum subs hsubs, thresholdComposeWord, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun q _ => (List.length_flatMap).trans
    (congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by simp)))

private lemma postorderInv_step {α : Type} (ops : FieldOps α) (encα : α ↪ List Bool)
    {numParties B : ℕ} (h0 : (encα ops.zero).length ≤ B) (h1 : (encα ops.one).length ≤ B)
    (hnorm : ∀ a, (encα (ops.norm a)).length ≤ B)
    (hmul : ∀ a b, (encα (ops.mul a b)).length ≤ B) (pts : List α)
    {pref : List FormulaToken} {stk : List (WordMSP α)} {tok : FormulaToken}
    (hinv : PostorderInv encα numParties B pref stk) :
    PostorderInv encα numParties B (pref ++ [tok])
      (compilePostorderStep ops numParties pts stk tok) := by
  rcases hinv with ⟨hstk_len, htotal_rows, htail_sum, hword⟩
  have hmem := entry_closure_compilePostorderStep ops numParties pts h0 h1 hnorm hmul
    (fun u hu => (hword u hu).2.2) tok
  by_cases hgate : tok.isGate
  · let w := thresholdComposeWord ops numParties tok.arg1 pts (stk.take tok.arg2).reverse
    have hword_w : WordInv encα numParties B w := ⟨by simp [w, thresholdComposeWord],
      fun _ hm _ hr => length_thresholdComposeWord_row ops numParties tok.arg1 pts _ hm hr,
      hmem w (by simp [compilePostorderStep, hgate, w])⟩
    simp only [compilePostorderStep, hgate, ↓reduceIte]
    have hsplit (f : WordMSP α → ℕ) : ((stk.take tok.arg2).map f).sum +
        ((stk.drop tok.arg2).map f).sum = (stk.map f).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    have hrows_w := totalRows_thresholdComposeWord ops numParties tok.arg1 pts
      (stk.take tok.arg2).reverse
      fun u hu => (hword u (List.mem_of_mem_take (List.mem_reverse.1 hu))).1
    refine ⟨by simpa [List.length_drop, List.length_append] using
        Nat.add_le_add_right ((Nat.sub_le _ _).trans hstk_len) 1,
      by simpa [hrows_w, hsplit _] using htotal_rows.trans (Nat.le_succ _), ?_,
      List.forall_mem_cons.2 ⟨hword_w, fun u hu => hword u (List.mem_of_mem_drop hu)⟩⟩
    simp only [thresholdComposeWord, hgate, ↓reduceIte, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, List.map_reverse, List.sum_reverse]
    have := hsplit WordMSP.tailDim
    omega
  · have hword_p : WordInv encα numParties B (ofPartyWord ops numParties tok.arg1) :=
      ⟨by simp [ofPartyWord], fun _ hm _ hr => by
        rcases List.mem_map.1 hm with ⟨_, _, rfl⟩
        split_ifs at hr <;> simp_all [ofPartyWord],
      hmem _ (by simp [compilePostorderStep, hgate])⟩
    simp only [compilePostorderStep, hgate, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simpa [List.length_append] using Nat.add_le_add_right hstk_len 1, by
        simpa [List.length_append, add_comm] using Nat.add_le_add (totalRows_ofPartyWord_le_one
        _ _ _) htotal_rows, by simpa [Bool.eq_false_iff.2 hgate, ofPartyWord] using htail_sum,
      List.forall_mem_cons.2 ⟨hword_p, hword⟩⟩

private theorem computableInPolyTime_compilePostorder {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {pts : γ → List α} {tokens : γ → List FormulaToken}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hpts : ComputableInPolyTime pts encIn (encList encα))
    (htokens : ComputableInPolyTime tokens encIn (encList encFormulaToken)) :
    ComputableInPolyTime
      (fun x => compilePostorder (ops (s x)) (numParties x) (pts x) (tokens x))
      encIn (encList (encWordMSP α encα)) := by
  obtain ⟨B₀, hB₀, hnorm_le, _, _, hmul_le⟩ := h.elemBound
  let B (x : γ) := B₀ (s x) + (encα (ops (s x)).one).length + (encα (ops (s x)).zero).length
  have hB : PolyBounded (fun x => (encIn x).length) B := ((hB₀.comp
    hs.polyBounded_length).add (h.one hs).polyBounded_length).add (h.zero hs).polyBounded_length
  let T (x : γ) := (encList encFormulaToken (tokens x)).length
  have hT : PolyBounded (fun x => (encIn x).length) T := htokens.polyBounded_length
  have hN : PolyBounded (fun x => (encIn x).length) numParties := by
    simpa [encUnary_apply] using hnum.polyBounded_length
  have _ := computableInPolyTime_compilePostorderStep h (hs.comp ((fst _ _).comp (fst _ _)))
    (hnum.comp ((fst _ _).comp (fst _ _))) (hpts.comp ((fst _ _).comp (fst _ _)))
    ((snd _ _).comp (fst _ _)) (snd _ _)
  refine (foldlWith_spec (encA := encFormulaToken) (encL := encList encFormulaToken)
    (encB := encList (encWordMSP α encα)) (par := fun x => x) (list := tokens) (init := fun _ => [])
    (step := fun x stk tok => compilePostorderStep (ops (s x)) (numParties x) (pts x) stk tok) id'
    htokens (const []) (by realize_ppt) (fun x pref stk => PostorderInv encα (numParties x) (B x)
    pref stk) (fun _ => ⟨by simp, by simp, by simp, by simp⟩) (fun x _ _ _ _ hinv =>
    postorderInv_step (ops (s x)) encα (Nat.le_add_left _ _) ((Nat.le_add_left _ _).trans
    (Nat.le_add_right _ _)) (fun a => (hnorm_le (s x) a).trans ((Nat.le_add_right _ _).trans
    (Nat.le_add_right _ _))) (fun a b => (hmul_le (s x) a b).trans ((Nat.le_add_right _ _).trans
    (Nat.le_add_right _ _))) (pts x) hinv) (size := fun x => T x * (2 * (2 * (T x + 1) + 1 +
    numParties x * (2 * (T x * (2 * ((T x + 1) * (2 * B x + 1)) + 1)) + 1)) + 1)) (by growth_poly)
    (fun x pref stk hpre hinv => by
      rcases hinv with ⟨hstk_len, htotal_rows, htail_sum, hword⟩
      have hsub := length_encList_sublist encFormulaToken hpre.sublist
      have hlen_pre : pref.length ≤ T x := (length_le_length_encList _ pref).trans hsub
      have htail_pre : (pref.map fun tok => if tok.isGate then tok.arg1 else 0).sum ≤ T x :=
        (List.sum_le_sum fun tok _ => by
          have : tok.arg1 ≤ (encFormulaToken tok).length := by enc_len [encFormulaToken_apply,
            encFormulaTokenFields, encProd_apply, encUnary_apply, encBool_apply]
          split_ifs <;> omega).trans ((sum_length_le_length_encList _ pref).trans hsub)
      have htail_w (w : WordMSP α) (hw : w ∈ stk) : w.tailDim ≤ T x :=
        (List.le_sum_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩)).trans (htail_sum.trans htail_pre)
      refine (length_encList_le (encWordMSP α encα) stk fun w hw => length_encWordMSP_le encα w
        (hword w hw).1.le (htail_w w hw) (fun _ hm => ((List.le_sum_of_mem (List.mem_map.2
        ⟨_, hm, rfl⟩)).trans (List.le_sum_of_mem (List.mem_map.2 ⟨w, hw, rfl⟩))).trans
        (htotal_rows.trans hlen_pre)) (fun _ hm _ hr => (hword w hw).2.1 _ hm _ hr ▸
        Nat.add_le_add_right (htail_w w hw) 1) (hword w hw).2.2).trans (Nat.mul_le_mul_right _
        (hstk_len.trans hlen_pre)))).1

/-- Uniform polynomial-time threshold compilation certificate (intermediate step toward
[BonehShoup2023], Theorem 22.16, pp. 982–983; #5684): `compileThresholdWord` runs in uniform
polynomial time over any `FieldOps.IsPolyTime` carrier. -/
theorem computableInPolyTime_compileThresholdWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime (fun x => compileThresholdWord (ops (s x)) (numParties x) (φ x))
      encIn (encWordMSP α encα) := by
  have hpts := listTabulate (g := fun x i => (ops (s x)).node (i + 1))
    (computableInPolyTime_maxFanin hφ) (h.node (hs.comp (fst encIn encUnary))
    (unary_add.comp ((snd encIn encUnary).prod (const 1))))
  have _ :=
    computableInPolyTime_compilePostorder h hs hnum hpts (computableInPolyTime_toPostorder hφ)
  dsimp only [compileThresholdWord]
  realize_ppt

/-- Uniform binary polynomial-time threshold compilation certificate over `ZMod q`
(`FieldOps.zmodBinOps`). -/
@[fun_prop]
theorem computableInPolyTime_compileThresholdWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula) :
    ComputableInPolyTime
      (fun x => compileThresholdWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x))
      encIn (encWordMSP ℕ encNat) :=
  computableInPolyTime_compileThresholdWord FieldOps.zmodBinOps_isPolyTime hq hnum hφ

end ThresholdFormulaPolyTime

section ThresholdLSSSEndpoints

/-- Uniform strict-PPT sharing over `ZMod q` for a compiled `ThresholdFormula ℕ` (intermediate
step toward [BonehShoup2023], Theorem 22.16, pp. 982–983; #5684, with `2 * 2⁻ⁿ` statistical
privacy via `ProbComp.sampleModNat`). -/
noncomputable def thresholdShareWord (n q numParties : ℕ) (φ : ThresholdFormula ℕ)
    (secret : ℕ) : ProbComp (List (List ℕ)) :=
  linearShareWord n q (compileThresholdWord (FieldOps.zmodBinOps q) numParties φ) secret

/-- Deterministic polynomial-time combining over `ops` for a compiled `ThresholdFormula ℕ`
(intermediate step toward [BonehShoup2023], Theorem 22.16, pp. 982–983; #5684). -/
@[expose] def thresholdCombineWord {α : Type} [DecidableEq α] (ops : FieldOps α)
    (numParties : ℕ) (φ : ThresholdFormula ℕ) (coal : List ℕ) (shares : List (List α)) : α :=
  linearCombineWord ops (compileThresholdWord ops numParties φ) coal shares

/-- Compositional uniform strict-PPT threshold-formula sharing (intermediate step toward
[BonehShoup2023], Section 22.5, Definition 22.20 (p. 976), and Section 22.5.2 (Construction 22.2,
Theorems 22.13 and 22.16, pp. 978-983); #5684): `thresholdShareWord` runs in uniform strict PPT
over computed `n` (unary), `q` (binary), `numParties` (unary), `φ` (`encThresholdFormula`), and
`secret` (binary), achieving `2 * 2⁻ⁿ` statistical privacy under `φ.IsValid` and `φ.maxFanin < q`
rather than Definition 22.20 / Theorem 22.13's exact unauthorized-view equality. -/
@[fun_prop]
theorem isPPTOn_thresholdShareWord {γ : Type} {encIn : γ ↪ List Bool}
    {n q numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ} {secret : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hq : ComputableInPolyTime q encIn encNat)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula)
    (hsec : ComputableInPolyTime secret encIn encNat) :
    IsPPTOn encIn (encWordMatrix encNat)
      (fun x => thresholdShareWord (n x) (q x) (numParties x) (φ x) (secret x)) :=
  isPPTOn_linearShareWord hn hq (computableInPolyTime_compileThresholdWord_zmodBin hq hnum hφ) hsec

/-- Uniform polynomial-time threshold-formula combining (intermediate step toward [BonehShoup2023],
Theorem 22.16, pp. 982–983; #5684) over any `FieldOps.IsPolyTime`. -/
theorem computableInPolyTime_thresholdCombineWord {π α γ : Type} {ops : π → FieldOps α}
    {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool} [DecidableEq α]
    (h : FieldOps.IsPolyTime ops encπ encα)
    {s : γ → π} {numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    {coal : γ → List ℕ} {sh : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula)
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encα)) :
    ComputableInPolyTime
      (fun x => thresholdCombineWord (ops (s x)) (numParties x) (φ x) (coal x) (sh x))
      encIn encα :=
  computableInPolyTime_linearCombineWord h hs
    (computableInPolyTime_compileThresholdWord h hs hnum hφ) hcoal hsh

/-- Uniform binary polynomial-time threshold-formula combining over `ZMod q`. -/
@[fun_prop]
theorem computableInPolyTime_thresholdCombineWord_zmodBin {γ : Type} {encIn : γ ↪ List Bool}
    {q numParties : γ → ℕ} {φ : γ → ThresholdFormula ℕ}
    {coal : γ → List ℕ} {sh : γ → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encNat)
    (hnum : ComputableInPolyTime numParties encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encThresholdFormula)
    (hcoal : ComputableInPolyTime coal encIn (encList encNat))
    (hsh : ComputableInPolyTime sh encIn (encWordMatrix encNat)) :
    ComputableInPolyTime (fun x =>
        thresholdCombineWord (FieldOps.zmodBinOps (q x)) (numParties x) (φ x) (coal x) (sh x))
      encIn encNat :=
  computableInPolyTime_thresholdCombineWord FieldOps.zmodBinOps_isPolyTime hq hnum hφ hcoal hsh

/-- Intermediate statistical closeness step toward [BonehShoup2023], Theorems 22.13 and 22.16
(pp. 980, 982–983): for every prime `q` (`[Fact q.Prime]`), `thresholdShareWord` is within
total-variation distance `2⁻ⁿ` of `linearUniformAccessScheme` on the compiled monotone span
program (without requiring `φ.IsValid` or `φ.maxFanin < q`). -/
theorem closeTo_thresholdShareWord_linearUniformAccessScheme {n q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (secret : ℕ) :
    CloseTo
      (((linearUniformAccessScheme (φ.toMonotoneSpanProgram
          (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
          le_rfl)).shareDist
        (uniformOfFintype (LinearKey (φ.toMonotoneSpanProgram
          (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
          le_rfl)))
        (secret : ZMod q)).map
          (encodeShares (φ.toMonotoneSpanProgram
            (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
            le_rfl) ZMod.val))
      (ProbComp.eval (thresholdShareWord n q N φ.toNat secret)) ((2 : ℝ≥0∞)⁻¹ ^ n) :=
  closeTo_linearShareWord_linearUniformAccessScheme
    (representsMSP_compileThresholdWord (FieldOps.zmodBinOps_ringLawful (p := q)) φ) secret

/-- Intermediate statistical privacy step toward [BonehShoup2023], Section 22.5, Definition 22.20
(p. 976), and Section 22.5.2 (Construction 22.2, Theorems 22.13 and 22.16, pp. 978-983): for every
prime `q`, valid `φ` (`φ.IsValid`), `φ.maxFanin < q` (weakening Theorem 22.16's `q > φ.leafCount`),
and unauthorized coalition `φ.eval s ≠ true`, masked views of any two secrets are within
statistical distance `2 * 2⁻ⁿ` (rather than Definition 22.20 / Theorem 22.13's exact equality of
unauthorized-view distributions). -/
theorem closeTo_view_thresholdShareWord_of_not_authorized {n q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) (hq : φ.maxFanin < q)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hs : φ.eval s ≠ true) (m₀ m₁ : ℕ) :
    CloseTo
      ((ProbComp.eval (thresholdShareWord n q N φ.toNat m₀)).map (maskShares coal))
      ((ProbComp.eval (thresholdShareWord n q N φ.toNat m₁)).map (maskShares coal))
      (2 * (2 : ℝ≥0∞)⁻¹ ^ n) := by
  have hz := FieldOps.zmodBinOps_lawful (p := q)
  have hacc : ¬ (φ.toMonotoneSpanProgram
      (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
      le_rfl).Accepts s := by
    rw [accepts_toMonotoneSpanProgram_node_iff hz φ hvalid hq s]
    exact hs
  exact closeTo_view_linearShareWord_of_not_accepts
    (representsMSP_compileThresholdWord hz.toRingLawful φ) coal s hcoal hacc m₀ m₁

/-- End-to-end reconstruction correctness of threshold-formula sharing and combining (intermediate
step toward [BonehShoup2023], Theorems 22.13 and 22.16, pp. 980, 982–983): for every prime `q`,
valid `φ` with `φ.maxFanin < q` (weakening Theorem 22.16's `q > φ.leafCount`), and authorized
coalition `φ.eval s = true`, `thresholdCombineWord` recovers `secret % q`. -/
theorem thresholdCombineWord_thresholdShareWord_eq_mod {n q N : ℕ} [Fact q.Prime]
    (φ : ThresholdFormula (Fin N)) (hvalid : φ.IsValid) (hq : φ.maxFanin < q)
    (coal : List ℕ) (s : Finset (Fin N)) (hcoal : ∀ i : Fin N, i.val ∈ coal ↔ i ∈ s)
    (hs : φ.eval s = true) (secret : ℕ) {sh : List (List ℕ)}
    (hsh : sh ∈ (ProbComp.eval (thresholdShareWord n q N φ.toNat secret)).support) :
    thresholdCombineWord (FieldOps.zmodBinOps q) N φ.toNat coal sh = secret % q := by
  have hz := FieldOps.zmodBinOps_lawful (p := q)
  have hacc : (φ.toMonotoneSpanProgram
      (fun i : Fin φ.maxFanin => ((FieldOps.zmodBinOps q).node (i.val + 1) : ZMod q))
      le_rfl).Accepts s :=
    (accepts_toMonotoneSpanProgram_node_iff hz φ hvalid hq s).2 hs
  exact linearCombineWord_linearShareWord_eq_mod
    (representsMSP_compileThresholdWord hz.toRingLawful φ) coal s hcoal hacc secret hsh

end ThresholdLSSSEndpoints

end ThresholdFormulaCompiler

end Cslib.Crypto.Protocols.SecretSharing
