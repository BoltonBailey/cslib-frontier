/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.PolyThrBatchSpec
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate `MultiTapeTM` complexity step for batched `POLY_{𝔽₂} ∘ THR` column counting

This module provides an **intermediate algorithmic complexity step** toward `#16252`, proving the
deterministic native `MultiTapeTM` running-time and space bounds for `polyThrColumnCounts`
modeled after [ChenTalWang2026], Lemma 5.3 / Appendix A.4; it is an internal pipeline step, not a
standalone registered cited endpoint. It compiles an `n`-input `POLY_{𝔽₂} ∘ THR` circuit `(gs, P)`
and live-coordinate list `I ⊆ [n]` into a single `SymAndThrInstance` (`AND_2 ∘ THR`) in streaming
`linearPolyBox` time, evaluates its all-column count table with one call to
`SymAnd.computableInO_symAndThrCountList`, and reduces modulo `2 ^ (|I| + 1)`.

Crucially, the width parameter `polyThrBatchBaseW` depends only polynomially on `n`, `|I|`, the
encoded length of `gs`, `P.degree`, `log |P.terms|`, and the maximum encoded monomial length —
never linearly on `|P.terms|` — so that super-polynomial-size polynomials `P` of degree
`n^{1 - ε/6}` are handled in time linear in `polyThrBatchN` (which has degree `2|I| + 2` in
`|P.terms| + 1`).

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.encF2Poly`: binary-tape encoding of `F2Poly`.
* `Cslib.Circuits.Boolean.ChenTalWang.PolyThrBatchIn`, `.encPolyThrBatchIn`: input structure
  `(n, live, gates, poly)` and its binary-tape encoding (with unary `n`).
* `Cslib.Circuits.Boolean.ChenTalWang.polyThrBatchBaseW`, `.polyThrBatchN`,
  `.polyThrColumnCountsTime`, `.ethrPowStepN`, `.ethrPowStepW`: width, streaming count, step, and
  combined time/space envelopes.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrToEthrList_box`: `linearPolyBox`
  certificate for the `polyThrToEthrList` stage.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_ethrPowStep`: `linearPolyBox` certificate for
  one `ethrPowStep` power-accumulation step.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrAmpEthrs_box`: `linearPolyBox`
  certificate for the `polyThrAmpEthrs` amplification stage.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrBatchInst_box`: `linearPolyBox`
  certificate for compiling `polyThrBatchInst`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_polyThrColumnCounts`: unconditional native
  `MultiTapeTM` `ComputableInOWithOutput` certificate for `polyThrColumnCounts`.
* `Cslib.Circuits.Boolean.ChenTalWang.polyThrColumnCountsTime_le_of_regime`: simplification of
  `polyThrColumnCountsTime` in Williams's rectangular matrix-multiplication regime.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Lemma 5.3 & Appendix A.4][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Public input type and envelopes -/

/-- Input parameters `(n, live, gates, poly)` for batched `POLY_{𝔽₂} ∘ THR` column counting. -/
structure PolyThrBatchIn where
  /-- Ambient Boolean input dimension `n`. -/
  n : ℕ
  /-- Live variable index list `I ⊆ [n]`. -/
  live : List ℕ
  /-- Bottom integer LTF gates `gs`. -/
  gates : List IntLTFCode
  /-- Top `𝔽₂`-polynomial `P` over the bottom LTF gates. -/
  poly : F2Poly
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `F2Poly` as a framed list of framed binary variable-index lists. -/
enc_structure encF2Poly : F2Poly where
  terms : (encList (encList encNat))

/-- Binary-tape encoding of `PolyThrBatchIn` (unary `n`, binary `live`, `gates`, `poly`). -/
enc_structure encPolyThrBatchIn : PolyThrBatchIn where
  n : encUnary, live : (encList encNat), gates : (encList encIntLTFCode), poly : encF2Poly

/-- Polynomial-scale width parameter for `PolyThrBatchIn` (depends only logarithmically on
`p.poly.terms.length`). -/
@[expose] def polyThrBatchBaseW (p : PolyThrBatchIn) : ℕ :=
  p.n + (encList encNat p.live).length + (encList encIntLTFCode p.gates).length +
    p.poly.degree + p.poly.terms.length.size +
    listMax (fun mon => (encList encNat mon).length) p.poly.terms + 2

/-- Streaming list-size envelope for building `polyThrBatchInst`. -/
@[expose] def polyThrBatchN (p : PolyThrBatchIn) : ℕ :=
  (2 * p.live.length + 2) * 2 ^ (2 * p.live.length + 2) *
    (polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 2)

/-- Combined time and space envelope for `polyThrColumnCounts`. -/
@[expose] def polyThrColumnCountsTime (c : ℕ) (p : PolyThrBatchIn) : ℕ :=
  linearPolyBox (encPolyThrBatchIn p).length
    (polyThrBatchN p + 2 ^ (compIndices p.n p.live).length)
    (polyThrBatchBaseW p) c +
    symAndThrEvalTime c (polyThrBatchInst p.n p.live p.gates p.poly)

/-! ### 2. Internal structures, size bounds, and polynomial-time building blocks -/

private structure PolyThrStepElem where
  n : ℕ
  base : ℕ
  gates : List IntLTFCode
  remMon : List ℕ
  acc : IntLTFCode

private instance : Inhabited PolyThrStepElem := ⟨⟨0, 0, [], [], ⟨[], 0⟩⟩⟩

private enc_structure encPolyThrStepElem : PolyThrStepElem where
  n : encUnary, base : encNat, gates : (encList encIntLTFCode),
  remMon : (encList encNat), acc : encIntLTFCode

private structure PolyThrLiveIn where
  n : ℕ
  live : List ℕ

private instance : Inhabited PolyThrLiveIn := ⟨⟨0, []⟩⟩

private enc_structure encPolyThrLiveIn : PolyThrLiveIn where
  n : encUnary, live : (encList encNat)

private theorem le_succ_pow {x k : ℕ} (hk : k ≠ 0) : x ≤ (x + 1) ^ k :=
  (Nat.le_succ x).trans (Nat.le_self_pow hk _)

private theorem baseW_pow4_dom (B : ℕ) :
    B ≤ (B + 1) ^ 4 ∧ (B + 1) ^ 2 ≤ (B + 1) ^ 4 ∧ (B + 1) ^ 3 ≤ (B + 1) ^ 4 ∧
      B ^ 2 ≤ (B + 1) ^ 4 := by
  have hB2 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  exact ⟨le_succ_pow (by decide), hB2, Nat.pow_le_pow_right (Nat.succ_pos _) (by decide),
    (Nat.pow_le_pow_left (Nat.le_succ B) 2).trans hB2⟩

private theorem polyThrBatchBaseW_bounds (p : PolyThrBatchIn) :
    let B := polyThrBatchBaseW p
    p.n ≤ B ∧ p.live.length ≤ B ∧ p.gates.length ≤ B ∧ listMax ltfBits p.gates ≤ B ∧
    polyThrBaseBits p.n p.gates ≤ 20 * B ∧
    polyThrAmpBaseBits p.n p.gates p.poly.degree ≤ 25 * B ^ 2 := by
  intro B
  have hB2 : 2 ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have hn : p.n ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have hI : p.live.length ≤ B :=
    (length_le_length_encList encNat p.live).trans (by dsimp only [B, polyThrBatchBaseW]; omega)
  have hgs : p.gates.length ≤ B :=
    (length_le_length_encList encIntLTFCode p.gates).trans
      (by dsimp only [B, polyThrBatchBaseW]; omega)
  have hwb : listMax ltfBits p.gates ≤ B :=
    listMax_le fun g hg =>
      (ltfBits_le_encIntLTFCode g).trans (by
        have h1 : (encIntLTFCode g).length ≤ (encList encIntLTFCode p.gates).length :=
          (List.le_sum_of_mem
            (List.mem_map_of_mem (f := fun z => (encIntLTFCode z).length) hg)).trans
            (sum_length_le_length_encList encIntLTFCode p.gates)
        dsimp only [B, polyThrBatchBaseW]; omega)
  have hbase : polyThrBaseBits p.n p.gates ≤ 20 * B := by
    have := Nat.size_le_self (p.n + 4); unfold polyThrBaseBits; omega
  have hamp : polyThrAmpBaseBits p.n p.gates p.poly.degree ≤ 25 * B ^ 2 := by
    have hdeg : p.poly.degree ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
    have := Nat.size_le_self (p.n + 1)
    have := Nat.mul_le_mul hdeg hbase
    unfold polyThrAmpBaseBits; nlinarith
  exact ⟨hn, hI, hgs, hwb, hbase, hamp⟩

private theorem polyThrEsMaxLen_le_polyThrBatchN (p : PolyThrBatchIn) :
    polyThrEsMaxLen p.n p.gates p.poly ≤ polyThrBatchN p :=
  (le_succ_pow (by omega : 2 * p.live.length + 2 ≠ 0)).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.two_pow_pos _)))

private theorem size_polyThrBatchN_le (p : PolyThrBatchIn) :
    (polyThrBatchN p).size ≤ 64 * (polyThrBatchBaseW p + 1) ^ 3 := by
  set B := polyThrBatchBaseW p
  obtain ⟨hn, hI, _, hwb, _, _⟩ := polyThrBatchBaseW_bounds p
  have hdeg : p.poly.degree ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have htsz : p.poly.terms.length.size ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
  have hdor_sz : (dorMaxLen p.n p.gates + 1).size ≤ 4 * B + 10 := by
    have := Nat.size_add_le_max (dorMaxLen p.n p.gates) 1
    have : (dorMaxLen p.n p.gates).size ≤
        max (2 : ℕ).size (listMax ltfBits p.gates * ((p.n + 1) * (p.n + 2))).size + 1 :=
      Nat.size_add_le_max _ _
    have := Nat.size_mul_le (listMax ltfBits p.gates) ((p.n + 1) * (p.n + 2))
    have := Nat.size_mul_le (p.n + 1) (p.n + 2)
    have := (Nat.size_le_self _).trans hwb
    have : (p.n + 1).size ≤ B + 1 := (Nat.size_le_self _).trans (by omega)
    have : (p.n + 2).size ≤ B + 2 := (Nat.size_le_self _).trans (by omega)
    have : (2 : ℕ).size = 2 := by decide
    have : (1 : ℕ).size = 1 := by decide
    omega
  have hes_sz : (polyThrEsMaxLen p.n p.gates p.poly + 1).size ≤ 16 * (B + 1) ^ 2 := by
    have h1 := Nat.size_add_le_max (polyThrEsMaxLen p.n p.gates p.poly) 1
    have h2 := Nat.size_mul_le (p.poly.terms.length + 1)
      ((dorMaxLen p.n p.gates + 1) ^ p.poly.degree)
    have h3 := Nat.size_add_le_max p.poly.terms.length 1
    have h4 := Nat.size_pow_le (dorMaxLen p.n p.gates + 1) p.poly.degree
    have h5 : (1 : ℕ).size = 1 := by decide
    have h6 := Nat.mul_le_mul hdeg hdor_sz
    have h7 : B * (4 * B + 10) + B + 6 ≤ 16 * (B + 1) ^ 2 := by nlinarith
    unfold polyThrEsMaxLen at h1 ⊢
    omega
  have := Nat.size_mul_le ((2 * p.live.length + 2) * 2 ^ (2 * p.live.length + 2))
    ((polyThrEsMaxLen p.n p.gates p.poly + 1) ^ (2 * p.live.length + 2))
  have := Nat.size_mul_le (2 * p.live.length + 2) (2 ^ (2 * p.live.length + 2))
  have : (2 ^ (2 * p.live.length + 2)).size ≤ 2 * B + 3 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have : (2 * p.live.length + 2).size ≤ 2 * B + 2 := (Nat.size_le_self _).trans (by omega)
  have := Nat.size_pow_le (polyThrEsMaxLen p.n p.gates p.poly + 1) (2 * p.live.length + 2)
  have := Nat.mul_le_mul (by omega : 2 * p.live.length + 2 ≤ 2 * B + 2) hes_sz
  unfold polyThrBatchN; nlinarith

private theorem polyThrBatchIn_proj_box (W : PolyThrBatchIn → ℕ) :
    let N := polyThrBatchN
    ComputableInOWithOutput PolyThrBatchIn.n encPolyThrBatchIn encUnary
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1) ∧
    ComputableInOWithOutput PolyThrBatchIn.live encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1) ∧
    ComputableInOWithOutput PolyThrBatchIn.gates encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1) ∧
    ComputableInOWithOutput (fun p : PolyThrBatchIn => p.poly.terms) encPolyThrBatchIn
      (encList (encList encNat))
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (W p) 1) :=
  ⟨encPolyThrBatchIn_n_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    encPolyThrBatchIn_live_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    encPolyThrBatchIn_gates_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    (encF2Poly_terms_inO.comp_linear encPolyThrBatchIn_poly_inO).weaken
      BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base⟩

@[local fun_prop]
private theorem computableInPolyTime_zeroEthr :
    ComputableInPolyTime (fun n : ℕ => (⟨List.replicate n 0, 0⟩ : IntLTFCode))
      encUnary encIntLTFCode :=
  encIntLTFCode_mk_polyTime
    (ComputableInPolyTime.replicate id' (const (encOut := encIntBin) (0 : ℤ))) (const (0 : ℤ))

@[local fun_prop]
private theorem computableInPolyTime_polyThrBaseBits :
    ComputableInPolyTime (fun q : ℕ × List IntLTFCode => polyThrBaseBits q.1 q.2)
      encArityIntLTFList encUnary := by
  let encQ := encProd encUnary (encList encIntLTFCode)
  have hmax : ComputableInPolyTime (fun q : ℕ × List IntLTFCode => listMax ltfBits q.2)
      encQ encUnary :=
    ((unary_foldl_max 0).comp
      ((ComputableInPolyTime.map computableInPolyTime_ltfBits).comp (snd _ _))).of_enc_eq fun q =>
      congrArg encUnary (by
        dsimp only [Function.comp_def]; rw [List.foldl_map, foldl_max_eq_listMax, Nat.zero_max])
  have hsz : ComputableInPolyTime (fun q : ℕ × List IntLTFCode => (q.1 + 4).size) encQ encUnary :=
    binary_size.comp (unary_to_binary.comp (by polytime))
  exact unary_add' (unary_add' (unary_mul' (const 2) hmax) (unary_mul' (const 3) hsz)) (const 18)

@[local fun_prop]
private theorem computableInPolyTime_polyThrBase :
    ComputableInPolyTime (fun q : ℕ × List IntLTFCode => polyThrBase q.1 q.2)
      encArityIntLTFList encNat :=
  (binary_two_pow.comp computableInPolyTime_polyThrBaseBits).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_polyThrAmpBaseBits :
    ComputableInPolyTime
      (fun q : (ℕ × List IntLTFCode) × ℕ => polyThrAmpBaseBits q.1.1 q.1.2 q.2)
      (encProd encArityIntLTFList encUnary) encUnary := by
  have hsz : ComputableInPolyTime (fun q : (ℕ × List IntLTFCode) × ℕ => (q.1.1 + 1).size)
      (encProd encArityIntLTFList encUnary) encUnary :=
    binary_size.comp (unary_to_binary.comp (by polytime))
  have hbb := computableInPolyTime_polyThrBaseBits.comp (fst encArityIntLTFList encUnary)
  exact unary_add' (unary_add' hsz (unary_mul' (snd encArityIntLTFList encUnary) hbb)) (const 2)

@[local fun_prop]
private theorem computableInPolyTime_polyThrAmpBase :
    ComputableInPolyTime
      (fun q : (ℕ × List IntLTFCode) × ℕ => polyThrAmpBase q.1.1 q.1.2 q.2)
      (encProd encArityIntLTFList encUnary) encNat :=
  (binary_two_pow.comp computableInPolyTime_polyThrAmpBaseBits).of_enc_eq fun _ => rfl

private def polyThrToEthrTaggedStep (e : PolyThrStepElem) : List PolyThrStepElem :=
  (polyThrToEthrStep e.n e.base e.gates (e.remMon, e.acc)).map fun st =>
    ⟨e.n, e.base, e.gates, st.1, st.2⟩

private theorem computableInPolyTime_polyThrToEthrTaggedStep :
    ComputableInPolyTime polyThrToEthrTaggedStep encPolyThrStepElem
      (encList encPolyThrStepElem) := by
  let encE := encPolyThrStepElem
  have hHead := listHeadDWithInput (encPolyThrStepElem_remMon_polyTime id') (const 0)
  have hTail := (listTail encNat).comp (encPolyThrStepElem_remMon_polyTime id')
  have hInRng := binary_lt' hHead (unary_to_binary.comp (by polytime : ComputableInPolyTime
    (fun e : PolyThrStepElem => e.gates.length) encE encUnary))
  have hGate : ComputableInPolyTime
      (fun e : PolyThrStepElem => e.gates.getD (e.remMon.headD 0) ⟨[], 0⟩) encE encIntLTFCode :=
    listGetD_binary ⟨[], 0⟩ (encPolyThrStepElem_gates_polyTime id') hHead
  have hDor := computableInPolyTime_thrToDorEthr.comp
    ((encPolyThrStepElem_n_polyTime id').prod hGate)
  have hElem : ComputableInPolyTime
      (fun q : PolyThrStepElem × IntLTFCode =>
        PolyThrStepElem.mk q.1.n q.1.base q.1.gates q.1.remMon.tail
          (combineEthrStep q.1.n q.1.base q.2 q.1.acc))
      (encProd encE encIntLTFCode) encE := by
    have _ := hTail.comp (fst encE encIntLTFCode)
    have _ : ComputableInPolyTime
        (fun q : PolyThrStepElem × IntLTFCode => combineEthrStep q.1.n q.1.base q.2 q.1.acc)
        (encProd encE encIntLTFCode) encIntLTFCode :=
      computableInPolyTime_combineEthrStep.comp (by polytime : ComputableInPolyTime
        (fun q : PolyThrStepElem × IntLTFCode => ((q.1.n, q.1.base), (q.2, q.1.acc))) _ _)
    polytime
  have hCons := ComputableInPolyTime.ite hInRng
    (ComputableInPolyTime.mapWithInput
      (f := fun e E => PolyThrStepElem.mk e.n e.base e.gates e.remMon.tail
        (combineEthrStep e.n e.base E e.acc)) hDor hElem) (const [])
  refine (ComputableInPolyTime.ite
    (by polytime : ComputableInPolyTime (fun e : PolyThrStepElem => e.remMon.isEmpty) encE encBool)
    (by polytime : ComputableInPolyTime (fun e : PolyThrStepElem => [e]) encE (encList encE))
    hCons).of_enc_eq fun e => congrArg (encList encE) ?_
  rcases e with ⟨n, B, gs, mon, acc⟩
  cases mon with
  | nil => simp [polyThrToEthrTaggedStep, polyThrToEthrStep]
  | cons j rest =>
    by_cases hj : j < gs.length <;> simp [polyThrToEthrTaggedStep, polyThrToEthrStep, hj]

/-! ### 3. Streaming `polyThrToEthrList` stage -/

private theorem polyThrTerms_len_le_batchN (p : PolyThrBatchIn) :
    p.poly.terms.length ≤ polyThrBatchN p :=
  ((Nat.le_succ _).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))).trans
    (polyThrEsMaxLen_le_polyThrBatchN p)

private theorem polyThrTerms_mem_enc_le (p : PolyThrBatchIn) {mon : List ℕ}
    (hmon : mon ∈ p.poly.terms) :
    (encList encNat mon).length ≤ polyThrBatchBaseW p := by
  have h1 := le_listMax (f := fun m => (encList encNat m).length) hmon
  unfold polyThrBatchBaseW; omega

private theorem computableInO_polyThrDegree_box :
    ∃ d, ComputableInOWithOutput (fun p : PolyThrBatchIn => p.poly.degree) encPolyThrBatchIn
      encUnary
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  obtain ⟨_, _, _, hterms⟩ := polyThrBatchIn_proj_box B
  have hstep : ComputableInPolyTime (fun q : ℕ × List ℕ => max q.1 q.2.length)
      (encProd encUnary (encList encNat)) encUnary :=
    unary_max.comp (by polytime : ComputableInPolyTime (fun q : ℕ × List ℕ => (q.1, q.2.length))
      (encProd encUnary (encList encNat)) (encProd encUnary encUnary))
  have hpref : ∃ c, ∀ p : PolyThrBatchIn, ∀ j ≤ p.poly.terms.length,
      (encUnary ((p.poly.terms.take j).foldl (fun a m => max a m.length) 0)).length ≤
        c * (B p + 1) := ⟨1, fun p j _ => by
    have hval : ((p.poly.terms.take j).map List.length).foldl max 0 ≤ p.poly.degree :=
      List.foldl_max_le (Nat.zero_le _) fun _ hk => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
        exact le_listMax (f := List.length) (List.mem_of_mem_take hm)
    rw [List.foldl_map] at hval
    rw [encUnary_apply, List.length_replicate]
    exact hval.trans (by dsimp only [B, polyThrBatchBaseW]; omega)⟩
  obtain ⟨d, hfold⟩ := computableInO_listFoldl_box (encIn := encPolyThrBatchIn) (N := N) (W := B)
    (computableInO_const_box 1 (0 : ℕ)) hterms hstep
    ⟨1, fun p => (polyThrTerms_len_le_batchN p).trans (by dsimp only [N]; omega)⟩
    ⟨1, fun p mon hmon => (polyThrTerms_mem_enc_le p hmon).trans (by dsimp only [B]; omega)⟩ hpref
  refine ⟨d, hfold.of_enc_eq fun p => congrArg encUnary ?_⟩
  simpa [F2Poly.degree, listMax] using (foldl_max_eq_listMax p.poly.terms List.length 0).symm

private theorem polyThrToEthrTaggedStep_iter_bounds (p : PolyThrBatchIn)
    {k : ℕ} (hk : k ≤ p.poly.degree) :
    let init := p.poly.terms.map fun mon =>
      PolyThrStepElem.mk p.n (polyThrBase p.n p.gates) p.gates mon
        (combineEthrWithBase p.n (polyThrBase p.n p.gates) [])
    ((fun L => L.flatMap polyThrToEthrTaggedStep)^[k] init) =
      ((fun L => L.flatMap (polyThrToEthrStep p.n (polyThrBase p.n p.gates) p.gates))^[k]
        (p.poly.terms.map fun mon =>
          (mon, combineEthrWithBase p.n (polyThrBase p.n p.gates) []))).map
          (fun st => PolyThrStepElem.mk p.n (polyThrBase p.n p.gates) p.gates st.1 st.2) ∧
    ((fun L => L.flatMap polyThrToEthrTaggedStep)^[k] init).length ≤ polyThrBatchN p ∧
    ∀ e ∈ (fun L => L.flatMap polyThrToEthrTaggedStep)^[k] init,
      (encPolyThrStepElem e).length ≤ 500 * ((polyThrBatchBaseW p + 1) ^ 3 + 1) := by
  let tag (st : List ℕ × IntLTFCode) : PolyThrStepElem :=
    ⟨p.n, polyThrBase p.n p.gates, p.gates, st.1, st.2⟩
  let init0 := p.poly.terms.map fun mon =>
    (mon, combineEthrWithBase p.n (polyThrBase p.n p.gates) [])
  have htag_eq : ∀ j, (fun L => L.flatMap polyThrToEthrTaggedStep)^[j] (init0.map tag) =
      ((fun L => L.flatMap (polyThrToEthrStep p.n (polyThrBase p.n p.gates) p.gates))^[j]
        init0).map tag := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', List.flatMap_map,
        List.map_flatMap]; rfl
  have hinit_eq : (p.poly.terms.map fun mon => PolyThrStepElem.mk p.n (polyThrBase p.n p.gates)
      p.gates mon (combineEthrWithBase p.n (polyThrBase p.n p.gates) [])) = init0.map tag := by
    simp [init0, tag, List.map_map, Function.comp_def]
  set B := polyThrBatchBaseW p
  obtain ⟨hn, _, _, _, hbb, _⟩ := polyThrBatchBaseW_bounds p
  refine ⟨hinit_eq ▸ htag_eq k, ?_, fun e he => ?_⟩
  · rw [hinit_eq, htag_eq k, List.length_map]
    have h1 := length_polyThrToEthrStep_iter_le p.n p.gates k init0
    rw [List.length_map] at h1
    exact (h1.trans (Nat.mul_le_mul (Nat.le_succ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) hk))).trans (polyThrEsMaxLen_le_polyThrBatchN p)
  · rw [hinit_eq, htag_eq k] at he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨orig, horig, pref, hpref⟩, hwl, hwb⟩ :=
      mem_polyThrToEthrStep_iter_bounds p.n p.gates p.poly k q hq
    have hmon_enc : (encList encNat q.1).length ≤ B :=
      (by rw [← hpref, encList_append, List.length_append]; omega :
        (encList encNat q.1).length ≤ (encList encNat orig).length).trans
        (polyThrTerms_mem_enc_le p horig)
    have hacc_enc : (encIntLTFCode q.2).length ≤ 100 * (B + 1) ^ 3 := by
      have := Nat.mul_le_mul (hk.trans (show p.poly.degree ≤ B by
        dsimp only [B, polyThrBatchBaseW]; omega)) hbb
      have := length_encIntLTFCode_le_of_bits hwl.le (hwb.trans (by nlinarith : _ ≤ 20 * B ^ 2 + 1))
      nlinarith
    have : (encList encIntLTFCode p.gates).length ≤ B := by dsimp only [B, polyThrBatchBaseW]; omega
    have := (length_encNat_two_pow (polyThrBaseBits p.n p.gates)).le
    have : B ≤ (B + 1) ^ 3 := le_succ_pow (by decide)
    enc_len [tag, encPolyThrStepElem_apply, encPolyThrStepElemFields, polyThrBase]

private theorem computableInO_polyThrStepInit_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn =>
        p.poly.terms.map fun mon =>
          PolyThrStepElem.mk p.n (polyThrBase p.n p.gates) p.gates mon
            (combineEthrWithBase p.n (polyThrBase p.n p.gates) []))
      encPolyThrBatchIn (encList encPolyThrStepElem)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 3) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 3) d) := by
  let W3 (p : PolyThrBatchIn) := (polyThrBatchBaseW p + 1) ^ 3
  have hBW3 (p : PolyThrBatchIn) : polyThrBatchBaseW p ≤ W3 p := le_succ_pow (by decide)
  obtain ⟨h11, _, h21, hterms⟩ := polyThrBatchIn_proj_box W3
  obtain ⟨_, hbase⟩ := computableInO_comp_polyTime_box (computableInO_prod_box h11 h21)
    computableInPolyTime_polyThrBase ⟨4, fun p => by
      have hB := hBW3 p; dsimp only [polyThrBatchBaseW] at hB; enc_len⟩
  have htag_sz : (fun p : PolyThrBatchIn =>
      (encProd encUnary (encProd encNat (encList encIntLTFCode))
        (p.n, (polyThrBase p.n p.gates, p.gates))).length) ≼ W3 :=
    ⟨60, fun p => by
      have := (polyThrBatchBaseW_bounds p).2.2.2.2.1.trans (Nat.mul_le_mul_left 20 (hBW3 p))
      have := (length_encNat_two_pow (polyThrBaseBits p.n p.gates)).le
      have hB := hBW3 p; dsimp only [polyThrBatchBaseW] at hB; enc_len [polyThrBase]⟩
  have htriv : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List IntLTFCode)) × List ℕ =>
        PolyThrStepElem.mk q.1.1 q.1.2.1 q.1.2.2 q.2 (combineEthrWithBase q.1.1 q.1.2.1 []))
      (encProd (encProd encUnary (encProd encNat (encList encIntLTFCode))) (encList encNat))
      encPolyThrStepElem := by
    simp only [combineEthrWithBase_nil]; polytime
  exact computableInO_streamMapWith_box
    (computableInO_prod_box h11 (computableInO_prod_box hbase h21)) hterms htriv htag_sz
    ⟨1, fun p => (polyThrTerms_len_le_batchN p).trans (by omega)⟩
    ⟨1, fun p mon hmon => (polyThrTerms_mem_enc_le p hmon).trans ((hBW3 p).trans (by omega))⟩

/-- `linearPolyBox` `MultiTapeTM` certificate for the `polyThrToEthrList` stage. -/
theorem computableInO_polyThrToEthrList_box :
    ∃ d, ComputableInOWithOutput (fun p : PolyThrBatchIn => polyThrToEthrList p.n p.gates p.poly)
      encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let B := polyThrBatchBaseW
  let W3 (p : PolyThrBatchIn) := (B p + 1) ^ 3
  have hBW3 (p : PolyThrBatchIn) : B p ≤ W3 p := le_succ_pow (by decide)
  obtain ⟨_, hinit⟩ := computableInO_polyThrStepInit_box
  obtain ⟨_, hdeg0⟩ := computableInO_polyThrDegree_box
  obtain ⟨_, hdegB⟩ := computableInO_comp_polyTime_box hdeg0 unary_to_binary
    ⟨1, fun p => by enc_len [B, polyThrBatchBaseW]⟩
  obtain ⟨_, hiter⟩ := computableInO_iterFlatMap_box (hdegB.weaken_linearPolyBox_width hBW3) hinit
    computableInPolyTime_polyThrToEthrTaggedStep
    ⟨1, fun p =>
      (by dsimp only [B, polyThrBatchBaseW]; omega : p.poly.degree ≤ B p).trans
      ((hBW3 p).trans (by omega))⟩
    ⟨500, fun p k hk => by
      obtain ⟨_, hlen, hmem⟩ := polyThrToEthrTaggedStep_iter_bounds p hk
      exact ⟨hlen.trans (by omega), hmem⟩⟩
  obtain ⟨dfin, hfin⟩ := computableInO_streamMap_box hiter (encPolyThrStepElem_acc_polyTime id')
    ⟨1, fun p => (polyThrToEthrTaggedStep_iter_bounds p le_rfl).2.1.trans (by omega)⟩
    ⟨500, fun p e he => (polyThrToEthrTaggedStep_iter_bounds p le_rfl).2.2 e he⟩
  refine ⟨3 * dfin, hfin.collapse_linearPolyBox_pow_width.of_enc_eq fun p =>
    congrArg (encList encIntLTFCode) ?_⟩
  rw [(polyThrToEthrTaggedStep_iter_bounds p le_rfl).1, List.map_map, polyThrToEthrList]; rfl

/-! ### 4. Streaming `ethrPowStep` and iterated `polyThrAmpEthrs` -/

/-- Streaming list-size envelope for one `ethrPowStep` power-accumulation step. -/
@[expose] def ethrPowStepN (st : EthrPowState) : ℕ :=
  st.acc.length +
    (st.curPow.length + 1) * (st.baseEthrs.length + 1) * (st.coeffs.getD (st.stepIdx + 1) 0 + 1)

/-- Polynomial-scale width parameter for one `ethrPowStep` power-accumulation step. -/
@[expose] def ethrPowStepW (st : EthrPowState) : ℕ :=
  st.n + (encNat st.base).length + (encNat st.stepIdx).length +
    (encList encNat st.coeffs).length + (ethrPowStepN st).size +
    listMax (fun E => (encIntLTFCode E).length) st.baseEthrs +
    listMax (fun E => (encIntLTFCode E).length) st.curPow +
    listMax (fun E => (encIntLTFCode E).length) st.acc + 2

private theorem ethrPowState_proj_box :
    let N := ethrPowStepN
    let W2 (st : EthrPowState) := (ethrPowStepW st + 1) ^ 2
    ComputableInOWithOutput EthrPowState.n encEthrPowState encUnary
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.base encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.stepIdx encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.coeffs encEthrPowState (encList encNat)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.baseEthrs encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.curPow encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) ∧
    ComputableInOWithOutput EthrPowState.acc encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) 1) :=
  ⟨encEthrPowState_n_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    encEthrPowState_base_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    encEthrPowState_stepIdx_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    encEthrPowState_coeffs_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    encEthrPowState_baseEthrs_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    encEthrPowState_curPow_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base,
    encEthrPowState_acc_inO.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base⟩

private theorem computableInO_ethrPowNextIdx :
    ∃ d, ComputableInOWithOutput (fun st : EthrPowState => st.stepIdx + 1) encEthrPowState encNat
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d) := by
  obtain ⟨_, _, hidx, _, _, _, _⟩ := ethrPowState_proj_box
  obtain ⟨d, hres⟩ := computableInO_comp_polyTime_box hidx
    (by polytime : ComputableInPolyTime (fun x : ℕ => x + 1) encNat encNat)
    ⟨1, fun st => by
      have : (encNat st.stepIdx).length ≤ ethrPowStepW st := by unfold ethrPowStepW; omega
      have : ethrPowStepW st ≤ (ethrPowStepW st + 1) ^ 2 := le_succ_pow (by decide)
      dsimp only; omega⟩
  exact ⟨d, hres.of_enc_eq fun _ => rfl⟩

private theorem ethrPowStep_Nsz_le :
    (fun st : EthrPowState => (ethrPowStepN st).size) ≼ fun st => (ethrPowStepW st + 1) ^ 2 :=
  ⟨1, fun st =>
    (show (ethrPowStepN st).size ≤ ethrPowStepW st by unfold ethrPowStepW; omega).trans
      ((le_succ_pow (k := 2) (by decide)).trans (by dsimp only; omega))⟩

private theorem computableInO_ethrPowNextPow :
    ∃ d, ComputableInOWithOutput
      (fun st : EthrPowState => st.curPow.flatMap fun E1 =>
        st.baseEthrs.map fun E2 => combineEthrStep st.n st.base E2 E1)
      encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d) := by
  let N := ethrPowStepN
  let W2 (st : EthrPowState) := (ethrPowStepW st + 1) ^ 2
  have hW_W2 (st : EthrPowState) : ethrPowStepW st ≤ W2 st := le_succ_pow (by decide)
  obtain ⟨hn, hbase, _, _, hEs, hcur, _⟩ := ethrPowState_proj_box
  have hcur_len : (fun st => st.curPow.length) ≼ N := ⟨1, fun st => by
    dsimp only [N, ethrPowStepN]
    have := Nat.le_mul_of_pos_right (st.curPow.length + 1)
      (Nat.mul_pos (by omega : 0 < st.baseEthrs.length + 1)
        (by omega : 0 < st.coeffs.getD (st.stepIdx + 1) 0 + 1))
    rw [Nat.mul_assoc]; omega⟩
  have hprod_len : (fun st => st.curPow.length * st.baseEthrs.length) ≼ N := ⟨1, fun st => by
    dsimp only [N, ethrPowStepN]
    have h1 := (Nat.mul_le_mul (by omega : st.curPow.length ≤ st.curPow.length + 1)
      (by omega : st.baseEthrs.length ≤ st.baseEthrs.length + 1)).trans
      (Nat.le_mul_of_pos_right _ (by omega : 0 < st.coeffs.getD (st.stepIdx + 1) 0 + 1))
    exact h1.trans (by omega)⟩
  have hlist_mem (f : EthrPowState → List IntLTFCode)
      (hf : ∀ st, listMax (fun L => (encIntLTFCode L).length) (f st) ≤ ethrPowStepW st) :
      ∃ c, ∀ st, ∀ E ∈ f st, (encIntLTFCode E).length ≤ c * (W2 st + 1) :=
    ⟨1, fun st E hE =>
      ((le_listMax (f := fun L => (encIntLTFCode L).length) hE).trans (hf st)).trans
        ((hW_W2 st).trans (by omega))⟩
  have hcur_mem := hlist_mem EthrPowState.curPow fun _ => by unfold ethrPowStepW; omega
  have hEs_mem := hlist_mem EthrPowState.baseEthrs fun _ => by unfold ethrPowStepW; omega
  obtain ⟨_, htagCur⟩ := computableInO_streamMapWith_box (computableInO_prod_box hn hbase) hcur id'
    ⟨4, fun st => by have := hW_W2 st; dsimp only [W2, ethrPowStepW] at *; enc_len⟩
    hcur_len hcur_mem
  have htagCur_mem : ∃ c, ∀ st, ∀ q ∈ st.curPow.map ((st.n, st.base), ·),
      (encProd (encProd encUnary encNat) encIntLTFCode q).length ≤ c * (W2 st + 1) :=
    ⟨10, fun st q hq => by
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hq
      have := le_listMax (f := fun L => (encIntLTFCode L).length) hE
      have := hW_W2 st; dsimp only [W2, ethrPowStepW] at *; enc_len⟩
  have hcomb_pt : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × IntLTFCode) × IntLTFCode =>
        combineEthrStep q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encProd (encProd (encProd encUnary encNat) encIntLTFCode) encIntLTFCode)
      encIntLTFCode :=
    computableInPolyTime_combineEthrStep.comp (by polytime : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × IntLTFCode) × IntLTFCode => (q.1.1, (q.2, q.1.2))) _ _)
  obtain ⟨d, hnext⟩ := computableInO_cartProd_box htagCur hEs
    hcomb_pt ethrPowStep_Nsz_le (by simpa using hprod_len) htagCur_mem hEs_mem
  exact ⟨d, hnext.of_enc_eq fun st =>
    congrArg (encList encIntLTFCode) (by simp [List.flatMap_map])⟩

private theorem ethrPowNextPow_enc_le (st : EthrPowState) {E : IntLTFCode}
    (hE : E ∈ st.curPow.flatMap fun E1 => st.baseEthrs.map fun E2 =>
      combineEthrStep st.n st.base E2 E1) :
    (encIntLTFCode E).length ≤ 24 * ((ethrPowStepW st + 1) ^ 2 + 1) := by
  simp only [List.mem_flatMap, List.mem_map] at hE
  obtain ⟨E1, hE1, E2, hE2, rfl⟩ := hE
  have hcomb (u v : ℤ) (hu : u.natAbs.size + 1 ≤ ltfBits E2) (hv : v.natAbs.size + 1 ≤ ltfBits E1) :
      (u + (st.base : ℤ) * v).natAbs.size + 1 ≤ st.base.size + ltfBits E2 + ltfBits E1 + 3 := by
    have := Nat.size_le_size (Int.natAbs_add_le u ((st.base : ℤ) * v))
    have := Nat.size_add_le_max u.natAbs ((st.base : ℤ) * v).natAbs
    have : ((st.base : ℤ) * v).natAbs.size ≤ st.base.size + v.natAbs.size := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.size_mul_le _ _
    omega
  have hwb : ltfBits (combineEthrStep st.n st.base E2 E1) ≤
      st.base.size + ltfBits E2 + ltfBits E1 + 3 :=
    max_le (hcomb _ _ (le_max_left _ _) (le_max_left _ _)) (listMax_le fun w hw => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      exact hcomb _ _ (natAbs_getD_size_succ_le_ltfBits E2 i)
        (natAbs_getD_size_succ_le_ltfBits E1 i))
  have h1 := length_encIntLTFCode_le_of_bits (weights_length_combineEthrStep ..).le hwb
  have hb1 := (ltfBits_le_encIntLTFCode E1).trans
    (le_listMax (f := fun L => (encIntLTFCode L).length) hE1)
  have hb2 := (ltfBits_le_encIntLTFCode E2).trans
    (le_listMax (f := fun L => (encIntLTFCode L).length) hE2)
  have hBsz := (length_encNat_eq_size st.base).symm
  have hmul := Nat.mul_le_mul
    (show 4 * st.n + 1 ≤ 5 * (ethrPowStepW st + 1) by unfold ethrPowStepW; omega)
    (show st.base.size + ltfBits E2 + ltfBits E1 + 3 + 1 ≤ 4 * (ethrPowStepW st + 1) by
      rw [hBsz]; unfold ethrPowStepW; omega)
  nlinarith

private theorem computableInO_ethrPowReps_box :
    ∃ d, ComputableInOWithOutput
      (fun st : EthrPowState =>
        (List.range (st.coeffs.getD (st.stepIdx + 1) 0)).flatMap fun _ =>
          st.curPow.flatMap fun E1 => st.baseEthrs.map fun E2 => combineEthrStep st.n st.base E2 E1)
      encEthrPowState (encList encIntLTFCode)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d)
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st)
        ((ethrPowStepW st + 1) ^ 2) d) := by
  let N := ethrPowStepN
  let W2 (st : EthrPowState) := (ethrPowStepW st + 1) ^ 2
  have hW_W2 (st : EthrPowState) : ethrPowStepW st ≤ W2 st := le_succ_pow (by decide)
  obtain ⟨_, _, _, hcoeffs, _, _, _⟩ := ethrPowState_proj_box
  obtain ⟨_, hidx1⟩ := computableInO_ethrPowNextIdx
  obtain ⟨_, hnext'⟩ := computableInO_ethrPowNextPow
  have hget_pt : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.getD q.2 0)
      (encProd (encList encNat) encNat) encNat :=
    listGetD_binary 0 (by polytime) (by polytime)
  obtain ⟨_, hcNext⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hcoeffs hidx1)
    hget_pt ⟨4, fun st => by
      have : (encNat (st.stepIdx + 1)).length ≤ (encNat st.stepIdx).length + 2 := by
        rw [length_encNat_eq_size, length_encNat_eq_size]
        have := Nat.size_add_le_max st.stepIdx 1
        have : (1 : ℕ).size = 1 := by decide
        omega
      have := hW_W2 st; dsimp only [W2, ethrPowStepW] at *; enc_len⟩
  have hcNext_len : (fun st => st.coeffs.getD (st.stepIdx + 1) 0) ≼ N := ⟨1, fun st => by
    dsimp only [N, ethrPowStepN]
    have := Nat.le_mul_of_pos_left (st.coeffs.getD (st.stepIdx + 1) 0 + 1)
      (Nat.mul_pos (by omega : 0 < st.curPow.length + 1) (by omega : 0 < st.baseEthrs.length + 1))
    omega⟩
  have hcNext_sz : (fun st => (encNat (st.coeffs.getD (st.stepIdx + 1) 0)).length) ≼ W2 :=
    (BigOLe.of_le fun _ => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound hcNext_len ethrPowStep_Nsz_le)
  obtain ⟨_, hrng⟩ := computableInO_listRange_box hcNext hcNext_len hcNext_sz
  have hreps_prod_len : (fun st : EthrPowState =>
      (List.range (st.coeffs.getD (st.stepIdx + 1) 0)).length *
        (st.curPow.flatMap fun E1 =>
          st.baseEthrs.map fun E2 => combineEthrStep st.n st.base E2 E1).length) ≼ N :=
    ⟨1, fun st => by
      dsimp only [N, ethrPowStepN]
      simp only [List.length_range, List.length_flatMap, List.length_map, List.map_const',
        List.sum_replicate, smul_eq_mul]
      have := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ st.curPow.length)
        (Nat.le_succ st.baseEthrs.length)) (Nat.le_succ (st.coeffs.getD (st.stepIdx + 1) 0)))
      nlinarith⟩
  obtain ⟨d, hreps⟩ := computableInO_cartProd_box hrng hnext' (snd _ _) ethrPowStep_Nsz_le
    hreps_prod_len
    ⟨hcNext_sz.choose, fun st t ht => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size (List.mem_range.mp ht).le).trans
        ((length_encNat_eq_size _).symm.le.trans (hcNext_sz.choose_spec st))⟩
    ⟨24, fun st _ hE => ethrPowNextPow_enc_le st hE⟩
  exact ⟨d, hreps.of_enc_eq fun _ => congrArg (encList encIntLTFCode) (by simp)⟩

/-- `linearPolyBox` `MultiTapeTM` certificate for one `ethrPowStep` power-accumulation step. -/
theorem computableInO_ethrPowStep :
    ∃ d, ComputableInOWithOutput ethrPowStep encEthrPowState encEthrPowState
      (fun st => linearPolyBox (encEthrPowState st).length (ethrPowStepN st) (ethrPowStepW st) d)
      (fun st =>
        linearPolyBox (encEthrPowState st).length (ethrPowStepN st) (ethrPowStepW st) d) := by
  let N := ethrPowStepN
  let W2 (st : EthrPowState) := (ethrPowStepW st + 1) ^ 2
  obtain ⟨hn, hbase, _, hcoeffs, hEs, _, hacc⟩ := ethrPowState_proj_box
  obtain ⟨_, hidx1⟩ := computableInO_ethrPowNextIdx
  obtain ⟨_, hnext'⟩ := computableInO_ethrPowNextPow
  obtain ⟨_, hreps'⟩ := computableInO_ethrPowReps_box
  have hout := computableInO_prod_box hn (computableInO_prod_box hbase
    (computableInO_prod_box hidx1 (computableInO_prod_box hcoeffs
      (computableInO_prod_box hEs (computableInO_prod_box hnext'
        (computableInO_append_box hacc hreps'))))))
  obtain ⟨d0, hres⟩ : ∃ d0, ComputableInOWithOutput ethrPowStep encEthrPowState encEthrPowState
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) d0)
      (fun st => linearPolyBox (encEthrPowState st).length (N st) (W2 st) d0) :=
    ⟨_, hout.of_enc_eq (encOut := encEthrPowState) (g := ethrPowStep) fun st =>
      encEthrPowState_apply (ethrPowStep st)⟩
  exact ⟨2 * d0, hres.collapse_linearPolyBox_pow_width⟩

private abbrev polyThrAmpInit (p : PolyThrBatchIn) : EthrPowState :=
  ethrPowInit p.n (polyThrAmpBase p.n p.gates p.poly.degree)
    (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly)

private theorem ethrPowStep_iter_count_bounds (p : PolyThrBatchIn)
    {j : ℕ} (hj : j ≤ 2 * p.live.length + 1) :
    let st := ethrPowStep^[j] (polyThrAmpInit p)
    st.acc.length ≤ polyThrBatchN p ∧ ethrPowStepN st ≤ 8 * polyThrBatchN p := by
  set st := ethrPowStep^[j] (polyThrAmpInit p)
  set N := polyThrBatchN p
  set M := polyThrEsMaxLen p.n p.gates p.poly + 1
  have ⟨_, _, _, hco, hes⟩ := ethrPowStep_iter_fields p.n
    (polyThrAmpBase p.n p.gates p.poly.degree) (parityAmpModTwoPow (p.live.length + 1))
    (polyThrToEthrList p.n p.gates p.poly) j
  have ⟨hclen, halen⟩ := ethrPowStep_iter_lengths p.n
    (polyThrAmpBase p.n p.gates p.poly.degree) (parityAmpModTwoPow (p.live.length + 1))
    (polyThrToEthrList p.n p.gates p.poly) j
  have hEs_le : (polyThrToEthrList p.n p.gates p.poly).length ≤ M :=
    (length_polyThrToEthrList_le _ _ _).trans (Nat.le_succ _)
  have hacc_N : st.acc.length ≤ N := by
    have hfull := (ethrPowStep_iter_lengths p.n (polyThrAmpBase p.n p.gates p.poly.degree)
      (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly)
      (2 * p.live.length + 1)).2
    have hsub : st.acc.length ≤ (polyThrAmpEthrs p.n p.live.length p.gates p.poly).length := by
      rw [halen, polyThrAmpEthrs]
      dsimp only
      rw [hfull]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)
    exact (hsub.trans (length_polyThrAmpEthrs_le _ _ _ _)).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  have hc1 : st.curPow.length + 1 ≤ 2 * M ^ j := by
    rw [hclen]
    have := Nat.pow_le_pow_left hEs_le j
    have := Nat.one_le_pow j M (Nat.succ_pos _)
    omega
  have hcf : st.coeffs.getD (st.stepIdx + 1) 0 + 1 ≤ 2 ^ (p.live.length + 2) := by
    rw [hco, pow_succ]
    have := getD_parityAmpModTwoPow_le (p.live.length + 1) (st.stepIdx + 1)
    have := Nat.one_le_two_pow (n := p.live.length + 1)
    omega
  have hpow : M ^ j * M ≤ M ^ (2 * p.live.length + 2) :=
    (pow_succ M j).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h2le : 4 * 2 ^ (p.live.length + 2) ≤
      7 * ((2 * p.live.length + 2) * 2 ^ (2 * p.live.length + 2)) := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      (by omega : p.live.length + 2 ≤ 2 * p.live.length + 2)
    nlinarith
  have hterm : (st.curPow.length + 1) * (st.baseEthrs.length + 1) *
      (st.coeffs.getD (st.stepIdx + 1) 0 + 1) ≤ 7 * N := calc
    _ ≤ (2 * M ^ j) * (2 * M) * 2 ^ (p.live.length + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul hc1
          ((Nat.add_le_add_right (hes ▸ hEs_le) 1).trans (by omega))) hcf
    _ = (4 * 2 ^ (p.live.length + 2)) * (M ^ j * M) := by ring
    _ ≤ (7 * ((2 * p.live.length + 2) * 2 ^ (2 * p.live.length + 2))) *
          M ^ (2 * p.live.length + 2) :=
        Nat.mul_le_mul h2le hpow
    _ = 7 * N := by
        unfold N polyThrBatchN
        ring
  exact ⟨hacc_N, by
    unfold ethrPowStepN
    omega⟩

private theorem length_encIntLTFCode_amp_le (p : PolyThrBatchIn)
    {E : IntLTFCode} (hwl : E.weights.length = p.n)
    (hwb : ltfBits E ≤
      1 + (2 * p.live.length + 1) * polyThrAmpBaseBits p.n p.gates p.poly.degree) :
    (encIntLTFCode E).length ≤ 400 * (polyThrBatchBaseW p + 1) ^ 4 := by
  set B := polyThrBatchBaseW p
  obtain ⟨hnB, hIB, _, _, _, hampB⟩ := polyThrBatchBaseW_bounds p
  have hmul : (2 * p.live.length + 1) * polyThrAmpBaseBits p.n p.gates p.poly.degree ≤
      (2 * B + 1) * (25 * B ^ 2) := Nat.mul_le_mul (by omega) hampB
  have h1 := length_encIntLTFCode_le_of_bits hwl.le (hwb.trans (Nat.add_le_add_left hmul 1))
  have hfac2 : 1 + (2 * B + 1) * (25 * B ^ 2) + 1 ≤ 100 * (B + 1) ^ 3 := by
    have := Nat.mul_le_mul (by omega : 2 * B + 1 ≤ 2 * (B + 1))
      (Nat.mul_le_mul_left 25 (Nat.pow_le_pow_left (Nat.le_succ B) 2))
    have : 2 * (B + 1) * (25 * (B + 1) ^ 2) = 50 * (B + 1) ^ 3 := by ring
    have := Nat.one_le_pow 3 (B + 1) (Nat.succ_pos _)
    linarith
  exact h1.trans ((Nat.mul_le_mul (by omega : 4 * p.n + 1 ≤ 4 * (B + 1)) hfac2).trans_eq (by ring))

private theorem ethrPowStep_iter_width_bounds (p : PolyThrBatchIn)
    {j : ℕ} (hj : j ≤ 2 * p.live.length + 1) :
    let st := ethrPowStep^[j] (polyThrAmpInit p)
    let B := polyThrBatchBaseW p
    listMax (fun E => (encIntLTFCode E).length) st.baseEthrs ≤ 400 * (B + 1) ^ 4 ∧
    listMax (fun E => (encIntLTFCode E).length) st.curPow ≤ 400 * (B + 1) ^ 4 ∧
    listMax (fun E => (encIntLTFCode E).length) st.acc ≤ 400 * (B + 1) ^ 4 ∧
    (encList encNat st.coeffs).length ≤ 10 * (B + 1) ^ 2 ∧
    (encNat st.base).length ≤ 25 * B ^ 2 + 1 ∧
    (encNat st.stepIdx).length ≤ 2 * B + 1 ∧
    ethrPowStepW st ≤ 1600 * (B + 1) ^ 4 := by
  have hN_st := (ethrPowStep_iter_count_bounds p hj).2
  set st := ethrPowStep^[j] (polyThrAmpInit p)
  set B := polyThrBatchBaseW p
  obtain ⟨hn, hba, hstidx, hco, hes⟩ := ethrPowStep_iter_fields p.n
    (polyThrAmpBase p.n p.gates p.poly.degree) (parityAmpModTwoPow (p.live.length + 1))
    (polyThrToEthrList p.n p.gates p.poly) j
  obtain ⟨hcw, haw⟩ := ethrPowStep_iter_weights_length p.n
    (polyThrAmpBase p.n p.gates p.poly.degree) (parityAmpModTwoPow (p.live.length + 1))
    (polyThrToEthrList p.n p.gates p.poly) j
  obtain ⟨hcb, hab⟩ := ethrPowStep_iter_ltfBits (coeffs := parityAmpModTwoPow (p.live.length + 1))
    (fun _ hE => ltfBits_mem_polyThrToEthrList_le_ampBaseBits p.n p.gates p.poly hE) j
  obtain ⟨hnB, hIB, _, _, _, hampB⟩ := polyThrBatchBaseW_bounds p
  have hEs_max : listMax (fun E => (encIntLTFCode E).length) st.baseEthrs ≤ 400 * (B + 1) ^ 4 :=
    listMax_le fun E hE => length_encIntLTFCode_amp_le p
      (weights_length_mem_polyThrToEthrList _ _ _ (hes ▸ hE))
      ((ltfBits_mem_polyThrToEthrList_le_ampBaseBits p.n p.gates p.poly (hes ▸ hE)).trans
        (by have := Nat.le_mul_of_pos_left (polyThrAmpBaseBits p.n p.gates p.poly.degree)
              (by omega : 0 < 2 * p.live.length + 1); omega))
  have hCur_max : listMax (fun E => (encIntLTFCode E).length) st.curPow ≤ 400 * (B + 1) ^ 4 :=
    listMax_le fun E hE => length_encIntLTFCode_amp_le p (hcw E hE)
      ((hcb E hE).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) 1))
  have hAcc_max : listMax (fun E => (encIntLTFCode E).length) st.acc ≤ 400 * (B + 1) ^ 4 :=
    listMax_le fun E hE => length_encIntLTFCode_amp_le p (haw E hE)
      ((hab E hE).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) 1))
  have hCoeffs_enc : (encList encNat st.coeffs).length ≤ 10 * (B + 1) ^ 2 := by
    rw [hco]
    have h1 := length_encList_le encNat (parityAmpModTwoPow (p.live.length + 1)) fun c hc => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le.mpr (mem_parityAmpModTwoPow_lt _ hc)).trans (by omega : _ ≤ B + 1)
    rw [length_parityAmpModTwoPow] at h1
    exact h1.trans ((Nat.mul_le_mul (by omega : 2 * (p.live.length + 1) ≤ 2 * (B + 1))
      (by omega : 2 * (B + 1) + 1 ≤ 3 * (B + 1))).trans (by nlinarith))
  have hBase_enc : (encNat st.base).length ≤ 25 * B ^ 2 + 1 := by
    rw [hba, polyThrAmpBase, length_encNat_two_pow]
    have hampB' : polyThrAmpBaseBits p.n p.gates p.poly.degree ≤ 25 * B ^ 2 := hampB
    omega
  have hNsz : (ethrPowStepN st).size ≤ 64 * (B + 1) ^ 3 + 4 := by
    have h1 := (Nat.size_le_size hN_st).trans (Nat.size_mul_le 8 (polyThrBatchN p))
    have h2 : (8 : ℕ).size = 4 := by decide
    have h3 : (polyThrBatchN p).size ≤ 64 * (B + 1) ^ 3 := size_polyThrBatchN_le p
    omega
  have hidx_enc : (encNat st.stepIdx).length ≤ 2 * B + 1 := by
    rw [hstidx, length_encNat_eq_size]; exact (Nat.size_le_self _).trans (by omega)
  refine ⟨hEs_max, hCur_max, hAcc_max, hCoeffs_enc, hBase_enc, hidx_enc, ?_⟩
  unfold ethrPowStepW
  obtain ⟨_, _, _, _⟩ := baseW_pow4_dom B
  have := Nat.one_le_pow 4 (B + 1) (Nat.succ_pos _); rw [hn]; omega

private theorem ethrPowStep_iter_box_bounds (p : PolyThrBatchIn)
    {j : ℕ} (hj : j ≤ 2 * p.live.length + 1) :
    let st := ethrPowStep^[j] (polyThrAmpInit p)
    ethrPowStepN st ≤ 8 * polyThrBatchN p ∧
    ethrPowStepW st ≤ 1600 * (polyThrBatchBaseW p + 1) ^ 4 ∧
    (encEthrPowState st).length ≤
      25000 * (polyThrBatchN p + 1) * (polyThrBatchBaseW p + 1) ^ 4 := by
  have ⟨hacc_N, hN_st⟩ := ethrPowStep_iter_count_bounds p hj
  have ⟨hEs_max, hCur_max, hAcc_max, hCoeffs_enc, hBase_enc, hidx_enc, hW_st⟩ :=
    ethrPowStep_iter_width_bounds p hj
  set st := ethrPowStep^[j] (polyThrAmpInit p)
  set B := polyThrBatchBaseW p
  set N := polyThrBatchN p
  have ⟨hn, _, _, _, hes⟩ := ethrPowStep_iter_fields p.n
    (polyThrAmpBase p.n p.gates p.poly.degree) (parityAmpModTwoPow (p.live.length + 1))
    (polyThrToEthrList p.n p.gates p.poly) j
  have hclen := (ethrPowStep_iter_lengths p.n (polyThrAmpBase p.n p.gates p.poly.degree)
    (parityAmpModTwoPow (p.live.length + 1)) (polyThrToEthrList p.n p.gates p.poly) j).1
  have hnB : p.n ≤ B := (polyThrBatchBaseW_bounds p).1
  have hB4 : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlist_enc (L : List IntLTFCode) (hL : L.length ≤ N)
      (hM : listMax (fun E => (encIntLTFCode E).length) L ≤ 400 * (B + 1) ^ 4) :
      (encList encIntLTFCode L).length ≤ 801 * ((N + 1) * (B + 1) ^ 4) :=
    (length_encList_le encIntLTFCode L fun E hE =>
      (le_listMax (f := fun a => (encIntLTFCode a).length) hE).trans hM).trans <|
      (Nat.mul_le_mul (by omega : L.length ≤ N + 1) (by omega : _ ≤ 801 * (B + 1) ^ 4)).trans_eq
        (by ring)
  have := hlist_enc st.baseEthrs
    (hes ▸ (length_polyThrToEthrList_le _ _ _).trans (polyThrEsMaxLen_le_polyThrBatchN p)) hEs_max
  have := hlist_enc st.curPow (hclen ▸
    ((Nat.pow_le_pow_left ((length_polyThrToEthrList_le _ _ _).trans (Nat.le_succ _)) j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : j ≤ 2 * p.live.length + 2))).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.two_pow_pos _)))) hCur_max
  have := hlist_enc st.acc hacc_N hAcc_max
  obtain ⟨_, _, _, _⟩ := baseW_pow4_dom B
  have := Nat.le_mul_of_pos_left ((B + 1) ^ 4) (by omega : 0 < N + 1)
  refine ⟨hN_st, hW_st, ?_⟩
  rw [Nat.mul_assoc, encEthrPowState_apply, encEthrPowStateFields, hn]
  enc_len

private theorem computableInO_polyThrAmpInit_box :
    ∃ d, ComputableInOWithOutput polyThrAmpInit encPolyThrBatchIn encEthrPowState
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let B := polyThrBatchBaseW
  obtain ⟨h11, h12, h21, _⟩ := polyThrBatchIn_proj_box B
  obtain ⟨_, hEs⟩ := computableInO_polyThrToEthrList_box
  obtain ⟨_, hdegU⟩ := computableInO_polyThrDegree_box
  obtain ⟨_, hcoeffs⟩ := computableInO_comp_polyTime_box h12
    (computableInPolyTime_parityAmpModTwoPow.comp (by polytime : ComputableInPolyTime
      (fun I : List ℕ => I.length + 1) (encList encNat) encUnary))
    ⟨1, fun p => by dsimp only [B, polyThrBatchBaseW]; omega⟩
  obtain ⟨_, hampBase⟩ := computableInO_comp_polyTime_box
    (computableInO_prod_box (computableInO_prod_box h11 h21) hdegU)
    computableInPolyTime_polyThrAmpBase ⟨12, fun p => by enc_len [B, polyThrBatchBaseW]⟩
  obtain ⟨_, htriv⟩ := computableInO_comp_polyTime_box h11
    ((ComputableInPolyTime.cons encIntLTFCode).comp
      (computableInPolyTime_zeroEthr.prod (const [])))
    ⟨1, fun p => by enc_len [B, polyThrBatchBaseW]⟩
  have hinit_raw := computableInO_prod_box h11 (computableInO_prod_box hampBase
    (computableInO_prod_box (computableInO_const_box (encA := encNat) 1 (0 : ℕ))
      (computableInO_prod_box hcoeffs (computableInO_prod_box hEs
        (computableInO_prod_box htriv
          (computableInO_const_box (encA := encList encIntLTFCode) 1 ([] : List IntLTFCode)))))))
  exact ⟨_, hinit_raw.of_enc_eq fun p => by
    simp only [ethrPowInit, combineEthrWithBase_nil]; exact encEthrPowState_apply _⟩

private theorem polyThrAmp_iter_loop_le (ds D : ℕ) (hD : 4 * ds + 6 ≤ D) :
    let N := polyThrBatchN
    let B := polyThrBatchBaseW
    let R (p : PolyThrBatchIn) :=
      25000 * (N p + 1) * (B p + 1) ^ 4 + (8 * N p + 1) * (1600 * (B p + 1) ^ 4 + 1) ^ ds
    let Bnd (p : PolyThrBatchIn) := 25000 * (N p + 1) * (B p + 1) ^ 4
    (fun p : PolyThrBatchIn =>
      (2 * p.live.length + 1 + 1) *
        (R p + Bnd p + ((encNat (2 * p.live.length + 1)).length + 1) ^ 2)) ≼
    fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D := by
  intro N B R Bnd
  let cS := 50016 + 8 * 1601 ^ ds
  refine ⟨3 * cS, fun p => ?_⟩
  have hI : p.live.length ≤ B p := (polyThrBatchBaseW_bounds p).2.1
  have h4 : (B p + 1) ^ 4 ≤ (B p + 1) ^ (4 * ds + 4) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hpow : (1600 * (B p + 1) ^ 4 + 1) ^ ds ≤ 1601 ^ ds * (B p + 1) ^ (4 * ds + 4) :=
    ((Nat.pow_le_pow_left
      (show 1600 * (B p + 1) ^ 4 + 1 ≤ 1601 * (B p + 1) ^ 4 by
        have := Nat.one_le_pow 4 (B p + 1) (Nat.succ_pos _); omega) ds).trans_eq
      (by rw [Nat.mul_pow, ← pow_mul])).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  have hsq : ((encNat (2 * p.live.length + 1)).length + 1) ^ 2 ≤ 16 * (B p + 1) ^ 4 := by
    rw [length_encNat_eq_size]
    have := (Nat.add_le_add_right (Nat.size_le_self (2 * p.live.length + 1)) 1).trans
      (by omega : _ ≤ 4 * (B p + 1))
    have : (B p + 1) ^ 2 ≤ (B p + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    nlinarith
  have := Nat.mul_le_mul (by omega : 8 * N p + 1 ≤ 8 * (N p + 1)) hpow
  have := h4.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (N p)))
  have hsum : R p + Bnd p + ((encNat (2 * p.live.length + 1)).length + 1) ^ 2 ≤
      cS * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) := by dsimp only [R, Bnd, cS]; nlinarith
  have hprod : (B p + 1) * ((N p + 1) * (B p + 1) ^ (4 * ds + 4)) ≤
      linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D :=
    ((by ring : _ = (N p + 1) * ((B p + 1) * (B p + 1) ^ (4 * ds + 4))).le.trans
      (Nat.mul_le_mul_left _ (pow_succ' (B p + 1) _ ▸
        Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))).trans (Nat.le_add_left _ _)
  have := Nat.mul_le_mul (by omega : 2 * p.live.length + 1 + 1 ≤ 3 * (B p + 1)) hsum
  nlinarith

/-- `linearPolyBox` `MultiTapeTM` certificate for the `polyThrAmpEthrs` amplification stage. -/
theorem computableInO_polyThrAmpEthrs_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrAmpEthrs p.n p.live.length p.gates p.poly)
      encPolyThrBatchIn (encList encIntLTFCode)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  obtain ⟨_, h12, _, _⟩ := polyThrBatchIn_proj_box B
  obtain ⟨dcnt, hcnt0⟩ := computableInO_comp_polyTime_box h12
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun I : List ℕ => 2 * I.length + 1) (encList encNat) encUnary))
    ⟨1, fun p => by dsimp only [B, polyThrBatchBaseW]; omega⟩
  have hcnt := hcnt0.of_enc_eq (g := fun p : PolyThrBatchIn => 2 * p.live.length + 1) fun _ => rfl
  obtain ⟨dinit, hinit⟩ := computableInO_polyThrAmpInit_box
  obtain ⟨ds, hstep⟩ := computableInO_ethrPowStep
  let R (p : PolyThrBatchIn) :=
    25000 * (N p + 1) * (B p + 1) ^ 4 + (8 * N p + 1) * (1600 * (B p + 1) ^ 4 + 1) ^ ds
  let Bnd (p : PolyThrBatchIn) := 25000 * (N p + 1) * (B p + 1) ^ 4
  have hmono : ∀ p j, j ≤ 2 * p.live.length + 1 →
      linearPolyBox (encEthrPowState (ethrPowStep^[j] (polyThrAmpInit p))).length
        (ethrPowStepN _) (ethrPowStepW _) ds ≤ R p := fun p j hj => by
    obtain ⟨hN, hW, hE⟩ := ethrPowStep_iter_box_bounds p hj
    exact linearPolyBox_mono hE hN hW le_rfl
  have hiter := ComputableInOWithOutput.iterate hcnt hinit hstep (R := R) (Q := R) (B := Bnd)
    hmono hmono (fun p j hj => (ethrPowStep_iter_box_bounds p hj).2.2)
  have hacc := encEthrPowState_acc_inO.comp_linear hiter
  let D := max (max dcnt dinit) (4 * ds + 6)
  have hbox {d : ℕ} (hd : d ≤ D) :
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) d) ≼
        fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D :=
    BigOLe.of_le fun _ => linearPolyBox_mono le_rfl le_rfl le_rfl hd
  have hT := ((hbox (d := dcnt) (by omega)).add (hbox (d := dinit) (by omega))).add
    (polyThrAmp_iter_loop_le ds D (by omega))
  have hS : (fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dcnt +
      linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dinit + R p + Bnd p +
      (encNat (2 * p.live.length + 1)).length) ≼
      fun p => linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) D :=
    (BigOLe.of_le fun p => by
      have h1 : R p + Bnd p + (encNat (2 * p.live.length + 1)).length ≤
          (2 * p.live.length + 1 + 1) *
            (R p + Bnd p + ((encNat (2 * p.live.length + 1)).length + 1) ^ 2) :=
        (show R p + Bnd p + (encNat (2 * p.live.length + 1)).length ≤
            R p + Bnd p + ((encNat (2 * p.live.length + 1)).length + 1) ^ 2 by nlinarith).trans
          (Nat.le_mul_of_pos_left _ (by omega))
      dsimp only [R, Bnd, N, B] at h1 ⊢; omega).trans hT
  exact ⟨D, (hacc.weaken hT hS).of_enc_eq fun _ => rfl⟩

/-! ### 5. Batch instance compilation and Lemma 5.3 complexity -/

private theorem polyThrBatch_list_lengths_le (p : PolyThrBatchIn) :
    2 ^ p.live.length ≤ polyThrBatchN p ∧
    (polyThrAmpEthrs p.n p.live.length p.gates p.poly).length ≤ polyThrBatchN p ∧
    (polyThrAmpEthrs p.n p.live.length p.gates p.poly).length * 2 ^ p.live.length ≤
      polyThrBatchN p := by
  have h2I : 2 ^ p.live.length ≤ polyThrBatchN p :=
    (Nat.pow_le_pow_right (by decide) (by omega : p.live.length ≤ 2 * p.live.length + 2)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))))
  have hprod : (polyThrAmpEthrs p.n p.live.length p.gates p.poly).length * 2 ^ p.live.length ≤
      polyThrBatchN p := by
    have h1 := gates_length_polyThrBatchInst_le p.n p.live p.gates p.poly
    simp only [polyThrBatchInst, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, length_allMasks] at h1
    exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  exact ⟨h2I, (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hprod, hprod⟩

private theorem polyThrLiveIn_box :
    let W4 (p : PolyThrBatchIn) := (polyThrBatchBaseW p + 1) ^ 4
    (∃ d, ComputableInOWithOutput (fun p : PolyThrBatchIn => PolyThrLiveIn.mk p.n p.live)
      encPolyThrBatchIn encPolyThrLiveIn
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p) (W4 p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p) (W4 p) d)) ∧
    ∀ p : PolyThrBatchIn, (encPolyThrLiveIn ⟨p.n, p.live⟩).length ≤ 4 * (W4 p + 1) := by
  let W4 (p : PolyThrBatchIn) := (polyThrBatchBaseW p + 1) ^ 4
  obtain ⟨h11, h12, _, _⟩ := polyThrBatchIn_proj_box W4
  refine ⟨⟨_, (computableInO_prod_box h11 h12).of_enc_eq
    (encC := encPolyThrLiveIn) (g := fun p : PolyThrBatchIn => PolyThrLiveIn.mk p.n p.live)
    fun p => encPolyThrLiveIn_apply ⟨p.n, p.live⟩⟩, fun p => by
      have : p.n + (encList encNat p.live).length ≤ polyThrBatchBaseW p := by
        unfold polyThrBatchBaseW; omega
      have : polyThrBatchBaseW p ≤ W4 p := le_succ_pow (by decide)
      dsimp only [W4] at *
      enc_len [encPolyThrLiveIn_apply, encPolyThrLiveInFields]⟩

private theorem computableInO_polyThrBatchGates_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => (polyThrBatchInst p.n p.live p.gates p.poly).gates)
      encPolyThrBatchIn (encList (encList encIntLTFCode))
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 4) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        ((polyThrBatchBaseW p + 1) ^ 4) d) := by
  let N := polyThrBatchN
  let W4 (p : PolyThrBatchIn) := (polyThrBatchBaseW p + 1) ^ 4
  have hBW4 (p : PolyThrBatchIn) : polyThrBatchBaseW p ≤ W4 p := le_succ_pow (by decide)
  obtain ⟨⟨_, h1⟩, h1_le⟩ := polyThrLiveIn_box
  obtain ⟨_, hIlen0⟩ := computableInO_comp_polyTime_box h1
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun q : PolyThrLiveIn => q.live.length) encPolyThrLiveIn encUnary)) ⟨4, h1_le⟩
  obtain ⟨_, hys⟩ := computableInO_allMasks_box
    (hIlen0.of_enc_eq (g := fun p : PolyThrBatchIn => p.live.length) fun _ => rfl)
    ⟨1, fun p => (polyThrBatch_list_lengths_le p).1.trans (by omega)⟩
    ⟨1, fun p =>
      ((polyThrBatchBaseW_bounds p).2.1.trans (hBW4 p)).trans (by dsimp only [W4]; omega)⟩
  obtain ⟨_, hamp0⟩ := computableInO_polyThrAmpEthrs_box
  have hamp_le (p : PolyThrBatchIn) {E : IntLTFCode}
      (hE : E ∈ polyThrAmpEthrs p.n p.live.length p.gates p.poly) :
      (encIntLTFCode E).length ≤ 400 * (W4 p + 1) :=
    (length_encIntLTFCode_amp_le p
      (weights_length_mem_polyThrAmpEthrs p.n p.live.length p.gates p.poly hE)
      (ltfBits_mem_polyThrAmpEthrs_le p.n p.live.length p.gates p.poly hE)).trans
      (by dsimp only [W4]; omega)
  obtain ⟨_, htagAmp⟩ := computableInO_streamMapWith_box h1 (hamp0.weaken_linearPolyBox_width hBW4)
    id' ⟨4, h1_le⟩ ⟨1, fun p => (polyThrBatch_list_lengths_le p).2.1.trans (by omega)⟩
    ⟨400, fun p _ hE => hamp_le p hE⟩
  have htagAmp_mem : ∃ c, ∀ p : PolyThrBatchIn,
      ∀ q ∈ (polyThrAmpEthrs p.n p.live.length p.gates p.poly).map (PolyThrLiveIn.mk p.n p.live, ·),
        (encProd encPolyThrLiveIn encIntLTFCode q).length ≤ c * (W4 p + 1) :=
    ⟨409, fun p q hq => by
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hq
      have := h1_le p
      have := hamp_le p hE
      dsimp only [W4] at *
      enc_len⟩
  have hys_mem : ∃ c, ∀ p : PolyThrBatchIn, ∀ y ∈ allMasks p.live.length,
      (encBits y).length ≤ c * (W4 p + 1) := ⟨1, fun p y hy => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (allMasks_eq _ ▸ hy)
    rw [encBits_apply, BitString.length_lowBits]
    exact (polyThrBatchBaseW_bounds p).2.1.trans ((hBW4 p).trans (by omega))⟩
  have hgate_pt : ComputableInPolyTime
      (fun q : (PolyThrLiveIn × IntLTFCode) × List Bool =>
        ethrToTwoLTFs (reindexHardwireLTFCode q.1.1.n q.1.1.live q.1.2 q.2))
      (encProd (encProd encPolyThrLiveIn encIntLTFCode) encBits) (encList encIntLTFCode) :=
    computableInPolyTime_ethrToTwoLTFs.comp (computableInPolyTime_reindexHardwireLTFCode.comp
      (by polytime : ComputableInPolyTime
        (fun q : (PolyThrLiveIn × IntLTFCode) × List Bool => ((q.1.1.n, q.1.1.live), (q.1.2, q.2)))
        _ _))
  obtain ⟨d, hgates⟩ := computableInO_cartProd_box htagAmp hys hgate_pt
    ⟨64, fun p => (size_polyThrBatchN_le p).trans (Nat.mul_le_mul_left 64
      ((Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 3 ≤ 4)).trans (Nat.le_succ _)))⟩
    ⟨1, fun p => by
      dsimp only
      rw [List.length_map, length_allMasks]
      exact (polyThrBatch_list_lengths_le p).2.2.trans (by omega)⟩ htagAmp_mem hys_mem
  exact ⟨d, hgates.of_enc_eq fun _ =>
    congrArg (encList (encList encIntLTFCode)) (by rw [polyThrBatchInst, List.flatMap_map])⟩

/-- `linearPolyBox` `MultiTapeTM` certificate for compiling `polyThrBatchInst`. -/
theorem computableInO_polyThrBatchInst_box :
    ∃ d, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrBatchInst p.n p.live p.gates p.poly)
      encPolyThrBatchIn encSymAndThrInstance
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p)
        (polyThrBatchBaseW p) d) := by
  let W4 (p : PolyThrBatchIn) := (polyThrBatchBaseW p + 1) ^ 4
  obtain ⟨⟨_, h1⟩, h1_sz⟩ := polyThrLiveIn_box
  obtain ⟨_, hcompLen0⟩ := computableInO_comp_polyTime_box h1
    (unary_to_binary.comp ((length_list encNat).comp (computableInPolyTime_compIndices.comp
      (by polytime : ComputableInPolyTime (fun q : PolyThrLiveIn => (q.n, q.live))
        encPolyThrLiveIn encCoordSubset)))) ⟨4, h1_sz⟩
  have hcompLen := hcompLen0.of_enc_eq
    (g := fun p : PolyThrBatchIn => (polyThrBatchInst p.n p.live p.gates p.poly).n) fun _ => rfl
  obtain ⟨_, hgates⟩ := computableInO_polyThrBatchGates_box
  obtain ⟨d0, hinst⟩ : ∃ d0, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrBatchInst p.n p.live p.gates p.poly)
      encPolyThrBatchIn encSymAndThrInstance
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p) (W4 p) d0)
      (fun p => linearPolyBox (encPolyThrBatchIn p).length (polyThrBatchN p) (W4 p) d0) :=
    ⟨_, (computableInO_prod_box hcompLen hgates).of_enc_eq
      (encOut := encSymAndThrInstance)
      (g := fun p : PolyThrBatchIn => polyThrBatchInst p.n p.live p.gates p.poly)
      fun p => encSymAndThrInstance_apply (polyThrBatchInst p.n p.live p.gates p.poly)⟩
  exact ⟨4 * d0, hinst.collapse_linearPolyBox_pow_width⟩

/-- Intermediate native `MultiTapeTM` `ComputableInOWithOutput` certificate for
`polyThrColumnCounts` (a step of [ChenTalWang2026], Lemma 5.3 / Appendix A.4). -/
theorem computableInO_polyThrColumnCounts :
    ∃ c, ComputableInOWithOutput
      (fun p : PolyThrBatchIn => polyThrColumnCounts p.n p.live p.gates p.poly)
      encPolyThrBatchIn (encList encNat)
      (polyThrColumnCountsTime c) (polyThrColumnCountsTime c) := by
  let N := polyThrBatchN
  let B := polyThrBatchBaseW
  let W3 (p : PolyThrBatchIn) := (B p + 1) ^ 3
  let NTot (p : PolyThrBatchIn) := N p + 2 ^ (compIndices p.n p.live).length
  obtain ⟨dinst, hinst⟩ := computableInO_polyThrBatchInst_box
  obtain ⟨ceval, heval⟩ := SymAnd.computableInO_symAndThrCountList
  let E2 (p : PolyThrBatchIn) :=
    linearPolyBox (encPolyThrBatchIn p).length (N p) (B p) dinst +
      symAndThrEvalTime ceval (polyThrBatchInst p.n p.live p.gates p.poly)
  have hcnt_box : ComputableInOWithOutput
      (fun p : PolyThrBatchIn => (polyThrBatchInst p.n p.live p.gates p.poly).countList)
      encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1) :=
    (heval.comp hinst).weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have h12_le : (fun p : PolyThrBatchIn => (encPolyThrBatchIn p).length) ≼
      fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1 :=
    BigOLe.of_le fun _ => (Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h12 : ComputableInOWithOutput PolyThrBatchIn.live encPolyThrBatchIn (encList encNat)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1)
      (fun p => linearPolyBox (E2 p) (NTot p) (W3 p) 1) :=
    encPolyThrBatchIn_live_inO.weaken h12_le h12_le
  obtain ⟨_, hk1⟩ := computableInO_comp_polyTime_box h12
    (by polytime : ComputableInPolyTime (fun I : List ℕ => I.length + 1)
      (encList encNat) encUnary)
    ⟨1, fun p => by
      have : (encList encNat p.live).length ≤ B p := by dsimp only [B, polyThrBatchBaseW]; omega
      have : B p ≤ W3 p := le_succ_pow (by decide)
      dsimp only; omega⟩
  have hk1_sz : (fun p : PolyThrBatchIn => (encUnary (p.live.length + 1)).length) ≼ W3 :=
    ⟨2, fun p => by
      have := (polyThrBatchBaseW_bounds p).2.1
      have : B p ≤ W3 p := le_succ_pow (by decide)
      dsimp only [B] at this; enc_len⟩
  have hcnt_len : (fun p : PolyThrBatchIn =>
      (polyThrBatchInst p.n p.live p.gates p.poly).countList.length) ≼ NTot :=
    ⟨1, fun p => by
      dsimp only; rw [SymAndThrInstance.length_countList]; dsimp only [polyThrBatchInst, NTot]
      omega⟩
  have hcnt_mem : ∃ c, ∀ p : PolyThrBatchIn,
      ∀ v ∈ (polyThrBatchInst p.n p.live p.gates p.poly).countList,
        (encNat v).length ≤ c * (W3 p + 1) :=
    ⟨64, fun p v hv => by
      rw [length_encNat_eq_size]
      have h1 := SymAndThrInstance.countList_le_gates_length _ hv
      have h3 : (polyThrBatchInst p.n p.live p.gates p.poly).gates.length ≤ N p :=
        (gates_length_polyThrBatchInst_le p.n p.live p.gates p.poly).trans
          (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
            (Nat.pow_le_pow_right (by decide) (by omega)))
            (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      exact ((Nat.size_le_size (h1.trans h3)).trans (size_polyThrBatchN_le p)).trans
        (Nat.mul_le_mul_left 64 (Nat.le_succ _))⟩
  obtain ⟨dmap, hmap⟩ := computableInO_streamMapWith_box hk1 hcnt_box
    (binary_mod_two_pow (snd encUnary encNat) (fst encUnary encNat)) hk1_sz hcnt_len hcnt_mem
  let c := max (max dinst ceval) (3 * dmap)
  have hbound : (fun p : PolyThrBatchIn => linearPolyBox (E2 p) (NTot p) (W3 p) dmap) ≼
      polyThrColumnCountsTime c :=
    linearPolyBox_pow_width_add_weaken (fun _ => Nat.le_add_right _ _)
      (fun p => by
        unfold symAndThrEvalTime
        split_ifs <;>
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
      (by omega) (by omega)
  exact ⟨c, (hmap.weaken hbound hbound).of_enc_eq fun _ => rfl⟩

/-- Simplification of `polyThrColumnCountsTime c ⟨n, I, gs, P⟩` in Williams's rectangular
matrix-multiplication regime: when `I.length ≤ n` and
`(4 * M * (max 1 (M * 2)) ^ 2) ^ 9 ≤ 2 ^ ((n' + 1) / 2)` for
`M = (polyThrBatchInst n I gs P).gates.length` and `n' = (compIndices n I).length`, the total
runtime is bounded by `O(E + (polyThrBatchN + 2 ^ n' + 1) * (polyThrBatchBaseW + 1) ^ (3c + 3))`.
-/
theorem polyThrColumnCountsTime_le_of_regime (c : ℕ) {n : ℕ} {I : List ℕ} {gs : List IntLTFCode}
    {P : F2Poly} (hI : I.length ≤ n)
    (hreg : let inst := polyThrBatchInst n I gs P
      (4 * inst.gates.length * (max 1 (inst.gates.length * 2)) ^ 2) ^ 9 ≤
        2 ^ (((compIndices n I).length + 1) / 2)) :
    let p : PolyThrBatchIn := ⟨n, I, gs, P⟩
    polyThrColumnCountsTime c p ≤
      (46 * 11 ^ c * 80 ^ (c + 1) + 1) *
        ((encPolyThrBatchIn p).length +
          (polyThrBatchN p + 2 ^ (compIndices n I).length + 1) *
            (polyThrBatchBaseW p + 1) ^ (3 * c + 3)) := by
  intro p
  set inst := polyThrBatchInst n I gs P
  set B := polyThrBatchBaseW p
  have hK : inst.maxFanIn ≤ 2 := maxFanIn_polyThrBatchInst_le n I gs P
  have hreg' : (4 * inst.gates.length *
      (max 1 (inst.gates.length * inst.maxFanIn)) ^ inst.maxFanIn) ^ 9 ≤
      2 ^ ((inst.n + 1) / 2) := by
    have hm : max 1 (inst.gates.length * inst.maxFanIn) ≤ max 1 (inst.gates.length * 2) :=
      max_le_max_left 1 (Nat.mul_le_mul_left _ hK)
    have hp : (max 1 (inst.gates.length * inst.maxFanIn)) ^ inst.maxFanIn ≤
        (max 1 (inst.gates.length * 2)) ^ 2 :=
      (Nat.pow_le_pow_left hm _).trans
        (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) hK)
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hp) 9).trans hreg
  have hw : ∀ g ∈ inst.gates, ∀ L ∈ g, L.weights.length ≤ inst.n := fun g hg L hL =>
    (weights_length_polyThrBatchInst n I gs P hg hL).le
  have heval := symAndThrEvalTime_le_of_regime c hreg' hw
  have hP_le : inst.n + inst.maxFanIn + inst.maxWeightBits + 1 ≤ 80 * (B + 1) ^ 3 := by
    obtain ⟨hnB, hIB, _, _, _, hampB⟩ := polyThrBatchBaseW_bounds p
    have hnB' : n ≤ B := hnB
    have hIB' : I.length ≤ B := hIB
    have hampB' : polyThrAmpBaseBits n gs P.degree ≤ 25 * B ^ 2 := hampB
    have hn_inst : inst.n ≤ B := ((List.length_filter_le _ _).trans (by simp)).trans hnB'
    have hW_inst := maxWeightBits_polyThrBatchInst_le hI gs P
    have hnsz : (n + 1).size ≤ B + 1 := (Nat.size_le_self _).trans (by omega)
    have hmul : (2 * I.length + 1) * polyThrAmpBaseBits n gs P.degree ≤
        (2 * B + 1) * (25 * B ^ 2) := Nat.mul_le_mul (by omega) hampB'
    nlinarith
  have hP_pow : (inst.n + inst.maxFanIn + inst.maxWeightBits + 1) ^ (c + 1) ≤
      80 ^ (c + 1) * (B + 1) ^ (3 * c + 3) :=
    (Nat.pow_le_pow_left hP_le (c + 1)).trans_eq (by
      rw [Nat.mul_pow, ← pow_mul, show 3 * (c + 1) = 3 * c + 3 by ring])
  have heval2 : symAndThrEvalTime c inst ≤
      46 * 11 ^ c * 80 ^ (c + 1) *
        ((polyThrBatchN p + 2 ^ (compIndices n I).length + 1) * (B + 1) ^ (3 * c + 3)) := by
    have h2m : 2 ^ inst.n + 1 ≤ polyThrBatchN p + 2 ^ (compIndices n I).length + 1 := by
      dsimp only [inst, polyThrBatchInst]; omega
    calc symAndThrEvalTime c inst
        ≤ 46 * 11 ^ c * ((2 ^ inst.n + 1) *
            (inst.n + inst.maxFanIn + inst.maxWeightBits + 1) ^ (c + 1)) := heval
      _ ≤ 46 * 11 ^ c * ((polyThrBatchN p + 2 ^ (compIndices n I).length + 1) *
            (80 ^ (c + 1) * (B + 1) ^ (3 * c + 3))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h2m hP_pow)
      _ = _ := by ring
  have hbox : linearPolyBox (encPolyThrBatchIn p).length
      (polyThrBatchN p + 2 ^ (compIndices n I).length) B c ≤
      (encPolyThrBatchIn p).length +
        (polyThrBatchN p + 2 ^ (compIndices n I).length + 1) * (B + 1) ^ (3 * c + 3) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))) _
  unfold polyThrColumnCountsTime
  have hC1 : 1 ≤ 46 * 11 ^ c * 80 ^ (c + 1) + 1 := Nat.succ_pos _
  nlinarith

end Cslib.Circuits.Boolean.ChenTalWang
