/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.BlockScanner
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.TreeReduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.BalancedParameters
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.FirstHalt
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.LinearSpace
public import CslibFrontier.Computability.TreeEval.Ary.Packed.QueryGateSpace
public import CslibFrontier.Computability.TreeEval.Ary.Packed.RawControllerNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.TreeEval.Ary.Packed.AssignmentLabelsCorrect
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared leaf and gate-vector `QueryMachine` subroutines

Subroutines and parameter bounds shared by `UnboundedCircuitSpace.Evaluator.UnboundedXor` and
`UnboundedCircuitSpace.Evaluator.DeMorgan`: packed-parameter definitions and encoding bounds,
`leafQM`, `gateVecQM` (reusing `BlockEvalParams` as the `QueryGate` context), and
`mem_DSPACE_sqrt_of_eval`.
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace.Evaluator

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Cslib.Complexity
open Cslib.TreeEval.Ary Cslib.TreeEval.Ary.Packed
open scoped RawController QueryGate
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open _root_.Turing.MultiTapePTM.BlockComputation
open _root_.Turing.MultiTapePTM.BlockComputation.BalancedParameters (blockWidth)

/-! ### 1. Packed-parameter setup -/

/-- Canonical encoded word of `(c, x)`. -/
abbrev evalWord {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n) : List Bool :=
  encUnboundedXorCircuitValue ⟨n, c, x⟩

/-- Packed chunk width `m` for a `g`-gate circuit. -/
abbrev evalM (g : ℕ) : ℕ := chunkWidth 2 (blockWidth g)

/-- Packed chunk count `r` for a `g`-gate circuit. -/
abbrev evalR (g : ℕ) : ℕ := chunkCount 2 (blockWidth g)

/-- Packed prime modulus `p` for a `g`-gate circuit. -/
@[expose] def evalP (g : ℕ) : ℕ := fieldModulus 2 (blockWidth g)

/-- Primality instance for `evalP g`. -/
scoped instance evalP_prime (g : ℕ) : Fact (evalP g).Prime := ⟨fieldModulus_prime 2 (blockWidth g)⟩

/-- Workspace scale `blockWidth c.size + ⌊log₂ |evalWord c x|⌋ + 1`. -/
abbrev evalS {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n) : ℕ :=
  blockWidth c.size + Nat.log2 (evalWord c x).length + 1

/-- Packed leaf encoding map for a `g`-gate circuit. -/
@[expose] def evalEncFn (g : ℕ) : (Fin (blockWidth g) → Bool) → Fin (evalR g) → ZMod (evalP g) :=
  fun bits u => ((Packed.packBits (le_chunkCount_mul (by decide)
    (BalancedParameters.blockWidth_pos g)) bits u).val : ZMod (evalP g))

/-- Packed gate-extension map for a `g`-gate circuit. -/
@[expose] noncomputable def evalExtFn (g : ℕ) :
    Gate 2 (blockWidth g) → (Fin 2 → Fin (evalR g) → ZMod (evalP g)) →
      Fin (evalR g) → ZMod (evalP g) :=
  Packed.gateExtension (d := 2)
    (alphabetEmbedding (by decide) (BalancedParameters.blockWidth_pos g))
    (Packed.packBits (le_chunkCount_mul (by decide) (BalancedParameters.blockWidth_pos g)))
    (Packed.unpackBits (le_chunkCount_mul (by decide) (BalancedParameters.blockWidth_pos g)))

/-- `BlockEvalParams` for circuit `c` at block `(j, i)` and assignment/chunk cursor `k`. -/
abbrev evalBlockParams {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (j i k : ℕ) :
    BlockEvalParams :=
  ⟨n, c.size, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length, blockWidth c.size, evalM c.size,
    evalR c.size, j, i, k⟩

/-- `QueryGate.Params` for circuit `c` at `(j, i, k)` and evaluation point `xv`. -/
abbrev evalGateParams {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (j i k : ℕ)
    (xv : Fin 2 → Fin (evalR c.size) → ZMod (evalP c.size)) : QueryGate.Params BlockEvalParams :=
  QueryGate.gateParams (s := 2 ^ evalM c.size) (evalBlockParams c j i k) xv

/-- Binary Tree Evaluation instance associated with `(c, x)` and root block `jOut`. -/
abbrev evalTree {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n) (jOut : ℕ) :=
  circuitSubtree n c.code.1 (List.ofFn x) (blockWidth c.size) jOut jOut le_rfl

private theorem evalBlockStep_congr_fns (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc₁ acc₂ V₁ V₂ : ℕ → Bool)
    (hacc : i ≠ 0 → ∀ u < b, acc₁ u = acc₂ u) (hV : i ≠ 0 → ∀ u < b, V₁ u = V₂ u) :
    evalBlockStep n gates x b j i acc₁ V₁ = evalBlockStep n gates x b j i acc₂ V₂ := by
  have hgate (out : List Bool) (t : ℕ) (ht : t < b) :
      evalBlockGate n gates x b j i acc₁ V₁ out t =
        evalBlockGate n gates x b j i acc₂ V₂ out t := by
    by_cases hv : j * b + t < gates.length
    · simp only [evalBlockGate, hv, ↓reduceDIte]
      have hinit : (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc₁ t) =
          (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc₂ t) := by
        split_ifs with hi
        · rfl
        · exact hacc hi t ht
      rw [hinit]
      congr 1
      funext cur w
      split_ifs with h1 h2 <;> try rfl
      cases i with
      | zero => omega
      | succ i' =>
        simp only [Nat.add_sub_cancel, Nat.succ_mul] at h2 ⊢
        rw [hV (Nat.succ_ne_zero i') _ (by omega)]
    · simp only [evalBlockGate, hv, ↓reduceDIte]
  have hpref : ∀ len ≤ b,
      evalBlockPrefix n gates x b j i acc₁ V₁ len =
        evalBlockPrefix n gates x b j i acc₂ V₂ len := fun len hlen => by
    induction len with
    | zero => rfl
    | succ len ih =>
      rw [evalBlockPrefix_succ, evalBlockPrefix_succ, ih (by omega), hgate _ len hlen]
  funext t
  simp only [evalBlockStep, evalBlockStepList, hpref b le_rfl]

private theorem length_encList_ofFn_le {k B : ℕ} (f : Fin k → ℕ)
    (hf : ∀ i, (encNat (f i)).length ≤ B) :
    (encList encNat (List.ofFn f)).length ≤ k * (2 * B + 1) := by
  simpa only [List.length_ofFn] using length_encList_le encNat (List.ofFn f) (b := B) fun _ hz => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    exact hf i

/-- Size and binary encoding-length bounds for `blockWidth g`, `evalM g`, `evalR g`. -/
theorem packedParams_bounds (g : ℕ) :
    0 < blockWidth g ∧ evalR g ≤ blockWidth g ∧ evalM g ≤ blockWidth g + 2 ∧
      evalR g * evalM g < blockWidth g + evalM g ∧
      (encNat (2 ^ evalM g)).length = evalM g + 1 ∧
      (encNat ((2 ^ evalM g) ^ (2 * evalR g))).length ≤ 2 * (blockWidth g + evalM g) + 1 := by
  have hb_pos : 0 < blockWidth g := BalancedParameters.blockWidth_pos g
  have h1 : evalM g ≤ (2 : ℕ).size + blockWidth g := chunkWidth_le 2 (blockWidth g)
  have h2 : (2 : ℕ).size = 2 := by decide
  have hrm := chunkCount_mul_lt (d := 2) (by decide) hb_pos
  refine ⟨hb_pos, chunkCount_le (by decide) hb_pos, by omega, hrm, ?_, ?_⟩
  · rw [length_encNat_eq_size, Nat.size_pow]
  · rw [← pow_mul, length_encNat_eq_size, Nat.size_pow]
    nlinarith

/-- Encoding-length bounds combining `packedParams_bounds` with `inst_length_bounds`. -/
theorem balancedParams_enc_bounds {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) :
    evalR c.size ≤ blockWidth c.size ∧ evalM c.size ≤ blockWidth c.size + 2 ∧
    evalR c.size * evalM c.size < blockWidth c.size + evalM c.size ∧
    (encNat (2 ^ evalM c.size)).length = evalM c.size + 1 ∧
    (encNat ((2 ^ evalM c.size) ^ (2 * evalR c.size))).length ≤
      2 * (blockWidth c.size + evalM c.size) + 1 ∧
    (encNat n).length ≤ Nat.log2 (evalWord c x).length + 4 ∧
    (encNat c.size).length ≤ Nat.log2 (evalWord c x).length + 4 ∧
    (encNat (Unbounded.encExtCircuit 1 ⟨n, c⟩).length).length ≤
      Nat.log2 (evalWord c x).length + 4 := by
  obtain ⟨hcirc_le, -, hg_le, hn_le⟩ := inst_length_bounds c x
  obtain ⟨-, hr_le, hm_le, hrm_lt, halph, hlim⟩ := packedParams_bounds c.size
  exact ⟨hr_le, hm_le, hrm_lt, halph, hlim,
    (length_encNat_le_log2 hn_le).trans (Nat.add_le_add_left (by decide) _),
    (length_encNat_le_log2 hg_le).trans (Nat.add_le_add_left (by decide) _),
    (length_encNat_le_log2 hcirc_le).trans (Nat.add_le_add_left (by decide) _)⟩

private theorem encBlockEvalParams_circuit_le {n j i k : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hj : j ≤ (evalWord c x).length) (hi : i ≤ (evalWord c x).length)
    (hk : k ≤ (2 ^ evalM c.size) ^ (2 * evalR c.size)) :
    (encBlockEvalParams (evalBlockParams c j i k)).length ≤ 600 * evalS c x := by
  obtain ⟨hr_le, hm_le, -, -, hlim, h1, h2, h3⟩ := balancedParams_enc_bounds c x
  have h4 := length_encNat_le_self (blockWidth c.size)
  have h5 := length_encNat_le_self (evalM c.size)
  have h6 := (length_encNat_le_self (evalR c.size)).trans hr_le
  have h7 := (length_encNat_le_log2 hj).trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _)
  have h8 := (length_encNat_le_log2 hi).trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _)
  have h9 := (length_encNat_mono hk).trans hlim
  enc_len [encBlockEvalParams_apply, evalBlockParams, evalS]

/-! ### 2. Leaf chunk-streaming machine (`leafQM`) -/

/-- State record of the leaf chunk-streaming query machine `leafQM`. -/
structure LeafState where
  /-- Packed chunk alphabet size `2 ^ m`. -/
  alphabet : ℕ
  /-- Number of packed chunks `r`. -/
  r : ℕ
  /-- Embedded single-pass block-evaluator state. -/
  evalSt : BlockEvalState
  /-- Number of chunks extracted so far. -/
  idx : ℕ
  /-- Accumulated base-`alphabet` chunks. -/
  chunks : List ℕ

/-- Binary encoding of `LeafState`. -/
enc_structure encLeafState : LeafState where
  alphabet : encNat, r : encNat, evalSt : encBlockEvalState,
  idx : encNat, chunks : (encList encNat)

/-- Initial state of `leafQM`. -/
@[expose] def leafInit (p : BlockEvalParams) (alphabet r : ℕ) : LeafState :=
  ⟨alphabet, r, blockEvalInit p, 0, []⟩

/-- Leaf chunk-streaming `QueryMachine`: runs `blockEvalQM`, then extracts `r` digits of
`outMask` via `gridDigit`. -/
def leafQM : QueryMachine LeafState where
  init := leafInit ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ 0 0
  query s := blockEvalQM.query s.evalSt
  next q :=
    if blockEvalQM.halted q.1.evalSt then
      { q.1 with
        idx := q.1.idx + 1
        chunks := q.1.chunks ++ [gridDigit q.1.alphabet q.1.evalSt.outMask q.1.idx] }
    else
      { q.1 with evalSt := blockEvalQM.next (q.1.evalSt, q.2) }
  emit _ := []
  halted s := blockEvalQM.halted s.evalSt && decide (s.r ≤ s.idx)
  finish _ := []

/-- Reply extracted from a halted `leafQM` state. -/
@[expose] def leafAnswer (s : LeafState) : RawController.Reply := ⟨1, s.chunks⟩

attribute [local fun_prop] blockEvalInit_inSpace blockEvalQM_query_inSpace
  blockEvalQM_next_inSpace blockEvalQM_halted_inSpace gridDigit_inSpace

/-- `leafInit` runs in linear space. -/
theorem leafInit_inSpace :
    ComputableInSpaceWithOutput (fun q : BlockEvalParams × ℕ × ℕ => leafInit q.1 q.2.1 q.2.2)
      (encProd encBlockEvalParams (encProd encNat encNat)) encLeafState
      fun q => (encProd encBlockEvalParams (encProd encNat encNat) q).length := by
  space [leafInit]

/-- Bundled native linear-space certificates for `leafQM`. -/
theorem leafQM_linearSpace : leafQM.LinearSpace encLeafState where
  query := by space [leafQM]
  next := by
    have : ComputableInSpaceWithOutput
        (fun q : LeafState × Option Bool => gridDigit q.1.alphabet q.1.evalSt.outMask q.1.idx)
        (QueryMachine.encStateRead encLeafState) encNat
        fun q => (QueryMachine.encStateRead encLeafState q).length :=
      budget_comp_linear gridDigit_inSpace
        (f := fun q : LeafState × Option Bool => ((q.1.alphabet, q.1.evalSt.outMask), q.1.idx))
        (by space)
    space [leafQM]
  emit := budget_const []
  halted := by space [leafQM]
  finish := budget_const []

/-- `leafAnswer` runs in linear space. -/
theorem leafAnswer_inSpace :
    ComputableInSpaceWithOutput leafAnswer encLeafState RawController.encReply
      fun s => (encLeafState s).length := by
  space [leafAnswer]

private theorem leafQM_phase1_run (w : List Bool) (alphabet r : ℕ) (stEnd : BlockEvalState)
    (hhalt : blockEvalQM.halted stEnd = true) (u : ℕ) (hu : u ≤ r) :
    leafQM.runFrom w ⟨alphabet, r, stEnd, 0, []⟩ u =
      ⟨alphabet, r, stEnd, u,
        List.ofFn fun k : Fin u => gridDigit alphabet stEnd.outMask k.val⟩ := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step]
    have hnh : leafQM.halted ⟨alphabet, r, stEnd, u,
        List.ofFn fun k : Fin u => gridDigit alphabet stEnd.outMask k.val⟩ = false := by
      simp only [leafQM, hhalt, Bool.true_and, decide_eq_false_iff_not]
      omega
    rw [hnh]
    simp only [Bool.false_eq_true, ↓reduceIte, leafQM, hhalt]
    congr 1
    rw [List.ofFn_succ']
    simp [List.concat_eq_append]

private theorem leafState_circuit_enc_le {n j idx : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hj_le : j ≤ (evalWord c x).length) {evalSt : BlockEvalState} {chunks : List ℕ}
    (heval : (encBlockEvalState evalSt).length ≤
      blockEvalSpaceBound (encBlockEvalParams (evalBlockParams c j 0 0)).length
        (blockWidth c.size) (evalWord c x).length)
    (hidx : idx ≤ evalR c.size)
    (hch : (encList encNat chunks).length ≤
      evalR c.size * (2 * (encNat (2 ^ evalM c.size)).length + 1)) :
    (encLeafState ⟨2 ^ evalM c.size, evalR c.size, evalSt, idx, chunks⟩).length ≤
      199998 * evalS c x := by
  obtain ⟨hr_le, hm_le, hrm_lt, halph_len, -, -, -, -⟩ := balancedParams_enc_bounds c x
  have hbp := encBlockEvalParams_circuit_le c x hj_le (Nat.zero_le _) (Nat.zero_le _)
  have hr_l := (length_encNat_le_self (evalR c.size)).trans hr_le
  have hidx_l := (length_encNat_mono hidx).trans hr_l
  have hrm_fr : evalR c.size * (2 * (encNat (2 ^ evalM c.size)).length + 1) ≤
      6 * (blockWidth c.size + evalM c.size) := by
    rw [halph_len]
    nlinarith
  dsimp only [blockEvalSpaceBound, evalS] at heval hbp ⊢
  enc_len [encLeafState_apply]

/-- Exact correctness and bounded workspace for `leafQM` on a circuit leaf block `j ≤ |w|`. -/
theorem leafQM_runs_circuit {n j : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hj_le : j ≤ (evalWord c x).length) :
    QueryMachine.BoundedHalt leafQM (evalWord c x) encLeafState
      (leafInit (evalBlockParams c j 0 0) (2 ^ evalM c.size) (evalR c.size))
      (199998 * evalS c x) fun st =>
        (leafAnswer st).tag = 1 ∧
        ∀ ch : Fin (evalR c.size), ((leafAnswer st).values.getD ch.val 0 : ZMod (evalP c.size)) =
          evalEncFn c.size
            (evalBlockStep n c.code.1 (List.ofFn x) (blockWidth c.size) j 0
              (fun _ => false) (fun _ => false)) ch := by
  set w := evalWord c x
  obtain ⟨T₀, stEnd, hrun₀, hpre₀, hbd₀, hhalt₀, -, hmask_lt, hmask_tb⟩ :=
    blockEvalQM_runs c x (evalBlockParams c j 0 0) rfl rfl rfl
  have hph0 : ∀ t ≤ T₀,
      leafQM.runFrom w (leafInit (evalBlockParams c j 0 0) (2 ^ evalM c.size) (evalR c.size)) t =
        ⟨2 ^ evalM c.size, evalR c.size,
          blockEvalQM.runFrom w (blockEvalInit (evalBlockParams c j 0 0)) t, 0, []⟩ := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hnh := hpre₀ t (by omega)
      rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step]
      simp only [leafQM]
      rw [hnh]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [QueryMachine.runFrom_succ, QueryMachine.step, hnh]
      rfl
  have hrun_end : leafQM.runFrom w (leafInit (evalBlockParams c j 0 0) (2 ^ evalM c.size)
        (evalR c.size)) (T₀ + evalR c.size) =
      ⟨2 ^ evalM c.size, evalR c.size, stEnd, evalR c.size,
        List.ofFn fun u : Fin (evalR c.size) =>
          gridDigit (2 ^ evalM c.size) stEnd.outMask u.val⟩ := by
    rw [QueryMachine.runFrom_add, hph0 T₀ le_rfl, hrun₀,
      leafQM_phase1_run w (2 ^ evalM c.size) (evalR c.size) stEnd hhalt₀ _ le_rfl]
  refine QueryMachine.BoundedHalt.of_halt (U := T₀ + evalR c.size)
    (by
      rw [hrun_end]
      simp [leafQM, hhalt₀])
    (by
      rw [hrun_end]
      refine ⟨rfl, fun ch => ?_⟩
      have htb0 : ∀ t : Fin (blockWidth c.size), stEnd.outMask.testBit t.val =
          evalBlockStep n c.code.1 (List.ofFn x) (blockWidth c.size) j 0
            (fun _ => false) (fun _ => false) t := fun t =>
        (hmask_tb t).trans (congrFun (evalBlockStep_congr_fns n c.code.1 (List.ofFn x)
          (blockWidth c.size) j 0 _ _ _ _ (fun h => (h rfl).elim) (fun h => (h rfl).elim)) t)
      simp only [leafAnswer, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left ch.isLt,
        Option.getD_some, evalEncFn,
        gridDigit_eq_packBits
          (le_chunkCount_mul (by decide) (BalancedParameters.blockWidth_pos c.size))
          hmask_lt htb0 ch])
    fun t ht => by
      by_cases ht0 : t ≤ T₀
      · rw [hph0 t ht0]
        exact leafState_circuit_enc_le c x hj_le (hbd₀ t ht0) (Nat.zero_le _) (by simp)
      · have hu : t - T₀ ≤ evalR c.size := by omega
        rw [show t = T₀ + (t - T₀) by omega, QueryMachine.runFrom_add, hph0 T₀ le_rfl, hrun₀,
          leafQM_phase1_run w (2 ^ evalM c.size) (evalR c.size) stEnd hhalt₀ _ hu]
        have hch := (length_encList_ofFn_le (B := (encNat (2 ^ evalM c.size)).length)
          (fun k : Fin (t - T₀) => gridDigit (2 ^ evalM c.size) stEnd.outMask k.val)
          fun _ => length_encNat_mono (Nat.mod_lt _ (Nat.two_pow_pos _)).le).trans
          (Nat.mul_le_mul_right _ hu)
        exact leafState_circuit_enc_le c x hj_le (hrun₀ ▸ hbd₀ T₀ le_rfl) hu hch

/-! ### 3. Coordinate interpolation (`interpQM`) and complete gate-vector loop (`gateVecQM`) -/

private structure ChunkCalleeState where
  alphabet : ℕ
  chunk : ℕ
  evalSt : BlockEvalState

private enc_structure encChunkCallee : ChunkCalleeState where
  alphabet : encNat, chunk : encNat, evalSt : encBlockEvalState

private def chunkCalleeQM : QueryMachine ChunkCalleeState where
  init := ⟨0, 0, blockEvalQM.init⟩
  query q := blockEvalQM.query q.evalSt
  next p := { p.1 with evalSt := blockEvalQM.next (p.1.evalSt, p.2) }
  emit _ := []
  halted q := blockEvalQM.halted q.evalSt
  finish _ := []

private def chunkCalleeAnswer (q : ChunkCalleeState) : ℕ :=
  gridDigit q.alphabet q.evalSt.outMask q.chunk

private def chunkStart (q : QueryGate.State BlockEvalParams) : ChunkCalleeState :=
  ⟨q.params.grid.alphabet, q.params.context.k,
    blockEvalInit { q.params.context with k := q.counter }⟩

private def interpTemplate : QueryGate.Params BlockEvalParams :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0⟩, [], 0⟩

private abbrev InterpState :=
  QueryGate.State BlockEvalParams ⊕ (QueryGate.State BlockEvalParams × ChunkCalleeState)

private abbrev encInterpState : InterpState ↪ List Bool :=
  QueryGate.encMachineState encBlockEvalParams encChunkCallee

private def interpQM : QueryMachine InterpState :=
  QueryGate.machine interpTemplate chunkCalleeQM chunkStart chunkCalleeAnswer

private def interpInitial (q : QueryGate.Params BlockEvalParams) : InterpState :=
  .inl (QueryGate.initial q)

private def interpAnswer : InterpState → ℕ :=
  Sum.elim (fun s => s.acc) (fun _ => 0)

private def interpCalleeBound {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (j i chBound : ℕ) : ℕ :=
  2 * (encNat (2 ^ evalM c.size)).length + 1 + (2 * (encNat chBound).length + 1) +
    blockEvalSpaceBound
      (encBlockEvalParams (evalBlockParams c j i ((2 ^ evalM c.size) ^ (2 * evalR c.size)))).length
      (blockWidth c.size) (evalWord c x).length

private theorem interpQM_runs_bounded {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (j i : ℕ)
    (xv : Fin 2 → Fin (evalR c.size) → ZMod (evalP c.size)) (chunk : Fin (evalR c.size)) :
    QueryMachine.BoundedHalt interpQM (evalWord c x) encInterpState
      (interpInitial (evalGateParams c j i chunk.val xv))
      (16 * ((QueryGate.encParams encBlockEvalParams
        (evalGateParams c j i chunk.val xv)).length + 1) +
        interpCalleeBound c x j i chunk.val + 2) fun st =>
        (interpAnswer st : ZMod (evalP c.size)) =
          evalExtFn c.size (circuitGate n c.code.1 (List.ofFn x) (blockWidth c.size) j i)
            xv chunk := by
  set w := evalWord c x
  have hb_pos : 0 < blockWidth c.size := BalancedParameters.blockWidth_pos c.size
  have hb_rm : blockWidth c.size ≤ evalR c.size * evalM c.size :=
    le_chunkCount_mul (by decide) hb_pos
  have hm_pos : 0 < evalM c.size := chunkWidth_pos (by decide) hb_pos
  let f := circuitGate n c.code.1 (List.ofFn x) (blockWidth c.size) j i
  let tbl := QueryGate.gateTable (Nat.two_pow_pos (evalM c.size)) (Packed.packBits hb_rm)
    (Packed.unpackBits hb_rm) f chunk
  have hlift := QueryMachine.runFrom_map (M := blockEvalQM) (N := chunkCalleeQM)
    (fun s => (⟨2 ^ evalM c.size, chunk.val, s⟩ : ChunkCalleeState)) w
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨U, hU, hUbd⟩ := QueryGate.exists_runFrom_sumState_encoding_le encBlockEvalParams
    encChunkCallee (evalGateParams c j i chunk.val xv) chunkCalleeQM chunkStart chunkCalleeAnswer
    w tbl (interpCalleeBound c x j i chunk.val) (Fact.out : (evalP c.size).Prime).pos
    (fun k hk => by
      have hst : chunkStart (QueryGate.sumState (evalGateParams c j i chunk.val xv) tbl k) =
          ⟨2 ^ evalM c.size, chunk.val, blockEvalInit (evalBlockParams c j i k)⟩ := by
        rw [chunkStart, QueryGate.sumState_counter]
        rfl
      obtain ⟨U, stEnd, hrun, hpre, hbd, hhalt, -, hmask_lt, hmask_tb⟩ :=
        blockEvalQM_runs c x (evalBlockParams c j i k) rfl rfl rfl
      refine ⟨U, fun t ht => hst.symm ▸ (hlift _ t).symm ▸ hpre t ht,
        hst.symm ▸ (hlift _ U).symm ▸ hrun.symm ▸ hhalt, ?_, fun t ht => ?_⟩
      · rw [hst, hlift, hrun]
        change gridDigit (2 ^ evalM c.size) stEnd.outMask chunk.val = tbl k
        rw [gridDigit_eq_packBits hb_rm hmask_lt hmask_tb chunk]
        dsimp only [tbl, QueryGate.gateTable, f, circuitGate]
        refine congrArg (fun g => (packBits hb_rm g chunk).val)
          (evalBlockStep_congr_fns n c.code.1 (List.ofFn x) (blockWidth c.size) j i _ _ _ _
            (fun _ u hu => ?_) (fun _ u hu => ?_)).symm
        · simp only [hu, ↓reduceDIte, AssignmentLabels.unpackBits_gridDigit hb_rm hm_pos k 0
            ⟨u, hu⟩, Fin.val_zero, Nat.zero_mul, Nat.zero_add]
        · simp only [hu, ↓reduceDIte, AssignmentLabels.unpackBits_gridDigit hb_rm hm_pos k 1
            ⟨u, hu⟩, Fin.val_one, Nat.one_mul]
      · rw [hst, hlift]
        have hkn : (encNat k).length ≤ (encNat ((2 ^ evalM c.size) ^ (2 * evalR c.size))).length :=
          length_encNat_mono hk.le
        have hlocal := hbd t ht
        dsimp only [interpCalleeBound, blockEvalSpaceBound, w, evalWord] at hlocal ⊢
        enc_len [encChunkCallee_apply, encBlockEvalParams_apply, evalBlockParams] at hlocal ⊢)
    (evalGateParams c j i chunk.val xv).limit le_rfl
  have hrun_eq : ∀ t, interpQM.runFrom w (interpInitial (evalGateParams c j i chunk.val xv)) t =
      (QueryGate.machine (evalGateParams c j i chunk.val xv)
        chunkCalleeQM chunkStart chunkCalleeAnswer).runFrom w
        (.inl (QueryGate.initial (evalGateParams c j i chunk.val xv))) t :=
    QueryMachine.runFrom_map id w (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) _
  refine QueryMachine.BoundedHalt.of_halt (U := U) ?_ ?_ fun t ht => hrun_eq t ▸ hUbd t ht
  · rw [hrun_eq U, hU]
    exact decide_eq_true (QueryGate.sumState_counter .. ▸ le_rfl)
  · rw [hrun_eq U, hU]
    exact Packed.counterGateExtension_eq (p := evalP c.size) (Nat.two_pow_pos (evalM c.size))
      (alphabetEmbedding (by decide) hb_pos) (fun _ => rfl) (Packed.packBits hb_rm)
      (Packed.unpackBits hb_rm) f xv chunk

/-- Parameter record for the gate-vector loop: interpolation parameters and chunk count. -/
structure GateVecParams where
  /-- Interpolation parameters (with `context.k` overwritten per chunk iteration). -/
  gate : QueryGate.Params BlockEvalParams
  /-- Number of output coordinates to interpolate. -/
  count : ℕ

/-- Binary encoding of `GateVecParams`. -/
enc_structure encGateVecParams : GateVecParams where
  gate : (QueryGate.encParams encBlockEvalParams), count : encNat

private structure GateVecCaller where
  params : GateVecParams
  chunk : ℕ
  values : List ℕ

private enc_structure encGateVecCaller : GateVecCaller where
  params : encGateVecParams, chunk : encNat, values : (encList encNat)

private abbrev GateVecRaw := GateVecCaller ⊕ (GateVecCaller × InterpState)

private abbrev encGateVecRaw : GateVecRaw ↪ List Bool :=
  encSum encGateVecCaller (encProd encGateVecCaller encInterpState)

/-- State space of the complete gate-vector `QueryMachine`. -/
inductive GateVecState : Type where
  | private mk : GateVecRaw → GateVecState

private def GateVecState.raw : GateVecState → GateVecRaw
  | .mk r => r

/-- Binary encoding of `GateVecState`. -/
def encGateVecState : GateVecState ↪ List Bool where
  toFun s := encGateVecRaw s.raw
  inj' a b h := by
    cases a
    cases b
    exact congrArg GateVecState.mk (encGateVecRaw.injective h)

private def setInterpChunk (q : QueryGate.Params BlockEvalParams) (chunk : ℕ) :
    QueryGate.Params BlockEvalParams :=
  { q with context := { q.context with k := chunk } }

private def gateVecStart (s : GateVecCaller) : InterpState :=
  interpInitial (setInterpChunk s.params.gate s.chunk)

private def gateVecResume (s : GateVecCaller) (ret : InterpState) : GateVecCaller :=
  ⟨s.params, s.chunk + 1, s.values ++ [interpAnswer ret % s.params.gate.grid.modulus]⟩

private def gateVecRequest (s : GateVecCaller) : Option InterpState :=
  if s.chunk < s.params.count then some (gateVecStart s) else none

private def gateVecCaller : QueryMachine GateVecCaller where
  init := ⟨⟨interpTemplate, 0⟩, 0, []⟩
  query _ := 0
  next := Prod.fst
  emit _ := []
  halted s := decide (s.params.count ≤ s.chunk)
  finish _ := []

private def gateVecRawQM : QueryMachine GateVecRaw :=
  gateVecCaller.withCalls interpQM gateVecRequest gateVecResume

/-- Complete gate-vector `QueryMachine` looping `interpQM` across chunks `0, …, count - 1`. -/
def gateVecQM : QueryMachine GateVecState where
  init := ⟨gateVecRawQM.init⟩
  query s := gateVecRawQM.query s.raw
  next p := ⟨gateVecRawQM.next (p.1.raw, p.2)⟩
  emit _ := []
  halted s := gateVecRawQM.halted s.raw
  finish _ := []

/-- Initial `GateVecState` with empty output prefix and chunk cursor `0`. -/
def gateVecInitial (params : GateVecParams) : GateVecState := ⟨.inl ⟨params, 0, []⟩⟩

/-- Reply extracted from a halted `gateVecQM` state. -/
def gateVecAnswer (s : GateVecState) : RawController.Reply :=
  s.raw.elim (fun c => ⟨0, c.values⟩) (fun _ => ⟨0, []⟩)

/-- Bundled native linear-space certificates for `gateVecQM`. -/
theorem gateVecQM_linearSpace : gateVecQM.LinearSpace encGateVecState := by
  have hca : ComputableInSpaceWithOutput chunkCalleeAnswer encChunkCallee encNat
      fun s => (encChunkCallee s).length :=
    (budget_comp_linear gridDigit_inSpace
      (f := fun s : ChunkCalleeState => ((s.alphabet, s.evalSt.outMask), s.chunk))
      (by space)).of_enc_eq fun _ => rfl
  have hcs : ComputableInSpaceWithOutput chunkStart (QueryGate.encState encBlockEvalParams)
      encChunkCallee fun s => (QueryGate.encState encBlockEvalParams s).length := by
    have : ComputableInSpaceWithOutput
        (fun s : QueryGate.State BlockEvalParams =>
          blockEvalInit { s.params.context with k := s.counter })
        (QueryGate.encState encBlockEvalParams) encBlockEvalState
        fun s => (QueryGate.encState encBlockEvalParams s).length :=
      budget_comp_linear blockEvalInit_inSpace (by space)
    space [chunkStart]
  have hia : ComputableInSpaceWithOutput interpAnswer encInterpState encNat
      fun s => (encInterpState s).length :=
    sumElim (QueryGate.encState_acc_budget encBlockEvalParams (budget_id (.refl _)))
      (budget_const (encB := encNat) 0)
  have hraw : gateVecRawQM.LinearSpace encGateVecRaw :=
    QueryMachine.LinearSpace.withCalls
      { query := budget_const 0, next := fst _ _, emit := budget_const [],
        halted := by space [gateVecCaller], finish := budget_const [] }
      (QueryGate.machine_query_inSpace encBlockEvalParams encChunkCallee interpTemplate
        chunkCalleeQM chunkStart chunkCalleeAnswer (by space [chunkCalleeQM]) hcs)
      (QueryGate.machine_next_inSpace encBlockEvalParams encChunkCallee interpTemplate
        chunkCalleeQM chunkStart chunkCalleeAnswer (by space [chunkCalleeQM])
        (by space [chunkCalleeQM]) hcs hca)
      (QueryGate.machine_halted_inSpace encBlockEvalParams encChunkCallee interpTemplate
        chunkCalleeQM chunkStart chunkCalleeAnswer)
      (by space [gateVecRequest, gateVecStart, interpInitial, QueryGate.initial, setInterpChunk])
      (by space [gateVecResume])
  exact
    { query := hraw.query.of_encIn_eq GateVecState.raw fun _ => rfl
      next := (hraw.next.of_encIn_eq (fun p : GateVecState × Option Bool => (p.1.raw, p.2))
        fun _ => rfl).of_enc_eq fun _ => rfl
      emit := budget_const []
      halted := hraw.halted.of_encIn_eq GateVecState.raw fun _ => rfl
      finish := budget_const [] }

/-- `gateVecInitial` runs in linear space. -/
theorem gateVecInitial_inSpace :
    ComputableInSpaceWithOutput gateVecInitial encGateVecParams encGateVecState
      fun p => (encGateVecParams p).length :=
  (show ComputableInSpaceWithOutput (fun p : GateVecParams => (.inl ⟨p, 0, []⟩ : GateVecRaw))
    encGateVecParams encGateVecRaw fun p => (encGateVecParams p).length by space).of_enc_eq
      fun _ => rfl

/-- `gateVecAnswer` runs in linear space. -/
theorem gateVecAnswer_inSpace :
    ComputableInSpaceWithOutput gateVecAnswer encGateVecState RawController.encReply
      fun s => (encGateVecState s).length :=
  (show ComputableInSpaceWithOutput
    (Sum.elim (fun c : GateVecCaller => (⟨0, c.values⟩ : RawController.Reply))
      (fun _ : GateVecCaller × InterpState => ⟨0, []⟩))
    encGateVecRaw RawController.encReply fun s => (encGateVecRaw s).length by space).of_encIn_eq
      GateVecState.raw fun _ => rfl

private def gateVecCallerSpace (params : GateVecParams) : ℕ :=
  8 * ((encGateVecParams params).length + 1) +
    params.count * (2 * (encNat params.gate.grid.modulus).length + 1)

private def gateVecCalleeBound {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (j i : ℕ) (xv : Fin 2 → Fin (evalR c.size) → ZMod (evalP c.size)) : ℕ :=
  16 * ((QueryGate.encParams encBlockEvalParams
    (evalGateParams c j i (evalR c.size) xv)).length + 1) +
    interpCalleeBound c x j i (evalR c.size) + 2

private def gateVecTotalBound {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (j i : ℕ) (xv : Fin 2 → Fin (evalR c.size) → ZMod (evalP c.size)) : ℕ :=
  2 * gateVecCallerSpace ⟨evalGateParams c j i 0 xv, evalR c.size⟩ +
    gateVecCalleeBound c x j i xv + 2

private theorem gateVec_space_le {n j i : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (hj_le : j ≤ (evalWord c x).length) (hi_le : i ≤ (evalWord c x).length)
    (xv : Fin 2 → Fin (evalR c.size) → ZMod (evalP c.size)) :
    gateVecTotalBound c x j i xv ≤ 199998 * evalS c x := by
  have hb_pos : 0 < blockWidth c.size := BalancedParameters.blockWidth_pos c.size
  obtain ⟨hr_le, hm_le, -, halph, hlim, -, -, -⟩ := balancedParams_enc_bounds c x
  have hr_l := (length_encNat_le_self (evalR c.size)).trans hr_le
  have h2r_l : (encNat (2 * evalR c.size)).length ≤ 2 * blockWidth c.size :=
    (length_encNat_le_self _).trans (by omega)
  have hp_l : (encNat (evalP c.size)).length ≤ 2 * evalM c.size + 2 :=
    (length_encNat_eq_size _).symm ▸ fieldModulus_size_le (d := 2) (by decide) hb_pos
  have hr_p : evalR c.size * (2 * (encNat (evalP c.size)).length + 1) ≤
      9 * (blockWidth c.size + evalM c.size) := by
    rw [length_encNat_eq_size]
    exact chunkCount_mul_framed_fieldModulus_size_le (by decide) hb_pos 2
  have hpt_len : (encList encNat (List.ofFn fun a : Fin (2 * evalR c.size) =>
      (blocksEquiv.symm xv a).val)).length ≤ 18 * (blockWidth c.size + evalM c.size) := by
    have hl := length_encList_ofFn_le (B := (evalP c.size).size)
      (fun a : Fin (2 * evalR c.size) => (blocksEquiv.symm xv a).val) fun a =>
        (length_encNat_eq_size _).symm ▸ Nat.size_le_size (ZMod.val_lt _).le
    rw [Nat.mul_assoc, ← length_encNat_eq_size] at hl
    omega
  have hqpar_le (ch : ℕ) (hch : ch ≤ evalR c.size) :
      (QueryGate.encParams encBlockEvalParams (evalGateParams c j i ch xv)).length ≤
        1500 * evalS c x := by
    have h1 : 2 ^ (2 * evalR c.size) ≤ (2 ^ evalM c.size) ^ (2 * evalR c.size) :=
      Nat.pow_le_pow_left
        (Nat.le_self_pow (chunkWidth_pos (d := 2) (by decide) hb_pos).ne' 2) _
    have h2 : evalR c.size < 2 ^ (2 * evalR c.size) :=
      lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    have hc := encBlockEvalParams_circuit_le (k := ch) c x hj_le hi_le (by omega)
    dsimp only [evalS] at hc ⊢
    enc_len [QueryGate.encParams_apply, QueryGate.encGridParams_apply, evalGateParams,
      QueryGate.gateParams]
  have hmaxP_len := encBlockEvalParams_circuit_le c x hj_le hi_le le_rfl
  have hq0 := hqpar_le 0 (Nat.zero_le _)
  have hqmax := hqpar_le (evalR c.size) le_rfl
  have hmod : (evalGateParams c j i 0 xv).grid.modulus = evalP c.size := rfl
  dsimp only [gateVecTotalBound, gateVecCalleeBound, gateVecCallerSpace, interpCalleeBound,
    blockEvalSpaceBound, evalS] at hq0 hqmax hmaxP_len ⊢
  rw [hmod]
  enc_len [encGateVecParams_apply, encGateVecParamsFields]

/-- Exact correctness and bounded workspace for `gateVecQM` on an internal node `(j, i)`. -/
theorem gateVecQM_runs_circuit {n j i : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (hj_le : j ≤ (evalWord c x).length) (hi_le : i ≤ (evalWord c x).length)
    (xv : Fin 2 → Fin (evalR c.size) → ZMod (evalP c.size)) :
    QueryMachine.BoundedHalt gateVecQM (evalWord c x) encGateVecState
      (gateVecInitial ⟨evalGateParams c j i 0 xv, evalR c.size⟩)
      (199998 * evalS c x) fun st =>
        ∀ ch : Fin (evalR c.size),
          ((gateVecAnswer st).values.getD ch.val 0 : ZMod (evalP c.size)) =
            evalExtFn c.size (circuitGate n c.code.1 (List.ofFn x) (blockWidth c.size) j i)
              xv ch := by
  classical
  set w := evalWord c x
  let params : GateVecParams := ⟨evalGateParams c j i 0 xv, evalR c.size⟩
  choose times hpre hhalt hscalar hsize using fun ch : Fin (evalR c.size) =>
    interpQM_runs_bounded c x j i xv ch
  let vals (ch : ℕ) : ℕ :=
    if hch : ch < evalR c.size then
      interpAnswer (interpQM.runFrom w (interpInitial (evalGateParams c j i ch xv))
        (times ⟨ch, hch⟩))
    else 0
  let pref (k : ℕ) : GateVecCaller := ⟨params, k, List.ofFn fun u : Fin k => vals u % evalP c.size⟩
  have hpref_le (k : ℕ) (hk : k ≤ evalR c.size) :
      (encGateVecCaller (pref k)).length ≤ gateVecCallerSpace params := by
    have hck := length_encNat_mono hk
    have hl := (length_encList_ofFn_le (B := (encNat (evalP c.size)).length)
      (fun u : Fin k => vals u % evalP c.size)
      fun _ => length_encNat_mono (Nat.mod_lt _ (Fact.out : (evalP c.size).Prime).pos).le).trans
      (Nat.mul_le_mul_right _ hk)
    dsimp only [pref, gateVecCallerSpace, params, evalGateParams, QueryGate.gateParams] at *
    enc_len [encGateVecCaller_apply, encGateVecParams_apply]
  obtain ⟨U, hU, hUbd⟩ := QueryMachine.exists_runFrom_chain_encoding_le (M := gateVecRawQM) (w := w)
    encGateVecRaw (B := gateVecTotalBound c x j i xv) (fun k => .inl (pref k)) (evalR c.size)
    (by
      have h0 := hpref_le 0 (Nat.zero_le _)
      enc_len [encGateVecRaw, gateVecTotalBound, params] at h0 ⊢)
    (fun k hk => by
      let ch : Fin (evalR c.size) := ⟨k, hk⟩
      have hres : gateVecResume (pref k)
          (interpQM.runFrom w (gateVecStart (pref k)) (times ch)) = pref (k + 1) := by
        simp only [gateVecResume, gateVecStart, setInterpChunk, pref, params,
          GateVecCaller.mk.injEq, List.ofFn_succ_last, Fin.val_castSucc, Fin.val_last,
          vals, hk, ↓reduceDIte, ch, true_and]
        rfl
      have hnh : gateVecCaller.halted (pref k) = false := decide_eq_false (Nat.not_le.mpr hk)
      have hreq : gateVecRequest (pref k) = some (gateVecStart (pref k)) := ite_eq_left hk
      refine ⟨times ch + 2, hres ▸ QueryMachine.withCalls_runFrom_call gateVecCaller interpQM
        gateVecRequest gateVecResume w (pref k) (gateVecStart (pref k)) (times ch)
        hnh hreq (hpre ch) (hhalt ch),
        QueryMachine.withCalls_runFrom_call_encoding_le gateVecCaller interpQM
          gateVecRequest gateVecResume w encGateVecCaller encInterpState
          (C := gateVecCallerSpace params) (D := gateVecCalleeBound c x j i xv)
          hnh hreq (hpre ch) (hhalt ch) (hpref_le k hk.le) (hres ▸ hpref_le (k + 1) hk)
          fun t' ht' => (hsize ch t' ht').trans <| by
            have hkn := length_encNat_mono hk.le
            enc_len [gateVecCalleeBound, interpCalleeBound, QueryGate.encParams_apply,
              QueryGate.encGridParams_apply, evalGateParams, QueryGate.gateParams,
              encBlockEvalParams_apply, evalBlockParams, ch]⟩)
  refine QueryMachine.BoundedHalt.map GateVecState.mk
    (QueryMachine.BoundedHalt.of_halt (M := gateVecRawQM) (encS := encGateVecRaw)
      (start := .inl (pref 0)) (U := U) (hU.symm ▸ decide_eq_true le_rfl)
      (by
        intro ch
        rw [hU]
        simp only [gateVecAnswer, GateVecState.raw, Sum.elim_inl, pref, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, dite_eq_left ch.isLt, Option.getD_some, ZMod.natCast_mod]
        simpa only [vals, ch.isLt, ↓reduceDIte] using hscalar ch)
      fun t ht => (hUbd t ht).trans (gateVec_space_le c x hj_le hi_le xv))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ h => h) fun _ h => h

/-! ### 4. Lifting `O(√(g log g) + log |enc|)` circuit evaluation to `DSPACE(√(L log L))` -/

/-- Lifts any `O(√(size(x) · (⌊log₂ size(x)⌋ + 1)) + ⌊log₂ |enc x|⌋ + 1)`-space Boolean
evaluator whose size is bounded by `|enc x|` to `DSPACE enc (fun L => √(L log L))`. -/
theorem mem_DSPACE_sqrt_of_eval {α : Type} (enc : α ↪ List Bool) (P : Set α)
    (eval : α → Bool) (size : α → ℕ)
    (hmem : ∀ x, x ∈ P ↔ eval x = true)
    (hsize : ∀ x, size x ≤ (enc x).length)
    (hcomp : ∃ time c, ComputableInTimeAndSpace eval enc encBool time
      (fun x => c * (Nat.sqrt (size x * (Nat.log2 (size x) + 1)) +
        Nat.log2 (enc x).length + 1))) :
    P ∈ DSPACE enc (fun L => Nat.sqrt (L * (Nat.log2 L + 1))) := by
  obtain ⟨time, c, k, Q, hfin, tm, htm⟩ := hcomp
  refine mem_DSPACE_iff.mpr ⟨3 * c, 3 * c, time, k, Q, hfin, tm, fun x => ?_⟩
  obtain ⟨hout', htime, hspace⟩ := htm x
  have hout : indicator P x = eval x := by
    by_cases h : x ∈ P
    · simp [indicator, h, (hmem x).mp h]
    · simp only [indicator, h]
      cases hv : eval x
      · rfl
      · exact absurd ((hmem x).mpr hv) h
  refine ⟨hout ▸ hout', htime, hspace.mono ?_⟩
  set g := size x
  set L := (enc x).length
  have hsqrt_mono := Nat.sqrt_le_sqrt
    (Nat.mul_le_mul (hsize x) (Nat.add_le_add_right (Nat.log2_mono_le (hsize x)) 1))
  have hlog_le_sqrt : Nat.log2 L ≤ Nat.sqrt (L * (Nat.log2 L + 1)) + 1 := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · simp [hL]
    · have := Nat.le_sqrt.mpr
        (by nlinarith [Nat.log2_le_self L] : Nat.log2 L * Nat.log2 L ≤ L * (Nat.log2 L + 1))
      omega
  dsimp only [g, L] at hsqrt_mono hlog_le_sqrt ⊢
  calc c * (Nat.sqrt (size x * (Nat.log2 (size x) + 1)) + Nat.log2 (enc x).length + 1)
      ≤ c * (3 * Nat.sqrt ((enc x).length * (Nat.log2 (enc x).length + 1)) + 3) :=
        Nat.mul_le_mul_left c (by omega)
    _ = 3 * c * Nat.sqrt ((enc x).length * (Nat.log2 (enc x).length + 1)) + 3 * c := by ring

end Cslib.Complexity.UnboundedCircuitSpace.Evaluator
