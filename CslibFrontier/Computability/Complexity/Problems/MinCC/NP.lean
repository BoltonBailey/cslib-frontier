/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Minimum deterministic communication complexity (`MinCC`) and membership in `NP`

An instance `(rows, k)` of `MinCC` (`Cslib.Complexity.MinCCInstance`) specifies a Boolean
communication matrix by its list of rows (`encBoolMatrix := encList encBits`) together with a
binary depth bound `k` (`encNat`). The instance belongs to `Cslib.Complexity.MinCC` when `rows`
is rectangular (`MinCCInstance.IsRectangular`) and its deterministic communication complexity
`Cslib.Communication.Protocol.ecomplexityFun x.matrix` is at most `k`, after [Yao1979] and
[HiraharaIlangoLoff2025].

Membership in `NP` (`MinCC.mem_NP`) represents a protocol tree of depth at most
`min (⌈log₂ m⌉ + 1) k` (where `m` is the number of rows) as a flat table of at most `8 * (m + 1)`
nodes (`ProtoNode`), each storing `(isLeaf, flag)`, unary child indices `(leftIdx, rightIdx)`,
and a partition bit-vector `sendBits`. Every `m × n` Boolean matrix has deterministic
communication complexity at most `⌈log₂ m⌉ + 1` (`Protocol.ecomplexityFun_le_clog_card_succ`),
so capping the depth budget at `⌈log₂ m⌉ + 1` keeps certificates of quadratic length in the
encoded instance even when `k` is written in binary.

## Main definitions

* `Cslib.Complexity.MinCCInstance`: instance `(rows, k)` of `MinCC`.
* `Cslib.Complexity.encBoolMatrix`, `Cslib.Complexity.encMinCCInstance`: encodings of Boolean
  matrices and `MinCC` instances.
* `Cslib.Complexity.MinCCInstance.numRows`, `Cslib.Complexity.MinCCInstance.numCols`,
  `Cslib.Complexity.MinCCInstance.IsRectangular`, `Cslib.Complexity.MinCCInstance.matrix`,
  `Cslib.Complexity.MinCCInstance.ofMatrix`: matrix interface for `MinCCInstance`.
* `Cslib.Complexity.MinCC`: the `MinCC` decision problem.

## Main results

* `Cslib.Complexity.ofMatrix_mem_MinCC_iff`: `MinCCInstance.ofMatrix M k ∈ MinCC ↔
  Protocol.ecomplexityFun M ≤ k`.
* `Cslib.Complexity.MinCC.mem_NP`: `MinCC ∈ NP encMinCCInstance`.

## References

* [S. Hirahara, R. Ilango, B. Loff, *Communication Complexity is NP-hard*][HiraharaIlangoLoff2025]
* [A. C.-C. Yao, *Some Complexity Questions Related to Distributive Computing*][Yao1979]
-/

public section

namespace Cslib.Complexity

open Cslib.Communication Turing.MultiTapeTM ComputableInPolyTime

/-- An instance `(rows, k)` of **Minimum Deterministic Communication Complexity (`MinCC`)**. -/
@[ext]
structure MinCCInstance where
  /-- The rows of the Boolean communication matrix. -/
  rows : List (List Bool)
  /-- The target upper bound on deterministic communication complexity. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of a Boolean communication matrix as a list of row bit-vectors. -/
abbrev encBoolMatrix : List (List Bool) ↪ List Bool := encList encBits

/-- Encoding of `MinCCInstance` as a framed Boolean matrix followed by the target depth in
binary. -/
enc_structure encMinCCInstance : MinCCInstance where
  rows : encBoolMatrix,
  k : encNat

attribute [fun_prop] encMinCCInstance_rows_polyTime encMinCCInstance_k_polyTime
  encMinCCInstance_mk_polyTime

namespace MinCCInstance

/-- The number of rows of a `MinCC` instance. -/
@[expose] def numRows (x : MinCCInstance) : ℕ := x.rows.length

/-- The number of columns of a `MinCC` instance, read from its first row (or `0` when empty). -/
@[expose] def numCols (x : MinCCInstance) : ℕ := (x.rows.headD []).length

/-- A `MinCC` instance is rectangular when every row has length `numCols`. -/
@[expose] def IsRectangular (x : MinCCInstance) : Prop :=
  ∀ r ∈ x.rows, r.length = x.numCols

/-- The Boolean communication matrix represented by `x`. -/
@[expose] def matrix (x : MinCCInstance) : Fin x.numRows → Fin x.numCols → Bool :=
  fun i j => (x.rows[i]).getD j.val false

/-- Build a `MinCCInstance` from an explicit `m × n` Boolean matrix `M` and target depth `k`. -/
@[expose] def ofMatrix {m n : ℕ} (M : Fin m → Fin n → Bool) (k : ℕ) : MinCCInstance :=
  ⟨List.ofFn fun i => List.ofFn (M i), k⟩

@[simp] theorem numRows_ofMatrix {m n : ℕ} (M : Fin m → Fin n → Bool) (k : ℕ) :
    (ofMatrix M k).numRows = m := by
  simp [ofMatrix, numRows]

theorem numCols_ofMatrix {m n : ℕ} (hm : 0 < m) (M : Fin m → Fin n → Bool) (k : ℕ) :
    (ofMatrix M k).numCols = n := by
  cases m <;> simp_all [ofMatrix, numCols, List.ofFn_succ]

theorem isRectangular_ofMatrix {m n : ℕ} (M : Fin m → Fin n → Bool) (k : ℕ) :
    (ofMatrix M k).IsRectangular := by
  cases m with
  | zero => simp [IsRectangular, ofMatrix]
  | succ m =>
    rw [IsRectangular, numCols_ofMatrix (Nat.succ_pos m)]
    simp [ofMatrix]

end MinCCInstance

/-- Minimum Deterministic Communication Complexity (`MinCC`), after [Yao1979] and
[HiraharaIlangoLoff2025]: rectangular Boolean matrices whose deterministic communication complexity
(`Protocol.ecomplexityFun`) is at most the threshold `k`. -/
@[expose] def MinCC : Set MinCCInstance :=
  {x | x.IsRectangular ∧ Protocol.ecomplexityFun x.matrix ≤ x.k}

/-- Membership of an explicit `m × n` matrix in `MinCC` is equivalent to bounding
`Protocol.ecomplexityFun`. -/
theorem ofMatrix_mem_MinCC_iff {m n : ℕ} (M : Fin m → Fin n → Bool) (k : ℕ) :
    MinCCInstance.ofMatrix M k ∈ MinCC ↔ Protocol.ecomplexityFun M ≤ k := by
  simp only [MinCC, Set.mem_ofPred_eq, MinCCInstance.isRectangular_ofMatrix, true_and]
  cases m with
  | zero =>
    have h0 {m' n' : ℕ} (hm' : m' = 0) (f : Fin m' → Fin n' → Bool) :
        Protocol.ecomplexityFun f ≤ k :=
      (Protocol.ecomplexityFun_le_iff.2 ⟨.output false,
        funext₂ fun i _ => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt hm')).elim, le_rfl⟩).trans
        (by exact_mod_cast Nat.zero_le k)
    exact iff_of_true (h0 (MinCCInstance.numRows_ofMatrix M k) _) (h0 rfl _)
  | succ m =>
    have hr : (MinCCInstance.ofMatrix M k).numRows = m + 1 := MinCCInstance.numRows_ofMatrix M k
    have hc : (MinCCInstance.ofMatrix M k).numCols = n :=
      MinCCInstance.numCols_ofMatrix (Nat.succ_pos m) M k
    have hmat (i : Fin (MinCCInstance.ofMatrix M k).numRows)
        (j : Fin (MinCCInstance.ofMatrix M k).numCols) :
        (MinCCInstance.ofMatrix M k).matrix i j = M (i.cast hr) (j.cast hc) := by
      have hi : i.val < (List.ofFn fun a => List.ofFn (M a)).length :=
        List.length_ofFn.symm ▸ Nat.lt_of_lt_of_eq i.isLt hr
      change ((List.ofFn fun a => List.ofFn (M a))[i.val]'hi).getD j.val false = _
      rw [List.getElem_ofFn,
        List.getD_eq_getElem _ _ (List.length_ofFn.symm ▸ Nat.lt_of_lt_of_eq j.isLt hc),
        List.getElem_ofFn]
      rfl
    have h1 : Protocol.ecomplexityFun (MinCCInstance.ofMatrix M k).matrix ≤
        Protocol.ecomplexityFun M :=
      (funext₂ hmat).symm ▸ Protocol.ecomplexityFun_comap_le M (Fin.cast hr) (Fin.cast hc)
    have h2 : Protocol.ecomplexityFun M ≤
        Protocol.ecomplexityFun (MinCCInstance.ofMatrix M k).matrix := by
      have heq : M = fun i j =>
          (MinCCInstance.ofMatrix M k).matrix (i.cast hr.symm) (j.cast hc.symm) :=
        funext₂ fun i j => by simp [hmat]
      conv_lhs => rw [heq]
      exact Protocol.ecomplexityFun_comap_le _ (Fin.cast hr.symm) (Fin.cast hc.symm)
    exact ⟨h2.trans, h1.trans⟩

/-! ### Membership in `NP` -/

namespace MinCC

/-- A single flat protocol-tree node `(isLeaf, flag, leftIdx, rightIdx, sendBits)`. -/
private structure ProtoNode where
  /-- Whether this node is an output leaf. -/
  isLeaf : Bool
  /-- Output bit at a leaf, or speaker bit (`false` = Alice, `true` = Bob) at an internal node. -/
  flag : Bool
  /-- Index of the `false`-branch child node (unary). -/
  leftIdx : ℕ
  /-- Index of the `true`-branch child node (unary). -/
  rightIdx : ℕ
  /-- Party message bit-vector indexed by the active player's input. -/
  sendBits : List Bool

/-- Private flattened right-nested `encProd` framing for `ProtoNode`: `isLeaf` (`encBool`),
`flag` (`encBool`), unary child indices `leftIdx` and `rightIdx` (`encUnary`), and `sendBits`
(`encBits`) in field order. Purely private witness encoding inside `MinCC.mem_NP`; does not affect
the public `encMinCCInstance` encoding. -/
private enc_structure encProtoNode : ProtoNode where
  isLeaf : encBool, flag : encBool, leftIdx : encUnary, rightIdx : encUnary, sendBits : encBits

/-- Encoding of a flat protocol-tree table. -/
private abbrev encProtoTable : List ProtoNode ↪ List Bool := encList encProtoNode

private def defaultNode : ProtoNode := ⟨true, false, 0, 0, []⟩

private def protoNodeDecoder : Decoder encProtoNode :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool
    (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.bits)))).map
    (fun ⟨isLeaf, flag, l, r, bits⟩ => ⟨isLeaf, flag, l, r, bits⟩)
    (fun nd => (nd.isLeaf, nd.flag, nd.leftIdx, nd.rightIdx, nd.sendBits))
    (fun _ => rfl) (fun _ => rfl)

private def protoTableDecoder : Decoder encProtoTable :=
  Decoder.list protoNodeDecoder

/-- One transition step of a flat protocol table on input `(i, j)`, clamping out-of-range child
indices to `nodes.length`. -/
private def stepNode (nodes : List ProtoNode) (i j cur : ℕ) : ℕ :=
  let nd := nodes.getD cur defaultNode
  if nd.isLeaf then cur
  else
    let bit := if nd.flag then nd.sendBits.getD j false else nd.sendBits.getD i false
    let next := if bit then nd.rightIdx else nd.leftIdx
    if next < nodes.length then next else nodes.length

/-- Depth budget `min (⌈log₂ m⌉ + 1) k` computed in unary from the binary threshold `x.k`. -/
private def depthBudget (x : MinCCInstance) : ℕ :=
  BitString.boundedBinaryValue (Nat.clog 2 x.rows.length + 1) (encNat x.k).reverse

private theorem depthBudget_eq (x : MinCCInstance) :
    depthBudget x = min (Nat.clog 2 x.rows.length + 1) x.k := by
  simp only [depthBudget, encNat_apply, BitString.boundedBinaryValue_eq,
    BitString.binaryValue_reverse_bits]

/-- Output of running `nodes` from index `0` for `fuel` steps on input `(i, j)`. -/
private def evalProto (nodes : List ProtoNode) (fuel i j : ℕ) : Bool :=
  (nodes.getD ((stepNode nodes i j)^[fuel] 0) defaultNode).flag

/-- Polynomial-time check of a flat protocol table witness for `MinCC`. -/
private def checkMinCC (p : MinCCInstance × List ProtoNode) : Bool :=
  let x := p.1
  let nodes := p.2
  let m := x.rows.length
  let n := x.numCols
  let budget := depthBudget x
  x.rows.all (fun r => decide (r.length = n)) &&
    (List.range m).all fun i =>
      (List.range n).all fun j =>
        decide (evalProto nodes budget i j = (x.rows.getD i []).getD j false)

/-- Unfold a flat protocol table for `fuel` steps into a canonical `Protocol`. -/
private def toProtocol {m n : ℕ} (nodes : List ProtoNode) :
    ℕ → ℕ → Protocol (Fin m) (Fin n) Bool
  | 0, cur => .output (nodes.getD cur defaultNode).flag
  | fuel + 1, cur =>
    let nd := nodes.getD cur defaultNode
    if nd.isLeaf then .output nd.flag
    else
      let l := if nd.leftIdx < nodes.length then nd.leftIdx else nodes.length
      let r := if nd.rightIdx < nodes.length then nd.rightIdx else nodes.length
      if nd.flag then
        .bob (fun j => nd.sendBits.getD j.val false)
          (toProtocol nodes fuel l) (toProtocol nodes fuel r)
      else
        .alice (fun i => nd.sendBits.getD i.val false)
          (toProtocol nodes fuel l) (toProtocol nodes fuel r)

private theorem depth_toProtocol_le {m n : ℕ} (nodes : List ProtoNode) :
    ∀ fuel cur, (toProtocol (m := m) (n := n) nodes fuel cur).depth ≤ fuel
  | 0, _ => le_rfl
  | fuel + 1, cur => by
    have := depth_toProtocol_le (m := m) (n := n) nodes fuel
    dsimp only [toProtocol]
    split_ifs <;> simp only [Protocol.depth_output, Protocol.depth_bob, Protocol.depth_alice] <;>
      grind

private theorem run_toProtocol {m n : ℕ} (nodes : List ProtoNode) :
    ∀ fuel cur (i : Fin m) (j : Fin n),
      (toProtocol (m := m) (n := n) nodes fuel cur).run i j =
        (nodes.getD ((stepNode nodes i.val j.val)^[fuel] cur) defaultNode).flag
  | 0, _, _, _ => rfl
  | fuel + 1, cur, i, j => by
    dsimp only [toProtocol]
    cases hleaf : (nodes.getD cur defaultNode).isLeaf
    · rw [Function.iterate_succ_apply]
      cases hbob : (nodes.getD cur defaultNode).flag
      · simp only [Bool.false_eq_true, ite_false, Protocol.run_alice]
        cases hbit : (nodes.getD cur defaultNode).sendBits.getD i.val false <;>
          simp only [Bool.cond_false, Bool.cond_true, run_toProtocol, stepNode, hleaf, hbob, hbit,
            Bool.false_eq_true, ite_false, ite_true]
      · simp only [Bool.false_eq_true, ite_false, ite_true, Protocol.run_bob]
        cases hbit : (nodes.getD cur defaultNode).sendBits.getD j.val false <;>
          simp only [Bool.cond_false, Bool.cond_true, run_toProtocol, stepNode, hleaf, hbob, hbit,
            Bool.false_eq_true, ite_false, ite_true]
    · rw [Function.iterate_fixed (by simp only [stepNode, hleaf, ite_true])]
      simp only [ite_true, Protocol.run_output]

/-- Soundness of `checkMinCC`: an accepted flat table yields a valid protocol of depth `≤ x.k`. -/
private theorem sound_checkMinCC (x : MinCCInstance) (nodes : List ProtoNode)
    (h : checkMinCC (x, nodes) = true) : x ∈ MinCC := by
  simp only [checkMinCC, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  refine ⟨h.1, Protocol.ecomplexityFun_le_iff.2 ⟨toProtocol nodes (depthBudget x) 0, ?_, ?_⟩⟩
  · funext i j
    rw [run_toProtocol]
    have hval := h.2 i.val i.isLt j.val j.isLt
    rw [List.getD_eq_getElem _ _ i.isLt] at hval
    exact hval
  · exact (depth_toProtocol_le nodes _ 0).trans ((depthBudget_eq x).symm ▸ Nat.min_le_right _ _)

/-- Flatten a protocol into a pre-order table of `ProtoNode`s starting at index `off`. -/
private def flattenProtocol {m n : ℕ} (off : ℕ) :
    Protocol (Fin m) (Fin n) Bool → List ProtoNode
  | .output b => [⟨true, b, 0, 0, []⟩]
  | .alice s p₀ p₁ =>
    let l₀ := flattenProtocol (off + 1) p₀
    let l₁ := flattenProtocol (off + 1 + l₀.length) p₁
    ⟨false, false, off + 1, off + 1 + l₀.length, List.ofFn s⟩ :: (l₀ ++ l₁)
  | .bob s p₀ p₁ =>
    let l₀ := flattenProtocol (off + 1) p₀
    let l₁ := flattenProtocol (off + 1 + l₀.length) p₁
    ⟨false, true, off + 1, off + 1 + l₀.length, List.ofFn s⟩ :: (l₀ ++ l₁)

private theorem length_flattenProtocol_pos {m n : ℕ} (off : ℕ) (p : Protocol (Fin m) (Fin n) Bool) :
    1 ≤ (flattenProtocol off p).length := by
  cases p <;> simp [flattenProtocol]

private theorem length_flattenProtocol_add_one_le {m n : ℕ} :
    ∀ (off : ℕ) (p : Protocol (Fin m) (Fin n) Bool),
      (flattenProtocol off p).length + 1 ≤ 2 ^ (p.depth + 1)
  | _, .output _ => by simp [flattenProtocol]
  | off, .alice _ p₀ p₁ | off, .bob _ p₀ p₁ => by
    have := (length_flattenProtocol_add_one_le (off + 1) p₀).trans
      (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (le_max_left p₀.depth p₁.depth)))
    have := (length_flattenProtocol_add_one_le
      (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁).trans
      (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (le_max_right p₀.depth p₁.depth)))
    simp only [flattenProtocol, List.length_cons, List.length_append, Protocol.depth_alice,
      Protocol.depth_bob, pow_succ]
    omega

private theorem mem_flattenProtocol_bounds {m n : ℕ} :
    ∀ (off : ℕ) (p : Protocol (Fin m) (Fin n) Bool) {nd : ProtoNode},
      nd ∈ flattenProtocol off p →
      nd.leftIdx < off + (flattenProtocol off p).length ∧
      nd.rightIdx < off + (flattenProtocol off p).length ∧
      nd.sendBits.length ≤ max m n
  | _, .output _, _, hnd => by simp_all [flattenProtocol]
  | off, .alice _ p₀ p₁, nd, hnd | off, .bob _ p₀ p₁, nd, hnd => by
    have h0 := @mem_flattenProtocol_bounds _ _ (off + 1) p₀ nd
    have h1 := @mem_flattenProtocol_bounds _ _
      (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁ nd
    have := length_flattenProtocol_pos (off + 1) p₀
    have := length_flattenProtocol_pos (off + 1 + (flattenProtocol (off + 1) p₀).length) p₁
    simp only [flattenProtocol, List.mem_cons, List.mem_append, List.length_cons,
      List.length_append] at hnd ⊢
    rcases hnd with rfl | hnd | hnd
    · simp only [List.length_ofFn]
      omega
    · have := h0 hnd
      omega
    · have := h1 hnd
      omega

private theorem eval_flattenProtocol {m n : ℕ} :
    ∀ (off : ℕ) (p : Protocol (Fin m) (Fin n) Bool) (pre suf : List ProtoNode)
      (fuel : ℕ) (i : Fin m) (j : Fin n),
      pre.length = off → p.depth ≤ fuel →
      let nodes := pre ++ flattenProtocol off p ++ suf
      (nodes.getD ((stepNode nodes i.val j.val)^[fuel] off) defaultNode).flag = p.run i j
  | off, .output b, pre, suf, fuel, i, j, hpre, _ => by
    dsimp only
    set nodes := pre ++ flattenProtocol (m := m) (n := n) off (.output b) ++ suf
    have hget : nodes.getD off defaultNode = ⟨true, b, 0, 0, []⟩ := by
      rw [List.getD_eq_getElem _ _ (by simp [nodes, flattenProtocol, hpre])]
      simp [nodes, flattenProtocol, hpre]
    rw [Function.iterate_fixed (by simp only [stepNode, hget, ↓reduceIte]), hget]
    rfl
  | off, .alice _ p₀ p₁, pre, suf, fuel, i, j, hpre, hfuel
  | off, .bob _ p₀ p₁, pre, suf, fuel, i, j, hpre, hfuel => by
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      dsimp only [flattenProtocol]
      set l₀ := flattenProtocol (off + 1) p₀
      set l₁ := flattenProtocol (off + 1 + l₀.length) p₁
      have hp0 : 1 ≤ l₀.length := length_flattenProtocol_pos _ _
      have hp1 : 1 ≤ l₁.length := length_flattenProtocol_pos _ _
      have hget (hd : ProtoNode) : (pre ++ hd :: (l₀ ++ l₁) ++ suf).getD off defaultNode = hd := by
        rw [List.getD_eq_getElem _ _ (by simp [hpre])]
        simp [hpre]
      have hre₀ (hd : ProtoNode) :
          pre ++ hd :: (l₀ ++ l₁) ++ suf = (pre ++ [hd]) ++ l₀ ++ (l₁ ++ suf) := by
        simp [List.append_assoc]
      have hre₁ (hd : ProtoNode) :
          pre ++ hd :: (l₀ ++ l₁) ++ suf = (pre ++ [hd] ++ l₀) ++ l₁ ++ suf := by
        simp [List.append_assoc]
      have hsend {k} (f : Fin k → Bool) (x : Fin k) : (List.ofFn f).getD x.val false = f x := by
        rw [List.getD_eq_getElem _ _ (by simp [x.isLt]), List.getElem_ofFn]
      have hlt (hd : ProtoNode) : off + 1 < (pre ++ hd :: (l₀ ++ l₁) ++ suf).length ∧
          off + 1 + l₀.length < (pre ++ hd :: (l₀ ++ l₁) ++ suf).length := by
        simp only [List.length_append, List.length_cons, hpre]
        omega
      rw [Function.iterate_succ_apply]
      simp only [stepNode, hget, Bool.false_eq_true, ite_false, ite_true, hsend,
        Protocol.run_alice, Protocol.run_bob, Protocol.depth_alice, Protocol.depth_bob] at hfuel ⊢
      split_ifs with hb
      · rw [Bool.cond_pos hb, hre₁]
        exact eval_flattenProtocol _ p₁ _ suf fuel i j
          (by simp only [List.length_append, List.length_singleton, hpre]) (by omega)
      · exact absurd (hlt _).2 ‹_›
      · rw [Bool.cond_neg (Bool.eq_false_iff.2 hb), hre₀]
        exact eval_flattenProtocol _ p₀ _ _ fuel i j (by simp [hpre]) (by omega)
      · exact absurd (hlt _).1 ‹_›

/-! ### Polynomial-time computability of `checkMinCC` -/

private theorem computableInPolyTime_depthBudget {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → MinCCInstance} (hf : ComputableInPolyTime f enc encMinCCInstance) :
    ComputableInPolyTime (fun x => depthBudget (f x)) enc encUnary :=
  bitsBoundedBinaryValueWithInput (by fun_prop) (bitsReverse.comp (encoding_comp (by fun_prop)))

attribute [local fun_prop] computableInPolyTime_depthBudget

/-- Fixed parameter bundle `(nodes, row, col)` carried across the `stepNode` iteration. -/
private structure StepPar where
  /-- Flat protocol-tree node table. -/
  nodes : List ProtoNode
  /-- Alice's row index `i` (unary). -/
  row : ℕ
  /-- Bob's column index `j` (unary). -/
  col : ℕ

/-- Private right-nested `encProd` framing for `StepPar`: `nodes` (`encProtoTable`), unary `row`
(`encUnary`), and unary `col` (`encUnary`) in field order. Purely private helper inside
`computableInPolyTime_stepNode` and `computableInPolyTime_evalProto`; does not affect any public
encoding. -/
private enc_structure encStepPar : StepPar where
  nodes : encProtoTable, row : encUnary, col : encUnary

/-- Input bundle `(nodes, fuel, row, col)` for evaluating a flat protocol table (`evalProto`). -/
private structure EvalProtoIn where
  /-- Flat protocol-tree node table. -/
  nodes : List ProtoNode
  /-- Number of transition steps `fuel` (unary). -/
  fuel : ℕ
  /-- Alice's row index `i` (unary). -/
  row : ℕ
  /-- Bob's column index `j` (unary). -/
  col : ℕ

/-- Private flattened right-nested `encProd` framing for `EvalProtoIn`: `nodes` (`encProtoTable`),
unary `fuel`, `row`, and `col` (`encUnary`) in field order. Purely private helper inside
`computableInPolyTime_evalProto` and `computableInPolyTime_checkMinCC`; does not affect any public
encoding. -/
private enc_structure encEvalProtoIn : EvalProtoIn where
  nodes : encProtoTable, fuel : encUnary, row : encUnary, col : encUnary

private theorem computableInPolyTime_stepNode :
    ComputableInPolyTime
      (fun p : StepPar × ℕ => stepNode p.1.nodes p.1.row p.1.col p.2)
      (encProd encStepPar encUnary) encUnary := by
  unfold stepNode defaultNode
  fun_prop

private theorem stepNode_iterate_le_length (nodes : List ProtoNode) (i j : ℕ) :
    ∀ k, (stepNode nodes i j)^[k] 0 ≤ nodes.length
  | 0 => Nat.zero_le _
  | k + 1 => by
    have := stepNode_iterate_le_length nodes i j k
    rw [Function.iterate_succ_apply']
    dsimp only [stepNode]
    split_ifs <;> omega

private theorem computableInPolyTime_evalProto :
    ComputableInPolyTime
      (fun p : EvalProtoIn => evalProto p.nodes p.fuel p.row p.col)
      encEvalProtoIn encBool := by
  have hiter : ComputableInPolyTime
      (fun p : EvalProtoIn => (stepNode p.nodes p.row p.col)^[p.fuel] 0)
      encEvalProtoIn encUnary :=
    iterateWith (par := fun p : EvalProtoIn => (⟨p.nodes, p.row, p.col⟩ : StepPar))
      (count := fun p => p.fuel) (init := fun _ => 0)
      (step := fun par cur => stepNode par.nodes par.row par.col cur)
      (by fun_prop) (by fun_prop) (const 0) computableInPolyTime_stepNode
      (bound := fun p => p.nodes.length)
      (PolyBounded.of_forall_le 1 1 fun p => by
        have := length_le_length_encList encProtoNode p.nodes
        have := encEvalProtoIn_nodes_length_le p
        simp only [encProtoTable, one_mul, pow_one] at *
        omega)
      fun p k _ => by
        simpa [encUnary_apply, List.length_replicate] using
          stepNode_iterate_le_length p.nodes p.row p.col k
  unfold evalProto defaultNode
  fun_prop

private theorem computableInPolyTime_evalProto_comp {γ : Type} {enc : γ ↪ List Bool}
    {nodes : γ → List ProtoNode} {fuel row col : γ → ℕ}
    (hnodes : ComputableInPolyTime nodes enc encProtoTable)
    (hfuel : ComputableInPolyTime fuel enc encUnary)
    (hrow : ComputableInPolyTime row enc encUnary)
    (hcol : ComputableInPolyTime col enc encUnary) :
    ComputableInPolyTime (fun x => evalProto (nodes x) (fuel x) (row x) (col x)) enc encBool :=
  computableInPolyTime_evalProto.comp (encEvalProtoIn_mk_polyTime hnodes hfuel hrow hcol)

attribute [local fun_prop] computableInPolyTime_evalProto_comp

private theorem computableInPolyTime_checkMinCC :
    ComputableInPolyTime checkMinCC (encProd encMinCCInstance encProtoTable) encBool := by
  unfold checkMinCC MinCCInstance.numCols
  fun_prop

/-! ### Quadratic length bound on flattened protocol witnesses -/

private theorem length_encProtoNode_le (nd : ProtoNode) :
    (encProtoNode nd).length ≤ 16 * nd.leftIdx + 8 * nd.rightIdx + 2 * nd.sendBits.length + 50 := by
  enc_len [encProtoNode_apply, encProtoNodeFields]

private theorem numRows_le_enc (x : MinCCInstance) :
    x.numRows ≤ (encMinCCInstance x).length := by
  have := length_le_length_encList encBits x.rows
  enc_len [MinCCInstance.numRows, encMinCCInstance_apply, encBoolMatrix]

private theorem numCols_le_enc (x : MinCCInstance) :
    x.numCols ≤ (encMinCCInstance x).length := by
  cases h : x.rows with
  | nil => simp [MinCCInstance.numCols, h]
  | cons r rs =>
    rw [MinCCInstance.numCols, encMinCCInstance_apply, encMinCCInstanceFields, h]
    enc_len [encBoolMatrix, List.headD_cons]

/-- `MinCC` belongs to `NP` (`MultiTapeTM` verifier over `encMinCCInstance`, combining
`encBoolMatrix` with binary `k` and `Protocol.ecomplexityFun`), after [Yao1979] and
[HiraharaIlangoLoff2025]. -/
theorem mem_NP : MinCC ∈ NP encMinCCInstance := by
  let poly : Polynomial ℕ :=
    Polynomial.C 5000 * Polynomial.X ^ 2 + Polynomial.C 5000 * Polynomial.X + Polynomial.C 5000
  refine mem_NP_of_check (p := poly) protoTableDecoder computableInPolyTime_checkMinCC
    sound_checkMinCC fun x ⟨hrect, hcc⟩ => ?_
  have htriv : Protocol.ecomplexityFun x.matrix ≤ Nat.clog 2 x.numRows + 1 := by
    simpa [Fintype.card_fin] using Protocol.ecomplexityFun_le_clog_card_succ x.matrix
  have hle : Protocol.ecomplexityFun x.matrix ≤ depthBudget x := by
    rw [depthBudget_eq]
    exact le_min htriv hcc
  obtain ⟨p, hprun, hpdepth⟩ := Protocol.ecomplexityFun_le_iff.1 hle
  refine ⟨flattenProtocol 0 p, ?_, ?_⟩
  · simp only [checkMinCC, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨hrect, fun i hi j hj => ?_⟩
    have heval := eval_flattenProtocol 0 p [] [] (depthBudget x) ⟨i, hi⟩ ⟨j, hj⟩ rfl hpdepth
    simpa only [evalProto, hprun, MinCCInstance.matrix, Fin.getElem_fin,
      List.getD_eq_getElem _ _ hi, List.nil_append, List.append_nil] using heval
  · set L := (encMinCCInstance x).length
    have hmL := numRows_le_enc x
    have hnL := numCols_le_enc x
    have hnodes_len : (flattenProtocol 0 p).length ≤ 8 * (L + 1) := by
      have := length_flattenProtocol_add_one_le 0 p
      have hpow : 2 ^ (p.depth + 1) ≤ 2 ^ (Nat.clog 2 x.numRows + 2) :=
        Nat.pow_le_pow_right (by omega)
          (Nat.succ_le_succ (hpdepth.trans ((depthBudget_eq x).symm ▸ Nat.min_le_left _ _)))
      have := Nat.two_pow_clog_two_le x.numRows
      simp only [pow_add] at hpow
      omega
    have hnode_bound : ∀ nd ∈ flattenProtocol 0 p, (encProtoNode nd).length ≤ 194 * L + 242 :=
      fun nd hnd => by
        have := mem_flattenProtocol_bounds 0 p hnd
        have := length_encProtoNode_le nd
        omega
    have := length_encList_le encProtoNode (flattenProtocol 0 p) hnode_bound
    have := Nat.mul_le_mul_right (2 * (194 * L + 242) + 1) hnodes_len
    simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    nlinarith

end MinCC

end Cslib.Complexity
