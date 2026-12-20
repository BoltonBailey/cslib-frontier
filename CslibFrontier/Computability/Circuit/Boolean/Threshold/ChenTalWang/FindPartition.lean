/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.FindPartitionSpec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.List.RangeFold
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate `MultiTapeTM` complexity step for `findGoodPartition` (after Chen–Tal–Wang)

This module provides an **intermediate algorithmic complexity step** toward `#16252`, proving the
native `Turing.MultiTapeTM` `linearPolyBox` time and space certificate for `findGoodPartition`
modeled after [Chen, Tal, Wang, Section 4, Theorem 4.5][ChenTalWang2026], atop the exactness and
bad-column bounds in `ChenTalWang.FindPartitionSpec`; it is an internal pipeline step, not a
standalone registered cited endpoint.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.FindPartIn`, `.encFindPartIn`: input structure `(n, k, gs)`
  and its binary-tape encoding (with unary `n`, `k`).
* `Cslib.Circuits.Boolean.ChenTalWang.findPartBoxN`: stream-length envelope for
  `findGoodPartition`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.computableInO_findGoodPartition_box`: native `MultiTapeTM`
  time and space `O((min ((n + 1) ^ k) (2 ^ n) + 1) · (|gs| + 1) · (2 ^ ((n - k + 1) / 2) + 1) ·
  poly(encLen))`.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 4, Theorem 4.5][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Public input structure and stream-length envelope -/

/-- Input parameters `(n, k, gs)` for `findGoodPartition`. -/
structure FindPartIn where
  /-- Ambient Boolean input dimension `n`. -/
  n : ℕ
  /-- Size `k` of the live variable subset `I ⊆ [n]`. -/
  k : ℕ
  /-- List of integer LTF gate codes. -/
  gs : List IntLTFCode
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `FindPartIn` (unary `n`, unary `k`, and list of integer LTF codes). -/
enc_structure encFindPartIn : FindPartIn where
  n : encUnary, k : encUnary, gs : (encList encIntLTFCode)

/-- Stream-length envelope for `findGoodPartition`:
`(min ((n + 1) ^ k) (2 ^ n) + 1) · (|gs| + 1) · (2 ^ ((n - k + 1) / 2) + 1)`. -/
@[expose] def findPartBoxN (n k : ℕ) (gs : List IntLTFCode) : ℕ :=
  (min ((n + 1) ^ k) (2 ^ n) + 1) * (gs.length + 1) * (2 ^ ((n - k + 1) / 2) + 1)

/-! ### 2. Internal structures and size bounds -/

private structure FindPartMeta where
  n : ℕ
  k : ℕ
  bound : ℕ
  bVal : ℕ
  bG : ℕ
  bI : ℕ

private instance : Inhabited FindPartMeta := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

private enc_structure encFindPartMeta : FindPartMeta where
  n : encUnary, k : encUnary, bound : encNat, bVal : encUnary, bG : encUnary, bI : encUnary

attribute [local fun_prop] encFindPartMeta_n_polyTime encFindPartMeta_k_polyTime
  encFindPartMeta_bound_polyTime encFindPartMeta_bVal_polyTime encFindPartMeta_bG_polyTime
  encFindPartMeta_bI_polyTime encFindPartMeta_mk_polyTime

private structure FindPartKeyIn where
  bVal : ℕ
  bG : ℕ
  bI : ℕ
  v : ℕ
  isMin : Bool
  gIdx : ℕ
  iIdx : ℕ

private instance : Inhabited FindPartKeyIn := ⟨⟨0, 0, 0, 0, false, 0, 0⟩⟩

private enc_structure encFindPartKeyIn : FindPartKeyIn where
  bVal : encUnary, bG : encUnary, bI : encUnary, v : encNat, isMin : encBool,
  gIdx : encNat, iIdx : encNat

attribute [local fun_prop] encFindPartKeyIn_bVal_polyTime encFindPartKeyIn_bG_polyTime
  encFindPartKeyIn_bI_polyTime encFindPartKeyIn_v_polyTime encFindPartKeyIn_isMin_polyTime
  encFindPartKeyIn_gIdx_polyTime encFindPartKeyIn_iIdx_polyTime encFindPartKeyIn_mk_polyTime

private structure FindPartSubGate where
  sub : List ℕ
  iIdx : ℕ
  gate : IntLTFCode
  gIdx : ℕ

private instance : Inhabited FindPartSubGate := ⟨⟨[], 0, ⟨[], 0⟩, 0⟩⟩

private enc_structure encFindPartSubGate : FindPartSubGate where
  sub : (encList encNat), iIdx : encNat, gate : encIntLTFCode, gIdx : encNat

attribute [local fun_prop] encFindPartSubGate_sub_polyTime encFindPartSubGate_iIdx_polyTime
  encFindPartSubGate_gate_polyTime encFindPartSubGate_gIdx_polyTime encFindPartSubGate_mk_polyTime

private abbrev findPartW2 (p : FindPartIn) : ℕ := ((encFindPartIn p).length + 2) ^ 2

private abbrev encFindPartSubIdx : (List ℕ × ℕ) ↪ List Bool :=
  encProd (encList encNat) encNat

private abbrev encFindPartRecord : (List Bool × (ℕ × ℕ)) ↪ List Bool :=
  encProd encBits (encProd encNat encNat)

private def findPartMeta (n k : ℕ) (gs : List IntLTFCode) : FindPartMeta :=
  let M := andEthrBase n gs
  let subs := sublistsOfLen k (List.range n)
  ⟨n, k, M, (4 * M + 3).size, (gs.length + 1).size, (subs.length + 1).size⟩

private def toFindPartSubGate (sg : (List ℕ × ℕ) × (IntLTFCode × ℕ)) : FindPartSubGate :=
  ⟨sg.1.1, sg.1.2, sg.2.1, sg.2.2⟩

private theorem le_findPartBoxN {n k a b c : ℕ} {gs : List IntLTFCode}
    (ha : a ≤ min ((n + 1) ^ k) (2 ^ n) + 1) (hb : b ≤ gs.length + 1)
    (hc : c ≤ 2 ^ ((n - k + 1) / 2) + 1) :
    a * b * c ≤ findPartBoxN n k gs :=
  Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc

private theorem choose_le_min_pow_two_pow (n k j : ℕ) (hj : j ≤ k) :
    n.choose j ≤ min ((n + 1) ^ k) (2 ^ n) := by
  refine le_min ?_ ?_
  · have h1 : n.choose j ≤ n ^ j := by
      by_cases hjn : j ≤ n
      · have hdesc : n.descFactorial j = j.factorial * n.choose j :=
          Nat.descFactorial_eq_factorial_mul_choose n j
        have hle := Nat.descFactorial_le_pow n j
        have hpos : 0 < j.factorial := Nat.factorial_pos j
        nlinarith
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact Nat.zero_le _
    exact h1.trans ((Nat.pow_le_pow_left (Nat.le_succ n) j).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) hj))
  · by_cases hjn : j ≤ n
    · rw [← Nat.sum_range_choose n]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _

private theorem size_findPartBoxN_le (n k : ℕ) (gs : List IntLTFCode) :
    (findPartBoxN n k gs).size ≤ 2 * n + gs.length + 10 := by
  have h1 : (min ((n + 1) ^ k) (2 ^ n) + 1).size ≤ n + 2 := Nat.size_le.mpr (by
    have := min_le_right ((n + 1) ^ k) (2 ^ n)
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ, pow_succ]
    omega)
  have h2 : (gs.length + 1).size ≤ gs.length + 1 := Nat.size_le_self _
  have h3 : (2 ^ ((n - k + 1) / 2) + 1).size ≤ n + 2 := Nat.size_le.mpr (by
    have : 2 ^ ((n - k + 1) / 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.one_le_two_pow (n := n)
    rw [pow_succ, pow_succ]
    omega)
  unfold findPartBoxN
  have hm1 := Nat.size_mul_le ((min ((n + 1) ^ k) (2 ^ n) + 1) * (gs.length + 1))
    (2 ^ ((n - k + 1) / 2) + 1)
  have hm2 := Nat.size_mul_le (min ((n + 1) ^ k) (2 ^ n) + 1) (gs.length + 1)
  omega

private theorem findPartNk_le (p : FindPartIn) :
    p.n ≤ (encFindPartIn p).length + 1 ∧
      p.k ≤ (encFindPartIn p).length + 1 ∧
      p.gs.length ≤ (encFindPartIn p).length + 1 := by
  have hgl := SizedListEncoding.length_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) p.gs
  refine ⟨by enc_len [encFindPartIn_apply, encFindPartInFields],
    by enc_len [encFindPartIn_apply, encFindPartInFields],
    by enc_len [encFindPartIn_apply, encFindPartInFields]⟩

private theorem findPartBoxN_size_le_W2 :
    (fun p : FindPartIn => (findPartBoxN p.n p.k p.gs).size) ≼ findPartW2 :=
  ⟨12, fun p => by
    have h1 := size_findPartBoxN_le p.n p.k p.gs
    obtain ⟨hn1, _, hgl⟩ := findPartNk_le p
    dsimp only [findPartW2]
    nlinarith⟩

private theorem findPartSubsIdx_length_le_boxN (n k : ℕ) (gs : List IntLTFCode) :
    (List.zipWith Prod.mk (sublistsOfLen k (List.range n))
      (List.range (sublistsOfLen k (List.range n)).length)).length ≤ findPartBoxN n k gs := by
  simp only [List.length_zipWith, List.length_range, min_self, length_sublistsOfLen]
  have h1 := choose_le_min_pow_two_pow n k k le_rfl
  have h2 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := n.choose k) (b := 1) (c := 1)
    (h1.trans (Nat.le_succ _)) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
  omega

private theorem findPartSubGate_length_le_boxN (n k : ℕ) (gs : List IntLTFCode) :
    (findPartSubGate (sublistsOfLen k (List.range n)) gs).length ≤ findPartBoxN n k gs := by
  simp only [findPartSubGate, List.length_flatMap, List.length_map, List.length_zipWith,
    List.length_range, min_self, List.map_const', List.sum_replicate, smul_eq_mul,
    length_sublistsOfLen]
  have h1 := choose_le_min_pow_two_pow n k k le_rfl
  have h2 := le_findPartBoxN (n := n) (k := k) (gs := gs) (a := n.choose k) (b := gs.length)
    (c := 1) (h1.trans (Nat.le_succ _)) (Nat.le_succ _) (Nat.le_add_left 1 _)
  omega

private theorem andEthrBase_bitwidth_le (p : FindPartIn) :
    (4 * andEthrBase p.n p.gs + 3).size ≤ 4 * ((encFindPartIn p).length + 1) + 6 := by
  let Lenc := (encProd encUnary (encList encIntLTFCode) (p.n, p.gs)).length
  have hmax : listMax (ltfAbsSum p.n) p.gs ≤ 2 ^ Lenc - 1 :=
    listMax_le fun x hx => Nat.le_sub_one_of_lt (ltfAbsSum_lt_two_pow_enc p.n p.gs hx)
  have hM : andEthrBase p.n p.gs ≤ 2 * 2 ^ Lenc := by
    have := Nat.two_pow_pos Lenc
    unfold andEthrBase
    omega
  have hlen : Lenc ≤ (encFindPartIn p).length + 1 := by
    enc_len [Lenc, encFindPartIn_apply, encFindPartInFields]
  have h1 : 2 ^ Lenc ≤ 2 ^ (4 * ((encFindPartIn p).length + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (4 * ((encFindPartIn p).length + 1) + 6) =
      64 * 2 ^ (4 * ((encFindPartIn p).length + 1)) := by
    rw [pow_add]
    ring
  have hpos := Nat.one_le_two_pow (n := 4 * ((encFindPartIn p).length + 1))
  exact Nat.size_le.mpr (by omega)

private theorem findPartKey_bitwidth_le (p : FindPartIn) :
    (4 * andEthrBase p.n p.gs + 3).size + 1 + (p.gs.length + 1).size +
      ((sublistsOfLen p.k (List.range p.n)).length + 1).size ≤
      16 * (findPartW2 p + 1) := by
  obtain ⟨hn1, _, hgl⟩ := findPartNk_le p
  have hMs := andEthrBase_bitwidth_le p
  have hbG : (p.gs.length + 1).size ≤ p.gs.length + 1 := Nat.size_le_self _
  have hbI : ((sublistsOfLen p.k (List.range p.n)).length + 1).size ≤ p.n + 2 :=
    Nat.size_le.mpr (by
      rw [length_sublistsOfLen, List.length_range]
      have := (choose_le_min_pow_two_pow p.n p.k p.k le_rfl).trans (min_le_right _ _)
      have := Nat.one_le_two_pow (n := p.n)
      rw [pow_succ, pow_succ]
      omega)
  dsimp only [findPartW2]
  nlinarith

private theorem encFindPartMeta_length_le (p : FindPartIn) :
    (encFindPartMeta (findPartMeta p.n p.k p.gs)).length ≤ 120 * (findPartW2 p + 1) := by
  obtain ⟨hn1, hn2, _⟩ := findPartNk_le p
  have hMs := andEthrBase_bitwidth_le p
  have hbt := findPartKey_bitwidth_le p
  have hE : (encFindPartIn p).length ≤ findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  have hM_enc : (encNat (andEthrBase p.n p.gs)).length ≤
      4 * ((encFindPartIn p).length + 1) + 6 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size
      (by omega : andEthrBase p.n p.gs ≤ 4 * andEthrBase p.n p.gs + 3)).trans hMs
  enc_len [findPartMeta, encFindPartMeta_apply, encFindPartMetaFields]

private theorem findPartSubsIdx_enc_le (p : FindPartIn) {si : List ℕ × ℕ}
    (hsi : si ∈ List.zipWith Prod.mk (sublistsOfLen p.k (List.range p.n))
      (List.range (sublistsOfLen p.k (List.range p.n)).length)) :
    (encProd (encList encNat) encNat si).length ≤ 20 * (findPartW2 p + 1) := by
  obtain ⟨hn1, hn2, _⟩ := findPartNk_le p
  obtain ⟨hI, hi⟩ := Cslib.ForMathlib.List.zipWith_range_mem_lt hsi
  obtain ⟨hl, _, hlt⟩ := sublistsOfLen_range_props hI
  have h1 : (encList encNat si.1).length ≤ si.1.length * (2 * p.n + 1) :=
    length_encList_le encNat si.1 fun i hi' =>
      (length_encNat_le_self i).trans (hlt i hi').le
  have h2 : (encNat si.2).length ≤ p.n + 1 := by
    rw [length_encNat_eq_size]
    have hch := choose_le_min_pow_two_pow p.n p.k p.k le_rfl
    rw [length_sublistsOfLen, List.length_range] at hi
    exact Nat.size_le.mpr (lt_of_lt_of_le hi ((hch.trans (min_le_right _ _)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))))
  rw [hl] at h1
  have hquad : p.k * (2 * p.n + 1) ≤ 2 * findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  have hE : (encFindPartIn p).length ≤ findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  enc_len

private theorem findPartSubGate_enc_le (p : FindPartIn) {sg : FindPartSubGate}
    (hsg : sg ∈ (findPartSubGate (sublistsOfLen p.k (List.range p.n)) p.gs).map toFindPartSubGate) :
    (encFindPartSubGate sg).length ≤ 100 * (findPartW2 p + 1) := by
  obtain ⟨_, _, hgl⟩ := findPartNk_le p
  obtain ⟨raw, hraw, rfl⟩ := List.mem_map.mp hsg
  obtain ⟨si, hsi, hraw'⟩ := List.mem_flatMap.mp hraw
  obtain ⟨gi, hgi, rfl⟩ := List.mem_map.mp hraw'
  have h1 := findPartSubsIdx_enc_le p hsi
  obtain ⟨hL, hgi_lt⟩ := Cslib.ForMathlib.List.zipWith_range_mem_lt hgi
  have h2 := SizedListEncoding.length_elem_le (encA := encIntLTFCode)
    (encL := encList encIntLTFCode) p.gs gi.1 hL
  have h3 : (encNat gi.2).length ≤ p.gs.length := (length_encNat_le_self _).trans hgi_lt.le
  have h4 : (encList encIntLTFCode p.gs).length ≤ (encFindPartIn p).length := by
    enc_len [encFindPartIn_apply, encFindPartInFields]
  have hE : (encFindPartIn p).length ≤ findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  rw [length_encProd] at h1
  have hsi_sub : (encList encNat si.1).length ≤ 20 * (findPartW2 p + 1) := by omega
  have hsi_idx : (encNat si.2).length ≤ 20 * (findPartW2 p + 1) := by omega
  enc_len [toFindPartSubGate, encFindPartSubGate_apply, encFindPartSubGateFields]

private theorem findPartAllRecs_length_le (n k : ℕ) (gs : List IntLTFCode) :
    (findPartAllRecs n k gs).length ≤ 7 * findPartBoxN n k gs := by
  have hch := choose_le_min_pow_two_pow n k k le_rfl
  have h1 : 2 ^ ((n - k) - (n - k) / 2) ≤ 2 ^ ((n - k + 1) / 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ ((n - k) / 2) ≤ 2 ^ ((n - k + 1) / 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlen_all : (findPartAllRecs n k gs).length =
      2 * ((n.choose k * gs.length) * 2 ^ ((n - k) - (n - k) / 2)) +
      2 * ((n.choose k * gs.length) * 2 ^ ((n - k) / 2)) +
      2 * (n.choose k * gs.length) + n.choose k := by
    simp only [findPartAllRecs, findPartRecsB, findPartRecsA, findPartGateSent, findPartSubSent,
      findPartSubGate, List.length_append, List.length_flatMap, List.length_map,
      List.length_zipWith, List.length_range, min_self, length_sublistsOfLen, length_allMasks,
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil]
    ring
  rw [hlen_all]
  unfold findPartBoxN
  have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_right gs.length hch) h1
  have hm2 := Nat.mul_le_mul (Nat.mul_le_mul_right gs.length hch) h2
  have hm3 := Nat.mul_le_mul_right gs.length hch
  have h2p := Nat.one_le_two_pow (n := (n - k + 1) / 2)
  nlinarith

private theorem findPartAllRecs_mem_spec (n k : ℕ) (gs : List IntLTFCode)
    {key' : List Bool} {tag' idx' : ℕ} (hr : (key', (tag', idx')) ∈ findPartAllRecs n k gs) :
    key'.length = (4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size +
      ((sublistsOfLen k (List.range n)).length + 1).size ∧
    tag' ≤ 4 ∧ idx' ≤ (sublistsOfLen k (List.range n)).length := by
  simp only [findPartAllRecs, findPartRecsB, findPartRecsA, findPartGateSent, findPartSubSent,
    findPartSubGate, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with (((⟨_, ⟨_, ⟨⟨I', i'⟩, hsi, ⟨_, _⟩, _, rfl⟩, _, _, rfl⟩, h | h⟩ |
    ⟨_, ⟨_, ⟨⟨I', i'⟩, hsi, ⟨_, _⟩, _, rfl⟩, _, _, rfl⟩, h | h⟩) |
    ⟨_, ⟨⟨I', i'⟩, hsi, ⟨_, _⟩, _, rfl⟩, h | h⟩) | ⟨⟨I', i'⟩, hsi, h⟩) <;>
  · cases h
    have hi := (Cslib.ForMathlib.List.zipWith_range_mem_lt hsi).2
    dsimp only at hi ⊢
    refine ⟨by simp [findPartKey, length_lowBits]; omega, by omega, hi.le⟩

/-! ### 3. Polynomial-time record emitters and fold step -/

@[local fun_prop]
private theorem computableInPolyTime_findPartKey :
    ComputableInPolyTime
      (fun q : FindPartKeyIn => findPartKey q.bVal q.bG q.bI q.v q.isMin q.gIdx q.iIdx)
      encFindPartKeyIn encBits := by
  have h1 : ComputableInPolyTime (fun q : FindPartKeyIn => lowBits q.bVal q.v)
      encFindPartKeyIn encBits := bitsLow (by polytime) (by polytime)
  have h2 : ComputableInPolyTime (fun q : FindPartKeyIn => [q.isMin])
      encFindPartKeyIn encBits :=
    (of_finite (encIn := encBool) (encOut := encBits) fun b : Bool => [b]).comp (by polytime)
  have h3 : ComputableInPolyTime (fun q : FindPartKeyIn => lowBits q.bG q.gIdx)
      encFindPartKeyIn encBits := bitsLow (by polytime) (by polytime)
  have h4 : ComputableInPolyTime (fun q : FindPartKeyIn => lowBits q.bI q.iIdx)
      encFindPartKeyIn encBits := bitsLow (by polytime) (by polytime)
  exact bitsAppend (bitsAppend (bitsAppend h1 h2) h3) h4

@[local fun_prop]
private theorem computableInPolyTime_findPartKey' {γ : Type} {encIn : γ ↪ List Bool}
    {bVal bG bI v gIdx iIdx : γ → ℕ} {isMin : γ → Bool}
    (hbV : ComputableInPolyTime bVal encIn encUnary)
    (hbG : ComputableInPolyTime bG encIn encUnary)
    (hbI : ComputableInPolyTime bI encIn encUnary)
    (hv : ComputableInPolyTime v encIn encNat)
    (hm : ComputableInPolyTime isMin encIn encBool)
    (hg : ComputableInPolyTime gIdx encIn encNat)
    (hi : ComputableInPolyTime iIdx encIn encNat) :
    ComputableInPolyTime (fun x => findPartKey (bVal x) (bG x) (bI x) (v x) (isMin x) (gIdx x)
      (iIdx x)) encIn encBits :=
  computableInPolyTime_findPartKey.comp (by
    have _ := hbV; have _ := hbG; have _ := hbI; have _ := hv
    have _ := hm; have _ := hg; have _ := hi
    polytime : ComputableInPolyTime (fun x => FindPartKeyIn.mk (bVal x) (bG x) (bI x) (v x)
      (isMin x) (gIdx x) (iIdx x)) encIn encFindPartKeyIn)

private theorem findPartEnc_le_W2 :
    (fun p : FindPartIn => (encFindPartIn p).length) ≼ findPartW2 :=
  BigOLe.of_le fun p => by dsimp only [findPartW2]; nlinarith

private theorem findPartSubsIdx_len_le :
    (fun p : FindPartIn => (List.zipWith Prod.mk (sublistsOfLen p.k (List.range p.n))
      (List.range (sublistsOfLen p.k (List.range p.n)).length)).length) ≼
      fun p => findPartBoxN p.n p.k p.gs :=
  ⟨1, fun p => by
    dsimp only
    exact (findPartSubsIdx_length_le_boxN p.n p.k p.gs).trans (by omega)⟩

private theorem findPartSubGate_len_le :
    (fun p : FindPartIn =>
      ((findPartSubGate (sublistsOfLen p.k (List.range p.n)) p.gs).map toFindPartSubGate).length) ≼
      fun p => findPartBoxN p.n p.k p.gs :=
  ⟨1, fun p => by
    dsimp only
    rw [List.length_map]
    exact (findPartSubGate_length_le_boxN p.n p.k p.gs).trans (by omega)⟩

private theorem encNat_le_of_le_sublists_len (p : FindPartIn) {idx : ℕ}
    (h : idx ≤ (sublistsOfLen p.k (List.range p.n)).length) :
    (encNat idx).length ≤ p.n + 1 := by
  rw [length_encNat_eq_size]
  have := (choose_le_min_pow_two_pow p.n p.k p.k le_rfl).trans (min_le_right _ _)
  rw [length_sublistsOfLen, List.length_range] at h
  exact Nat.size_le.mpr (lt_of_le_of_lt (h.trans this)
    (by rw [pow_succ]; have := Nat.one_le_two_pow (n := p.n); omega))

private theorem computableInPolyTime_findPartFoldStep :
    ComputableInPolyTime (fun q : FindPartState × (List Bool × (ℕ × ℕ)) =>
      findPartFoldStep q.1 q.2)
      (encProd encFindPartState (encProd encBits (encProd encNat encNat))) encFindPartState :=
  (by polytime : ComputableInPolyTime (fun q : FindPartState × (List Bool × (ℕ × ℕ)) =>
    if decide (q.2.2.1 = 0) then { q.1 with seenB := q.1.seenB + 1 }
    else if decide (q.2.2.1 = 1) then { q.1 with curCnt := q.1.curCnt + q.1.seenB }
    else if decide (q.2.2.1 = 2) then
      { q.1 with seenB := 0, curCnt := 0, curIScore := q.1.curIScore + q.1.curCnt }
    else if decide (q.2.2.1 = 3) then
      { q.1 with seenB := 0, curCnt := 0, curIScore := q.1.curIScore - q.1.curCnt }
    else if decide (q.2.2.1 = 4) then
      if (!q.1.hasBest) || decide (q.1.curIScore < q.1.bestScore) then
        FindPartState.mk q.1.seenB q.1.curCnt 0 q.2.2.2 q.1.curIScore true
      else { q.1 with curIScore := 0 }
    else q.1)
    (encProd encFindPartState (encProd encBits (encProd encNat encNat))) encFindPartState).of_enc_eq
    fun ⟨s, key', tag', idx'⟩ => congrArg encFindPartState (by
      unfold findPartFoldStep; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq])

private theorem findPartFoldStep_prefix_bound (l : List (List Bool × (ℕ × ℕ))) (B : ℕ)
    (hB : ∀ key' tag' idx', (key', (tag', idx')) ∈ l → idx' ≤ B) :
    let st := l.foldl findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
    st.seenB ≤ l.length ∧ st.curCnt ≤ l.length ^ 2 ∧ st.curIScore ≤ l.length ^ 3 ∧
    st.bestI ≤ B ∧ st.bestScore ≤ l.length ^ 3 := by
  have hgen : ∀ (xs : List (List Bool × (ℕ × ℕ))) (s : FindPartState),
      (∀ key' tag' idx', (key', (tag', idx')) ∈ xs → idx' ≤ B) → s.bestI ≤ B →
      let st := xs.foldl findPartFoldStep s
      st.seenB ≤ s.seenB + xs.length ∧
      st.curCnt ≤ s.curCnt + xs.length * (s.seenB + xs.length) ∧
      st.curIScore ≤ s.curIScore + xs.length * (s.curCnt + xs.length * (s.seenB + xs.length)) ∧
      st.bestI ≤ B ∧
      st.bestScore ≤ max s.bestScore
        (s.curIScore + xs.length * (s.curCnt + xs.length * (s.seenB + xs.length))) := by
    intro xs
    induction xs with
    | nil => intro s _ hbi; simp [hbi]
    | cons r rs ih =>
      intro s hB' hbi
      rcases r with ⟨key', tag', idx'⟩
      have hrB : idx' ≤ B := hB' key' tag' idx' (List.mem_cons_self ..)
      have hrsB : ∀ k' t' i', (k', (t', i')) ∈ rs → i' ≤ B :=
        fun k' t' i' hx => hB' k' t' i' (List.mem_cons_of_mem _ hx)
      simp only [List.foldl_cons, List.length_cons]
      have hstep : (findPartFoldStep s (key', (tag', idx'))).seenB ≤ s.seenB + 1 ∧
          (findPartFoldStep s (key', (tag', idx'))).curCnt ≤ s.curCnt + s.seenB ∧
          (findPartFoldStep s (key', (tag', idx'))).curIScore ≤ s.curIScore + s.curCnt ∧
          (findPartFoldStep s (key', (tag', idx'))).bestI ≤ B ∧
          (findPartFoldStep s (key', (tag', idx'))).bestScore ≤ max s.bestScore s.curIScore := by
        unfold findPartFoldStep
        dsimp only
        split_ifs <;> simp <;> omega
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hstep
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (findPartFoldStep s (key', (tag', idx'))) hrsB hs4
      have hinner : (findPartFoldStep s (key', (tag', idx'))).curCnt + rs.length *
          ((findPartFoldStep s (key', (tag', idx'))).seenB + rs.length) ≤
          s.curCnt + (rs.length + 1) * (s.seenB + (rs.length + 1)) := by nlinarith
      have hmul : rs.length * ((findPartFoldStep s (key', (tag', idx'))).curCnt +
          rs.length * ((findPartFoldStep s (key', (tag', idx'))).seenB + rs.length)) ≤
          rs.length * (s.curCnt + (rs.length + 1) * (s.seenB + (rs.length + 1))) :=
        Nat.mul_le_mul_left rs.length hinner
      have hcur1 : s.curIScore ≤ s.curIScore + (rs.length + 1) * (s.curCnt +
          (rs.length + 1) * (s.seenB + (rs.length + 1))) := Nat.le_add_right _ _
      have hcur2 : (findPartFoldStep s (key', (tag', idx'))).curIScore + rs.length *
          ((findPartFoldStep s (key', (tag', idx'))).curCnt +
          rs.length * ((findPartFoldStep s (key', (tag', idx'))).seenB + rs.length)) ≤
          s.curIScore + (rs.length + 1) * (s.curCnt +
            (rs.length + 1) * (s.seenB + (rs.length + 1))) := by nlinarith
      exact ⟨by omega, h2.trans hinner, h3.trans hcur2, h4,
        h5.trans (max_le (hs5.trans (max_le (le_max_left _ _)
          (hcur1.trans (le_max_right _ _)))) (hcur2.trans (le_max_right _ _)))⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hgen l ⟨0, 0, 0, 0, 0, false⟩ hB (Nat.zero_le B)
  dsimp only at h1 h2 h3 h4 h5
  have hpow3 : l.length * (l.length * l.length) = l.length ^ 3 := by ring
  refine ⟨by omega, by nlinarith, by nlinarith, h4, by
    simp only [Nat.zero_add, zero_le, max_eq_right] at h5
    nlinarith⟩

private theorem findPartFoldStep_prefix_enc_le (p : FindPartIn) (j : ℕ) :
    let subs := sublistsOfLen p.k (List.range p.n)
    let M := andEthrBase p.n p.gs
    let bTot := (4 * M + 3).size + 1 + (p.gs.length + 1).size + (subs.length + 1).size
    (encFindPartState (((radixSortLSB bTot (findPartAllRecs p.n p.k p.gs)).take j).foldl
      findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩)).length ≤ 2000 * (findPartW2 p + 1) := by
  intro subs M bTot
  obtain ⟨hn1, _, hgl⟩ := findPartNk_le p
  set L := (radixSortLSB bTot (findPartAllRecs p.n p.k p.gs)).take j
  set st := L.foldl findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
  have hL_len : L.length ≤ 7 * findPartBoxN p.n p.k p.gs :=
    (List.length_take_le' _ _).trans
      ((perm_radixSortLSB _ _).length_eq.le.trans (findPartAllRecs_length_le p.n p.k p.gs))
  have hL_sub : ∀ key' tag' idx', (key', (tag', idx')) ∈ L → idx' ≤ subs.length :=
    fun key' tag' idx' hr =>
      (findPartAllRecs_mem_spec p.n p.k p.gs
        ((perm_radixSortLSB _ _).mem_iff.mp (List.mem_of_mem_take hr))).2.2
  obtain ⟨h1, h2, h3, h4, h5⟩ := findPartFoldStep_prefix_bound L subs.length hL_sub
  have hszL : L.length.size ≤ 2 * p.n + p.gs.length + 16 := by
    have hN := size_findPartBoxN_le p.n p.k p.gs
    have h7 : (7 : ℕ).size = 3 := by decide
    have := (Nat.size_le_size hL_len).trans (Nat.size_mul_le 7 (findPartBoxN p.n p.k p.gs))
    omega
  have hsz_pow (a e : ℕ) (ha : a ≤ L.length ^ e) : (encNat a).length ≤ e * L.length.size + 1 := by
    rw [length_encNat_eq_size]
    exact (Nat.size_le_size ha).trans (Nat.size_pow_le _ e)
  have hs1 : (encNat st.seenB).length ≤ L.length.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size h1
  have hs2 := hsz_pow st.curCnt 2 h2
  have hs3 := hsz_pow st.curIScore 3 h3
  have hs5 := hsz_pow st.bestScore 3 h5
  have hs4 : (encNat st.bestI).length ≤ p.n + 1 := encNat_le_of_le_sublists_len p h4
  have hE : (encFindPartIn p).length ≤ findPartW2 p := by
    dsimp only [findPartW2]
    nlinarith
  have := encBool_length_le_two st.hasBest
  enc_len [encFindPartState_apply, encFindPartStateFields]

private theorem computableInPolyTime_findPartEmitBA (isA : Bool) :
    ComputableInPolyTime
      (fun q : FindPartMeta × (FindPartSubGate × List Bool) =>
        let m := q.1
        let sg := q.2.1
        let bs := q.2.2
        if isA then
          [ (findPartKey m.bVal m.bG m.bI
              (2 * thrValA (m.n - m.k) m.bound (maxLTFOnComp m.n sg.sub sg.gate) bs + 1)
              false sg.gIdx sg.iIdx, (1, sg.iIdx)),
            (findPartKey m.bVal m.bG m.bI
              (2 * thrValA (m.n - m.k) m.bound (minLTFOnComp m.n sg.sub sg.gate) bs + 1)
              true sg.gIdx sg.iIdx, (1, sg.iIdx)) ]
        else
          [ (findPartKey m.bVal m.bG m.bI
              (2 * thrValB (m.n - m.k) m.bound (maxLTFOnComp m.n sg.sub sg.gate) bs)
              false sg.gIdx sg.iIdx, (0, sg.iIdx)),
            (findPartKey m.bVal m.bG m.bI
              (2 * thrValB (m.n - m.k) m.bound (minLTFOnComp m.n sg.sub sg.gate) bs)
              true sg.gIdx sg.iIdx, (0, sg.iIdx)) ])
      (encProd encFindPartMeta (encProd encFindPartSubGate encBits))
      (encList encFindPartRecord) := by
  let Q := FindPartMeta × (FindPartSubGate × List Bool)
  let encQ := encProd encFindPartMeta (encProd encFindPartSubGate encBits)
  have harg : ComputableInPolyTime (fun q : Q => ((q.1.n, q.2.1.sub), q.2.1.gate))
      encQ (encProd encCoordSubset encIntLTFCode) := by polytime
  have _ : ComputableInPolyTime (fun q : Q => maxLTFOnComp q.1.n q.2.1.sub q.2.1.gate)
      encQ encIntLTFCode := computableInPolyTime_maxLTFOnComp.comp harg
  have _ : ComputableInPolyTime (fun q : Q => minLTFOnComp q.1.n q.2.1.sub q.2.1.gate)
      encQ encIntLTFCode := computableInPolyTime_minLTFOnComp.comp harg
  have _ : ComputableInPolyTime (fun q : Q => (q.1.bound : ℤ)) encQ encIntBin :=
    intBin_natCast.comp (by polytime : ComputableInPolyTime (fun q : Q => q.1.bound) encQ encNat)
  have hm_u : ComputableInPolyTime (fun q : Q => q.1.n - q.1.k) encQ encUnary := by polytime
  have hm2_u : ComputableInPolyTime (fun q : Q => (q.1.n - q.1.k) / 2) encQ encUnary :=
    (unary_div_const 2).comp hm_u
  have hm2_b : ComputableInPolyTime (fun q : Q => (q.1.n - q.1.k) / 2) encQ encNat :=
    unary_to_binary.comp hm2_u
  have mkSlice (off : Q → ℕ) (hoff : ComputableInPolyTime off encQ encNat)
      (len : Q → ℕ) (hlen : ComputableInPolyTime len encQ encUnary)
      (g : Q → IntLTFCode) (hg : ComputableInPolyTime g encQ encIntLTFCode) :
      ComputableInPolyTime (fun q : Q => ltfSliceSum (off q) (len q) (g q) q.2.2) encQ encIntBin :=
    computableInPolyTime_ltfSliceSum.comp ((hoff.prod hlen).prod (hg.prod (by polytime)))
  cases isA
  · have _ := mkSlice _ hm2_b _ (by have _ := hm_u; have _ := hm2_u; polytime) _
      (computableInPolyTime_maxLTFOnComp.comp harg)
    have _ := mkSlice _ hm2_b _ (by have _ := hm_u; have _ := hm2_u; polytime) _
      (computableInPolyTime_minLTFOnComp.comp harg)
    unfold thrValB
    polytime
  · have _ := mkSlice _ (const 0) _ hm2_u _ (computableInPolyTime_maxLTFOnComp.comp harg)
    have _ := mkSlice _ (const 0) _ hm2_u _ (computableInPolyTime_minLTFOnComp.comp harg)
    unfold thrValA
    polytime

/-! ### 4. Streaming `linearPolyBox` stages and Theorem 4.5 complexity -/

private theorem computableInO_findPartSubsIdx_box :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d,
      ComputableInOWithOutput (fun p : FindPartIn =>
        let subs := sublistsOfLen p.k (List.range p.n)
        List.zipWith Prod.mk subs (List.range subs.length))
        encFindPartIn (encList encFindPartSubIdx)
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  let W2 := findPartW2
  obtain ⟨_, hk_b⟩ := computableInO_of_polyTime_box
    (E := fun p => (encFindPartIn p).length) (N := N)
    ((unary_to_binary.comp (by polytime : ComputableInPolyTime FindPartIn.k encFindPartIn encUnary)
      ).of_enc_eq (g := FindPartIn.k) fun _ => rfl) findPartEnc_le_W2
  obtain ⟨_, hrange_n⟩ := computableInO_of_polyTime_box
    (E := fun p => (encFindPartIn p).length) (N := N)
    (((ComputableInPolyTime.map unary_to_binary).comp (ComputableInPolyTime.range.comp
      (by polytime : ComputableInPolyTime FindPartIn.n encFindPartIn encUnary))).of_enc_eq
      (g := fun p : FindPartIn => List.range p.n) fun _ => congrArg (encList encNat) (by simp))
    findPartEnc_le_W2
  have hsubs_len : (fun p : FindPartIn => (sublistsOfLen p.k (List.range p.n)).length) ≼ N := by
    simpa [List.length_zipWith, List.length_range] using findPartSubsIdx_len_le
  obtain ⟨_, hsubs⟩ := computableInO_sublistsOfLen_box hk_b hrange_n
    (BigOLe.of_le fun p => by
      obtain ⟨_, hn2, _⟩ := findPartNk_le p
      dsimp only [W2, findPartW2]
      nlinarith)
    ⟨3, fun p => by
      have h1 : (encList encNat (List.range p.n)).length ≤ p.n * (2 * p.n + 1) := by
        simpa only [List.length_range] using length_encList_le encNat (List.range p.n) fun i hi =>
          (length_encNat_le_self i).trans (List.mem_range.mp hi).le
      obtain ⟨hn1, _, _⟩ := findPartNk_le p
      dsimp only [W2, findPartW2]
      nlinarith⟩
    ⟨1, fun p j hj => by
      rw [List.length_range]
      have h2 := le_findPartBoxN (n := p.n) (k := p.k) (gs := p.gs) (a := p.n.choose j)
        (b := 1) (c := 1) ((choose_le_min_pow_two_pow p.n p.k j hj).trans (Nat.le_succ _))
        (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      dsimp only [N]; omega⟩
  have hsubs_mem : ∃ c, ∀ p : FindPartIn, ∀ I ∈ sublistsOfLen p.k (List.range p.n),
      (encList encNat I).length ≤ c * (W2 p + 1) :=
    ⟨3, fun p I hI => by
      obtain ⟨hl, _, hlt⟩ := sublistsOfLen_range_props hI
      have h1 := length_encList_le encNat I fun i hi =>
        (length_encNat_le_self i).trans (hlt i hi).le
      obtain ⟨hn1, hn2, _⟩ := findPartNk_le p
      rw [hl] at h1
      dsimp only [W2, findPartW2]
      nlinarith⟩
  have hsubs_len_c := (ComputableInOWithOutput.listLengthBin (encList encNat)).comp_linear hsubs
  have hsubs_lsz : (fun p : FindPartIn =>
      (encNat (sublistsOfLen p.k (List.range p.n)).length).length) ≼ W2 :=
    (BigOLe.of_le fun _ => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound hsubs_len findPartBoxN_size_le_W2)
  obtain ⟨_, hsubs_rng⟩ := computableInO_listRange_box hsubs_len_c hsubs_len hsubs_lsz
  obtain ⟨d, hsubsIdx⟩ := computableInO_listZipWith_box hsubs hsubs_rng
    (ComputableInPolyTime.id' (encIn := encProd (encList encNat) encNat)) findPartBoxN_size_le_W2
    hsubs_len hsubs_mem (by simpa using hsubs_len)
    ⟨hsubs_lsz.choose, fun p i hi => by
      rw [length_encNat_eq_size]
      exact (Nat.size_le_size (List.mem_range.mp hi).le).trans
        ((length_encNat_eq_size _).symm.le.trans (hsubs_lsz.choose_spec p))⟩
  exact ⟨d, hsubsIdx.of_enc_eq fun _ => rfl⟩

private theorem computableInO_findPartSubGate_box :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d,
      ComputableInOWithOutput (fun p : FindPartIn =>
        let subs := sublistsOfLen p.k (List.range p.n)
        (List.zipWith Prod.mk subs (List.range subs.length),
          (findPartSubGate subs p.gs).map toFindPartSubGate))
        encFindPartIn
        (encProd (encList encFindPartSubIdx) (encList encFindPartSubGate))
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
        (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  let W2 := findPartW2
  obtain ⟨_, hsubsIdx⟩ := computableInO_findPartSubsIdx_box
  have hgsIdx_pt : ComputableInPolyTime
      (fun p : FindPartIn => List.zipWith Prod.mk p.gs (List.range p.gs.length)) encFindPartIn
      (encList (encProd encIntLTFCode encNat)) := by
    have hrng : ComputableInPolyTime (fun p : FindPartIn => List.range p.gs.length) encFindPartIn
        (encList encNat) :=
      ((ComputableInPolyTime.map unary_to_binary).comp (ComputableInPolyTime.range.comp
        (by polytime : ComputableInPolyTime (fun p : FindPartIn => p.gs.length)
          encFindPartIn encUnary))).of_enc_eq fun _ => congrArg (encList encNat) (by simp)
    exact ((ComputableInPolyTime.zip encIntLTFCode encNat).comp
      ((by polytime : ComputableInPolyTime FindPartIn.gs encFindPartIn _).prod hrng)).of_enc_eq
        fun p => congrArg _ (by simp [List.zip_eq_zipWith])
  obtain ⟨_, hgsIdx⟩ := computableInO_of_polyTime_box
    (E := fun p => (encFindPartIn p).length) (N := N) hgsIdx_pt findPartEnc_le_W2
  have hprod_len : (fun p : FindPartIn =>
      (List.zipWith Prod.mk (sublistsOfLen p.k (List.range p.n))
        (List.range (sublistsOfLen p.k (List.range p.n)).length)).length *
      (List.zipWith Prod.mk p.gs (List.range p.gs.length)).length) ≼ N :=
    ⟨1, fun p => by
      have h := findPartSubGate_length_le_boxN p.n p.k p.gs
      simp only [findPartSubGate, List.length_flatMap, List.length_map, List.length_zipWith,
        List.length_range, min_self, List.map_const', List.sum_replicate, smul_eq_mul] at h ⊢
      dsimp only [N]; omega⟩
  have hgs_mem : ∃ c, ∀ p : FindPartIn, ∀ gi ∈ List.zipWith Prod.mk p.gs (List.range p.gs.length),
      (encProd encIntLTFCode encNat gi).length ≤ c * (W2 p + 1) :=
    ⟨4, fun p gi hgi => by
      obtain ⟨hL, hi⟩ := Cslib.ForMathlib.List.zipWith_range_mem_lt hgi
      have h1 := SizedListEncoding.length_elem_le (encA := encIntLTFCode)
        (encL := encList encIntLTFCode) p.gs gi.1 hL
      have h2 : (encNat gi.2).length ≤ p.gs.length := (length_encNat_le_self _).trans hi.le
      have h3 : (encList encIntLTFCode p.gs).length ≤ (encFindPartIn p).length := by
        enc_len [encFindPartIn_apply, encFindPartInFields]
      obtain ⟨_, _, hgl⟩ := findPartNk_le p
      have hE : (encFindPartIn p).length ≤ W2 p := by dsimp only [W2, findPartW2]; nlinarith
      enc_len⟩
  obtain ⟨_, hsubGate⟩ := computableInO_cartProd_box hsubsIdx hgsIdx
    (by unfold toFindPartSubGate; polytime : ComputableInPolyTime toFindPartSubGate _ _)
    findPartBoxN_size_le_W2 hprod_len
    ⟨20, fun p _ h => findPartSubsIdx_enc_le p h⟩ hgs_mem
  exact ⟨_, (computableInO_prod_box hsubsIdx hsubGate).of_enc_eq fun p =>
    congrArg (encProd (encList encFindPartSubIdx) (encList encFindPartSubGate)) <|
      Prod.ext rfl (by simp [findPartSubGate, List.map_flatMap])⟩

private theorem computableInO_findPartMeta_box :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d, ComputableInOWithOutput (fun p : FindPartIn => findPartMeta p.n p.k p.gs)
      encFindPartIn encFindPartMeta
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  let W2 := findPartW2
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  have hsubs_cnt' : ComputableInOWithOutput
      (fun p : FindPartIn => (sublistsOfLen p.k (List.range p.n)).length) encFindPartIn encNat
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (W2 p) _)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (W2 p) _) :=
    ((ComputableInOWithOutput.listLengthBin encFindPartSubIdx).comp_linear
      (ComputableInOWithOutput.fst' hpairSG)).of_enc_eq fun p =>
      congrArg encNat (by simp [List.length_zipWith, List.length_range])
  have hmeta_pt : ComputableInPolyTime (fun q : FindPartIn × ℕ =>
      let M := andEthrBase q.1.n q.1.gs
      FindPartMeta.mk q.1.n q.1.k M (4 * M + 3).size (q.1.gs.length + 1).size (q.2 + 1).size)
      (encProd encFindPartIn encNat) encFindPartMeta := by
    let encQ := encProd encFindPartIn encNat
    have hM : ComputableInPolyTime (fun q : FindPartIn × ℕ => andEthrBase q.1.n q.1.gs)
        encQ encNat := computableInPolyTime_andEthrBase.comp (by
          polytime : ComputableInPolyTime (fun q : FindPartIn × ℕ => (q.1.n, q.1.gs))
            encQ encArityIntLTFList)
    have hbV : ComputableInPolyTime
        (fun q : FindPartIn × ℕ => (4 * andEthrBase q.1.n q.1.gs + 3).size)
        encQ encUnary := binary_size.comp (binary_add' (binary_mul' (const 4) hM) (const 3))
    have hbG : ComputableInPolyTime (fun q : FindPartIn × ℕ => (q.1.gs.length + 1).size)
        encQ encUnary := binary_size.comp (unary_to_binary.comp (by polytime))
    have hbI : ComputableInPolyTime (fun q : FindPartIn × ℕ => (q.2 + 1).size)
        encQ encUnary :=
      binary_size.comp (binary_add' (ComputableInPolyTime.snd encFindPartIn encNat) (const 1))
    exact encFindPartMeta_mk_polyTime (by polytime) (by polytime) hM hbV hbG hbI
  have hid_box : ComputableInOWithOutput (fun p : FindPartIn => p) encFindPartIn encFindPartIn
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (W2 p) 1)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (W2 p) 1) :=
    ComputableInOWithOutput.id'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  obtain ⟨cSc, hcSc⟩ : (fun p : FindPartIn =>
      (encNat (sublistsOfLen p.k (List.range p.n)).length).length) ≼ W2 :=
    (BigOLe.of_le fun _ => by rw [length_encNat_eq_size]).trans
      (BigOLe.size_of_le_bound (by simpa [List.length_zipWith, List.length_range] using
        findPartSubsIdx_len_le) findPartBoxN_size_le_W2)
  obtain ⟨d, hres⟩ := computableInO_comp_polyTime_box (computableInO_prod_box hid_box hsubs_cnt')
    hmeta_pt ⟨cSc + 4, fun p => by
      have h1 := hcSc p
      have hE : (encFindPartIn p).length ≤ W2 p := by dsimp only [W2, findPartW2]; nlinarith
      dsimp only at h1 ⊢
      rw [length_encProd]
      dsimp only
      nlinarith⟩
  exact ⟨d, hres.of_enc_eq fun _ => rfl⟩

private theorem computableInO_findPartRecsBA_box (isA : Bool) :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d, ComputableInOWithOutput
      (fun p : FindPartIn => if isA then findPartRecsA p.n p.k p.gs else findPartRecsB p.n p.k p.gs)
      encFindPartIn (encList encFindPartRecord)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  let W2 := findPartW2
  obtain ⟨_, hmeta⟩ := computableInO_findPartMeta_box
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  let fLen : ℕ → ℕ := fun m => if isA then m / 2 else m - m / 2
  have hf_le (m : ℕ) : fLen m ≤ (m + 1) / 2 := by
    cases isA <;> simp only [fLen, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hf_pt : ComputableInPolyTime (fun p : FindPartIn => fLen (p.n - p.k))
      encFindPartIn encNat := by
    have hm : ComputableInPolyTime (fun p : FindPartIn => p.n - p.k) encFindPartIn encUnary := by
      polytime
    cases isA
    · exact (unary_to_binary.comp (unary_sub.comp (hm.prod ((unary_div_const 2).comp hm)))
        ).of_enc_eq fun _ => rfl
    · exact (unary_to_binary.comp ((unary_div_const 2).comp hm)).of_enc_eq fun _ => rfl
  obtain ⟨_, hm_n⟩ := computableInO_of_polyTime_box
    (E := fun p => (encFindPartIn p).length) (N := N) hf_pt findPartEnc_le_W2
  have h2m_le : (fun p : FindPartIn => 2 ^ fLen (p.n - p.k)) ≼ N := ⟨1, fun p => by
    have h2 := le_findPartBoxN (n := p.n) (k := p.k) (gs := p.gs) (a := 1) (b := 1)
      (c := 2 ^ fLen (p.n - p.k)) (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)
      ((Nat.pow_le_pow_right (by decide) (hf_le _)).trans (Nat.le_succ _))
    dsimp only [N]; omega⟩
  obtain ⟨_, hmasks⟩ := computableInO_allMasks_box hm_n h2m_le
    (BigOLe.of_le fun p => by
      obtain ⟨hn1, _, _⟩ := findPartNk_le p
      have hfl : fLen (p.n - p.k) ≤ p.n + 1 := by have := hf_le (p.n - p.k); omega
      dsimp only [W2, findPartW2]
      nlinarith)
  have hsgm_len : (fun p : FindPartIn =>
      ((findPartSubGate (sublistsOfLen p.k (List.range p.n)) p.gs).map toFindPartSubGate).length *
      (allMasks (fLen (p.n - p.k))).length) ≼ N := ⟨1, fun p => by
    simp only [List.length_map, findPartSubGate, List.length_flatMap, List.length_zipWith,
      List.length_range, min_self, List.map_const', List.sum_replicate, smul_eq_mul,
      length_sublistsOfLen, length_allMasks]
    have h3 := le_findPartBoxN (n := p.n) (k := p.k) (gs := p.gs) (a := p.n.choose p.k)
      (b := p.gs.length) (c := 2 ^ fLen (p.n - p.k))
      ((choose_le_min_pow_two_pow p.n p.k p.k le_rfl).trans (Nat.le_succ _)) (Nat.le_succ _)
      ((Nat.pow_le_pow_right (by decide) (hf_le _)).trans (Nat.le_succ _))
    dsimp only [N]; omega⟩
  have hmask_mem (p : FindPartIn) (bs : List Bool) (hbs : bs ∈ allMasks (fLen (p.n - p.k))) :
      (encBits bs).length ≤ 1 * (W2 p + 1) := by
    rw [allMasks_eq, List.mem_map] at hbs
    obtain ⟨_, _, rfl⟩ := hbs
    rw [encBits_apply, length_lowBits]
    obtain ⟨hn1, _, _⟩ := findPartNk_le p
    have hfl : fLen (p.n - p.k) ≤ p.n + 1 := by have := hf_le (p.n - p.k); omega
    dsimp only [W2, findPartW2]
    nlinarith
  obtain ⟨_, hsgM⟩ := computableInO_cartProd_box (ComputableInOWithOutput.snd' hpairSG) hmasks
    (ComputableInPolyTime.id' (encIn := encProd encFindPartSubGate encBits))
    findPartBoxN_size_le_W2 hsgm_len
    ⟨100, fun p _ h => findPartSubGate_enc_le p h⟩ ⟨1, hmask_mem⟩
  obtain ⟨d, hrecs⟩ := computableInO_streamFlatMapWith_box hmeta hsgM
    (computableInPolyTime_findPartEmitBA isA) ⟨120, fun p => encFindPartMeta_length_le p⟩
    (by simpa [List.length_flatMap, List.map_map, Function.comp_def, List.length_map,
      List.map_const', List.sum_replicate, smul_eq_mul] using hsgm_len)
    ⟨205, fun p q hq => by
      obtain ⟨sg, hsg, hq'⟩ := List.mem_flatMap.mp hq
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hq'
      have h1 := findPartSubGate_enc_le p hsg
      have h2 := hmask_mem p bs hbs
      rw [encBits_apply] at h2
      dsimp only [W2] at h2 ⊢
      enc_len⟩
  refine ⟨d, hrecs.of_enc_eq fun p => congrArg (encList encFindPartRecord) ?_⟩
  cases isA <;> simp [fLen, findPartRecsB, findPartRecsA, findPartMeta, toFindPartSubGate,
    List.flatMap_map, List.flatMap_assoc]

private theorem computableInO_findPartSentinels_box :
    let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
    ∃ d, ComputableInOWithOutput
      (fun p : FindPartIn => (findPartGateSent p.n p.k p.gs, findPartSubSent p.n p.k p.gs))
      encFindPartIn (encProd (encList encFindPartRecord) (encList encFindPartRecord))
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d)
      (fun p => linearPolyBox (encFindPartIn p).length (N p) (findPartW2 p) d) := by
  intro N
  obtain ⟨_, hmeta⟩ := computableInO_findPartMeta_box
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  obtain ⟨_, hgateSent⟩ := computableInO_streamFlatMapWith_box hmeta
    (ComputableInOWithOutput.snd' hpairSG)
    (by polytime : ComputableInPolyTime (fun q : FindPartMeta × FindPartSubGate =>
      [(findPartKey q.1.bVal q.1.bG q.1.bI (4 * q.1.bound + 2) false q.2.gIdx q.2.iIdx,
          (2, q.2.iIdx)),
       (findPartKey q.1.bVal q.1.bG q.1.bI (4 * q.1.bound + 2) true q.2.gIdx q.2.iIdx,
          (3, q.2.iIdx))])
      (encProd encFindPartMeta encFindPartSubGate) (encList encFindPartRecord))
    ⟨120, fun p => encFindPartMeta_length_le p⟩ findPartSubGate_len_le
    ⟨100, fun p _ h => findPartSubGate_enc_le p h⟩
  obtain ⟨_, hgsLen⟩ := computableInO_of_polyTime_box (E := fun p => (encFindPartIn p).length)
    (N := N) (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun p : FindPartIn => p.gs.length) encFindPartIn encUnary)) findPartEnc_le_W2
  obtain ⟨_, hsubSent⟩ := computableInO_streamMapWith_box (computableInO_prod_box hmeta hgsLen)
    (ComputableInOWithOutput.fst' hpairSG)
    (by polytime : ComputableInPolyTime (fun q : (FindPartMeta × ℕ) × (List ℕ × ℕ) =>
      (findPartKey q.1.1.bVal q.1.1.bG q.1.1.bI 0 false q.1.2 q.2.2, (4, q.2.2)))
      (encProd (encProd encFindPartMeta encNat) (encProd (encList encNat) encNat))
      encFindPartRecord)
    ⟨244, fun p => by
      have h1 := encFindPartMeta_length_le p
      obtain ⟨_, _, hgl⟩ := findPartNk_le p
      have h2 := length_encNat_le_self p.gs.length
      have hW : p.gs.length ≤ findPartW2 p := by dsimp only [findPartW2]; nlinarith
      dsimp only [Function.comp_def]
      enc_len⟩ findPartSubsIdx_len_le ⟨20, fun p _ h => findPartSubsIdx_enc_le p h⟩
  exact ⟨_, (computableInO_prod_box hgateSent hsubSent).of_enc_eq fun p =>
    congrArg (encProd (encList encFindPartRecord) (encList encFindPartRecord)) <|
      Prod.ext (by simp [findPartGateSent, findPartMeta, toFindPartSubGate, List.flatMap_map]) rfl⟩

/-- Native `MultiTapeTM` `linearPolyBox` complexity certificate for `findGoodPartition` (a step of
Theorem 4.5) in time and space `O(findPartBoxN p.n p.k p.gs · poly(encLen))`. -/
theorem computableInO_findGoodPartition_box :
    ∃ d, ComputableInOWithOutput
      (fun p : FindPartIn => findGoodPartition p.n p.k p.gs)
      encFindPartIn (encList encNat)
      (fun p => linearPolyBox (encFindPartIn p).length
        (findPartBoxN p.n p.k p.gs) ((encFindPartIn p).length + 1) d)
      (fun p => linearPolyBox (encFindPartIn p).length
        (findPartBoxN p.n p.k p.gs) ((encFindPartIn p).length + 1) d) := by
  let N : FindPartIn → ℕ := fun p => findPartBoxN p.n p.k p.gs
  let W2 := findPartW2
  obtain ⟨_, hmeta⟩ := computableInO_findPartMeta_box
  obtain ⟨_, hpairSG⟩ := computableInO_findPartSubGate_box
  obtain ⟨_, hrecsB⟩ := computableInO_findPartRecsBA_box false
  obtain ⟨_, hrecsA⟩ := computableInO_findPartRecsBA_box true
  obtain ⟨_, hsents⟩ := computableInO_findPartSentinels_box
  have hallRecs := (computableInO_append_box (computableInO_append_box
    (computableInO_append_box hrecsB hrecsA) (ComputableInOWithOutput.fst' hsents))
    (ComputableInOWithOutput.snd' hsents)).of_enc_eq
    (g := fun p : FindPartIn => findPartAllRecs p.n p.k p.gs) fun _ => rfl
  obtain ⟨_, hbTot⟩ := computableInO_comp_polyTime_box hmeta
    (unary_to_binary.comp (by polytime : ComputableInPolyTime
      (fun m : FindPartMeta => m.bVal + 1 + m.bG + m.bI) encFindPartMeta encUnary))
    ⟨120, fun p => encFindPartMeta_length_le p⟩
  have hrecs_len : (fun p : FindPartIn => (findPartAllRecs p.n p.k p.gs).length) ≼ N :=
    ⟨7, fun p => (findPartAllRecs_length_le p.n p.k p.gs).trans (by dsimp only [N]; omega)⟩
  have hrecs_mem (p : FindPartIn) : ∀ r ∈ findPartAllRecs p.n p.k p.gs,
      (encFindPartRecord r).length ≤ 50 * (W2 p + 1) := fun ⟨_, tag', _⟩ hr => by
    obtain ⟨hkl, ht, hi⟩ := findPartAllRecs_mem_spec p.n p.k p.gs hr
    have hbt := findPartKey_bitwidth_le p
    have hsz_i := encNat_le_of_le_sublists_len p hi
    have hsz_t := (length_encNat_eq_size tag').le.trans (Nat.size_le.mpr (by omega : tag' < 2 ^ 3))
    obtain ⟨hn1, _, _⟩ := findPartNk_le p
    have hE : (encFindPartIn p).length ≤ W2 p := by dsimp only [W2, findPartW2]; nlinarith
    dsimp only [W2] at hE ⊢; enc_len [encFindPartRecord]
  obtain ⟨_, _, hsort⟩ := computableInO_radixSortLSB_box hbTot hallRecs (BigOLe.refl _)
    ⟨16, fun p => findPartKey_bitwidth_le p⟩ hrecs_len ⟨50, hrecs_mem⟩
  obtain ⟨_, hst⟩ := computableInO_listFoldl_box
    (computableInO_const_box (encIn := encFindPartIn) (encA := encFindPartState)
      (N := N) (W := W2) 0 ⟨0, 0, 0, 0, 0, false⟩) hsort computableInPolyTime_findPartFoldStep
    (by simpa only [(perm_radixSortLSB _ _).length_eq] using hrecs_len)
    ⟨50, fun p r hr => hrecs_mem p r ((perm_radixSortLSB _ _).mem_iff.mp hr)⟩
    ⟨2000, fun p j _ => findPartFoldStep_prefix_enc_le p j⟩
  have hst_sz (p : FindPartIn) := by
    simpa only [List.take_length] using findPartFoldStep_prefix_enc_le p
      (radixSortLSB ((4 * andEthrBase p.n p.gs + 3).size + 1 + (p.gs.length + 1).size +
        ((sublistsOfLen p.k (List.range p.n)).length + 1).size)
        (findPartAllRecs p.n p.k p.gs)).length
  obtain ⟨_, hbestI⟩ := computableInO_comp_polyTime_box hst
    (by polytime : ComputableInPolyTime FindPartState.bestI encFindPartState encNat) ⟨2000, hst_sz⟩
  obtain ⟨d2, hfin⟩ := computableInO_pickIndexed_box ([] : List ℕ) hbestI
    (ComputableInOWithOutput.fst' hpairSG)
    ⟨2000, fun p => ((by enc_len [encFindPartState_apply, encFindPartStateFields] :
      ∀ s : FindPartState, (encNat s.bestI).length ≤ (encFindPartState s).length) _).trans
      (hst_sz p)⟩ findPartSubsIdx_len_le ⟨20, fun p _ h => findPartSubsIdx_enc_le p h⟩
  exact ⟨2 * d2, hfin.collapse_linearPolyBox_pow_width⟩

private example :
    findGoodPartition 2 1 [⟨[1, 0], 1⟩] = [1] := by
  decide

end Cslib.Circuits.Boolean.ChenTalWang
