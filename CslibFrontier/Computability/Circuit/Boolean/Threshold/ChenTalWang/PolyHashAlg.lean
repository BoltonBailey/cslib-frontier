/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.LayerPolyAlg
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.OptionList
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.LayerSampler
import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.SubcubeAdvice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.CombinatorialLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable binary-field polynomial hash and subcube advice

This module provides the polynomial-time binary-field polynomial hash, nested layer sampler, and
subcube advice extractor underlying
[Chen, Tal, Wang, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026] on native deterministic
multi-tape Turing machines (`Turing.MultiTapeTM`):

1. **Explicit binary-field polynomial hash** (`polyHashLayerList`): evaluates the `2r`-wise
   independent polynomial hash over `Cslib.BinaryField L` using `fieldTable L` and selects nested
   layers `k = 0, …, K`.
2. **Computable subcube advice and error bound** (`subcubeAdviceCode`, `decodeAdviceList`,
   `listApproxPolyFor`, `dens_listApproxPolyFor_ne_le`): deterministic polynomial-time advice
   extraction from a concise subcube `ρ : List (Option Bool)` and explicit error bound over
   uniform `2rL`-bit seeds `allMasks (2 * r * L)`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.polyHashLayerList`, `.PolyHashLayerInput`,
  `.encPolyHashLayerInput`: computable binary-field polynomial-hash nested layers and input record.
* `Cslib.Circuits.Boolean.ChenTalWang.subcubeAdviceCode`, `.SubcubeAdviceInput`,
  `.encSubcubeAdviceInput`, `.decodeAdviceList`, `.listApproxPolyFor`: subcube advice, input
  record, and list-approximation polynomial for fixed `(seed, advCode)`.

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.length_encList_polyHashLayerList_le`,
  `.encLayerBuildCtx_polyHash_le`: encoded-length bounds for sampled layers and `LayerBuildCtx`.
* `Cslib.Circuits.Boolean.ChenTalWang.dens_listApproxPolyFor_ne_le`: explicit error bound over
  `allMasks (2 * r * L)`.
* `Cslib.Circuits.Boolean.ChenTalWang.computableInPolyTime_decodeAdviceList`,
  `.computableInPolyTime_polyHashLayerList`, `.computableInPolyTime_subcubeAdviceCode`:
  deterministic polynomial-time certificates.

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 5.1, Lemma 5.1, pp. 12–15][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Filter Cslib Cslib.BitString Cslib.BitString.PartialAssignment
open Cslib.BinaryField Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Explicit binary-field polynomial hash and nested layers -/

private def coeffWord (L : ℕ) (seed : List Bool) (j : ℕ) : List Bool :=
  (seed.drop (j * L)).take L

private def evalPolyHashBits (L r : ℕ) (tab : List (List (List Bool))) (seed : List Bool)
    (i : ℕ) : List Bool :=
  let xBits := lowBits L i
  (List.range (2 * r)).reverse.foldl
    (fun acc j => BitString.listXor L [coeffWord L seed j, fieldMul tab acc xBits])
    (List.replicate L false)

private def inDyadicSelBits (L k : ℕ) (h : List Bool) : Bool :=
  (h.drop (L - k)).all (!·)

/-- Nested layers `[Layer_0, …, Layer_K]` sampled by the explicit binary-field polynomial hash. -/
def polyHashLayerList (L r K m : ℕ) (tab : List (List (List Bool)))
    (seed : List Bool) : List (List ℕ) :=
  let hashes := (List.range m).map fun i => evalPolyHashBits L r tab seed i
  (List.range (K + 1)).map fun k =>
    (List.range m).filter fun i => inDyadicSelBits L k (hashes.getD i [])

@[simp, scoped grind =]
theorem length_polyHashLayerList (L r K m : ℕ) (tab : List (List (List Bool)))
    (seed : List Bool) : (polyHashLayerList L r K m tab seed).length = K + 1 := by
  simp [polyHashLayerList]

/-- Every layer in `polyHashLayerList` is duplicate-free, bounded in length by `m`, and has
entries `< m`. -/
theorem polyHashLayerList_props (L r K m : ℕ) (tab : List (List (List Bool))) (seed : List Bool) :
    (∀ lay ∈ polyHashLayerList L r K m tab seed, lay.Nodup) ∧
    (∀ lay ∈ polyHashLayerList L r K m tab seed, lay.length ≤ m) ∧
    (∀ lay ∈ polyHashLayerList L r K m tab seed, ∀ i ∈ lay, i < m) := by
  refine ⟨fun lay hl => ?_, fun lay hl => ?_, fun lay hl i hi => ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
    exact List.nodup_range.filter _
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
    exact (List.length_filter_le _ _).trans (by simp)
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
    exact List.mem_range.mp (List.mem_filter.mp hi).1

private noncomputable def seedToCoeffs {L : ℕ} (hL : L ≠ 0) (r : ℕ) (seed : List Bool) :
    Fin (2 * r) → BinaryField L :=
  fun j => fieldOfBits (BinaryField.basis hL) (coeffWord L seed j.val)

private noncomputable def coeffsToSeed {L : ℕ} (hL : L ≠ 0) (r : ℕ)
    (c : Fin (2 * r) → BinaryField L) : List Bool :=
  (List.ofFn fun j : Fin (2 * r) => fieldBits (BinaryField.basis hL) (c j)).flatten

private noncomputable def dyadicSelBin {L : ℕ} (hL : L ≠ 0) (k : ℕ) : Finset (BinaryField L) :=
  Finset.univ.filter fun y => (BinaryField.equivFin hL y).val < 2 ^ (L - k)

private noncomputable def embedFin {L m : ℕ} (hL : L ≠ 0) (hm : m ≤ 2 ^ L) :
    Fin m ↪ BinaryField L :=
  (Fin.castLEEmb hm).trans (BinaryField.equivFin hL).symm.toEmbedding

private theorem fieldOfBits_lowBits {L i : ℕ} (hL : L ≠ 0) (hi : i < 2 ^ L) :
    fieldOfBits (BinaryField.basis hL) (lowBits L i) =
      (BinaryField.equivFin hL).symm ⟨i, hi⟩ := by
  have hv : (fun u : Fin L => (lowBits L i).getD u.val false) =
      (BitString.equivFin L).symm ⟨i, hi⟩ := by
    funext u
    rw [getD_lowBits u.isLt, BitString.equivFin_symm_apply]
  rw [fieldOfBits, hv, BinaryField.equivFin, Equiv.symm_trans_apply, BinaryField.equivBits]
  exact (basisEquivBits_symm_apply (BinaryField.basis hL) _).symm

private theorem coeffsToSeed_seedToCoeffs {L : ℕ} (hL : L ≠ 0) (r : ℕ) {seed : List Bool}
    (hseed : seed.length = 2 * r * L) :
    coeffsToSeed hL r (seedToCoeffs hL r seed) = seed := by
  unfold coeffsToSeed seedToCoeffs
  have hcw_len (j : Fin (2 * r)) : (coeffWord L seed j.val).length = L := by
    simp only [coeffWord, List.length_take, List.length_drop, hseed]
    have hle : (j.val + 1) * L ≤ 2 * r * L := Nat.mul_le_mul_right L j.isLt
    rw [Nat.add_mul, Nat.one_mul] at hle
    omega
  have hfb : (fun j : Fin (2 * r) =>
      fieldBits (BinaryField.basis hL)
        (fieldOfBits (BinaryField.basis hL) (coeffWord L seed j.val))) =
      fun j : Fin (2 * r) => coeffWord L seed j.val :=
    funext fun j => fieldBits_fieldOfBits_of_length _ (hcw_len j)
  rw [hfb]
  exact ((List.sliceBlocks_iff_eq_flatten (fun j : Fin (2 * r) => coeffWord L seed j.val)
    hcw_len hseed).mp fun _ => rfl).symm

private theorem length_evalPolyHashBits (L r : ℕ) (tab : List (List (List Bool)))
    (seed : List Bool) (i : ℕ) : (evalPolyHashBits L r tab seed i).length = L := by
  have hgen : ∀ (l : List ℕ) (acc : List Bool), acc.length = L →
      (l.foldl (fun a j => BitString.listXor L
        [coeffWord L seed j, fieldMul tab a (lowBits L i)]) acc).length = L := by
    intro l
    induction l with
    | nil => intro _ hacc; exact hacc
    | cons _ l ih => intro _ _; exact ih _ (by simp [BitString.length_listXor])
  exact hgen _ _ (by simp)

private theorem fieldOfBits_evalPolyHashBits {L r i : ℕ} (hL : L ≠ 0) (hi : i < 2 ^ L)
    (seed : List Bool) :
    fieldOfBits (BinaryField.basis hL) (evalPolyHashBits L r (fieldTable L) seed i) =
      polynomialHash (seedToCoeffs hL r seed) ((BinaryField.equivFin hL).symm ⟨i, hi⟩) := by
  set B := BinaryField.basis hL
  set x := (BinaryField.equivFin hL).symm ⟨i, hi⟩
  have hx : fieldOfBits B (lowBits L i) = x := fieldOfBits_lowBits hL hi
  have hmul : ∀ a b, fieldOfBits B (fieldMul (fieldTable L) a b) =
      fieldOfBits B a * fieldOfBits B b := fun a b =>
    fieldOfBits_fieldMul (isMulTable_fieldTable hL) a b
  have hgen : ∀ (k : ℕ) (acc : List Bool),
      fieldOfBits B ((List.range k).reverse.foldl
        (fun a j => BitString.listXor L
          [coeffWord L seed j, fieldMul (fieldTable L) a (lowBits L i)]) acc) =
        fieldOfBits B acc * x ^ k +
          ∑ j : Fin k, fieldOfBits B (coeffWord L seed j.val) * x ^ j.val := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.foldl_cons, ih, fieldOfBits_listXor]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hmul, hx]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      ring
  have hzero : fieldOfBits B (List.replicate L false) = 0 := by
    simp only [fieldOfBits, BinaryField.ofBits]
    exact Finset.sum_eq_zero fun u _ => by simp
  unfold evalPolyHashBits polynomialHash seedToCoeffs
  simpa [hzero] using hgen (2 * r) (List.replicate L false)

private theorem card_dyadicSelBin {L : ℕ} (hL : L ≠ 0) (k : ℕ) :
    #(dyadicSelBin hL k) = 2 ^ (L - k) := by
  have h : (dyadicSelBin hL k).map (BinaryField.equivFin hL).toEmbedding =
      Finset.univ.filter (fun i : Fin (2 ^ L) => i.val < 2 ^ (L - k)) := by
    ext i
    simp only [dyadicSelBin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, hy, hyeq⟩ => hyeq ▸ hy,
      fun hi => ⟨(BinaryField.equivFin hL).symm i, by simpa using hi, by simp⟩⟩
  rw [← Finset.card_map (BinaryField.equivFin hL).toEmbedding, h, Fin.card_filter_val_lt]
  exact min_eq_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le L k))

private theorem inDyadicSelBits_iff {L k : ℕ} (hL : L ≠ 0) {h : List Bool} (hh : h.length = L) :
    inDyadicSelBits L k h = true ↔
      fieldOfBits (BinaryField.basis hL) h ∈ dyadicSelBin hL k := by
  set y := fieldOfBits (BinaryField.basis hL) h
  have hy_bits : ∀ u : Fin L, (BinaryField.equivBits hL y) u = h.getD u.val false := fun u => by
    simp [y, BinaryField.equivBits_apply, repr_fieldOfBits]
  have hval : (BinaryField.equivFin hL y).val < 2 ^ (L - k) ↔
      ∀ u : Fin L, L - k ≤ u.val → (BinaryField.equivBits hL y) u = false := by
    set v := (BinaryField.equivFin hL y).val
    have hv_bit : ∀ u : Fin L, v.testBit u.val = (BinaryField.equivBits hL y) u := fun u => by
      have h1 := BitString.equivFin_symm_apply (n := L) (BinaryField.equivFin hL y) u
      have h2 : (BitString.equivFin L).symm (BinaryField.equivFin hL y) u =
          (BinaryField.equivBits hL y) u := by
        rw [BinaryField.equivFin, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
      exact h1.symm.trans h2
    refine ⟨fun hlt u hu => (hv_bit u).symm ▸
        Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) hu)), fun hall => ?_⟩
    by_contra hge
    push Not at hge
    have hpos : 0 < v := lt_of_lt_of_le (Nat.two_pow_pos _) hge
    have hlt : Nat.log 2 v < L := Nat.log_lt_of_lt_pow hpos.ne' (BinaryField.equivFin hL y).isLt
    have hlo : 1 ≤ v / 2 ^ Nat.log 2 v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      (by simpa using Nat.pow_log_le_self 2 hpos.ne')
    have hhi : v / 2 ^ Nat.log 2 v < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      (by simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self one_lt_two v)
    have htb : v.testBit (Nat.log 2 v) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show v / 2 ^ Nat.log 2 v = 1 by omega]; rfl
    have hfalse := hall ⟨Nat.log 2 v, hlt⟩ (Nat.le_log_of_pow_le (by decide) hge)
    rw [← hv_bit ⟨Nat.log 2 v, hlt⟩, htb] at hfalse
    cases hfalse
  rw [dyadicSelBin, Finset.mem_filter, and_iff_right (Finset.mem_univ _), hval, inDyadicSelBits,
    List.all_eq_true]
  constructor
  · intro hall u hu
    rw [hy_bits u, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    have hmem : h[u.val]'(by omega) ∈ h.drop (L - k) := by
      have hget := List.getElem_mem (show u.val - (L - k) < (h.drop (L - k)).length by
        simp [hh]; omega)
      simpa [List.getElem_drop, Nat.add_sub_cancel' hu] using hget
    simpa using hall _ hmem
  · intro hall b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hget := hall ⟨L - k + j, by simp [hh] at hj; omega⟩ (Nat.le_add_right _ _)
    rw [hy_bits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hget
    simpa [List.getElem_drop] using hget

private theorem polyHashLayerList_zero (L r K m : ℕ) (tab : List (List (List Bool)))
    (seed : List Bool) :
    (polyHashLayerList L r K m tab seed).getD 0 [] = List.range m := by
  rw [polyHashLayerList, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_range]
  simp only [Option.getD_some, Nat.sub_zero, inDyadicSelBits]
  refine List.filter_eq_self.mpr fun i hi => ?_
  have hget : ((List.range m).map fun j => evalPolyHashBits L r tab seed j).getD i [] =
      evalPolyHashBits L r tab seed i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using List.mem_range.mp hi),
      List.getElem_map, List.getElem_range]; rfl
  rw [hget, List.drop_eq_nil_of_le (by simp [length_evalPolyHashBits])]
  rfl

private theorem toFinset_polyHashLayerList {L r K m k : ℕ} (hL : L ≠ 0) (hm : m ≤ 2 ^ L)
    (hk : k ≤ K) (seed : List Bool) :
    (Finset.univ.filter fun i : Fin m =>
      i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD k []) =
      sampledLayer (embedFin hL hm) (dyadicSelBin hL) polynomialHash
        (seedToCoeffs hL r seed) k := by
  ext i
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), mem_sampledLayer]
  have hk' : k < (polyHashLayerList L r K m (fieldTable L) seed).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  simp only [Option.getD_some, polyHashLayerList, List.getElem_map, List.getElem_range,
    List.mem_filter, and_iff_right (List.mem_range.mpr i.isLt)]
  have hget : ((List.range m).map fun j => evalPolyHashBits L r (fieldTable L) seed j).getD i.val []
      = evalPolyHashBits L r (fieldTable L) seed i.val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      List.getElem_map, List.getElem_range]; rfl
  rw [hget, inDyadicSelBits_iff hL (length_evalPolyHashBits _ _ _ _ _),
    fieldOfBits_evalPolyHashBits hL (lt_of_lt_of_le i.isLt hm)]
  rfl

/-! ### 2. Computable subcube advice and explicit error bound -/

private def subcubeAdviceInt (L r K : ℕ) (tab : List (List (List Bool)))
    (ρ : List (Option Bool)) (seed : List Bool) : List ℤ :=
  let layers := polyHashLayerList L r K ρ.length tab seed
  let fw (k : ℕ) : ℕ :=
    ((layers.getD k []).filter fun i => ρ.getD i none == some true).length
  (List.range (K + 1)).map fun k =>
    if k < K then (fw k : ℤ) - 2 * (fw (k + 1) : ℤ) else (fw K : ℤ)

/-- Shifted non-negative subcube advice code `a_k + 2m ∈ [0, 4m]` for `k ≤ K`. -/
def subcubeAdviceCode (L r K : ℕ) (tab : List (List (List Bool)))
    (ρ : List (Option Bool)) (seed : List Bool) : List ℕ :=
  (subcubeAdviceInt L r K tab ρ seed).map fun z => (z + 2 * (ρ.length : ℤ)).toNat

/-- Decode a shifted advice code list back to integer advice `[a_0, …, a_K]`. -/
@[expose] def decodeAdviceList (m : ℕ) (code : List ℕ) : List ℤ :=
  code.map fun u : ℕ => (u : ℤ) - 2 * (m : ℤ)

@[simp, scoped grind =]
theorem length_subcubeAdviceCode (L r K : ℕ) (tab : List (List (List Bool)))
    (ρ : List (Option Bool)) (seed : List Bool) :
    (subcubeAdviceCode L r K tab ρ seed).length = K + 1 := by
  simp [subcubeAdviceCode, subcubeAdviceInt]

/-- Every entry of `subcubeAdviceCode` lies in `[0, 4m]`. -/
theorem mem_subcubeAdviceCode_lt (L r K : ℕ) (tab : List (List (List Bool)))
    (ρ : List (Option Bool)) (seed : List Bool) {u : ℕ}
    (hu : u ∈ subcubeAdviceCode L r K tab ρ seed) : u < 4 * ρ.length + 1 := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
  have hfw (t : ℕ) :
      (((polyHashLayerList L r K ρ.length tab seed).getD t []).filter
        fun i => ρ.getD i none == some true).length ≤ ρ.length :=
    (List.length_filter_le _ _).trans <|
      (List.getD_mem_or _ t []).elim ((polyHashLayerList_props L r K ρ.length tab seed).2.1 _)
        (fun h0 => by rw [h0]; exact Nat.zero_le _)
  have h1 := hfw k
  have h2 := hfw (k + 1)
  have h3 := hfw K
  dsimp only
  split_ifs <;> omega

private theorem getD_decodeAdviceList_subcubeAdviceCode {L r K m k : ℕ} (hL : L ≠ 0)
    (hm : m ≤ 2 ^ L) (hk : k ≤ K) (ρ : List (Option Bool)) (hρ : ρ.length = m) (seed : List Bool) :
    let lay := sampledLayer (embedFin hL hm) (dyadicSelBin hL) polynomialHash
      (seedToCoeffs hL r seed)
    let fw (t : ℕ) : ℕ :=
      #{i ∈ lay t | PartialAssignment.ofOptionList (m := m) ρ i = some true}
    (decodeAdviceList m (subcubeAdviceCode L r K (fieldTable L) ρ seed)).getD k 0 =
      if k < K then (fw k : ℤ) - 2 * (fw (k + 1) : ℤ) else (fw K : ℤ) := by
  subst hρ
  intro lay fw
  set layers := polyHashLayerList L r K ρ.length (fieldTable L) seed
  have hfw_eq : ∀ t ≤ K, ((layers.getD t []).filter fun i => ρ.getD i none == some true).length =
      fw t := fun t ht => by
    dsimp only [fw, lay]
    rw [← toFinset_polyHashLayerList hL hm ht seed]
    have hmem_L : layers.getD t [] ∈ layers := by
      have ht' : t < layers.length := by simp [layers]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht']
      exact List.getElem_mem ht'
    have hpr := polyHashLayerList_props L r K ρ.length (fieldTable L) seed
    rw [← List.toFinset_card_of_nodup ((hpr.1 _ hmem_L).filter _)]
    symm
    refine Finset.card_bij (fun i _ => i.val) (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hi.1, beq_iff_eq.mpr hi.2⟩))
      (fun _ _ _ _ h => Fin.ext h) (fun a ha => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
      exact ⟨⟨a, hpr.2.2 _ hmem_L a h1⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h1, beq_iff_eq.mp h2⟩, rfl⟩)
  have hlen : k < (decodeAdviceList ρ.length
      (subcubeAdviceCode L r K (fieldTable L) ρ seed)).length := by simp [decodeAdviceList]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [decodeAdviceList, subcubeAdviceCode, subcubeAdviceInt, List.getElem_map,
    List.getElem_range]
  have hbd : ∀ t ≤ K, fw t ≤ ρ.length := fun t _ => (Finset.card_le_univ _).trans (by simp)
  split_ifs with hlt
  · rw [show ((layers.getD k []).filter _).length = fw k from hfw_eq k hk,
      show ((layers.getD (k + 1) []).filter _).length = fw (k + 1) from hfw_eq (k + 1) (by omega)]
    have := hbd (k + 1) (by omega)
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  · rw [show ((layers.getD K []).filter _).length = fw K from hfw_eq K le_rfl,
      Int.toNat_of_nonneg (by positivity)]
    ring

/-- The explicit list-approximation tagged polynomial for fixed `(L, r, K, m, w, seed, advCode)`. -/
@[expose] def listApproxPolyFor (L r K m w : ℕ) (seed : List Bool) (advCode : List ℕ) :
    List (ℕ × List ℕ) :=
  layerPolyTagged m w (polyHashLayerList L r K m (fieldTable L) seed) (decodeAdviceList m advCode)

/-- **Explicit error bound for `listApproxPolyFor`**: over uniform seeds `seed ∈ allMasks (2rL)`,
the fraction of seeds on which some coordinate `s ≤ m` of `listApproxPolyFor` with advice
`subcubeAdviceCode` disagrees with `decide (weight x = s)` is at most
`(K + 1) · r · (r² max(|free ρ|, 1) / (w/3)²)^r`. -/
theorem dens_listApproxPolyFor_ne_le {L r K m : ℕ} (hL : L ≠ 0) (hKL : K ≤ L) (hr : 1 ≤ r)
    (hm : m ≤ 2 ^ L) (ρ : List (Option Bool)) (hρ : ρ.length = m) (x : BitString m)
    (hx : (PartialAssignment.ofOptionList (m := m) ρ).Agrees x) (w : ℕ) (hw : 0 < w)
    (hμ : (#(PartialAssignment.ofOptionList (m := m) ρ).free : ℝ) / 2 ^ K ≤ 2 * w / 3) :
    (((allMasks (2 * r * L)).countP fun seed =>
        decide (∃ s ≤ m, (layerPolyCoord (listApproxPolyFor L r K m w seed
          (subcubeAdviceCode L r K (fieldTable L) ρ seed)) s).eval x ≠
            decide (weight x = s))) : ℝ) / (2 ^ (2 * r * L) : ℝ) ≤
      (K + 1) * (r * (r ^ 2 *
        max (#(PartialAssignment.ofOptionList (m := m) ρ).free : ℝ) 1 /
        ((w : ℝ) / 3) ^ 2) ^ r) := by
  classical
  set ρP := PartialAssignment.ofOptionList (m := m) ρ
  set H := (polynomialHash : (Fin (2 * r) → BinaryField L) → BinaryField L → BinaryField L)
  set ι := embedFin hL hm
  set sel := dyadicSelBin hL
  have hsel : ∀ k ≤ K, (#(sel k) : ℝ) / Fintype.card (BinaryField L) = 1 / 2 ^ k := fun k hk => by
    rw [card_dyadicSelBin hL k, BinaryField.card hL]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add,
      Nat.sub_add_cancel (hk.trans hKL)]
  have hfail := dens_layerCondition_fail_le hr (isKWiseIndependentHash_polynomialHash (2 * r))
    ι sel hsel ρP x w hw hμ
  set badSeeds : Finset (Fin (2 * r) → BinaryField L) := Finset.univ.filter fun c =>
    ¬ (weightOn (sampledLayer ι sel H c K ∩ ρP.free) x ≤ w ∧
      ∀ k < K, |(weightOn (sampledLayer ι sel H c k ∩ ρP.free) x : ℤ) -
        2 * weightOn (sampledLayer ι sel H c (k + 1) ∩ ρP.free) x| ≤ w)
  have hcard_Omega : Fintype.card (Fin (2 * r) → BinaryField L) = 2 ^ (2 * r * L) := by
    rw [Fintype.card_fun, Fintype.card_fin, BinaryField.card hL, ← pow_mul, Nat.mul_comm]
  have hcount_le : ((allMasks (2 * r * L)).countP fun seed =>
      decide (∃ s ≤ m, (layerPolyCoord (listApproxPolyFor L r K m w seed
        (subcubeAdviceCode L r K (fieldTable L) ρ seed)) s).eval x ≠
          decide (weight x = s))) ≤ badSeeds.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_allMasks _).filter _)]
    refine Finset.card_le_card_of_injOn (seedToCoeffs hL r) (fun seed hseed => ?_)
      (fun s₁ hs₁ s₂ hs₂ heq => ?_)
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hseed
      obtain ⟨_, s, _, hne⟩ := hseed
      simp only [badSeeds, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨hK_free, hB_free⟩
      apply hne
      have hprops := polyHashLayerList_props L r K m (fieldTable L) seed
      have hw_split (k : ℕ) (hk : k ≤ K) :
          weightOn (Finset.univ.filter fun i : Fin m =>
            i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD k []) x =
            weightOn (sampledLayer ι sel H (seedToCoeffs hL r seed) k ∩ ρP.free) x +
              #{i ∈ sampledLayer ι sel H (seedToCoeffs hL r seed) k | ρP i = some true} := by
        rw [toFinset_polyHashLayerList hL hm hk seed]
        exact weightOn_eq_add_fixedWeight _ ρP x hx
      have hK_lay : |(weightOn (Finset.univ.filter fun i : Fin m =>
          i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD K []) x : ℤ) -
          (decodeAdviceList m (subcubeAdviceCode L r K (fieldTable L) ρ seed)).getD K 0| ≤ w := by
        rw [hw_split K le_rfl, getD_decodeAdviceList_subcubeAdviceCode hL hm le_rfl ρ hρ seed]
        dsimp only [ι, sel, H, ρP] at hK_free ⊢
        simp only [lt_irrefl, ↓reduceIte, abs_le]
        constructor <;> push_cast <;> omega
      have hB_lay : ∀ k, k + 1 < (polyHashLayerList L r K m (fieldTable L) seed).length →
          |(weightOn (Finset.univ.filter fun i : Fin m =>
            i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD k []) x : ℤ) -
            2 * weightOn (Finset.univ.filter fun i : Fin m =>
              i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD (k + 1) []) x -
            (decodeAdviceList m (subcubeAdviceCode L r K (fieldTable L) ρ seed)).getD k 0| ≤ w := by
        intro k hk
        simp only [length_polyHashLayerList] at hk
        rw [hw_split k (by omega), hw_split (k + 1) (by omega),
          getD_decodeAdviceList_subcubeAdviceCode hL hm (by omega) ρ hρ seed]
        rw [ite_eq_left (show k < K by omega)]
        convert hB_free k (by omega) using 2
        push_cast
        ring
      have heval := eval_layerPolyCoord w (polyHashLayerList L r K m (fieldTable L) seed)
        (decodeAdviceList m (subcubeAdviceCode L r K (fieldTable L) ρ seed))
        (by simp) (by simp [decodeAdviceList]) hprops.1 hprops.2.2 x
        (by simpa [length_polyHashLayerList] using hK_lay) hB_lay s
      rw [show (Finset.univ.filter fun i : Fin m =>
          i.val ∈ (polyHashLayerList L r K m (fieldTable L) seed).getD 0 []) = Finset.univ by
        rw [polyHashLayerList_zero]
        simp] at heval
      exact heval
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hs₁ hs₂
      rcases List.mem_map.mp (allMasks_eq _ ▸ hs₁.1) with ⟨_, _, rfl⟩
      rcases List.mem_map.mp (allMasks_eq _ ▸ hs₂.1) with ⟨_, _, rfl⟩
      rw [← coeffsToSeed_seedToCoeffs hL r (length_lowBits _ _), heq,
        coeffsToSeed_seedToCoeffs hL r (length_lowBits _ _)]
  have hd_eq : (badSeeds.dens : ℝ) = (badSeeds.card : ℝ) / (2 ^ (2 * r * L) : ℝ) := by
    simp [Finset.dens, hcard_Omega]
  calc _ ≤ (badSeeds.card : ℝ) / (2 ^ (2 * r * L) : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hcount_le) (by positivity)
    _ = (badSeeds.dens : ℝ) := hd_eq.symm
    _ ≤ _ := hfail

/-! ### 3. Polynomial-time `MultiTapeTM` certificates for hash, layers, and advice -/

/-- Input record for `polyHashLayerList`: unary parameters `L`, `r`, `K`, `m`, multiplication table
`tab` for `BinaryField L`, and bit-list seed `seed`. -/
structure PolyHashLayerInput where
  /-- Binary-field degree `L` (encoded in unary). -/
  L : ℕ
  /-- Half-independence parameter `r` (encoded in unary). -/
  r : ℕ
  /-- Maximum layer index `K` (encoded in unary). -/
  K : ℕ
  /-- Number of coordinates `m` (encoded in unary). -/
  m : ℕ
  /-- Multiplication table for `BinaryField L`. -/
  tab : List (List (List Bool))
  /-- Flat hash seed bitstring. -/
  seed : List Bool
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `PolyHashLayerInput` (unary `L, r, K, m`, table `tab`, bit-list
`seed`). -/
enc_structure encPolyHashLayerInput : PolyHashLayerInput where
  L : encUnary, r : encUnary, K : encUnary, m : encUnary, tab : encTable, seed : encBits

/-- Input record for `subcubeAdviceCode`: unary parameters `L`, `r`, `K`, multiplication table
`tab`, concise subcube `ρ : List (Option Bool)`, and bit-list seed `seed`. -/
structure SubcubeAdviceInput where
  /-- Binary-field degree `L` (encoded in unary). -/
  L : ℕ
  /-- Half-independence parameter `r` (encoded in unary). -/
  r : ℕ
  /-- Maximum layer index `K` (encoded in unary). -/
  K : ℕ
  /-- Multiplication table for `BinaryField L`. -/
  tab : List (List (List Bool))
  /-- Concise subcube description (`none` = free, `some b` = fixed to `b`). -/
  ρ : List (Option Bool)
  /-- Flat hash seed bitstring. -/
  seed : List Bool
  deriving DecidableEq, Inhabited

/-- Binary-tape encoding of `SubcubeAdviceInput` (unary `L, r, K`, table `tab`, silent-option list
`ρ`, bit-list `seed`). -/
enc_structure encSubcubeAdviceInput : SubcubeAdviceInput where
  L : encUnary, r : encUnary, K : encUnary, tab : encTable,
  ρ : (encList (encSilentOption encBool)), seed : encBits

/-- Polynomial-time computability of `decodeAdviceList` (unary `m`, binary code list). -/
theorem computableInPolyTime_decodeAdviceList :
    ComputableInPolyTime (fun p : ℕ × List ℕ => decodeAdviceList p.1 p.2)
      (encProd encUnary (encList encNat)) (encList encIntBin) := by
  have _ : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => (q.1.1 : ℤ))
      (encProd (encProd encUnary (encList encNat)) encNat) encIntBin :=
    intBin_natCast_unary.comp (by polytime)
  exact ComputableInPolyTime.mapWithInput (by polytime) (by polytime)

private structure EvalPolyHashInput where
  L : ℕ
  r : ℕ
  tab : List (List (List Bool))
  seed : List Bool
  i : ℕ

private instance : Inhabited EvalPolyHashInput := ⟨⟨0, 0, [], [], 0⟩⟩

private enc_structure encEvalPolyHashInput : EvalPolyHashInput where
  L : encUnary, r : encUnary, tab : encTable, seed : encBits, i : encNat

attribute [local fun_prop] encEvalPolyHashInput_L_polyTime encEvalPolyHashInput_r_polyTime
  encEvalPolyHashInput_tab_polyTime encEvalPolyHashInput_seed_polyTime
  encEvalPolyHashInput_i_polyTime encEvalPolyHashInput_mk_polyTime

private theorem computableInPolyTime_inDyadicSelBits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => inDyadicSelBits p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBool := by
  polytime [inDyadicSelBits]

private theorem computableInPolyTime_evalPolyHashBits :
    ComputableInPolyTime
      (fun p : EvalPolyHashInput => evalPolyHashBits p.L p.r p.tab p.seed p.i)
      encEvalPolyHashInput encBits := by
  let encQ := encProd (encProd encEvalPolyHashInput encBits) encUnary
  let stepFn : EvalPolyHashInput → List Bool → ℕ → List Bool :=
    fun p acc j =>
      BitString.listXor p.L [coeffWord p.L p.seed j, fieldMul p.tab acc (lowBits p.L p.i)]
  have hstep : ComputableInPolyTime
      (fun q : (EvalPolyHashInput × List Bool) × ℕ => stepFn q.1.1 q.1.2 q.2) encQ encBits := by
    have hcw : ComputableInPolyTime
        (fun q : (EvalPolyHashInput × List Bool) × ℕ => coeffWord q.1.1.L q.1.1.seed q.2)
        encQ encBits := by polytime [coeffWord]
    have hfm : ComputableInPolyTime
        (fun q : (EvalPolyHashInput × List Bool) × ℕ =>
          fieldMul q.1.1.tab q.1.2 (lowBits q.1.1.L q.1.1.i)) encQ encBits :=
      computableInPolyTime_fieldMul' (by polytime) (by polytime) (by polytime)
    exact bitsXorWithInput (by polytime) (by have _ := hcw; have _ := hfm; polytime)
  have hfold := (ComputableInPolyTime.foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (par := id) (list := fun p : EvalPolyHashInput => (List.range (2 * p.r)).reverse)
    (init := fun p => List.replicate p.L false) (step := stepFn)
    id' (ComputableInPolyTime.listReverseWithInput (ComputableInPolyTime.range.comp (by polytime)))
    (by polytime) hstep (invariant := fun p _ acc => acc.length = p.L)
    (fun _ => by simp) (fun _ _ _ _ _ _ => by simp [stepFn, BitString.length_listXor])
    (size := fun p => p.L) (by growth_poly)
    (fun _ _ _ _ h => by rw [encBits_apply, h])).1
  exact hfold.of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `polyHashLayerList` on `PolyHashLayerInput`. -/
theorem computableInPolyTime_polyHashLayerList :
    ComputableInPolyTime
      (fun p : PolyHashLayerInput => polyHashLayerList p.L p.r p.K p.m p.tab p.seed)
      encPolyHashLayerInput (encList (encList encNat)) := by
  have hrangeM : ComputableInPolyTime (fun p : PolyHashLayerInput => List.range p.m)
      encPolyHashLayerInput (encList encNat) :=
    ComputableInPolyTime.range_binary' (by polytime)
  have hhashes : ComputableInPolyTime
      (fun p : PolyHashLayerInput =>
        (List.range p.m).map fun i => evalPolyHashBits p.L p.r p.tab p.seed i)
      encPolyHashLayerInput (encList encBits) :=
    ComputableInPolyTime.mapWithInput (encIn := encPolyHashLayerInput)
      (f := fun p i => evalPolyHashBits p.L p.r p.tab p.seed i) hrangeM
      ((computableInPolyTime_evalPolyHashBits.comp (by polytime : ComputableInPolyTime
        (fun q : PolyHashLayerInput × ℕ => EvalPolyHashInput.mk q.1.L q.1.r q.1.tab q.1.seed q.2)
        (encProd encPolyHashLayerInput encNat) encEvalPolyHashInput)).of_enc_eq fun _ => rfl)
  have hget : ComputableInPolyTime
      (fun r : (PolyHashLayerInput × ℕ) × ℕ =>
        ((List.range r.1.1.m).map fun i =>
          evalPolyHashBits r.1.1.L r.1.1.r r.1.1.tab r.1.1.seed i).getD r.2 [])
      (encProd (encProd encPolyHashLayerInput encUnary) encNat) encBits :=
    (optionGetDWithInput (listGetElem?_binary_with (encA := encBits)
      (hhashes.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.snd _ _)) (const [])).of_enc_eq fun _ =>
        congrArg encBits (by simp [List.getD_eq_getElem?_getD])
  have hfilt := ComputableInPolyTime.filterWithInput
    (encIn := encProd encPolyHashLayerInput encUnary)
    (test := fun q i => inDyadicSelBits q.1.L q.2
      (((List.range q.1.m).map fun j =>
        evalPolyHashBits q.1.L q.1.r q.1.tab q.1.seed j).getD i []))
    (hrangeM.comp (ComputableInPolyTime.fst _ _))
    (computableInPolyTime_inDyadicSelBits.comp ((by polytime : ComputableInPolyTime
      (fun r : (PolyHashLayerInput × ℕ) × ℕ => (r.1.1.L, r.1.2))
      (encProd (encProd encPolyHashLayerInput encUnary) encNat) (encProd encUnary encUnary)).prod
      hget))
  exact ComputableInPolyTime.mapWithInput (encIn := encPolyHashLayerInput)
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
      (fun p : PolyHashLayerInput => p.K + 1) encPolyHashLayerInput encUnary)) hfilt

/-- Polynomial-time computability of `subcubeAdviceCode` on `SubcubeAdviceInput`. -/
theorem computableInPolyTime_subcubeAdviceCode :
    ComputableInPolyTime
      (fun p : SubcubeAdviceInput => subcubeAdviceCode p.L p.r p.K p.tab p.ρ p.seed)
      encSubcubeAdviceInput (encList encNat) := by
  let encOpt := encSilentOption encBool
  have hm : ComputableInPolyTime (fun p : SubcubeAdviceInput => p.ρ.length)
      encSubcubeAdviceInput encUnary :=
    (ComputableInPolyTime.length_list encOpt).comp (by polytime)
  have hlayers : ComputableInPolyTime
      (fun p : SubcubeAdviceInput => polyHashLayerList p.L p.r p.K p.ρ.length p.tab p.seed)
      encSubcubeAdviceInput (encList (encList encNat)) :=
    computableInPolyTime_polyHashLayerList.comp (by
      have _ := hm
      polytime : ComputableInPolyTime
        (fun p : SubcubeAdviceInput => PolyHashLayerInput.mk p.L p.r p.K p.ρ.length p.tab p.seed)
        encSubcubeAdviceInput encPolyHashLayerInput)
  let fw (p : SubcubeAdviceInput) (t : ℕ) : ℕ :=
    ((polyHashLayerList p.L p.r p.K p.ρ.length p.tab p.seed).getD t [] |>.filter
      fun i => p.ρ.getD i none == some true).length
  have hfw : ComputableInPolyTime (fun q : SubcubeAdviceInput × ℕ => fw q.1 q.2)
      (encProd encSubcubeAdviceInput encUnary) encNat := by
    have hgetRho : ComputableInPolyTime
        (fun r : (SubcubeAdviceInput × ℕ) × ℕ => r.1.1.ρ.getD r.2 none)
        (encProd (encProd encSubcubeAdviceInput encUnary) encNat) encOpt := by
      simpa only [List.getD_eq_getElem?_getD] using
        optionGetDWithInput (listGetElem?_binary_with (encA := encOpt)
          (by polytime) (ComputableInPolyTime.snd _ _)) (const (encOut := encOpt) none)
    exact unary_to_binary.comp ((ComputableInPolyTime.length_list encNat).comp
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.listGetDWithInput
          (hlayers.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _) [])
        ((of_finite (encIn := encOpt) (encOut := encBool) (· == some true)).comp hgetRho)))
  have hfwZ (f : SubcubeAdviceInput × ℕ → ℕ)
      (hf : ComputableInPolyTime f (encProd encSubcubeAdviceInput encUnary) encUnary) :
      ComputableInPolyTime (fun q : SubcubeAdviceInput × ℕ => (fw q.1 (f q) : ℤ))
        (encProd encSubcubeAdviceInput encUnary) encIntBin :=
    intBin_natCast.comp (hfw.comp ((ComputableInPolyTime.fst _ _).prod hf))
  have hbody : ComputableInPolyTime
      (fun q : SubcubeAdviceInput × ℕ =>
        if q.2 < q.1.K then (fw q.1 q.2 : ℤ) - 2 * (fw q.1 (q.2 + 1) : ℤ)
        else (fw q.1 q.1.K : ℤ))
      (encProd encSubcubeAdviceInput encUnary) encIntBin := by
    have _ := hfwZ (fun q => q.2) (by polytime)
    have _ := hfwZ (fun q => q.2 + 1) (by polytime)
    have hK := hfwZ (fun q => q.1.K) (by polytime)
    exact (ComputableInPolyTime.ite (by polytime : ComputableInPolyTime
        (fun q : SubcubeAdviceInput × ℕ => decide (q.2 < q.1.K))
        (encProd encSubcubeAdviceInput encUnary) encBool)
      (by polytime : ComputableInPolyTime
        (fun q : SubcubeAdviceInput × ℕ => (fw q.1 q.2 : ℤ) - 2 * (fw q.1 (q.2 + 1) : ℤ))
        (encProd encSubcubeAdviceInput encUnary) encIntBin) hK).of_enc_eq fun q =>
        congrArg encIntBin <| by by_cases hlt : q.2 < q.1.K <;> simp [hlt]
  have hint := ComputableInPolyTime.mapWithInput (encIn := encSubcubeAdviceInput)
    (f := fun (p : SubcubeAdviceInput) (k : ℕ) =>
      if k < p.K then (fw p k : ℤ) - 2 * (fw p (k + 1) : ℤ) else (fw p p.K : ℤ))
    (ComputableInPolyTime.range.comp (by polytime : ComputableInPolyTime
      (fun p : SubcubeAdviceInput => p.K + 1) encSubcubeAdviceInput encUnary)) hbody
  have hshift : ComputableInPolyTime
      (fun q : SubcubeAdviceInput × ℤ => (q.2 + (2 : ℤ) * (q.1.ρ.length : ℤ)).toNat)
      (encProd encSubcubeAdviceInput encIntBin) encNat := by
    have _ : ComputableInPolyTime (fun q : SubcubeAdviceInput × ℤ => (q.1.ρ.length : ℤ))
        (encProd encSubcubeAdviceInput encIntBin) encIntBin :=
      intBin_natCast_unary.comp (hm.comp (ComputableInPolyTime.fst _ _))
    polytime
  exact ComputableInPolyTime.mapWithInput hint hshift

/-- Encoded-length upper bound for `polyHashLayerList`. -/
theorem length_encList_polyHashLayerList_le (L r K m : ℕ) (tab : List (List (List Bool)))
    (seed : List Bool) :
    (encList (encList encNat) (polyHashLayerList L r K m tab seed)).length ≤
      (K + 1) * (2 * (m * (2 * m + 1)) + 1) := by
  have hpr := polyHashLayerList_props L r K m tab seed
  exact length_encList_le_mul (encList encNat) (by simp) fun lay hl =>
    length_encList_le_mul encNat (hpr.2.1 lay hl) fun i hi =>
      (length_encNat_le_self i).trans (hpr.2.2 lay hl i hi).le

/-- Encoded-length upper bound for `LayerBuildCtx` constructed from `polyHashLayerList` and
`decodeAdviceList`. -/
theorem encLayerBuildCtx_polyHash_le (L r K m w : ℕ) (tab : List (List (List Bool)))
    (seed : List Bool) (adv : List ℕ) (hadv_len : adv.length = K + 1)
    (hadv_lt : ∀ d ∈ adv, d < 4 * m + 1) :
    (encLayerBuildCtx ⟨m, w, (polyHashLayerList L r K m tab seed).reverse,
      (decodeAdviceList m adv).reverse⟩).length ≤
      256 * ((K + 1) + 1) * (m + 1) ^ 2 + 16 * w + 16 := by
  have hL_enc : (encList (encList encNat) (polyHashLayerList L r K m tab seed).reverse).length ≤
      (K + 1) * (2 * (m * (2 * m + 1)) + 1) :=
    (length_encList_reverse _ _).trans_le (length_encList_polyHashLayerList_le L r K m tab seed)
  have hA_enc : (encList encIntBin (decodeAdviceList m adv).reverse).length ≤
      (K + 1) * (2 * (4 * m + 2) + 1) :=
    length_encList_le_mul encIntBin (by simp [decodeAdviceList, hadv_len]) fun z hz => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
      rw [length_encIntBin]
      exact Nat.succ_le_succ ((Nat.size_le_self _).trans (by have := hadv_lt u hu; omega))
  have hctx : (encLayerBuildCtx ⟨m, w, (polyHashLayerList L r K m tab seed).reverse,
      (decodeAdviceList m adv).reverse⟩).length ≤
      16 * m + 16 * w + 16 * (encList (encList encNat)
        (polyHashLayerList L r K m tab seed).reverse).length +
      16 * (encList encIntBin (decodeAdviceList m adv).reverse).length + 16 := by
    enc_len [encLayerBuildCtx_apply]
  nlinarith

end Cslib.Circuits.Boolean.ChenTalWang
