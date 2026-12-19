/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Combination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Polynomial-time combinatorial number system for fixed-weight bit strings and bitmasks

Certifies `Turing.MultiTapeTM.ComputableInPolyTime` for lexicographic combinatorial unranking
(`Cslib.BitString.unrankCombination`) on `List Bool` and for its binary-bitmask counterparts
(`Cslib.BitString.unrankCombinationMask`, `Cslib.BitString.rankCombinationMask`), using
`ComputableInPolyTime.binary_choose'` with unary length/weight `(L, m)` and binary rank/mask.

## Main definitions

* `Cslib.BitString.encCombinationQuery`: encoding of combinatorial rank/unrank queries `((L, m), x)`
  with unary length/weight `(L, m)` and binary rank or bitmask `x`.
* `Cslib.BitString.unrankCombinationMask`: MSB-first binary bitmask of the rank-`r` weight-`m`
  combination of length `L`, equal to `Turing.MultiTapeTM.ofBits (unrankCombination L m r).reverse`.
* `Cslib.BitString.rankCombinationMask`: lexicographic rank of an `L`-bit binary mask `a` of
  weight `m`.

## Main results

* `Cslib.BitString.unrankCombinationMask_eq_ofBits`: `unrankCombinationMask` equals the LSB-first
  value of `(unrankCombination L m r).reverse`.
* `Cslib.BitString.rankCombinationMask_unrankCombinationMask`: `rankCombinationMask` inverts
  `unrankCombinationMask` on valid ranks `r < L.choose m`.
* `Cslib.BitString.computableInPolyTime_unrankCombination`: polynomial-time combinatorial unranking
  into `encBits`.
* `Cslib.BitString.computableInPolyTime_unrankCombinationMask`: polynomial-time combinatorial
  bitmask unranking into `encNat`.
* `Cslib.BitString.computableInPolyTime_rankCombinationMask`: polynomial-time combinatorial
  bitmask ranking into `encNat`.
-/

public section

namespace Cslib.BitString

open Turing.MultiTapeTM

/-! ### Bitmask definitions and bridge to `unrankCombination` -/

/-- Lexicographic rank of an `L`-bit binary mask `a` (precondition: `a < 2 ^ L`, popcount `m`)
among masks of Hamming weight `m` (`0` before `1` from MSB down to LSB). -/
@[expose] def rankCombinationMask : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, m, a =>
    if a < 2 ^ L then rankCombinationMask L m a
    else L.choose m + if m = 0 then 0 else rankCombinationMask L (m - 1) (a - 2 ^ L)

/-- MSB-first binary bitmask of rank `r` among length-`L` masks of Hamming weight `m`. -/
@[expose] def unrankCombinationMask : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, m, r =>
    if r < L.choose m then unrankCombinationMask L m r
    else 2 ^ L + unrankCombinationMask L (m - 1) (r - L.choose m)

/-- `unrankCombinationMask L m r` reads the reversed indicator `unrankCombination L m r` as a
binary natural. -/
theorem unrankCombinationMask_eq_ofBits (L m r : ℕ) :
    unrankCombinationMask L m r = ofBits (unrankCombination L m r).reverse := by
  induction L generalizing m r with
  | zero => rfl
  | succ L ih =>
    rw [unrankCombinationMask, unrankCombination.eq_def]
    dsimp only
    split_ifs with hlt
    · rw [List.reverse_cons, ofBits_append, ih m r]
      simp [ofBits]
    · rw [List.reverse_cons, ofBits_append, List.length_reverse, length_unrankCombination,
        ih (m - 1) (r - L.choose m)]
      simp [ofBits, Nat.add_comm]

/-- `unrankCombinationMask L m r` is strictly less than `2 ^ L`. -/
theorem unrankCombinationMask_lt_two_pow (L m r : ℕ) :
    unrankCombinationMask L m r < 2 ^ L := by
  rw [unrankCombinationMask_eq_ofBits]
  simpa only [List.length_reverse, length_unrankCombination] using
    ofBits_lt_two_pow (unrankCombination L m r).reverse

/-- `rankCombinationMask` inverts `unrankCombinationMask` for every valid rank `r < L.choose m`. -/
theorem rankCombinationMask_unrankCombinationMask (L m r : ℕ) (hr : r < L.choose m) :
    rankCombinationMask L m (unrankCombinationMask L m r) = r := by
  induction L generalizing m r with
  | zero =>
    cases m with
    | zero => simp only [Nat.choose_zero_right] at hr; simp [rankCombinationMask]; omega
    | succ m => simp only [Nat.choose_zero_succ] at hr; omega
  | succ L ih =>
    rw [unrankCombinationMask]
    split_ifs with hlt
    · rw [rankCombinationMask, ite_eq_left (unrankCombinationMask_lt_two_pow L m r)]
      exact ih m r hlt
    · rw [rankCombinationMask, ite_eq_right (by omega : ¬ 2 ^ L + unrankCombinationMask L (m - 1)
        (r - L.choose m) < 2 ^ L)]
      cases m with
      | zero => simp only [Nat.choose_zero_right] at hr hlt; omega
      | succ m =>
        have hr' : r < L.choose m + L.choose (m + 1) := by
          simpa only [Nat.choose_succ_succ] using hr
        have hlt' : ¬ r < L.choose (m + 1) := hlt
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
        rw [ih m (r - L.choose (m + 1)) (by omega)]
        omega

/-- Encoding of combinatorial rank/unrank queries `((L, m), x)`: length `L` and weight `m` in
unary (`encUnary`), paired with a binary natural `x` (`encNat`) for the rank or bitmask.
`encProd` frames the unary pair `(L, m)` (and `L` within it); the binary `x` is last and
unframed. -/
abbrev encCombinationQuery : ((ℕ × ℕ) × ℕ) ↪ List Bool :=
  encProd (encProd encUnary encUnary) encNat

private theorem encCombinationQuery_bounds (L m x : ℕ) :
    L ≤ (encCombinationQuery ((L, m), x)).length ∧
    m ≤ (encCombinationQuery ((L, m), x)).length ∧
    (encNat x).length ≤ (encCombinationQuery ((L, m), x)).length := by
  enc_len [encCombinationQuery]

/-! ### Polynomial-time certificate for `unrankCombination` and `unrankCombinationMask` -/

private structure UnrankBitsState where
  remL : ℕ
  remM : ℕ
  remR : ℕ
  out : List Bool

private enc_structure encUnrankBitsState : UnrankBitsState where
  remL : encUnary, remM : encUnary, remR : encNat, out : encBits

private def unrankBitsStep (st : UnrankBitsState) : UnrankBitsState :=
  if st.remL = 0 then st
  else
    let L' := st.remL - 1
    let c := L'.choose st.remM
    if st.remR < c then ⟨L', st.remM, st.remR, st.out ++ [false]⟩
    else ⟨L', st.remM - 1, st.remR - c, st.out ++ [true]⟩

private theorem unrankBitsStep_iter_eq (L m r : ℕ) (acc : List Bool) :
    (unrankBitsStep^[L] ⟨L, m, r, acc⟩).out = acc ++ unrankCombination L m r := by
  induction L generalizing m r acc with
  | zero => simp [unrankCombination]
  | succ L ih =>
    rw [Function.iterate_succ_apply, unrankBitsStep]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [unrankCombination]
    split_ifs with hlt
    · rw [ih m r (acc ++ [false]), List.append_assoc, List.singleton_append]
    · rw [ih (m - 1) (r - L.choose m) (acc ++ [true]), List.append_assoc, List.singleton_append]

private theorem unrankBitsStep_bounds (L m r i : ℕ) :
    let st := unrankBitsStep^[i] ⟨L, m, r, []⟩
    st.remL ≤ L ∧ st.remM ≤ m ∧ st.remR ≤ r ∧ st.out.length ≤ i := by
  induction i with
  | zero => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize hst : unrankBitsStep^[i] ⟨L, m, r, []⟩ = st at ih ⊢
    rcases ih with ⟨hL, hM, hR, hout⟩
    dsimp only [unrankBitsStep]
    split_ifs with h0 hlt
    · exact ⟨hL, hM, hR, hout.trans (Nat.le_succ i)⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; omega

/-- Combinatorial unranking `unrankCombination L m r` is computable in polynomial time from unary
`(L, m)` and binary rank `r` (`encCombinationQuery`). -/
@[fun_prop, program_certificate] theorem computableInPolyTime_unrankCombination :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => unrankCombination p.1.1 p.1.2 p.2)
      encCombinationQuery encBits := by
  have hstep : ComputableInPolyTime unrankBitsStep encUnrankBitsState encUnrankBitsState := by
    polytime [unrankBitsStep]
  have hit := ComputableInPolyTime.iterate (encIn := encCombinationQuery)
    (count := fun p : (ℕ × ℕ) × ℕ => p.1.1) (by polytime)
    (init := fun p : (ℕ × ℕ) × ℕ => (⟨p.1.1, p.1.2, p.2, []⟩ : UnrankBitsState)) (by polytime) hstep
    (bound := fun p => 32 * (encCombinationQuery p).length + 32)
    (PolyBounded.of_forall_le 32 1 fun _ => by rw [pow_one]; omega)
    fun ⟨⟨L, m⟩, r⟩ i hi => by
      dsimp only at hi
      obtain ⟨hL, hM, hR, hout⟩ := unrankBitsStep_bounds L m r i
      obtain ⟨hinL, hinM, hinR⟩ := encCombinationQuery_bounds L m r
      set st := unrankBitsStep^[i] ⟨L, m, r, []⟩
      have hR_sz : (encNat st.remR).length ≤ (encNat r).length := by
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size hR
      change (encUnrankBitsState st).length ≤
        32 * (encCombinationQuery ((L, m), r)).length + 32
      enc_len [encUnrankBitsState_apply, encUnrankBitsStateFields]
  exact (encUnrankBitsState_out_polyTime hit).of_enc_eq fun ⟨⟨L, m⟩, r⟩ =>
    congrArg encBits (by simpa only [List.nil_append] using (unrankBitsStep_iter_eq L m r []).symm)

/-- Combinatorial bitmask unranking `unrankCombinationMask L m r` is computable in polynomial time
from unary `(L, m)` and binary rank `r` (`encCombinationQuery`). -/
theorem computableInPolyTime_unrankCombinationMask :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => unrankCombinationMask p.1.1 p.1.2 p.2)
      encCombinationQuery encNat :=
  (ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.bitsReverse.comp computableInPolyTime_unrankCombination)).of_enc_eq
    fun ⟨⟨L, m⟩, r⟩ => congrArg encNat (unrankCombinationMask_eq_ofBits L m r)

/-! ### Polynomial-time certificate for `rankCombinationMask` -/

private structure RankMaskState where
  remL : ℕ
  remM : ℕ
  remA : ℕ
  acc : ℕ
  done : Bool

private enc_structure encRankMaskState : RankMaskState where
  remL : encUnary, remM : encUnary, remA : encNat, acc : encNat, done : encBool

private def rankMaskStep (st : RankMaskState) : RankMaskState :=
  if st.done || decide (st.remL = 0) then st
  else
    let L' := st.remL - 1
    let p2 := 2 ^ L'
    if st.remA < p2 then ⟨L', st.remM, st.remA, st.acc, false⟩
    else if st.remM = 0 then ⟨L', 0, 0, st.acc + L'.choose 0, true⟩
    else ⟨L', st.remM - 1, st.remA - p2, st.acc + L'.choose st.remM, false⟩

private theorem rankMaskStep_iter_eq (L m a acc : ℕ) :
    (rankMaskStep^[L] ⟨L, m, a, acc, false⟩).acc = acc + rankCombinationMask L m a := by
  induction L generalizing m a acc with
  | zero => simp [rankCombinationMask]
  | succ L ih =>
    rw [Function.iterate_succ_apply, rankMaskStep]
    simp only [Bool.false_or, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [rankCombinationMask]
    split_ifs with hlt hm0
    · exact ih m a acc
    · subst hm0
      have hfix : ∀ t, rankMaskStep^[t] ⟨L, 0, 0, acc + L.choose 0, true⟩ =
          ⟨L, 0, 0, acc + L.choose 0, true⟩ := fun t => by
        induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', iht, rankMaskStep]; rfl
      rw [hfix, Nat.add_zero]
    · rw [ih (m - 1) (a - 2 ^ L) (acc + L.choose m), Nat.add_assoc]

private theorem rankMaskStep_bounds (L m a i : ℕ) :
    let st := rankMaskStep^[i] ⟨L, m, a, 0, false⟩
    st.remL ≤ L ∧ st.remM ≤ m ∧ st.remA ≤ a ∧ st.acc ≤ i * 2 ^ L := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize hst : rankMaskStep^[i] ⟨L, m, a, 0, false⟩ = st at ih ⊢
    rcases ih with ⟨hL, hM, hA, hacc⟩
    dsimp only [rankMaskStep]
    split_ifs with hd hlt hm0 <;> try dsimp only
    · exact ⟨hL, hM, hA, hacc.trans (Nat.mul_le_mul_right _ (Nat.le_succ i))⟩
    · exact ⟨by omega, hM, hA, hacc.trans (Nat.mul_le_mul_right _ (Nat.le_succ i))⟩
    · refine ⟨by omega, by omega, by omega, ?_⟩
      have hc : (st.remL - 1).choose 0 ≤ 2 ^ L := by
        simp only [Nat.choose_zero_right]; exact Nat.one_le_two_pow
      calc _ ≤ i * 2 ^ L + 2 ^ L := Nat.add_le_add hacc hc
        _ = (i + 1) * 2 ^ L := by ring
    · refine ⟨by omega, by omega, (Nat.sub_le _ _).trans hA, ?_⟩
      have hsub : st.remL - 1 ≤ L := by omega
      have hc := (Nat.choose_le_two_pow _ st.remM).trans (Nat.pow_le_pow_right (by decide) hsub)
      calc _ ≤ i * 2 ^ L + 2 ^ L := Nat.add_le_add hacc hc
        _ = (i + 1) * 2 ^ L := by ring

/-- Combinatorial bitmask ranking `rankCombinationMask L m a` is computable in polynomial time
from unary `(L, m)` and binary mask `a` (`encCombinationQuery`). -/
theorem computableInPolyTime_rankCombinationMask :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => rankCombinationMask p.1.1 p.1.2 p.2)
      encCombinationQuery encNat := by
  have hstep : ComputableInPolyTime rankMaskStep encRankMaskState encRankMaskState := by
    polytime [rankMaskStep]
  have hit := ComputableInPolyTime.iterate (encIn := encCombinationQuery)
    (count := fun p : (ℕ × ℕ) × ℕ => p.1.1) (by polytime)
    (init := fun p : (ℕ × ℕ) × ℕ => (⟨p.1.1, p.1.2, p.2, 0, false⟩ : RankMaskState)) (by polytime)
    hstep
    (bound := fun p => 32 * (encCombinationQuery p).length + 32)
    (PolyBounded.of_forall_le 32 1 fun _ => by rw [pow_one]; omega)
    fun ⟨⟨L, m⟩, a⟩ i hi => by
      obtain ⟨hL, hM, hA, hacc⟩ := rankMaskStep_bounds L m a i
      obtain ⟨hinL, hinM, hinA⟩ := encCombinationQuery_bounds L m a
      set st := rankMaskStep^[i] ⟨L, m, a, 0, false⟩
      have hacc_sz : (encNat st.acc).length ≤ 2 * L + 1 := by
        have hlt : st.acc < 2 ^ (2 * L) := by
          have hi2 : i < 2 ^ L := hi.trans_lt Nat.lt_two_pow_self
          calc _ ≤ i * 2 ^ L := hacc
            _ < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_right hi2 (Nat.two_pow_pos L)
            _ = 2 ^ (2 * L) := by rw [← pow_add, show L + L = 2 * L by ring]
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le.2 hlt).trans (Nat.le_succ _)
      have hA_sz : (encNat st.remA).length ≤ (encNat a).length := by
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size hA
      have hb : (encBool st.done).length ≤ 1 := by cases st.done <;> decide
      change (encRankMaskState st).length ≤
        32 * (encCombinationQuery ((L, m), a)).length + 32
      enc_len [encRankMaskState_apply, encRankMaskStateFields]
  exact (encRankMaskState_acc_polyTime hit).of_enc_eq fun ⟨⟨L, m⟩, a⟩ =>
    congrArg encNat (by simpa only [Nat.zero_add] using (rankMaskStep_iter_eq L m a 0).symm)

end Cslib.BitString
