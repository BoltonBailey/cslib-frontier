/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.OrderRecovery
public import CslibFrontier.Algorithms.Quantum.PhaseDecoderBits
public import Mathlib.Algebra.IsPrimePow
public import CslibFrontier.Foundations.Data.BitString.Counter
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd

/-!
# Selecting a factor in Shor's algorithm

Shor's circuit (`Cslib.Quantum.exists_uniformCircuitFamily_factor`) runs `k` blocks of order
finding with a random base and then selects a factor of `N` classically. A block `j` gives two
candidates: `gcd (x_j, N)` for its base `x_j`, and `orderFactor N x_j φ_j` for its phase estimate
`φ_j`. A prime power `p ^ e` with `e ≥ 2` needs no quantum step. Its factor `p` is the integer
root `⌊N ^ (1 / e)⌋` for some `e ≤ log₂ N`. The selection `Cslib.Quantum.selectFactor` takes the
first divisor of `N` other than `1` and `N` among the roots and the candidates, and `0` when
there is none.

## Main definitions

* `Cslib.Quantum.selectFactor`: the first divisor of `N` other than `1` and `N` among the integer
  roots of `N` and given candidates.
* `Cslib.Quantum.shorOutput`: the `n` bits of the factor selected from the measured bits.

## Main results

* `Cslib.Quantum.selectFactor_mem`: the selection is a factor when `N` is a prime power that is
  not prime or some candidate is a factor.
* `Cslib.Quantum.lsbValue_shorOutput_mem`: the output is a factor when `N` is a prime power that
  is not prime or some block gives one.
* `Cslib.Quantum.selectFactor_polyTime`, `Cslib.Quantum.shorOutput_polyTime`: the selection is
  computed in polynomial time.
-/

public section

namespace Cslib.Quantum

open Cslib.BitString

/-- The candidates for a factor of `N`: the integer roots `Nat.nthRoot b N` for `b ≤ log₂ N`,
then `cands`. -/
private def factorCands (N : ℕ) (cands : List ℕ) : List ℕ :=
  (List.range (Nat.log 2 N + 1)).map (Nat.nthRoot · N) ++ cands

/-- The first divisor of `N` other than `1` and `N` among the integer roots `Nat.nthRoot b N`
for `b ≤ log₂ N` and then `cands`, or `0` when there is none. -/
def selectFactor (N : ℕ) (cands : List ℕ) : ℕ :=
  ((factorCands N cands).find? fun d => decide (1 < d ∧ d < N ∧ N % d = 0)).getD 0

/-- **The selected factor is proper** when `N` is a prime power but not a prime, so that one of
its roots is a proper divisor, or when one of the candidates is. -/
theorem selectFactor_mem {N : ℕ} {cands : List ℕ}
    (h : IsPrimePow N ∧ ¬ N.Prime ∨ ∃ d ∈ cands, d ∈ N.properDivisors.erase 1) :
    selectFactor N cands ∈ N.properDivisors.erase 1 := by
  have hmem (d : ℕ) : d ∈ N.properDivisors.erase 1 ↔ 1 < d ∧ d < N ∧ d ∣ N := by
    simp only [Finset.mem_erase, Nat.mem_properDivisors]
    constructor
    · rintro ⟨h1, hd, hlt⟩
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hd
        omega
      · exact ⟨by omega, hlt, hd⟩
    · rintro ⟨h1, hlt, hd⟩
      exact ⟨by omega, hd, hlt⟩
  obtain ⟨d, hd, hp⟩ : ∃ d ∈ factorCands N cands, 1 < d ∧ d < N ∧ d ∣ N := by
    rcases h with ⟨hpp, hnp⟩ | ⟨d, hd, hdN⟩
    · obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      have he2 : 2 ≤ e := by
        by_contra he2
        exact hnp (by rwa [show e = 1 by omega, pow_one])
      refine ⟨p, List.mem_append_left _ (List.mem_map.mpr ⟨e, List.mem_range.mpr ?_,
        Nat.nthRoot_pow (by omega) p⟩), hp.one_lt, ?_, dvd_pow_self p (by omega)⟩
      · exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two (Nat.pow_le_pow_left hp.two_le e))
      · simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < e by omega)
    · exact ⟨d, List.mem_append_right _ hd, (hmem d).mp hdN⟩
  obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome (p := fun d => decide (1 < d ∧ d < N ∧ N % d = 0)).mpr
      ⟨d, hd, decide_eq_true ⟨hp.1, hp.2.1, Nat.mod_eq_zero_of_dvd hp.2.2⟩⟩)
  rw [selectFactor, hd', Option.getD_some, hmem]
  have := of_decide_eq_true
    (List.find?_some (p := fun d => decide (1 < d ∧ d < N ∧ N % d = 0)) hd')
  exact ⟨this.1, this.2.1, Nat.dvd_of_mod_eq_zero this.2.2⟩

open Turing.MultiTapeTM in
private theorem selectFactor_polyTime_pair :
    ComputableInPolyTime (fun p : ℕ × List ℕ => selectFactor p.1 p.2)
      (encProd encNat (encList encNat)) encNat := by
  have hroots : ComputableInPolyTime
      (fun p : ℕ × List ℕ => (List.range (Nat.log 2 p.1 + 1)).map fun b => Nat.nthRoot b p.1)
      (encProd encNat (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.mapWith (f := fun q : ℕ × ℕ => Nat.nthRoot q.2 q.1)
      (ComputableInPolyTime.binary_nthRoot' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_succ.comp
        (ComputableInPolyTime.binary_log_two.comp (ComputableInPolyTime.fst _ _))))
  have htest : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ => decide (1 < q.2 ∧ q.2 < q.1.1 ∧ q.1.1 % q.2 = 0))
      (encProd (encProd encNat (encList encNat)) encNat) encBool := by
    have hd : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.2)
        (encProd (encProd encNat (encList encNat)) encNat) encNat := ComputableInPolyTime.snd _ _
    have hN : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q.1.1)
        (encProd (encProd encNat (encList encNat)) encNat) encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    refine (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.const 1) hd) (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' hd hN) (ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_mod' hN hd) (ComputableInPolyTime.const 0)))).of_enc_eq
      fun q => congrArg encBool ?_
    simp only [Nat.le_zero, Bool.decide_and]
  exact (ComputableInPolyTime.findWithInput (ComputableInPolyTime.listAppend' hroots
    (ComputableInPolyTime.snd _ _)) htest).optionGetDWithInput (ComputableInPolyTime.const 0)

open Turing.MultiTapeTM in
/-- **Selecting a factor is polynomial-time**, from `N` and the candidates in binary. -/
@[fun_prop]
theorem selectFactor_polyTime {α : Type} {input : α ↪ List Bool} {N : α → ℕ}
    {cands : α → List ℕ} (hN : ComputableInPolyTime N input encNat)
    (hc : ComputableInPolyTime cands input (encList encNat)) :
    ComputableInPolyTime (fun a => selectFactor (N a) (cands a)) input encNat :=
  selectFactor_polyTime_pair.comp (hN.prod hc)

/-- The base `x_j` read from block `j`: the `n` bits from `n + j (W + n) + W` on. -/
private def blockBase (n W j : ℕ) (bits : List Bool) : ℕ :=
  lsbValue ((bits.drop (n + j * (W + n) + W)).take n)

/-- The phase estimate read from block `j`: the `2 m K` bits from `n + j (W + n)` on. -/
private def blockPhase (n m K W j : ℕ) (bits : List Bool) : ℚ :=
  phaseDecodeBits m K ((bits.drop (n + j * (W + n))).take (m * 2 * K))

/-- The factor candidates from `k` blocks of `W + n` bits after the first `n`: `gcd (x_j, N)` and
`orderFactor N x_j φ_j` for the base `x_j` and the phase estimate `φ_j` of block `j`. -/
private def blockCands (n m K W k N : ℕ) (bits : List Bool) : List ℕ :=
  (List.range k).map (fun j => Nat.gcd (blockBase n W j bits) N) ++
    (List.range k).map fun j => orderFactor N (blockBase n W j bits) (blockPhase n m K W j bits)

/-- **The output of Shor's circuit**: from the number `N` on the first `n` bits and the factor
candidates of `k` blocks, the `n` bits of the selected factor. -/
def shorOutput (n m K W k : ℕ) (bits : List Bool) : List Bool :=
  lowBits n (selectFactor (lsbValue (bits.take n))
    (blockCands n m K W k (lsbValue (bits.take n)) bits))

@[simp] theorem length_shorOutput (n m K W k : ℕ) (bits : List Bool) :
    (shorOutput n m K W k bits).length = n :=
  length_lowBits _ _

/-- **The output is a factor** of the number `N` on the first `n` bits when `N` is a prime power
that is not prime, or when some block `j < k` gives one: `gcd (x_j, N)` or
`orderFactor N x_j φ_j`, for the base `x_j` on the `n` bits from `n + j (W + n) + W` on and the
phase estimate `φ_j` from the `2 m K` bits from `n + j (W + n)` on. -/
theorem lsbValue_shorOutput_mem {n m K W k : ℕ} {bits : List Bool}
    (h : IsPrimePow (lsbValue (bits.take n)) ∧ ¬ (lsbValue (bits.take n)).Prime ∨ ∃ j < k,
      Nat.gcd (lsbValue ((bits.drop (n + j * (W + n) + W)).take n)) (lsbValue (bits.take n)) ∈
        (lsbValue (bits.take n)).properDivisors.erase 1 ∨
      orderFactor (lsbValue (bits.take n)) (lsbValue ((bits.drop (n + j * (W + n) + W)).take n))
          (phaseDecodeBits m K ((bits.drop (n + j * (W + n))).take (m * 2 * K))) ∈
        (lsbValue (bits.take n)).properDivisors.erase 1) :
    lsbValue (shorOutput n m K W k bits) ∈ (lsbValue (bits.take n)).properDivisors.erase 1 := by
  set N := lsbValue (bits.take n)
  have hsel := selectFactor_mem (cands := blockCands n m K W k N bits) (N := N) (by
    refine h.imp id fun ⟨j, hj, hj'⟩ => ?_
    rcases hj' with hg | ho
    · exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), hg⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), ho⟩)
  have hN : N < 2 ^ n := (lsbValue_lt _).trans_le
    (Nat.pow_le_pow_right two_pos (List.length_take_le _ _))
  have hlt : selectFactor N (blockCands n m K W k N bits) < 2 ^ n :=
    (Nat.mem_properDivisors.mp (Finset.mem_of_mem_erase hsel)).2.trans hN
  rwa [shorOutput, lsbValue_lowBits hlt]

open Turing.MultiTapeTM in
/-- **The selection is polynomial-time**, from the unary parameters and the measured bits. -/
theorem shorOutput_polyTime {α : Type} {enc : α ↪ List Bool} {n m K W k : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary) (hW : ComputableInPolyTime W enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun p : α × List Bool => shorOutput (n p.1) (m p.1) (K p.1) (W p.1)
      (k p.1) p.2) (encProd enc encBits) encBits := by
  open ComputableInPolyTime in
  have hb := snd enc encBits
  have hn' := hn.comp (fst enc encBits)
  have hN := bitsLsbValue (bitsTakeWithInput hb hn')
  -- the inputs of a block: the whole input and the block number `j` in unary
  have hq := fst (encProd enc encBits) encUnary
  have hj := snd (encProd enc encBits) encUnary
  have hnq := hn'.comp hq
  have hWq := (hW.comp (fst enc encBits)).comp hq
  have hmq := (hm.comp (fst enc encBits)).comp hq
  have hKq := (hK.comp (fst enc encBits)).comp hq
  have hstart := unary_add' hnq (unary_mul' hj (unary_add' hWq hnq))
  have hx := bitsLsbValue (bitsTakeWithInput (bitsDropWithInput (hb.comp hq)
    (unary_add' hstart hWq)) hnq)
  have hφ := phaseDecodeBits_polyTime.comp ((hmq.prod hKq).prod (bitsTakeWithInput
    (bitsDropWithInput (hb.comp hq) hstart) (unary_mul' (unary_mul' hmq (const 2)) hKq)))
  have hrange := range.comp (hk.comp (fst enc encBits))
  exact bitsLow hn' (selectFactor_polyTime hN (listAppend'
    (mapWith (binary_gcd' hx (hN.comp hq)) id' hrange)
    (mapWith (orderFactor_polyTime.comp (((hN.comp hq).prod hx).prod hφ)) id' hrange)))

end Cslib.Quantum
