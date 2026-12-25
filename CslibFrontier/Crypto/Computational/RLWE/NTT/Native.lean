/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.RLWE.NTT
public import CslibFrontier.Crypto.Computational.SIS.Native

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.Radix.Reversal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native Residue Arithmetic for Radix-2 Twisted Negacyclic NTT

Provides native `List ℕ` residue-list realizations of the radix-2 Cooley-Tukey NTT, twisted
negacyclic NTT, twisted inverse negacyclic NTT, and negacyclic NTT multiplication over
`Negacyclic (ZMod q) (2 ^ m)` ([CooleyTukey1965]; [LyubashevskyPeikertRegev2010]), matching the
arithmetic-query programs in `CslibFrontier.Crypto.Computational.RLWE.NTT` and certifying
polynomial-time computability in `Turing.MultiTapeTM.ComputableInPolyTime` ([AroraBarak09]).

## Scope

* The `ComputableInPolyTime` certificates below establish polynomial running time in
  `(2 ^ m, log q)` in the multi-tape Turing machine model, with transform length `2 ^ m` in unary
  (`encUnary`) and modulus `q`, root `ψ`, and polynomial coefficients in binary
  (`encNat` / `encList encNat`). They do not claim an `O(d log d)` Word-RAM (`RAMTIME`) bound;
  the `O(d log d)` ring-operation count lives in `CslibFrontier.Crypto.Computational.RLWE.NTT`.
* Because `negacyclicINTTResidues` and `negacyclicNTTMulResidues` compute modular inverses with
  `Turing.MultiTapeTM.BinaryGcd.modInv`, exact inversion and multiplication correctness hold over
  arbitrary (including composite) moduli `q` satisfying `(ψ : ZMod q) ^ (2 ^ m) = -1` and
  `Nat.Coprime (2 ^ m) q`, and specialize to `negacyclicCRTEquiv` when `q` is prime.
* This is original supporting representation arithmetic; it introduces no hardness assumption or
  security claim.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.radix2NTTResidues`: iterative radix-2 Cooley-Tukey butterfly transform on
  `List ℕ` modulo `q` with bit-reversed input permutation (`Cslib.Radix.bitRev`).
* `Cslib.Crypto.RLWE.negacyclicNTTResidues`: twisted radix-2 forward negacyclic NTT on `List ℕ`.
* `Cslib.Crypto.RLWE.negacyclicINTTResidues`: twisted radix-2 inverse negacyclic NTT on `List ℕ`
  using `Turing.MultiTapeTM.BinaryGcd.modInv`.
* `Cslib.Crypto.RLWE.negacyclicNTTMulResidues`: negacyclic polynomial multiplication on `List ℕ`
  via forward NTT, pointwise modular product, and inverse NTT.

All four transforms return lists of length `2 ^ m`.

## Main results

* `Cslib.Crypto.RLWE.radix2NTTResidues_polyResidues`,
  `Cslib.Crypto.RLWE.negacyclicNTTResidues_eval_negacyclicNTT`,
  `Cslib.Crypto.RLWE.negacyclicINTTResidues_eval_negacyclicINTT`,
  `Cslib.Crypto.RLWE.negacyclicNTTMulResidues_eval_negacyclicNTTMul`: exact agreement with the
  query-model programs `Cslib.Query.fft`, `negacyclicNTT`, `negacyclicINTT`, and
  `negacyclicNTTMul` under `ArithQuery.honest`.
* `Cslib.Crypto.RLWE.negacyclicNTTResidues_padResidues`,
  `Cslib.Crypto.RLWE.negacyclicNTTResidues_polyResidues`,
  `Cslib.Crypto.RLWE.negacyclicNTTResidues_crtEquiv`,
  `Cslib.Crypto.RLWE.negacyclicINTTResidues_eq_negacyclicInvEval`,
  `Cslib.Crypto.RLWE.negacyclicINTTResidues_crtEquiv_symm`,
  `Cslib.Crypto.RLWE.negacyclicINTTResidues_negacyclicNTTResidues`,
  `Cslib.Crypto.RLWE.negacyclicNTTResidues_negacyclicINTTResidues`,
  `Cslib.Crypto.RLWE.negacyclicNTTMulResidues_polyResidues`,
  `Cslib.Crypto.RLWE.negacyclicNTTMulResidues_eq_negacyclicMulResidues`: input normalization,
  semantic equivalence with `negacyclicEval`, `negacyclicInvEval`, and `negacyclicCRTEquiv`,
  two-sided inversion, exact multiplication in `Negacyclic (ZMod q) (2 ^ m)`, and agreement with
  `Cslib.negacyclicMulResidues`.
* `Cslib.Crypto.RLWE.computableInPolyTime_radix2NTTResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_negacyclicNTTResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_negacyclicINTTResidues`,
  `Cslib.Crypto.RLWE.computableInPolyTime_negacyclicNTTMulResidues`: polynomial-time Turing
  machine certificates.

## References

Background references only.

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09].
* [J. W. Cooley and J. W. Tukey, *An Algorithm for the Machine Calculation of Complex Fourier
  Series*][CooleyTukey1965].
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010].
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Query Cslib.Query.ArithQuery Turing.MultiTapeTM

attribute [local fun_prop] Turing.MultiTapeTM.computableInPolyTime_powMod

/-! ### 1. Native Radix-2 NTT, INTT, and Negacyclic Multiplication Definitions -/

private def butterflyStep (par : ℕ × ℕ) (st : (ℕ × ℕ) × List ℕ) : (ℕ × ℕ) × List ℕ :=
  let q := par.1
  let ζ := par.2
  let half := st.1.1
  let strideHalf := st.1.2 / 2
  ((2 * half, strideHalf), (List.range st.2.length).map fun k =>
    if q = 0 then 0
    else
      let pos := k % (2 * half)
      if pos < half then
        (st.2.getD k 0 + powMod q ζ (pos * strideHalf) * st.2.getD (k + half) 0) % q
      else
        let j := pos - half
        (st.2.getD (k - half) 0 % q +
          (q - powMod q ζ (j * strideHalf) * st.2.getD k 0 % q)) % q)

private def radix2Init (m q : ℕ) (a : List ℕ) : (ℕ × ℕ) × List ℕ :=
  ((1, 2 ^ m), (List.range (2 ^ m)).map fun k =>
    if q = 0 then 0 else a.getD (Cslib.Radix.bitRev m k) 0 % q)

/-- Iterative radix-2 Cooley-Tukey butterfly transform of length `2 ^ m` modulo `q` with root `ζ`.
Permutes the first `2 ^ m` entries of `a` by `Cslib.Radix.bitRev m`, then runs `m` butterfly stages
matching `Cslib.Query.fft m (fun j => (ζ : ZMod q) ^ j)`. Returns `2 ^ m` zeros when `q = 0`. -/
def radix2NTTResidues (m q ζ : ℕ) (a : List ℕ) : List ℕ :=
  ((butterflyStep (q, ζ))^[m] (radix2Init m q a)).2

/-- Native residue-list forward twisted negacyclic NTT of length `2 ^ m` modulo `q` with root `ψ`:
twists coefficient `i` by `ψ ^ i mod q` and runs `radix2NTTResidues m q (ψ * ψ % q)`. -/
def negacyclicNTTResidues (m q ψ : ℕ) (a : List ℕ) : List ℕ :=
  let twisted := (List.range (2 ^ m)).map fun i => a.getD i 0 * powMod q ψ i % q
  radix2NTTResidues m q (ψ * ψ % q) twisted

/-- Native residue-list inverse twisted negacyclic NTT of length `2 ^ m` modulo `q` with root `ψ`:
runs `radix2NTTResidues m q (ψ * ψ % q)`, scales the negated-index output by
`BinaryGcd.modInv (2 ^ m) q`, and untwists index `i` by `BinaryGcd.modInv ψ q ^ i`. -/
def negacyclicINTTResidues (m q ψ : ℕ) (y : List ℕ) : List ℕ :=
  let n := 2 ^ m
  let ψInv := BinaryGcd.modInv ψ q
  let nInv := BinaryGcd.modInv n q
  let z := radix2NTTResidues m q (ψ * ψ % q) y
  (List.range n).map fun i =>
    let negI := if i = 0 then 0 else n - i
    (nInv * z.getD negI 0 % q) * powMod q ψInv i % q

/-- Native residue-list negacyclic multiplication of length `2 ^ m` modulo `q` via twisted radix-2
NTT: transforms both inputs, multiplies pointwise modulo `q`, and applies
`negacyclicINTTResidues`. -/
def negacyclicNTTMulResidues (m q ψ : ℕ) (a b : List ℕ) : List ℕ :=
  let aHat := negacyclicNTTResidues m q ψ a
  let bHat := negacyclicNTTResidues m q ψ b
  let cHat := (aHat.zip bHat).map fun p => p.1 * p.2 % q
  negacyclicINTTResidues m q ψ cHat

/-! ### 2. Loop Invariants and Exact Equivalence with Query-Model NTT -/

private theorem iterate_butterflyStep_meta (m q ζ : ℕ) (a : List ℕ) :
    ∀ s ≤ m,
      let st := (butterflyStep (q, ζ))^[s] (radix2Init m q a)
      st.1.1 = 2 ^ s ∧ st.1.2 = 2 ^ (m - s) ∧ st.2.length = 2 ^ m ∧ ∀ y ∈ st.2, y ≤ q := by
  intro s hs
  induction s with
  | zero =>
    refine ⟨rfl, by simp [radix2Init], by simp [radix2Init], fun y hy => ?_⟩
    simp only [Function.iterate_zero, id_eq, radix2Init, List.mem_map, List.mem_range] at hy
    obtain ⟨_, _, rfl⟩ := hy
    split_ifs with hq
    · exact Nat.zero_le q
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le
  | succ s ih =>
    obtain ⟨hh, hst, hlen, _⟩ := ih (Nat.le_of_succ_le hs)
    rw [Function.iterate_succ_apply']
    have hdiv : 2 ^ (m - s) / 2 = 2 ^ (m - (s + 1)) := by
      have hm : m - s = (m - (s + 1)) + 1 := by omega
      rw [hm, pow_succ', Nat.mul_div_right _ two_pos]
    refine ⟨by simp [butterflyStep, hh, pow_succ'], by simp [butterflyStep, hst, hdiv],
      by simp [butterflyStep, hlen], fun y hy => ?_⟩
    simp only [butterflyStep, List.mem_map, List.mem_range] at hy
    obtain ⟨_, _, rfl⟩ := hy
    split_ifs with hq
    · exact Nat.zero_le q
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le
    · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le

/-- `radix2NTTResidues m q ζ a` always produces a list of length `2 ^ m`. -/
@[simp] theorem length_radix2NTTResidues (m q ζ : ℕ) (a : List ℕ) :
    (radix2NTTResidues m q ζ a).length = 2 ^ m :=
  (iterate_butterflyStep_meta m q ζ a m le_rfl).2.2.1

/-- `negacyclicNTTResidues m q ψ a` always produces a list of length `2 ^ m`. -/
@[simp] theorem length_negacyclicNTTResidues (m q ψ : ℕ) (a : List ℕ) :
    (negacyclicNTTResidues m q ψ a).length = 2 ^ m :=
  length_radix2NTTResidues m q (ψ * ψ % q) _

/-- `negacyclicINTTResidues m q ψ y` always produces a list of length `2 ^ m`. -/
@[simp] theorem length_negacyclicINTTResidues (m q ψ : ℕ) (y : List ℕ) :
    (negacyclicINTTResidues m q ψ y).length = 2 ^ m := by
  simp [negacyclicINTTResidues]

/-- `negacyclicNTTMulResidues m q ψ a b` always produces a list of length `2 ^ m`. -/
@[simp] theorem length_negacyclicNTTMulResidues (m q ψ : ℕ) (a b : List ℕ) :
    (negacyclicNTTMulResidues m q ψ a b).length = 2 ^ m :=
  length_negacyclicINTTResidues m q ψ _

private def subVec {m q : ℕ} (v : Fin (2 ^ m) → ZMod q) (s b : ℕ)
    (hs : s ≤ m) (hb : b < 2 ^ (m - s)) : Fin (2 ^ s) → ZMod q :=
  fun i => v ⟨i.val * 2 ^ (m - s) + Cslib.Radix.bitRev (m - s) b, by
    have hr := Cslib.Radix.bitRev_lt (m - s) b
    have hmul : 2 ^ s * 2 ^ (m - s) = 2 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hs]
    have hi : i.val + 1 ≤ 2 ^ s := i.isLt
    nlinarith [Nat.two_pow_pos (m - s)]⟩

private theorem subVec_half {m q : ℕ} (v : Fin (2 ^ m) → ZMod q) {s b r : ℕ}
    (hs : s + 1 ≤ m) (hr : r < 2) (hb : 2 * b + r < 2 ^ (m - s)) :
    (fun i : Fin (2 ^ s) =>
      subVec v (s + 1) b hs (by
        have : 2 ^ (m - s) = 2 * 2 ^ (m - (s + 1)) := by
          rw [show m - s = (m - (s + 1)) + 1 by omega, pow_succ']
        omega) ⟨2 * i.val + r, by linarith [pow_succ' 2 s, i.isLt]⟩) =
      subVec v s (2 * b + r) (Nat.le_of_succ_le hs) hb := by
  funext i
  simp only [subVec]
  congr 1
  ext
  dsimp
  rw [show m - s = (m - (s + 1)) + 1 by omega, Cslib.Radix.bitRev_succ,
    show (2 * b + r) % 2 = r by omega, show (2 * b + r) / 2 = b by omega, pow_succ']
  ring

private theorem iterate_butterflyStep_semantic {m q : ℕ} [NeZero q] (ζ : ℕ)
    (v : Fin (2 ^ m) → ZMod q) (s : ℕ) :
    ∀ (hs : s ≤ m) (b : ℕ) (hb : b < 2 ^ (m - s)) (j : Fin (2 ^ s)),
      ((butterflyStep (q, ζ))^[s] (radix2Init m q (polyResidues v))).2.getD
        (b * 2 ^ s + j.val) 0 =
        ((Cslib.Query.fft s (fun t => (ζ : ZMod q) ^ (2 ^ (m - s) * t))
          (subVec v s b hs hb)).eval honest j).val := by
  induction s with
  | zero =>
    intro hs b hb j
    simp [radix2Init, polyResidues, NeZero.ne q, show b < 2 ^ m by simpa using hb,
      Cslib.Radix.bitRev_lt, Nat.mod_eq_of_lt (ZMod.val_lt _), subVec, Cslib.Query.fft]
  | succ s ih =>
    intro hs b hb j
    set r := m - (s + 1)
    have hms_pow : 2 ^ (m - s) = 2 * 2 ^ r := by rw [show m - s = r + 1 by omega, pow_succ']
    have hmeta := iterate_butterflyStep_meta m q ζ (polyResidues v) s (Nat.le_of_succ_le hs)
    have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    have hklt : b * 2 ^ (s + 1) + j.val < 2 ^ m := by
      nlinarith [j.isLt, Nat.two_pow_pos (s + 1),
        show 2 ^ r * 2 ^ (s + 1) = 2 ^ m by rw [← pow_add, show r + (s + 1) = m by omega]]
    have hmod : (b * 2 ^ (s + 1) + j.val) % (2 * 2 ^ s) = j.val := by
      rw [← hpow2, Nat.mul_comm b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hb0 : 2 * b < 2 ^ (m - s) := by omega
    have hb1 : 2 * b + 1 < 2 ^ (m - s) := by omega
    have heven : (fun i : Fin (2 ^ s) => subVec v (s + 1) b hs hb
        ⟨2 * i.val, by linarith [pow_succ' 2 s, i.isLt]⟩) =
        subVec v s (2 * b) (Nat.le_of_succ_le hs) hb0 := by
      simpa only [Nat.add_zero] using subVec_half v hs (r := 0) two_pos hb0
    have htw : (fun t => (ζ : ZMod q) ^ (2 ^ r * (2 * t))) =
        fun t => (ζ : ZMod q) ^ (2 ^ (m - s) * t) := funext fun t => by
      rw [hms_pow, ← mul_assoc, mul_comm (2 ^ r) 2]
    have h2b : b * 2 ^ (s + 1) = 2 * b * 2 ^ s ∧ (2 * b + 1) * 2 ^ s = 2 * b * 2 ^ s + 2 ^ s :=
      ⟨by rw [hpow2, ← mul_assoc, mul_comm b 2], by ring⟩
    rw [Function.iterate_succ_apply', butterflyStep]
    simp only [hmeta.1, hmeta.2.1, hmeta.2.2.1,
      show 2 ^ (m - s) / 2 = 2 ^ r by rw [hms_pow, Nat.mul_div_right _ two_pos], NeZero.ne q,
      ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hklt,
      Option.map_some, Option.getD_some, hmod, Cslib.Query.fft, FreeM.eval_bind, FreeM.eval_pure,
      FreeM.eval_mOfFn, List.Vector.get_ofFn, FFT.eval_butterfly, heven,
      subVec_half v hs (r := 1) one_lt_two hb1, htw]
    split_ifs with hj
    · rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
        show b * 2 ^ (s + 1) + j.val + 2 ^ s = (2 * b + 1) * 2 ^ s + j.val by omega,
        show b * 2 ^ (s + 1) + j.val = (2 * b) * 2 ^ s + j.val by omega,
        ih (Nat.le_of_succ_le hs) (2 * b) hb0 ⟨j.val, hj⟩,
        ih (Nat.le_of_succ_le hs) (2 * b + 1) hb1 ⟨j.val, hj⟩,
        ← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q))]
      simp [natCast_powMod (NeZero.ne q), mul_comm]
    · have hj' : j.val - 2 ^ s < 2 ^ s :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) (by linarith [j.isLt])
      rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
        show b * 2 ^ (s + 1) + j.val - 2 ^ s = (2 * b) * 2 ^ s + (j.val - 2 ^ s) by omega,
        show b * 2 ^ (s + 1) + j.val = (2 * b + 1) * 2 ^ s + (j.val - 2 ^ s) by omega,
        ih (Nat.le_of_succ_le hs) (2 * b) hb0 ⟨j.val - 2 ^ s, hj'⟩,
        ih (Nat.le_of_succ_le hs) (2 * b + 1) hb1 ⟨j.val - 2 ^ s, hj'⟩,
        ← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q))]
      simp [Nat.cast_sub (Nat.mod_lt _ (NeZero.pos q)).le, ← sub_eq_add_neg,
        natCast_powMod (NeZero.ne q), mul_comm (j.val - 2 ^ s)]

/-- Unconditional equivalence between `radix2NTTResidues` and the arithmetic-query program
`Cslib.Query.fft m (fun j => (ζ : ZMod q) ^ j)` over `ZMod q`. -/
theorem radix2NTTResidues_polyResidues {m q : ℕ} [NeZero q] (ζ : ℕ)
    (v : Fin (2 ^ m) → ZMod q) :
    radix2NTTResidues m q ζ (polyResidues v) =
      polyResidues ((Cslib.Query.fft m (fun j => (ζ : ZMod q) ^ j) v).eval honest) := by
  apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  have hsem := iterate_butterflyStep_semantic ζ v m le_rfl 0 (by simp) ⟨i, by simpa using hi⟩
  rw [show subVec v m 0 le_rfl (by simp) = v from funext fun j => by simp [subVec],
    show (fun t => (ζ : ZMod q) ^ (2 ^ (m - m) * t)) = fun t => (ζ : ZMod q) ^ t from
      funext fun t => by simp, zero_mul, zero_add] at hsem
  dsimp only at hsem
  unfold radix2NTTResidues at hi ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hsem
  simpa only [polyResidues, List.getElem_ofFn] using hsem

private theorem natCast_sq_mod_pow (q ψ : ℕ) :
    (fun j => (((ψ * ψ % q : ℕ) : ZMod q) ^ j)) = fun j => (ψ : ZMod q) ^ (2 * j) := by
  funext j
  rw [ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]

/-- `negacyclicNTTResidues` depends only on the first `2 ^ m` entries of `a` modulo `q`. -/
theorem negacyclicNTTResidues_padResidues (m q ψ : ℕ) (a : List ℕ) :
    negacyclicNTTResidues m q ψ a = negacyclicNTTResidues m q ψ (padResidues (2 ^ m) q a) := by
  dsimp only [negacyclicNTTResidues]
  congr 1
  apply List.ext_getElem (by simp) fun i hi _ => ?_
  have him : i < 2 ^ m := by simpa using hi
  simp only [List.getElem_map, List.getElem_range, padResidues, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range him, Option.map_some, Option.getD_some]
  exact (Nat.mod_mul_mod _ _ _).symm

/-- Unconditional equivalence between `negacyclicNTTResidues` and `negacyclicNTT` under
`ArithQuery.honest`. -/
theorem negacyclicNTTResidues_eval_negacyclicNTT {m q : ℕ} [NeZero q] (ψ : ℕ)
    (a : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicNTTResidues m q ψ (polyResidues a.coeffs) =
      polyResidues ((negacyclicNTT m (fun j => (ψ : ZMod q) ^ j) a).eval honest) := by
  have htw : ((List.range (2 ^ m)).map fun i =>
        (polyResidues a.coeffs).getD i 0 * powMod q ψ i % q) =
      polyResidues (fun i : Fin (2 ^ m) => a.coeffs i * (ψ : ZMod q) ^ i.val) := by
    apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    have him : i < 2 ^ m := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, him, ↓reduceDIte, Option.getD_some]
    rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_mul,
      ZMod.natCast_zmod_val, natCast_powMod (NeZero.ne q)]
  rw [negacyclicNTTResidues, htw, radix2NTTResidues_polyResidues, natCast_sq_mod_pow]
  congr 1
  simp only [negacyclicNTT, FreeM.eval_bind, FreeM.eval_mOfFn]
  congr 2
  funext i
  simp [List.Vector.get_ofFn, doMul, FreeM.eval_lift, honest]

private theorem neZero_of_natCast_pow_eq_neg_one {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) : NeZero q := by
  refine ⟨fun hq => ?_⟩
  subst hq
  change ((ψ : ℤ) ^ (2 ^ m)) = -1 at hζ
  have hnonneg : (0 : ℤ) ≤ (ψ : ℤ) ^ (2 ^ m) := by positivity
  omega

private theorem coprime_of_natCast_pow_eq_neg_one {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) : Nat.Coprime ψ q := by
  have : NeZero q := neZero_of_natCast_pow_eq_neg_one hζ
  rw [← ZMod.isUnit_iff_coprime, isUnit_iff_exists_inv]
  refine ⟨-((ψ : ZMod q) ^ (2 ^ m - 1)), ?_⟩
  rw [mul_neg, ← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow, hζ, neg_neg]

private theorem modInv_mul_self_eq_one {q a : ℕ} [NeZero q] (hcop : Nat.Coprime a q) :
    (BinaryGcd.modInv a q : ZMod q) * (a : ZMod q) = 1 := by
  rw [mul_comm, BinaryGcd.natCast_modInv_eq_inv (NeZero.pos q) hcop,
    ZMod.coe_mul_inv_eq_one a hcop]

/-- When `(ψ : ZMod q) ^ (2 ^ m) = -1`, `negacyclicNTTResidues` computes `negacyclicEval` on
`polyResidues a.coeffs`. -/
theorem negacyclicNTTResidues_polyResidues {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) (a : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicNTTResidues m q ψ (polyResidues a.coeffs) =
      polyResidues (negacyclicEval (ψ : ZMod q) hζ a) := by
  have : NeZero q := neZero_of_natCast_pow_eq_neg_one hζ
  rw [negacyclicNTTResidues_eval_negacyclicNTT, eval_negacyclicNTT (fun _ _ => rfl) hζ]

/-- For prime `q` and a primitive `(2 * 2 ^ m)`-th root `(ψ : ZMod q)`, `negacyclicNTTResidues`
computes `negacyclicCRTEquiv`. -/
theorem negacyclicNTTResidues_crtEquiv {m q ψ : ℕ} [Fact q.Prime]
    (hprim : IsPrimitiveRoot (ψ : ZMod q) (2 * 2 ^ m)) (a : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicNTTResidues m q ψ (polyResidues a.coeffs) =
      polyResidues (negacyclicCRTEquiv (ψ : ZMod q) hprim a) := by
  have hζ : (ψ : ZMod q) ^ (2 ^ m) = -1 :=
    (show IsPrimitiveRoot (ψ : ZMod q) (2 ^ (m + 1)) by rwa [pow_succ']).pow_two_pow_eq_neg_one
  have heq : negacyclicCRTEquiv (ψ : ZMod q) hprim a = negacyclicEval (ψ : ZMod q) hζ a := by
    funext j
    simp [negacyclicCRTEquiv_apply]
  rw [heq]
  exact negacyclicNTTResidues_polyResidues hζ a

/-- Unconditional equivalence between `negacyclicINTTResidues` and `negacyclicINTT` under
`ArithQuery.honest`. -/
theorem negacyclicINTTResidues_eval_negacyclicINTT {m q : ℕ} (ψ : ℕ)
    (y : Fin (2 ^ m) → ZMod q) :
    negacyclicINTTResidues m q ψ (polyResidues y) =
      polyResidues ((negacyclicINTT m (fun j => (ψ : ZMod q) ^ j)
        (fun j => (BinaryGcd.modInv ψ q : ZMod q) ^ j)
        (BinaryGcd.modInv (2 ^ m) q : ZMod q) y).eval honest).coeffs := by
  rcases eq_or_ne q 0 with rfl | hq
  · have hn0 : BinaryGcd.modInv (2 ^ m) 0 = 0 :=
      Nat.eq_zero_of_le_zero (BinaryGcd.modInv_le (2 ^ m) 0)
    apply List.ext_getElem (by simp [negacyclicINTTResidues, polyResidues]) fun i _ _ => ?_
    simp [negacyclicINTTResidues, hn0, polyResidues, negacyclicINTT, ifft, FreeM.eval_bind,
      FreeM.eval_mOfFn, doMul, FreeM.eval_lift, honest]
  have : NeZero q := ⟨hq⟩
  rw [negacyclicINTTResidues, radix2NTTResidues_polyResidues, natCast_sq_mod_pow]
  apply List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  have him : i < 2 ^ m := by simpa using hi
  let fi : Fin (2 ^ m) := ⟨i, him⟩
  have hneg : (-fi).val = if i = 0 then 0 else 2 ^ m - i := by
    rw [Fin.val_neg]
    by_cases h0 : i = 0
    · simp [fi, h0]
    · simp [fi, h0]
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn, ← hneg,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, (-fi).isLt, ↓reduceDIte, Option.getD_some,
    negacyclicINTT, ifft, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn,
    Negacyclic.coeffs_ofCoeffs, List.Vector.get_ofFn, doMul, FreeM.eval_lift, honest]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q)), ZMod.natCast_mod, Nat.cast_mul,
    ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, natCast_powMod (NeZero.ne q)]

/-- When `(ψ : ZMod q) ^ (2 ^ m) = -1` and `Nat.Coprime (2 ^ m) q`, `negacyclicINTTResidues`
computes `negacyclicInvEval` on `polyResidues y` (for arbitrary, possibly composite `q`). -/
theorem negacyclicINTTResidues_eq_negacyclicInvEval {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) (hcopN : Nat.Coprime (2 ^ m) q)
    (y : Fin (2 ^ m) → ZMod q) :
    negacyclicINTTResidues m q ψ (polyResidues y) =
      polyResidues (negacyclicInvEval (ψ : ZMod q) y).coeffs := by
  have : NeZero q := neZero_of_natCast_pow_eq_neg_one hζ
  have hψInv : (BinaryGcd.modInv ψ q : ZMod q) = (ψ : ZMod q)⁻¹ :=
    BinaryGcd.natCast_modInv_eq_inv (NeZero.pos q) (coprime_of_natCast_pow_eq_neg_one hζ)
  have hnInv : (BinaryGcd.modInv (2 ^ m) q : ZMod q) = (2 ^ m : ZMod q)⁻¹ := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      BinaryGcd.natCast_modInv_eq_inv (NeZero.pos q) hcopN
  rw [negacyclicINTTResidues_eval_negacyclicINTT, hψInv, hnInv,
    eval_negacyclicINTT_eq_negacyclicInvEval (fun _ _ => rfl) (fun _ _ => rfl) hζ]

/-- For prime `q` and a primitive `(2 * 2 ^ m)`-th root `(ψ : ZMod q)`, `negacyclicINTTResidues`
computes `(negacyclicCRTEquiv (ψ : ZMod q) hprim).symm`. -/
theorem negacyclicINTTResidues_crtEquiv_symm {m q ψ : ℕ} [Fact q.Prime]
    (hprim : IsPrimitiveRoot (ψ : ZMod q) (2 * 2 ^ m)) (y : Fin (2 ^ m) → ZMod q) :
    negacyclicINTTResidues m q ψ (polyResidues y) =
      polyResidues ((negacyclicCRTEquiv (ψ : ZMod q) hprim).symm y).coeffs := by
  have hζ : (ψ : ZMod q) ^ (2 ^ m) = -1 :=
    (show IsPrimitiveRoot (ψ : ZMod q) (2 ^ (m + 1)) by rwa [pow_succ']).pow_two_pow_eq_neg_one
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hneg1 : (-1 : ZMod 2) = 1 := neg_eq_iff_add_eq_zero.mpr (by
      rw [one_add_one_eq_two]
      exact ZMod.natCast_self 2)
    exact hprim.pow_ne_one_of_pos_of_lt (pow_ne_zero m two_ne_zero)
      (by
        have := Nat.two_pow_pos m
        omega)
      (hζ.trans hneg1)
  have hcopN : Nat.Coprime (2 ^ m) q :=
    ((Nat.coprime_primes Nat.prime_two Fact.out).mpr hq2.symm).pow_left m
  simpa only [negacyclicCRTEquiv_symm_apply] using
    negacyclicINTTResidues_eq_negacyclicInvEval hζ hcopN y

/-- Left-inverse round-trip: `negacyclicINTTResidues` inverts `negacyclicNTTResidues` on
`polyResidues a.coeffs`. -/
theorem negacyclicINTTResidues_negacyclicNTTResidues {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) (hcopN : Nat.Coprime (2 ^ m) q)
    (a : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicINTTResidues m q ψ (negacyclicNTTResidues m q ψ (polyResidues a.coeffs)) =
      polyResidues a.coeffs := by
  have : NeZero q := neZero_of_natCast_pow_eq_neg_one hζ
  have hψInv := modInv_mul_self_eq_one (coprime_of_natCast_pow_eq_neg_one hζ)
  have hnInv : (BinaryGcd.modInv (2 ^ m) q : ZMod q) * (2 ^ m : ZMod q) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using modInv_mul_self_eq_one hcopN
  rw [negacyclicNTTResidues_polyResidues hζ, negacyclicINTTResidues_eval_negacyclicINTT,
    eval_negacyclicINTT_negacyclicNTT (fun _ _ => rfl) (fun _ _ => rfl) hζ hψInv hnInv]

/-- Right-inverse round-trip: `negacyclicNTTResidues` inverts `negacyclicINTTResidues` on
`polyResidues y`. -/
theorem negacyclicNTTResidues_negacyclicINTTResidues {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) (hcopN : Nat.Coprime (2 ^ m) q)
    (y : Fin (2 ^ m) → ZMod q) :
    negacyclicNTTResidues m q ψ (negacyclicINTTResidues m q ψ (polyResidues y)) =
      polyResidues y := by
  have : NeZero q := neZero_of_natCast_pow_eq_neg_one hζ
  have hψInv := modInv_mul_self_eq_one (coprime_of_natCast_pow_eq_neg_one hζ)
  have hnInv : (BinaryGcd.modInv (2 ^ m) q : ZMod q) * (2 ^ m : ZMod q) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using modInv_mul_self_eq_one hcopN
  rw [negacyclicINTTResidues_eval_negacyclicINTT, negacyclicNTTResidues_eval_negacyclicNTT,
    eval_negacyclicNTT_negacyclicINTT (fun _ _ => rfl) (fun _ _ => rfl) hζ hψInv hnInv]

private theorem eval_fft_congr {R : Type} [CommRing R] :
    ∀ {k : ℕ} {w₁ w₂ : ℕ → R} (_ : ∀ j, 2 * j < 2 ^ k → w₁ j = w₂ j) (v : Fin (2 ^ k) → R),
      (Cslib.Query.fft k w₁ v).eval honest = (Cslib.Query.fft k w₂ v).eval honest
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, hw, v => by
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hw' : ∀ j, 2 * j < 2 ^ k → _ := fun j hj => hw (2 * j) (by omega)
    funext i
    simp only [Cslib.Query.fft, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn,
      List.Vector.get_ofFn, eval_fft_congr hw']
    split_ifs with h
    · rw [hw i.val (by omega)]
    · have hi := i.isLt
      rw [hw (i.val - 2 ^ k) (by omega)]

/-- Unconditional equivalence between `negacyclicNTTMulResidues` and `negacyclicNTTMul` under
`ArithQuery.honest`. -/
theorem negacyclicNTTMulResidues_eval_negacyclicNTTMul {m q : ℕ} (ψ : ℕ)
    (a b : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicNTTMulResidues m q ψ (polyResidues a.coeffs) (polyResidues b.coeffs) =
      polyResidues ((negacyclicNTTMul m (ψ : ZMod q) (BinaryGcd.modInv ψ q : ZMod q)
        (BinaryGcd.modInv (2 ^ m) q : ZMod q) a b).eval honest).coeffs := by
  rcases eq_or_ne q 0 with rfl | hq
  · have hn0 : BinaryGcd.modInv (2 ^ m) 0 = 0 :=
      Nat.eq_zero_of_le_zero (BinaryGcd.modInv_le (2 ^ m) 0)
    apply List.ext_getElem
      (by simp [negacyclicNTTMulResidues, negacyclicINTTResidues, polyResidues]) fun i _ _ => ?_
    simp [negacyclicNTTMulResidues, negacyclicINTTResidues, hn0, polyResidues, negacyclicNTTMul,
      negacyclicINTT, ifft, FreeM.eval_bind, FreeM.eval_mOfFn, doMul, FreeM.eval_lift, honest]
  have : NeZero q := ⟨hq⟩
  have hpow (r : ZMod q) (j : ℕ) (hj : j < 2 ^ m) :
      ((FFT.powersFrom r (2 ^ m) 1).eval honest).getD j 1 = r ^ j := by
    have hlen := FFT.length_eval_powersFrom (fun {ι} => (honest : ArithQuery (ZMod q) ι → ι))
      r (2 ^ m) 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      FFT.getElem_eval_powersFrom, one_mul]
  have hntt (p : Negacyclic (ZMod q) (2 ^ m)) :
      (negacyclicNTT m (fun j => ((FFT.powersFrom (ψ : ZMod q) (2 ^ m) 1).eval honest).getD j 1)
        p).eval honest = (negacyclicNTT m (fun j => (ψ : ZMod q) ^ j) p).eval honest := by
    simp only [negacyclicNTT, FreeM.eval_bind, FreeM.eval_mOfFn]
    rw [eval_fft_congr (fun j hj => hpow _ (2 * j) hj)]
    congr 2
    funext i
    simp only [List.Vector.get_ofFn, doMul, FreeM.eval_lift, honest, hpow _ _ i.isLt]
  have hpoint (u v : Fin (2 ^ m) → ZMod q) :
      ((polyResidues u).zip (polyResidues v)).map (fun p => p.1 * p.2 % q) =
        polyResidues (fun j => u j * v j) :=
    List.ext_getElem (by simp [polyResidues]) fun i _ _ => by
      simp [polyResidues, ZMod.val_mul]
  dsimp only [negacyclicNTTMulResidues]
  rw [negacyclicNTTResidues_eval_negacyclicNTT, negacyclicNTTResidues_eval_negacyclicNTT, hpoint,
    negacyclicINTTResidues_eval_negacyclicINTT]
  congr 2
  simp only [negacyclicNTTMul, FreeM.eval_bind, hntt, FreeM.eval_mOfFn, negacyclicINTT, ifft,
    FreeM.eval_pure]
  ext i
  simp only [List.Vector.get_ofFn, doMul, FreeM.eval_lift, honest, hpow _ _ i.isLt]
  rw [eval_fft_congr (fun j hj => hpow _ (2 * j) hj),
    show (List.Vector.ofFn _).get = _ from funext (List.Vector.get_ofFn _)]

/-- When `(ψ : ZMod q) ^ (2 ^ m) = -1` and `Nat.Coprime (2 ^ m) q`, `negacyclicNTTMulResidues`
computes `polyResidues (a * b).coeffs` in `Negacyclic (ZMod q) (2 ^ m)`. -/
theorem negacyclicNTTMulResidues_polyResidues {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) (hcopN : Nat.Coprime (2 ^ m) q)
    (a b : Negacyclic (ZMod q) (2 ^ m)) :
    negacyclicNTTMulResidues m q ψ (polyResidues a.coeffs) (polyResidues b.coeffs) =
      polyResidues (a * b).coeffs := by
  have : NeZero q := neZero_of_natCast_pow_eq_neg_one hζ
  have hψInv := modInv_mul_self_eq_one (coprime_of_natCast_pow_eq_neg_one hζ)
  have hnInv : (BinaryGcd.modInv (2 ^ m) q : ZMod q) * (2 ^ m : ZMod q) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using modInv_mul_self_eq_one hcopN
  rw [negacyclicNTTMulResidues_eval_negacyclicNTTMul, eval_negacyclicNTTMul hζ hψInv hnInv]

/-- Exact agreement between radix-2 NTT multiplication `negacyclicNTTMulResidues` and the
schoolbook negacyclic residue multiplier `Cslib.negacyclicMulResidues` on arbitrary coefficient
lists `a b : List ℕ`. -/
theorem negacyclicNTTMulResidues_eq_negacyclicMulResidues {m q ψ : ℕ}
    (hζ : (ψ : ZMod q) ^ (2 ^ m) = -1) (hcopN : Nat.Coprime (2 ^ m) q) (a b : List ℕ) :
    negacyclicNTTMulResidues m q ψ a b = Cslib.negacyclicMulResidues (2 ^ m) q a b := by
  have : NeZero q := neZero_of_natCast_pow_eq_neg_one hζ
  let pa := decodePolyResidues (2 ^ m) q a
  let pb := decodePolyResidues (2 ^ m) q b
  have hof (l : List ℕ) : Polynomial.ofCoeffList ((l.take (2 ^ m)).map Int.ofNat) =
      Polynomial.ofCoeffList (List.ofFn fun j : Fin (2 ^ m) => (l.getD j.val 0 : ℤ)) := by
    ext k
    by_cases hk : k < 2 ^ m
    · simp only [Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_take_of_lt hk, List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]
      cases l[k]? <;> rfl
    · simp [Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, hk]
  have hlhs : negacyclicNTTMulResidues m q ψ a b = polyResidues (pa * pb).coeffs := by
    dsimp only [negacyclicNTTMulResidues]
    rw [negacyclicNTTResidues_padResidues (a := a), negacyclicNTTResidues_padResidues (a := b),
      padResidues_eq_polyResidues, padResidues_eq_polyResidues]
    exact negacyclicNTTMulResidues_polyResidues hζ hcopN pa pb
  rw [hlhs]
  refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  have him : i < 2 ^ m := by simpa [polyResidues] using hi
  have hcast := congrFun (map_negacyclicMul (Int.castRingHom (ZMod q))
    (fun j : Fin (2 ^ m) => (a.getD j.val 0 : ℤ)) (fun j => (b.getD j.val 0 : ℤ))) ⟨i, him⟩
  simp only [polyResidues, List.getElem_ofFn, Cslib.negacyclicMulResidues, List.getElem_map,
    List.getElem_range]
  rw [← Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← Polynomial.coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    hof a, hof b, ← negacyclicMul_eq_coeff_mul _ _ ⟨i, him⟩, ← ZMod.val_intCast,
    Int.toNat_natCast]
  simpa [pa, pb, decodePolyResidues, Negacyclic.coeffs_mul, Function.comp_def] using
    congrArg ZMod.val hcast.symm

/-! ### 3. Polynomial-Time Turing Machine Certificates -/

private def bitRevStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (2 * p.1 + p.2 % 2, p.2 / 2)

private theorem iterate_bitRevStep_spec :
    ∀ (k acc x : ℕ),
      (bitRevStep^[k] (acc, x)).1 = acc * 2 ^ k + Cslib.Radix.bitRev k x ∧
      (bitRevStep^[k] (acc, x)).2 ≤ x
  | 0, acc, x => by simp
  | k + 1, acc, x => by
    rw [Function.iterate_succ_apply, bitRevStep]
    obtain ⟨h1, h2⟩ := iterate_bitRevStep_spec k (2 * acc + x % 2) (x / 2)
    refine ⟨?_, h2.trans (Nat.div_le_self x 2)⟩
    rw [h1, Cslib.Radix.bitRev_succ, pow_succ']
    ring

private theorem computableInPolyTime_exp_of_two_pow {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} (hn : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary) :
    ComputableInPolyTime m enc encUnary := by
  have hclog : ComputableInPolyTime (fun x => Nat.clog 2 (2 ^ m x)) enc encUnary := by
    realize_ppt
  exact hclog.of_enc_eq fun x => congrArg encUnary (Nat.clog_pow 2 (m x) one_lt_two).symm

private theorem computableInPolyTime_bitRev {α : Type} {enc : α ↪ List Bool}
    {m k : α → ℕ}
    (hn : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => Cslib.Radix.bitRev (m x) (k x)) enc encUnary := by
  have hm := computableInPolyTime_exp_of_two_pow hn
  have hstep : ComputableInPolyTime bitRevStep (encProd encUnary encUnary)
      (encProd encUnary encUnary) := by
    realize_ppt [bitRevStep]
  have hbound : PolyBounded (fun x => (enc x).length) (fun x => 2 * (2 ^ m x) + 1 + k x) := by
    growth_poly
  have hiter := ComputableInPolyTime.iterate hm (ComputableInPolyTime.const 0 |>.prod hk) hstep
    hbound fun x i hi => by
      obtain ⟨h1, h2⟩ := iterate_bitRevStep_spec i 0 (k x)
      have hlt : Cslib.Radix.bitRev i (k x) ≤ 2 ^ m x :=
        (Cslib.Radix.bitRev_lt i (k x)).le.trans (Nat.pow_le_pow_right two_pos hi)
      enc_len [h1, zero_mul, zero_add]
  exact hiter.fst'.of_enc_eq fun x => congrArg encUnary (by
    simpa only [zero_mul, zero_add] using (iterate_bitRevStep_spec (m x) 0 (k x)).1.symm)

private theorem computableInPolyTime_butterflyStep :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) × List ℕ => butterflyStep p.1 p.2)
      (encProd (encProd encNat encNat) (encProd (encProd encUnary encUnary) (encList encNat)))
      (encProd (encProd encUnary encUnary) (encList encNat)) := by
  realize_ppt [butterflyStep]

/-- `radix2NTTResidues` is computable in polynomial time with unary transform length `2 ^ m`
and binary modulus, root, and coefficient list. -/
@[fun_prop]
theorem computableInPolyTime_radix2NTTResidues {α : Type} {enc : α ↪ List Bool}
    {m q ζ : α → ℕ} {a : α → List ℕ}
    (hn : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => radix2NTTResidues (m x) (q x) (ζ x) (a x))
      enc (encList encNat) := by
  have hm := computableInPolyTime_exp_of_two_pow hn
  have hbitRev : ComputableInPolyTime (fun p : α × ℕ => Cslib.Radix.bitRev (m p.1) p.2)
      (encProd enc encUnary) encUnary :=
    computableInPolyTime_bitRev (hn.comp (ComputableInPolyTime.fst enc encUnary))
      (ComputableInPolyTime.snd enc encUnary)
  have hinit : ComputableInPolyTime (fun x => radix2Init (m x) (q x) (a x))
      enc (encProd (encProd encUnary encUnary) (encList encNat)) := by
    have _ := hbitRev
    realize_ppt [radix2Init]
  have hbound : PolyBounded (fun x => (enc x).length)
      (fun x => 2 * (2 * (2 ^ m x) + 1 + 2 ^ m x) + 1 +
        2 ^ m x * (2 * (encNat (q x)).length + 1)) := by
    growth_poly
  have hiter := ComputableInPolyTime.iterateWith (hq.prod hζ) hm hinit
    computableInPolyTime_butterflyStep hbound fun x i hi => by
      obtain ⟨hh, hst, hlen, hle⟩ := iterate_butterflyStep_meta (m x) (q x) (ζ x) (a x) i hi
      have h1 : 2 ^ i ≤ 2 ^ m x := Nat.pow_le_pow_right two_pos hi
      have h2 : 2 ^ (m x - i) ≤ 2 ^ m x := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
      have hlist : (encList encNat
          ((butterflyStep (q x, ζ x))^[i] (radix2Init (m x) (q x) (a x))).2).length ≤
          2 ^ m x * (2 * (encNat (q x)).length + 1) :=
        length_encList_le_mul encNat hlen.le fun y hy => by
          simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hle y hy)
      enc_len [hh, hst]
  exact hiter.snd'

/-- `negacyclicNTTResidues` is computable in polynomial time with unary transform length `2 ^ m`
and binary modulus, root, and coefficient list. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicNTTResidues {α : Type} {enc : α ↪ List Bool}
    {m q ψ : α → ℕ} {a : α → List ℕ}
    (hn : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hψ : ComputableInPolyTime ψ enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat)) :
    ComputableInPolyTime (fun x => negacyclicNTTResidues (m x) (q x) (ψ x) (a x))
      enc (encList encNat) := by
  unfold negacyclicNTTResidues
  refine computableInPolyTime_radix2NTTResidues hn hq (by realize_ppt) (by realize_ppt)

/-- `negacyclicINTTResidues` is computable in polynomial time with unary transform length `2 ^ m`
and binary modulus, root, and evaluation list. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicINTTResidues {α : Type} {enc : α ↪ List Bool}
    {m q ψ : α → ℕ} {y : α → List ℕ}
    (hn : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hψ : ComputableInPolyTime ψ enc encNat)
    (hy : ComputableInPolyTime y enc (encList encNat)) :
    ComputableInPolyTime (fun x => negacyclicINTTResidues (m x) (q x) (ψ x) (y x))
      enc (encList encNat) := by
  have hz : ComputableInPolyTime (fun x => radix2NTTResidues (m x) (q x) (ψ x * ψ x % q x) (y x))
      enc (encList encNat) :=
    computableInPolyTime_radix2NTTResidues hn hq (by realize_ppt) hy
  have hψInv : ComputableInPolyTime (fun x => BinaryGcd.modInv (ψ x) (q x)) enc encNat :=
    ComputableInPolyTime.binary_modInv' hψ hq
  have hnInv : ComputableInPolyTime (fun x => BinaryGcd.modInv (2 ^ m x) (q x)) enc encNat :=
    ComputableInPolyTime.binary_modInv' (ComputableInPolyTime.unary_to_binary.comp hn) hq
  realize_ppt [negacyclicINTTResidues]

/-- `negacyclicNTTMulResidues` is computable in polynomial time with unary transform length `2 ^ m`
and binary modulus, root, and coefficient lists. -/
@[fun_prop]
theorem computableInPolyTime_negacyclicNTTMulResidues {α : Type} {enc : α ↪ List Bool}
    {m q ψ : α → ℕ} {a b : α → List ℕ}
    (hn : ComputableInPolyTime (fun x => 2 ^ m x) enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hψ : ComputableInPolyTime ψ enc encNat)
    (ha : ComputableInPolyTime a enc (encList encNat))
    (hb : ComputableInPolyTime b enc (encList encNat)) :
    ComputableInPolyTime (fun x => negacyclicNTTMulResidues (m x) (q x) (ψ x) (a x) (b x))
      enc (encList encNat) := by
  have haHat := computableInPolyTime_negacyclicNTTResidues hn hq hψ ha
  have hbHat := computableInPolyTime_negacyclicNTTResidues hn hq hψ hb
  unfold negacyclicNTTMulResidues
  exact computableInPolyTime_negacyclicINTTResidues hn hq hψ (by realize_ppt)

/-! ### 4. Concrete Non-Degenerate Witnesses -/

private example :
    let a : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![1, 2, 3, 4]
    let b : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![5, 6, 7, 8]
    (2 : ZMod 17) ^ 4 = -1 ∧
      negacyclicNTTResidues 2 17 2 (polyResidues a.coeffs) = [15, 13, 11, 16] ∧
      negacyclicINTTResidues 2 17 2 (negacyclicNTTResidues 2 17 2 (polyResidues a.coeffs)) =
        polyResidues a.coeffs ∧
      negacyclicNTTMulResidues 2 17 2 (polyResidues a.coeffs) (polyResidues b.coeffs) =
        polyResidues (a * b).coeffs ∧
      polyResidues (a * b).coeffs = [12, 15, 2, 9] := by
  have : Fact (1 < 17) := ⟨by decide⟩
  dsimp only [negacyclicNTTMulResidues, negacyclicINTTResidues]
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    ZMod.inv_eq_of_mul_eq_one 17 ((2 : ℕ) : ZMod 17) 9 (by decide),
    ZMod.inv_eq_of_mul_eq_one 17 ((2 ^ 2 : ℕ) : ZMod 17) 13 (by decide)]
  decide

private example :
    let a : Negacyclic (ZMod 85) 2 := Negacyclic.ofCoeffs ![3, 7]
    let b : Negacyclic (ZMod 85) 2 := Negacyclic.ofCoeffs ![11, 13]
    (38 : ZMod 85) ^ 2 = -1 ∧
      negacyclicNTTMulResidues 1 85 38 (polyResidues a.coeffs) (polyResidues b.coeffs) =
        polyResidues (a * b).coeffs ∧
      polyResidues (a * b).coeffs = [27, 31] := by
  have : Fact (1 < 85) := ⟨by decide⟩
  dsimp only [negacyclicNTTMulResidues, negacyclicINTTResidues]
  rw [BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    BinaryGcd.modInv_eq_zmod_inv_val (by decide) (by decide),
    ZMod.inv_eq_of_mul_eq_one 85 ((38 : ℕ) : ZMod 85) 47 (by decide),
    ZMod.inv_eq_of_mul_eq_one 85 ((2 ^ 1 : ℕ) : ZMod 85) 43 (by decide)]
  decide

end Cslib.Crypto.RLWE
