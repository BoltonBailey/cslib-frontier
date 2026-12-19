/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TwistShout.OneHot
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import CslibFrontier.Computability.Interactive.RbrKnowledge
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Ring

/-!
# Twist Read/Write Memory Checking via Increments (`TwistShout.Twist`)

This module is an original formalization of the core algebraic and interactive-reduction machinery
of a **Twist** read/write memory-checking PIOP motivated by Setty, Thaler, and Zhu
([SettyThalerZhu2025], IACR ePrint 2025/105; ePrint PDF not inspected locally, not a
primary-source checked `register_result` claim — see
`https://github.com/cslib-community/cslib-frontier/issues/18396`), reusing
`Cslib.BitString.binaryValue`, `Cslib.Interactive.Sumcheck`, and the shared one-hot tensor layer
in `CslibFrontier.Crypto.Protocols.TwistShout.OneHot`.

## Overview

1. **Canonical big-endian cycle ordering and closed-form `LT` MLE**:
   * `cycleToNat j = binaryValue (List.ofFn j)` orders `{0, 1}^t` bijectively against
     `{0, …, 2^t - 1}` with inverse `natToCycle` (`cycleToNat_natToCycle`,
     `natToCycle_cycleToNat`).
   * `ltPoly rJ` gives the explicit `O(t)`-term multilinear extension of the strict less-than
     indicator `ltIndicator j' j` (`degreeOf_ltPoly_le_one`, `eval_ltPoly_eq_mle`).
2. **Operational read/write RAM semantics and increment telescoping**:
   * At each cycle `j`, the RAM first reads `readAddr j` (seeing the value before cycle `j`'s
     write) and then writes `wv j` to `writeAddr j`.
   * Representing writes via one-hot chunk indicators `wa` and cycle increments `inc(j)` defines
     the virtual value table `Val(k, j) = initVal k + ∑_{j' < j} wa(k, j') * inc(j')`.
   * Over every commutative semiring `F` (with zero timestamp wrap-around restriction),
     one-hotness of `(ra, wa)` plus the read and write identities forces
     `Val(k, j) = memStateBefore k j` and full read-after-write memory consistency
     (`twistVal_eq_memStateBefore`, `twist_valid_of_invariants`, and over any commutative ring
     `twist_exists_valid_iff`).
   * `eval_mle_twistVal_eq_sum_cycle` establishes the Twist `Val̃`-evaluation identity:
     `Val̃(rK, rJ) = initVal̃(rK) + ∑_{j'} LT̃(j', rJ) * inc(j') * ∏ i, wã_i(rK_i, j')`.
3. **4-stage Read-Write Checking and `Val`-Evaluation core reduction (`twistRWValCore`)**:
   * Stage 1 samples `γ ∈ F` (`1 / |F|`) and `rJ ∈ F^t` (`t / |F|`).
   * Stage 2 runs a `(d * c + t)`-round degree-(d+2) sumcheck (`(d + 2) * (d * c + t) / |F|`).
   * Stage 3 checks the prover's claimed evaluations `(vVal, vInc, vRa, vWa)` at `(rK', rJ')` with
     zero soundness error and emits the `Val`-evaluation claim `vVal - initVal̃(rK')`.
   * Stage 4 runs a `t`-round degree-(d+2) `Val`-evaluation sumcheck (`(d + 2) * t / |F|`).

End-to-end Twist PIOP composition, straight-line round-by-round knowledge soundness, and
`PolyCommitScheme` compilation live in `CslibFrontier.Crypto.Protocols.TwistShout.Soundness`.

## Scope and model boundary

* **Core reduction interface**: `twistRWValCore` is a witness-independent core PIOP leaving final
  multilinear checks as `twistRWValTarget`, discharged by oracle queries or PCS openings in
  `CslibFrontier.Crypto.Protocols.TwistShout.Soundness`.
* **Algebraic semantics, no runtime claim**: `initVal̃`, `rṽ`, `wṽ`, and `ltPoly` are evaluated
  directly via `noncomputable` `multilinearExtension` without formalizing sublinear prover or
  verifier runtime.
* **No ZK or Fiat–Shamir**: models the plain-model public-coin core reduction without
  zero-knowledge blinding or ROM/Fiat–Shamir compilation.
* **Source scope**: motivated by `[SettyThalerZhu2025]` and tracked in
  `https://github.com/cslib-community/cslib-frontier/issues/18396`; the ePrint PDF was gated by an
  anti-bot challenge and not inspected locally, so no `register_result` claim is made.

## Main definitions

* `cycleToNat`, `natToCycle`, `ltIndicator`, `ltPoly`: big-endian cycle ordering and closed-form
  strict less-than multilinear polynomial.
* `TwistInstance`, `TwistWitness`, `TwistOracleTable`, `TwistOracleTable.addrChunks`,
  `extractTwistWitness`, `memStateAtStep`, `memStateBefore`, `TwistInstance.Valid`,
  `twistInc2D`, `twistVal`, `TwistReadConsistent`, `TwistWriteConsistent`, `honestTwistTable`:
  operational read/write RAM semantics and algebraic increment-telescoping predicates.
* `TwistSplitMsg`, `TwistValParam`, `twistRWValSpec`, `TwistRWValEnd`, `twistRWValTarget`,
  `twistRWValCoreVerifier`, `twistRWValCore`, `twistRWValCoreRbrError`: 4-stage Read-Write
  checking and `Val`-evaluation core reduction.

## Main results

* `cycleToNat_succ`, `cycleToNat_lt`, `cycleToNat_injective`, `cycleToNat_natToCycle`,
  `natToCycle_cycleToNat`, `degreeOf_ltPoly_le_one`, `eval_ltPoly_eq_mle`: cycle bijection and
  exact multilinear-extension identity for `ltPoly`.
* `allChunksOneHot_addrChunks_iff`, `twistVal_eq_memStateBefore`, `twist_valid_of_invariants`,
  `twistVal_honestTwistTable`, `honestTwistTable_invariants`, `twist_exists_valid_iff`,
  `eval_mle_twistVal_eq_sum_cycle`: increment telescoping, algebraic soundness/completeness, and
  `Val̃`-evaluation identity.
* `twistRWValCore_verifier_eq`, `sum_twistRWValCoreRbrError`, `twistRWValCore_complete`,
  `twistRWValCore_rbrSound`: witness independence, perfect completeness, and
  `((d + 2) * (d * c) + (2 * d + 5) * t + 1) / |F|` round-by-round soundness of `twistRWValCore`.

## References

* S. Setty, J. Thaler, and M. Zhu, *Twist and Shout: Faster memory checking arguments via one-hot
  addressing and increments* ([SettyThalerZhu2025], IACR ePrint 2025/105).
-/

public section

namespace Cslib.Crypto.Protocols.TwistShout

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Big-Endian Cycle Ordering and Closed-Form `LT` Multilinear Extension -/

section CycleOrder

/-- Canonical big-endian natural-number index of a cycle `j : CycleIdx t`, reusing
`Cslib.BitString.binaryValue`. -/
@[expose] def cycleToNat {t : ℕ} (j : CycleIdx t) : ℕ :=
  binaryValue (List.ofFn j)

/-- Inverse big-endian encoding from `n : ℕ` (below `2^t`) to a `t`-bit cycle index. -/
@[expose] def natToCycle (t n : ℕ) : CycleIdx t :=
  fun i => n.testBit (t - 1 - i.val)

private lemma foldl_binary_acc (acc : ℕ) (w : List Bool) :
    w.foldl (fun v b => 2 * v + b.toNat) acc = acc * 2 ^ w.length + binaryValue w := by
  induction w generalizing acc with
  | nil => simp [binaryValue]
  | cons b ws ih =>
    simp only [List.foldl_cons, List.length_cons, binaryValue]
    rw [ih (2 * acc + b.toNat), ih (2 * 0 + b.toNat)]
    ring

private lemma binaryValue_cons (b : Bool) (w : List Bool) :
    binaryValue (b :: w) = b.toNat * 2 ^ w.length + binaryValue w := by
  simpa [binaryValue] using foldl_binary_acc (2 * 0 + b.toNat) w

/-- Splitting off the most significant bit of `cycleToNat`. -/
theorem cycleToNat_succ {t : ℕ} (j : CycleIdx (t + 1)) :
    cycleToNat j = (j 0).toNat * 2 ^ t + cycleToNat (Fin.tail j) := by
  simp only [cycleToNat, List.ofFn_succ, binaryValue_cons, List.length_ofFn]
  rfl

/-- `cycleToNat` is strictly less than `2 ^ t`. -/
theorem cycleToNat_lt {t : ℕ} (j : CycleIdx t) : cycleToNat j < 2 ^ t := by
  simpa only [cycleToNat, List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn j)

/-- `cycleToNat` is injective on `CycleIdx t`. -/
theorem cycleToNat_injective {t : ℕ} : Function.Injective (cycleToNat (t := t)) :=
  fun _ _ h => List.ofFn_injective (binaryValue_injective_of_length_eq (by simp) h)

/-- `cycleToNat (natToCycle t n) = n` whenever `n < 2 ^ t`. -/
@[simp]
theorem cycleToNat_natToCycle {t n : ℕ} (hn : n < 2 ^ t) :
    cycleToNat (natToCycle t n) = n := by
  induction t generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    simp [cycleToNat, binaryValue]; omega
  | succ t ih =>
    rw [cycleToNat_succ]
    have h0 : natToCycle (t + 1) n 0 = n.testBit t := by
      simp [natToCycle]
    have htail : Fin.tail (natToCycle (t + 1) n) = natToCycle t (n % 2 ^ t) := by
      ext i
      simp only [Fin.tail, natToCycle, Fin.val_succ, Nat.testBit_mod_two_pow, Nat.add_sub_cancel]
      have hsub : t - (i.val + 1) = t - 1 - i.val := by omega
      have hlt : t - 1 - i.val < t := by omega
      rw [hsub]
      simp [hlt]
    rw [h0, htail, ih (Nat.mod_lt n (by positivity))]
    have hdiv : n / 2 ^ t < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hn
    have hbit : (n.testBit t).toNat = n / 2 ^ t := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hcases : n / 2 ^ t = 0 ∨ n / 2 ^ t = 1 := by
        cases hq : n / 2 ^ t with
        | zero => exact Or.inl rfl
        | succ k =>
          rw [hq] at hdiv
          have hk : k = 0 := by omega
          exact Or.inr (by rw [hk])
      rcases hcases with h | h <;> simp [h]
    rw [hbit, mul_comm]
    exact Nat.div_add_mod n (2 ^ t)

/-- `natToCycle t (cycleToNat j) = j` for every `j : CycleIdx t`. -/
@[simp]
theorem natToCycle_cycleToNat {t : ℕ} (j : CycleIdx t) :
    natToCycle t (cycleToNat j) = j :=
  cycleToNat_injective (cycleToNat_natToCycle (cycleToNat_lt j))

/-- Strict less-than indicator `LT(j', j)` on `CycleIdx t × CycleIdx t`: `1` iff
`cycleToNat j' < cycleToNat j`, else `0`. -/
@[expose] def ltIndicator {F : Type*} [Zero F] [One F] {t : ℕ} (j' j : CycleIdx t) : F :=
  if cycleToNat j' < cycleToNat j then 1 else 0

/-- Closed-form `O(t)`-term multilinear polynomial `LT̃(·, rJ)` in `j' : Fin t`. -/
@[expose] noncomputable def ltPoly {F : Type*} [CommRing F] {t : ℕ} (rJ : Fin t → F) :
    MvPolynomial (Fin t) F :=
  ∑ i : Fin t,
    (1 - X i) * C (rJ i) *
      ∏ m ∈ Finset.univ.filter (fun m : Fin t => m < i),
        (X m * C (rJ m) + (1 - X m) * C (1 - rJ m))

/-- Every variable of `ltPoly rJ` has individual degree at most `1`. -/
theorem degreeOf_ltPoly_le_one {F : Type*} [CommRing F] {t : ℕ}
    (rJ : Fin t → F) (v : Fin t) : (ltPoly rJ).degreeOf v ≤ 1 := by
  rcases subsingleton_or_nontrivial F with _ | _
  · simp [Subsingleton.elim (ltPoly rJ) 0]
  · refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ => ?_)
    have h1 : ((1 - X i) * C (rJ i) : MvPolynomial (Fin t) F).degreeOf v ≤
        if v = i then 1 else 0 := by
      refine (degreeOf_mul_le v _ _).trans ?_
      rw [degreeOf_C, add_zero]
      refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
      · rw [← C_1, degreeOf_C]; exact Nat.zero_le _
      · rw [degreeOf_X]
    have h2 : (∏ m ∈ Finset.univ.filter (fun m : Fin t => m < i),
          (X m * C (rJ m) + (1 - X m) * C (1 - rJ m) : MvPolynomial (Fin t) F)).degreeOf v ≤
        if v < i then 1 else 0 := by
      refine (MvPolynomial.degreeOf_prod_le v _ _).trans ?_
      have hterm : ∀ m : Fin t,
          (X m * C (rJ m) + (1 - X m) * C (1 - rJ m) : MvPolynomial (Fin t) F).degreeOf v ≤
            if v = m then 1 else 0 := fun m => by
        refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_mul_le v _ _).trans ?_
          rw [degreeOf_C, add_zero, degreeOf_X]
        · refine (degreeOf_mul_le v _ _).trans ?_
          rw [degreeOf_C, add_zero]
          refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
          · rw [← C_1, degreeOf_C]; exact Nat.zero_le _
          · rw [degreeOf_X]
      calc ∑ m ∈ Finset.univ.filter (fun m : Fin t => m < i),
              (X m * C (rJ m) + (1 - X m) * C (1 - rJ m) : MvPolynomial (Fin t) F).degreeOf v
          ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin t => m < i), (if v = m then 1 else 0) :=
            Finset.sum_le_sum fun m _ => hterm m
        _ = if v < i then 1 else 0 := by
            by_cases hv : v < i
            · rw [ite_eq_left hv, Finset.sum_eq_single v]
              · simp
              · intro m _ hne; simp [Ne.symm hne]
              · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩) hnot
            · rw [ite_eq_right hv]
              refine Finset.sum_eq_zero fun m hm => ?_
              have hne : v ≠ m := fun h => hv (h ▸ (Finset.mem_filter.mp hm).2)
              simp [hne]
    refine (degreeOf_mul_le v _ _).trans ?_
    by_cases hveq : v = i
    · subst hveq; simp only [ite_true, lt_irrefl, ite_false] at h1 h2; omega
    · simp only [hveq, ite_false] at h1; split_ifs at h2 <;> omega

private lemma eval_ltPoly_succ {F : Type*} [CommRing F] {t : ℕ}
    (r' rJ : Fin (t + 1) → F) :
    eval r' (ltPoly rJ) =
      (1 - r' 0) * rJ 0 +
        (r' 0 * rJ 0 + (1 - r' 0) * (1 - rJ 0)) *
          eval (Fin.tail r') (ltPoly (Fin.tail rJ)) := by
  simp only [ltPoly, map_sum, map_mul, map_sub, map_one, map_prod, map_add, eval_X, eval_C]
  rw [Fin.sum_univ_succ]
  congr 1
  · simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : Finset.univ.filter (fun m : Fin (t + 1) => m < i.succ) =
        insert 0 ((Finset.univ.filter (fun k : Fin t => k < i)).image Fin.succ) := by
      ext m
      refine Fin.cases ?_ (fun k => ?_) m
      · simp
      · simp [Fin.succ_lt_succ_iff]
    rw [hsplit, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
    simp only [Fin.tail]
    ring

private lemma ltIndicator_cons_false_false {F : Type*} [CommRing F] {t : ℕ}
    (b' b : CycleIdx t) :
    ltIndicator (F := F) (Fin.cons false b') (Fin.cons false b) = ltIndicator b' b := by
  simp only [ltIndicator, cycleToNat_succ, Fin.cons_zero, Fin.tail_cons, Bool.toNat_false,
    zero_mul, zero_add]

private lemma ltIndicator_cons_false_true {F : Type*} [CommRing F] {t : ℕ}
    (b' b : CycleIdx t) :
    ltIndicator (F := F) (Fin.cons false b') (Fin.cons true b) = 1 := by
  have hlt : cycleToNat b' < 2 ^ t := cycleToNat_lt b'
  simp only [ltIndicator, cycleToNat_succ, Fin.cons_zero, Fin.tail_cons, Bool.toNat_false,
    Bool.toNat_true, zero_mul, zero_add, one_mul]
  exact ite_eq_left (by omega)

private lemma ltIndicator_cons_true_false {F : Type*} [CommRing F] {t : ℕ}
    (b' b : CycleIdx t) :
    ltIndicator (F := F) (Fin.cons true b') (Fin.cons false b) = 0 := by
  have hlt : cycleToNat b < 2 ^ t := cycleToNat_lt b
  simp only [ltIndicator, cycleToNat_succ, Fin.cons_zero, Fin.tail_cons, Bool.toNat_false,
    Bool.toNat_true, zero_mul, zero_add, one_mul]
  exact ite_eq_right (by omega)

private lemma ltIndicator_cons_true_true {F : Type*} [CommRing F] {t : ℕ}
    (b' b : CycleIdx t) :
    ltIndicator (F := F) (Fin.cons true b') (Fin.cons true b) = ltIndicator b' b := by
  simp only [ltIndicator, cycleToNat_succ, Fin.cons_zero, Fin.tail_cons, Bool.toNat_true,
    one_mul, add_lt_add_iff_left]

/-- **Exact multilinear-extension identity for `ltPoly`**: for every `r', rJ ∈ F^t` over any
commutative ring `F`, `eval r' (ltPoly rJ)` equals the joint multilinear extension of
`ltIndicator` at `(r', rJ)`. -/
theorem eval_ltPoly_eq_mle {F : Type*} [CommRing F] {t : ℕ}
    (r' rJ : Fin t → F) :
    eval r' (ltPoly rJ) =
      eval (Fin.append r' rJ)
        (multilinearExtension fun z : BitString (t + t) =>
          ltIndicator (F := F) (fstBits z) (sndBits z)) := by
  induction t with
  | zero =>
    have h0 : ∀ z : BitString (0 + 0),
        ltIndicator (F := F) (fstBits z) (sndBits z) = 0 := fun z => by
      simp [ltIndicator, cycleToNat, binaryValue]
    rw [(multilinearExtension_eq_zero_iff _).mpr h0, map_zero]
    simp only [ltPoly, Fin.sum_univ_zero, map_zero]
  | succ t ih =>
    rw [eval_ltPoly_succ, ih (Fin.tail r') (Fin.tail rJ)]
    conv_rhs =>
      rw [eval_multilinearExtension_curry_right, eval_multilinearExtension_fin_succ]
    simp only [fstBits_append, sndBits_append]
    have hsplit (b0 : Bool) :
        (fun z : Fin t → Bool =>
            eval rJ (multilinearExtension fun y : Fin (t + 1) → Bool =>
              ltIndicator (F := F) (Fin.cons b0 z) y)) =
          fun z =>
            (1 - rJ 0) * eval (Fin.tail rJ) (multilinearExtension fun y =>
                ltIndicator (F := F) (Fin.cons b0 z) (Fin.cons false y)) +
              rJ 0 * eval (Fin.tail rJ) (multilinearExtension fun y =>
                ltIndicator (F := F) (Fin.cons b0 z) (Fin.cons true y)) :=
      funext fun z => eval_multilinearExtension_fin_succ _ rJ
    rw [hsplit false, hsplit true]
    simp only [ltIndicator_cons_false_false, ltIndicator_cons_false_true,
      ltIndicator_cons_true_false, ltIndicator_cons_true_true,
      eval_multilinearExtension_const, mul_one, mul_zero, zero_add]
    have hlin (c₁ c₂ : F) (f : CycleIdx t → F) :
        eval (Fin.tail r') (multilinearExtension fun z => c₁ * f z + c₂) =
          c₁ * eval (Fin.tail r') (multilinearExtension f) + c₂ := by
      simp only [eval_multilinearExtension_eq_sum_eqPoly, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, sum_eval_eqPoly_bitPoint, mul_one]
    have hmulc (c : F) (f : CycleIdx t → F) :
        eval (Fin.tail r') (multilinearExtension fun z => c * f z) =
          c * eval (Fin.tail r') (multilinearExtension f) := by
      simp only [eval_multilinearExtension_eq_sum_eqPoly, mul_assoc, ← Finset.mul_sum]
    rw [hlin, hmulc, eval_multilinearExtension_curry_right]
    simp only [fstBits_append, sndBits_append]
    ring

end CycleOrder

/-! ### Section 2: Read/Write RAM Semantics and Twist Increment-Telescoping Equivalence -/

section TwistAlgebra

/-- Public Twist read/write memory-checking statement: initial memory `initVal`, claimed read
values `rv`, and write values `wv` over `2^t` cycles on a `2^(d*c)`-cell memory. -/
structure TwistInstance (F : Type) (d c t : ℕ) where
  /-- Initial memory contents before cycle `0`. -/
  initVal : AddrIdx d c → F
  /-- Claimed read value returned at each cycle `j` (before cycle `j`'s write). -/
  rv : CycleIdx t → F
  /-- Value written at each cycle `j`. -/
  wv : CycleIdx t → F

/-- Plain read/write address witness for a `TwistInstance`. -/
structure TwistWitness (d c t : ℕ) where
  /-- Address read at each cycle `j`. -/
  readAddr : CycleIdx t → AddrIdx d c
  /-- Address written at each cycle `j`. -/
  writeAddr : CycleIdx t → AddrIdx d c

/-- Round-0 multilinear polynomial oracle tables committed by the Twist prover: `d` read-address
chunks, `d` write-address chunks, and the 1D cycle increment vector `inc`. -/
structure TwistOracleTable (F : Type) (d c t : ℕ) where
  /-- `d`-dimensional one-hot read-address chunk tables. -/
  ra : ChunkTable F d c t
  /-- `d`-dimensional one-hot write-address chunk tables. -/
  wa : ChunkTable F d c t
  /-- Cycle increment vector `inc(j) = wv(j) - Val(writeAddr j, j)`. -/
  inc : CycleIdx t → F

variable {F : Type} {d c t : ℕ}

/-- Concatenate `ra` and `wa` into a single `(d + d)`-chunk table for shared one-hot checking. -/
@[expose] def TwistOracleTable.addrChunks (tbl : TwistOracleTable F d c t) :
    ChunkTable F (d + d) c t :=
  Fin.append tbl.ra tbl.wa

/-- `AllChunksOneHot tbl.addrChunks` splits cleanly into one-hotness of `tbl.ra` and `tbl.wa`. -/
theorem allChunksOneHot_addrChunks_iff [Zero F] [One F] (tbl : TwistOracleTable F d c t) :
    AllChunksOneHot tbl.addrChunks ↔ AllChunksOneHot tbl.ra ∧ AllChunksOneHot tbl.wa := by
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · have h1 := h (Fin.castAdd d i) j
      simpa only [TwistOracleTable.addrChunks, Fin.append_left] using h1
    · have h2 := h (Fin.natAdd d i) j
      simpa only [TwistOracleTable.addrChunks, Fin.append_right] using h2
  · rintro ⟨hra, hwa⟩ idx j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
    · simpa only [TwistOracleTable.addrChunks, Fin.append_left] using hra i j
    · simpa only [TwistOracleTable.addrChunks, Fin.append_right] using hwa i j

/-- Extract read and write address sequences from `tbl : TwistOracleTable F d c t`. -/
@[expose] noncomputable def extractTwistWitness [One F] (tbl : TwistOracleTable F d c t) :
    TwistWitness d c t where
  readAddr := extractTensorAddr tbl.ra
  writeAddr := extractTensorAddr tbl.wa

/-- Operational sequential RAM state after executing the first `n` writes (steps `0, …, n - 1`). -/
@[expose] def memStateAtStep (initVal : AddrIdx d c → F)
    (writeAddr : CycleIdx t → AddrIdx d c) (wv : CycleIdx t → F) :
    ℕ → AddrIdx d c → F
  | 0, k => initVal k
  | n + 1, k =>
    if n < 2 ^ t then
      let j := natToCycle t n
      if k = writeAddr j then wv j else memStateAtStep initVal writeAddr wv n k
    else
      memStateAtStep initVal writeAddr wv n k

/-- Operational RAM value stored at cell `k` immediately before cycle `j`. -/
@[expose] def memStateBefore (inst : TwistInstance F d c t)
    (writeAddr : CycleIdx t → AddrIdx d c) (k : AddrIdx d c) (j : CycleIdx t) : F :=
  memStateAtStep inst.initVal writeAddr inst.wv (cycleToNat j) k

/-- Read/write memory consistency relation: at every cycle `j`, the read at `w.readAddr j` returns
the true RAM value immediately before cycle `j`'s write. -/
@[expose] def TwistInstance.Valid (inst : TwistInstance F d c t)
    (w : TwistWitness d c t) : Prop :=
  ∀ j : CycleIdx t, inst.rv j = memStateBefore inst w.writeAddr (w.readAddr j) j

/-- 2D Twist increment table `Inc(k, j) = wa(k, j) * inc(j)`. -/
@[expose] def twistInc2D [CommSemiring F] (wa : ChunkTable F d c t) (inc : CycleIdx t → F)
    (k : AddrIdx d c) (j : CycleIdx t) : F :=
  tensorAddr wa k j * inc j

/-- Virtual Twist memory-value table reconstructed by summing strictly earlier increments:
`Val(k, j) = initVal k + ∑_{j' < j} wa(k, j') * inc(j')`. -/
@[expose] def twistVal [CommSemiring F] (initVal : AddrIdx d c → F)
    (wa : ChunkTable F d c t) (inc : CycleIdx t → F)
    (k : AddrIdx d c) (j : CycleIdx t) : F :=
  initVal k + ∑ j' : CycleIdx t, ltIndicator j' j * twistInc2D wa inc k j'

/-- Twist read-checking invariant: at every cycle `j`, `rv j = ∑_k ra(k, j) * Val(k, j)`. -/
@[expose] def TwistReadConsistent [CommSemiring F] (inst : TwistInstance F d c t)
    (tbl : TwistOracleTable F d c t) : Prop :=
  ∀ j : CycleIdx t,
    inst.rv j = ∑ k : AddrIdx d c, tensorAddr tbl.ra k j *
      twistVal inst.initVal tbl.wa tbl.inc k j

/-- Twist write-checking invariant: at every cycle `j`,
`wv j = ∑_k wa(k, j) * (Val(k, j) + inc(j))`. -/
@[expose] def TwistWriteConsistent [CommSemiring F] (inst : TwistInstance F d c t)
    (tbl : TwistOracleTable F d c t) : Prop :=
  ∀ j : CycleIdx t,
    inst.wv j = ∑ k : AddrIdx d c, tensorAddr tbl.wa k j *
      (twistVal inst.initVal tbl.wa tbl.inc k j + tbl.inc j)

/-- Honest Twist oracle table constructed from a valid witness `w`. -/
@[expose] def honestTwistTable [Ring F] (inst : TwistInstance F d c t)
    (w : TwistWitness d c t) : TwistOracleTable F d c t where
  ra := honestChunkTable w.readAddr
  wa := honestChunkTable w.writeAddr
  inc j := inst.wv j - memStateBefore inst w.writeAddr (w.writeAddr j) j

private lemma ltIndicator_step [CommSemiring F] {n : ℕ} (hn : n + 1 < 2 ^ t) (j' : CycleIdx t) :
    ltIndicator (F := F) j' (natToCycle t (n + 1)) =
      ltIndicator (F := F) j' (natToCycle t n) +
        if j' = natToCycle t n then 1 else 0 := by
  have hn' : n < 2 ^ t := by omega
  simp only [ltIndicator, cycleToNat_natToCycle hn, cycleToNat_natToCycle hn']
  by_cases heq : j' = natToCycle t n
  · subst heq
    rw [cycleToNat_natToCycle hn']
    simp
  · have hne : cycleToNat j' ≠ n :=
      fun h => heq (cycleToNat_injective (h.trans (cycleToNat_natToCycle hn').symm))
    simp only [heq, ite_false, add_zero]
    by_cases hlt : cycleToNat j' < n
    · have hlt1 : cycleToNat j' < n + 1 := by omega
      simp [hlt, hlt1]
    · have hnot1 : ¬ cycleToNat j' < n + 1 := by omega
      simp [hlt, hnot1]

private lemma twistVal_step [CommSemiring F] (initVal : AddrIdx d c → F)
    (wa : ChunkTable F d c t) (inc : CycleIdx t → F) {n : ℕ} (hn : n + 1 < 2 ^ t)
    (k : AddrIdx d c) :
    twistVal initVal wa inc k (natToCycle t (n + 1)) =
      twistVal initVal wa inc k (natToCycle t n) +
        twistInc2D wa inc k (natToCycle t n) := by
  simp only [twistVal, ltIndicator_step hn, add_mul, Finset.sum_add_distrib, add_assoc]
  congr 2
  rw [Finset.sum_eq_single (natToCycle t n) (fun j' _ hne => by simp [hne])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- **Twist increment-telescoping theorem**: over any commutative semiring `F`, whenever
`tbl.wa` is one-hot and satisfies `TwistWriteConsistent`, the virtual value table `twistVal`
agrees identically with the operational RAM state `memStateBefore`. -/
theorem twistVal_eq_memStateBefore [CommSemiring F]
    {inst : TwistInstance F d c t} {tbl : TwistOracleTable F d c t}
    (hwa : AllChunksOneHot tbl.wa) (hwrite : TwistWriteConsistent inst tbl)
    (k : AddrIdx d c) (j : CycleIdx t) :
    twistVal inst.initVal tbl.wa tbl.inc k j =
      memStateBefore inst (extractTensorAddr tbl.wa) k j := by
  rcases subsingleton_or_nontrivial F with _ | _
  · exact Subsingleton.elim _ _
  · suffices h : ∀ n (hn : n < 2 ^ t) (k : AddrIdx d c),
        twistVal inst.initVal tbl.wa tbl.inc k (natToCycle t n) =
          memStateAtStep inst.initVal (extractTensorAddr tbl.wa) inst.wv n k by
      simpa only [memStateBefore, natToCycle_cycleToNat] using
        h (cycleToNat j) (cycleToNat_lt j) k
    intro n
    induction n with
    | zero =>
      intro hn k
      simp only [twistVal, memStateAtStep, ltIndicator, cycleToNat_natToCycle hn, Nat.not_lt_zero,
        ite_false, zero_mul, Finset.sum_const_zero, add_zero]
    | succ n ih =>
      intro hn k
      have hn' : n < 2 ^ t := by omega
      rw [twistVal_step inst.initVal tbl.wa tbl.inc hn k, ih hn' k]
      simp only [memStateAtStep, hn', ite_true, twistInc2D]
      let j0 := natToCycle t n
      have hw0 := hwrite j0
      rw [sum_tensorAddr_mul hwa j0] at hw0
      have hspec := tensorAddr_extractTensorAddr hwa j0
      by_cases hk : k = extractTensorAddr tbl.wa j0
      · subst hk
        rw [ite_eq_left rfl, hspec.1, one_mul, ← ih hn' (extractTensorAddr tbl.wa j0)]
        exact hw0.symm
      · rw [ite_eq_right hk, hspec.2 k hk, zero_mul, add_zero]

/-- **Twist algebraic soundness**: over any commutative semiring `F`, any oracle table
satisfying one-hotness of `(ra, wa)` and the Twist read/write invariants extracts to a valid
read/write memory trace. -/
theorem twist_valid_of_invariants [CommSemiring F]
    {inst : TwistInstance F d c t} {tbl : TwistOracleTable F d c t}
    (hone : AllChunksOneHot tbl.addrChunks)
    (hread : TwistReadConsistent inst tbl)
    (hwrite : TwistWriteConsistent inst tbl) :
    inst.Valid (extractTwistWitness tbl) := by
  rcases subsingleton_or_nontrivial F with _ | _
  · intro j
    exact Subsingleton.elim _ _
  · obtain ⟨hra, hwa⟩ := (allChunksOneHot_addrChunks_iff tbl).mp hone
    intro j
    rw [hread j, sum_tensorAddr_mul hra j]
    exact twistVal_eq_memStateBefore hwa hwrite (extractTensorAddr tbl.ra j) j

/-- Honest Twist tables reconstruct `memStateBefore` identically at every cell and cycle. -/
theorem twistVal_honestTwistTable [CommRing F] (inst : TwistInstance F d c t)
    (w : TwistWitness d c t) (k : AddrIdx d c) (j : CycleIdx t) :
    twistVal inst.initVal (honestTwistTable inst w).wa (honestTwistTable inst w).inc k j =
      memStateBefore inst w.writeAddr k j := by
  suffices h : ∀ n (hn : n < 2 ^ t) (k : AddrIdx d c),
      twistVal inst.initVal (honestTwistTable inst w).wa (honestTwistTable inst w).inc
          k (natToCycle t n) =
        memStateAtStep inst.initVal w.writeAddr inst.wv n k by
    simpa only [memStateBefore, natToCycle_cycleToNat] using h (cycleToNat j) (cycleToNat_lt j) k
  intro n
  induction n with
  | zero =>
    intro hn k
    simp only [twistVal, memStateAtStep, ltIndicator, cycleToNat_natToCycle hn, Nat.not_lt_zero,
      ite_false, zero_mul, Finset.sum_const_zero, add_zero]
  | succ n ih =>
    intro hn k
    have hn' : n < 2 ^ t := by omega
    rw [twistVal_step _ _ _ hn k, ih hn' k]
    simp only [memStateAtStep, hn', ite_true, twistInc2D, honestTwistTable,
      tensorAddr_honestChunkTable, memStateBefore, cycleToNat_natToCycle hn']
    by_cases hk : k = w.writeAddr (natToCycle t n)
    · subst hk
      rw [Pi.single_eq_same (M := fun _ => F), one_mul, ite_eq_left rfl]
      ring
    · rw [Pi.single_eq_of_ne (M := fun _ => F) hk, zero_mul, add_zero, ite_eq_right hk]

/-- Honest Twist tables satisfy all three Twist algebraic invariants whenever `inst.Valid w`. -/
theorem honestTwistTable_invariants [CommRing F] {inst : TwistInstance F d c t}
    {w : TwistWitness d c t} (hval : inst.Valid w) :
    AllChunksOneHot (honestTwistTable inst w).addrChunks ∧
      TwistReadConsistent inst (honestTwistTable inst w) ∧
      TwistWriteConsistent inst (honestTwistTable inst w) := by
  refine ⟨(allChunksOneHot_addrChunks_iff _).mpr
      ⟨allChunksOneHot_honestChunkTable w.readAddr,
       allChunksOneHot_honestChunkTable w.writeAddr⟩, ?_, ?_⟩
  · intro j
    rw [hval j]
    symm
    have hsum : ∑ k : AddrIdx d c, tensorAddr (honestTwistTable inst w).ra k j *
        twistVal inst.initVal (honestTwistTable inst w).wa (honestTwistTable inst w).inc k j =
        twistVal inst.initVal (honestTwistTable inst w).wa (honestTwistTable inst w).inc
          (w.readAddr j) j := by
      simpa only [honestTwistTable, tensorAddr_honestChunkTable] using
        IsOneHot.sum_mul ⟨Pi.single_eq_same (M := fun _ => F) (w.readAddr j) (1 : F),
          fun _ hne => Pi.single_eq_of_ne (M := fun _ => F) hne (1 : F)⟩
          (twistVal inst.initVal (honestTwistTable inst w).wa (honestTwistTable inst w).inc · j)
    rw [hsum, twistVal_honestTwistTable]
  · intro j
    symm
    have hsum : ∑ k : AddrIdx d c, tensorAddr (honestTwistTable inst w).wa k j *
        (twistVal inst.initVal (honestTwistTable inst w).wa (honestTwistTable inst w).inc k j +
          (honestTwistTable inst w).inc j) =
        twistVal inst.initVal (honestTwistTable inst w).wa (honestTwistTable inst w).inc
          (w.writeAddr j) j + (honestTwistTable inst w).inc j := by
      simpa only [honestTwistTable, tensorAddr_honestChunkTable] using
        IsOneHot.sum_mul ⟨Pi.single_eq_same (M := fun _ => F) (w.writeAddr j) (1 : F),
          fun _ hne => Pi.single_eq_of_ne (M := fun _ => F) hne (1 : F)⟩
          (fun k => twistVal inst.initVal (honestTwistTable inst w).wa
            (honestTwistTable inst w).inc k j + (honestTwistTable inst w).inc j)
    rw [hsum, twistVal_honestTwistTable]
    simp only [honestTwistTable]
    ring

/-- Existence of a valid read/write RAM witness is equivalent to existence of a Twist oracle table
satisfying one-hotness and the read/write algebraic invariants. -/
theorem twist_exists_valid_iff [CommRing F] (inst : TwistInstance F d c t) :
    (∃ w, inst.Valid w) ↔
      ∃ tbl : TwistOracleTable F d c t,
        AllChunksOneHot tbl.addrChunks ∧
          TwistReadConsistent inst tbl ∧ TwistWriteConsistent inst tbl := by
  constructor
  · rintro ⟨w, hval⟩
    exact ⟨honestTwistTable inst w, honestTwistTable_invariants hval⟩
  · rintro ⟨tbl, hone, hread, hwrite⟩
    exact ⟨extractTwistWitness tbl, twist_valid_of_invariants hone hread hwrite⟩

/-- **Twist `Val̃`-evaluation identity**: evaluating the joint multilinear extension of `twistVal`
at `(rK, rJ)` equals `initVal̃(rK)` plus the cycle sum of
`LT̃(j', rJ) * inc(j') * ∏ i, wã_i(rK_i, j')`. -/
theorem eval_mle_twistVal_eq_sum_cycle [CommRing F] (initVal : AddrIdx d c → F)
    (wa : ChunkTable F d c t) (inc : CycleIdx t → F)
    (rK : Fin d → Fin c → F) (rJ : Fin t → F) :
    eval (Fin.append (blocksEquiv.symm rK) rJ)
        (multilinearExtension fun z : BitString (d * c + t) =>
          twistVal initVal wa inc (block (fstBits z)) (sndBits z)) =
      eval (blocksEquiv.symm rK) (multilinearExtension fun k => initVal (block k)) +
        ∑ j' : CycleIdx t,
          eval (bitPoint (R := F) j') (ltPoly rJ) * inc j' *
            ∏ i : Fin d, eval (Fin.append (rK i) (bitPoint (R := F) j'))
              (multilinearExtension fun z : BitString (c + t) => wa i (fstBits z) (sndBits z)) := by
  rw [eval_multilinearExtension_eq_sum_eqPoly,
    ← (Fin.appendEquiv (d * c) t (α := Bool)).sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ k : Fin (d * c) → Bool, ∀ j : CycleIdx t,
      twistVal initVal wa inc (block (fstBits (Fin.append k j))) (sndBits (Fin.append k j)) *
          eval (bitPoint (R := F) (Fin.append k j))
            (eqPoly (Fin.append (blocksEquiv.symm rK) rJ)) =
        initVal (block k) * eval (bitPoint (R := F) k) (eqPoly (blocksEquiv.symm rK)) *
            eval (bitPoint (R := F) j) (eqPoly rJ) +
          ∑ j' : CycleIdx t,
            ltIndicator j' j * eval (bitPoint (R := F) j) (eqPoly rJ) * inc j' *
              (tensorAddr wa (block k) j' *
                eval (bitPoint (R := F) k) (eqPoly (blocksEquiv.symm rK))) := by
    intro k j
    simp only [fstBits_append, sndBits_append, bitPoint_append, eval_eqPoly_append, twistVal,
      twistInc2D, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j' _ => by ring
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, hterm, Finset.sum_add_distrib]
  congr 1
  · rw [eval_multilinearExtension_eq_sum_eqPoly]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, sum_eval_eqPoly_bitPoint, mul_one]
  · conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    have hlt : ∑ j : CycleIdx t, ltIndicator j' j * eval (bitPoint (R := F) j) (eqPoly rJ) =
        eval (bitPoint (R := F) j') (ltPoly rJ) := by
      rw [eval_ltPoly_eq_mle, eval_multilinearExtension_curry_left,
        eval_multilinearExtension_eq_sum_eqPoly]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [fstBits_append, sndBits_append, eval_multilinearExtension]
    have hwa : ∑ k : Fin (d * c) → Bool,
        tensorAddr wa (block k) j' * eval (bitPoint (R := F) k) (eqPoly (blocksEquiv.symm rK)) =
        ∏ i : Fin d, eval (Fin.append (rK i) (bitPoint (R := F) j'))
          (multilinearExtension fun z : BitString (c + t) => wa i (fstBits z) (sndBits z)) := by
      rw [← eval_multilinearExtension_eq_sum_eqPoly, eval_mle_tensorAddr_at_cycle]
      exact Finset.prod_congr rfl fun i _ => by
        rw [eval_multilinearExtension_curry_left, eval_multilinearExtension]
        simp only [fstBits_append, sndBits_append]
    rw [← hlt, ← hwa, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul, Finset.sum_mul]

end TwistAlgebra

/-! ### Section 3: 4-Stage Twist Read-Write Checking and `Val`-Evaluation Core (`twistRWValCore`) -/

section TwistRWValCore

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d c t : ℕ}

private def addrPart {α : Type*} {m n : ℕ} (z : Fin (m + n) → α) : Fin m → α :=
  fun i => z (Fin.castAdd n i)

private def cyclePart {α : Type*} {m n : ℕ} (z : Fin (m + n) → α) : Fin n → α :=
  fun j => z (Fin.natAdd m j)

private lemma addrPart_append {α : Type*} {m n : ℕ} (x : Fin m → α) (y : Fin n → α) :
    addrPart (Fin.append x y) = x :=
  funext fun i => Fin.append_left x y i

private lemma cyclePart_append {α : Type*} {m n : ℕ} (x : Fin m → α) (y : Fin n → α) :
    cyclePart (Fin.append x y) = y :=
  funext fun j => Fin.append_right x y j

private lemma append_addrPart_cyclePart {α : Type*} {m n : ℕ} (z : Fin (m + n) → α) :
    Fin.append (addrPart z) (cyclePart z) = z :=
  funext fun idx => Fin.addCases (fun i => Fin.append_left _ _ i)
    (fun j => Fin.append_right _ _ j) idx

private structure TwistRWParam (F : Type) (d c t : ℕ) where
  inst : TwistInstance F d c t
  gamma : F
  cyclePoint : Fin t → F

/-- Prover message in Stage 3 of `twistRWValCore`: claimed evaluations of `Val̃`, `inc̃`, `rã_i`,
and `wã_i` at the Read-Write sumcheck end point `(rK', rJ')`. -/
structure TwistSplitMsg (F : Type) (d : ℕ) where
  /-- Claimed virtual memory evaluation `Val̃(rK', rJ')`. -/
  vVal : F
  /-- Claimed increment evaluation `inc̃(rJ')`. -/
  vInc : F
  /-- Claimed read-address chunk evaluations `rã_i(rK'_i, rJ')`. -/
  vRa : Fin d → F
  /-- Claimed write-address chunk evaluations `wã_i(rK'_i, rJ')`. -/
  vWa : Fin d → F

/-- Parameters carried into the Twist `Val`-evaluation sumcheck and final oracle check. -/
structure TwistValParam (F : Type) (d c t : ℕ) where
  /-- Address evaluation point `rK' ∈ F^(d*c)` from the Read-Write sumcheck. -/
  addrPoint : Fin (d * c) → F
  /-- Cycle evaluation point `rJ' ∈ F^t` from the Read-Write sumcheck. -/
  cyclePoint : Fin t → F
  /-- Claimed increment evaluation `inc̃(rJ')` verified against the Round-0 oracle. -/
  vInc : F
  /-- Claimed read-address chunk evaluations `rã_i(rK'_i, rJ')`. -/
  vRa : Fin d → F
  /-- Claimed write-address chunk evaluations `wã_i(rK'_i, rJ')`. -/
  vWa : Fin d → F

private abbrev twistBatchSpec (F : Type) (t : ℕ) : Spec :=
  [.verifier F, .verifier (Fin t → F)]

private abbrev twistValSplitSpec (F : Type) (d : ℕ) : Spec :=
  [.prover (TwistSplitMsg F d) (OracleInterface.full (TwistSplitMsg F d))]

/-- Complete round specification of `twistRWValCore`: batching challenges, `(d*c + t)`-round
Read-Write sumcheck, split message, and `t`-round `Val`-evaluation sumcheck. -/
abbrev twistRWValSpec (F : Type) [Semiring F] (d c t : ℕ) : Spec :=
  ([.verifier F, .verifier (Fin t → F)] ++ iterSpec (fun _ => Sumcheck.roundSpec F) (d * c + t)) ++
    ([.prover (TwistSplitMsg F d) (OracleInterface.full (TwistSplitMsg F d))] ++
      iterSpec (fun _ => Sumcheck.roundSpec F) t)

private abbrev TwistRWStart (F : Type) (d c t : ℕ) : Type :=
  Σ _ : TwistRWParam F d c t, Sumcheck.Claim F 0

private abbrev TwistRWMid (F : Type) (d c t : ℕ) : Type :=
  Σ _ : TwistRWParam F d c t, Sumcheck.Claim F (d * c + t)

private abbrev TwistValStart (F : Type) (d c t : ℕ) : Type :=
  Σ _ : TwistValParam F d c t, Sumcheck.Claim F 0

/-- Output statement of `twistRWValCore`: carried split claims and final `Val`-evaluation sumcheck
claim at `rJ'' : Fin t → F`. -/
abbrev TwistRWValEnd (F : Type) (d c t : ℕ) : Type :=
  Σ _ : TwistValParam F d c t, Sumcheck.Claim F t

private def chunkToJointVar (d c t : ℕ) (i : Fin d) (v : Fin (c + t)) : Fin (d * c + t) :=
  Fin.addCases (fun m => Fin.castAdd t (finProdFinEquiv (i, m))) (fun j => Fin.natAdd (d * c) j) v

private lemma chunkToJointVar_injective (d c t : ℕ) (i : Fin d) :
    Function.Injective (chunkToJointVar d c t i) := by
  intro v₁ v₂ h
  refine Fin.addCases (fun m₁ => Fin.addCases (fun m₂ => ?_) (fun j₂ => ?_) v₂)
    (fun j₁ => Fin.addCases (fun m₂ => ?_) (fun j₂ => ?_) v₂) v₁ h
  · intro heq
    simp only [chunkToJointVar, Fin.addCases_left] at heq
    have hp := finProdFinEquiv.injective (Fin.castAdd_injective (d * c) t heq)
    exact congrArg (Fin.castAdd t) (Prod.mk.inj hp).2
  · intro heq
    simp only [chunkToJointVar, Fin.addCases_left, Fin.addCases_right] at heq
    grind
  · intro heq
    simp only [chunkToJointVar, Fin.addCases_left, Fin.addCases_right] at heq
    grind
  · intro heq
    simp only [chunkToJointVar, Fin.addCases_right] at heq
    exact congrArg (Fin.natAdd c) (Fin.natAdd_injective t (d * c) heq)

omit [Fintype F] [DecidableEq F] in
private lemma eval_rename_chunkToJointVar (p : MvPolynomial (Fin (c + t)) F) (i : Fin d)
    (z : Fin (d * c + t) → F) :
    eval z (rename (chunkToJointVar d c t i) p) =
      eval (Fin.append (block (addrPart z) i) (cyclePart z)) p := by
  rw [eval_rename]
  refine congrArg (fun g => eval g p) ?_
  funext v
  refine Fin.addCases (fun m => ?_) (fun j => ?_) v <;>
    simp [chunkToJointVar, block, addrPart, cyclePart, Fin.append_left, Fin.append_right]

omit [Fintype F] [DecidableEq F] in
private lemma degreeOf_rename_inj_le {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (p : MvPolynomial α F) (k : ℕ)
    (hp : ∀ a, p.degreeOf a ≤ k) (b : β) :
    (rename f p).degreeOf b ≤ k := by
  classical
  by_cases hpre : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hpre
    rw [MvPolynomial.degreeOf_rename_of_injective hf]
    exact hp a
  · rw [MvPolynomial.degreeOf, MvPolynomial.degrees_rename_of_injective hf,
      Multiset.count_eq_zero.mpr (by
        simpa [Multiset.mem_map] using fun a _ => not_exists.mp hpre a)]
    exact Nat.zero_le k

private noncomputable def twistRWPoly (tbl : TwistOracleTable F d c t)
    (param : TwistRWParam F d c t) : MvPolynomial (Fin (d * c + t)) F :=
  let eqR := rename (Fin.natAdd (d * c)) (eqPoly param.cyclePoint)
  let raProd := ∏ i : Fin d, rename (chunkToJointVar d c t i)
    (multilinearExtension fun z : BitString (c + t) => tbl.ra i (fstBits z) (sndBits z))
  let waProd := ∏ i : Fin d, rename (chunkToJointVar d c t i)
    (multilinearExtension fun z : BitString (c + t) => tbl.wa i (fstBits z) (sndBits z))
  let valMle := multilinearExtension fun z : BitString (d * c + t) =>
    twistVal param.inst.initVal tbl.wa tbl.inc (block (fstBits z)) (sndBits z)
  let incR := rename (Fin.natAdd (d * c)) (multilinearExtension tbl.inc)
  eqR * (raProd * valMle + C param.gamma * (waProd * (valMle + incR)))

private noncomputable def twistValPoly (tbl : TwistOracleTable F d c t)
    (param : TwistValParam F d c t) : MvPolynomial (Fin t) F :=
  ltPoly param.cyclePoint * multilinearExtension tbl.inc *
    ∏ i : Fin d, multilinearExtension fun j' =>
      eval (block param.addrPoint i) (multilinearExtension fun ki => tbl.wa i ki j')

/-- Final oracle evaluation target of `twistRWValCore`: matches the Stage-3 split claims at
`(rK', rJ')` and the Stage-4 `Val`-evaluation claim at `(rK', rJ'')`. -/
@[expose] noncomputable def twistRWValTarget (tbl : TwistOracleTable F d c t)
    (out : TwistRWValEnd F d c t) : Prop :=
  let ⟨param, claim⟩ := out
  eval param.cyclePoint (multilinearExtension tbl.inc) = param.vInc ∧
    (∀ i : Fin d, eval (Fin.append (block param.addrPoint i) param.cyclePoint)
      (multilinearExtension fun z : BitString (c + t) => tbl.ra i (fstBits z) (sndBits z)) =
        param.vRa i) ∧
    (∀ i : Fin d, eval (Fin.append (block param.addrPoint i) param.cyclePoint)
      (multilinearExtension fun z : BitString (c + t) => tbl.wa i (fstBits z) (sndBits z)) =
        param.vWa i) ∧
    eval claim.challenges (ltPoly param.cyclePoint) *
      eval claim.challenges (multilinearExtension tbl.inc) *
      ∏ i : Fin d, eval (Fin.append (block param.addrPoint i) claim.challenges)
        (multilinearExtension fun z : BitString (c + t) => tbl.wa i (fstBits z) (sndBits z)) =
      claim.value

omit [Fintype F] [DecidableEq F] in
private lemma degreeOf_twistRWPoly_le (tbl : TwistOracleTable F d c t)
    (param : TwistRWParam F d c t) (v : Fin (d * c + t)) :
    (twistRWPoly tbl param).degreeOf v ≤ d + 2 := by
  have heq : (rename (Fin.natAdd (d * c)) (eqPoly param.cyclePoint)).degreeOf v ≤ 1 :=
    degreeOf_rename_inj_le (Fin.natAdd_injective t (d * c)) _ 1 (degreeOf_eqPoly_le_one _) v
  have hinc : (rename (Fin.natAdd (d * c)) (multilinearExtension tbl.inc)).degreeOf v ≤ 1 :=
    degreeOf_rename_inj_le (Fin.natAdd_injective t (d * c)) _ 1
      (degreeOf_multilinearExtension_le_one _) v
  have hval : (multilinearExtension fun z : BitString (d * c + t) =>
      twistVal param.inst.initVal tbl.wa tbl.inc (block (fstBits z)) (sndBits z)).degreeOf v ≤ 1 :=
    degreeOf_multilinearExtension_le_one _ v
  have hprod : ∀ chunks : ChunkTable F d c t,
      (∏ i : Fin d, rename (chunkToJointVar d c t i)
        (multilinearExtension fun z : BitString (c + t) =>
          chunks i (fstBits z) (sndBits z))).degreeOf v ≤ d := fun chunks => by
    refine (MvPolynomial.degreeOf_prod_le v _ _).trans ?_
    calc ∑ i : Fin d, (rename (chunkToJointVar d c t i)
            (multilinearExtension fun z : BitString (c + t) =>
              chunks i (fstBits z) (sndBits z))).degreeOf v
        ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ =>
          degreeOf_rename_inj_le (chunkToJointVar_injective d c t i) _ 1
            (degreeOf_multilinearExtension_le_one _) v
      _ = d := by simp
  have hterm1 : ((∏ i : Fin d, rename (chunkToJointVar d c t i)
        (multilinearExtension fun z : BitString (c + t) => tbl.ra i (fstBits z) (sndBits z))) *
      multilinearExtension fun z : BitString (d * c + t) =>
        twistVal param.inst.initVal tbl.wa tbl.inc (block (fstBits z)) (sndBits z)).degreeOf v ≤
      d + 1 :=
    (degreeOf_mul_le v _ _).trans (by have := hprod tbl.ra; omega)
  have hadd : ((multilinearExtension fun z : BitString (d * c + t) =>
        twistVal param.inst.initVal tbl.wa tbl.inc (block (fstBits z)) (sndBits z)) +
      rename (Fin.natAdd (d * c)) (multilinearExtension tbl.inc)).degreeOf v ≤ 1 :=
    (degreeOf_add_le v _ _).trans (max_le hval hinc)
  have hterm2 : (C param.gamma * ((∏ i : Fin d, rename (chunkToJointVar d c t i)
        (multilinearExtension fun z : BitString (c + t) => tbl.wa i (fstBits z) (sndBits z))) *
      ((multilinearExtension fun z : BitString (d * c + t) =>
          twistVal param.inst.initVal tbl.wa tbl.inc (block (fstBits z)) (sndBits z)) +
        rename (Fin.natAdd (d * c)) (multilinearExtension tbl.inc)))).degreeOf v ≤ d + 1 :=
    (degreeOf_C_mul_le _ _ _).trans ((degreeOf_mul_le v _ _).trans
      (by have := hprod tbl.wa; omega))
  have hsum : (_ + _ : MvPolynomial (Fin (d * c + t)) F).degreeOf v ≤ d + 1 :=
    (degreeOf_add_le v _ _).trans (max_le hterm1 hterm2)
  exact (degreeOf_mul_le v _ _).trans (by omega)

omit [Fintype F] [DecidableEq F] in
private lemma degreeOf_twistValPoly_le (tbl : TwistOracleTable F d c t)
    (param : TwistValParam F d c t) (v : Fin t) :
    (twistValPoly tbl param).degreeOf v ≤ d + 2 := by
  refine (degreeOf_mul_le v _ _).trans ?_
  have h1 : (ltPoly param.cyclePoint * multilinearExtension tbl.inc).degreeOf v ≤ 2 :=
    (degreeOf_mul_le v _ _).trans
      (Nat.add_le_add (degreeOf_ltPoly_le_one param.cyclePoint v)
        (degreeOf_multilinearExtension_le_one tbl.inc v))
  have h2 : (∏ i : Fin d, multilinearExtension fun j' =>
      eval (block param.addrPoint i)
        (multilinearExtension fun ki => tbl.wa i ki j')).degreeOf v ≤ d :=
    (MvPolynomial.degreeOf_prod_le v _ _).trans
      ((Finset.sum_le_card_nsmul Finset.univ _ 1 fun i _ =>
        degreeOf_multilinearExtension_le_one _ v).trans (by simp))
  omega

omit [Fintype F] [DecidableEq F] in
private lemma eval_twistRWPoly_eq (tbl : TwistOracleTable F d c t)
    (param : TwistRWParam F d c t) (z : Fin (d * c + t) → F) :
    eval z (twistRWPoly tbl param) =
      eval (cyclePart z) (eqPoly param.cyclePoint) *
        ((∏ i : Fin d, eval (Fin.append (block (addrPart z) i) (cyclePart z))
            (multilinearExtension fun w : BitString (c + t) => tbl.ra i (fstBits w) (sndBits w))) *
          eval z (multilinearExtension fun w : BitString (d * c + t) =>
            twistVal param.inst.initVal tbl.wa tbl.inc (block (fstBits w)) (sndBits w)) +
        param.gamma *
          ((∏ i : Fin d, eval (Fin.append (block (addrPart z) i) (cyclePart z))
              (multilinearExtension fun w : BitString (c + t) =>
                tbl.wa i (fstBits w) (sndBits w))) *
            (eval z (multilinearExtension fun w : BitString (d * c + t) =>
              twistVal param.inst.initVal tbl.wa tbl.inc (block (fstBits w)) (sndBits w)) +
              eval (cyclePart z) (multilinearExtension tbl.inc)))) := by
  simp only [twistRWPoly, map_mul, map_add, map_prod, eval_C, eval_rename_chunkToJointVar]
  have hnat (p : MvPolynomial (Fin t) F) :
      eval z (rename (Fin.natAdd (d * c)) p) = eval (cyclePart z) p := by
    rw [eval_rename]; rfl
  rw [hnat, hnat]

private def twistBatchResid (inst : TwistInstance F d c t) (tbl : TwistOracleTable F d c t)
    (γ : F) (j : CycleIdx t) : F :=
  ((∑ k : AddrIdx d c, tensorAddr tbl.ra k j * twistVal inst.initVal tbl.wa tbl.inc k j) -
      inst.rv j) +
    γ * ((∑ k : AddrIdx d c, tensorAddr tbl.wa k j *
        (twistVal inst.initVal tbl.wa tbl.inc k j + tbl.inc j)) - inst.wv j)

omit [Fintype F] [DecidableEq F] in
private lemma partialSum_twistRWPoly_sub (tbl : TwistOracleTable F d c t)
    (param : TwistRWParam F d c t) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (twistRWPoly tbl param) r0 -
        (eval param.cyclePoint (multilinearExtension param.inst.rv) +
          param.gamma * eval param.cyclePoint (multilinearExtension param.inst.wv)) =
      eval param.cyclePoint
        (multilinearExtension (twistBatchResid param.inst tbl param.gamma)) := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
    ← (Fin.appendEquiv (d * c) t (α := Bool)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hsum :
      ∑ j : CycleIdx t, ∑ k : Fin (d * c) → Bool,
          eval (bitPoint (R := F) (Fin.append k j)) (twistRWPoly tbl param) =
        ∑ j : CycleIdx t,
          eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) *
            ((∑ k : AddrIdx d c, tensorAddr tbl.ra k j *
                twistVal param.inst.initVal tbl.wa tbl.inc k j) +
              param.gamma * (∑ k : AddrIdx d c, tensorAddr tbl.wa k j *
                (twistVal param.inst.initVal tbl.wa tbl.inc k j + tbl.inc j))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (blocksEquiv (α := Bool) (m := d) (k := c)).symm.sum_comp]
    have hpt : ∀ k : AddrIdx d c,
        eval (bitPoint (R := F) (Fin.append (blocksEquiv.symm k) j)) (twistRWPoly tbl param) =
          eval (bitPoint (R := F) j) (eqPoly param.cyclePoint) *
            (tensorAddr tbl.ra k j * twistVal param.inst.initVal tbl.wa tbl.inc k j +
              param.gamma * (tensorAddr tbl.wa k j *
                (twistVal param.inst.initVal tbl.wa tbl.inc k j + tbl.inc j))) := by
      intro k
      rw [eval_twistRWPoly_eq]
      have hleft : addrPart (bitPoint (R := F) (Fin.append (blocksEquiv.symm k) j)) =
          bitPoint (R := F) (blocksEquiv.symm k) := by
        rw [bitPoint_append, addrPart_append]
      have hright : cyclePart (bitPoint (R := F) (Fin.append (blocksEquiv.symm k) j)) =
          bitPoint (R := F) j := by
        rw [bitPoint_append, cyclePart_append]
      rw [hleft, hright, bitPoint_blocksEquiv_symm]
      have hchunk : ∀ chunks : ChunkTable F d c t, ∀ i : Fin d,
          eval (Fin.append (bitPoint (R := F) (k i)) (bitPoint (R := F) j))
            (multilinearExtension fun z : BitString (c + t) => chunks i (fstBits z) (sndBits z)) =
            chunks i (k i) j := fun chunks i => by
        rw [← bitPoint_append, eval_multilinearExtension, fstBits_append, sndBits_append]
      simp only [block_blocksEquiv_symm, hchunk, eval_multilinearExtension, fstBits_append,
        sndBits_append, tensorAddr]
    simp only [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk] at hsum ⊢
  rw [hsum, eval_multilinearExtension_eq_sum_eqPoly, eval_multilinearExtension_eq_sum_eqPoly,
    eval_multilinearExtension_eq_sum_eqPoly, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [twistBatchResid]
  ring

omit [Fintype F] [DecidableEq F] in
private lemma partialSum_twistValPoly_zero (tbl : TwistOracleTable F d c t)
    (initVal : AddrIdx d c → F) (param : TwistValParam F d c t) (r0 : Fin 0 → F) :
    Sumcheck.partialSum (twistValPoly tbl param) r0 =
      eval (Fin.append param.addrPoint param.cyclePoint)
          (multilinearExtension fun z : BitString (d * c + t) =>
            twistVal initVal tbl.wa tbl.inc (block (fstBits z)) (sndBits z)) -
        eval param.addrPoint (multilinearExtension fun k => initVal (block k)) := by
  rw [Subsingleton.elim r0 Fin.elim0, Sumcheck.partialSum_zero_eq_sum]
  have hpt : param.addrPoint = blocksEquiv.symm (block param.addrPoint) :=
    (blocksEquiv_symm_block param.addrPoint).symm
  rw [hpt, eval_mle_twistVal_eq_sum_cycle, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [twistValPoly, map_mul, map_prod, eval_multilinearExtension]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_multilinearExtension_curry_left, eval_multilinearExtension]
  simp only [fstBits_append, sndBits_append]

omit [Fintype F] [DecidableEq F] in
private lemma eval_twistValPoly_eq (tbl : TwistOracleTable F d c t)
    (param : TwistValParam F d c t) (rJ'' : Fin t → F) :
    eval rJ'' (twistValPoly tbl param) =
      eval rJ'' (ltPoly param.cyclePoint) * eval rJ'' (multilinearExtension tbl.inc) *
        ∏ i : Fin d, eval (Fin.append (block param.addrPoint i) rJ'')
          (multilinearExtension fun z : BitString (c + t) => tbl.wa i (fstBits z) (sndBits z)) := by
  simp only [twistValPoly, map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_multilinearExtension_curry_left]
  simp only [fstBits_append, sndBits_append]

private noncomputable def twistBatchStep (F : Type) [Field F] [Fintype F] (d c t : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (twistBatchSpec F t)
      (TwistInstance F d c t) Unit (TwistRWStart F d c t) Unit where
  prover inst _ :=
    pure (show F → ProbOracleComp OracleSpec.empty
        ((Fin t → F) → ProbOracleComp OracleSpec.empty (TwistRWStart F d c t × Unit)) from
      fun γ => pure fun rJ =>
        let claimVal := eval rJ (multilinearExtension inst.rv) +
          γ * eval rJ (multilinearExtension inst.wv)
        pure (⟨⟨inst, γ, rJ⟩, ⟨Fin.elim0, claimVal⟩⟩, ()))
  verifier :=
    { samplers := (ProbComp.uniform F, ProbComp.uniform (Fin t → F), ())
      decide := fun inst ⟨(γ : F), rJ, _⟩ =>
        let claimVal := eval rJ (multilinearExtension inst.rv) +
          γ * eval rJ (multilinearExtension inst.wv)
        pure (some ⟨⟨inst, γ, rJ⟩, ⟨Fin.elim0, claimVal⟩⟩) }

omit [DecidableEq F] in
private theorem twistBatchStep_complete (tbl : TwistOracleTable F d c t) :
    (twistBatchStep F d c t).Complete World.plain
      (fun inst _ => TwistReadConsistent inst tbl ∧ TwistWriteConsistent inst tbl)
      (fun x _ => x.2 ∈ language (Sumcheck.rel (twistRWPoly tbl x.1) 0)) 0 := by
  intro inst _ ⟨hread, hwrite⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [twistBatchStep, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun γ =>
    Probability.PMF.tsum_mul_le_of_forall_le _ fun rJ => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ⟨(), ?_⟩⟩
  change Sumcheck.partialSum (twistRWPoly tbl ⟨inst, γ, rJ⟩) Fin.elim0 =
    eval rJ (multilinearExtension inst.rv) + γ * eval rJ (multilinearExtension inst.wv)
  rw [← sub_eq_zero, partialSum_twistRWPoly_sub]
  rw [(multilinearExtension_eq_zero_iff _).mpr fun j => by
    simp [twistBatchResid, ← hread j, ← hwrite j], map_zero]

omit [DecidableEq F] in
private lemma toOuterMeasure_affine_eq_zero_le (a b : F) (hne : a ≠ 0 ∨ b ≠ 0) :
    (ProbComp.eval (ProbComp.uniform F)).toOuterMeasure {γ : F | a + γ * b = 0} ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hne.resolve_right (not_not.mpr hb)
    have hemp : {γ : F | a + γ * b = 0} = ∅ := Set.ext fun γ => by simp [hb, ha]
    simp [hemp]
  · have hsub : {γ : F | a + γ * b = 0} = {-(a * b⁻¹)} := Set.ext fun γ => by
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => by rw [← mul_inv_cancel_right₀ hb γ, eq_neg_of_add_eq_zero_right h, neg_mul],
        fun h => by rw [h, neg_mul, inv_mul_cancel_right₀ hb, add_neg_cancel]⟩
    rw [hsub, ProbComp.eval_uniform, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, one_div]

omit [DecidableEq F] in
private theorem twistBatchStep_rbrSound (tbl : TwistOracleTable F d c t) :
    (twistBatchStep F d c t).verifier.RbrSound
      {inst | TwistReadConsistent inst tbl ∧ TwistWriteConsistent inst tbl}
      {x | x.2 ∈ language (Sumcheck.rel (twistRWPoly tbl x.1) 0)}
      (1 / (Fintype.card F : ℝ≥0∞), (t : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun inst p => match p with
    | none => TwistReadConsistent inst tbl ∧ TwistWriteConsistent inst tbl
    | some (γ, none) => ∀ j, twistBatchResid inst tbl γ j = 0
    | some (γ, some (rJ, _)) =>
        Sumcheck.partialSum (twistRWPoly tbl ⟨inst, γ, rJ⟩) Fin.elim0 =
          eval rJ (multilinearExtension inst.rv) + γ * eval rJ (multilinearExtension inst.wv),
    fun _ hnr h => hnr h, fun inst =>
      ⟨fun hnr => ?_, fun γ => ⟨fun hS => ?_, fun rJ hS ⟨y, hy, hout⟩ => ?_⟩⟩⟩
  · have hex : ∃ j₀,
        (∑ k : AddrIdx d c, tensorAddr tbl.ra k j₀ *
            twistVal inst.initVal tbl.wa tbl.inc k j₀) - inst.rv j₀ ≠ 0 ∨
        (∑ k : AddrIdx d c, tensorAddr tbl.wa k j₀ *
            (twistVal inst.initVal tbl.wa tbl.inc k j₀ + tbl.inc j₀)) - inst.wv j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnr ⟨fun j => (sub_eq_zero.mp (hall j).1).symm,
        fun j => (sub_eq_zero.mp (hall j).2).symm⟩
    obtain ⟨j₀, hne⟩ := hex
    have hsub : {γ : F | ∀ j, twistBatchResid inst tbl γ j = 0} ⊆
        {γ : F | twistBatchResid inst tbl γ j₀ = 0} := fun _ hγ => hγ j₀
    exact (MeasureTheory.measure_mono hsub).trans (toOuterMeasure_affine_eq_zero_le _ _ hne)
  · have hne : multilinearExtension (twistBatchResid inst tbl γ) ≠ 0 :=
      fun h0 => hS ((multilinearExtension_eq_zero_iff _).mp h0)
    rw [show {rJ : Fin t → F | Sumcheck.partialSum (twistRWPoly tbl ⟨inst, γ, rJ⟩) Fin.elim0 =
          eval rJ (multilinearExtension inst.rv) + γ * eval rJ (multilinearExtension inst.wv)} =
        {rJ | eval rJ (multilinearExtension (twistBatchResid inst tbl γ)) = 0} from
      Set.ext fun rJ => by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sub_eq_zero, partialSum_twistRWPoly_sub]]
    exact Sumcheck.toOuterMeasure_eval_eq_zero_le hne
      ((totalDegree_multilinearExtension_le _).trans_eq (Fintype.card_fin t))
  · obtain rfl := Option.some.inj hout
    exact hS (Exists.elim hy fun _ hrel => hrel)

private noncomputable abbrev twistValSplitAccepts (x : TwistRWMid F d c t)
    (msg : TwistSplitMsg F d) : Prop :=
  let ⟨param, claim⟩ := x
  claim.value =
    eval (cyclePart claim.challenges) (eqPoly param.cyclePoint) *
      ((∏ i : Fin d, msg.vRa i) * msg.vVal +
        param.gamma * ((∏ i : Fin d, msg.vWa i) * (msg.vVal + msg.vInc)))

private noncomputable def mkTwistValStart (x : TwistRWMid F d c t)
    (msg : TwistSplitMsg F d) : TwistValStart F d c t :=
  let ⟨param, claim⟩ := x
  let rK' := addrPart claim.challenges
  let rJ' := cyclePart claim.challenges
  let initEval := eval rK' (multilinearExtension fun k => param.inst.initVal (block k))
  ⟨⟨rK', rJ', msg.vInc, msg.vRa, msg.vWa⟩, ⟨Fin.elim0, msg.vVal - initEval⟩⟩

private noncomputable def honestTwistSplitMsg (tbl : TwistOracleTable F d c t)
    (x : TwistRWMid F d c t) : TwistSplitMsg F d :=
  let ⟨param, claim⟩ := x
  let rK' := addrPart claim.challenges
  let rJ' := cyclePart claim.challenges
  { vVal := eval claim.challenges (multilinearExtension fun z : BitString (d * c + t) =>
      twistVal param.inst.initVal tbl.wa tbl.inc (block (fstBits z)) (sndBits z))
    vInc := eval rJ' (multilinearExtension tbl.inc)
    vRa := fun i => eval (Fin.append (block rK' i) rJ')
      (multilinearExtension fun z : BitString (c + t) => tbl.ra i (fstBits z) (sndBits z))
    vWa := fun i => eval (Fin.append (block rK' i) rJ')
      (multilinearExtension fun z : BitString (c + t) => tbl.wa i (fstBits z) (sndBits z)) }

private noncomputable def twistValSplitVerifier (F : Type) [Field F] [DecidableEq F]
    (d c t : ℕ) :
    Verifier OracleSpec.empty (twistValSplitSpec F d)
      (TwistRWMid F d c t) (TwistValStart F d c t) where
  samplers := ()
  decide := fun x _ => do
    let msg ← OracleComp.query
      (spec := OracleSpec.empty ⊕ₒ msgSpec (twistValSplitSpec F d)) (.inr (.inl ()))
    return if twistValSplitAccepts x msg then some (mkTwistValStart x msg) else none

private noncomputable def twistValSplitStep (tbl : TwistOracleTable F d c t) :
    Reduction OracleSpec.empty OracleSpec.empty (twistValSplitSpec F d)
      (TwistRWMid F d c t) Unit (TwistValStart F d c t) Unit where
  prover x _ :=
    let msg := honestTwistSplitMsg tbl x
    pure (show ProbOracleComp OracleSpec.empty
        (TwistSplitMsg F d × (TwistValStart F d c t × Unit)) from
      pure (msg, (mkTwistValStart x msg, ())))
  verifier := twistValSplitVerifier F d c t

private noncomputable def twistSplitChecks (tbl : TwistOracleTable F d c t)
    (param : TwistValParam F d c t) : Prop :=
  eval param.cyclePoint (multilinearExtension tbl.inc) = param.vInc ∧
    (∀ i : Fin d, eval (Fin.append (block param.addrPoint i) param.cyclePoint)
      (multilinearExtension fun z : BitString (c + t) => tbl.ra i (fstBits z) (sndBits z)) =
        param.vRa i) ∧
    (∀ i : Fin d, eval (Fin.append (block param.addrPoint i) param.cyclePoint)
      (multilinearExtension fun z : BitString (c + t) => tbl.wa i (fstBits z) (sndBits z)) =
        param.vWa i)

private noncomputable def twistValStartRel (tbl : TwistOracleTable F d c t)
    (y : TwistValStart F d c t) : Prop :=
  twistSplitChecks tbl y.1 ∧ y.2 ∈ language (Sumcheck.rel (twistValPoly tbl y.1) 0)

omit [Fintype F] in
private theorem twistValSplitStep_complete (tbl : TwistOracleTable F d c t) :
    (twistValSplitStep tbl).Complete World.plain
      (fun x _ => x.2 ∈ language (Sumcheck.rel (twistRWPoly tbl x.1) (d * c + t)))
      (fun y _ => twistValStartRel tbl y) 0 := by
  rintro ⟨param, claim⟩ _ ⟨_, hrel⟩
  rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_twistRWPoly_eq] at hrel
  have hacc : twistValSplitAccepts ⟨param, claim⟩ (honestTwistSplitMsg tbl ⟨param, claim⟩) :=
    hrel.symm
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [twistValSplitStep, twistValSplitVerifier, runStrategy, plainLaw_bind,
    plainLaw_pure, PMF.pure_bind]
  refine le_of_eq <| (PMF.toOuterMeasure_pure_apply _ _).trans <|
    ite_eq_right fun h => h ⟨ite_eq_left hacc, ⟨⟨rfl, fun _ => rfl, fun _ => rfl⟩, ⟨(), ?_⟩⟩⟩
  dsimp only [mkTwistValStart, honestTwistSplitMsg, Sumcheck.rel]
  rw [partialSum_twistValPoly_zero tbl param.inst.initVal, append_addrPart_cyclePart]

omit [Fintype F] in
private theorem twistValSplitStep_rbrSound (tbl : TwistOracleTable F d c t) :
    (twistValSplitVerifier F d c t).RbrSound
      {x | x.2 ∈ language (Sumcheck.rel (twistRWPoly tbl x.1) (d * c + t))}
      {y | twistValStartRel tbl y} () := by
  refine ⟨fun x _ => x.2 ∈ language (Sumcheck.rel (twistRWPoly tbl x.1) (d * c + t)),
    fun _ hx h => hx h, fun ⟨param, claim⟩ => ⟨fun hS _ h => hS h, fun msg hS ⟨y, hy, hout⟩ => ?_⟩⟩
  change (if twistValSplitAccepts ⟨param, claim⟩ msg
      then some (mkTwistValStart ⟨param, claim⟩ msg) else none) = some y at hout
  split_ifs at hout with hacc
  obtain rfl := Option.some.inj hout
  obtain ⟨⟨hInc, hRa, hWa⟩, ⟨_, hVal⟩⟩ := hy
  rw [Sumcheck.rel, partialSum_twistValPoly_zero tbl param.inst.initVal] at hVal
  dsimp only [mkTwistValStart] at hInc hRa hWa hVal
  rw [append_addrPart_cyclePart] at hVal
  refine hS ⟨(), ?_⟩
  rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_twistRWPoly_eq, sub_left_inj.mp hVal, hInc]
  simpa only [hRa, hWa] using hacc.symm

/-- Witness-independent verifier for `twistRWValCore`. -/
noncomputable def twistRWValCoreVerifier (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (d c t : ℕ) :
    Verifier OracleSpec.empty (twistRWValSpec F d c t)
      (TwistInstance F d c t) (TwistRWValEnd F d c t) :=
  ((twistBatchStep F d c t).verifier.append
    (Sumcheck.bundleVerifier F (TwistRWParam F d c t) (d + 2) (d * c + t))).append
    ((twistValSplitVerifier F d c t).append
      (Sumcheck.bundleVerifier F (TwistValParam F d c t) (d + 2) t))

/-- 4-stage Twist Read-Write Checking and `Val`-Evaluation core reduction. -/
noncomputable def twistRWValCore (tbl : TwistOracleTable F d c t) :
    Reduction OracleSpec.empty OracleSpec.empty (twistRWValSpec F d c t)
      (TwistInstance F d c t) Unit (TwistRWValEnd F d c t) Unit :=
  ((twistBatchStep F d c t).append
    (Sumcheck.bundleRounds (d + 2) (twistRWPoly tbl) (d * c + t))).append
    ((twistValSplitStep tbl).append
      (Sumcheck.bundleRounds (d + 2) (twistValPoly tbl) t))

/-- The verifier of `twistRWValCore tbl` is identically `twistRWValCoreVerifier F d c t`. -/
theorem twistRWValCore_verifier_eq (tbl : TwistOracleTable F d c t) :
    (twistRWValCore tbl).verifier = twistRWValCoreVerifier F d c t := by
  simp only [twistRWValCore, twistRWValCoreVerifier, Reduction.append, twistValSplitStep,
    Sumcheck.bundleRounds_verifier]

/-- Per-challenge round-by-round soundness error profile of `twistRWValCore`. -/
noncomputable def twistRWValCoreRbrError (F : Type) [Field F] [Fintype F]
    (d c t : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (twistRWValSpec F d c t) :=
  PerChallenge.append _ _
    (PerChallenge.append _ _
      (1 / (Fintype.card F : ℝ≥0∞), (t : ℝ≥0∞) / Fintype.card F, ())
      (PerChallenge.iterate (fun _ => (((d + 2 : ℕ) : ℝ≥0∞) / Fintype.card F, ())) (d * c + t)))
    (PerChallenge.append _ _ ()
      (PerChallenge.iterate (fun _ => (((d + 2 : ℕ) : ℝ≥0∞) / Fintype.card F, ())) t))

omit [DecidableEq F] in
/-- Total per-challenge soundness error of `twistRWValCore`:
`((d + 2) * (d * c) + (2 * d + 5) * t + 1) / |F|`. -/
theorem sum_twistRWValCoreRbrError :
    PerChallenge.sum (twistRWValSpec F d c t) (twistRWValCoreRbrError F d c t) =
      (((d + 2) * (d * c) + (2 * d + 5) * t + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [twistRWValCoreRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv]
  ring

private lemma twistValBundle_param_eq {y : TwistValStart F d c t}
    {τ : Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) t)}
    {param' : TwistValParam F d c t} {claim' : Sumcheck.Claim F t}
    (hout : (Sumcheck.bundleVerifier F (TwistValParam F d c t) (d + 2) t).outputOn y τ =
      some ⟨param', claim'⟩) :
    param' = y.1 := by
  rw [Sumcheck.bundleVerifier, Verifier.outputOn_bundle, Option.map_eq_some_iff] at hout
  obtain ⟨_, _, hmk⟩ := hout
  exact (Sigma.mk.inj hmk).1.symm

private theorem twistValStage_complete (tbl : TwistOracleTable F d c t) :
    (Sumcheck.bundleRounds (d + 2) (twistValPoly tbl) t).Complete World.plain
      (fun y _ => twistValStartRel tbl y)
      (fun out _ => twistRWValTarget tbl out) 0 := by
  have hsc := Sumcheck.bundleRounds_complete (d + 2) (le_rfl (a := t)) (twistValPoly tbl)
    (degreeOf_twistValPoly_le tbl)
  intro y w ⟨⟨hInc, hRa, hWa⟩, hcl⟩
  have hrun := hsc y w hcl
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hrun ⊢
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) hrun
  rintro ⟨τ, ⟨param', claim'⟩, _⟩ hr ⟨hout, ⟨_, hrel⟩⟩
  have hparam : param' = y.1 := by
    rw [Sumcheck.bundleRounds_verifier] at hout
    exact twistValBundle_param_eq hout
  subst hparam
  rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_twistValPoly_eq] at hrel
  exact hr ⟨hout, hInc, hRa, hWa, hrel⟩

private theorem twistValStage_rbrSound (tbl : TwistOracleTable F d c t) :
    (Sumcheck.bundleVerifier F (TwistValParam F d c t) (d + 2) t).RbrSound
      {y | twistValStartRel tbl y}
      {out | twistRWValTarget tbl out}
      (PerChallenge.iterate (fun _ => (((d + 2 : ℕ) : ℝ≥0∞) / Fintype.card F, ())) t) := by
  have hsc := Sumcheck.bundleRounds_rbrSound (d + 2) (le_rfl (a := t)) (twistValPoly tbl)
    (degreeOf_twistValPoly_le tbl)
  rw [Sumcheck.bundleRounds_verifier] at hsc
  obtain ⟨S, hinit, hround⟩ := hsc
  refine ⟨fun y p => twistSplitChecks tbl y.1 ∧ S y p,
    fun y hy ⟨hchk, hS⟩ => hinit y (fun hcl => hy ⟨hchk, hcl⟩) hS, fun y => ?_⟩
  by_cases hpre : twistSplitChecks tbl y.1
  · refine RbrFrom.congr (fun p => by simp [hpre]) (fun _ => Iff.rfl)
      (RbrFrom.mono_wins ?_ (hround y))
    rintro τ ⟨⟨param', claim'⟩, ⟨_, _, _, hval⟩, hout⟩
    obtain rfl := twistValBundle_param_eq hout
    refine ⟨⟨y.1, claim'⟩, ⟨(), ?_⟩, hout⟩
    rw [Sumcheck.rel, Sumcheck.partialSum_self, eval_twistValPoly_eq]
    exact hval
  · refine RbrFrom.congr (fun _ => by simp [hpre]) (fun τ => ?_) (rbrFrom_false _ _ _)
    refine ⟨False.elim, fun ⟨⟨param', claim'⟩, ⟨h1, h2, h3, _⟩, hout⟩ => ?_⟩
    obtain rfl := twistValBundle_param_eq hout
    exact hpre ⟨h1, h2, h3⟩

/-- Perfect completeness of `twistRWValCore`. -/
theorem twistRWValCore_complete (tbl : TwistOracleTable F d c t) :
    (twistRWValCore tbl).Complete World.plain
      (fun inst _ => TwistReadConsistent inst tbl ∧ TwistWriteConsistent inst tbl)
      (fun out _ => twistRWValTarget tbl out) 0 := by
  have h2 := Sumcheck.bundleRounds_complete (d + 2) (le_rfl (a := d * c + t)) (twistRWPoly tbl)
    (degreeOf_twistRWPoly_le tbl)
  unfold twistRWValCore
  simpa only [add_zero] using
    ((twistBatchStep_complete tbl).append h2).append
      ((twistValSplitStep_complete tbl).append (twistValStage_complete tbl))

/-- Round-by-round soundness of `twistRWValCoreVerifier F d c t`. -/
theorem twistRWValCore_rbrSound (tbl : TwistOracleTable F d c t) :
    (twistRWValCoreVerifier F d c t).RbrSound
      {inst | TwistReadConsistent inst tbl ∧ TwistWriteConsistent inst tbl}
      {out | twistRWValTarget tbl out}
      (twistRWValCoreRbrError F d c t) := by
  have h2 := Sumcheck.bundleRounds_rbrSound (d + 2) (le_rfl (a := d * c + t)) (twistRWPoly tbl)
    (degreeOf_twistRWPoly_le tbl)
  rw [Sumcheck.bundleRounds_verifier] at h2
  exact ((twistBatchStep_rbrSound tbl).append h2).append
    ((twistValSplitStep_rbrSound tbl).append (twistValStage_rbrSound tbl))

end TwistRWValCore

end Cslib.Crypto.Protocols.TwistShout
