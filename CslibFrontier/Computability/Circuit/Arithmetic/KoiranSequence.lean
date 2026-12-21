/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Computability.Circuit.Arithmetic.Power
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.CoeffNormBound
import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Koiran's Zero-Avoiding Integer Sequence and Arithmetic Circuits

This module formalizes Koiran's zero-avoiding integer sequence (doubly exponential for `D ≥ 2`;
stabilizing at `D = 0`) avoiding the zero set of
every nonzero integer polynomial in `k` variables of total degree at most `D` and coefficients
of absolute value strictly less than `2 ^ L`, following [Bürgisser and Cucker][BurgisserCucker2006]
(`arXiv:cs/0312007v1`, Section 4.2, Lemma 4.5 and pp. 16–17, where the sequence is attributed to
Koiran 1997).

We also construct an explicit division-free, input-free arithmetic circuit
`koiranSeqCircuit k L D : Circuit (arithSignature Unit) 0 k` whose sole constant symbol is `1`,
evaluating to `(koiranSeq L D 0, …, koiranSeq L D (k - 1))` over every semiring in at most
`2 + 2 * Nat.log 2 L + 2 * Nat.log 2 (D + 1) + (k - 1) * (2 * Nat.log 2 D + 4)` gates, i.e.,
`O(1 + k log(D + 2) + log(L + 2))` uniformly across all parameters (`O(k log D + log L)` for
`D, L ≥ 2`), reusing `Cslib.Circuits.binaryPowerCircuit`.

Finally, `koiranSeq_mem_of_dense_of_sign_determined` records the quantifier-free sign-determination
step from the proof of Proposition 4.4 of [Bürgisser and Cucker][BurgisserCucker2006]
(`arXiv:cs/0312007v1`, Section 4.2, p. 17; after Koiran 1999, Corollary 1): any Euclidean-dense set
`S ⊆ ℝ^k` determined by the signs of bounded-degree, bounded-coefficient integer polynomials
contains the real image of `koiranSeq L D`. Quantifier elimination for prenex formulas and uniform
Turing-machine circuit generation (the rest of Proposition 4.4) are not formalized here.

## Main definitions

* `Cslib.Circuits.Arithmetic.koiranSeq`: 0-indexed zero-avoiding sequence (doubly exponential
  for `D ≥ 2`; stabilizing at `D = 0`)
  (`koiranSeq L D j` corresponds to `α_{j + 1}` in [BurgisserCucker2006, Lemma 4.5]).
* `Cslib.Circuits.Arithmetic.koiranSeqCircuit`: division-free, input-free arithmetic circuit over
  `arithSignature Unit` (constant `1` only) computing `koiranSeq L D 0, …, koiranSeq L D (k - 1)`.

## Main results

* `Cslib.Circuits.Arithmetic.eval_koiranSeq_ne_zero`: every nonzero integer polynomial in `k`
  variables of total degree at most `D` and coefficients of absolute value `< 2 ^ L` is nonzero at
  `koiranSeq L D` ([BurgisserCucker2006, Lemma 4.5]).
* `Cslib.Circuits.Arithmetic.eval_koiranSeqCircuit`,
  `Cslib.Circuits.Arithmetic.size_koiranSeqCircuit_le`: exact evaluation over any semiring and
  `O(1 + k log(D + 2) + log(L + 2))` gate-count bound (`O(k log D + log L)` for `D, L ≥ 2`) for
  `koiranSeqCircuit`
  ([BurgisserCucker2006, Section 4.2, p. 17]).
* `Cslib.Circuits.Arithmetic.koiranSeq_mem_of_dense_of_sign_determined`: quantifier-free step in
  the proof of [BurgisserCucker2006, Proposition 4.4] (`arXiv:cs/0312007v1`, p. 17).

## References

* [P. Bürgisser and F. Cucker, *Counting Complexity Classes for Numeric Computations II:
  Algebraic and Semialgebraic Sets*][BurgisserCucker2006], Section 4.2, Definition 4.2,
  Remark 4.3, Proposition 4.4, and Lemma 4.5 (`arXiv:cs/0312007v1`, pp. 15–17)
-/

public section

namespace Cslib.Circuits.Arithmetic

open Set
open Cslib.ForMathlib.Polynomial (abs_lt_add_one_of_eval₂_eq_zero)

/-! ### Koiran's zero-avoiding sequence -/

/-- Koiran's zero-avoiding sequence (doubly exponential for `D ≥ 2`; stabilizing at `D = 0`),
0-indexed (`koiranSeq L D j` is `α_{j + 1}` in
[BurgisserCucker2006, Lemma 4.5]): `koiranSeq L D 0 = 2 ^ L` and
`koiranSeq L D (j + 1) = 1 + 2 ^ L * (D + 1) ^ (j + 1) * (koiranSeq L D j) ^ D`. -/
@[expose] def koiranSeq (L D : ℕ) : ℕ → ℕ
  | 0 => 2 ^ L
  | j + 1 => 1 + 2 ^ L * (D + 1) ^ (j + 1) * (koiranSeq L D j) ^ D

/-- Every entry of `koiranSeq L D` is at least `1`. -/
theorem koiranSeq_pos (L D j : ℕ) : 1 ≤ koiranSeq L D j := by
  cases j with
  | zero => exact Nat.one_le_pow L 2 (by decide)
  | succ j => exact Nat.le_add_right 1 _

/-- `koiranSeq L D` is monotone nondecreasing for all `L` and `D`. -/
theorem koiranSeq_mono (L D : ℕ) : Monotone (koiranSeq L D) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  cases D with
  | zero => cases j <;> simp [koiranSeq]
  | succ D =>
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have h2 : 1 ≤ (D + 2) ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
    dsimp only [koiranSeq]
    exact ((by simpa using Nat.le_self_pow (Nat.succ_ne_zero D) (koiranSeq L (D + 1) j) :
      _ ≤ 1 * 1 * (koiranSeq L (D + 1) j) ^ (D + 1)).trans (by gcongr)).trans (Nat.le_add_left _ _)

/-! ### Zero-avoidance for bounded-degree integer polynomials -/

/-- Evaluation upper bound for a multivariate integer polynomial at `koiranSeq L D`. -/
private theorem abs_eval_koiranSeq_lt {k L D : ℕ} (h : MvPolynomial (Fin k) ℤ)
    (hdeg : h.totalDegree ≤ D) (hcoeff : ∀ d, |h.coeff d| < (2 ^ L : ℤ)) :
    |MvPolynomial.eval (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ)) h| <
      (2 ^ L : ℤ) * ((D + 1 : ℤ) ^ k) *
        (if 0 < k then (koiranSeq L D (k - 1) : ℤ) else 1) ^ D := by
  classical
  set α : Fin k → ℤ := fun j ↦ (koiranSeq L D j.val : ℤ)
  set M : ℤ := if 0 < k then (koiranSeq L D (k - 1) : ℤ) else 1
  have hM1 : 1 ≤ M := by
    dsimp only [M]; split_ifs
    · exact_mod_cast koiranSeq_pos L D (k - 1)
    · exact le_rfl
  have h2L : (1 : ℤ) ≤ 2 ^ L := by exact_mod_cast Nat.one_le_pow L 2 (by decide)
  have hα_le (j : Fin k) : 0 ≤ α j ∧ α j ≤ M := by
    have hk : 0 < k := j.pos
    simp only [α, M, hk, ↓reduceIte]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast koiranSeq_mono L D (by omega : j.val ≤ k - 1)⟩
  have hcard : h.support.card ≤ (D + 1) ^ k := by
    have hsub : h.support.image (fun d : Fin k →₀ ℕ ↦ (d : Fin k → ℕ)) ⊆
        Fintype.piFinset fun _ : Fin k ↦ Finset.range (D + 1) := by
      intro f hf
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hf
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
      have h1 : d i ≤ d.sum fun _ e ↦ e := by
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact h1.trans ((MvPolynomial.le_totalDegree hd).trans hdeg)
    simpa [Finset.card_image_of_injective _ (fun _ _ h ↦ Finsupp.ext (congrFun h))] using
      Finset.card_le_card hsub
  rw [MvPolynomial.eval_eq']
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt <|
    (Finset.sum_le_sum (g := fun _ ↦ ((2 ^ L : ℤ) - 1) * M ^ D) fun d hd ↦ ?_).trans_lt ?_
  · have hprod_nn : 0 ≤ ∏ i : Fin k, α i ^ d i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hα_le i).1 _
    rw [abs_mul, abs_of_nonneg hprod_nn]
    have hprod_le : ∏ i : Fin k, α i ^ d i ≤ M ^ D :=
      (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hα_le i).1 _)
        (fun i _ ↦ pow_le_pow_left₀ (hα_le i).1 (hα_le i).2 _)).trans <|
      (Finset.prod_pow_eq_pow_sum _ _ _).trans_le <|
      pow_le_pow_right₀ hM1 (by
        rw [← Finsupp.sum_fintype d (fun _ e ↦ e) fun _ ↦ rfl]
        exact (MvPolynomial.le_totalDegree hd).trans hdeg)
    exact mul_le_mul (Int.le_sub_one_of_lt (hcoeff d)) hprod_le hprod_nn (by linarith)
  · simp only [Finset.sum_const, nsmul_eq_mul]
    have hcardZ : (h.support.card : ℤ) ≤ (D + 1 : ℤ) ^ k := by exact_mod_cast hcard
    have : (0 : ℤ) < (D + 1 : ℤ) ^ k := by positivity
    have : (0 : ℤ) < M ^ D := pow_pos (by linarith) _
    nlinarith [mul_le_mul_of_nonneg_right hcardZ
      (show (0 : ℤ) ≤ ((2 ^ L : ℤ) - 1) * M ^ D by nlinarith)]

/-- **Zero-avoidance of Koiran's sequence** ([Bürgisser and Cucker][BurgisserCucker2006], Lemma 4.5,
`arXiv:cs/0312007v1`, Section 4.2, p. 16; attributed there to Koiran 1997): for all `k, L, D : ℕ`,
every nonzero integer polynomial `h` in `k` variables of total degree at most `D` and coefficients
of absolute value `< 2 ^ L` satisfies `h(koiranSeq L D 0, …, koiranSeq L D (k - 1)) ≠ 0`.
(For `L = 0`, `hcoeff` forces `h = 0`, so the statement is non-vacuous for `L ≥ 1`.) -/
theorem eval_koiranSeq_ne_zero {k L D : ℕ}
    {h : MvPolynomial (Fin k) ℤ} (h0 : h ≠ 0) (hdeg : h.totalDegree ≤ D)
    (hcoeff : ∀ d, |h.coeff d| < (2 ^ L : ℤ)) :
    MvPolynomial.eval (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ)) h ≠ 0 := by
  induction k with
  | zero =>
    have hconst : h = MvPolynomial.C (h.coeff 0) := by
      ext d
      obtain rfl : d = 0 := Subsingleton.elim d 0
      rw [MvPolynomial.coeff_C]; simp
    rw [hconst, MvPolynomial.eval_C]
    exact fun hcz ↦ h0 (by rw [hconst, hcz, map_zero])
  | succ k ih =>
    let q := MvPolynomial.lastVariableEquiv ℤ k h
    let αPrev : Fin k → ℤ := fun j ↦ (koiranSeq L D j.val : ℤ)
    have hq_deg (r : ℕ) : (q.coeff r).totalDegree ≤ D :=
      (MvPolynomial.totalDegree_coeff_lastVariableEquiv_le h r).trans hdeg
    have hq_cbound (r : ℕ) (d : Fin k →₀ ℕ) : |(q.coeff r).coeff d| < (2 ^ L : ℤ) := by
      rw [Cslib.ForMathlib.MvPolynomial.coeff_coeff_lastVariableEquiv]; exact hcoeff _
    have hsnoc : Fin.snoc αPrev (koiranSeq L D k : ℤ) =
        fun j : Fin (k + 1) ↦ (koiranSeq L D j.val : ℤ) := by
      funext j; refine Fin.lastCases (by simp) (fun i ↦ by simp [αPrev]) j
    let f := q.map (MvPolynomial.eval αPrev)
    have hev : MvPolynomial.eval (fun j : Fin (k + 1) ↦ (koiranSeq L D j.val : ℤ)) h =
        f.eval (koiranSeq L D k : ℤ) := by
      rw [← hsnoc, ← MvPolynomial.eval_specializeLast, MvPolynomial.specializeLast_apply,
        Polynomial.eval_map, ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id,
        MvPolynomial.eval_C]
    rw [hev]
    have hmap_ne : f ≠ 0 := fun hz ↦
      ih (Polynomial.leadingCoeff_ne_zero.2
          ((MvPolynomial.lastVariableEquiv ℤ k).map_eq_zero_iff.not.2 h0))
        (hq_deg _) (hq_cbound _)
        (by
          simpa [f, Polynomial.coeff_map] using
            congrArg (fun p : Polynomial ℤ ↦ p.coeff q.natDegree) hz)
    intro hzero
    have hlt := abs_lt_add_one_of_eval₂_eq_zero hmap_ne
      (x := (koiranSeq L D k : ℝ)) (M := (koiranSeq L D k : ℝ) - 1)
      (sub_nonneg.mpr (by exact_mod_cast koiranSeq_pos L D k))
      (fun i _ ↦ by
        have hlt := abs_eval_koiranSeq_lt (q.coeff i) (hq_deg i) (hq_cbound i)
        have hle : |(f.coeff i : ℤ)| ≤ (koiranSeq L D k : ℤ) - 1 := by
          rw [show f.coeff i = MvPolynomial.eval αPrev (q.coeff i) from Polynomial.coeff_map _ _]
          cases k with
          | zero =>
            simp only [lt_self_iff_false, ↓reduceIte, pow_zero, one_pow, mul_one] at hlt
            exact Int.le_sub_one_of_lt (by simpa [koiranSeq] using hlt)
          | succ k' =>
            simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel] at hlt
            exact le_of_lt (by simpa [koiranSeq] using hlt)
        exact_mod_cast hle)
      (by simpa [Polynomial.hom_eval₂] using congrArg (Int.cast (R := ℝ)) hzero)
    linarith [le_abs_self (koiranSeq L D k : ℝ)]

/-! ### Division-free arithmetic circuit for `koiranSeq` -/

/-- One doubling-and-adding step on a single-input arithmetic circuit: double the current value,
and add the input wire when `bit` is `true`. -/
private def binaryNatStep (bit : Bool) (c : Circuit (arithSignature Unit) 1 1) :
    Circuit (arithSignature Unit) 1 1 :=
  let dbl := (Circuit.oneGate (σ := arithSignature Unit) .add (fun _ ↦ 0)).comp c
  if bit then
    (Circuit.oneGate (σ := arithSignature Unit) .add (fun i ↦ i)).comp
      (dbl.append (Circuit.id (arithSignature Unit) 1))
  else dbl

private theorem eval_binaryNatStep {R : Type*} [Semiring R] (bit : Bool)
    (c : Circuit (arithSignature Unit) 1 1) (x : Fin 1 → R) :
    (binaryNatStep bit c).eval (arithInterpretationWith Unit (fun _ ↦ (1 : R))) x 0 =
      if bit then
        (c.eval (arithInterpretationWith Unit (fun _ ↦ (1 : R))) x 0 +
          c.eval (arithInterpretationWith Unit (fun _ ↦ (1 : R))) x 0) + x 0
      else
        c.eval (arithInterpretationWith Unit (fun _ ↦ (1 : R))) x 0 +
          c.eval (arithInterpretationWith Unit (fun _ ↦ (1 : R))) x 0 := by
  cases bit <;> simp [binaryNatStep, Circuit.eval_comp, Circuit.eval_oneGate,
    arithInterpretationWith, Fin.append, Fin.addCases]

private theorem size_binaryNatStep (bit : Bool) (c : Circuit (arithSignature Unit) 1 1) :
    (binaryNatStep bit c).size = c.size + 1 + bit.toNat := by
  cases bit <;> simp [binaryNatStep]

/-- Doubling-and-adding circuit computing `(n : R) * x 0` for positive `n` using only additions. -/
private def binaryNatCircuit (n : ℕ) : Circuit (arithSignature Unit) 1 1 :=
  Nat.binaryRecFromOne
    (Circuit.id (arithSignature Unit) 1)
    (Circuit.id (arithSignature Unit) 1)
    (fun bit _ _ ↦ binaryNatStep bit) n

private theorem binaryNatCircuit_bit (bit : Bool) (m : ℕ) (hm : m ≠ 0) :
    binaryNatCircuit (Nat.bit bit m) = binaryNatStep bit (binaryNatCircuit m) := by
  unfold binaryNatCircuit
  rw [Nat.binaryRecFromOne_eq bit m hm]

private theorem eval_binaryNatCircuit {R : Type*} [Semiring R] {n : ℕ} (hn : n ≠ 0)
    (x : Fin 1 → R) :
    (binaryNatCircuit n).eval (arithInterpretationWith Unit (fun _ ↦ (1 : R))) x 0 =
      (n : R) * x 0 := by
  induction n using Nat.binaryRecFromOne with
  | zero => exact absurd rfl hn
  | one => simp [binaryNatCircuit]
  | bit bit m hm ih =>
    rw [binaryNatCircuit_bit bit m hm, eval_binaryNatStep, ih hm]
    cases bit <;> simp [two_mul, add_mul]

private theorem size_binaryNatCircuit_le (n : ℕ) :
    (binaryNatCircuit n).size ≤ 2 * Nat.log 2 n := by
  induction n using Nat.binaryRecFromOne with
  | zero => simp [binaryNatCircuit]
  | one => simp [binaryNatCircuit]
  | bit bit m hm ih =>
    rw [binaryNatCircuit_bit bit m hm, size_binaryNatStep, Nat.log_two_bit hm]
    cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Circuit on inputs `(one, x)` computing `x ^ e` (using wire `0` for `e = 0`, and
`binaryPowerCircuit () e` on wire `1` for `e > 0`). -/
private def powWithOneCircuit : ℕ → Circuit (arithSignature Unit) 2 1
  | 0 => Circuit.wiring (arithSignature Unit) ![0]
  | e + 1 => (binaryPowerCircuit () (e + 1)).mapInputs ![1]

private theorem eval_powWithOneCircuit {R : Type*} [Semiring R] (e : ℕ) (x : Fin 2 → R)
    (hx0 : x 0 = 1) :
    (powWithOneCircuit e).eval (arithInterpretationWith Unit (fun _ ↦ (1 : R))) x 0 =
      x 1 ^ e := by
  cases e with
  | zero => simp [powWithOneCircuit, hx0]
  | succ e =>
    simp only [powWithOneCircuit, Circuit.eval_mapInputs]
    exact eval_binaryPowerCircuit () (fun _ ↦ (1 : R)) rfl (e + 1) (x ∘ ![1])

private theorem size_powWithOneCircuit_le (e : ℕ) :
    (powWithOneCircuit e).size ≤ 2 * Nat.log 2 e := by
  cases e with
  | zero => simp [powWithOneCircuit]
  | succ e =>
    simpa only [powWithOneCircuit, Circuit.mapInputs_size, Nat.log2_eq_log_two] using
      size_binaryPowerCircuit_le () (Nat.succ_pos e)

/-- Initial 0-input, 5-output circuit computing `(1, 2 ^ L, D + 1, 1, 2 ^ L)`. -/
private def koiranBaseCircuit (L D : ℕ) : Circuit (arithSignature Unit) 0 5 :=
  let cOne : Circuit (arithSignature Unit) 0 1 :=
    Circuit.oneGate (σ := arithSignature Unit) (.const ()) Fin.elim0
  let cTwoL : Circuit (arithSignature Unit) 1 1 :=
    if L = 0 then Circuit.id (arithSignature Unit) 1
    else (binaryPowerCircuit () L).comp
      (Circuit.oneGate (σ := arithSignature Unit) .add (fun _ ↦ 0))
  let cD1 : Circuit (arithSignature Unit) 1 1 := binaryNatCircuit (D + 1)
  let c3 : Circuit (arithSignature Unit) 0 3 :=
    ((Circuit.id (arithSignature Unit) 1).append (cTwoL.append cD1)).comp cOne
  c3.comapOutputs ![0, 1, 2, 0, 1]

private theorem size_koiranBaseCircuit_le (L D : ℕ) :
    (koiranBaseCircuit L D).size ≤ 2 + 2 * Nat.log 2 L + 2 * Nat.log 2 (D + 1) := by
  unfold koiranBaseCircuit
  simp only [Circuit.comapOutputs_size, Circuit.size_comp, Circuit.size_oneGate,
    Circuit.size_append, Circuit.id, Circuit.size_wiring]
  have := size_binaryNatCircuit_le (D + 1)
  split_ifs with hL
  · simp only [Circuit.size_wiring]; omega
  · have := size_binaryPowerCircuit_le () (Nat.pos_of_ne_zero hL)
    simp only [Circuit.size_comp, Circuit.size_oneGate, Nat.log2_eq_log_two] at this ⊢; omega

private theorem eval_koiranBaseCircuit {R : Type*} [Semiring R] (L D : ℕ) :
    let v := (koiranBaseCircuit L D).eval (arithInterpretationWith Unit (fun _ ↦ (1 : R)))
      Fin.elim0
    v 0 = 1 ∧ v 1 = (2 : R) ^ L ∧ v 2 = ((D + 1 : ℕ) : R) ∧
      v 3 = 1 ∧ v 4 = (koiranSeq L D 0 : R) := by
  set I := arithInterpretationWith Unit (fun _ ↦ (1 : R))
  have hOne : (Circuit.oneGate (σ := arithSignature Unit) (.const ()) Fin.elim0).eval I
      Fin.elim0 = fun _ ↦ (1 : R) := rfl
  have hTwoL : (if L = 0 then Circuit.id (arithSignature Unit) 1
      else (binaryPowerCircuit () L).comp
        (Circuit.oneGate (σ := arithSignature Unit) .add (fun _ ↦ 0))).eval
      I (fun _ ↦ (1 : R)) 0 = (2 : R) ^ L := by
    split_ifs with hL
    · subst hL; simp
    · simp [Circuit.eval_comp, eval_binaryPowerCircuit () (fun _ ↦ (1 : R)) rfl L,
        Circuit.eval_oneGate, I, one_add_one_eq_two]
  have hD1 : (binaryNatCircuit (D + 1)).eval I (fun _ ↦ (1 : R)) 0 = ((D + 1 : ℕ) : R) := by
    simpa [mul_one] using eval_binaryNatCircuit (R := R) (Nat.succ_ne_zero D) (fun _ ↦ (1 : R))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [koiranBaseCircuit, koiranSeq, Circuit.eval_comapOutputs, Circuit.eval_comp,
      Circuit.eval_append, hOne, hTwoL, hD1, Fin.append, Fin.addCases]

/-- Single recurrence step on inputs `(one, twoL, d1, dPow, cur)`, producing
`(dPow * d1, one + twoL * (dPow * d1) * cur ^ D)`. -/
private def koiranStepCircuit (D : ℕ) : Circuit (arithSignature Unit) 5 2 :=
  let s1 : Circuit (arithSignature Unit) 5 4 :=
    ((Circuit.wiring (arithSignature Unit) ![0, 1]).append
      (Circuit.oneGate (σ := arithSignature Unit) .mul ![3, 2])).append
      ((powWithOneCircuit D).mapInputs ![0, 4])
  let s2 : Circuit (arithSignature Unit) 4 4 :=
    (Circuit.wiring (arithSignature Unit) ![0, 2, 3]).append
      (Circuit.oneGate (σ := arithSignature Unit) .mul ![1, 2])
  let s3 : Circuit (arithSignature Unit) 4 3 :=
    (Circuit.wiring (arithSignature Unit) ![0, 1]).append
      (Circuit.oneGate (σ := arithSignature Unit) .mul ![3, 2])
  let s4 : Circuit (arithSignature Unit) 3 2 :=
    (Circuit.wiring (arithSignature Unit) ![1]).append
      (Circuit.oneGate (σ := arithSignature Unit) .add ![0, 2])
  s4.comp (s3.comp (s2.comp s1))

private theorem size_koiranStepCircuit_le (D : ℕ) :
    (koiranStepCircuit D).size ≤ 2 * Nat.log 2 D + 4 := by
  have hpow := size_powWithOneCircuit_le D
  simp only [koiranStepCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_oneGate, Circuit.mapInputs_size]
  omega

private theorem eval_koiranStepCircuit {R : Type*} [Semiring R] (D : ℕ) (x : Fin 5 → R)
    (hx0 : x 0 = 1) :
    let v := (koiranStepCircuit D).eval (arithInterpretationWith Unit (fun _ ↦ (1 : R))) x
    v 0 = x 3 * x 2 ∧ v 1 = 1 + x 1 * (x 3 * x 2) * x 4 ^ D := by
  have hpow := eval_powWithOneCircuit D (x ∘ ![0, 4]) hx0
  have hcp : Fin.castPred (2 : Fin 4) (by decide) = 2 := rfl
  have hsn : Fin.subNat 3 (3 : Fin 4) (by decide) = 0 := rfl
  constructor
  · simp [koiranStepCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
      Circuit.eval_oneGate, arithInterpretationWith, Fin.append, Fin.addCases]
  · simp [koiranStepCircuit, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
      Circuit.eval_oneGate, Circuit.eval_mapInputs, arithInterpretationWith,
      Fin.append, Fin.addCases, hcp, hsn, hpow, hx0]

/-- Output selection merging the previous `(m + 5)` wires with the two outputs of
`koiranStepCircuit D` into `(1, 2 ^ L, D + 1, (D + 1) ^ (m + 1), α_0, …, α_{m + 1})`. -/
private def koiranExtendOutput (m : ℕ) (i : Fin (m + 6)) : Fin ((m + 5) + 2) :=
  if i.val < 3 then ⟨i.val, by omega⟩
  else if i.val = 3 then ⟨m + 5, by omega⟩
  else if i.val < m + 5 then ⟨i.val, by omega⟩
  else ⟨m + 6, by omega⟩

/-- Prefix circuit of `m + 5` outputs holding `(1, 2 ^ L, D + 1, (D + 1) ^ m, α_0, …, α_m)`. -/
private def koiranPrefixCircuit (L D : ℕ) : (m : ℕ) → Circuit (arithSignature Unit) 0 (m + 5)
  | 0 => koiranBaseCircuit L D
  | m + 1 =>
    let step : Circuit (arithSignature Unit) (m + 5) 2 :=
      (koiranStepCircuit D).mapInputs ![0, 1, 2, 3, Fin.last (m + 4)]
    let ext : Circuit (arithSignature Unit) (m + 5) ((m + 5) + 2) :=
      (Circuit.id (arithSignature Unit) (m + 5)).append step
    (ext.comapOutputs (koiranExtendOutput m)).comp (koiranPrefixCircuit L D m)

private theorem size_koiranPrefixCircuit_le (L D m : ℕ) :
    (koiranPrefixCircuit L D m).size ≤
      2 + 2 * Nat.log 2 L + 2 * Nat.log 2 (D + 1) + m * (2 * Nat.log 2 D + 4) := by
  induction m with
  | zero =>
    simpa [koiranPrefixCircuit] using size_koiranBaseCircuit_le L D
  | succ m ih =>
    have hstep := size_koiranStepCircuit_le D
    simp only [koiranPrefixCircuit, Circuit.size_comp, Circuit.comapOutputs_size,
      Circuit.size_append, Circuit.id, Circuit.size_wiring, Circuit.mapInputs_size]
    nlinarith

private theorem eval_koiranPrefixCircuit {R : Type*} [Semiring R] (L D m : ℕ) :
    let v := (koiranPrefixCircuit L D m).eval
      (arithInterpretationWith Unit (fun _ ↦ (1 : R))) Fin.elim0
    v 0 = 1 ∧ v 1 = (2 : R) ^ L ∧ v 2 = ((D + 1 : ℕ) : R) ∧
      v 3 = ((D + 1 : ℕ) : R) ^ m ∧
      ∀ (j : ℕ) (hj : j ≤ m), v ⟨4 + j, by omega⟩ = (koiranSeq L D j : R) := by
  induction m with
  | zero =>
    dsimp only [koiranPrefixCircuit]
    obtain ⟨h0, h1, h2, h3, h4⟩ := eval_koiranBaseCircuit (R := R) L D
    refine ⟨h0, h1, h2, by simpa [pow_zero] using h3, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    exact h4
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, hseq⟩ := ih
    set I := arithInterpretationWith Unit (fun _ ↦ (1 : R))
    set vPrev := (koiranPrefixCircuit L D m).eval I Fin.elim0
    set stepOut := ((koiranStepCircuit D).mapInputs ![0, 1, 2, 3, Fin.last (m + 4)]).eval I vPrev
    have hcur : vPrev (Fin.last (m + 4)) = (koiranSeq L D m : R) := by
      convert hseq m le_rfl using 2; ext; simp [Nat.add_comm]
    have hstep := eval_koiranStepCircuit D (vPrev ∘ ![0, 1, 2, 3, Fin.last (m + 4)]) h0
    have hstep0 : stepOut 0 = ((D + 1 : ℕ) : R) ^ (m + 1) := by
      simp [stepOut, I, Circuit.eval_mapInputs, hstep.1, h3, h2, pow_succ]
    have hstep1 : stepOut 1 = (koiranSeq L D (m + 1) : R) := by
      simp [stepOut, I, Circuit.eval_mapInputs, hstep.2, h1, h3, h2, hcur, ← pow_succ, koiranSeq]
    have hval (i : Fin (m + 6)) :
        (koiranPrefixCircuit L D (m + 1)).eval I Fin.elim0 i =
          Fin.append vPrev stepOut (koiranExtendOutput m i) := by
      simp [koiranPrefixCircuit, Circuit.eval_comp, Circuit.eval_comapOutputs, Circuit.eval_append,
        vPrev, stepOut]
    refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · exact (hval 0).trans ((Fin.append_left vPrev stepOut ⟨0, by omega⟩).trans h0)
    · exact (hval 1).trans ((Fin.append_left vPrev stepOut ⟨1, by omega⟩).trans h1)
    · exact (hval 2).trans ((Fin.append_left vPrev stepOut ⟨2, by omega⟩).trans h2)
    · exact (hval 3).trans ((Fin.append_right vPrev stepOut 0).trans hstep0)
    · rw [hval ⟨4 + j, by omega⟩]
      dsimp only [koiranExtendOutput]
      split_ifs <;> try omega
      · exact (Fin.append_left vPrev stepOut ⟨4 + j, ‹_›⟩).trans (hseq j (by omega))
      · obtain rfl : j = m + 1 := by omega
        exact (Fin.append_right vPrev stepOut 1).trans hstep1

/-- Division-free, input-free arithmetic circuit over `arithSignature Unit` (constant `1` only)
computing `(koiranSeq L D 0, …, koiranSeq L D (k - 1))` in `O(1 + k log(D + 2) + log(L + 2))`
gates (`O(k log D + log L)` for `D, L ≥ 2`)
([BurgisserCucker2006, Section 4.2, p. 17]). -/
def koiranSeqCircuit (k L D : ℕ) : Circuit (arithSignature Unit) 0 k :=
  match k with
  | 0 => Circuit.wiring (arithSignature Unit) Fin.elim0
  | m + 1 =>
    (koiranPrefixCircuit L D m).comapOutputs fun j : Fin (m + 1) ↦ ⟨4 + j.val, by omega⟩

/-- **Exact evaluation of `koiranSeqCircuit`**: over any semiring `R`, the `j`-th output of
`koiranSeqCircuit k L D` (with the sole constant symbol interpreted as `1 : R`) equals
`(koiranSeq L D j : R)`. -/
theorem eval_koiranSeqCircuit {R : Type*} [Semiring R] (k L D : ℕ) (j : Fin k) :
    (koiranSeqCircuit k L D).eval (arithInterpretationWith Unit (fun _ ↦ (1 : R)))
      Fin.elim0 j = (koiranSeq L D j : R) := by
  cases k with
  | zero => exact j.elim0
  | succ m =>
    obtain ⟨_, _, _, _, hseq⟩ := eval_koiranPrefixCircuit (R := R) L D m
    have h := hseq j.val (Nat.lt_succ_iff.1 j.isLt)
    simpa only [koiranSeqCircuit, Circuit.eval_comapOutputs, Function.comp_apply] using h

/-- **Gate-count bound for `koiranSeqCircuit`**: `koiranSeqCircuit k L D` has at most
`2 + 2 * Nat.log 2 L + 2 * Nat.log 2 (D + 1) + (k - 1) * (2 * Nat.log 2 D + 4)` gates, i.e.,
`O(1 + k log(D + 2) + log(L + 2))` operations (`O(k log D + log L)` for `D, L ≥ 2`;
[BurgisserCucker2006, Section 4.2, p. 17]). -/
theorem size_koiranSeqCircuit_le (k L D : ℕ) :
    (koiranSeqCircuit k L D).size ≤
      2 + 2 * Nat.log 2 L + 2 * Nat.log 2 (D + 1) + (k - 1) * (2 * Nat.log 2 D + 4) := by
  cases k with
  | zero => simp [koiranSeqCircuit]
  | succ m =>
    simpa only [koiranSeqCircuit, Circuit.comapOutputs_size, Nat.add_sub_cancel] using
      size_koiranPrefixCircuit_le L D m

/-! ### Quantifier-free generic-point membership step -/

/-- Intermediate step (quantifier-free sign-determination core) in the proof of Proposition 4.4 of
[Bürgisser and Cucker][BurgisserCucker2006] (`arXiv:cs/0312007v1`, Section 4.2, p. 17; after
Koiran 1999, Corollary 1). This is not the full prenex-formula or uniform Turing-machine statement
of Proposition 4.4.

If `S ⊆ ℝ ^ k` is dense in the Euclidean topology (`hdense : Dense S`, which for a semialgebraic
set determined by finitely many polynomials agrees with Zariski-genericity in the sense of
[BurgisserCucker2006, Definition 4.2 and Remark 4.3(i)(a)]) and membership in `S` depends only on
the signs of a finite family `P` of integer polynomials of total degree `≤ D` and coefficients of
absolute value `< 2 ^ L`, then the real point `(koiranSeq L D 0, …, koiranSeq L D (k - 1))`
belongs to `S`. -/
theorem koiranSeq_mem_of_dense_of_sign_determined {k L D : ℕ}
    {P : Finset (MvPolynomial (Fin k) ℤ)}
    (hdeg : ∀ h ∈ P, h.totalDegree ≤ D)
    (hcoeff : ∀ h ∈ P, ∀ d, |h.coeff d| < (2 ^ L : ℤ))
    {S : Set (Fin k → ℝ)}
    (hdet : ∀ x y : Fin k → ℝ,
      (∀ h ∈ P, SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) x h) =
        SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) y h)) →
      (x ∈ S ↔ y ∈ S))
    (hdense : Dense S) :
    (fun j : Fin k ↦ (koiranSeq L D j.val : ℝ)) ∈ S := by
  classical
  set α : Fin k → ℝ := fun j ↦ (koiranSeq L D j.val : ℝ)
  have hnz : ∀ h ∈ P, h ≠ 0 → MvPolynomial.eval₂ (Int.castRingHom ℝ) α h ≠ 0 := fun h hP h0 ↦ by
    have hcast : MvPolynomial.eval₂ (Int.castRingHom ℝ) α h =
        ((MvPolynomial.eval (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ)) h : ℤ) : ℝ) := by
      simpa [α, MvPolynomial.eval₂_id] using
        (MvPolynomial.hom_eval₂ h (RingHom.id ℤ) (Int.castRingHom ℝ)
          (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ))).symm
    rw [hcast]
    exact Int.cast_ne_zero.2 (eval_koiranSeq_ne_zero h0 (hdeg h hP) (hcoeff h hP))
  let U : Set (Fin k → ℝ) :=
    ⋂ h ∈ P.filter (· ≠ 0),
      {y : Fin k → ℝ |
        SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) =
          SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) α h)}
  have hU_open : IsOpen U := isOpen_biInter_finset fun h hh ↦ by
    have hcont : Continuous (fun y : Fin k → ℝ ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) := by
      simpa only [← MvPolynomial.eval_map] using
        MvPolynomial.continuous_eval (MvPolynomial.map (Int.castRingHom ℝ) h)
    rcases lt_or_gt_of_ne (hnz h (Finset.mem_filter.1 hh).1 (Finset.mem_filter.1 hh).2) with
      hneg | hpos
    · simpa [sign_neg hneg, sign_eq_neg_one_iff] using isOpen_lt hcont continuous_const
    · simpa [sign_pos hpos, sign_eq_one_iff] using isOpen_lt continuous_const hcont
  obtain ⟨y, hyU, hyS⟩ := hdense.inter_open_nonempty U hU_open ⟨α, by simp [U]⟩
  refine (hdet y α fun h hP ↦ ?_).1 hyS
  by_cases h0 : h = 0
  · simp [h0]
  · exact mem_iInter₂.1 hyU h (Finset.mem_filter.2 ⟨hP, h0⟩)

end Cslib.Circuits.Arithmetic
