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
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Arithmetic.Power
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.CoeffNormBound
import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
  | zero =>
    cases j <;> simp [koiranSeq]
  | succ D =>
    dsimp only [koiranSeq]
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    have h2 : 1 ≤ (D + 1 + 1) ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
    have h3 : koiranSeq L (D + 1) j ≤ (koiranSeq L (D + 1) j) ^ (D + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero D) _
    calc koiranSeq L (D + 1) j
        ≤ (koiranSeq L (D + 1) j) ^ (D + 1) := h3
      _ = 1 * 1 * (koiranSeq L (D + 1) j) ^ (D + 1) := by ring
      _ ≤ 2 ^ L * (D + 1 + 1) ^ (j + 1) * (koiranSeq L (D + 1) j) ^ (D + 1) := by gcongr
      _ ≤ 1 + 2 ^ L * (D + 1 + 1) ^ (j + 1) * (koiranSeq L (D + 1) j) ^ (D + 1) :=
        Nat.le_add_left _ _

/-! ### Zero-avoidance for bounded-degree integer polynomials -/

/-- Number of monomials in `k` variables of total degree `≤ D` is at most `(D + 1) ^ k`. -/
private theorem card_support_le_pow {k D : ℕ} (h : MvPolynomial (Fin k) ℤ)
    (hdeg : h.totalDegree ≤ D) :
    h.support.card ≤ (D + 1) ^ k := by
  classical
  have hsub : h.support ⊆
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (D + 1)).image
        (fun f : Fin k → ℕ ↦ Finsupp.equivFunOnFinite.symm f) := by
    intro d hd
    refine Finset.mem_image.2 ⟨fun i ↦ d i, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_
      have h1 : d i ≤ d.sum (fun _ e ↦ e) := by
        by_cases hdi : d i = 0
        · omega
        · exact Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.2 hdi)
      have h2 : d.sum (fun _ e ↦ e) ≤ h.totalDegree := MvPolynomial.le_totalDegree hd
      omega
    · ext i; simp
  calc h.support.card
      ≤ ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (D + 1)).image _).card :=
        Finset.card_le_card hsub
    _ ≤ (Fintype.piFinset fun _ : Fin k ↦ Finset.range (D + 1)).card := Finset.card_image_le
    _ = (D + 1) ^ k := by simp [Fintype.card_piFinset]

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
  have h2L_sub : (0 : ℤ) ≤ (2 ^ L : ℤ) - 1 := by
    have : (1 : ℤ) ≤ 2 ^ L := by exact_mod_cast Nat.one_le_pow L 2 (by decide)
    linarith
  have hα_le : ∀ j : Fin k, 0 ≤ α j ∧ α j ≤ M := by
    intro j
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    dsimp only [α, M]
    simp only [hk, ↓reduceIte]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast koiranSeq_mono L D (by omega : j.val ≤ k - 1)⟩
  have hterm : ∀ d ∈ h.support,
      |h.coeff d * ∏ i : Fin k, α i ^ d i| ≤ ((2 ^ L : ℤ) - 1) * M ^ D := by
    intro d hd
    rw [abs_mul]
    have hc : |h.coeff d| ≤ (2 ^ L : ℤ) - 1 := Int.le_sub_one_of_lt (hcoeff d)
    have hprod_nonneg : 0 ≤ ∏ i : Fin k, α i ^ d i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hα_le i).1 _
    have hprod_le : ∏ i : Fin k, α i ^ d i ≤ M ^ D := by
      calc ∏ i : Fin k, α i ^ d i
          ≤ ∏ i : Fin k, M ^ d i :=
            Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hα_le i).1 _)
              (fun i _ ↦ pow_le_pow_left₀ (hα_le i).1 (hα_le i).2 _)
        _ = M ^ (∑ i : Fin k, d i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = M ^ (d.sum fun _ e ↦ e) := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        _ ≤ M ^ D := pow_le_pow_right₀ hM1 (le_trans (MvPolynomial.le_totalDegree hd) hdeg)
    rw [abs_of_nonneg hprod_nonneg]
    exact mul_le_mul hc hprod_le hprod_nonneg h2L_sub
  rw [MvPolynomial.eval_eq']
  calc |∑ d ∈ h.support, h.coeff d * ∏ i : Fin k, α i ^ d i|
      ≤ ∑ d ∈ h.support, |h.coeff d * ∏ i : Fin k, α i ^ d i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ h.support, ((2 ^ L : ℤ) - 1) * M ^ D := Finset.sum_le_sum hterm
    _ = (h.support.card : ℤ) * (((2 ^ L : ℤ) - 1) * M ^ D) := by simp
    _ ≤ ((D + 1 : ℤ) ^ k) * (((2 ^ L : ℤ) - 1) * M ^ D) := by
        have hcard : (h.support.card : ℤ) ≤ (D + 1 : ℤ) ^ k := by
          exact_mod_cast card_support_le_pow h hdeg
        have hpos : 0 ≤ ((2 ^ L : ℤ) - 1) * M ^ D :=
          mul_nonneg h2L_sub (pow_nonneg (by linarith : (0 : ℤ) ≤ M) _)
        exact mul_le_mul_of_nonneg_right hcard hpos
    _ < (2 ^ L : ℤ) * ((D + 1 : ℤ) ^ k) * M ^ D := by
        have hDpos : (0 : ℤ) < (D + 1 : ℤ) ^ k := by positivity
        have hMpos : (0 : ℤ) < M ^ D := pow_pos (by linarith : (0 : ℤ) < M) _
        nlinarith

/-- Cauchy root bound over `ℤ`: if `f ∈ ℤ[X]` is nonzero and `|f_i| ≤ B - 1` for all `i < deg f`,
then `f(B) ≠ 0`. -/
private theorem cauchy_poly_eval_ne_zero (f : Polynomial ℤ) (hf : f ≠ 0) (B : ℤ) (hB : 1 ≤ B)
    (hcoeff : ∀ i < f.natDegree, |f.coeff i| ≤ B - 1) : f.eval B ≠ 0 := by
  intro hzero
  have hroot : f.eval₂ (Int.castRingHom ℝ) (B : ℝ) = 0 := by
    have := congrArg (Int.cast (R := ℝ)) hzero
    simpa [Polynomial.hom_eval₂] using this
  have hlt := Polynomial.abs_lt_add_one_of_eval₂_eq_zero hf (M := (B : ℝ) - 1)
    (sub_nonneg.mpr (by exact_mod_cast hB))
    (fun i hi ↦ by
      have hc : (|f.coeff i| : ℝ) ≤ ((B - 1 : ℤ) : ℝ) := by exact_mod_cast hcoeff i hi
      simpa using hc) hroot
  have hB_le : (B : ℝ) ≤ |(B : ℝ)| := le_abs_self _
  linarith

/-- Coefficient lookup after isolating the last variable via `optionEquivLeft` and
`finSuccEquivLast`. -/
private theorem coeff_coeff_optionEquivLast {k : ℕ} (h : MvPolynomial (Fin (k + 1)) ℤ)
    (r : ℕ) (d : Fin k →₀ ℕ) :
    (((MvPolynomial.optionEquivLeft ℤ (Fin k))
        (MvPolynomial.rename finSuccEquivLast h)).coeff r).coeff d =
      h.coeff (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) r) := by
  let m : Option (Fin k) →₀ ℕ :=
    (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) r).mapDomain finSuccEquivLast
  have hm_eq : m = d.mapDomain Option.some + Finsupp.single none r := by
    dsimp only [m]
    rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, Finsupp.mapDomain_single]
    have hcomp : (finSuccEquivLast ∘ Fin.castSucc : Fin k → Option (Fin k)) = Option.some := by
      funext j; simp
    rw [hcomp, finSuccEquivLast_last]
  have hm_none : m none = r := by
    have h0 : (d.mapDomain Option.some) none = 0 :=
      Finsupp.mapDomain_of_notMem_range d none
        (by rintro ⟨y, hy⟩; exact Option.some_ne_none y hy)
    rw [hm_eq, Finsupp.add_apply, h0, zero_add, Finsupp.single_eq_same]
  have hm_some : m.some = d := by
    ext y
    have h1 : (d.mapDomain Option.some) (some y) = d y :=
      Finsupp.mapDomain_apply_of_injective (Option.some_injective (Fin k)) d y
    rw [Finsupp.some_apply, hm_eq, Finsupp.add_apply, h1,
      Finsupp.single_eq_of_ne (Option.some_ne_none y), add_zero]
  have hopt := MvPolynomial.optionEquivLeft_coeff_some_coeff_none ℤ (Fin k) m
    (MvPolynomial.rename finSuccEquivLast h)
  rw [hm_none, hm_some] at hopt
  rw [hopt]
  exact MvPolynomial.coeff_rename_mapDomain _ finSuccEquivLast.injective h _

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
      have hd0 : d = 0 := Finsupp.ext fun i ↦ Fin.elim0 i
      subst hd0
      rw [MvPolynomial.coeff_C]; simp
    rw [hconst, MvPolynomial.eval_C]
    intro hcz
    exact h0 (by rw [hconst, hcz, map_zero])
  | succ k ih =>
    let q : Polynomial (MvPolynomial (Fin k) ℤ) :=
      (MvPolynomial.optionEquivLeft ℤ (Fin k)) (MvPolynomial.rename finSuccEquivLast h)
    have hq0 : q ≠ 0 := by
      intro hq
      have hr : MvPolynomial.rename finSuccEquivLast h = 0 :=
        (MvPolynomial.optionEquivLeft ℤ (Fin k)).map_eq_zero_iff.1 hq
      exact h0 ((MvPolynomial.renameEquiv ℤ finSuccEquivLast).map_eq_zero_iff.1 hr)
    let αPrev : Fin k → ℤ := fun j ↦ (koiranSeq L D j.val : ℤ)
    have hq_deg : ∀ r, (q.coeff r).totalDegree ≤ D := by
      intro r
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd ↦ ?_
      have hd_ne : h.coeff (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) r) ≠ 0 := by
        rw [← coeff_coeff_optionEquivLast h r d]
        exact MvPolynomial.mem_support_iff.1 hd
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hd_ne)
      have hsum : d.sum (fun _ e ↦ e) ≤
          (d.mapDomain Fin.castSucc + Finsupp.single (Fin.last k) r).sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        exact Nat.le_add_right _ _
      exact le_trans hsum (le_trans hle hdeg)
    have hq_cbound : ∀ r d, |(q.coeff r).coeff d| < (2 ^ L : ℤ) := fun r d ↦ by
      rw [coeff_coeff_optionEquivLast]; exact hcoeff _
    have hev : MvPolynomial.eval (fun j : Fin (k + 1) ↦ (koiranSeq L D j.val : ℤ)) h =
        (q.map (MvPolynomial.eval αPrev)).eval (koiranSeq L D k : ℤ) := by
      have hfun : (fun j : Fin (k + 1) ↦ (koiranSeq L D j.val : ℤ)) =
          (fun x : Option (Fin k) ↦ x.elim (koiranSeq L D k : ℤ) αPrev) ∘ finSuccEquivLast := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i; simp [αPrev]
      have hopt := MvPolynomial.eval₂_optionEquivLeft_symm (RingHom.id ℤ)
        (koiranSeq L D k : ℤ) αPrev q
      rw [AlgEquiv.symm_apply_apply] at hopt
      rw [hfun, ← MvPolynomial.eval_rename]
      simpa [MvPolynomial.eval₂_id, Polynomial.eval_map] using hopt
    rw [hev]
    have hlead_ne : MvPolynomial.eval αPrev q.leadingCoeff ≠ 0 :=
      ih (Polynomial.leadingCoeff_ne_zero.2 hq0) (hq_deg _) (hq_cbound _)
    have hmap_ne : q.map (MvPolynomial.eval αPrev) ≠ 0 := by
      intro hz
      have hcoef := congrArg (fun f : Polynomial ℤ ↦ f.coeff q.natDegree) hz
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoef
      exact hlead_ne hcoef
    refine cauchy_poly_eval_ne_zero (q.map (MvPolynomial.eval αPrev)) hmap_ne
      (koiranSeq L D k : ℤ) (by exact_mod_cast koiranSeq_pos L D k) fun i hi ↦ ?_
    rw [Polynomial.coeff_map]
    have hlt := abs_eval_koiranSeq_lt (q.coeff i) (hq_deg i) (hq_cbound i)
    cases k with
    | zero =>
      simp only [lt_self_iff_false, ↓reduceIte, pow_zero, one_pow, mul_one] at hlt
      exact Int.le_sub_one_of_lt (by simpa [koiranSeq] using hlt)
    | succ k' =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel] at hlt
      have hseq : (koiranSeq L D (k' + 1) : ℤ) =
          1 + (2 ^ L : ℤ) * ((D + 1 : ℤ) ^ (k' + 1)) * (koiranSeq L D k' : ℤ) ^ D := by
        simp [koiranSeq]
      linarith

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
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.bit_false, Nat.cast_mul, Nat.cast_ofNat]
      rw [two_mul, add_mul]
    · simp only [↓reduceIte, Nat.bit_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
      rw [two_mul, add_mul, add_mul, one_mul]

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
  have hD := size_binaryNatCircuit_le (D + 1)
  split_ifs with hL
  · simp only [Circuit.size_wiring]; omega
  · have hL' : (binaryPowerCircuit () L).size ≤ 2 * Nat.log 2 L := by
      simpa only [Nat.log2_eq_log_two] using
        size_binaryPowerCircuit_le () (Nat.pos_of_ne_zero hL)
    simp only [Circuit.size_comp, Circuit.size_oneGate]
    omega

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
    · simp only [Circuit.eval_comp]
      rw [eval_binaryPowerCircuit () (fun _ ↦ (1 : R)) rfl L]
      simp [Circuit.eval_oneGate, I, one_add_one_eq_two]
  have hD1 : (binaryNatCircuit (D + 1)).eval I (fun _ ↦ (1 : R)) 0 = ((D + 1 : ℕ) : R) := by
    simpa [mul_one] using eval_binaryNatCircuit (R := R) (Nat.succ_ne_zero D) (fun _ ↦ (1 : R))
  have h0 : (koiranBaseCircuit L D).eval I Fin.elim0 0 = 1 := by
    simp [koiranBaseCircuit, Circuit.eval_comapOutputs, Circuit.eval_comp, Circuit.eval_append,
      hOne, Fin.append, Fin.addCases]
  have h1 : (koiranBaseCircuit L D).eval I Fin.elim0 1 = (2 : R) ^ L := by
    simpa [koiranBaseCircuit, Circuit.eval_comapOutputs, Circuit.eval_comp, Circuit.eval_append,
      hOne, Fin.append, Fin.addCases] using hTwoL
  have h2 : (koiranBaseCircuit L D).eval I Fin.elim0 2 = ((D + 1 : ℕ) : R) := by
    simpa [koiranBaseCircuit, Circuit.eval_comapOutputs, Circuit.eval_comp, Circuit.eval_append,
      hOne, Fin.append, Fin.addCases] using hD1
  have h3 : (koiranBaseCircuit L D).eval I Fin.elim0 3 = 1 := by
    simpa [koiranBaseCircuit] using h0
  have h4 : (koiranBaseCircuit L D).eval I Fin.elim0 4 = (koiranSeq L D 0 : R) := by
    simpa [koiranBaseCircuit, koiranSeq] using h1
  exact ⟨h0, h1, h2, h3, h4⟩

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
  set I := arithInterpretationWith Unit (fun _ ↦ (1 : R))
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
  have hpow : ((powWithOneCircuit D).mapInputs ![0, 4]).eval I x 0 = x 4 ^ D := by
    rw [Circuit.eval_mapInputs]
    exact eval_powWithOneCircuit D (x ∘ ![0, 4]) hx0
  have hs1 : s1.eval I x = ![x 0, x 1, x 3 * x 2, x 4 ^ D] := by
    funext i
    fin_cases i <;>
      simp [s1, I, hpow, Circuit.eval_append, Circuit.eval_wiring, Circuit.eval_oneGate,
        Fin.append, Fin.addCases]
  have hs2 (y : Fin 4 → R) : s2.eval I y = ![y 0, y 2, y 3, y 1 * y 2] := by
    funext i
    fin_cases i <;>
      (simp only [s2, I, Circuit.eval_append, Circuit.eval_wiring, Circuit.eval_oneGate,
        Fin.append, Fin.addCases, Function.comp_apply, arithInterpretationWith]; rfl)
  have hs3 (y : Fin 4 → R) : s3.eval I y = ![y 0, y 1, y 3 * y 2] := by
    funext i
    fin_cases i <;>
      simp [s3, I, Circuit.eval_append, Circuit.eval_wiring, Circuit.eval_oneGate,
        Fin.append, Fin.addCases]
  have hs4 (y : Fin 3 → R) : s4.eval I y = ![y 1, y 0 + y 2] := by
    funext i
    fin_cases i <;>
      simp [s4, I, Circuit.eval_append, Circuit.eval_wiring, Circuit.eval_oneGate,
        Fin.append, Fin.addCases]
  have hcomp : (koiranStepCircuit D).eval I x =
      ![x 3 * x 2, 1 + x 1 * (x 3 * x 2) * x 4 ^ D] := by
    change (s4.comp (s3.comp (s2.comp s1))).eval I x = _
    rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp, hs1, hs2, hs3, hs4]
    simp [hx0]
  exact ⟨congrFun hcomp 0, congrFun hcomp 1⟩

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
    have hj0 : j = 0 := by omega
    subst hj0
    exact h4
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3, hseq⟩ := ih
    set vPrev := (koiranPrefixCircuit L D m).eval
      (arithInterpretationWith Unit (fun _ ↦ (1 : R))) Fin.elim0
    set I := arithInterpretationWith Unit (fun _ ↦ (1 : R))
    have hcur : vPrev (Fin.last (m + 4)) = (koiranSeq L D m : R) := by
      have hm := hseq m le_rfl
      convert hm using 2
      ext; simp [Nat.add_comm]
    have hstep := eval_koiranStepCircuit D (vPrev ∘ ![0, 1, 2, 3, Fin.last (m + 4)]) h0
    have hstep0 : ((koiranStepCircuit D).mapInputs ![0, 1, 2, 3, Fin.last (m + 4)]).eval I
        vPrev 0 = ((D + 1 : ℕ) : R) ^ (m + 1) := by
      rw [Circuit.eval_mapInputs, hstep.1]
      simp only [Function.comp_apply, Matrix.cons_val]
      rw [h3, h2, pow_succ]
    have hstep1 : ((koiranStepCircuit D).mapInputs ![0, 1, 2, 3, Fin.last (m + 4)]).eval I
        vPrev 1 = (koiranSeq L D (m + 1) : R) := by
      rw [Circuit.eval_mapInputs, hstep.2]
      simp only [Function.comp_apply, Matrix.cons_val]
      rw [h1, h3, h2, hcur, ← pow_succ]
      simp [koiranSeq]
    have hval : ∀ i : Fin (m + 6),
        (koiranPrefixCircuit L D (m + 1)).eval I Fin.elim0 i =
          Fin.append vPrev
            (((koiranStepCircuit D).mapInputs ![0, 1, 2, 3, Fin.last (m + 4)]).eval I vPrev)
            (koiranExtendOutput m i) := by
      intro i
      simp [koiranPrefixCircuit, Circuit.eval_comp, Circuit.eval_comapOutputs, Circuit.eval_append,
        vPrev, I]
    have hleft : ∀ (a : ℕ) (ha : a < m + 5),
        Fin.append vPrev
          (((koiranStepCircuit D).mapInputs ![0, 1, 2, 3, Fin.last (m + 4)]).eval I vPrev)
          ⟨a, by omega⟩ = vPrev ⟨a, ha⟩ := fun a ha ↦
      Fin.append_left vPrev _ ⟨a, ha⟩
    have hright : ∀ (b : Fin 2),
        Fin.append vPrev
          (((koiranStepCircuit D).mapInputs ![0, 1, 2, 3, Fin.last (m + 4)]).eval I vPrev)
          ⟨m + 5 + b.val, by omega⟩ =
          ((koiranStepCircuit D).mapInputs ![0, 1, 2, 3, Fin.last (m + 4)]).eval I vPrev b :=
      fun b ↦ Fin.append_right vPrev _ b
    refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
    · rw [hval 0]; simp only [koiranExtendOutput, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      exact (hleft 0 (by omega)).trans h0
    · rw [hval 1]; simp only [koiranExtendOutput, Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte]
      exact (hleft 1 (by omega)).trans h1
    · rw [hval 2]; simp only [koiranExtendOutput, Fin.val_two, Nat.lt_succ_self, ↓reduceIte]
      exact (hleft 2 (by omega)).trans h2
    · rw [hval 3]
      simp only [koiranExtendOutput, show (3 : Fin (m + 6)).val = 3 from rfl,
        lt_self_iff_false, ↓reduceIte]
      exact (hright 0).trans hstep0
    · rw [hval ⟨4 + j, by omega⟩]
      by_cases hjm : j ≤ m
      · have h1' : ¬ 4 + j < 3 := by omega
        have h2' : ¬ 4 + j = 3 := by omega
        have h3' : 4 + j < m + 5 := by omega
        simp only [koiranExtendOutput, h1', h2', h3', ↓reduceIte]
        exact (hleft (4 + j) h3').trans (hseq j hjm)
      · have hjeq : j = m + 1 := by omega
        subst hjeq
        have h1' : ¬ 4 + (m + 1) < 3 := by omega
        have h2' : ¬ 4 + (m + 1) = 3 := by omega
        have h3' : ¬ 4 + (m + 1) < m + 5 := by omega
        simp only [koiranExtendOutput, h1', h2', h3', ↓reduceIte]
        exact (hright 1).trans hstep1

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
  have hcast_all (p : MvPolynomial (Fin k) ℤ) :
      MvPolynomial.eval₂ (Int.castRingHom ℝ) α p =
        ((MvPolynomial.eval (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ)) p : ℤ) : ℝ) := by
    simpa [α, MvPolynomial.eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℝ)
        (fun j : Fin k ↦ (koiranSeq L D j.val : ℤ))).symm
  have hnz : ∀ h ∈ P, h ≠ 0 → MvPolynomial.eval₂ (Int.castRingHom ℝ) α h ≠ 0 := by
    intro h hP h0
    rw [hcast_all h]
    exact Int.cast_ne_zero.2 (eval_koiranSeq_ne_zero h0 (hdeg h hP) (hcoeff h hP))
  let U : Set (Fin k → ℝ) :=
    ⋂ h ∈ P.filter (· ≠ 0),
      {y : Fin k → ℝ |
        SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) =
          SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) α h)}
  have hU_open : IsOpen U := by
    refine isOpen_biInter_finset fun h hh ↦ ?_
    have h0 : h ≠ 0 := (Finset.mem_filter.1 hh).2
    have hcont : Continuous (fun y : Fin k → ℝ ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) y h) := by
      simpa only [← MvPolynomial.eval_map] using
        MvPolynomial.continuous_eval (MvPolynomial.map (Int.castRingHom ℝ) h)
    rcases lt_or_gt_of_ne (hnz h (Finset.mem_filter.1 hh).1 h0) with hneg | hpos
    · simpa [sign_neg hneg, sign_eq_neg_one_iff] using isOpen_lt hcont continuous_const
    · simpa [sign_pos hpos, sign_eq_one_iff] using isOpen_lt continuous_const hcont
  have hU_ne : U.Nonempty := ⟨α, by simp [U]⟩
  obtain ⟨y, hyU, hyS⟩ := hdense.inter_open_nonempty U hU_open hU_ne
  refine (hdet y α ?_).1 hyS
  intro h hP
  by_cases h0 : h = 0
  · subst h0; simp
  · exact mem_iInter₂.1 hyU h (Finset.mem_filter.2 ⟨hP, h0⟩)

end Cslib.Circuits.Arithmetic
