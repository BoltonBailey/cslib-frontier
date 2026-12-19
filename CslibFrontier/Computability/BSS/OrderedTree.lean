/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.AlgTree
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered algebraic computation trees and uniform ordered BSS machines

Specializes the branch-parameterized `Cslib.BSS.AlgTree` and `Cslib.BSS.BSSMachine` models to
strict positivity branching `PosBranch` (`OrdAlgTree R σ α := AlgTree R σ α PosBranch`,
`OrdBSSMachine R := BSSMachine R PosBranch`, testing `0 < v` vs `v ≤ 0`, which subsumes `<`, `≤`,
`=`, `≠`) over **every** linearly ordered field `[Field R] [LinearOrder R] [IsStrictOrderedRing R]`
(including countable `ℚ`, `ℝ`, real algebraic numbers, and non-Archimedean Puiseux fields —
requiring zero topology, completeness, or Baire category).

This module develops classical ordered algebraic complexity theory
(`[BlumShubSmale1989]`, `[Burgisser2000]`, `[Strassen1973b]`). Its core technical engine is the
constructive lexicographic-sign Cauchy root-bound lemma `Cslib.BSS.exists_eval_pos_and_ne_zero`,
together with the univariate positivity bounds `cauchyBound` / `posRadius`, the
ring-hom-parameterized symbolic trace `lexTraceMod`, rational extraction
`OrdAlgTree.exists_rational_repr`, and the fixed-width 5-slot compiler
`BSSMachine.toOrdBSSMachine` placing `permFamily` and `hcFamily` in `SumFP_OrdBSS R`.

## Main definitions

* `Cslib.BSS.OrdAlgTree`, `Cslib.BSS.OrdBSSMachine`: ordered specializations (`PosBranch`) of
  `AlgTree` and `BSSMachine`.
* `Cslib.BSS.isLexPos`, `Cslib.BSS.cauchyBound`, `Cslib.BSS.posRadius`: lexicographic positivity
  and topology-free univariate positivity radii over linearly ordered fields.
* `Cslib.BSS.OrdLexTrace`, `Cslib.BSS.AlgTree.lexTraceMod`, `Cslib.BSS.AlgTree.lexTrace`:
  unified ring-hom-parameterized symbolic rational trace along the lexicographic-sign path.
* `Cslib.BSS.BSSMachine.toOrdBSSMachine`: 5-slot compilation of equality-branching `BSSMachine`s
  into `OrdBSSMachine`s.
* `Cslib.BSS.FP_OrdBSS`, `Cslib.BSS.FP_OrdBSS_poly`, `Cslib.BSS.FP_OrdADT_poly`,
  `Cslib.BSS.SumFP_OrdBSS`, `Cslib.BSS.SumFP_OrdBSS_poly`, `Cslib.BSS.SumFP_OrdADT_poly`: ordered
  specializations (`PosBranch`) of uniform BSS, polynomial-advice BSS, and polynomial-depth
  algebraic tree classes.

## Main results

* `Cslib.BSS.eval_pos_of_cauchyBound_le`, `Cslib.BSS.eval_pos_of_le_posRadius`,
  `Cslib.BSS.exists_eval_pos_and_ne_zero`: constructive topology-free univariate positivity radii
  and lexicographic-sign Cauchy root-bound witness over every linearly ordered field `R`.
* `Cslib.BSS.AlgTree.lexTraceModFrom_invariants`, `Cslib.BSS.AlgTree.lexTraceModFrom_sound`,
  `Cslib.BSS.AlgTree.synthesis_lexTraceModFrom`,
  `Cslib.BSS.AlgTree.lexTraceModFrom_divFree_totalDegree_le`: unified ordered trace invariants,
  soundness, synthesis, and division-free degree bounds.
* `Cslib.BSS.OrdAlgTree.exists_rational_repr`: lex-sign path rational extraction with `HasCircuit`
  size `≤ 5 * T.depth + 3`.
* `Cslib.BSS.FP_BSS_subset_FP_OrdBSS`, `Cslib.BSS.FP_BSS_poly_subset_FP_OrdBSS_poly`,
  `Cslib.BSS.SumFP_BSS_subset_SumFP_OrdBSS`, `Cslib.BSS.SumFP_BSS_poly_subset_SumFP_OrdBSS_poly`:
  equality-branching to ordered-branching class inclusions.
* `Cslib.BSS.permFamily_mem_SumFP_OrdBSS`, `Cslib.BSS.hcFamily_mem_SumFP_OrdBSS`: explicit uniform
  ordered BSS membership of `permFamily R` and `hcFamily R` in `SumFP_OrdBSS R`.

## References

* [L. Blum, M. Shub, S. Smale, *On a Theory of Computation and Complexity over the Real Numbers*]
  [BlumShubSmale1989] (ordered BSS model; primary text not checked for section-level locators)
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
  (ordered algebraic classes and `∑·FP_R^≤`)
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b] (division elimination)
-/

public section

namespace Cslib.BSS

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Finset

universe u

/-! ### Section 1: Ordered specialization of `BSSMachine` -/

/-- Uniform ordered Blum–Shub–Smale machine over `R` with strict positivity branching
(specialization of `BSSMachine R PosBranch`). -/
abbrev OrdBSSMachine (R : Type u) := BSSMachine R PosBranch

/-! ### Section 2: Constructive lexicographic-sign Cauchy root-bound lemma -/

section LexSignCauchy

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Recursive lexicographic positivity on `MvPolynomial (Fin k) R`: positive constant term for
`k = 0`, and lexicographically positive leading coefficient in `X 0` for `k + 1`. -/
@[expose] noncomputable def isLexPos : ∀ {k : ℕ}, MvPolynomial (Fin k) R → Prop
  | 0, p => 0 < MvPolynomial.eval Fin.elim0 p
  | _ + 1, p => isLexPos (MvPolynomial.finSuccEquiv R _ p).leadingCoeff

omit [IsStrictOrderedRing R] in
theorem not_isLexPos_zero : ∀ {k : ℕ}, ¬ isLexPos (0 : MvPolynomial (Fin k) R)
  | 0 => by simp [isLexPos]
  | _ + 1 => by
      simpa only [isLexPos, map_zero, Polynomial.leadingCoeff_zero] using not_isLexPos_zero

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem eq_zero_of_eval_elim0 {p : MvPolynomial (Fin 0) R}
    (h0 : MvPolynomial.eval Fin.elim0 p = 0) : p = 0 := by
  rw [MvPolynomial.eq_C_of_isEmpty p] at h0 ⊢
  rw [MvPolynomial.eval_C] at h0
  rw [h0, map_zero]

theorem isLexPos_or_neg : ∀ {k : ℕ} {p : MvPolynomial (Fin k) R},
    p ≠ 0 → isLexPos p ∨ isLexPos (-p)
  | 0, p, hp => by
      rcases lt_or_gt_of_ne (fun h0 => hp (eq_zero_of_eval_elim0 h0)) with hlt | hgt
      · exact Or.inr (by simp [isLexPos, hlt])
      · exact Or.inl hgt
  | k + 1, p, hp => by
      have hq : MvPolynomial.finSuccEquiv R k p ≠ 0 := fun h0 =>
        hp ((MvPolynomial.finSuccEquiv R k).injective (by rw [h0, map_zero]))
      have hlc : (MvPolynomial.finSuccEquiv R k p).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hq
      rcases isLexPos_or_neg hlc with hpos | hneg
      · exact Or.inl hpos
      · right
        simpa only [isLexPos, map_neg, Polynomial.leadingCoeff_neg] using hneg

theorem isLexPos_neg_of_not {k : ℕ} {p : MvPolynomial (Fin k) R}
    (hp : p ≠ 0) (hnot : ¬ isLexPos p) : isLexPos (-p) :=
  (isLexPos_or_neg hp).resolve_left hnot

/-- Explicit univariate Cauchy bound `1 + (∑_{i < d} |c_i|) / lc(q)` above which any univariate
polynomial with positive leading coefficient is strictly positive. -/
@[expose] noncomputable def cauchyBound (q : Polynomial R) : R :=
  1 + (∑ i ∈ Finset.range q.natDegree, |q.coeff i|) / q.leadingCoeff

theorem one_le_cauchyBound {q : Polynomial R} (hlc : 0 < q.leadingCoeff) :
    1 ≤ cauchyBound q := by
  unfold cauchyBound
  have hsum : 0 ≤ ∑ i ∈ Finset.range q.natDegree, |q.coeff i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdiv : 0 ≤ (∑ i ∈ Finset.range q.natDegree, |q.coeff i|) / q.leadingCoeff :=
    div_nonneg hsum hlc.le
  linarith

private theorem neg_sum_abs_mul_le_sum {n : ℕ} (c b : ℕ → R) (B : R)
    (hb0 : ∀ i ∈ Finset.range n, 0 ≤ b i) (hbB : ∀ i ∈ Finset.range n, b i ≤ B) :
    -((∑ i ∈ Finset.range n, |c i|) * B) ≤ ∑ i ∈ Finset.range n, c i * b i := by
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i hi =>
    (neg_le_neg (mul_le_mul_of_nonneg_left (hbB i hi) (abs_nonneg _))).trans ?_
  rw [← neg_mul]
  exact mul_le_mul_of_nonneg_right (neg_abs_le _) (hb0 i hi)

theorem eval_pos_of_cauchyBound_le {q : Polynomial R} (hlc : 0 < q.leadingCoeff)
    {t : R} (ht : cauchyBound q ≤ t) : 0 < q.eval t := by
  have ht1 : 1 ≤ t := (one_le_cauchyBound hlc).trans ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
  cases hd : q.natDegree with
  | zero => simp [hlc]
  | succ d =>
    have hlow := neg_sum_abs_mul_le_sum (fun i => q.coeff i) (fun i => t ^ i) (t ^ d)
      (fun i _ => pow_nonneg ht0.le i)
      (fun i hi => pow_le_pow_right₀ ht1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    have hmul_gt : ∑ i ∈ Finset.range (d + 1), |q.coeff i| < q.leadingCoeff * t := by
      unfold cauchyBound at ht
      rw [hd] at ht
      have h1 := mul_le_mul_of_nonneg_left ht hlc.le
      rw [mul_add, mul_one, mul_div_cancel₀ _ hlc.ne'] at h1
      linarith
    have hlead : (∑ i ∈ Finset.range (d + 1), |q.coeff i|) * t ^ d <
        q.leadingCoeff * t ^ (d + 1) := by
      rw [pow_succ', ← mul_assoc]
      exact mul_lt_mul_of_pos_right hmul_gt (pow_pos ht0 d)
    linarith

/-- Topology-free univariate positivity radius at `0`: for `q : Polynomial R` with `0 < q.coeff 0`,
`q.eval δ > 0` for every `0 < δ ≤ posRadius q`. -/
@[expose] noncomputable def posRadius (q : Polynomial R) : R :=
  min 1 (q.coeff 0 / (2 * (1 + ∑ i ∈ Finset.range q.natDegree, |q.coeff (i + 1)|)))

theorem posRadius_pos {q : Polynomial R} (hq0 : 0 < q.coeff 0) : 0 < posRadius q := by
  unfold posRadius
  have hsum : 0 ≤ ∑ i ∈ Finset.range q.natDegree, |q.coeff (i + 1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hden : 0 < 2 * (1 + ∑ i ∈ Finset.range q.natDegree, |q.coeff (i + 1)|) := by linarith
  exact lt_min zero_lt_one (div_pos hq0 hden)

theorem eval_pos_of_le_posRadius {q : Polynomial R} (hq0 : 0 < q.coeff 0)
    {δ : R} (hδ0 : 0 < δ) (hδ : δ ≤ posRadius q) : 0 < q.eval δ := by
  have hδ1 : δ ≤ 1 := hδ.trans (min_le_left _ _)
  set M : R := ∑ i ∈ Finset.range q.natDegree, |q.coeff (i + 1)|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hden : 0 < 2 * (1 + M) := by linarith
  have hδM : M * δ < q.coeff 0 := by
    have hmul : (2 * (1 + M)) * δ ≤ q.coeff 0 := by
      have := mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) hden.le
      rwa [mul_div_cancel₀ _ hden.ne'] at this
    nlinarith
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  have htail := neg_sum_abs_mul_le_sum (n := q.natDegree) (fun i => q.coeff (i + 1))
    (fun i => δ ^ (i + 1)) δ (fun i _ => pow_nonneg hδ0.le _)
    (fun i _ => by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hδ0.le hδ1) hδ0.le).trans_eq (mul_one δ))
  linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem eval_finSuccEquiv_eq {k : ℕ} (p : MvPolynomial (Fin (k + 1)) R)
    (x₀ : R) (xTail : Fin k → R) :
    MvPolynomial.eval (Fin.cons x₀ xTail) p =
      ((MvPolynomial.finSuccEquiv R k p).map (MvPolynomial.eval xTail)).eval x₀ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

/-- **Constructive lexicographic-sign Cauchy root-bound witness (topology-free):** over **every**
linearly ordered field `[Field R] [LinearOrder R] [IsStrictOrderedRing R]` (including `ℚ`, `ℝ`,
real algebraic fields, and non-Archimedean Puiseux fields), for any finite list `gs` of
lexicographically positive polynomials and any nonzero `h`, there exists `x : Fin k → R` where
every `g ∈ gs` evaluates strictly positively and `h` evaluates to a nonzero element. -/
theorem exists_eval_pos_and_ne_zero :
    ∀ {k : ℕ} (gs : List (MvPolynomial (Fin k) R)) (h : MvPolynomial (Fin k) R),
      (∀ g ∈ gs, isLexPos g) → h ≠ 0 →
      ∃ x : Fin k → R, (∀ g ∈ gs, 0 < MvPolynomial.eval x g) ∧ MvPolynomial.eval x h ≠ 0
  | 0, gs, _, hgs, hh =>
      ⟨Fin.elim0, hgs, fun h0 => hh (eq_zero_of_eval_elim0 h0)⟩
  | k + 1, gs, h, hgs, hh => by
      classical
      let gs' : List (MvPolynomial (Fin k) R) :=
        gs.map fun g => (MvPolynomial.finSuccEquiv R k g).leadingCoeff
      let h' : MvPolynomial (Fin k) R := (MvPolynomial.finSuccEquiv R k h).leadingCoeff
      have hgs' : ∀ g' ∈ gs', isLexPos g' := by
        intro g' hg'
        rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
        exact hgs g hg
      have hh' : h' ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 =>
        hh ((MvPolynomial.finSuccEquiv R k).injective (by rw [h0, map_zero]))
      obtain ⟨xTail, hxTail_pos, hxTail_h⟩ := exists_eval_pos_and_ne_zero gs' h' hgs' hh'
      let q_g : MvPolynomial (Fin (k + 1)) R → Polynomial R :=
        fun g => (MvPolynomial.finSuccEquiv R k g).map (MvPolynomial.eval xTail)
      let q_h : Polynomial R := q_g h
      have hqh_ne : q_h ≠ 0 := by
        intro h0
        have hlc := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero
          (MvPolynomial.eval xTail) (p := MvPolynomial.finSuccEquiv R k h) hxTail_h
        dsimp only [q_h, q_g] at h0
        rw [h0, Polynomial.leadingCoeff_zero] at hlc
        exact hxTail_h hlc.symm
      let S : Finset R := insert (1 : R) (gs.toFinset.image fun g => cauchyBound (q_g g))
      let M : R := S.max' (Finset.insert_nonempty _ _)
      have hM_ge (g : MvPolynomial (Fin (k + 1)) R) (hg : g ∈ gs) : cauchyBound (q_g g) ≤ M :=
        Finset.le_max' S _ (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨g, List.mem_toFinset.mpr hg, rfl⟩))
      let cand : Finset R := (Finset.range (q_h.natDegree + 1)).image (fun j : ℕ => M + (j : R))
      have hinj : Function.Injective (fun j : ℕ => M + (j : R)) :=
        fun a b hab => Nat.cast_injective (add_left_cancel hab)
      have hlt : q_h.natDegree < cand.card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
        omega
      obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ :=
        Polynomial.exists_mem_eval_ne_zero_of_natDegree_lt hqh_ne hlt
      rcases Finset.mem_image.mp hx₀_mem with ⟨j, _, rfl⟩
      have hx₀_ge : M ≤ M + (j : R) := le_add_of_nonneg_right (Nat.cast_nonneg j)
      refine ⟨Fin.cons (M + (j : R)) xTail, fun g hg => ?_, ?_⟩
      · rw [eval_finSuccEquiv_eq]
        have hlc_pos : 0 < MvPolynomial.eval xTail (MvPolynomial.finSuccEquiv R k g).leadingCoeff :=
          hxTail_pos _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
        have hlc_eq : (q_g g).leadingCoeff =
            MvPolynomial.eval xTail (MvPolynomial.finSuccEquiv R k g).leadingCoeff :=
          Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc_pos.ne'
        exact eval_pos_of_cauchyBound_le (hlc_eq ▸ hlc_pos) ((hM_ge g hg).trans hx₀_ge)
      · rwa [eval_finSuccEquiv_eq]

end LexSignCauchy

/-! ### Section 3: Unified ring-hom-parameterized lex-sign trace and rational extraction -/

/-- Result of tracing an `OrdAlgTree` symbolically along its unique lexicographic-sign path modulo
a ring homomorphism `φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R`. -/
structure OrdLexTrace (R : Type u) (σ : Type*) (α : ℕ → Type*) [CommSemiring R] where
  /-- Number of symbolic values computed along the traced path. -/
  len : ℕ
  /-- Leaf outcome reached along the lex-sign path (`none` indicates generic division by zero). -/
  outcome : Option (α len)
  /-- Symbolic rational fractions computed along the path. -/
  vals : Fin len → SymRat R σ
  /-- Guard polynomials `g` with `isLexPos (φ g)` forcing execution along the traced path. -/
  posGuards : List (MvPolynomial σ R)
  /-- Numerators satisfying `φ E = 0` encountered along the path. -/
  zeroTests : List (MvPolynomial σ R)

/-- Trace `T : OrdAlgTree R σ α m` symbolically along its lexicographic-sign path modulo `φ`. -/
noncomputable def AlgTree.lexTraceModFrom {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {σ : Type*} {α : ℕ → Type*} {k : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R) :
    {m : ℕ} → (Fin m → SymRat R σ) → List (MvPolynomial σ R) → List (MvPolynomial σ R) →
      OrdAlgTree R σ α m → OrdLexTrace R σ α
  | m, vals, gs, Es, .leaf out => ⟨m, some out, vals, gs, Es⟩
  | _, vals, gs, Es, .comp .add a b next =>
      next.lexTraceModFrom φ (SymRat.appendOpStep vals .add a b) gs Es
  | _, vals, gs, Es, .comp .sub a b next =>
      next.lexTraceModFrom φ (SymRat.appendOpStep vals .sub a b) gs Es
  | _, vals, gs, Es, .comp .mul a b next =>
      next.lexTraceModFrom φ (SymRat.appendOpStep vals .mul a b) gs Es
  | m, vals, gs, Es, .comp .div a b next =>
      let fb := b.symRat vals
      let sb := φ fb.num
      @ite _ (sb = 0) (Classical.propDecidable _) ⟨m, none, vals, gs, fb.num :: Es⟩
        (@ite _ (isLexPos sb) (Classical.propDecidable _)
          (next.lexTraceModFrom φ (Fin.snoc vals (AlgOp.div.symRat (a.symRat vals) fb))
            (fb.num :: gs) Es)
          (next.lexTraceModFrom φ (Fin.snoc vals (AlgOp.div.symRat (a.symRat vals) fb))
            ((-fb.num) :: gs) Es))
  | _, vals, gs, Es, .branch .pos v pos nonpos =>
      let fv := v.symRat vals
      let s := fv.num * fv.den
      @ite _ (isLexPos (φ s)) (Classical.propDecidable _)
        (pos.lexTraceModFrom φ vals (s :: gs) Es)
        (@ite _ (φ fv.num = 0) (Classical.propDecidable _)
          (nonpos.lexTraceModFrom φ vals gs (fv.num :: Es))
          (nonpos.lexTraceModFrom φ vals ((-s) :: gs) Es))

/-- Trace `T : OrdAlgTree R σ α` from the root along its lexicographic-sign path modulo `φ`. -/
@[expose] noncomputable def AlgTree.lexTraceMod {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {σ : Type*} {α : ℕ → Type*} {k : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R) (T : OrdAlgTree R σ α) :
    OrdLexTrace R σ α :=
  T.lexTraceModFrom φ Fin.elim0 [] []

/-- Trace `T : OrdAlgTree R (Fin k) α` from the root along its full-space lex-sign path. -/
@[expose] noncomputable def AlgTree.lexTrace {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {k : ℕ} {α : ℕ → Type*} (T : OrdAlgTree R (Fin k) α) :
    OrdLexTrace R (Fin k) α :=
  T.lexTraceMod (RingHom.id _)

section OrdTraceProps

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

open scoped Classical in
private theorem lexTraceModFrom_comp_div_ite {σ : Type*} {α : ℕ → Type*} {k m : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R)
    {vals : Fin m → SymRat R σ} {gs Es : List (MvPolynomial σ R)}
    {a b : AlgArg R σ m} {next : OrdAlgTree R σ α (m + 1)} :
    (AlgTree.comp .div a b next).lexTraceModFrom φ vals gs Es =
      if φ (b.symRat vals).num = 0 then ⟨m, none, vals, gs, (b.symRat vals).num :: Es⟩
      else next.lexTraceModFrom φ (SymRat.appendOpStep vals .div a b)
        ((if isLexPos (φ (b.symRat vals).num) then (b.symRat vals).num else -(b.symRat vals).num)
          :: gs) Es := by
  dsimp only [AlgTree.lexTraceModFrom, SymRat.appendOpStep]
  split_ifs <;> rfl

open scoped Classical in
private theorem lexTraceModFrom_branch_ite {σ : Type*} {α : ℕ → Type*} {k m : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R)
    {vals : Fin m → SymRat R σ} {gs Es : List (MvPolynomial σ R)}
    {v : AlgArg R σ m} {pos nonpos : OrdAlgTree R σ α m} :
    (AlgTree.branch .pos v pos nonpos).lexTraceModFrom φ vals gs Es =
      if isLexPos (φ ((v.symRat vals).num * (v.symRat vals).den)) then
        pos.lexTraceModFrom φ vals (((v.symRat vals).num * (v.symRat vals).den) :: gs) Es
      else if φ (v.symRat vals).num = 0 then
        nonpos.lexTraceModFrom φ vals gs ((v.symRat vals).num :: Es)
      else
        nonpos.lexTraceModFrom φ vals
          ((-((v.symRat vals).num * (v.symRat vals).den)) :: gs) Es := by
  dsimp only [AlgTree.lexTraceModFrom]
  split_ifs <;> rfl

private theorem lexTraceModFrom_branch_neg_guard {σ : Type*} {k m : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R) {vals : Fin m → SymRat R σ}
    (hvals : ∀ j, φ (vals j).den ≠ 0) (v : AlgArg R σ m)
    (hlp : ¬ isLexPos (φ ((v.symRat vals).num * (v.symRat vals).den)))
    (h0 : φ (v.symRat vals).num ≠ 0) :
    isLexPos (φ (-((v.symRat vals).num * (v.symRat vals).den))) := by
  have hsne : φ ((v.symRat vals).num * (v.symRat vals).den) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero h0 (algArg_symRat_den_not_P (P := fun p => φ p = 0) (by simp) hvals v)
  rw [map_neg]
  exact isLexPos_neg_of_not hsne hlp

open scoped Classical in
private theorem lexTraceModFrom_div_guard {σ : Type*} {k : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R) (p : MvPolynomial σ R) (h0 : φ p ≠ 0) :
    let g₀ : MvPolynomial σ R := if isLexPos (φ p) then p else -p
    isLexPos (φ g₀) ∧ ∀ x : σ → R, 0 < MvPolynomial.eval x g₀ → MvPolynomial.eval x p ≠ 0 := by
  intro g₀
  refine ⟨?_, fun x hgx => ?_⟩
  · dsimp only [g₀]
    split_ifs with hlp
    · exact hlp
    · rw [map_neg]
      exact isLexPos_neg_of_not h0 hlp
  · dsimp only [g₀] at hgx
    split_ifs at hgx
    · exact hgx.ne'
    · rw [map_neg] at hgx
      linarith

/-- Unified invariants of `AlgTree.lexTraceModFrom` for any ring hom `φ`. -/
theorem AlgTree.lexTraceModFrom_invariants {σ : Type*} {α : ℕ → Type*} {k : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R) :
    ∀ {m : ℕ} (T : OrdAlgTree R σ α m) (vals : Fin m → SymRat R σ)
      (gs : List (MvPolynomial σ R)) (Es : List (MvPolynomial σ R)),
      (∀ g ∈ gs, isLexPos (φ g)) → (∀ E ∈ Es, φ E = 0) → (∀ j, φ (vals j).den ≠ 0) →
      let res := T.lexTraceModFrom φ vals gs Es
      (∀ g ∈ res.posGuards, isLexPos (φ g)) ∧
      (∀ g ∈ gs, g ∈ res.posGuards) ∧
      (∀ E ∈ res.zeroTests, φ E = 0) ∧
      (∀ E ∈ Es, E ∈ res.zeroTests) ∧
      (∀ j, φ (res.vals j).den ≠ 0)
  | _, .leaf _, _, _, _, hgs, hEs, hvals => ⟨hgs, fun _ h => h, hEs, fun _ h => h, hvals⟩
  | _, .comp op a b next, vals, gs, Es, hgs, hEs, hvals => by
      let P : MvPolynomial σ R → Prop := fun p => φ p = 0
      have hP1 : ¬ P 1 := by simp [P]
      have hPmul : ∀ p q, P (p * q) → P p ∨ P q := fun _ _ h =>
        mul_eq_zero.mp (by simpa only [P, map_mul] using h)
      cases op with
      | add | sub | mul =>
        dsimp only [AlgTree.lexTraceModFrom]
        exact AlgTree.lexTraceModFrom_invariants φ next _ gs Es hgs hEs
          (symRat_nondiv_den_not_P (P := P) hP1 hPmul hvals _ (by decide) a b)
      | div =>
        rw [lexTraceModFrom_comp_div_ite]
        by_cases h0 : φ (b.symRat vals).num = 0
        · rw [ite_eq_left h0]
          exact ⟨hgs, fun _ h => h, List.forall_mem_cons.mpr ⟨h0, hEs⟩,
            fun _ hE => List.mem_cons_of_mem _ hE, hvals⟩
        · rw [ite_eq_right h0]
          obtain ⟨hg₀, _⟩ := lexTraceModFrom_div_guard φ (b.symRat vals).num h0
          obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.lexTraceModFrom_invariants φ next _ _ Es
            (List.forall_mem_cons.mpr ⟨hg₀, hgs⟩) hEs
            (symRat_div_den_not_P (P := P) hPmul hvals a b h0)
          exact ⟨h1, fun g hg => h2 g (List.mem_cons_of_mem _ hg), h3, h4, h5⟩
  | _, .branch .pos v pos nonpos, vals, gs, Es, hgs, hEs, hvals => by
      rw [lexTraceModFrom_branch_ite]
      by_cases hlp : isLexPos (φ ((v.symRat vals).num * (v.symRat vals).den))
      · rw [ite_eq_left hlp]
        obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.lexTraceModFrom_invariants φ pos vals _ Es
          (List.forall_mem_cons.mpr ⟨hlp, hgs⟩) hEs hvals
        exact ⟨h1, fun g hg => h2 g (List.mem_cons_of_mem _ hg), h3, h4, h5⟩
      · rw [ite_eq_right hlp]
        by_cases h0 : φ (v.symRat vals).num = 0
        · rw [ite_eq_left h0]
          obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.lexTraceModFrom_invariants φ nonpos vals gs _ hgs
            (List.forall_mem_cons.mpr ⟨h0, hEs⟩) hvals
          exact ⟨h1, h2, h3, fun E hE => h4 E (List.mem_cons_of_mem _ hE), h5⟩
        · rw [ite_eq_right h0]
          obtain ⟨h1, h2, h3, h4, h5⟩ := AlgTree.lexTraceModFrom_invariants φ nonpos vals _ Es
            (List.forall_mem_cons.mpr ⟨lexTraceModFrom_branch_neg_guard φ hvals v hlp h0, hgs⟩)
            hEs hvals
          exact ⟨h1, fun g hg => h2 g (List.mem_cons_of_mem _ hg), h3, h4, h5⟩

/-- Unified semantic soundness of `AlgTree.lexTraceModFrom` for any ring hom `φ`. -/
theorem AlgTree.lexTraceModFrom_sound {σ : Type*} {α : ℕ → Type*} {k : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R) :
    ∀ {m : ℕ} (T : OrdAlgTree R σ α m) (vals : Fin m → SymRat R σ) (cvals : Fin m → R)
      (gs : List (MvPolynomial σ R)) (Es : List (MvPolynomial σ R)) (x : σ → R),
      (∀ g ∈ gs, isLexPos (φ g)) → (∀ E ∈ Es, φ E = 0) → (∀ j, φ (vals j).den ≠ 0) →
      RatValsMatch x vals cvals →
      let res := T.lexTraceModFrom φ vals gs Es
      (∀ g ∈ res.posGuards, 0 < MvPolynomial.eval x g) →
      (∀ E ∈ res.zeroTests, MvPolynomial.eval x E = 0) →
      match res.outcome with
      | none => T.runFrom x cvals = none
      | some out => ∃ cvals' : Fin res.len → R, T.runFrom x cvals = some ⟨res.len, out, cvals'⟩ ∧
          RatValsMatch x res.vals cvals'
  | _, .leaf out, _, cvals, _, _, _, _, _, _, hm, _, _ => ⟨cvals, AlgTree.runFrom_leaf .., hm⟩
  | _, .comp op a b next, vals, cvals, gs, Es, x, hgs, hEs, hvals, hm, hpos, hzero => by
      let P : MvPolynomial σ R → Prop := fun p => φ p = 0
      have hP1 : ¬ P 1 := by simp [P]
      have hPmul : ∀ p q, P (p * q) → P p ∨ P q := fun _ _ h =>
        mul_eq_zero.mp (by simpa only [P, map_mul] using h)
      cases op with
      | add | sub | mul =>
        first
        | rw [AlgTree.runFrom_comp_add]
        | rw [AlgTree.runFrom_comp_sub]
        | rw [AlgTree.runFrom_comp_mul]
        exact AlgTree.lexTraceModFrom_sound φ next _ _ gs Es x hgs hEs
          (symRat_nondiv_den_not_P (P := P) hP1 hPmul hvals _ (by decide) a b)
          (ratValsMatch_step_nondiv hm _ (by decide) a b) hpos hzero
      | div =>
        rw [AlgTree.runFrom_comp_div]
        rw [lexTraceModFrom_comp_div_ite] at hpos hzero ⊢
        by_cases h0 : φ (b.symRat vals).num = 0
        · rw [ite_eq_left h0] at hpos hzero ⊢
          have hbeval : b.eval x cvals = 0 := by
            rw [(eval_algArg_of_ratValsMatch hm b).2, hzero _ (List.mem_cons_self ..), zero_div]
          simp only [hbeval, ↓reduceIte]
        · rw [ite_eq_right h0] at hpos hzero ⊢
          have hvals' := symRat_div_den_not_P (P := P) hPmul hvals a b h0
          obtain ⟨hg₀, hne_of_pos⟩ := lexTraceModFrom_div_guard φ (b.symRat vals).num h0
          have hgs' : ∀ g ∈ _ :: gs, isLexPos (φ g) := List.forall_mem_cons.mpr ⟨hg₀, hgs⟩
          have hmem := (AlgTree.lexTraceModFrom_invariants φ next _ _ Es hgs' hEs
            hvals').2.1 _ (List.mem_cons_self ..)
          obtain ⟨hbeval_ne, hm'⟩ := ratValsMatch_step_div hm a b (hne_of_pos x (hpos _ hmem))
          simp only [hbeval_ne, ↓reduceIte]
          exact AlgTree.lexTraceModFrom_sound φ next _ _ _ Es x hgs' hEs hvals' hm' hpos hzero
  | _, .branch .pos v pos nonpos, vals, cvals, gs, Es, x, hgs, hEs, hvals, hm, hpos, hzero => by
      classical
      obtain ⟨_, hv⟩ := eval_algArg_of_ratValsMatch hm v
      rw [AlgTree.runFrom_branch]
      simp only [branchPred_pos]
      rw [lexTraceModFrom_branch_ite] at hpos hzero ⊢
      by_cases hlp : isLexPos (φ ((v.symRat vals).num * (v.symRat vals).den))
      · rw [ite_eq_left hlp] at hpos hzero ⊢
        have hgs' : ∀ g ∈ _ :: gs, isLexPos (φ g) := List.forall_mem_cons.mpr ⟨hlp, hgs⟩
        have hmem := (AlgTree.lexTraceModFrom_invariants φ pos vals _ Es hgs' hEs hvals).2.1
          _ (List.mem_cons_self ..)
        have hv_pos : 0 < v.eval x cvals := by
          rw [hv, div_pos_iff]
          exact mul_pos_iff.mp (by simpa only [map_mul] using hpos _ hmem)
        simp only [hv_pos, ↓reduceIte]
        exact AlgTree.lexTraceModFrom_sound φ pos vals cvals _ Es x hgs' hEs hvals hm hpos hzero
      · rw [ite_eq_right hlp] at hpos hzero ⊢
        by_cases h0 : φ (v.symRat vals).num = 0
        · rw [ite_eq_left h0] at hpos hzero ⊢
          have hEs' : ∀ E ∈ _ :: Es, φ E = 0 := List.forall_mem_cons.mpr ⟨h0, hEs⟩
          have hmem := (AlgTree.lexTraceModFrom_invariants φ nonpos vals gs _ hgs hEs'
            hvals).2.2.2.1 _ (List.mem_cons_self ..)
          have hnotpos : ¬ 0 < v.eval x cvals := by
            rw [hv, hzero _ hmem, zero_div]
            exact lt_irrefl 0
          simp only [hnotpos, ↓reduceIte]
          exact AlgTree.lexTraceModFrom_sound φ nonpos vals cvals gs _ x hgs hEs' hvals hm hpos
            hzero
        · rw [ite_eq_right h0] at hpos hzero ⊢
          have hgs' : ∀ g ∈ _ :: gs, isLexPos (φ g) :=
            List.forall_mem_cons.mpr ⟨lexTraceModFrom_branch_neg_guard φ hvals v hlp h0, hgs⟩
          have hmem := (AlgTree.lexTraceModFrom_invariants φ nonpos vals _ Es hgs' hEs
            hvals).2.1 _ (List.mem_cons_self ..)
          have hnotpos : ¬ 0 < v.eval x cvals := fun hgt => by
            have hneg_ev := hpos _ hmem
            rw [map_neg, map_mul] at hneg_ev
            rw [hv, div_pos_iff] at hgt
            linarith [mul_pos_iff.mpr hgt]
          simp only [hnotpos, ↓reduceIte]
          exact AlgTree.lexTraceModFrom_sound φ nonpos vals cvals _ Es x hgs' hEs hvals hm hpos
            hzero

/-- Root-level evaluation soundness of `T.lexTraceMod φ`. -/
theorem AlgTree.lexTraceMod_eval_sound {σ γ : Type*} {k : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R) (T : OrdAlgTree R σ (fun _ => γ))
    (x : σ → R)
    (hpos : ∀ g ∈ (T.lexTraceMod φ).posGuards, 0 < MvPolynomial.eval x g)
    (hzero : ∀ E ∈ (T.lexTraceMod φ).zeroTests, MvPolynomial.eval x E = 0) :
    T.eval x = (T.lexTraceMod φ).outcome := by
  have hs := AlgTree.lexTraceModFrom_sound φ T Fin.elim0 Fin.elim0 [] [] x
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    (fun j => j.elim0) (ratValsMatch_nil x) hpos hzero
  cases hout : (T.lexTraceMod φ).outcome with
  | none =>
    rw [show T.lexTraceModFrom φ Fin.elim0 [] [] = T.lexTraceMod φ from rfl, hout] at hs
    simp only [AlgTree.eval, AlgTree.evalFrom, hs, Option.map_none]
  | some out =>
    rw [show T.lexTraceModFrom φ Fin.elim0 [] [] = T.lexTraceMod φ from rfl, hout] at hs
    rcases hs with ⟨cvals', hrun, _⟩
    simp only [AlgTree.eval, AlgTree.evalFrom, hrun, Option.map_some]

/-- Simultaneous circuit synthesis bound along `lexTraceModFrom` (yielding `HasCircuit` bounds for
both all computed fractions `res.vals` and all zero-test polynomials `res.zeroTests`). -/
theorem AlgTree.synthesis_lexTraceModFrom {σ : Type*} {α : ℕ → Type*} {k n : ℕ} (e : σ ≃ Fin n)
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R) :
    ∀ {m : ℕ} (T : OrdAlgTree R σ α m) (vals : Fin m → SymRat R σ)
      (gs : List (MvPolynomial σ R)) (Es : List (MvPolynomial σ R)),
      let res := T.lexTraceModFrom φ vals gs Es
      Synthesis (arithInterpretationWith R (C : R → MvPolynomial (Fin n) R))
        (bssTraceStateSet e vals 1 Es) (bssTraceStateSet e res.vals 1 res.zeroTests) (5 * T.depth)
  | _, .leaf _, _, _, _ => Synthesis.of_subset Set.Subset.rfl
  | _, .comp op a b next, vals, gs, Es => by
      cases op with
      | add | sub | mul =>
        exact (synthesis_bssTraceCompOp e vals 1 Es _ a b
          (AlgTree.synthesis_lexTraceModFrom e φ next _ gs Es)).mono
          Set.Subset.rfl Set.Subset.rfl (by grind)
      | div =>
        rw [lexTraceModFrom_comp_div_ite]
        by_cases h0 : φ (b.symRat vals).num = 0
        · rw [ite_eq_left h0]
          exact (synthesis_bssTraceStep_cons_Es e vals 1 Es b).mono
            Set.Subset.rfl Set.Subset.rfl (by grind)
        · rw [ite_eq_right h0]
          exact (synthesis_bssTraceCompOp e vals 1 Es .div a b
            (AlgTree.synthesis_lexTraceModFrom e φ next _ _ Es)).mono
            Set.Subset.rfl Set.Subset.rfl (by grind)
  | _, .branch .pos v pos nonpos, vals, gs, Es => by
      rw [lexTraceModFrom_branch_ite]
      by_cases hlp : isLexPos (φ ((v.symRat vals).num * (v.symRat vals).den))
      · rw [ite_eq_left hlp]
        exact (AlgTree.synthesis_lexTraceModFrom e φ pos vals _ Es).mono
          Set.Subset.rfl Set.Subset.rfl (by grind)
      · rw [ite_eq_right hlp]
        by_cases h0 : φ (v.symRat vals).num = 0
        · rw [ite_eq_left h0]
          have hstep := synthesis_bssTraceStep_cons_Es e vals 1 Es v
          have ih := AlgTree.synthesis_lexTraceModFrom e φ nonpos vals gs
            ((v.symRat vals).num :: Es)
          exact (hstep.trans (ih.mono Set.subset_union_right Set.Subset.rfl le_rfl)).mono
            Set.Subset.rfl Set.Subset.rfl (by grind)
        · rw [ite_eq_right h0]
          exact (AlgTree.synthesis_lexTraceModFrom e φ nonpos vals _ Es).mono
            Set.Subset.rfl Set.Subset.rfl (by grind)

/-- Division-free total-degree bound on all `zeroTests` of `T.lexTraceModFrom φ`. -/
theorem AlgTree.lexTraceModFrom_divFree_totalDegree_le {σ : Type*} {α : ℕ → Type*} {k : ℕ}
    (φ : MvPolynomial σ R →+* MvPolynomial (Fin k) R) :
    ∀ {m : ℕ} (T : OrdAlgTree R σ α m) (vals : Fin m → SymRat R σ)
      (gs : List (MvPolynomial σ R)) (Es : List (MvPolynomial σ R)) (d : ℕ),
      T.IsDivFree →
      (∀ j, (vals j).den = 1 ∧ (vals j).num.totalDegree ≤ 2 ^ d) →
      (∀ E ∈ Es, E.totalDegree ≤ 2 ^ d) →
      ∀ E ∈ (T.lexTraceModFrom φ vals gs Es).zeroTests, E.totalDegree ≤ 2 ^ (d + T.mulDepth)
  | _, .leaf _, _, _, _, _, _, _, hEs, E, hE =>
      (hEs E hE).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | _, .comp op a b next, vals, gs, Es, d, hdf, hvals, hEs, E, hE => by
      rcases (AlgTree.isDivFree_comp op a b next).mp hdf with ⟨hndiv, hnext⟩
      exact AlgTree.divFree_comp_degree_bound (op := op) (a := a) (b := b) (next := next) hndiv
        hvals hEs fun hv' hEs' => by
          cases op with
          | add | sub | mul =>
            exact AlgTree.lexTraceModFrom_divFree_totalDegree_le φ next _ gs Es _ hnext hv' hEs'
              E hE
          | div => exact absurd rfl hndiv
  | _, .branch .pos v pos nonpos, vals, gs, Es, d, hdf, hvals, hEs, E, hE => by
      classical
      rcases (AlgTree.isDivFree_branch .pos v pos nonpos).mp hdf with ⟨hp, hn⟩
      dsimp only [AlgTree.lexTraceModFrom] at hE
      by_cases hlp : isLexPos (φ ((v.symRat vals).num * (v.symRat vals).den))
      · simp only [hlp, ↓reduceIte] at hE
        exact AlgTree.divFree_branch_le <| Or.inl <|
          AlgTree.lexTraceModFrom_divFree_totalDegree_le φ pos vals _ Es d hp hvals hEs E hE
      · simp only [hlp, ↓reduceIte] at hE
        by_cases h0 : φ (v.symRat vals).num = 0
        · simp only [h0, ↓reduceIte] at hE
          exact AlgTree.divFree_branch_le <| Or.inr <|
            AlgTree.lexTraceModFrom_divFree_totalDegree_le φ nonpos vals gs _ d hn hvals
              (AlgTree.divFree_zeroTests_cons hvals hEs v) E hE
        · simp only [h0, ↓reduceIte] at hE
          exact AlgTree.divFree_branch_le <| Or.inr <|
            AlgTree.lexTraceModFrom_divFree_totalDegree_le φ nonpos vals _ Es d hn hvals hEs E hE

/-- **Lexicographic-sign rational extraction for `OrdAlgTree` over every linearly ordered field
`R`:** if `T : OrdAlgTree R (Fin k) (AlgArg R (Fin k))` computes `eval · f` everywhere on `R ^ k`,
then there exist `N, D : MvPolynomial (Fin k) R` with `D ≠ 0`, `f * D = N`,
`HasCircuit N (5 * T.depth + 3)`, and `HasCircuit D (5 * T.depth + 3)`. -/
theorem OrdAlgTree.exists_rational_repr {k : ℕ} {f : MvPolynomial (Fin k) R}
    (T : OrdAlgTree R (Fin k) (AlgArg R (Fin k)))
    (hcomp : ∀ x : Fin k → R, T.evalArg x = some (MvPolynomial.eval x f)) :
    ∃ N D : MvPolynomial (Fin k) R,
      D ≠ 0 ∧ f * D = N ∧
      HasCircuit N (5 * T.depth + 3) ∧ HasCircuit D (5 * T.depth + 3) := by
  have hinv := AlgTree.lexTraceModFrom_invariants (RingHom.id (MvPolynomial (Fin k) R)) T
    Fin.elim0 [] [] (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
    (fun j => j.elim0)
  have hsound := fun x hx =>
    AlgTree.lexTraceModFrom_sound (RingHom.id (MvPolynomial (Fin k) R)) T Fin.elim0 Fin.elim0 [] []
      x (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil)
      (fun j => j.elim0) (ratValsMatch_nil x) hx
      (fun E hE => by have hE0 : E = 0 := hinv.2.2.1 E hE; rw [hE0, map_zero])
  cases hout : T.lexTrace.outcome with
  | none =>
    obtain ⟨x₀, hx₀_pos, _⟩ := exists_eval_pos_and_ne_zero T.lexTrace.posGuards
      (1 : MvPolynomial (Fin k) R) hinv.1 one_ne_zero
    have hs := hsound x₀ hx₀_pos
    rw [show T.lexTraceModFrom (RingHom.id _) Fin.elim0 [] [] = T.lexTrace from rfl, hout] at hs
    have h2 := hcomp x₀; simp only [AlgTree.evalArg, AlgTree.evalArgFrom, hs, Option.map_none] at h2
    exact nomatch h2
  | some out =>
    set fr := out.symRat T.lexTrace.vals
    have hD0 : fr.den ≠ 0 :=
      algArg_symRat_den_not_P (P := (· = 0)) one_ne_zero hinv.2.2.2.2 out
    have hsyn : Synthesis (arithInterpretationWith R (C : R → MvPolynomial (Fin k) R)) (inputs k)
        (bssTraceStateSet (Equiv.refl (Fin k)) T.lexTrace.vals 1 T.lexTrace.zeroTests)
        (2 + 5 * T.depth) :=
      (synthesis_initial_bssTraceStateSet (Equiv.refl (Fin k))).trans
        ((AlgTree.synthesis_lexTraceModFrom (Equiv.refl (Fin k)) (RingHom.id _) T
          Fin.elim0 [] []).mono
          Set.subset_union_right Set.Subset.rfl le_rfl)
    obtain ⟨hN, hD⟩ := hasCircuit_symRat_of_synthesis_traceStateSet hsyn out
    refine ⟨fr.num, fr.den, hD0, ?_, hN.mono (by omega), hD.mono (by omega)⟩
    by_contra hne
    obtain ⟨x₀, hx₀_pos, hx₀_diff⟩ :=
      exists_eval_pos_and_ne_zero T.lexTrace.posGuards (f * fr.den - fr.num) hinv.1
        (sub_ne_zero.mpr hne)
    have hs := hsound x₀ hx₀_pos
    rw [show T.lexTraceModFrom (RingHom.id _) Fin.elim0 [] [] = T.lexTrace from rfl, hout] at hs
    obtain ⟨cvals', hrun, hm⟩ := hs
    obtain ⟨hDx, hEv⟩ := eval_algArg_of_ratValsMatch hm out
    have heq : MvPolynomial.eval x₀ fr.num / MvPolynomial.eval x₀ fr.den = MvPolynomial.eval x₀ f :=
      Option.some.inj ((by simp only [AlgTree.evalArg, AlgTree.evalArgFrom, hrun, Option.map_some,
        hEv, fr] :
        T.evalArg x₀ = some (MvPolynomial.eval x₀ fr.num / MvPolynomial.eval x₀ fr.den)).symm.trans
        (hcomp x₀))
    exact hx₀_diff (by rw [map_sub, map_mul, ← heq, div_mul_cancel₀ _ hDx, sub_self])

end OrdTraceProps

/-! ### Section 4: Fixed-width 5-slot compiler `BSSMachine R → OrdBSSMachine R` -/

private def compileBSSInstr {R : Type u} [Zero R] {nw ni : ℕ} (k : ℕ)
    (instr : BSSInstr R nw ni EqBranch) : List (BSSInstr R (nw + 2) ni PosBranch) :=
  let lift (w : Fin nw) : Fin (nw + 2) := ⟨w.val, by omega⟩
  let zReg : Fin (nw + 2) := ⟨nw, by omega⟩
  let negReg : Fin (nw + 2) := ⟨nw + 1, by omega⟩
  let nextPC := 5 * (k + 1)
  let pad (i : BSSInstr R (nw + 2) ni PosBranch) :=
    [i, .goto nextPC, .goto nextPC, .goto nextPC, .goto nextPC]
  match instr with
  | .constLoad dst c => pad (.constLoad (lift dst) c)
  | .load dst r => pad (.load (lift dst) r)
  | .store r src => pad (.store r (lift src))
  | .copy dst src => pad (.copy (lift dst) (lift src))
  | .arith op dst a b => pad (.arith op (lift dst) (lift a) (lift b))
  | .branch .zero a t =>
      [.branch .pos (lift a) nextPC, .constLoad zReg 0, .arith .sub negReg zReg (lift a),
       .branch .pos negReg nextPC, .goto (5 * t)]
  | .idxZero r => pad (.idxZero r)
  | .idxInc r => pad (.idxInc r)
  | .idxDec r => pad (.idxDec r)
  | .idxCopy d s => pad (.idxCopy d s)
  | .idxAdd d a b => pad (.idxAdd d a b)
  | .idxBranchEq a b t => pad (.idxBranchEq a b (5 * t))
  | .goto t => [.goto (5 * t), .goto (5 * t), .goto (5 * t), .goto (5 * t), .goto (5 * t)]
  | .halt out =>
      [.halt (lift out), .halt (lift out), .halt (lift out), .halt (lift out), .halt (lift out)]

/-- Compile any equality-branching `BSSMachine R` into an `OrdBSSMachine R` by replacing every
`branch .zero` with two `branch .pos` tests (`x = 0 ↔ ¬(0 < x) ∧ ¬(0 < -x)`) at `5×` time
overhead. -/
def BSSMachine.toOrdBSSMachine {R : Type u} [Zero R] (M : BSSMachine R) :
    OrdBSSMachine R where
  numWork := M.numWork + 2
  numIdx := M.numIdx
  prog := (M.prog.zipIdx.map fun p => compileBSSInstr p.2 p.1).flatten

private theorem length_compileBSSInstr {R : Type u} [Zero R] {nw ni : ℕ} (k : ℕ)
    (instr : BSSInstr R nw ni EqBranch) : (compileBSSInstr k instr).length = 5 := by
  cases instr with
  | branch b _ _ => cases b; rfl
  | _ => rfl

private theorem flatten_getElem?_five {α : Type*} :
    ∀ (l : List (List α)), (∀ xs ∈ l, xs.length = 5) → ∀ k r, r < 5 →
      l.flatten[5 * k + r]? = (l[k]?).bind fun xs => xs[r]?
  | [], _, k, r, _ => by simp
  | xs :: rest, hlen, 0, r, _ => by
      have hxs : xs.length = 5 := hlen xs (List.mem_cons_self ..)
      simp only [List.flatten_cons, mul_zero, zero_add, List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_left (by omega)]
  | xs :: rest, hlen, k + 1, r, hr => by
      have hxs : xs.length = 5 := hlen xs (List.mem_cons_self ..)
      simp only [List.flatten_cons, List.getElem?_cons_succ]
      have hge : xs.length ≤ 5 * (k + 1) + r := by omega
      rw [List.getElem?_append_right hge]
      have hsub : 5 * (k + 1) + r - xs.length = 5 * k + r := by omega
      rw [hsub]
      exact flatten_getElem?_five rest (fun y hy => hlen y (List.mem_cons_of_mem _ hy)) k r hr

private theorem toOrdBSSMachine_prog_getElem? {R : Type u} [Zero R] (M : BSSMachine R)
    (k r : ℕ) (hr : r < 5) :
    M.toOrdBSSMachine.prog[5 * k + r]? =
      (M.prog[k]?).bind fun instr => (compileBSSInstr k instr)[r]? := by
  unfold BSSMachine.toOrdBSSMachine
  rw [flatten_getElem?_five _ (by
    intro xs hxs
    rcases List.mem_map.mp hxs with ⟨p, _, rfl⟩
    exact length_compileBSSInstr p.2 p.1) k r hr]
  rw [List.getElem?_map, List.getElem?_zipIdx]
  cases M.prog[k]? with
  | none => rfl
  | some instr => simp [zero_add]

private theorem toOrdBSSMachine_step_slot {R : Type u} [Field R] [LinearOrder R]
    (M : BSSMachine R) {k r : ℕ} (hr : r < 5) {w : Fin (M.numWork + 2) → R} {tape : ℕ → R}
    {idx : Fin M.numIdx → ℕ} {instr : BSSInstr R M.numWork M.numIdx EqBranch}
    {oinstr : BSSInstr R (M.numWork + 2) M.numIdx PosBranch}
    (hprog : M.prog[k]? = some instr) (hslot : (compileBSSInstr k instr)[r]? = some oinstr) :
    M.toOrdBSSMachine.step ⟨5 * k + r, w, tape, idx⟩ = oinstr.exec ⟨5 * k + r, w, tape, idx⟩ := by
  have hp := toOrdBSSMachine_prog_getElem? M k r hr
  rw [hprog, Option.bind_some, hslot] at hp
  dsimp only [BSSMachine.step]
  rw [hp]
  rfl

private theorem toOrdBSSMachine_sim_branch {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : BSSMachine R) (st : BSSState R M.numWork M.numIdx)
    (w' : Fin (M.numWork + 2) → R) (a : Fin M.numWork) (target : ℕ)
    (hw : ∀ w : Fin M.numWork, w' ⟨w.val, by omega⟩ = st.work w)
    (hprog : M.prog[st.pc]? = some (.branch .zero a target)) :
    ∃ w₂ : Fin (M.numWork + 2) → R,
      (∀ w : Fin M.numWork, w₂ ⟨w.val, by omega⟩ = st.work w) ∧
      ∀ (fuel : ℕ) (y : R),
        M.toOrdBSSMachine.runFrom (5 * fuel)
          ⟨5 * (if st.work a = 0 then target else st.pc + 1), w₂, st.tape, st.idx⟩ = .halted y →
        M.toOrdBSSMachine.runFrom (5 * fuel + 5) ⟨5 * st.pc, w', st.tape, st.idx⟩ = .halted y := by
  classical
  have hslot {r : ℕ} (hr : r < 5) {w : Fin (M.numWork + 2) → R}
      {oi : BSSInstr R (M.numWork + 2) M.numIdx PosBranch}
      (h : (compileBSSInstr st.pc (.branch .zero a target))[r]? = some oi) :
      M.toOrdBSSMachine.step ⟨5 * st.pc + r, w, st.tape, st.idx⟩ =
        oi.exec ⟨5 * st.pc + r, w, st.tape, st.idx⟩ :=
    toOrdBSSMachine_step_slot M hr hprog h
  by_cases hpos : (0 : R) < st.work a
  · refine ⟨w', hw, fun fuel y hcont => ?_⟩
    have hs0 := hslot (r := 0) (by decide) (w := w') rfl
    simp only [add_zero, BSSInstr.exec, branchPred_pos, hw a, hpos, ↓reduceIte] at hs0
    simp only [hpos.ne', ↓reduceIte] at hcont
    exact BSSMachine.runFrom_halted_mono (a := 5 * fuel + 1)
      (by rwa [BSSMachine.runFrom_succ_next hs0]) (by omega)
  · let zReg : Fin (M.numWork + 2) := ⟨M.numWork, by omega⟩
    let negReg : Fin (M.numWork + 2) := ⟨M.numWork + 1, by omega⟩
    let w1 := Function.update w' zReg (0 : R)
    let w2 := Function.update w1 negReg (-st.work a)
    have hw_ne (w : Fin M.numWork) :
        (⟨w.val, by omega⟩ : Fin (M.numWork + 2)) ≠ negReg ∧
        (⟨w.val, by omega⟩ : Fin (M.numWork + 2)) ≠ zReg :=
      ⟨fun h => by have := congrArg Fin.val h; dsimp only [negReg] at this; omega,
       fun h => by have := congrArg Fin.val h; dsimp only [zReg] at this; omega⟩
    have hw2 (w : Fin M.numWork) : w2 ⟨w.val, by omega⟩ = st.work w := by
      simp only [w2, w1, Function.update_of_ne (hw_ne w).1,
        Function.update_of_ne (hw_ne w).2, hw w]
    have hs0 := hslot (r := 0) (by decide) (w := w') rfl
    simp only [add_zero, BSSInstr.exec, branchPred_pos, hw a, hpos, ↓reduceIte] at hs0
    have hr3 : M.toOrdBSSMachine.ReachIn 3
        ⟨5 * st.pc, w', st.tape, st.idx⟩ ⟨5 * st.pc + 3, w2, st.tape, st.idx⟩ :=
      ⟨_, hs0,
       _, (hslot (r := 1) (by decide) (w := w') rfl).trans (by rfl),
       _, (hslot (r := 2) (by decide) (w := w1) rfl).trans (by
          simp only [BSSInstr.exec, w2, w1, zReg, negReg, Function.update_self,
            Function.update_of_ne (hw_ne a).2, hw a, zero_sub, Nat.add_assoc]
          rfl),
       rfl⟩
    refine ⟨w2, hw2, fun fuel y hcont => ?_⟩
    have hw2_neg : w2 ⟨M.numWork + 1, by omega⟩ = -st.work a := Function.update_self ..
    by_cases h0 : st.work a = 0
    · simp only [h0, ↓reduceIte] at hcont
      have hs3 := hslot (r := 3) (by decide) (w := w2) rfl
      simp only [BSSInstr.exec, branchPred_pos, hw2_neg, h0, neg_zero, lt_irrefl, ↓reduceIte,
        Nat.add_assoc] at hs3
      have hr2 : M.toOrdBSSMachine.ReachIn 2
          ⟨5 * st.pc + 3, w2, st.tape, st.idx⟩ ⟨5 * target, w2, st.tape, st.idx⟩ :=
        ⟨_, hs3, _, hslot (r := 4) (by decide) (w := w2) rfl, rfl⟩
      rw [show 5 * fuel + 5 = (3 + 2) + 5 * fuel by omega,
        BSSMachine.runFrom_add_of_reachIn (hr3.trans hr2)]
      exact hcont
    · have hnegpos : (0 : R) < -st.work a := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) h0)
      simp only [h0, ↓reduceIte] at hcont
      have hs3 := hslot (r := 3) (by decide) (w := w2) rfl
      simp only [BSSInstr.exec, branchPred_pos, hw2_neg, hnegpos, ↓reduceIte] at hs3
      have hr1 : M.toOrdBSSMachine.ReachIn 1
          ⟨5 * st.pc + 3, w2, st.tape, st.idx⟩ ⟨5 * (st.pc + 1), w2, st.tape, st.idx⟩ :=
        ⟨_, hs3, rfl⟩
      refine BSSMachine.runFrom_halted_mono (a := 4 + 5 * fuel) ?_ (by omega)
      rwa [BSSMachine.runFrom_add_of_reachIn (hr3.trans hr1)]

private theorem toOrdBSSMachine_work_update {R : Type u} {m : ℕ}
    {w' : Fin (m + 2) → R} {work : Fin m → R}
    (hw : ∀ w : Fin m, w' ⟨w.val, by omega⟩ = work w) (dst : Fin m) (v : R) (w : Fin m) :
    Function.update w' (⟨dst.val, by omega⟩ : Fin (m + 2)) v ⟨w.val, by omega⟩ =
      Function.update work dst v w := by
  by_cases hwd : w = dst
  · subst hwd
    simp
  · have hne : (⟨w.val, by omega⟩ : Fin (m + 2)) ≠ ⟨dst.val, by omega⟩ := fun h =>
      hwd (Fin.ext (congrArg (Fin.val : Fin (m + 2) → ℕ) h))
    simp [hne, hwd, hw w]

private theorem toOrdBSSMachine_twoStep {R : Type u} [Field R] [LinearOrder R]
    (M : BSSMachine R) {fuel pc : ℕ} {w w1 : Fin (M.numWork + 2) → R} {tape t1 : ℕ → R}
    {idx i1 : Fin M.numIdx → ℕ} {instr : BSSInstr R M.numWork M.numIdx EqBranch} {y : R}
    (hprog : M.prog[pc]? = some instr)
    (hs0 : M.toOrdBSSMachine.step ⟨5 * pc, w, tape, idx⟩ =
      (.next ⟨5 * pc + 1, w1, t1, i1⟩ : BSSStepResult R (M.numWork + 2) M.numIdx))
    (h1 : (compileBSSInstr pc instr)[1]? = some (.goto (5 * (pc + 1))))
    (hcont : M.toOrdBSSMachine.runFrom (5 * fuel) ⟨5 * (pc + 1), w1, t1, i1⟩ = .halted y) :
    M.toOrdBSSMachine.runFrom (5 * fuel + 5) ⟨5 * pc, w, tape, idx⟩ = .halted y := by
  have hr2 : M.toOrdBSSMachine.ReachIn 2 ⟨5 * pc, w, tape, idx⟩ ⟨5 * (pc + 1), w1, t1, i1⟩ :=
    ⟨_, hs0, _, toOrdBSSMachine_step_slot M (r := 1) (by decide) hprog h1, rfl⟩
  refine BSSMachine.runFrom_halted_mono (a := 2 + 5 * fuel) ?_ (by omega)
  rwa [BSSMachine.runFrom_add_of_reachIn hr2]

private theorem toOrdBSSMachine_step_slot0 {R : Type u} [Field R] [LinearOrder R]
    (M : BSSMachine R) {k : ℕ} {w : Fin (M.numWork + 2) → R} {tape : ℕ → R}
    {idx : Fin M.numIdx → ℕ} {instr : BSSInstr R M.numWork M.numIdx EqBranch}
    {oi : BSSInstr R (M.numWork + 2) M.numIdx PosBranch}
    {res : BSSStepResult R (M.numWork + 2) M.numIdx}
    (hprog : M.prog[k]? = some instr) (h0 : (compileBSSInstr k instr)[0]? = some oi)
    (heq : oi.exec ⟨5 * k, w, tape, idx⟩ = res) :
    M.toOrdBSSMachine.step ⟨5 * k, w, tape, idx⟩ = res := by
  have h := toOrdBSSMachine_step_slot M (r := 0) (w := w) (tape := tape) (idx := idx)
    (by decide) hprog h0
  rw [add_zero] at h
  exact h.trans heq

private theorem toOrdBSSMachine_oneJump {R : Type u} [Field R] [LinearOrder R]
    (M : BSSMachine R) {fuel pc target : ℕ} {w : Fin (M.numWork + 2) → R} {tape : ℕ → R}
    {idx : Fin M.numIdx → ℕ} {y : R}
    (hs0 : M.toOrdBSSMachine.step ⟨5 * pc, w, tape, idx⟩ =
      (.next ⟨5 * target, w, tape, idx⟩ : BSSStepResult R (M.numWork + 2) M.numIdx))
    (hcont : M.toOrdBSSMachine.runFrom (5 * fuel) ⟨5 * target, w, tape, idx⟩ = .halted y) :
    M.toOrdBSSMachine.runFrom (5 * fuel + 5) ⟨5 * pc, w, tape, idx⟩ = .halted y :=
  BSSMachine.runFrom_halted_mono (a := 5 * fuel + 1)
    (by rwa [BSSMachine.runFrom_succ_next hs0]) (by omega)

private theorem toOrdBSSMachine_sim {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : BSSMachine R) :
    ∀ (fuel : ℕ) (st : BSSState R M.numWork M.numIdx) (w' : Fin (M.numWork + 2) → R) (y : R),
      (∀ w : Fin M.numWork, w' ⟨w.val, by omega⟩ = st.work w) →
      M.runFrom fuel st = .halted y →
      M.toOrdBSSMachine.runFrom (5 * fuel) ⟨5 * st.pc, w', st.tape, st.idx⟩ = .halted y
  | 0, _, _, _, _, h => by simp [BSSMachine.runFrom] at h
  | fuel + 1, st, w', y, hw, hrun => by
      dsimp only [BSSMachine.runFrom, BSSMachine.step] at hrun
      cases hprog : M.prog[st.pc]? with
      | none =>
        rw [hprog] at hrun
        cases hrun
      | some instr =>
        rw [hprog] at hrun
        rw [show 5 * (fuel + 1) = 5 * fuel + 5 by ring]
        have hstep0 {oi res} :=
          toOrdBSSMachine_step_slot0 (oi := oi) (res := res) M (w := w') (tape := st.tape)
            (idx := st.idx) hprog
        have hWork (dst : Fin M.numWork) (v : R)
            (hs0 : M.toOrdBSSMachine.step ⟨5 * st.pc, w', st.tape, st.idx⟩ =
              (.next ⟨5 * st.pc + 1, Function.update w' ⟨dst.val, Nat.lt_add_right 2 dst.isLt⟩ v,
                st.tape, st.idx⟩ : BSSStepResult R (M.numWork + 2) M.numIdx))
            (h1 : (compileBSSInstr st.pc instr)[1]? = some (.goto (5 * (st.pc + 1))))
            (hrun1 : M.runFrom fuel
              ⟨st.pc + 1, Function.update st.work dst v, st.tape, st.idx⟩ = .halted y) :
            M.toOrdBSSMachine.runFrom (5 * fuel + 5) ⟨5 * st.pc, w', st.tape, st.idx⟩ =
              .halted y :=
          toOrdBSSMachine_twoStep M hprog hs0 h1
            (toOrdBSSMachine_sim M fuel _ _ y (toOrdBSSMachine_work_update hw dst v) hrun1)
        cases instr with
        | constLoad dst c => exact hWork dst c (hstep0 rfl rfl) rfl hrun
        | load dst r => exact hWork dst (st.tape (st.idx r)) (hstep0 rfl rfl) rfl hrun
        | store r src =>
          exact toOrdBSSMachine_twoStep M hprog (hstep0 rfl (by simp [BSSInstr.exec, hw src])) rfl
            (toOrdBSSMachine_sim M fuel { st with pc := st.pc + 1, tape := _ } w' y hw hrun)
        | copy dst src =>
          exact hWork dst (st.work src) (hstep0 rfl (by simp [BSSInstr.exec, hw src])) rfl hrun
        | arith op dst a b =>
          cases op with
          | add | sub | mul =>
            exact hWork dst _ (hstep0 rfl (by simp [BSSInstr.exec, hw a, hw b])) rfl hrun
          | div =>
            classical
            dsimp only [BSSInstr.exec] at hrun
            by_cases hb0 : st.work b = 0
            · simp only [hb0, ↓reduceIte] at hrun
              cases hrun
            · simp only [hb0, ↓reduceIte] at hrun
              exact hWork dst (st.work a / st.work b)
                (hstep0 rfl (by simp [BSSInstr.exec, hw a, hw b, hb0])) rfl hrun
        | branch k a target =>
          cases k
          classical
          dsimp only [BSSInstr.exec] at hrun
          simp only [branchPred_zero] at hrun
          obtain ⟨w₂, hw₂, hstep⟩ := toOrdBSSMachine_sim_branch M st w' a target hw hprog
          refine hstep fuel y ?_
          split_ifs at hrun ⊢ <;>
            exact toOrdBSSMachine_sim M fuel { st with pc := _ } w₂ y hw₂ hrun
        | idxZero _ | idxInc _ | idxDec _ | idxCopy _ _ | idxAdd _ _ _ =>
          exact toOrdBSSMachine_twoStep M hprog (hstep0 rfl rfl) rfl
            (toOrdBSSMachine_sim M fuel { st with pc := st.pc + 1, idx := _ } w' y hw hrun)
        | idxBranchEq a b target =>
          dsimp only [BSSInstr.exec] at hrun
          by_cases heq : st.idx a = st.idx b
          · simp only [heq, ↓reduceIte] at hrun
            exact toOrdBSSMachine_oneJump M (hstep0 rfl (by simp [BSSInstr.exec, heq]))
              (toOrdBSSMachine_sim M fuel { st with pc := target } w' y hw hrun)
          · simp only [heq, ↓reduceIte] at hrun
            exact toOrdBSSMachine_twoStep M hprog (hstep0 rfl (by simp [BSSInstr.exec, heq])) rfl
              (toOrdBSSMachine_sim M fuel { st with pc := st.pc + 1 } w' y hw hrun)
        | goto target =>
          exact toOrdBSSMachine_oneJump M (hstep0 rfl rfl)
            (toOrdBSSMachine_sim M fuel { st with pc := target } w' y hw hrun)
        | halt out =>
          dsimp only [BSSInstr.exec] at hrun
          cases hrun
          refine BSSMachine.runFrom_halted_mono (a := 1) ?_ (by omega)
          rw [show (1 : ℕ) = 0 + 1 from rfl, BSSMachine.runFrom,
            hstep0 (res := .halted (st.work out)) rfl (by simp [BSSInstr.exec, hw out])]

/-- `M.toOrdBSSMachine` simulates `M` within `5×` steps over every linearly ordered field `R`. -/
theorem BSSMachine.toOrdBSSMachine_run_of_halted {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (M : BSSMachine R) {n fuel : ℕ} {x : Fin n → R} {y : R}
    (h : M.run fuel x = .halted y) :
    M.toOrdBSSMachine.run (5 * fuel) x = .halted y :=
  toOrdBSSMachine_sim M fuel (M.initState x) (fun _ => 0) y (fun _ => rfl) h

/-! ### Section 5: Ordered BSS classes and inclusions -/

/-- Uniform ordered polynomial-time BSS function class `FP_R^≤` ([BlumShubSmale1989;
Burgisser2000], specialization of `FP_BSS R PosBranch`). -/
@[nolint defsWithUnderscore] abbrev FP_OrdBSS (R : Type u) [Field R] [LinearOrder R] :=
  FP_BSS R PosBranch

/-- Nonuniform ordered polynomial-time BSS function class `FP_R^≤/poly` ([BlumShubSmale1989;
Burgisser2000], specialization of `FP_BSS_poly R PosBranch`). -/
@[nolint defsWithUnderscore] abbrev FP_OrdBSS_poly (R : Type u) [Field R] [LinearOrder R] :=
  FP_BSS_poly R PosBranch

/-- Ordered polynomial-depth algebraic tree function class `FP_OrdADT_poly` (specialization
of `FP_ADT_poly R PosBranch`). -/
@[nolint defsWithUnderscore] abbrev FP_OrdADT_poly (R : Type u) [Field R] [LinearOrder R] :=
  FP_ADT_poly R PosBranch

/-- Bürgisser's ordered uniform Boolean-sum counting class `∑·FP_R^≤` ([Burgisser2000],
specialization of `SumFP_BSS R PosBranch`). -/
@[nolint defsWithUnderscore] abbrev SumFP_OrdBSS (R : Type u) [Field R] [LinearOrder R] :=
  SumFP_BSS R PosBranch

/-- Nonuniform ordered Boolean-sum counting class `∑·FP_R^≤/poly` ([Burgisser2000],
specialization of `SumFP_BSS_poly R PosBranch`). -/
@[nolint defsWithUnderscore] abbrev SumFP_OrdBSS_poly (R : Type u) [Field R] [LinearOrder R] :=
  SumFP_BSS_poly R PosBranch

/-- Ordered polynomial-depth algebraic tree Boolean-sum class `SumFP_OrdADT_poly`
(specialization of `SumFP_ADT_poly R PosBranch`). -/
@[nolint defsWithUnderscore] abbrev SumFP_OrdADT_poly (R : Type u) [Field R] [LinearOrder R] :=
  SumFP_ADT_poly R PosBranch

section OrderedClassInclusions

variable (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem FP_BSS_subset_FP_OrdBSS : FP_BSS R ⊆ FP_OrdBSS R := by
  rintro f ⟨hdim, M, T, hT, hrun⟩
  exact ⟨hdim, M.toOrdBSSMachine, fun m => 5 * T m, (PolynomiallyBounded.const 5).mul hT,
    fun n x => M.toOrdBSSMachine_run_of_halted (hrun n x)⟩

/-- Every equality-branching `FP_BSS_poly` family lies in `FP_OrdBSS_poly`. -/
theorem FP_BSS_poly_subset_FP_OrdBSS_poly : FP_BSS_poly R ⊆ FP_OrdBSS_poly R := by
  rintro f ⟨hdim, M, adv, T, a, hadv, hT, hrun⟩
  exact ⟨hdim, M.toOrdBSSMachine, adv, fun m => 5 * T m, a, hadv,
    (PolynomiallyBounded.const 5).mul hT, fun n x => M.toOrdBSSMachine_run_of_halted (hrun n x)⟩

theorem SumFP_BSS_subset_SumFP_OrdBSS : SumFP_BSS R ⊆ SumFP_OrdBSS R := by
  rintro f ⟨hdim, w, M, T, hT, hsum⟩
  refine ⟨hdim, w, M.toOrdBSSMachine, fun m => 5 * T m, (PolynomiallyBounded.const 5).mul hT,
    fun n x => ?_⟩
  obtain ⟨v, hv, hfeq⟩ := hsum n x
  exact ⟨v, fun e => M.toOrdBSSMachine_run_of_halted (hv e), hfeq⟩

/-- Every equality-branching `SumFP_BSS_poly` family lies in `SumFP_OrdBSS_poly`. -/
theorem SumFP_BSS_poly_subset_SumFP_OrdBSS_poly : SumFP_BSS_poly R ⊆ SumFP_OrdBSS_poly R := by
  rintro f ⟨hdim, w, M, adv, T, a, hadv, hT, hsum⟩
  refine ⟨hdim, w, M.toOrdBSSMachine, adv, fun m => 5 * T m, a, hadv,
    (PolynomiallyBounded.const 5).mul hT, fun n x => ?_⟩
  obtain ⟨v, hv, hfeq⟩ := hsum n x
  exact ⟨v, fun e => M.toOrdBSSMachine_run_of_halted (hv e), hfeq⟩

theorem permFamily_mem_SumFP_OrdBSS : (permFamily R).toFieldFuncFamily ∈ SumFP_OrdBSS R :=
  SumFP_BSS_subset_SumFP_OrdBSS R (permFamily_mem_SumFP_BSS R)

theorem hcFamily_mem_SumFP_OrdBSS : (hcFamily R).toFieldFuncFamily ∈ SumFP_OrdBSS R :=
  SumFP_BSS_subset_SumFP_OrdBSS R (hcFamily_mem_SumFP_BSS R)

end OrderedClassInclusions

end Cslib.BSS
