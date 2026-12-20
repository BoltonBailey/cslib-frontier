/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThree
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentReduction
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Unrestricted depth-3 circuits, `SPCircuit` collapse, and finite-field rank splitting

Defines unrestricted (non-homogeneous, arbitrary product fan-in) depth-3 (`ΣΠΣ`) arithmetic
circuits (`DepthThreeTerm` and `DepthThreeCircuit`), collapses arbitrary `SPCircuit`s of
`productDepth ≤ 1` into `DepthThreeCircuit`s without `IsSimple` or wire-count assumptions, and
proves the Grigoriev–Karpinski / Grigoriev–Razborov finite-field rank-splitting lemma.

## Main definitions

* `Cslib.Circuits.Arithmetic.DepthThreeTerm`: a product-of-affine-linear-forms gate of arbitrary
  fan-in.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit`: a finite sum of `DepthThreeTerm`s, with
  `topFanIn`, `totalSize`, `polynomial`, `compAffine`, and `restrictLast`.

## Main results

* `Cslib.Circuits.Arithmetic.SPCircuit.exists_depthThreeCircuit_of_productDepth_le_one`: any
  `SPCircuit` of `productDepth ≤ 1` collapses into a `DepthThreeCircuit` of top fan-in at most
  `circ.size + 1` computing the exact same formal polynomial.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.exists_lowDegree_approx`: for any rank cutoff `t`,
  a depth-3 circuit `D` over `F_q` agrees with a polynomial `Q` of total degree at most
  `(t - 1) * (q - 1)` outside a bad set `E` of size at most
  `D.topFanIn * ((q - 1) / q) ^ t * q ^ |σ|`.

## Implementation notes

* `DepthThreeTerm.polynomial`, `DepthThreeCircuit.topFanIn`, `DepthThreeCircuit.totalSize`, and
  `DepthThreeCircuit.polynomial` are `@[expose]` so downstream clients (such as Newton–Girard
  homogenization) can unfold them directly.
* `DepthThreeCircuit.compAffine` and `DepthThreeCircuit.restrictLast` are non-exposed public
  operations accompanied by their `topFanIn` and `polynomial`/`eval` specification lemmas.
* High-rank terms (`linRank ≥ t`) are bounded by exhibiting `t` linearly independent affine forms
  and counting non-vanishing points via a linear-algebraic product decomposition with the kernel;
  low-rank terms (`linRank < t`) are rewritten as polynomials in a basis of size `< t` and reduced
  coordinate-wise via `reducePolyExponents`.

## References

* [D. Grigoriev and M. Karpinski, *An Exponential Lower Bound for Depth 3 Arithmetic
  Circuits*][GrigorievKarpinski1998]
* [D. Grigoriev and A. A. Razborov, *Exponential Lower Bounds for Depth 3 Arithmetic Circuits in
  Algebras of Functions over Finite Fields*][GrigorievRazborov2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Fintype

universe u v

/-! ### Unrestricted depth-3 circuits and affine substitution -/

/-- A product-of-affine-linear-forms gate of arbitrary fan-in `fanIn : ℕ` over `K` in variables
`σ`. -/
structure DepthThreeTerm (K : Type u) (σ : Type v) where
  /-- Product fan-in of this multiplication gate. -/
  fanIn : ℕ
  /-- Underlying depth-3 term of fan-in `fanIn`. -/
  term : Cslib.Circuits.DepthThree.Term K σ fanIn

namespace DepthThreeTerm

variable {K : Type u} {σ : Type v}

/-- The multivariate polynomial computed by an unrestricted depth-3 product term. -/
@[expose] noncomputable def polynomial [CommRing K] [Fintype σ] (T : DepthThreeTerm K σ) :
    MvPolynomial σ K :=
  T.term.polynomial

/-- Construct a `DepthThreeTerm` of fan-in `1` computing an affine linear polynomial
`c₀ + ∑ i, coeff i * X i`. -/
private def ofAffine (coeff : σ → K) (c₀ : K) : DepthThreeTerm K σ where
  fanIn := 1
  term :=
    { coefficients := fun _ => coeff
      constants := fun _ => c₀ }

@[simp] private theorem polynomial_ofAffine [CommRing K] [Fintype σ] (coeff : σ → K) (c₀ : K) :
    (ofAffine coeff c₀).polynomial = (∑ i : σ, C (coeff i) * X i) + C c₀ := by
  rw [polynomial, ofAffine, Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_one]
  simp [smul_eq_C_mul]

/-- Scale a `DepthThreeTerm` by a scalar `a : K`. If `fanIn = 0`, we introduce one constant
factor `a`; otherwise we scale the `0`-th factor. -/
private def smul [CommRing K] (a : K) (T : DepthThreeTerm K σ) : DepthThreeTerm K σ :=
  match T with
  | ⟨0, _⟩ => ofAffine (fun _ => 0) a
  | ⟨d + 1, t⟩ =>
    { fanIn := d + 1
      term :=
        { coefficients := fun j =>
            if j = 0 then fun i => a * t.coefficients 0 i else t.coefficients j
          constants := fun j => if j = 0 then a * t.constants 0 else t.constants j } }

@[simp] private theorem polynomial_smul [CommRing K] [Fintype σ] (a : K) (T : DepthThreeTerm K σ) :
    (T.smul a).polynomial = C a * T.polynomial := by
  rcases T with ⟨_ | d, t⟩
  · rw [smul, polynomial_ofAffine, polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
    simp
  · rw [smul]
    simp only [polynomial, Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_succ,
      ↓reduceIte, Fin.succ_ne_zero, smul_eq_C_mul, map_mul, mul_assoc]
    rw [← Finset.mul_sum, ← mul_add, mul_assoc]

/-- Substitute an affine map `σ → MvPolynomial τ K` (given explicitly by linear parts `A` and
constant parts `b`) into a `DepthThreeTerm`, preserving product fan-in. -/
private def compAffine {τ : Type*} [CommRing K] [Fintype σ] (A : σ → τ → K) (b : σ → K)
    (T : DepthThreeTerm K σ) : DepthThreeTerm K τ where
  fanIn := T.fanIn
  term :=
    { coefficients := fun j k => ∑ i : σ, T.term.coefficients j i * A i k
      constants := fun j => (∑ i : σ, T.term.coefficients j i * b i) + T.term.constants j }

@[simp] private theorem polynomial_compAffine {τ : Type*} [CommRing K] [Fintype σ] [Fintype τ]
    (A : σ → τ → K) (b : σ → K) (T : DepthThreeTerm K σ) :
    (T.compAffine A b).polynomial =
      aeval (fun i => (∑ k : τ, C (A i k) * X k) + C (b i)) T.polynomial := by
  rw [compAffine, polynomial, polynomial, Cslib.Circuits.DepthThree.Term.polynomial,
    Cslib.Circuits.DepthThree.Term.polynomial, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  sum_ring [smul_eq_C_mul, map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]

end DepthThreeTerm

/-- An **unrestricted (non-homogeneous, arbitrary product fan-in) depth-3 (`ΣΠΣ`) arithmetic
circuit** over `K` in variables `σ`: a finite sum of `DepthThreeTerm`s of arbitrary fan-ins. -/
structure DepthThreeCircuit (K : Type u) (σ : Type v) where
  /-- List of product-of-affine-forms terms summed at the output gate. -/
  terms : List (DepthThreeTerm K σ)

namespace DepthThreeCircuit

variable {K : Type u} {σ : Type v}

/-- Top fan-in (number of multiplication terms) of an unrestricted depth-3 circuit. -/
@[expose] def topFanIn (D : DepthThreeCircuit K σ) : ℕ :=
  D.terms.length

/-- Total size (top fan-in plus sum of product fan-ins) of an unrestricted depth-3 circuit. -/
@[expose] def totalSize (D : DepthThreeCircuit K σ) : ℕ :=
  D.terms.length + (D.terms.map DepthThreeTerm.fanIn).sum

theorem topFanIn_le_totalSize (D : DepthThreeCircuit K σ) : D.topFanIn ≤ D.totalSize :=
  Nat.le_add_right _ _

/-- The formal multivariate polynomial computed by an unrestricted depth-3 circuit. -/
@[expose] noncomputable def polynomial [CommRing K] [Fintype σ] (D : DepthThreeCircuit K σ) :
    MvPolynomial σ K :=
  (D.terms.map DepthThreeTerm.polynomial).sum

/-- Substitute an affine map `i ↦ (∑ k, C (A i k) * X k) + C (b i)` into a `DepthThreeCircuit`,
without increasing `topFanIn`. -/
def compAffine {τ : Type*} [CommRing K] [Fintype σ] (A : σ → τ → K) (b : σ → K)
    (D : DepthThreeCircuit K σ) : DepthThreeCircuit K τ where
  terms := D.terms.map (DepthThreeTerm.compAffine A b)

/-- Affine substitution preserves the top fan-in of a depth-3 circuit. -/
@[simp] theorem topFanIn_compAffine {τ : Type*} [CommRing K] [Fintype σ] (A : σ → τ → K)
    (b : σ → K) (D : DepthThreeCircuit K σ) : (D.compAffine A b).topFanIn = D.topFanIn := by
  simp [compAffine, topFanIn]

/-- The polynomial computed by an affine substitution of `D` is `aeval` applied to
`D.polynomial`. -/
@[simp] theorem polynomial_compAffine {τ : Type*} [CommRing K] [Fintype σ] [Fintype τ]
    (A : σ → τ → K) (b : σ → K) (D : DepthThreeCircuit K σ) :
    (D.compAffine A b).polynomial =
      aeval (fun i => (∑ k : τ, C (A i k) * X k) + C (b i)) D.polynomial := by
  simp [compAffine, polynomial, List.map_map, Function.comp_def, map_list_sum]

/-- Restrict variable `last m` (`z`) to a constant `z₀ : K` inside
`DepthThreeCircuit K (Fin (m + 1))`. Preserves `topFanIn`. -/
def restrictLast [CommRing K] {m : ℕ} (z₀ : K)
    (D : DepthThreeCircuit K (Fin (m + 1))) :
    DepthThreeCircuit K (Fin m) :=
  D.compAffine
    (Fin.snoc (α := fun _ => Fin m → K)
      (fun i j => if i = j then (1 : K) else 0) (fun _ => 0))
    (Fin.snoc (α := fun _ => K) (fun _ => 0) z₀)

/-- Restricting the last variable preserves top fan-in. -/
@[simp] theorem topFanIn_restrictLast [CommRing K] {m : ℕ} (z₀ : K)
    (D : DepthThreeCircuit K (Fin (m + 1))) :
    (D.restrictLast z₀).topFanIn = D.topFanIn :=
  D.topFanIn_compAffine _ _

/-- Evaluating `D.restrictLast z₀` at `y` agrees with evaluating `D` at `Fin.snoc y z₀`. -/
theorem eval_restrictLast [CommRing K] {m : ℕ} (z₀ : K)
    (D : DepthThreeCircuit K (Fin (m + 1))) (y : Fin m → K) :
    eval y (D.restrictLast z₀).polynomial = eval (Fin.snoc y z₀) D.polynomial := by
  rw [restrictLast, polynomial_compAffine, aeval_def, eval_eval₂]
  have harg :
      (fun i : Fin (m + 1) =>
        eval y ((∑ k : Fin m, C (Fin.snoc (α := fun _ => Fin m → K)
          (fun a b => if a = b then (1 : K) else 0) (fun _ => 0) i k) * X k) +
          C (Fin.snoc (α := fun _ => K) (fun _ => 0) z₀ i))) =
      Fin.snoc y z₀ :=
    funext <| Fin.lastCases (by simp) fun j => by simp [Finset.sum_ite_eq]
  rw [harg, show RingHom.comp (eval y) (algebraMap K (MvPolynomial (Fin m) K)) = RingHom.id K from
    RingHom.ext fun _ => by simp]
  rfl

end DepthThreeCircuit

/-! ### Collapse of product-depth-1 `SPCircuit`s to `DepthThreeCircuit` -/

section SPCircuitCollapse

variable {K : Type u} [CommRing K] {N : ℕ}

/-- Any polynomial computed by an `SPFormula` of `productDepth = 0` is affine linear:
`c₀ + ∑ i, coeff i * X i`. -/
private theorem exists_affine_of_productDepth_eq_zero
    (F : SPFormula K N) (hF : F.productDepth = 0) :
    ∃ (coeff : Fin N → K) (c₀ : K), F.polynomial = (∑ i : Fin N, C (coeff i) * X i) + C c₀ := by
  induction F with
  | input i =>
    refine ⟨fun j => if j = i then 1 else 0, 0, ?_⟩
    simp [SPFormula.polynomial]
  | gate op args ih =>
    cases op with
    | add m c =>
      have harg : ∀ j : Fin m, SPFormula.productDepth (args j) = 0 := fun j => by
        rw [SPFormula.productDepth_add] at hF
        exact Nat.eq_zero_of_le_zero ((Finset.le_sup (Finset.mem_univ j)).trans hF.le)
      choose coeff c₀ hc using fun j => ih j (harg j)
      refine ⟨fun i => ∑ j : Fin m, c j * coeff j i, ∑ j : Fin m, c j * c₀ j, ?_⟩
      sum_ring [SPFormula.polynomial_add, hc, map_sum, map_mul]
    | mul m =>
      simp [SPFormula.productDepth_mul] at hF
    | const a =>
      refine ⟨0, a, ?_⟩
      obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
      simp [SPFormula.polynomial_const]

private theorem eq_const_of_mem_support_linComb_const
    {a : K} {args : Fin 0 → SPFormula K N} {H : SPFormula K N}
    (hH : H ∈ (SPFormula.linComb (Formula.gate (SigmaPiOp.const a) args)).support) :
    H = SPFormula.const a := by
  classical
  obtain rfl : args = Fin.elim0 := Subsingleton.elim _ _
  change H ∈ (SPFormula.linComb (SPFormula.const a)).support at hH
  rw [SPFormula.linComb_const] at hH
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hH)

private theorem support_linComb_not_add
    (G H : SPFormula K N) (hH : H ∈ (SPFormula.linComb G).support)
    (m' : ℕ) (c' : Fin m' → K) (args' : Fin m' → SPFormula K N) :
    H ≠ Formula.gate (SigmaPiOp.add m' c') args' := by
  classical
  induction G with
  | input _ =>
    intro heq
    rw [SPFormula.linComb_input] at hH
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)] at heq
    cases heq
  | gate op args ih =>
    intro heq
    cases op with
    | add _ _ =>
      rw [SPFormula.linComb_add] at hH
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hH)
      exact ih j (Finsupp.support_smul hj) heq
    | mul _ =>
      rw [SPFormula.linComb_mul] at hH
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)] at heq
      cases (Formula.gate.inj heq).1
    | const a =>
      rw [eq_const_of_mem_support_linComb_const hH] at heq
      cases (Formula.gate.inj heq).1

open Classical in
private theorem mem_support_linComb_mul_exists
    (circ : SPCircuit K N) (G : SPFormula K N)
    (hG : G ∈ Finset.univ.image circ.program.wireFormula)
    {H : SPFormula K N} (hH : H ∈ (SPFormula.linComb G).support)
    (m0 : ℕ) (args0 : Fin m0 → SPFormula K N)
    (heq0 : H = Formula.gate (SigmaPiOp.mul m0) args0) :
    ∃ k : Fin circ.size, ∃ (m : ℕ) (args : Fin m → SPFormula K N),
      H = SPFormula.mul (fun j => SPFormula.flatten (args j)) ∧
      circ.program.gateFormula k = Formula.gate (SigmaPiOp.mul m) args := by
  induction G with
  | input _ =>
    rw [SPFormula.linComb_input] at hH
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hH)] at heq0
    cases heq0
  | gate op args ih =>
    cases op with
    | add _ _ =>
      rw [SPFormula.linComb_add] at hH
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hH)
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hG
      obtain ⟨w', hw'⟩ := circ.program.exists_wireFormula_eq_of_eq_gate hw j
      exact ih j (Finset.mem_image.mpr ⟨w', Finset.mem_univ _, hw'⟩) (Finsupp.support_smul hj)
    | const a =>
      rw [eq_const_of_mem_support_linComb_const hH] at heq0
      cases (Formula.gate.inj heq0).1
    | mul m =>
      rw [SPFormula.linComb_mul] at hH
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hG
      cases w with
      | input _ => cases hw
      | gate k =>
        rw [circ.program.wireFormula_gate] at hw
        exact ⟨k, m, args, Finset.mem_singleton.mp (Finsupp.support_single_subset hH), hw⟩

omit [CommRing K] in
private theorem productDepth_args_eq_zero_of_mul_le_one {m : ℕ}
    (args : Fin m → SPFormula K N)
    (h : SPFormula.productDepth (SPFormula.mul args) ≤ 1) (j : Fin m) :
    SPFormula.productDepth (args j) = 0 := by
  rw [SPFormula.productDepth_mul] at h
  exact Nat.eq_zero_of_le_zero
    ((Finset.le_sup (Finset.mem_univ j)).trans (Nat.succ_le_succ_iff.mp h))

private noncomputable def mulToDepthThreeTerm
    (f : SPFormula K N →₀ K) (H : SPFormula K N) (hH : SPFormula.productDepth H ≤ 1) :
    DepthThreeTerm K (Fin N) :=
  match H, hH with
  | .gate (.mul m) args, h =>
    let coeff : Fin m → Fin N → K := fun j =>
      Classical.choose (exists_affine_of_productDepth_eq_zero (args j)
        (productDepth_args_eq_zero_of_mul_le_one args h j))
    let c₀ : Fin m → K := fun j =>
      Classical.choose (Classical.choose_spec (exists_affine_of_productDepth_eq_zero (args j)
        (productDepth_args_eq_zero_of_mul_le_one args h j)))
    (DepthThreeTerm.mk m ⟨coeff, c₀⟩).smul (f (SPFormula.mul args))
  | _, _ => DepthThreeTerm.ofAffine 0 0

private theorem polynomial_mulToDepthThreeTerm {m : ℕ}
    (f : SPFormula K N →₀ K) (args : Fin m → SPFormula K N)
    (h : SPFormula.productDepth (SPFormula.mul args) ≤ 1) :
    (mulToDepthThreeTerm f (SPFormula.mul args) h).polynomial =
      C (f (SPFormula.mul args)) * (SPFormula.mul args).polynomial := by
  change ((DepthThreeTerm.mk m ⟨_, _⟩).smul (f (SPFormula.mul args))).polynomial = _
  rw [DepthThreeTerm.polynomial_smul, SPFormula.polynomial_mul]
  congr 1
  simp only [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hc := Classical.choose_spec (Classical.choose_spec
    (exists_affine_of_productDepth_eq_zero (args j)
      (productDepth_args_eq_zero_of_mul_le_one args h j)))
  simpa [smul_eq_C_mul] using hc.symm

private def isMulFormula : SPFormula K N → Bool
  | .gate (.mul _) _ => true
  | _ => false

private theorem productDepth_eq_zero_of_not_isMulFormula
    {F H : SPFormula K N} (hmem : H ∈ (SPFormula.linComb F).support)
    (hnot : !isMulFormula H = true) : H.productDepth = 0 := by
  cases H with
  | input _ => rfl
  | gate op args =>
    cases op with
    | const _ => rfl
    | mul _ => simp [isMulFormula] at hnot
    | add m c => exact absurd rfl (support_linComb_not_add F _ hmem m c args)

open Classical in
private theorem mulSupport_card_le_size
    (circ : SPCircuit K N) (F : SPFormula K N)
    (hF_mem : F ∈ Finset.univ.image circ.program.wireFormula) :
    ((SPFormula.linComb F).support.filter (fun H => isMulFormula H)).card ≤ circ.size := by
  let gateToMul (k : Fin circ.size) : SPFormula K N :=
    match circ.program.gateFormula k with
    | .gate (.mul _) args => SPFormula.mul (fun j => SPFormula.flatten (args j))
    | _ => SPFormula.const 0
  have hsub : (SPFormula.linComb F).support.filter (fun H => isMulFormula H) ⊆
      Finset.univ.image gateToMul := by
    intro H hH
    obtain ⟨hmem, his⟩ := Finset.mem_filter.mp hH
    cases hHeq : H with
    | input _ => simp [hHeq, isMulFormula] at his
    | gate op args =>
      cases op with
      | add _ _ | const _ => simp [hHeq, isMulFormula] at his
      | mul m =>
        obtain ⟨k, m', args', h1, h2⟩ :=
          mem_support_linComb_mul_exists circ F hF_mem hmem m args hHeq
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by simp [gateToMul, h2, ← h1, hHeq]⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq (Finset.card_fin circ.size)

private theorem exists_ofAffine_eq_linSupport_sum
    (f : SPFormula K N →₀ K) (linSupport : Finset (SPFormula K N))
    (hlin_zero : ∀ H ∈ linSupport, H.productDepth = 0) :
    ∃ linTerm : DepthThreeTerm K (Fin N),
      linTerm.polynomial = ∑ H ∈ linSupport, f H • H.polynomial := by
  classical
  let hcoeff (H : SPFormula K N) : (Fin N → K) × K :=
    if h : H ∈ linSupport then
      let hex := exists_affine_of_productDepth_eq_zero H (hlin_zero H h)
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    else (0, 0)
  refine ⟨DepthThreeTerm.ofAffine (fun i => ∑ H ∈ linSupport, f H * (hcoeff H).1 i)
    (∑ H ∈ linSupport, f H * (hcoeff H).2), ?_⟩
  rw [DepthThreeTerm.polynomial_ofAffine]
  have hrhs : ∑ H ∈ linSupport, f H • H.polynomial =
      ∑ H ∈ linSupport, C (f H) * ((∑ i : Fin N, C ((hcoeff H).1 i) * X i) + C ((hcoeff H).2)) :=
    Finset.sum_congr rfl fun H hH => by
      simp only [hcoeff, hH, ↓reduceDIte, smul_eq_C_mul]
      congr 1
      exact Classical.choose_spec
        (Classical.choose_spec (exists_affine_of_productDepth_eq_zero H (hlin_zero H hH)))
  rw [hrhs]
  sum_ring [map_sum, map_mul]

/-- Any `SPCircuit` of `productDepth ≤ 1` collapses into a `DepthThreeCircuit` of top fan-in at
most `circ.size + 1` computing the exact same formal polynomial. -/
theorem SPCircuit.exists_depthThreeCircuit_of_productDepth_le_one
    (circ : SPCircuit K N) (hC : circ.productDepth ≤ 1) :
    ∃ D : DepthThreeCircuit K (Fin N),
      D.topFanIn ≤ circ.size + 1 ∧ D.polynomial = circ.polynomial := by
  classical
  let F : SPFormula K N := circ.toFormula 0
  let f : SPFormula K N →₀ K := SPFormula.linComb F
  have hFdep : ∀ H ∈ f.support, H.productDepth ≤ 1 := fun H hH =>
    (SPFormula.productDepth_le_of_mem_support_linComb F H hH).trans
      ((circ.depthWith_toFormula_le 0 SigmaPiOp.mulCost).trans hC)
  let mulSupport := f.support.filter (fun H => isMulFormula H)
  let linSupport := f.support.filter (fun H => !isMulFormula H)
  obtain ⟨linTerm, hlin_poly⟩ := exists_ofAffine_eq_linSupport_sum f linSupport fun H hH =>
    let ⟨hmem, hnot⟩ := Finset.mem_filter.mp hH
    productDepth_eq_zero_of_not_isMulFormula hmem hnot
  let pickTerm (H : SPFormula K N) : DepthThreeTerm K (Fin N) :=
    if h : H ∈ f.support then mulToDepthThreeTerm f H (hFdep H h)
    else DepthThreeTerm.ofAffine 0 0
  have hmul_poly :
      ∑ H ∈ mulSupport, (pickTerm H).polynomial = ∑ H ∈ mulSupport, f H • H.polynomial := by
    refine Finset.sum_congr rfl fun H hH => ?_
    obtain ⟨hmem, his⟩ := Finset.mem_filter.mp hH
    simp only [pickTerm, hmem, ↓reduceDIte, smul_eq_C_mul]
    cases H with
    | input _ => simp [isMulFormula] at his
    | gate op args =>
      cases op with
      | add _ _ | const _ => simp [isMulFormula] at his
      | mul m => exact polynomial_mulToDepthThreeTerm f args (hFdep _ hmem)
  have hmul_card : mulSupport.card ≤ circ.size :=
    mulSupport_card_le_size circ F (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨⟨linTerm :: mulSupport.toList.map pickTerm⟩,
    by simpa [DepthThreeCircuit.topFanIn] using Nat.add_le_add_right hmul_card 1, ?_⟩
  simp only [DepthThreeCircuit.polynomial, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def]
  have hlist : (mulSupport.toList.map fun x => (pickTerm x).polynomial).sum =
      ∑ H ∈ mulSupport, (pickTerm H).polynomial := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hlist, hlin_poly, hmul_poly, add_comm, ← circ.polynomial_toFormula]
  have hpart : (∑ H ∈ mulSupport, f H • H.polynomial) + (∑ H ∈ linSupport, f H • H.polynomial) =
      ∑ H ∈ f.support, f H • H.polynomial := by
    simpa [mulSupport, linSupport] using
      Finset.sum_filter_add_sum_filter_not f.support (fun H => isMulFormula H = true)
        (fun H => f H • H.polynomial)
  rw [hpart, ← SPFormula.linearCombination_linComb F, Finsupp.linearCombination_apply, Finsupp.sum]

end SPCircuitCollapse

/-! ### Finite-field rank splitting -/

section FiniteFieldRankSplitting

open Cslib.FieldTheory.Finite
  (redExp redExp_zero redExp_le redExp_le_self reducePolyExponents eval_reducePolyExponents)

namespace DepthThreeTerm

variable {K : Type u} [Field K] {σ : Type v}

/-- The `K`-linear subspace spanned by the coefficient vectors of a `DepthThreeTerm`. -/
private noncomputable def linSpace (T : DepthThreeTerm K σ) :
    Submodule K (σ → K) :=
  Submodule.span K (Set.range T.term.coefficients)

/-- The linear rank of a `DepthThreeTerm`: the `K`-dimension of the span of its linear-form
coefficient vectors. -/
private noncomputable def linRank (T : DepthThreeTerm K σ) : ℕ :=
  Module.finrank K T.linSpace

private theorem exists_basis_coeffs_mem_range (T : DepthThreeTerm K σ) :
    ∃ b : Module.Basis (Fin T.linRank) K T.linSpace,
      ∀ a : Fin T.linRank, ((b a : T.linSpace) : σ → K) ∈ Set.range T.term.coefficients := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range T.term.coefficients)
  have : Finite s := ((Set.finite_range T.term.coefficients).subset hs_sub).to_subtype
  let _ := Fintype.ofFinite s
  let b₀ : Module.Basis s K T.linSpace :=
    (Module.Basis.span hs_li).map
      (LinearEquiv.ofEq _ _ (by simpa [Subtype.range_coe_subtype, linSpace] using hs_span))
  let e : s ≃ Fin T.linRank :=
    (Fintype.equivFin s).trans (finCongr (Module.finrank_eq_card_basis b₀).symm)
  exact ⟨b₀.reindex e, fun a => by simpa [b₀] using hs_sub (e.symm a).property⟩

private def dotLinMap [Fintype σ] {t : ℕ}
    (w : Fin t → σ → K) : (σ → K) →ₗ[K] (Fin t → K) where
  toFun x a := ∑ i : σ, w a i * x i
  map_add' x y := funext fun a => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := funext fun a => by sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private theorem surjective_dotLin_of_linearIndependent
    [Fintype σ] {t : ℕ} {w : Fin t → σ → K} (hw : LinearIndependent K w) :
    Function.Surjective (dotLinMap w) := by
  classical
  let M : Matrix (Fin t) σ K := Matrix.of w
  have hinj : Function.Injective M.transpose.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    exact funext <| Fintype.linearIndependent_iff.mp hw c <| funext fun i => by
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc i
  have hrk : Module.finrank K (LinearMap.range (dotLinMap w)) = Module.finrank K (Fin t → K) := by
    have hker := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, M.transpose.finrank_range_mulVecLin,
      Matrix.rank_transpose, ← M.finrank_range_mulVecLin] at hker
    exact hker
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrk)

open Classical in
private theorem card_filter_affine_ne_zero [Fintype K]
    [Fintype σ] [DecidableEq σ] {t : ℕ} {A : (σ → K) →ₗ[K] (Fin t → K)}
    (hsurj : Function.Surjective A) (c : Fin t → K) :
    (Finset.univ.filter fun x : σ → K => ∀ a : Fin t, A x a + c a ≠ 0).card *
        (Fintype.card K) ^ t =
      (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by
  let sec : (Fin t → K) → σ → K := Function.surjInv hsurj
  have hsec (y : Fin t → K) : A (sec y) = y := Function.surjInv_eq hsurj y
  let equivProd : (σ → K) ≃ (Fin t → K) × LinearMap.ker A :=
    { toFun := fun x => (A x, ⟨x - sec (A x), by
        simp only [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩)
      invFun := fun p => sec p.1 + (p.2 : σ → K)
      left_inv := fun x => by simp [add_sub_cancel]
      right_inv := fun p => by
        ext a <;> simp only [map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero,
          add_sub_cancel_left] }
  have hcard_total : (Fintype.card K) ^ (Fintype.card σ) =
      (Fintype.card K) ^ t * Fintype.card (LinearMap.ker A) := by
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr equivProd
  have hgood_card :
      (Finset.univ.filter fun x : σ → K => ∀ a : Fin t, A x a + c a ≠ 0).card =
        (Fintype.card K - 1) ^ t * Fintype.card (LinearMap.ker A) := by
    have hbij : (Finset.univ.filter fun x : σ → K => ∀ a : Fin t, A x a + c a ≠ 0).card =
        ((Fintype.piFinset fun a : Fin t => Finset.univ.erase (-c a)) ×ˢ
          (Finset.univ : Finset (LinearMap.ker A))).card :=
      Finset.card_bij (fun x _ => equivProd x)
        (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [equivProd, Equiv.coe_fn_mk, Finset.mem_product, Fintype.mem_piFinset,
            Finset.mem_erase, Finset.mem_univ, and_true]
          exact fun a => mt add_eq_zero_iff_eq_neg.mpr (hx a))
        (fun _ _ _ _ h => equivProd.injective h)
        (fun p hp => ⟨equivProd.symm p, by
          simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_erase, Finset.mem_univ,
            and_true] at hp
          simp only [equivProd, Equiv.coe_fn_symm_mk, Finset.mem_filter, Finset.mem_univ, true_and,
            map_add, hsec, LinearMap.mem_ker.mp p.2.property, add_zero]
          exact fun a => mt add_eq_zero_iff_eq_neg.mp (hp a), equivProd.apply_symm_apply p⟩)
    simpa [Finset.card_product, Fintype.card_piFinset, Finset.card_erase_of_mem] using hbij
  rw [hgood_card, hcard_total]
  ring

open Classical in
/-- **High-rank vanishing**: a `DepthThreeTerm` of linear rank at least `t` vanishes outside at
most a `(1 - 1 / q) ^ t` fraction of `K ^ σ`. -/
private theorem card_filter_eval_term_ne_zero_le [Fintype K]
    [Fintype σ] [DecidableEq σ] (T : DepthThreeTerm K σ) {t : ℕ} (ht : t ≤ T.linRank) :
    ((Finset.univ : Finset (σ → K)).filter (fun x => MvPolynomial.eval x T.polynomial ≠ 0)).card *
        (Fintype.card K) ^ t ≤
      (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by
  classical
  obtain ⟨b, hmem⟩ := T.exists_basis_coeffs_mem_range
  let e : Fin t ↪ Fin T.linRank := Fin.castLEEmb ht
  let pick (a : Fin t) : Fin T.fanIn := Classical.choose (hmem (e a))
  have hpick (a : Fin t) : T.term.coefficients (pick a) = ((b (e a) : T.linSpace) : σ → K) :=
    Classical.choose_spec (hmem (e a))
  let w : Fin t → σ → K := fun a => T.term.coefficients (pick a)
  have hw_indep : LinearIndependent K w := by
    have hb_indep : LinearIndependent K (fun a : Fin t => ((b (e a) : T.linSpace) : σ → K)) :=
      (b.linearIndependent.comp e e.injective).map' T.linSpace.subtype (Submodule.ker_subtype _)
    simpa [w, hpick] using hb_indep
  have hsub : Finset.univ.filter (fun x : σ → K => MvPolynomial.eval x T.polynomial ≠ 0) ⊆
      Finset.univ.filter
        (fun x => ∀ a : Fin t, dotLinMap w x a + T.term.constants (pick a) ≠ 0) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
    have hx_ne := (Finset.mem_filter.mp hx).2
    rw [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial] at hx_ne
    simp only [smul_eq_C_mul, map_prod, map_add, map_sum, map_mul, eval_C, eval_X] at hx_ne
    exact Finset.prod_ne_zero_iff.mp hx_ne (pick a) (Finset.mem_univ _)
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans_eq
    (card_filter_affine_ne_zero (surjective_dotLin_of_linearIndependent hw_indep) _)

private theorem exists_aeval_linBasis_eq_polynomial
    [Fintype σ] (T : DepthThreeTerm K σ) :
    ∃ (Y : Fin T.linRank → MvPolynomial σ K) (P : MvPolynomial (Fin T.linRank) K),
      (∀ a, (Y a).totalDegree ≤ 1) ∧ MvPolynomial.aeval Y P = T.polynomial := by
  classical
  obtain ⟨b, _⟩ := T.exists_basis_coeffs_mem_range
  let r := T.linRank
  let Y : Fin r → MvPolynomial σ K := fun a => ∑ i : σ, C (((b a : T.linSpace) : σ → K) i) * X i
  let c (j : Fin T.fanIn) : Fin r → K := fun a =>
    (b.repr ⟨T.term.coefficients j, Submodule.subset_span ⟨j, rfl⟩⟩) a
  let P : MvPolynomial (Fin r) K :=
    ∏ j : Fin T.fanIn, ((∑ a : Fin r, C (c j a) * X a) + C (T.term.constants j))
  refine ⟨Y, P, fun a => by total_degree, ?_⟩
  rw [DepthThreeTerm.polynomial, Cslib.Circuits.DepthThree.Term.polynomial]
  simp only [P, smul_eq_C_mul, map_prod, map_add, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hci (i : σ) : T.term.coefficients j i =
      ∑ a : Fin r, c j a * ((b a : T.linSpace) : σ → K) i := by
    have hcoe := congrArg T.linSpace.subtype
      (b.sum_repr ⟨T.term.coefficients j, Submodule.subset_span ⟨j, rfl⟩⟩)
    rw [map_sum] at hcoe
    simpa only [c, map_smul, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using (congrFun hcoe i).symm
  congr 1
  sum_ring [Y, hci, map_sum, map_mul]

/-- **Low-rank degree reduction**: a `DepthThreeTerm` of linear rank strictly less than `t` agrees
pointwise on `K ^ σ` with a polynomial of total degree at most `(t - 1) * (q - 1)`. -/
private theorem exists_mvPolynomial_totalDegree_le_of_linRank_lt [Fintype K]
    [Fintype σ] (T : DepthThreeTerm K σ) {t : ℕ} (ht : T.linRank < t) :
    ∃ Q : MvPolynomial σ K,
      Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) ∧
      ∀ x : σ → K, MvPolynomial.eval x Q = MvPolynomial.eval x T.polynomial := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  obtain ⟨Y, P, hY_deg, hTP⟩ := T.exists_aeval_linBasis_eq_polynomial
  let Pred : MvPolynomial (Fin T.linRank) K := reducePolyExponents (Fintype.card K) P
  refine ⟨MvPolynomial.aeval Y Pred, ?_, fun x => ?_⟩
  · simp only [Pred, reducePolyExponents, map_sum, aeval_monomial, algebraMap_eq]
    total_degree
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    total_degree
    exact (Finset.sum_le_card_nsmul _ _ _ fun a _ => redExp_le hq).trans
      (by simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
        Nat.mul_le_mul_right _ (by omega))
  · have haeval (R : MvPolynomial (Fin T.linRank) K) :
        MvPolynomial.eval x (MvPolynomial.aeval Y R) =
          MvPolynomial.eval (fun a => MvPolynomial.eval x (Y a)) R := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂,
        show RingHom.comp (MvPolynomial.eval x) (algebraMap K (MvPolynomial σ K)) = RingHom.id K
          from RingHom.ext fun _ => by simp]
      rfl
    rw [haeval Pred, show MvPolynomial.eval (fun a => MvPolynomial.eval x (Y a)) Pred =
      MvPolynomial.eval (fun a => MvPolynomial.eval x (Y a)) P from
        eval_reducePolyExponents (RingHom.id K) P _, ← haeval P, hTP]

end DepthThreeTerm

namespace DepthThreeCircuit

variable {K : Type u} [Field K] {σ : Type v}

open Classical in
private theorem card_highRank_badSet_le [Fintype K]
    [Fintype σ] (D : DepthThreeCircuit K σ) (t : ℕ) :
    (Finset.univ.filter fun x : σ → K =>
      ∃ T ∈ D.terms.filter (fun T => decide (t ≤ T.linRank)),
        MvPolynomial.eval x T.polynomial ≠ 0).card * (Fintype.card K) ^ t ≤
      D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by
  let highTerms := D.terms.filter (fun T => decide (t ≤ T.linRank))
  refine (Nat.mul_le_mul_right _ ((Finset.card_le_card (?_ : _ ⊆ highTerms.toFinset.biUnion
    (fun T => Finset.univ.filter fun x => MvPolynomial.eval x T.polynomial ≠ 0))).trans
      Finset.card_biUnion_le)).trans ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨T, hT, hne⟩ := hx.2
    exact Finset.mem_biUnion.mpr
      ⟨T, List.mem_toFinset.mpr hT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  calc (∑ T ∈ highTerms.toFinset,
          (Finset.univ.filter fun x : σ → K => MvPolynomial.eval x T.polynomial ≠ 0).card) *
          (Fintype.card K) ^ t
      = ∑ T ∈ highTerms.toFinset,
          ((Finset.univ.filter fun x : σ → K => MvPolynomial.eval x T.polynomial ≠ 0).card *
            (Fintype.card K) ^ t) := Finset.sum_mul _ _ _
    _ ≤ ∑ _T ∈ highTerms.toFinset,
          ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) :=
        Finset.sum_le_sum fun T hT => T.card_filter_eval_term_ne_zero_le
          (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hT)).2)
    _ = highTerms.toFinset.card *
          ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ D.topFanIn * ((Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ)) :=
        Nat.mul_le_mul_right _
          ((List.toFinset_card_le highTerms).trans (List.length_filter_le _ _))
    _ = D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) := by ring

open Classical in
private theorem list_sum_split_by_rank
    [Fintype σ] (t : ℕ) (pickLow : DepthThreeTerm K σ → MvPolynomial σ K)
    (x : σ → K) (hpick : ∀ T, T.linRank < t →
      MvPolynomial.eval x (pickLow T) = MvPolynomial.eval x T.polynomial)
    (L : List (DepthThreeTerm K σ)) :
    (L.map fun T => MvPolynomial.eval x T.polynomial).sum =
      ((L.filter fun T => decide (T.linRank < t)).map
        fun T => MvPolynomial.eval x (pickLow T)).sum +
      ((L.filter fun T => decide (t ≤ T.linRank)).map
        fun T => MvPolynomial.eval x T.polynomial).sum := by
  induction L with
  | nil => simp
  | cons T rest ih =>
    by_cases hlt : T.linRank < t
    · simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq, hlt,
        show ¬(t ≤ T.linRank) by omega, ↓reduceIte, ih, hpick T hlt]
      abel
    · simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq, hlt,
        show t ≤ T.linRank by omega, ↓reduceIte, ih]
      abel

/-- **Finite-field rank-splitting lemma**: for every `DepthThreeCircuit` `D` over `F_q` and any rank
threshold `t`, there exist a bad set `E ⊆ K ^ σ` of size at most
`D.topFanIn * ((q - 1) / q) ^ t * q ^ |σ|` and a polynomial `Q` of total degree at most
`(t - 1) * (q - 1)` agreeing with `D.polynomial` everywhere on `(K ^ σ) \ E`. -/
theorem exists_lowDegree_approx [Fintype K]
    [Fintype σ] (D : DepthThreeCircuit K σ) (t : ℕ) :
    ∃ (E : Finset (σ → K)) (Q : MvPolynomial σ K),
      E.card * (Fintype.card K) ^ t ≤
        D.topFanIn * (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Fintype.card σ) ∧
      Q.totalDegree ≤ (t - 1) * (Fintype.card K - 1) ∧
      ∀ x : σ → K, x ∉ E → MvPolynomial.eval x Q = MvPolynomial.eval x D.polynomial := by
  classical
  let highTerms := D.terms.filter (fun T => decide (t ≤ T.linRank))
  let lowTerms := D.terms.filter (fun T => decide (T.linRank < t))
  let E : Finset (σ → K) :=
    Finset.univ.filter fun x => ∃ T ∈ highTerms, MvPolynomial.eval x T.polynomial ≠ 0
  let pickLow (T : DepthThreeTerm K σ) : MvPolynomial σ K :=
    if h : T.linRank < t then
      Classical.choose (T.exists_mvPolynomial_totalDegree_le_of_linRank_lt h)
    else 0
  have hQ_deg : (lowTerms.map pickLow).sum.totalDegree ≤ (t - 1) * (Fintype.card K - 1) := by
    induction lowTerms with
    | nil => simp
    | cons T rest ih =>
      simp only [List.map_cons, List.sum_cons]
      refine (totalDegree_add _ _).trans (max_le ?_ ih)
      total_degree
      exact (Classical.choose_spec (T.exists_mvPolynomial_totalDegree_le_of_linRank_lt ‹_›)).1
  refine ⟨E, (lowTerms.map pickLow).sum, by convert D.card_highRank_badSet_le t, hQ_deg,
    fun x hx => ?_⟩
  have hhigh_zero : (highTerms.map fun T => MvPolynomial.eval x T.polynomial).sum = 0 :=
    List.sum_eq_zero fun y hy => by
      obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hy
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, hT, hne⟩)
  have hsplit := list_sum_split_by_rank t pickLow x (fun T hlt => by
    simp only [pickLow, hlt, ↓reduceDIte]
    exact (Classical.choose_spec (T.exists_mvPolynomial_totalDegree_le_of_linRank_lt hlt)).2 x)
    D.terms
  simp only [DepthThreeCircuit.polynomial, map_list_sum, List.map_map, Function.comp_def]
  rw [hsplit]
  change _ = _ + (highTerms.map fun T => MvPolynomial.eval x T.polynomial).sum
  rw [hhigh_zero, add_zero]

end DepthThreeCircuit

end FiniteFieldRankSplitting

end Cslib.Circuits.Arithmetic
