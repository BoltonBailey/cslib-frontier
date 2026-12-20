/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthFive.Model
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import CslibFrontier.Computability.Circuit.Arithmetic.DepthFive.OfFintype
import CslibFrontier.Foundations.Combinatorics.PartitionCount.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Newton–Girard homogenization of non-homogeneous depth-three circuits and formulas

Over a field `K` of characteristic zero, Newton's identities express the `k`-th elementary
symmetric polynomial `esymm ι K k` as a `K`-linear combination of products of power sums
`psumPart ι K μ` indexed by integer partitions `μ : Nat.Partition k` (`esymm_eq_sum_partition`).
Evaluating this identity at rescaled linear forms extracts the degree-`d` homogeneous component of
any non-homogeneous depth-three (`ΣΠΣ`) circuit `D : DepthThreeCircuit K σ` (reusing the canonical
normal form from `DepthThreeFiniteField` / `DepthThree.Term`), and in particular of any
non-homogeneous `ΣΠΣ` arithmetic formula `F : SPFormula K N` (`F.productDepth ≤ 1`), as a
syntactically homogeneous depth-five (`ΣΠΣΠΣ`) circuit `c : DepthFive.Circuit K σ` whose gate count
is bounded linearly in `F.nodeCount`:

`c.size ≤ (2 * d + 2 + Fintype.card (Nat.Partition d)) * F.nodeCount`.

Concretely, every `F : SPFormula K N` with `F.productDepth ≤ 1` converts into a
`DepthThreeCircuit K (Fin N)` with `D.topFanIn ≤ F.nodeCount` and total product fan-in
`(D.terms.map DepthThreeTerm.fanIn).sum ≤ F.nodeCount`. For each `DepthThreeTerm` `T`, splitting
its `T.fanIn` affine factors into zero-constant (`Z_T`, of size `r_T`) and nonzero-constant
(`NZ_T`, of size `s_T`):

* if `d < r_T`, the degree-`d` homogeneous component of `T.polynomial` is `0`;
* if `r_T ≤ d`, setting `k_T = d - r_T`, the degree-`d` component equals
  `(∏_{j ∈ NZ_T} a_{T,j}) · (∏_{u ∈ Z_T} L_{T,u}) · e_{k_T}({a_{T,j}⁻¹ L_{T,j}}_{j ∈ NZ_T})`.

Expanding `e_{k_T}` via Newton–Girard places `∏_{u ∈ Z_T} L_{T,u}` and the powers `L_{T,j}^q`
(`1 ≤ q ≤ k_T`) at the lower product layer, the power sums `∑_{j ∈ NZ_T} (a_{T,j}⁻¹ L_{T,j})^q` at
the middle sum layer, and the `p(k_T) ≤ p(d)` partition products at the upper product layer of a
syntactically homogeneous `DepthFive.Circuit` built via `DepthFive.Circuit.ofFintype`.

## Main definitions

* `Cslib.Circuits.DepthThree.newtonCoeff`: universal Newton–Girard coefficients expressing
  `esymm _ K k` in the power-sum partition basis `psumPart`.
* `Cslib.Circuits.DepthThree.homogenizeDepthThreeTerm`,
  `Cslib.Circuits.DepthThree.homogenizeDepthThreeCircuit`,
  `Cslib.Circuits.DepthThree.homogenizeSPFormula`: compilation of `DepthThreeTerm`s,
  `DepthThreeCircuit`s, and `SPFormula`s of product-depth at most `1` into syntactically
  homogeneous `DepthFive.Circuit`s computing their degree-`d` homogeneous components.

## Main results

* `Cslib.Circuits.DepthThree.esymm_eq_sum_partition`: Newton–Girard expansion of `esymm ι K k`
  over any `[Field K] [CharZero K]`.
* `Cslib.Circuits.DepthThree.multiset_esymm_eq_sum_partition`: specialization to any finite family
  of elements in a commutative `K`-algebra.
* `Cslib.Circuits.DepthThree.polynomial_homogenizeDepthThreeCircuit`,
  `Cslib.Circuits.DepthThree.size_homogenizeDepthThreeCircuit_le`: correctness and gate-count bound
  for homogenizing `DepthThreeCircuit K σ`.
* `Cslib.Circuits.DepthThree.polynomial_homogenizeSPFormula`:
  `(homogenizeSPFormula e F hF d).polynomial = homogeneousComponent d (rename e F.polynomial)`.
* `Cslib.Circuits.DepthThree.size_homogenizeSPFormula_le`:
  `(homogenizeSPFormula e F hF d).size ≤ (2 * d + 2 + p(d)) * F.nodeCount`.

## References

* Classical Newton–Girard identities (formalized in Mathlib as `MvPolynomial.mul_esymm_eq_sum`).
* [A. Shpilka, A. Wigderson, *Depth-3 arithmetic circuits over fields of characteristic
  zero*][ShpilkaWigderson2001], Computational Complexity 10 (2001), 1–27 (homogenization via
  Newton identities).
* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial Lower Bounds Against Low-Depth
  Algebraic Circuits*][LimayeSrinivasanTavenas2021] (Section 3, Lemma 10 and Section 7, Lemma 19).
-/

public section

namespace Cslib.Circuits.DepthThree

open MvPolynomial Cslib.Circuits.Arithmetic Cslib.Circuits.DepthFive

/-! ### Partition helpers -/

section Partitions

/-- Prepend a positive part `j` (`0 < j`) to a partition of `m` with `j + m = k` to form a
partition of `k`. -/
private def consPart {k m j : ℕ} (hj1 : 0 < j) (hsum : j + m = k) (ν : Nat.Partition m) :
    Nat.Partition k where
  parts := j ::ₘ ν.parts
  parts_pos {i} hi := by
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · exact hj1
    · exact ν.parts_pos hi'
  parts_sum := by
    rw [Multiset.sum_cons, ν.parts_sum, hsum]

end Partitions

/-! ### Newton–Girard expansion over characteristic zero -/

section NewtonGirard

/-- Universal Newton–Girard coefficients over a field `K`: recursively defined from Newton's
identity `k · e_k = ∑_{j=1}^k (-1)^{j-1} e_{k-j} · p_j` so that in characteristic zero,
`esymm ι K k = ∑ μ : Nat.Partition k, C (newtonCoeff K μ) * psumPart ι K μ`. -/
noncomputable def newtonCoeff (K : Type*) [Field K] : ∀ {k : ℕ}, Nat.Partition k → K
  | 0, _ => 1
  | k + 1, μ =>
    ((k + 1 : ℕ) : K)⁻¹ *
      ∑ j : Fin (k + 1),
        ∑ ν : Nat.Partition (k - j.val),
          if consPart (Nat.succ_pos j.val)
              (by have := j.isLt; omega : j.val + 1 + (k - j.val) = k + 1) ν = μ then
            (-1 : K) ^ j.val * newtonCoeff K ν
          else 0
termination_by k _ => k

/-- **Newton–Girard partition expansion** over any field of characteristic zero: the `k`-th
elementary symmetric polynomial is a `K`-linear combination of the `|Nat.Partition k|` power-sum
products `psumPart ι K μ`. -/
theorem esymm_eq_sum_partition (ι : Type*) [Fintype ι] (K : Type*) [Field K] [CharZero K]
    (k : ℕ) :
    esymm ι K k = ∑ μ : Nat.Partition k, C (newtonCoeff K μ) * psumPart ι K μ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [esymm_zero, Finset.sum_eq_single_of_mem (Nat.Partition.indiscrete 0) (Finset.mem_univ _)
        (fun _ _ hne => absurd (Subsingleton.elim _ _) hne)]
      simp [newtonCoeff, psumPart_zero]
    | succ k =>
      have hk : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      apply mul_left_cancel₀ (C_ne_zero.mpr hk)
      have hrhs :
          C ((k + 1 : ℕ) : K) * ∑ μ : Nat.Partition (k + 1), C (newtonCoeff K μ) * psumPart ι K μ =
            ∑ j : Fin (k + 1),
              C ((-1 : K) ^ j.val) * esymm ι K (k - j.val) * psum ι K (j.val + 1) := by
        rw [Finset.mul_sum]
        simp_rw [newtonCoeff, ← mul_assoc, ← map_mul, mul_inv_cancel_left₀ hk, map_sum,
          Finset.sum_mul, apply_ite C, map_zero, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm, ih (k - j.val) (by omega), Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ => ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, psumPart, consPart,
          Multiset.map_cons, Multiset.prod_cons, map_mul]
        ring
      rw [hrhs, map_natCast, MvPolynomial.mul_esymm_eq_sum, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun (j : Fin (k + 1)) _ => (k - j.val, j.val + 1))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩)
        (fun _ _ _ _ h => Fin.ext (Nat.succ.inj (Prod.mk.inj h).2))
        (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
          exact ⟨⟨k - a.1, by omega⟩, Finset.mem_univ _, by ext <;> dsimp <;> omega⟩)
        (fun j _ => ?_)
      have hsign : (-1 : MvPolynomial ι K) ^ (k + 1 + 1) * (-1) ^ (k - j.val) = (-1) ^ j.val := by
        rw [← pow_add, show k + 1 + 1 + (k - j.val) = 2 * (k + 1 - j.val) + j.val by omega,
          pow_add, pow_mul]
        simp
      rw [map_pow, map_neg, map_one, ← hsign]
      ring

/-- Specialization of the Newton–Girard partition expansion to any finite family `g : ι → R`
in a commutative `K`-algebra `R` over a field `K` of characteristic zero. -/
theorem multiset_esymm_eq_sum_partition {K R ι : Type*} [Field K] [CharZero K]
    [CommRing R] [Algebra K R] [Fintype ι] (g : ι → R) (k : ℕ) :
    (Finset.univ.val.map g).esymm k =
      ∑ μ : Nat.Partition k,
        algebraMap K R (newtonCoeff K μ) *
          (μ.parts.map (fun q => ∑ j : ι, g j ^ q)).prod := by
  simpa [aeval_esymm_eq_multiset_esymm, psumPart, psum, map_sum, map_multiset_prod,
    Multiset.map_map, Function.comp_def] using congrArg (aeval g) (esymm_eq_sum_partition ι K k)

end NewtonGirard

/-! ### Internal depth-five circuit helpers -/

section InternalHelpers

/-- The zero homogeneous depth-five circuit of formal degree `d`. -/
private noncomputable def depthFiveZero (K σ : Type*) [Zero K] (d : ℕ) : DepthFive.Circuit K σ :=
  DepthFive.Circuit.ofFintype (L := Empty) (M := Empty) (U := Empty) d
    Empty.elim (fun l => Empty.elim l) Empty.elim Empty.elim (fun m => m.elim)
    Empty.elim (fun u => Empty.elim u) Empty.elim (fun u => u.elim)

private theorem size_depthFiveZero (K σ : Type*) [CommSemiring K] (d : ℕ) :
    (depthFiveZero K σ d).size = 0 := by
  simp [depthFiveZero, DepthFive.Circuit.size_ofFintype]

private theorem polynomial_depthFiveZero {K σ : Type*} [CommSemiring K] [Fintype σ] (d : ℕ) :
    (depthFiveZero K σ d).polynomial = 0 := by
  simp [depthFiveZero, DepthFive.Circuit.polynomial_ofFintype]

/-- Disjoint-union sum of two homogeneous depth-five circuits of the same formal degree,
constructed via `DepthFive.Circuit.ofFintype`. -/
private noncomputable def depthFiveAdd {K σ : Type*} [Zero K] (c₁ c₂ : DepthFive.Circuit K σ)
    (hdeg : c₁.degree = c₂.degree) : DepthFive.Circuit K σ :=
  DepthFive.Circuit.ofFintype
    (L := Fin c₁.lower ⊕ Fin c₂.lower)
    (M := Fin c₁.middle ⊕ Fin c₂.middle)
    (U := Fin c₁.upper ⊕ Fin c₂.upper)
    c₁.degree
    (Sum.elim c₁.lowerDeg c₂.lowerDeg)
    (fun | .inl i₁ => c₁.lowerForms i₁ | .inr i₂ => c₂.lowerForms i₂)
    (Sum.elim c₁.middleDeg c₂.middleDeg)
    (fun | .inl j₁, .inl i₁ => c₁.middleCoeff j₁ i₁
         | .inr j₂, .inr i₂ => c₂.middleCoeff j₂ i₂
         | _, _ => 0)
    (fun m l hne => by
      cases m <;> cases l
      · exact c₁.middle_hom _ _ hne
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact c₂.middle_hom _ _ hne)
    (Sum.elim c₁.upperArity c₂.upperArity)
    (fun | .inl t₁ => fun a => .inl (c₁.upperInputs t₁ a)
         | .inr t₂ => fun a => .inr (c₂.upperInputs t₂ a))
    (Sum.elim c₁.outCoeff c₂.outCoeff)
    (fun u hne => by
      cases u
      · exact c₁.out_hom _ hne
      · rw [hdeg]; exact c₂.out_hom _ hne)

private theorem size_depthFiveAdd {K σ : Type*} [CommSemiring K]
    (c₁ c₂ : DepthFive.Circuit K σ) (hdeg : c₁.degree = c₂.degree) :
    (depthFiveAdd c₁ c₂ hdeg).size = c₁.size + c₂.size := by
  rw [depthFiveAdd, DepthFive.Circuit.size_ofFintype]
  simp only [Fintype.card_sum, Fintype.card_fin, DepthFive.Circuit.size]
  omega

private theorem polynomial_depthFiveAdd {K σ : Type*} [CommSemiring K] [Fintype σ]
    (c₁ c₂ : DepthFive.Circuit K σ) (hdeg : c₁.degree = c₂.degree) :
    (depthFiveAdd c₁ c₂ hdeg).polynomial = c₁.polynomial + c₂.polynomial := by
  rw [depthFiveAdd, DepthFive.Circuit.polynomial_ofFintype, Fintype.sum_sum_type]
  simp only [DepthFive.Circuit.polynomial, DepthFive.Circuit.upperPoly,
    DepthFive.Circuit.middlePoly, DepthFive.Circuit.lowerPoly, Fintype.sum_sum_type, map_zero,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rfl

end InternalHelpers

/-! ### Converting `SPFormula` of `productDepth ≤ 1` into `DepthThreeCircuit` -/

section SPFormulaToDepthThree

/-- Extract the linear coefficients and constant term of any `SPFormula` of product-depth `0`. -/
private def spFormulaToAffine {K : Type*} [CommRing K] {N : ℕ} :
    (F : SPFormula K N) → F.productDepth = 0 → (Fin N → K) × K
  | .input i, _ => (fun v => if v = i then 1 else 0, 0)
  | .gate (.const a) _, _ => (0, a)
  | .gate (.add _ c) args, hF =>
    have hargs : ∀ j, SPFormula.productDepth (args j) = 0 := fun j =>
      Nat.eq_zero_of_le_zero <|
        (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans
          hF.le
    (fun v => ∑ j, c j * (spFormulaToAffine (args j) (hargs j)).1 v,
     ∑ j, c j * (spFormulaToAffine (args j) (hargs j)).2)
  | .gate (.mul _) _, hF => absurd hF (Nat.succ_ne_zero _)

private theorem polynomial_spFormulaToAffine {K : Type*} [CommRing K] {N : ℕ}
    (F : SPFormula K N) (hF : F.productDepth = 0) :
    (∑ v : Fin N, C ((spFormulaToAffine F hF).1 v) * X v) + C ((spFormulaToAffine F hF).2) =
      F.polynomial := by
  induction F with
  | input i => simp [spFormulaToAffine, apply_ite C, ite_mul]
  | gate op args ih =>
    cases op with
    | const a => simp [spFormulaToAffine, Subsingleton.elim args Fin.elim0]
    | mul m => exact absurd hF (Nat.succ_ne_zero _)
    | add m c =>
      have hargs : ∀ j, SPFormula.productDepth (args j) = 0 := fun j =>
        Nat.eq_zero_of_le_zero <|
          (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans
            hF.le
      simp only [spFormulaToAffine, SPFormula.polynomial_add]
      simp_rw [← ih _ (hargs _)]
      sum_ring [map_sum, map_mul]

/-- Construct a `DepthThreeTerm` of fan-in `1` computing an affine linear polynomial
`c₀ + ∑ i, coeff i * X i`. -/
private def termOfAffine {K σ : Type*} (coeff : σ → K) (c₀ : K) : DepthThreeTerm K σ where
  fanIn := 1
  term :=
    { coefficients := fun _ => coeff
      constants := fun _ => c₀ }

private theorem polynomial_termOfAffine {K σ : Type*} [CommRing K] [Fintype σ]
    (coeff : σ → K) (c₀ : K) :
    (termOfAffine coeff c₀).polynomial = (∑ i : σ, C (coeff i) * X i) + C c₀ := by
  rw [termOfAffine, DepthThreeTerm.polynomial, DepthThree.Term.polynomial, Fin.prod_univ_one]
  simp [smul_eq_C_mul]

/-- Scale a `DepthThreeTerm` by a scalar `a : K`. If `fanIn = 0`, introduce one constant factor `a`;
otherwise scale the `0`-th factor. -/
private def termSmul {K σ : Type*} [CommRing K] (a : K) (T : DepthThreeTerm K σ) :
    DepthThreeTerm K σ :=
  match T with
  | ⟨0, _⟩ => termOfAffine (fun _ => 0) a
  | ⟨d + 1, t⟩ =>
    { fanIn := d + 1
      term :=
        { coefficients :=
            Fin.cases (fun i => a * t.coefficients 0 i) (fun j => t.coefficients j.succ)
          constants := Fin.cases (a * t.constants 0) (fun j => t.constants j.succ) } }

private theorem polynomial_termSmul {K σ : Type*} [CommRing K] [Fintype σ]
    (a : K) (T : DepthThreeTerm K σ) :
    (termSmul a T).polynomial = C a * T.polynomial := by
  rcases T with ⟨_ | d, t⟩
  · rw [termSmul, polynomial_termOfAffine, DepthThreeTerm.polynomial, DepthThree.Term.polynomial]
    simp
  · rw [termSmul, DepthThreeTerm.polynomial, DepthThreeTerm.polynomial, DepthThree.Term.polynomial,
      DepthThree.Term.polynomial, Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
    simp [smul_eq_C_mul, mul_add, Finset.mul_sum, mul_assoc]

/-- Convert any `SPFormula K N` of product-depth at most `1` into the canonical unrestricted
`DepthThreeCircuit K (Fin N)` (reusing `DepthThreeTerm` and `DepthThree.Term`). -/
private def toDepthThreeCircuit {K : Type*} [CommRing K] {N : ℕ} :
    (F : SPFormula K N) → F.productDepth ≤ 1 → DepthThreeCircuit K (Fin N)
  | .input i, _ => ⟨[termOfAffine (fun v => if v = i then 1 else 0) 0]⟩
  | .gate (.const a) _, _ => ⟨[termOfAffine 0 a]⟩
  | .gate (.add _ c) args, hF =>
    have hargs : ∀ j, SPFormula.productDepth (args j) ≤ 1 := fun j =>
      (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans hF
    ⟨(List.ofFn fun j =>
      (toDepthThreeCircuit (args j) (hargs j)).terms.map (termSmul (c j))).flatten⟩
  | .gate (.mul m) args, hF =>
    have hargs : ∀ j, SPFormula.productDepth (args j) = 0 := fun j => by
      have hsup : (Finset.univ.sup fun j => SPFormula.productDepth (args j)) = 0 := by
        change (Finset.univ.sup fun j => SPFormula.productDepth (args j)) + 1 ≤ 1 at hF
        omega
      exact Nat.eq_zero_of_le_zero <|
        (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans
          hsup.le
    ⟨[⟨m, ⟨fun j => (spFormulaToAffine (args j) (hargs j)).1,
           fun j => (spFormulaToAffine (args j) (hargs j)).2⟩⟩]⟩

private theorem polynomial_toDepthThreeCircuit {K : Type*} [CommRing K] {N : ℕ}
    (F : SPFormula K N) (hF : F.productDepth ≤ 1) :
    (toDepthThreeCircuit F hF).polynomial = F.polynomial := by
  induction F with
  | input i =>
    simp [toDepthThreeCircuit, DepthThreeCircuit.polynomial, polynomial_termOfAffine,
      apply_ite C, ite_mul]
  | gate op args ih =>
    cases op with
    | const a =>
      simp [toDepthThreeCircuit, DepthThreeCircuit.polynomial, polynomial_termOfAffine,
        Subsingleton.elim args Fin.elim0]
    | add m c =>
      have hargs : ∀ j, SPFormula.productDepth (args j) ≤ 1 := fun j =>
        (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans hF
      simp only [toDepthThreeCircuit, DepthThreeCircuit.polynomial, SPFormula.polynomial_add,
        List.map_flatten, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn,
        Function.comp_def, polynomial_termSmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.sum_map_mul_left, ← DepthThreeCircuit.polynomial, ih j (hargs j)]
    | mul m =>
      simp only [toDepthThreeCircuit, DepthThreeCircuit.polynomial, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, DepthThreeTerm.polynomial,
        DepthThree.Term.polynomial, SPFormula.polynomial_mul, smul_eq_C_mul]
      exact Finset.prod_congr rfl fun j _ => polynomial_spFormulaToAffine (args j) _

private theorem sum_max_one_fanIn_toDepthThreeCircuit_le {K : Type*} [CommRing K] {N : ℕ}
    (F : SPFormula K N) (hF : F.productDepth ≤ 1) :
    ((toDepthThreeCircuit F hF).terms.map fun T => max 1 T.fanIn).sum ≤ F.nodeCount := by
  induction F with
  | input i => simp [toDepthThreeCircuit, termOfAffine, Formula.nodeCount_input]
  | gate op args ih =>
    cases op with
    | const a => simp [toDepthThreeCircuit, termOfAffine, Subsingleton.elim args Fin.elim0]
    | mul m =>
      have hm : m ≤ ∑ j : Fin m, (args j).nodeCount := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun j _ =>
          show 1 ≤ (args j).nodeCount by
            cases args j <;> simp [Formula.nodeCount_input, Formula.nodeCount_gate]
      simp only [toDepthThreeCircuit, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Formula.nodeCount_gate]
      change max 1 m ≤ (∑ j : Fin m, (args j).nodeCount) + 1
      omega
    | add m c =>
      have hargs : ∀ j, SPFormula.productDepth (args j) ≤ 1 := fun j =>
        (Finset.le_sup (f := fun j => SPFormula.productDepth (args j)) (Finset.mem_univ j)).trans hF
      have hsmul (a : K) (T : DepthThreeTerm K (Fin N)) :
          max 1 (termSmul a T).fanIn = max 1 T.fanIn := by
        rcases T with ⟨_ | d, t⟩ <;> rfl
      simp only [toDepthThreeCircuit, Formula.nodeCount_gate, List.map_flatten, List.sum_flatten,
        List.map_map, List.map_ofFn, List.sum_ofFn, Function.comp_def, hsmul]
      exact (Finset.sum_le_sum fun j _ => ih j (hargs j)).trans (Nat.le_succ _)

/-- Rename variables of a `DepthThreeTerm` along `e : Fin N → σ`, preserving product fan-in. -/
private def termRename {K σ : Type*} [CommRing K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (T : DepthThreeTerm K (Fin N)) : DepthThreeTerm K σ where
  fanIn := T.fanIn
  term :=
    { coefficients := fun j u => ∑ i : Fin N, if e i = u then T.term.coefficients j i else 0
      constants := T.term.constants }

private theorem polynomial_termRename {K σ : Type*} [CommRing K] [Fintype σ] [DecidableEq σ]
    {N : ℕ} (e : Fin N → σ) (T : DepthThreeTerm K (Fin N)) :
    (termRename e T).polynomial = MvPolynomial.rename e T.polynomial := by
  simp only [termRename, DepthThreeTerm.polynomial, DepthThree.Term.polynomial, map_prod,
    smul_eq_C_mul, map_add, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  refine Finset.prod_congr rfl fun j _ => congrArg (· + _) ?_
  calc ∑ u : σ, (∑ i : Fin N, C (if e i = u then T.term.coefficients j i else 0)) * X u
      = ∑ i : Fin N, ∑ u : σ, if e i = u then C (T.term.coefficients j i) * X u else 0 := by
        sum_ring [apply_ite C, map_zero, ite_mul, zero_mul]
    _ = ∑ i : Fin N, C (T.term.coefficients j i) * X (e i) := by simp

/-- Rename variables of a `DepthThreeCircuit` along `e : Fin N → σ`, preserving `topFanIn` and
every term's `fanIn`. -/
private def circuitRename {K σ : Type*} [CommRing K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (D : DepthThreeCircuit K (Fin N)) : DepthThreeCircuit K σ where
  terms := D.terms.map (termRename e)

private theorem polynomial_circuitRename {K σ : Type*} [CommRing K] [Fintype σ]
    [DecidableEq σ] {N : ℕ} (e : Fin N → σ) (D : DepthThreeCircuit K (Fin N)) :
    (circuitRename e D).polynomial = MvPolynomial.rename e D.polynomial := by
  simp [circuitRename, DepthThreeCircuit.polynomial, List.map_map, Function.comp_def,
    map_list_sum, polynomial_termRename]

end SPFormulaToDepthThree

/-! ### Compiling `DepthThreeTerm`, `DepthThreeCircuit`, and `SPFormula` to depth-five circuits -/

section HomogenizeCompiler

/-- Extract a concrete list of parts representing a partition `μ : Nat.Partition k`. -/
private noncomputable def partList {k : ℕ} (μ : Nat.Partition k) : List ℕ :=
  μ.parts.out

private theorem partList_coe {k : ℕ} (μ : Nat.Partition k) :
    (partList μ : Multiset ℕ) = μ.parts :=
  Quot.out_eq μ.parts

private theorem partList_sum {k : ℕ} (μ : Nat.Partition k) :
    (partList μ).sum = k := by
  rw [← Multiset.sum_coe, partList_coe, μ.parts_sum]

private theorem partList_get_pos {k : ℕ} (μ : Nat.Partition k) (a : Fin (partList μ).length) :
    0 < (partList μ)[a] :=
  μ.parts_pos (partList_coe μ ▸ Multiset.mem_coe.mpr (List.getElem_mem a.isLt))

private theorem prod_partList {R : Type*} [CommMonoid R] {k : ℕ} (μ : Nat.Partition k)
    (f : ℕ → R) :
    (∏ a : Fin (partList μ).length, f ((partList μ)[a])) = (μ.parts.map f).prod := by
  simp [← partList_coe, Fin.prod_univ_fun_getElem]

private theorem partList_pred_lt {k : ℕ} (μ : Nat.Partition k) (b : Fin (partList μ).length) :
    (partList μ)[b] - 1 < k := by
  have hpos := partList_get_pos μ b
  have hle := μ.le_of_mem_parts (partList_coe μ ▸ Multiset.mem_coe.mpr (List.getElem_mem b.isLt))
  simp only [Fin.getElem_fin] at hpos hle ⊢
  omega

private theorem homogenizeTermAux_weight_deg {K σ : Type*} [Field K] [DecidableEq K]
    (T : DepthThreeTerm K σ) (d : ℕ) :
    let Z : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j = 0
    let NZ : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j ≠ 0
    let k : ℕ := d - Fintype.card Z
    ∀ (m : Unit ⊕ Fin k) (l : Unit ⊕ (NZ × Fin k)),
      (match m, l with
        | .inl (), .inl () => (1 : K)
        | .inr q, .inr (j, q') => if q' = q then (T.term.constants j.val)⁻¹ ^ (q.val + 1) else 0
        | _, _ => 0) ≠ 0 →
      (match l with | .inl () => Fintype.card Z | .inr (_, q) => q.val + 1) =
        (match m with | .inl () => Fintype.card Z | .inr q => q.val + 1) := by
  rintro Z NZ k (⟨⟩ | q) (⟨⟩ | ⟨j, q'⟩) hne <;> grind

private theorem homogenizeTermAux_sum_deg {K σ : Type*} [Field K] [DecidableEq K]
    (T : DepthThreeTerm K σ) (d : ℕ)
    (hrd : (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card ≤ d) :
    let Z : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j = 0
    let k : ℕ := d - Fintype.card Z
    ∀ (μ : Nat.Partition k),
      (∏ j : Finset.univ.filter (fun j : Fin T.fanIn => T.term.constants j ≠ 0),
          T.term.constants j.val) * newtonCoeff K μ ≠ 0 →
      ∑ a : Fin ((partList μ).length + 1),
        (match Fin.cases (motive := fun _ => Unit ⊕ Fin k) (.inl ())
            (fun b => .inr ⟨(partList μ)[b] - 1, partList_pred_lt μ b⟩) a with
          | .inl () => Fintype.card Z
          | .inr q => q.val + 1) = d := by
  intro Z k μ _
  rw [Fin.sum_univ_succ, Fin.cases_zero]
  simp only [Fin.cases_succ]
  have hrest : ∑ b : Fin (partList μ).length, ((partList μ)[b] - 1 + 1) = (partList μ).sum := by
    rw [← Fin.sum_univ_getElem]
    exact Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (partList_get_pos μ b)
  rw [hrest, partList_sum μ]
  grind [Fintype.card_coe]

/-- Build the homogeneous depth-five circuit via `DepthFive.Circuit.ofFintype` for a single
`DepthThreeTerm` whose zero-constant factor set `Z` has cardinality `≤ d`. -/
private noncomputable def homogenizeTermAux {K σ : Type*} [Field K] [DecidableEq K]
    (T : DepthThreeTerm K σ) (d : ℕ)
    (hrd : (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card ≤ d) :
    DepthFive.Circuit K σ :=
  let Z : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j = 0
  let NZ : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j ≠ 0
  let k : ℕ := d - Fintype.card Z
  let eZ : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  DepthFive.Circuit.ofFintype
    (L := Unit ⊕ (NZ × Fin k))
    (M := Unit ⊕ Fin k)
    (U := Nat.Partition k)
    d
    (fun | .inl () => Fintype.card Z | .inr (_, q) => q.val + 1)
    (fun | .inl () => fun a => T.term.coefficients (eZ a).val
         | .inr (j, _) => fun _ => T.term.coefficients j.val)
    (fun | .inl () => Fintype.card Z | .inr q => q.val + 1)
    (fun | .inl (), .inl () => 1
         | .inr q, .inr (j, q') => if q' = q then (T.term.constants j.val)⁻¹ ^ (q.val + 1) else 0
         | _, _ => 0)
    (homogenizeTermAux_weight_deg T d)
    (fun μ => (partList μ).length + 1)
    (fun μ =>
      Fin.cases (motive := fun _ => Unit ⊕ Fin k) (.inl ())
        (fun b => .inr ⟨(partList μ)[b] - 1, partList_pred_lt μ b⟩))
    (fun μ => (∏ j : NZ, T.term.constants j.val) * newtonCoeff K μ)
    (homogenizeTermAux_sum_deg T d hrd)

/-- Factor `T.polynomial` into its zero-constant linear factors `Z` and nonzero-constant affine
factors `NZ`, recording that the zero-constant product is homogeneous of degree `|Z|`. -/
private theorem depthThreeTerm_polynomial_split {K σ : Type*} [CommRing K] [DecidableEq K]
    [Fintype σ] (T : DepthThreeTerm K σ) :
    let Z : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j = 0
    let NZ : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j ≠ 0
    let linPoly : Fin T.fanIn → MvPolynomial σ K := fun j =>
      ∑ v : σ, C (T.term.coefficients j v) * X v
    T.polynomial =
        (∏ j : Z, linPoly j.val) * (∏ j ∈ NZ, (linPoly j + C (T.term.constants j))) ∧
      (∏ j : Z, linPoly j.val).IsHomogeneous (Fintype.card Z) := by
  intro Z NZ linPoly
  refine ⟨?_, ?_⟩
  · rw [DepthThreeTerm.polynomial, DepthThree.Term.polynomial,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin T.fanIn => T.term.constants j = 0)]
    simp only [smul_eq_C_mul]
    congr 1
    rw [← Finset.prod_coe_sort Z]
    exact Finset.prod_congr rfl fun j _ => by simp [linPoly, (Finset.mem_filter.mp j.property).2]
  · simpa using IsHomogeneous.prod (Finset.univ : Finset Z)
      (fun j => linPoly j.val) (fun _ => 1) fun j _ =>
        IsHomogeneous.sum _ _ _ fun v _ => isHomogeneous_C_mul_X (T.term.coefficients j.val v) v

private theorem polynomial_homogenizeTermAux {K σ : Type*} [Field K] [CharZero K] [DecidableEq K]
    [Fintype σ] (T : DepthThreeTerm K σ) (d : ℕ)
    (hrd : (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card ≤ d) :
    (homogenizeTermAux T d hrd).polynomial = homogeneousComponent d T.polynomial := by
  let Z : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j = 0
  let NZ : Finset (Fin T.fanIn) := Finset.univ.filter fun j => T.term.constants j ≠ 0
  let k : ℕ := d - Fintype.card Z
  let linPoly : Fin T.fanIn → MvPolynomial σ K := fun j =>
    ∑ v : σ, C (T.term.coefficients j v) * X v
  let g : NZ → MvPolynomial σ K := fun j => C (T.term.constants j.val)⁻¹ * linPoly j.val
  obtain ⟨hsplit, hZ_hom⟩ := depthThreeTerm_polynomial_split T
  have hNZ : (∏ j ∈ NZ, (linPoly j + C (T.term.constants j))) =
      C (∏ j : NZ, T.term.constants j.val) * ∏ j : NZ, (1 + g j) := by
    rw [← Finset.prod_coe_sort NZ, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hne : T.term.constants j.val ≠ 0 := (Finset.mem_filter.mp j.property).2
    simp only [g, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul,
      add_comm]
  have hg_hom : ∀ j : NZ, (g j).IsHomogeneous 1 := fun j =>
    (IsHomogeneous.sum _ _ _ fun v _ =>
      isHomogeneous_C_mul_X (T.term.coefficients j.val v) v).C_mul _
  rw [hsplit, hNZ,
    homogeneousComponent_mul_of_isHomogeneous_ge hZ_hom ((Fintype.card_coe Z).symm ▸ hrd),
    homogeneousComponent_C_mul, homogeneousComponent_prod_one_add hg_hom k,
    multiset_esymm_eq_sum_partition (K := K) g k, homogenizeTermAux,
    DepthFive.Circuit.polynomial_ofFintype, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Fin.prod_univ_succ, Fin.cases_zero, map_mul, algebraMap_eq, ← prod_partList,
    ← mul_assoc (C (∏ j : NZ, T.term.constants j.val)),
    mul_left_comm (∏ j : Z, linPoly j.val)]
  congr 1
  congr 1
  · simp only [Fintype.sum_sum_type, Fintype.sum_unique, map_one, one_mul, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact Fintype.prod_equiv (Fintype.equivFin Z).symm _ (fun j : Z => linPoly j.val) fun _ => rfl
  · refine Finset.prod_congr rfl fun b _ => ?_
    simp only [Fin.cases_succ, Fintype.sum_sum_type, Fintype.sum_unique, map_zero, zero_mul,
      zero_add, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.sub_add_cancel (partList_get_pos μ b), map_pow, ← mul_pow, g, linPoly]

open scoped Classical in
/-- Compile a single `DepthThreeTerm` into a syntactically homogeneous `DepthFive.Circuit`
computing its degree-`d` homogeneous component. -/
noncomputable def homogenizeDepthThreeTerm {K σ : Type*} [Field K] (T : DepthThreeTerm K σ)
    (d : ℕ) : DepthFive.Circuit K σ :=
  if h : (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0).card ≤ d then
    homogenizeTermAux T d h
  else depthFiveZero K σ d

@[simp] theorem degree_homogenizeDepthThreeTerm {K σ : Type*} [Field K] (T : DepthThreeTerm K σ)
    (d : ℕ) : (homogenizeDepthThreeTerm T d).degree = d := by
  classical
  unfold homogenizeDepthThreeTerm
  split_ifs <;> rfl

theorem polynomial_homogenizeDepthThreeTerm {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (T : DepthThreeTerm K σ) (d : ℕ) :
    (homogenizeDepthThreeTerm T d).polynomial = homogeneousComponent d T.polynomial := by
  classical
  unfold homogenizeDepthThreeTerm
  split_ifs with h
  · exact polynomial_homogenizeTermAux T d h
  · obtain ⟨hsplit, hZ_hom⟩ := depthThreeTerm_polynomial_split T
    rw [polynomial_depthFiveZero, hsplit,
      homogeneousComponent_mul_of_isHomogeneous_lt hZ_hom (by rw [Fintype.card_coe]; omega)]

theorem size_homogenizeDepthThreeTerm_le {K σ : Type*} [Field K] (T : DepthThreeTerm K σ)
    (d : ℕ) :
    (homogenizeDepthThreeTerm T d).size ≤
      2 + d + T.fanIn * d + Fintype.card (Nat.Partition d) := by
  classical
  unfold homogenizeDepthThreeTerm
  split_ifs with h
  · rw [homogenizeTermAux, DepthFive.Circuit.size_ofFintype]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe]
    set Z := Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j = 0
    have hNZ : (Finset.univ.filter fun j : Fin T.fanIn => T.term.constants j ≠ 0).card ≤ T.fanIn :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hmul := Nat.mul_le_mul hNZ (Nat.sub_le d Z.card)
    have hpart := Cslib.card_partition_mono (Nat.sub_le d Z.card)
    omega
  · simp [size_depthFiveZero]

/-- Auxiliary recursive compiler returning both the circuit and its degree proof. -/
private noncomputable def homogenizeTermListAux {K σ : Type*} [Field K] :
    List (DepthThreeTerm K σ) → (d : ℕ) → { c : DepthFive.Circuit K σ // c.degree = d }
  | [], d => ⟨depthFiveZero K σ d, rfl⟩
  | T :: rest, d =>
    let restC := homogenizeTermListAux rest d
    ⟨depthFiveAdd (homogenizeDepthThreeTerm T d) restC.val
      ((degree_homogenizeDepthThreeTerm T d).trans restC.property.symm),
      degree_homogenizeDepthThreeTerm T d⟩

/-- Compile an unrestricted `DepthThreeCircuit K σ` into a syntactically homogeneous
`DepthFive.Circuit K σ` computing the degree-`d` homogeneous component of `D.polynomial`. -/
noncomputable def homogenizeDepthThreeCircuit {K σ : Type*} [Field K]
    (D : DepthThreeCircuit K σ) (d : ℕ) : DepthFive.Circuit K σ :=
  (homogenizeTermListAux D.terms d).val

@[simp] theorem degree_homogenizeDepthThreeCircuit {K σ : Type*} [Field K]
    (D : DepthThreeCircuit K σ) (d : ℕ) :
    (homogenizeDepthThreeCircuit D d).degree = d :=
  (homogenizeTermListAux D.terms d).property

theorem polynomial_homogenizeDepthThreeCircuit {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    (D : DepthThreeCircuit K σ) (d : ℕ) :
    (homogenizeDepthThreeCircuit D d).polynomial = homogeneousComponent d D.polynomial := by
  rcases D with ⟨terms⟩
  induction terms with
  | nil => simp [homogenizeDepthThreeCircuit, DepthThreeCircuit.polynomial,
      homogenizeTermListAux, polynomial_depthFiveZero]
  | cons T rest ih =>
    simpa [homogenizeDepthThreeCircuit, DepthThreeCircuit.polynomial, homogenizeTermListAux,
      polynomial_depthFiveAdd, polynomial_homogenizeDepthThreeTerm] using
      congrArg (homogeneousComponent d T.polynomial + ·) ih

theorem size_homogenizeDepthThreeCircuit_le {K σ : Type*} [Field K]
    (D : DepthThreeCircuit K σ) (d : ℕ) :
    (homogenizeDepthThreeCircuit D d).size ≤
      D.topFanIn * (2 + d + Fintype.card (Nat.Partition d)) +
        (D.terms.map DepthThreeTerm.fanIn).sum * d := by
  rcases D with ⟨terms⟩
  induction terms with
  | nil => simp [homogenizeDepthThreeCircuit, homogenizeTermListAux, size_depthFiveZero]
  | cons T rest ih =>
    simp only [homogenizeDepthThreeCircuit, DepthThreeCircuit.topFanIn, homogenizeTermListAux,
      size_depthFiveAdd, List.length_cons, List.map_cons, List.sum_cons, add_mul, one_mul] at ih ⊢
    have := size_homogenizeDepthThreeTerm_le T d
    omega

/-- **Newton–Girard homogenization of non-homogeneous `ΣΠΣ` formulas:** compile any
`F : SPFormula K N` of product-depth at most `1`, with variables renamed along `e : Fin N → σ`,
into a syntactically homogeneous depth-five circuit of formal degree `d` computing
`homogeneousComponent d (rename e F.polynomial)`. -/
noncomputable def homogenizeSPFormula {K σ : Type*} [Field K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (F : SPFormula K N) (hF : F.productDepth ≤ 1) (d : ℕ) :
    DepthFive.Circuit K σ :=
  homogenizeDepthThreeCircuit (circuitRename e (toDepthThreeCircuit F hF)) d

@[simp] theorem degree_homogenizeSPFormula {K σ : Type*} [Field K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (F : SPFormula K N) (hF : F.productDepth ≤ 1) (d : ℕ) :
    (homogenizeSPFormula e F hF d).degree = d :=
  degree_homogenizeDepthThreeCircuit _ d

/-- The homogenized depth-five circuit computes the degree-`d` homogeneous component of
`rename e F.polynomial`. -/
theorem polynomial_homogenizeSPFormula {K σ : Type*} [Field K] [CharZero K] [Fintype σ]
    [DecidableEq σ] {N : ℕ} (e : Fin N → σ) (F : SPFormula K N) (hF : F.productDepth ≤ 1)
    (d : ℕ) :
    (homogenizeSPFormula e F hF d).polynomial =
      homogeneousComponent d (MvPolynomial.rename e F.polynomial) := by
  rw [homogenizeSPFormula, polynomial_homogenizeDepthThreeCircuit, polynomial_circuitRename,
    polynomial_toDepthThreeCircuit F hF]

/-- **Linear-in-`nodeCount` gate-count bound for Newton–Girard homogenization:**
`(homogenizeSPFormula e F hF d).size ≤ (2 * d + 2 + p(d)) * F.nodeCount`. -/
theorem size_homogenizeSPFormula_le {K σ : Type*} [Field K] [DecidableEq σ] {N : ℕ}
    (e : Fin N → σ) (F : SPFormula K N) (hF : F.productDepth ≤ 1) (d : ℕ) :
    (homogenizeSPFormula e F hF d).size ≤
      (2 * d + 2 + Fintype.card (Nat.Partition d)) * F.nodeCount := by
  have hbound : ∀ L : List (DepthThreeTerm K (Fin N)),
      L.length ≤ (L.map fun T => max 1 T.fanIn).sum ∧
        (L.map DepthThreeTerm.fanIn).sum ≤ (L.map fun T => max 1 T.fanIn).sum := by
    intro L
    induction L with
    | nil => simp
    | cons T ts ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  obtain ⟨hlen, hfac⟩ := hbound (toDepthThreeCircuit F hF).terms
  have hmax := sum_max_one_fanIn_toDepthThreeCircuit_le F hF
  have h1 := size_homogenizeDepthThreeCircuit_le (circuitRename e (toDepthThreeCircuit F hF)) d
  simp only [circuitRename, DepthThreeCircuit.topFanIn, List.length_map, List.map_map,
    Function.comp_def, termRename] at h1
  have h2 := Nat.mul_le_mul_right (2 + d + Fintype.card (Nat.Partition d)) (hlen.trans hmax)
  have h3 := Nat.mul_le_mul_right d (hfac.trans hmax)
  rw [homogenizeSPFormula, circuitRename]
  linarith

end HomogenizeCompiler

end Cslib.Circuits.DepthThree
