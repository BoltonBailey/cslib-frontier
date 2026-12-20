/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField.DualSymmetric
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField.RankSplitting
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.Projection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Arithmetic.IMMProjections
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast

/-!
# Exponential lower bounds for unrestricted depth-3 circuits over finite fields

Unconditional `2 ^ Ω_q(n)` lower bounds for **unrestricted** (non-homogeneous, arbitrary product
fan-in) depth-3 (`ΣΠΣ`) arithmetic circuits over arbitrary finite fields `K` (`[Field K]
[Fintype K]`), proving the theorems of Grigoriev–Karpinski [GrigorievKarpinski1998] and
Grigoriev–Razborov [GrigorievRazborov2000].

Lower bounds hold not merely for formal polynomial identity `C.polynomial = f`, but for
**functional equivalence** on `K ^ N` (`∀ x : Fin N → K, eval x C.polynomial = eval x f`), and
cover both:

* explicit unrestricted sums of arbitrary-arity `DepthThree.Term`s (`DepthThreeCircuit K σ`),
  measured by their top fan-in `C.topFanIn` (number of product gates, which bounds below total
  gate/wire count `C.totalSize`), and
* arbitrary unbounded fan-in arithmetic circuits `C : SPCircuit K N` of product-depth at most `1`
  (`C.productDepth ≤ 1`) without `IsSimple` or `wireCount` assumptions, since arbitrary addition
  DAGs above and below the single multiplication layer collapse into a `DepthThreeCircuit` of top
  fan-in at most `C.size + 1` (`SPCircuit.exists_depthThreeCircuit_of_productDepth_le_one`).

## Proof overview

1. **Finite-field rank splitting** (`DepthThreeFiniteField.RankSplitting`): for any rank
   cutoff `t`, every term `T` of linear rank `≥ t` vanishes outside at most a `(1 - 1 / q) ^ t`
   fraction of `K ^ m`, while every term of rank `< t` reduces modulo `Y ^ q - Y` in its rank-`< t`
   basis to a polynomial of total degree at most `(t - 1) * (q - 1)`. Hence `C` agrees with a
   polynomial `Q` of total degree at most `(t - 1) * (q - 1)` outside a bad set `E` of size
   `|E| ≤ C.topFanIn * ((q - 1) / q) ^ t * q ^ m`.
2. **Quadratic extension & Hankel-dual character basis** (`DepthThreeFiniteField.DualBasis`):
   over `L = AdjoinRoot P` (`|L| = q ^ 2`) for an irreducible quadratic `P : K[X]`, Cauchy–Binet
   on Hankel moment minors and Alon's Combinatorial Nullstellensatz yield `φ : K → Lˣ` and a monic
   degree-graded basis `b₀, …, b_{q-1}` with `b_k(a) = φ(a) * h_k(a)` on `K` and
   `natDegree h_k ≤ q - 1 - k`.
3. **Paley–Zygmund fourth-moment tail & dual symmetric / `MOD_3` lower bounds**
   (`DepthThreeFiniteField.PaleyZygmund`, `DepthThreeFiniteField.DualSymmetric`): on
   `G = K ^ m \ E`, every function `G → L` agrees with a polynomial of weighted degree
   `2 * ∑ d_i ≤ (q - 1) * m + 2 * D`, giving `4 ^ Ω_q(m)` lower bounds for `dualSymmPoly K m` and
   `modThree K n`.
4. **Linear-size width-2 ABP → determinant and permanent** (this module): the two-state recurrence
   for `dualSymmPoly K m` compiles into an explicit strictly upper-triangular specialization
   branching program (`IsSubstABP`) of size `O(q ^ 2 * m)`. Using `IsSubstABP.isProjection_det`
   and `IsSubstABP.isProjection_permanent` (`IMMProjections`), we obtain `2 ^ Ω_q(n)` lower bounds
   for both `detFamily K` and `permFamily K` over every finite field `K`.

## Main results

* `Cslib.Circuits.Arithmetic.DepthThreeCircuit`: unrestricted non-homogeneous `ΣΠΣ` circuits.
* `Cslib.Circuits.Arithmetic.SPCircuit.exists_depthThreeCircuit_of_productDepth_le_one`:
  collapse of arbitrary `SPCircuit`s with `C.productDepth ≤ 1` to `DepthThreeCircuit`.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.exists_lowDegree_approx`: rank-splitting lemma.
* `Cslib.Circuits.Arithmetic.eval_dualSymmPoly_perm_invariant`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_dualSymmPoly`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_dualSymmPoly_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_modThree_of_card_eq_two`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_modThree_of_card_eq_two_productDepth_le_one`:
  exponential lower bounds for symmetric and `MOD_3` polynomials.
* `Cslib.Circuits.Arithmetic.exists_isSubstABP_dualSymmPoly`,
  `Cslib.Circuits.Arithmetic.isProjection_dualSymmPoly_det`,
  `Cslib.Circuits.Arithmetic.isProjection_dualSymmPoly_permanent`: linear-size width-2
  specialization branching program and determinant/permanent projections for `dualSymmPoly`.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.compProjection`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.topFanIn_compProjection`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.eval_compProjection`: projection pullback for
  depth-3 circuits.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_det`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.eventually_exp_lt_topFanIn_det`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.not_polynomiallyBounded_det`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_det_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.SPCircuit.eventually_exp_lt_size_det_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.SPCircuit.not_polynomiallyBounded_det_productDepth_le_one`:
  unconditional exponential `2 ^ Ω_q(n)` lower bounds for `detFamily K`.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_permanent`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.eventually_exp_lt_topFanIn_permanent`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.not_polynomiallyBounded_permanent`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_permanent_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.SPCircuit.eventually_exp_lt_size_permanent_productDepth_le_one`,
  `Cslib.Circuits.Arithmetic.SPCircuit.not_polynomiallyBounded_permanent_productDepth_le_one`:
  unconditional exponential `2 ^ Ω_q(n)` lower bounds for `permFamily K`.

## Implementation notes

* This module publicly re-exports `DepthThreeFiniteField.RankSplitting` and
  `DepthThreeFiniteField.DualSymmetric` so downstream callers continue importing the single path
  `CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField`.
* Width-2 specialization ABPs (`IsSubstABP2`) track two output vertices (`n + 1` and `n + 2`) in a
  strictly upper-triangular matrix over `Fin (n + 3)`. Explicit index-order normal-form lemmas for
  `abp2Equiv` and `abp2FinishEquiv` keep strict upper-triangularity and `vecMul` verification
  concise.
* The concrete exponential lower bounds for `detFamily` and `permFamily` share a single projection
  driver (`lower_bound_of_isProjection_dualSymmPoly`) and uniform asymptotic wrappers
  (`not_polynomiallyBounded_of_depthThree_lb`, `eventually_exp_lt_of_depthThree_lb`).

## References

* [D. Grigoriev and M. Karpinski, *An Exponential Lower Bound for Depth 3 Arithmetic
  Circuits*][GrigorievKarpinski1998]
* [D. Grigoriev and A. A. Razborov, *Exponential Lower Bounds for Depth 3 Arithmetic Circuits in
  Algebras of Functions over Finite Fields*][GrigorievRazborov2000]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial DepthThreeFiniteField

/-! ### Polynomial-size width-2 ABP for `dualSymmPoly` -/

section WidthTwoABP

/-- Padding monotonicity for `IsSubstABP`: any polynomial with a size-`k₁` specialization ABP
also has one of any larger size `k₂ ≥ k₁`. -/
private theorem isSubstABP_mono {K : Type*} [CommRing K] {σ : Type*}
    {k₁ k₂ : ℕ} {P : MvPolynomial σ K} (hk : k₁ ≤ k₂) (h : IsSubstABP k₁ P) :
    IsSubstABP k₂ P := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have h' := (ih (by omega)).add (IsSubstABP.of_isSubstEntry (IsSubstEntry.zero))
    simpa [add_zero, Nat.add_assoc] using h'

private theorem isSubstABP_list_foldr {K : Type*} [CommRing K] {σ : Type*}
    {s : ℕ} {op : MvPolynomial σ K → MvPolynomial σ K → MvPolynomial σ K}
    {u : MvPolynomial σ K} (hu : IsSubstABP 0 u)
    (hop : ∀ {k₁ k₂ a b}, IsSubstABP k₁ a → IsSubstABP k₂ b → IsSubstABP (k₁ + k₂ + 1) (op a b))
    (L : List (MvPolynomial σ K)) (hL : ∀ p ∈ L, IsSubstABP s p) :
    IsSubstABP (L.length * (s + 1)) (L.foldr op u) := by
  induction L with
  | nil => simpa using hu
  | cons p ps ih =>
    have hm := hop (hL p (by simp)) (ih fun q hq => hL q (by simp [hq]))
    have hlen : s + ps.length * (s + 1) + 1 = (ps.length + 1) * (s + 1) := by ring
    simpa [hlen] using hm

/-- List product of uniform `IsSubstABP s` polynomials has `IsSubstABP (L.length * (s + 1))`. -/
private theorem isSubstABP_list_prod {K : Type*} [CommRing K] {σ : Type*}
    {s : ℕ} (L : List (MvPolynomial σ K)) (hL : ∀ p ∈ L, IsSubstABP s p) :
    IsSubstABP (L.length * (s + 1)) L.prod := by
  simpa [List.prod_eq_foldr] using isSubstABP_list_foldr
    (IsSubstABP.of_isSubstEntry IsSubstEntry.one) (fun ha hb => ha.mul hb) L hL

/-- List sum of uniform `IsSubstABP s` polynomials has `IsSubstABP (L.length * (s + 1))`. -/
private theorem isSubstABP_list_sum {K : Type*} [CommRing K] {σ : Type*}
    {s : ℕ} (L : List (MvPolynomial σ K)) (hL : ∀ p ∈ L, IsSubstABP s p) :
    IsSubstABP (L.length * (s + 1)) L.sum := by
  simpa [List.sum_eq_foldr] using isSubstABP_list_foldr
    (IsSubstABP.of_isSubstEntry IsSubstEntry.zero) (fun ha hb => ha.add hb) L hL

private theorem isSubstABP_const_mul_lagrangeInd {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {m : ℕ} (c : K) (i : Fin m) (a : K) :
    IsSubstABP (2 * Fintype.card K - 1) (C c * lagrangeInd K i a) := by
  let L : List (MvPolynomial (Fin m) K) := (Finset.univ.erase a).toList.map fun r => X i - C r
  have hL_abp : ∀ p ∈ L, IsSubstABP 1 p := by
    rintro _ hp
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    simpa [sub_eq_add_neg, map_neg] using
      (IsSubstABP.of_isSubstEntry (IsSubstEntry.X i)).add
        (IsSubstABP.of_isSubstEntry (IsSubstEntry.C (-r)))
  have hmul := (IsSubstABP.of_isSubstEntry (IsSubstEntry.C (-c))).mul
    (isSubstABP_list_prod L hL_abp)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hsz : 0 + L.length * (1 + 1) + 1 = 2 * Fintype.card K - 1 := by
    simp only [L, List.length_map, Finset.length_toList,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  have hpoly : C (-c) * L.prod = C c * lagrangeInd K i a := by
    simp [L, lagrangeInd, mul_neg]
  rwa [hsz, hpoly] at hmul

/-- Any univariate Lagrange interpolant `lagrangeInterpVar K α i` has a specialization ABP of size
`2 * |K| ^ 2`. -/
private theorem isSubstABP_lagrangeInterpVar {K : Type*} [Field K] [Fintype K]
    {m : ℕ} (α : K → K) (i : Fin m) :
    IsSubstABP (2 * (Fintype.card K) ^ 2) (lagrangeInterpVar K α i) := by
  classical
  let L : List (MvPolynomial (Fin m) K) :=
    (Finset.univ : Finset K).toList.map fun a => C (α a) * lagrangeInd K i a
  have hsum := isSubstABP_list_sum L fun _ hp => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact isSubstABP_const_mul_lagrangeInd (α a) i a
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hlen : L.length * ((2 * Fintype.card K - 1) + 1) = 2 * (Fintype.card K) ^ 2 := by
    simp only [L, List.length_map, Finset.length_toList, Finset.card_univ]
    have h2q : (2 * Fintype.card K - 1) + 1 = 2 * Fintype.card K := by omega
    rw [h2q]
    ring
  have hpoly : L.sum = lagrangeInterpVar K α i := by
    simp [L, lagrangeInterpVar]
  rwa [hlen, hpoly] at hsum

private def IsSubstABP2 {K : Type*} [CommRing K] {σ : Type*} (n : ℕ)
    (P₀ P₁ : MvPolynomial σ K) : Prop :=
  ∃ (N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K))
    (q : Fin (n + 3) → MvPolynomial σ K),
    IsSubstMatrix N ∧ (∀ i j, j ≤ i → N i j = 0) ∧
      q = Pi.single 0 1 + Matrix.vecMul q N ∧
      q ⟨n + 1, by omega⟩ = P₀ ∧ q ⟨n + 2, by omega⟩ = P₁

private theorem abp2_init {K : Type*} [CommRing K] {σ : Type*} :
    IsSubstABP2 (K := K) (σ := σ) 0 1 0 := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0,
    fun i => if i = 2 then 0 else 1, fun i j => ?_, fun i j hji => ?_, ?_, rfl, rfl⟩
  · simp only [Matrix.of_apply]
    split_ifs <;> [exact .one; exact .zero]
  · exact ite_eq_right fun ⟨hi, hj⟩ => absurd (hi ▸ hj ▸ hji) (by decide)
  · refine funext fun i => ?_
    fin_cases i <;> simp [Matrix.vecMul, dotProduct]

private theorem IsSubstABP2.rename {K : Type*} [CommRing K] {σ τ : Type*} (f : σ → τ)
    {n : ℕ} {P₀ P₁ : MvPolynomial σ K} (h : IsSubstABP2 n P₀ P₁) :
    IsSubstABP2 n (MvPolynomial.rename f P₀) (MvPolynomial.rename f P₁) := by
  obtain ⟨N, q, hM, hN, hq, hP₀, hP₁⟩ := h
  refine ⟨N.map (MvPolynomial.rename f), MvPolynomial.rename f ∘ q, fun i j => ?_,
    fun i j hji => by simp [hN i j hji], funext fun i => ?_, by simp [hP₀], by simp [hP₁]⟩
  · obtain ⟨k | c, hs⟩ := hM i j
    · exact ⟨Sum.inl (f k), by simpa using congrArg (MvPolynomial.rename f) hs⟩
    · exact ⟨Sum.inr c, by simpa using congrArg (MvPolynomial.rename f) hs⟩
  · by_cases hi0 : i = 0 <;>
      simpa [hi0, Matrix.vecMul, dotProduct] using congrArg (MvPolynomial.rename f) (congrFun hq i)

private def pair2 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

private def abp2Equiv (n s : ℕ) :
    Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2) ≃ Fin ((n + 4 * s + 6) + 3) :=
  ((Equiv.refl (Fin (n + 3))).sumCongr
    ((finProdFinEquiv.sumCongr (Equiv.refl (Fin 2))).trans finSumFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

private theorem abp2Equiv_inl_val (n s : ℕ) (i : Fin (n + 3)) :
    (abp2Equiv n s (.inl i) : ℕ) = i := by
  simp [abp2Equiv]

private theorem abp2Equiv_mid_val (n s : ℕ) (t : Fin 4) (b : Fin (s + 1)) :
    (abp2Equiv n s (.inr (.inl (t, b))) : ℕ) = n + 3 + ((b : ℕ) + (s + 1) * (t : ℕ)) := by
  simp [abp2Equiv, finProdFinEquiv]

private theorem abp2Equiv_out_val (n s : ℕ) (c : Fin 2) :
    (abp2Equiv n s (.inr (.inr c)) : ℕ) = n + 3 + (4 * (s + 1) + c) := by
  simp [abp2Equiv]

private noncomputable def abp2Raw {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    (N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K))
    (Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)) :
    Matrix (Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2))
      (Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2)) (MvPolynomial σ K) :=
  Matrix.of fun x y =>
    match x, y with
    | .inl i, .inl j => N i j
    | .inl i, .inr (.inl (t, b)) =>
      let a := (pair2.symm t).1
      if i = (if a = 0 then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩) then
        Nt t 0 b.succ
      else 0
    | .inl _, .inr (.inr _) => 0
    | .inr (.inl _), .inl _ => 0
    | .inr (.inl (t₁, b₁)), .inr (.inl (t₂, b₂)) =>
      if t₁ = t₂ then Nt t₁ b₁.succ b₂.succ else 0
    | .inr (.inl (t, b)), .inr (.inr c) =>
      if b = Fin.last s ∧ (pair2.symm t).2 = c then 1 else 0
    | .inr (.inr _), _ => 0

private theorem single_zero_equiv_apply {α R : Type*} [DecidableEq α] [Zero R] [One R] {m : ℕ}
    (e : α ≃ Fin (m + 1)) {a₀ : α} (he0 : e a₀ = 0) (y : α) :
    (Pi.single 0 (1 : R) : Fin (m + 1) → R) (e y) = if y = a₀ then 1 else 0 := by
  by_cases hy : y = a₀
  · simp [hy, he0]
  · simp [hy, show e y ≠ 0 from fun h => hy (e.injective (h.trans he0.symm))]

private theorem vecMul_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β] [CommSemiring R]
    (e : α ≃ β) (r₀ : α → R) (M : Matrix α α R) (y : α) :
    Matrix.vecMul (r₀ ∘ e.symm) (M.submatrix e.symm e.symm) (e y) = Matrix.vecMul r₀ M y := by
  rw [Matrix.vecMul, dotProduct, Matrix.vecMul, dotProduct, ← Equiv.sum_comp e]
  simp

private theorem abp2Raw_isSubstMatrix {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)}
    {Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)}
    (hM : IsSubstMatrix N) (hMt : ∀ t, IsSubstMatrix (Nt t)) :
    IsSubstMatrix ((abp2Raw N Nt).submatrix (abp2Equiv n s).symm (abp2Equiv n s).symm) := by
  intro i j
  obtain ⟨x, rfl⟩ := (abp2Equiv n s).surjective i
  obtain ⟨y, rfl⟩ := (abp2Equiv n s).surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases x with i' | ⟨⟨t₁, b₁⟩ | c₁⟩ <;> rcases y with j' | ⟨⟨t₂, b₂⟩ | c₂⟩ <;>
    dsimp only [abp2Raw, Matrix.of_apply] <;>
    (try split_ifs) <;>
    first | exact hM _ _ | exact hMt _ _ _ | exact .one | exact .zero

private theorem abp2Raw_strictlyUpper {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)}
    {Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)}
    (hN : ∀ i j, j ≤ i → N i j = 0) (hNt : ∀ t i j, j ≤ i → Nt t i j = 0)
    (i j : Fin ((n + 4 * s + 6) + 3)) (hji : j ≤ i) :
    ((abp2Raw N Nt).submatrix (abp2Equiv n s).symm (abp2Equiv n s).symm) i j = 0 := by
  obtain ⟨x, rfl⟩ := (abp2Equiv n s).surjective i
  obtain ⟨y, rfl⟩ := (abp2Equiv n s).surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hval : (abp2Equiv n s y : ℕ) ≤ (abp2Equiv n s x : ℕ) := hji
  rcases x with i' | ⟨⟨t₁, b₁⟩ | c₁⟩ <;> rcases y with j' | ⟨⟨t₂, b₂⟩ | c₂⟩ <;>
    simp only [abp2Equiv_inl_val, abp2Equiv_mid_val, abp2Equiv_out_val] at hval <;>
    try first | rfl | omega
  · exact hN i' j' hval
  · dsimp only [abp2Raw, Matrix.of_apply]
    split_ifs with ht
    · subst ht
      exact hNt t₁ b₁.succ b₂.succ (Fin.succ_le_succ_iff.mpr (Fin.le_def.mpr (by omega)))
    · rfl
  · have ht₁ := t₁.isLt
    have hb₁ := b₁.isLt
    nlinarith

private theorem abp2Raw_vecMul_inr_inl {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {P₀ P₁ : MvPolynomial σ K}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)}
    {q : Fin (n + 3) → MvPolynomial σ K}
    {Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)}
    {qt : Fin 4 → Fin (s + 2) → MvPolynomial σ K}
    (hP₀ : q ⟨n + 1, by omega⟩ = P₀) (hP₁ : q ⟨n + 2, by omega⟩ = P₁)
    (hNt : ∀ t i j, j ≤ i → Nt t i j = 0)
    (hqt : ∀ t, qt t = Pi.single 0 1 + Matrix.vecMul (qt t) (Nt t))
    (r₀ : Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2) → MvPolynomial σ K)
    (hr_inl : ∀ i, r₀ (.inl i) = q i)
    (hr_mid : ∀ t b, r₀ (.inr (.inl (t, b))) =
      (if (pair2.symm t).1 = 0 then P₀ else P₁) * qt t b.succ)
    (t : Fin 4) (b : Fin (s + 1)) :
    Matrix.vecMul r₀ (abp2Raw N Nt) (.inr (.inl (t, b))) = r₀ (.inr (.inl (t, b))) := by
  let a := (pair2.symm t).1
  let ua : Fin (n + 3) := if a = 0 then ⟨n + 1, by omega⟩ else ⟨n + 2, by omega⟩
  have hua : q ua = if a = 0 then P₀ else P₁ := by
    dsimp only [ua]
    by_cases ha : a = 0 <;> simp [ha, hP₀, hP₁]
  have hqt0 : qt t 0 = 1 := by
    simpa [Matrix.vecMul, dotProduct, fun i => hNt t i 0 (Fin.zero_le i)] using congrFun (hqt t) 0
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin (n + 3), r₀ (.inl i) * abp2Raw N Nt (.inl i) (.inr (.inl (t, b)))) =
      (if a = 0 then P₀ else P₁) * (qt t 0 * Nt t 0 b.succ) := by
    rw [Finset.sum_eq_single ua (fun _ _ hi => by simp [abp2Raw, a, ua, hi]) (by simp)]
    simp [hr_inl, abp2Raw, a, ua, hua, hqt0]
  have h2 : (∑ x : Fin 4 × Fin (s + 1),
      r₀ (.inr (.inl x)) * abp2Raw N Nt (.inr (.inl x)) (.inr (.inl (t, b)))) =
      (if a = 0 then P₀ else P₁) * ∑ b' : Fin (s + 1), qt t b'.succ * Nt t b'.succ b.succ := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t
      (fun _ _ ht' => Finset.sum_eq_zero fun _ _ => by simp [abp2Raw, ht']) (by simp),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => by simp [hr_mid, abp2Raw, a, mul_assoc]
  have h3 : (∑ c' : Fin 2, r₀ (.inr (.inr c')) *
      abp2Raw N Nt (.inr (.inr c')) (.inr (.inl (t, b)))) = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp [abp2Raw]
  rw [h1, h2, h3, add_zero, ← mul_add,
    ← Fin.sum_univ_succ (fun i => qt t i * Nt t i b.succ), ← dotProduct, ← Matrix.vecMul]
  have hqtb := congrFun (hqt t) b.succ
  rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero b), zero_add] at hqtb
  rw [← hqtb, hr_mid]

private theorem abp2Raw_vecMul_inr_inr {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {P₀ P₁ : MvPolynomial σ K} {M : Fin 2 × Fin 2 → MvPolynomial σ K}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)}
    {Nt : Fin 4 → Matrix (Fin (s + 2)) (Fin (s + 2)) (MvPolynomial σ K)}
    {qt : Fin 4 → Fin (s + 2) → MvPolynomial σ K}
    (hout : ∀ t, qt t (Fin.last (s + 1)) = M (pair2.symm t))
    (r₀ : Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2) → MvPolynomial σ K)
    (hr_mid : ∀ t b, r₀ (.inr (.inl (t, b))) =
      (if (pair2.symm t).1 = 0 then P₀ else P₁) * qt t b.succ)
    (c : Fin 2) :
    Matrix.vecMul r₀ (abp2Raw N Nt) (.inr (.inr c)) = P₀ * M (0, c) + P₁ * M (1, c) := by
  have h1 : (∑ i : Fin (n + 3), r₀ (.inl i) * abp2Raw N Nt (.inl i) (.inr (.inr c))) = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp [abp2Raw]
  have h3 : (∑ c' : Fin 2, r₀ (.inr (.inr c')) *
      abp2Raw N Nt (.inr (.inr c')) (.inr (.inr c))) = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp [abp2Raw]
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, h1, h3, zero_add,
    add_zero, Fintype.sum_prod_type, ← Equiv.sum_comp pair2, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  have hcol (a : Fin 2) :
      (∑ c' : Fin 2, ∑ b : Fin (s + 1),
          r₀ (.inr (.inl (pair2 (a, c'), b))) *
            abp2Raw N Nt (.inr (.inl (pair2 (a, c'), b))) (.inr (.inr c))) =
        (if a = 0 then P₀ else P₁) * M (a, c) := by
    rw [Finset.sum_eq_single c
        (fun c' _ hc' => Finset.sum_eq_zero fun _ _ => by simp [abp2Raw, hc']) (by simp),
      Finset.sum_eq_single (Fin.last s) (fun b _ hb => by simp [abp2Raw, hb]) (by simp)]
    simp [hr_mid, abp2Raw, hout]
  simp [hcol 0, hcol 1]

private theorem abp2_step {K : Type*} [CommRing K] {σ : Type*} {n s : ℕ}
    {P₀ P₁ : MvPolynomial σ K} (hprev : IsSubstABP2 n P₀ P₁)
    (M : Fin 2 × Fin 2 → MvPolynomial σ K)
    (hG : ∀ ac : Fin 2 × Fin 2, IsSubstABP s (M ac)) :
    IsSubstABP2 (n + 4 * s + 6)
      (P₀ * M (0, 0) + P₁ * M (1, 0))
      (P₀ * M (0, 1) + P₁ * M (1, 1)) := by
  obtain ⟨N, q, hM, hN, hq, hP₀, hP₁⟩ := hprev
  choose Nt qt hMt hNt hqt hout using fun t : Fin 4 => isSubstABP_iff.mp (hG (pair2.symm t))
  let e := abp2Equiv n s
  let r₀ : Fin (n + 3) ⊕ ((Fin 4 × Fin (s + 1)) ⊕ Fin 2) → MvPolynomial σ K
    | .inl i => q i
    | .inr (.inl (t, b)) => (if (pair2.symm t).1 = 0 then P₀ else P₁) * qt t b.succ
    | .inr (.inr c) => P₀ * M (0, c) + P₁ * M (1, c)
  have hout_idx (c : Fin 2) :
      e (.inr (.inr c)) = ⟨(n + 4 * s + 6) + 1 + c, by omega⟩ :=
    Fin.ext <| by
      simp only [e, abp2Equiv_out_val]
      omega
  refine ⟨(abp2Raw N Nt).submatrix e.symm e.symm, r₀ ∘ e.symm,
    abp2Raw_isSubstMatrix hM hMt, abp2Raw_strictlyUpper hN hNt, funext fun j => ?_,
    by simpa [r₀] using congrArg (r₀ ∘ e.symm) (hout_idx 0).symm,
    by simpa [r₀] using congrArg (r₀ ∘ e.symm) (hout_idx 1).symm⟩
  obtain ⟨y, rfl⟩ := e.surjective j
  simp only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rw [single_zero_equiv_apply e (Fin.ext (abp2Equiv_inl_val n s 0)) y,
    vecMul_submatrix_equiv e r₀ (abp2Raw N Nt) y]
  rcases y with j' | ⟨⟨t, b⟩ | c⟩
  · have hvec : Matrix.vecMul r₀ (abp2Raw N Nt) (.inl j') = Matrix.vecMul q N j' := by
      simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, abp2Raw, r₀]
    rw [hvec]
    by_cases hj0 : j' = 0 <;> simpa [r₀, hj0] using congrFun hq j'
  · rw [ite_eq_right (by simp), zero_add,
      abp2Raw_vecMul_inr_inl hP₀ hP₁ hNt hqt r₀ (fun _ => rfl) (fun _ _ => rfl) t b]
  · rw [ite_eq_right (by simp), zero_add, abp2Raw_vecMul_inr_inr hout r₀ (fun _ _ => rfl) c]

private def abp2FinishEquiv (n : ℕ) : Fin (n + 3) ⊕ Fin 1 ≃ Fin ((n + 2) + 2) :=
  finSumFinEquiv.trans (finCongr (by omega))

private theorem abp2FinishEquiv_inl_val (n : ℕ) (i : Fin (n + 3)) :
    (abp2FinishEquiv n (.inl i) : ℕ) = i := by
  simp [abp2FinishEquiv]

private theorem abp2FinishEquiv_inr_val (n : ℕ) (i : Fin 1) :
    (abp2FinishEquiv n (.inr i) : ℕ) = n + 3 := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp [abp2FinishEquiv]

private noncomputable def abp2FinishRaw {K : Type*} [CommRing K] {σ : Type*} {n : ℕ}
    (N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)) (z : σ) :
    Matrix (Fin (n + 3) ⊕ Fin 1) (Fin (n + 3) ⊕ Fin 1) (MvPolynomial σ K) :=
  Matrix.of fun x y => match x, y with
    | .inl i, .inl j => N i j
    | .inl i, .inr _ =>
      if i = ⟨n + 1, by omega⟩ then 1 else if i = ⟨n + 2, by omega⟩ then X z else 0
    | .inr _, _ => 0

private theorem abp2Finish_strictlyUpper {K : Type*} [CommRing K] {σ : Type*} {n : ℕ}
    {N : Matrix (Fin (n + 3)) (Fin (n + 3)) (MvPolynomial σ K)} (z : σ)
    (hN : ∀ i j, j ≤ i → N i j = 0)
    (i j : Fin ((n + 2) + 2)) (hji : j ≤ i) :
    ((abp2FinishRaw N z).submatrix (abp2FinishEquiv n).symm (abp2FinishEquiv n).symm) i j = 0 := by
  obtain ⟨x, rfl⟩ := (abp2FinishEquiv n).surjective i
  obtain ⟨y, rfl⟩ := (abp2FinishEquiv n).surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hval : (abp2FinishEquiv n y : ℕ) ≤ (abp2FinishEquiv n x : ℕ) := hji
  rcases x with i' | _ <;> rcases y with j' | _ <;>
    simp only [abp2FinishEquiv_inl_val, abp2FinishEquiv_inr_val] at hval <;>
    try first | rfl | omega
  exact hN i' j' hval

private theorem abp2_finish {K : Type*} [CommRing K] {σ : Type*} {n : ℕ}
    {P₀ P₁ : MvPolynomial σ K} (h : IsSubstABP2 n P₀ P₁) (z : σ) :
    IsSubstABP (n + 2) (P₀ + X z * P₁) := by
  obtain ⟨N, q, hM, hN, hq, hP₀, hP₁⟩ := h
  let e := abp2FinishEquiv n
  let Rmat := abp2FinishRaw N z
  let r₀ : Fin (n + 3) ⊕ Fin 1 → MvPolynomial σ K
    | .inl i => q i
    | .inr _ => P₀ + X z * P₁
  refine isSubstABP_iff.mpr ⟨Rmat.submatrix e.symm e.symm, r₀ ∘ e.symm, fun i j => ?_,
    abp2Finish_strictlyUpper z hN, funext fun j => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases x with i' | _ <;> rcases y with j' | _ <;>
      dsimp only [Rmat, abp2FinishRaw, Matrix.of_apply] <;>
      (try split_ifs) <;>
      first | exact hM _ _ | exact .one | exact .X z | exact .zero
  · obtain ⟨y, rfl⟩ := e.surjective j
    simp only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply]
    rw [single_zero_equiv_apply e (Fin.ext (abp2FinishEquiv_inl_val n 0)) y,
      vecMul_submatrix_equiv e r₀ Rmat y, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
    rcases y with j' | y'
    · have hvec : ∑ i : Fin (n + 3), r₀ (.inl i) * Rmat (.inl i) (.inl j') +
          ∑ x : Fin 1, r₀ (.inr x) * Rmat (.inr x) (.inl j') = Matrix.vecMul q N j' := by
        simp [Matrix.vecMul, dotProduct, Rmat, abp2FinishRaw, r₀]
      rw [hvec]
      by_cases hj0 : j' = 0 <;> simpa [r₀, hj0] using congrFun hq j'
    · have hterm (i : Fin (n + 3)) :
          r₀ (.inl i) * Rmat (.inl i) (.inr y') =
            (if i = ⟨n + 1, by omega⟩ then q i else 0) +
              if i = ⟨n + 2, by omega⟩ then X z * q i else 0 := by
        simp only [r₀, Rmat, abp2FinishRaw, Matrix.of_apply]
        split_ifs with h1 h2 <;>
          first | exact absurd (h1.symm.trans h2) (by simp [Fin.ext_iff]) | ring
      have h2 : ∑ x : Fin 1, r₀ (.inr x) * Rmat (.inr x) (.inr y') = 0 := by
        simp [Rmat, abp2FinishRaw]
      rw [ite_eq_right (by simp), zero_add, h2, add_zero]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hP₀, hP₁, r₀]
  · simpa [r₀] using congrArg (r₀ ∘ e.symm)
      (show Fin.last ((n + 2) + 1) = e (.inr 0) from (Fin.ext (abp2FinishEquiv_inr_val n 0)).symm)

private theorem exists_isSubstABP2_dualStateAux (K : Type*) [Field K] [Fintype K]
    {m : ℕ} : ∀ k ≤ m,
    IsSubstABP2 (k * (16 * (Fintype.card K) ^ 2 + 14))
      (dualStateAux K m k).1 (dualStateAux K m k).2
  | 0, _ => by
    rw [dualStateAux_zero, zero_mul]
    exact abp2_init (K := K) (σ := Fin m)
  | k + 1, hk => by
    have hk_lt : k < m := by omega
    obtain ⟨b, c, α₀, α₁, hstep_eq⟩ := exists_dualStateAux_step K
    let s := 4 * (Fintype.card K) ^ 2 + 2
    let idx : Fin m := ⟨k, hk_lt⟩
    let a₀ := lagrangeInterpVar K α₀ idx
    let a₁ := lagrangeInterpVar K α₁ idx
    let M : Fin 2 × Fin 2 → MvPolynomial (Fin m) K
      | (0, 0) => a₀
      | (1, 0) => C (-c) * a₁
      | (0, 1) => a₁
      | (1, 1) => a₀ + C (-b) * a₁
    have hG : ∀ ac : Fin 2 × Fin 2, IsSubstABP s (M ac) := fun ⟨a, d⟩ => by
      fin_cases a <;> fin_cases d
      · exact isSubstABP_mono (by omega) (isSubstABP_lagrangeInterpVar α₀ idx)
      · exact isSubstABP_mono (by omega) (isSubstABP_lagrangeInterpVar α₁ idx)
      · exact isSubstABP_mono (by omega)
          ((IsSubstABP.of_isSubstEntry (IsSubstEntry.C (-c))).mul
            (isSubstABP_lagrangeInterpVar α₁ idx))
      · exact isSubstABP_mono (by omega)
          ((isSubstABP_lagrangeInterpVar α₀ idx).add
            ((IsSubstABP.of_isSubstEntry (IsSubstEntry.C (-b))).mul
              (isSubstABP_lagrangeInterpVar α₁ idx)))
    have hstep := abp2_step (exists_isSubstABP2_dualStateAux K k (by omega)) M hG
    have hsz : k * (16 * (Fintype.card K) ^ 2 + 14) + 4 * s + 6 =
        (k + 1) * (16 * (Fintype.card K) ^ 2 + 14) := by
      dsimp only [s]
      ring
    have h1 : (dualStateAux K m k).1 * M (0, 0) + (dualStateAux K m k).2 * M (1, 0) =
        (dualStateAux K m (k + 1)).1 := by
      simp only [hstep_eq hk_lt, M, a₀, a₁, idx, map_neg]
      ring
    have h2 : (dualStateAux K m k).1 * M (0, 1) + (dualStateAux K m k).2 * M (1, 1) =
        (dualStateAux K m (k + 1)).2 := by
      simp only [hstep_eq hk_lt, M, a₀, a₁, idx, map_neg]
      ring
    rwa [hsz, h1, h2] at hstep

/-- `dualSymmPoly K m` is computed by a uniform size-`(m * (16 * q^2 + 14) + 2)`
specialization branching program (`IsSubstABP`). -/
theorem exists_isSubstABP_dualSymmPoly (K : Type*) [Field K] [Fintype K] (m : ℕ) :
    IsSubstABP (m * (16 * (Fintype.card K) ^ 2 + 14) + 2) (dualSymmPoly K m) := by
  rw [dualSymmPoly_eq]
  have h2 := (exists_isSubstABP2_dualStateAux K m le_rfl).rename
    (Fin.castSucc : Fin m → Fin (m + 1))
  exact abp2_finish h2 (Fin.last m)

/-- `dualSymmPoly K m` is a projection of `(genericMatrix K N).det` whenever
`m * (16 * (Fintype.card K)^2 + 14) + 3 ≤ N`. -/
theorem isProjection_dualSymmPoly_det (K : Type*) [Field K] [Fintype K] {m N : ℕ}
    (hN : m * (16 * (Fintype.card K) ^ 2 + 14) + 3 ≤ N) :
    IsProjection (dualSymmPoly K m) (genericMatrix K N).det :=
  isProjection_det_mono hN (exists_isSubstABP_dualSymmPoly K m).isProjection_det

/-- `dualSymmPoly K m` is a projection of `(genericMatrix K N).permanent` whenever
`m * (16 * (Fintype.card K)^2 + 14) + 3 ≤ N`. -/
theorem isProjection_dualSymmPoly_permanent (K : Type*) [Field K] [Fintype K] {m N : ℕ}
    (hN : m * (16 * (Fintype.card K) ^ 2 + 14) + 3 ≤ N) :
    IsProjection (dualSymmPoly K m) (genericMatrix K N).permanent :=
  isProjection_permanent_mono hN (exists_isSubstABP_dualSymmPoly K m).isProjection_permanent

end WidthTwoABP

/-! ### Projection pullback and determinant / permanent depth-3 lower bounds -/

section DetAndPermanentLowerBounds

/-- Pull back a `DepthThreeCircuit` along a projection substitution `ρ : τ → σ ⊕ K` without
increasing `topFanIn`. -/
noncomputable def DepthThreeCircuit.compProjection {K : Type*} [CommRing K]
    {σ τ : Type*} [Fintype τ] (ρ : τ → σ ⊕ K) (D : DepthThreeCircuit K τ) :
    DepthThreeCircuit K σ :=
  letI := Classical.decEq σ
  D.compAffine
    (fun i j => Sum.elim (fun k => if k = j then (1 : K) else 0) (fun _ => 0) (ρ i))
    (fun i => Sum.elim (fun _ => 0) id (ρ i))

/-- Pulling back along a projection preserves `topFanIn`. -/
@[simp] theorem DepthThreeCircuit.topFanIn_compProjection {K : Type*} [CommRing K] {σ τ : Type*}
    [Fintype τ] (ρ : τ → σ ⊕ K) (D : DepthThreeCircuit K τ) :
    (D.compProjection ρ).topFanIn = D.topFanIn :=
  D.topFanIn_compAffine _ _

/-- Functional evaluation of `D.compProjection ρ` equals evaluation of `projection ρ Q` whenever
`D` functionally agrees with `Q`. -/
theorem DepthThreeCircuit.eval_compProjection {K : Type*} [CommRing K] {σ τ : Type*}
    [Fintype σ] [Fintype τ] (ρ : τ → σ ⊕ K) (D : DepthThreeCircuit K τ)
    {Q : MvPolynomial τ K} (hD : ∀ y : τ → K, eval y D.polynomial = eval y Q)
    (x : σ → K) :
    eval x (D.compProjection ρ).polynomial = eval x (projection ρ Q) := by
  let _ := Classical.decEq σ
  rw [compProjection, polynomial_compAffine, aeval_def, eval_eval₂, projection, aeval_def,
    eval_eval₂, show RingHom.comp (eval x) (algebraMap K (MvPolynomial σ K)) = RingHom.id K from
      RingHom.ext fun _ => by simp]
  have harg : (fun i : τ => eval x ((∑ j : σ,
      C (Sum.elim (fun k => if k = j then (1 : K) else 0) (fun _ => 0) (ρ i)) * X j) +
      C (Sum.elim (fun _ => 0) id (ρ i)))) = fun i : τ => eval x (Sum.elim X C (ρ i)) :=
    funext fun i => by rcases ρ i with k | a <;> simp [Finset.sum_ite_eq]
  rw [harg]
  exact hD _

private theorem lower_bound_of_isProjection_dualSymmPoly
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    {Q : MvPolynomial (Fin (N * N)) K}
    (hproj : ∀ m : ℕ, m * (16 * (Fintype.card K) ^ 2 + 14) + 3 ≤ N →
      IsProjection (dualSymmPoly K m) Q)
    (D : DepthThreeCircuit K (Fin (N * N)))
    (hD_eval : ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x Q) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * D.topFanIn := by
  let q := Fintype.card K
  let m := (N - 3) / (16 * q ^ 2 + 14)
  have hm_mul : m * (16 * q ^ 2 + 14) + 3 ≤ N :=
    Nat.add_le_of_le_sub (by omega) (Nat.div_mul_le_self (N - 3) (16 * q ^ 2 + 14))
  have hm_ge : 10000 * q ^ 2 ≤ m := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have hmul : 10000 * q ^ 2 * (16 * q ^ 2 + 14) = 160000 * q ^ 4 + 140000 * q ^ 2 := by ring
    dsimp only [q] at hmul hN ⊢
    omega
  obtain ⟨ρ, hρ⟩ := hproj m hm_mul
  have hlb := (D.compProjection ρ).lower_bound_dualSymmPoly K hm_ge fun x => by
    rw [D.eval_compProjection ρ hD_eval, hρ]
  have hdiv_eq : m / (10000 * q ^ 2) = (N - 3) / (160000 * q ^ 4 + 140000 * q ^ 2) := by
    rw [Nat.div_div_eq_div_mul]
    congr 1
    ring
  rw [D.topFanIn_compProjection ρ, hdiv_eq] at hlb
  exact hlb

/-- **Grigoriev–Karpinski / Grigoriev–Razborov determinant lower bound (`DepthThreeCircuit`)**:
any unrestricted depth-3 circuit over a finite field `K` (`q = Fintype.card K`) functionally
computing `(detFamily K).poly N` requires exponential top fan-in `2 ^ Ω_q(N)`. -/
theorem DepthThreeCircuit.lower_bound_det
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    (D : DepthThreeCircuit K (Fin (N * N)))
    (hD_eval : ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x ((detFamily K).poly N)) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * D.topFanIn :=
  lower_bound_of_isProjection_dualSymmPoly hN
    (fun _ hm => isProjection_dualSymmPoly_det K hm) D hD_eval

/-- **Grigoriev–Karpinski / Grigoriev–Razborov determinant lower bound (`SPCircuit`)**:
any `SPCircuit` of `productDepth ≤ 1` over a finite field `K` functionally computing
`(detFamily K).poly N` requires
`4 ^ ((N - 3) / (160000 * q^4 + 140000 * q^2)) ≤ 4 * (C.size + 1)`. -/
theorem SPCircuit.lower_bound_det_productDepth_le_one
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    (C : SPCircuit K (N * N)) (hC : C.productDepth ≤ 1)
    (hC_eval : ∀ x : Fin (N * N) → K, eval x C.polynomial = eval x ((detFamily K).poly N)) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * (C.size + 1) := by
  obtain ⟨D, hD_size, hD_poly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hC
  exact (D.lower_bound_det hN fun x => hD_poly ▸ hC_eval x).trans (Nat.mul_le_mul_left 4 hD_size)

/-- **Grigoriev–Karpinski / Grigoriev–Razborov permanent lower bound (`DepthThreeCircuit`)**:
any unrestricted depth-3 circuit over any finite field `K` (including characteristic `2`)
functionally computing `(permFamily K).poly N` requires exponential top fan-in `2 ^ Ω_q(N)`. -/
theorem DepthThreeCircuit.lower_bound_permanent
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    (D : DepthThreeCircuit K (Fin (N * N)))
    (hD_eval : ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x ((permFamily K).poly N)) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * D.topFanIn :=
  lower_bound_of_isProjection_dualSymmPoly hN
    (fun _ hm => isProjection_dualSymmPoly_permanent K hm) D hD_eval

/-- **Grigoriev–Karpinski / Grigoriev–Razborov permanent lower bound (`SPCircuit`)**:
any `SPCircuit` of `productDepth ≤ 1` over any finite field `K` functionally computing
`(permFamily K).poly N` requires exponential gate count `4 ^ Ω_q(N) ≤ 4 * (C.size + 1)`. -/
theorem SPCircuit.lower_bound_permanent_productDepth_le_one
    {K : Type*} [Field K] [Fintype K] {N : ℕ}
    (hN : 160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2 + 3 ≤ N)
    (C : SPCircuit K (N * N)) (hC : C.productDepth ≤ 1)
    (hC_eval : ∀ x : Fin (N * N) → K, eval x C.polynomial = eval x ((permFamily K).poly N)) :
    4 ^ ((N - 3) / (160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2)) ≤
      4 * (C.size + 1) := by
  obtain ⟨D, hD_size, hD_poly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hC
  exact (D.lower_bound_permanent hN fun x => hD_poly ▸ hC_eval x).trans
    (Nat.mul_le_mul_left 4 hD_size)

private theorem not_polynomiallyBounded_of_exp_lb {c : ℕ} (hc : 0 < c) {sz : ℕ → ℕ}
    (hlb : ∀ N, c + 3 ≤ N → 4 ^ ((N - 3) / c) ≤ 4 * sz N) :
    ¬ Cslib.PolynomiallyBounded sz := by
  intro hpoly
  have hg : Cslib.PolynomiallyBounded fun k => 4 * sz (c * k + 3) :=
    ((by fun_prop : Cslib.PolynomiallyBounded fun _ : ℕ => 4)).mul
      (hpoly.comp (by fun_prop : Cslib.PolynomiallyBounded fun k => c * k + 3))
  obtain ⟨k, hk_lt, hk_ge⟩ :=
    ((Cslib.PolynomiallyBounded.eventually_lt_two_pow hg).and
      (Filter.eventually_ge_atTop 1)).exists
  have hbound := hlb (c * k + 3) (by nlinarith)
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left k hc] at hbound
  have hpow : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
  omega

private theorem eventually_exp_lt_of_exp_lb {c : ℕ} (hc : 0 < c) {sz : ℕ → ℕ}
    (hlb : ∀ N, c + 3 ≤ N → 4 ^ ((N - 3) / c) ≤ 4 * (sz N + 1)) :
    ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp ((1 / (2 * (c : ℝ))) * (N : ℝ)) < (sz N : ℝ) := by
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    have hbd := Real.exp_bound' (x := 1) zero_le_one le_rfl (n := 2) zero_lt_two
    norm_num [Finset.sum_range_succ, Nat.factorial] at hbd
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith)
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hgap : (0 : ℝ) < Real.log 4 / (c : ℝ) - 1 / (2 * (c : ℝ)) := by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hc_pos]
    nlinarith
  obtain ⟨M, hM⟩ := exists_nat_gt
    ((((c : ℝ) + 3) * (Real.log 4 / (c : ℝ)) + Real.log 8) /
      (Real.log 4 / (c : ℝ) - 1 / (2 * (c : ℝ))))
  refine Filter.eventually_atTop.mpr ⟨max (c + 3) M, fun N hN => ?_⟩
  have hNc : c + 3 ≤ N := le_trans (le_max_left _ _) hN
  have hN_real : ((c : ℝ) + 3) * (Real.log 4 / (c : ℝ)) + Real.log 8 <
      (Real.log 4 / (c : ℝ) - 1 / (2 * (c : ℝ))) * (N : ℝ) :=
    ((div_lt_iff₀ hgap).mp (lt_of_lt_of_le hM (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))))
      |>.trans_eq (mul_comm _ _)
  have hdiv_real : ((N : ℝ) - (c : ℝ) - 3) / (c : ℝ) < (((N - 3) / c : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hc_pos]
    have hdiv_nat : N < ((N - 3) / c + 1) * c + 3 := by
      have := Nat.sub_add_cancel (by omega : 3 ≤ N)
      have := Nat.div_add_mod (N - 3) c
      have := Nat.mod_lt (N - 3) hc
      nlinarith
    cast_linarith [hdiv_nat]
  have hlin : (1 / (2 * (c : ℝ))) * (N : ℝ) + Real.log 8 <
      (((N - 3) / c : ℕ) : ℝ) * Real.log 4 := by
    have := mul_lt_mul_of_pos_right hdiv_real (by linarith : (0 : ℝ) < Real.log 4)
    have : ((N : ℝ) - (c : ℝ) - 3) / (c : ℝ) * Real.log 4 =
        (Real.log 4 / (c : ℝ)) * (N : ℝ) - ((c : ℝ) + 3) * (Real.log 4 / (c : ℝ)) := by ring
    linarith
  have hexp_lt : 8 * Real.exp ((1 / (2 * (c : ℝ))) * (N : ℝ)) < (4 : ℝ) ^ ((N - 3) / c) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 8), ← Real.exp_add, add_comm,
      ← Real.rpow_natCast 4 ((N - 3) / c), Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_lt_exp.mpr (by linarith)
  have he1 : (1 : ℝ) ≤ Real.exp ((1 / (2 * (c : ℝ))) * (N : ℝ)) := Real.one_le_exp (by positivity)
  cast_linarith [hlb N hNc]

private abbrev depthThreeGKConst (K : Type*) [Fintype K] : ℕ :=
  160000 * (Fintype.card K) ^ 4 + 140000 * (Fintype.card K) ^ 2

private abbrev HasDepthThreeExpLB (K : Type*) [Field K]
    (P : ∀ N, MvPolynomial (Fin (N * N)) K) : Prop :=
  ∀ [Fintype K] {N : ℕ}, depthThreeGKConst K + 3 ≤ N →
    ∀ D : DepthThreeCircuit K (Fin (N * N)), (∀ x, eval x D.polynomial = eval x (P N)) →
      4 ^ ((N - 3) / depthThreeGKConst K) ≤ 4 * D.topFanIn

private theorem depthThreeGKConst_pos (K : Type*) [Field K] [Fintype K] :
    0 < depthThreeGKConst K := by
  have := Fintype.one_lt_card (α := K)
  positivity

private theorem not_polynomiallyBounded_of_depthThree_lb (K : Type*) [Field K] [Finite K]
    {P : ∀ N, MvPolynomial (Fin (N * N)) K} (hlb : HasDepthThreeExpLB K P) :
    (¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ D : DepthThreeCircuit K (Fin (N * N)),
        D.topFanIn ≤ B N ∧ ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x (P N)) ∧
    (¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ C : SPCircuit K (N * N),
        C.productDepth ≤ 1 ∧ C.size ≤ B N ∧
          ∀ x : Fin (N * N) → K, eval x C.polynomial = eval x (P N)) := by
  let _ := Fintype.ofFinite K
  have hD : ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ D : DepthThreeCircuit K (Fin (N * N)),
        D.topFanIn ≤ B N ∧ ∀ x : Fin (N * N) → K, eval x D.polynomial = eval x (P N) := by
    rintro ⟨B, hB, hD⟩
    refine not_polynomiallyBounded_of_exp_lb (depthThreeGKConst_pos K) (sz := B) (fun N hN => ?_) hB
    obtain ⟨D, hDB, hDeval⟩ := hD N
    exact (hlb hN D hDeval).trans (Nat.mul_le_mul_left 4 hDB)
  refine ⟨hD, fun ⟨B, hB, hC⟩ => hD ⟨fun N => B N + 1, hB.add (by fun_prop), fun N => ?_⟩⟩
  obtain ⟨C, hpd, hCB, hCeval⟩ := hC N
  obtain ⟨D, hDsize, hDpoly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hpd
  exact ⟨D, hDsize.trans (Nat.add_le_add_right hCB 1), fun x => hDpoly ▸ hCeval x⟩

private theorem eventually_exp_lt_of_depthThree_lb (K : Type*) [Field K] [Finite K]
    {P : ∀ N, MvPolynomial (Fin (N * N)) K} (hlb : HasDepthThreeExpLB K P) :
    (∃ α : ℝ, 0 < α ∧ ∀ (D : ∀ N, DepthThreeCircuit K (Fin (N * N))),
      (∀ N x, eval x (D N).polynomial = eval x (P N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((D N).topFanIn : ℝ)) ∧
    (∃ α : ℝ, 0 < α ∧ ∀ (C : ∀ N, SPCircuit K (N * N)),
      (∀ N, (C N).productDepth ≤ 1) →
      (∀ N x, eval x (C N).polynomial = eval x (P N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((C N).size : ℝ)) := by
  let _ := Fintype.ofFinite K
  have hc := depthThreeGKConst_pos K
  refine ⟨⟨1 / (2 * (depthThreeGKConst K : ℝ)), by positivity, fun D hDeval =>
      eventually_exp_lt_of_exp_lb hc (sz := fun N => (D N).topFanIn) fun N hN =>
        (hlb hN (D N) (hDeval N)).trans (by omega)⟩,
    ⟨1 / (2 * (depthThreeGKConst K : ℝ)), by positivity, fun C hpd hCeval =>
      eventually_exp_lt_of_exp_lb hc (sz := fun N => (C N).size) fun N hN => by
        obtain ⟨D, hDsize, hDpoly⟩ := (C N).exists_depthThreeCircuit_of_productDepth_le_one (hpd N)
        exact (hlb hN D fun x => hDpoly ▸ hCeval N x).trans (Nat.mul_le_mul_left 4 hDsize)⟩⟩

/-- No polynomially bounded family of unrestricted depth-3 circuits functionally computes
`detFamily K` over a finite field `K`. -/
theorem DepthThreeCircuit.not_polynomiallyBounded_det (K : Type*) [Field K] [Finite K] :
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ D : DepthThreeCircuit K (Fin (N * N)),
        D.topFanIn ≤ B N ∧ ∀ x : Fin (N * N) → K,
          eval x D.polynomial = eval x ((detFamily K).poly N) :=
  (not_polynomiallyBounded_of_depthThree_lb K fun hN D => D.lower_bound_det hN).1

/-- No polynomially bounded family of `productDepth ≤ 1` `SPCircuit`s functionally computes
`detFamily K` over a finite field `K`. Note that `detFamily K ∈ VP K` (`detFamily_mem_VP`). -/
theorem SPCircuit.not_polynomiallyBounded_det_productDepth_le_one (K : Type*) [Field K]
    [Finite K] :
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ C : SPCircuit K (N * N),
        C.productDepth ≤ 1 ∧ C.size ≤ B N ∧ ∀ x : Fin (N * N) → K,
          eval x C.polynomial = eval x ((detFamily K).poly N) :=
  (not_polynomiallyBounded_of_depthThree_lb K fun hN D => D.lower_bound_det hN).2

/-- No polynomially bounded family of unrestricted depth-3 circuits functionally computes
`permFamily K` over a finite field `K`. -/
theorem DepthThreeCircuit.not_polynomiallyBounded_permanent (K : Type*) [Field K] [Finite K] :
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ D : DepthThreeCircuit K (Fin (N * N)),
        D.topFanIn ≤ B N ∧ ∀ x : Fin (N * N) → K,
          eval x D.polynomial = eval x ((permFamily K).poly N) :=
  (not_polynomiallyBounded_of_depthThree_lb K fun hN D => D.lower_bound_permanent hN).1

/-- No polynomially bounded family of `productDepth ≤ 1` `SPCircuit`s functionally computes
`permFamily K` over a finite field `K`. -/
theorem SPCircuit.not_polynomiallyBounded_permanent_productDepth_le_one
    (K : Type*) [Field K] [Finite K] :
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ C : SPCircuit K (N * N),
        C.productDepth ≤ 1 ∧ C.size ≤ B N ∧ ∀ x : Fin (N * N) → K,
          eval x C.polynomial = eval x ((permFamily K).poly N) :=
  (not_polynomiallyBounded_of_depthThree_lb K fun hN D => D.lower_bound_permanent hN).2

/-- Asymptotic exponential lower bound for `detFamily K` against any sequence of unrestricted
depth-3 circuits over a finite field `K`. -/
theorem DepthThreeCircuit.eventually_exp_lt_topFanIn_det (K : Type*) [Field K] [Finite K] :
    ∃ α : ℝ, 0 < α ∧ ∀ (D : ∀ N, DepthThreeCircuit K (Fin (N * N))),
      (∀ N x, eval x (D N).polynomial = eval x ((detFamily K).poly N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((D N).topFanIn : ℝ) :=
  (eventually_exp_lt_of_depthThree_lb K fun hN D => D.lower_bound_det hN).1

/-- Asymptotic exponential lower bound for `detFamily K` against any sequence of `productDepth ≤ 1`
`SPCircuit`s over a finite field `K`. -/
theorem SPCircuit.eventually_exp_lt_size_det_productDepth_le_one (K : Type*) [Field K]
    [Finite K] :
    ∃ α : ℝ, 0 < α ∧ ∀ (C : ∀ N, SPCircuit K (N * N)),
      (∀ N, (C N).productDepth ≤ 1) →
      (∀ N x, eval x (C N).polynomial = eval x ((detFamily K).poly N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((C N).size : ℝ) :=
  (eventually_exp_lt_of_depthThree_lb K fun hN D => D.lower_bound_det hN).2

/-- Asymptotic exponential lower bound for `permFamily K` against any sequence of unrestricted
depth-3 circuits over a finite field `K`. -/
theorem DepthThreeCircuit.eventually_exp_lt_topFanIn_permanent (K : Type*) [Field K] [Finite K] :
    ∃ α : ℝ, 0 < α ∧ ∀ (D : ∀ N, DepthThreeCircuit K (Fin (N * N))),
      (∀ N x, eval x (D N).polynomial = eval x ((permFamily K).poly N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((D N).topFanIn : ℝ) :=
  (eventually_exp_lt_of_depthThree_lb K fun hN D => D.lower_bound_permanent hN).1

/-- Asymptotic exponential lower bound for `permFamily K` against any sequence of `productDepth ≤ 1`
`SPCircuit`s over a finite field `K`. -/
theorem SPCircuit.eventually_exp_lt_size_permanent_productDepth_le_one
    (K : Type*) [Field K] [Finite K] :
    ∃ α : ℝ, 0 < α ∧ ∀ (C : ∀ N, SPCircuit K (N * N)),
      (∀ N, (C N).productDepth ≤ 1) →
      (∀ N x, eval x (C N).polynomial = eval x ((permFamily K).poly N)) →
      ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((C N).size : ℝ) :=
  (eventually_exp_lt_of_depthThree_lb K fun hN D => D.lower_bound_permanent hN).2

end DetAndPermanentLowerBounds

end Cslib.Circuits.Arithmetic
