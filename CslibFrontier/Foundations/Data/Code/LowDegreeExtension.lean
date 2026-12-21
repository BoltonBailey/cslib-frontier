/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner, Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialDegree
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Foundations.FieldTheory.Finite.UnitSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Low-degree extensions

Let `h : H ↪ F` embed a finite set `H` of size `|H|` in a field `F`. Every function
`f : (Fin m → H) → F` on the grid `H ^ m` is the restriction of a polynomial of low degree: the
*low-degree extension*
`lowDegreeExtension h f x = ∑ u, f u * ∏ i, L (u i) (x i)`, where `L a` is the Lagrange basis
polynomial of the node `h a` among the nodes `h H`
[Babai, Fortnow, Levin, Szegedy][BabaiFortnowLevinSzegedy1991],
[Arora and Barak, Chapter 19][AroraBarak09]. It agrees with `f` on the grid
(`Cslib.Code.lowDegreeExtension_apply_embed`) and is a codeword of the Reed–Muller code of degree
`m * (|H| - 1)` (`Cslib.Code.lowDegreeExtension_mem_reedMuller`). It is also the evaluation of a
polynomial of degree at most `|H| - 1` in each variable
(`Cslib.Code.exists_degreeOf_le_eval_eq_lowDegreeExtension`), which is
[Goldreich, Exercise 7.12][Goldreich2007DraftR4]. Conversely, for nonempty `H`, a polynomial of
degree at most `|H| - 1` in each variable is the low-degree extension of its values on the grid
(`Cslib.Code.eval_eq_lowDegreeExtension`): it is determined by them. For `H = {0, 1}` it is the
multilinear extension, which is not stated here.

Low-degree extensions encode truth tables into Reed–Muller codewords: the truth table of a
function on `n = m * b` bits, read as a function on `(BitString b) ^ m`, extends to a polynomial
in `m` variables of total degree at most `m * (2 ^ b - 1)` over a field with at least `2 ^ b`
elements. Informally, evaluating the extension at a point costs `|H| ^ m` terms, linear in the
size of the truth table, which is what makes encodings of functions computable in exponential time;
no running time is formalized in this module.

Interpolation on a nonempty alphabet preserves constant tables at every field point.

Summing a low-degree function along a punctured affine line removes its mask. This combines the
existing Reed–Muller polynomial witness with the finite-field unit-sum identity. For a function
on `n` coordinates over an alphabet `H`, the sufficient bound is strictly
`n * (|H| - 1) < |F| - 1`.

Take distinct nodes `u₀^0, u₀^1, …, u₀^D` of a field `F` and an integral polynomial `P` in `N`
variables of degree at most `D` in each variable. At a grid point, the value
`P(u₀^{a_1}, …, u₀^{a_N})` is the univariate integral polynomial `P(t^{a_1}, …, t^{a_N})`, a
substitution of powers of one variable as in `MvPolynomial.coeff_aeval_X_pow`, evaluated at `u₀`.
Interpolating on the grid (`Cslib.Code.eval_eq_lowDegreeExtension`), every value `P(ξ)` is a linear
combination of the integers `[t^k] P(t^{a_1}, …, t^{a_N})`, with coefficients
`(∏_j L_{a_j}(ξ_j)) u₀^k` that factor over the variables and the exponent
(`Cslib.Code.eval_map_eq_lowDegreeExtension_powers`).

This is the identity behind "one binary tensor for all Vandermonde matrices" in the proof of
Theorem 11.2 of [OpenAI2026HamiltonianPermanent]: by it, every specialization of the symbolic
minors is a rowwise restriction of one integer tensor. The tensor, its binary encoding and the
rest of Theorem 11.2 are not formalized here.

## Main definitions

* `Cslib.Code.lowDegreeExtension`: the low-degree extension.

## Main results

* `Cslib.Code.lowDegreeExtension_apply_embed`: it extends `f`.
* `Cslib.Code.lowDegreeExtension_mem_reedMuller`: it is a Reed–Muller codeword.
* `Cslib.Code.exists_degreeOf_le_eval_eq_lowDegreeExtension`: it has individual degree at most
  `|H| - 1` (Goldreich, Exercise 7.12).
* `Cslib.Code.eval_eq_lowDegreeExtension`: a polynomial of individual degree at most `|H| - 1` is
  the low-degree extension of its values on the grid.
* `Cslib.Code.lowDegreeExtension_const`: the extension of a constant table is constant.
* `Cslib.Code.sum_units_mul_add_of_mem_reedMuller`: unmask a Reed–Muller codeword.
* `Cslib.Code.sum_units_lowDegreeExtension_mul_add`: unmask an extension at a grid point.
* `Cslib.Code.eval_map_eq_lowDegreeExtension_powers`: interpolation at the power nodes, through
  the coefficients of the power substitutions.

## References

* [L. Babai, L. Fortnow, L. Levin, M. Szegedy, *Checking computations in polylogarithmic time*]
  [BabaiFortnowLevinSzegedy1991]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 19
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, draft `r4.pdf` (March
  2007)][Goldreich2007DraftR4], Exercise 7.12 (printed p. 307)
* [R. Williams, *Simulating Time With Square-Root Space*][Williams2025], Appendix A,
  equations (5)–(6). The signed identity here works in arbitrary finite characteristic;
  in characteristic two its minus sign disappears.
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 11.2][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.Code

open Finset
open Cslib.ForMathlib.MvPolynomial (degreeOf_toMvPolynomial_le)

variable {F : Type*} [Field F] {H : Type*} [Fintype H] [DecidableEq H] {m : ℕ}

/-- The **low-degree extension** of `f : (Fin m → H) → F` along the embedding `h : H ↪ F`. -/
noncomputable def lowDegreeExtension (h : H ↪ F) (f : (Fin m → H) → F) : (Fin m → F) → F :=
  fun x => ∑ u : Fin m → H, f u * ∏ i, (Lagrange.basis univ h (u i)).eval (x i)

/-- **The low-degree extension extends `f`**: it agrees with `f` on the grid. -/
theorem lowDegreeExtension_apply_embed (h : H ↪ F) (f : (Fin m → H) → F) (u : Fin m → H) :
    lowDegreeExtension h f (fun i => h (u i)) = f u := by
  rw [lowDegreeExtension, Finset.sum_eq_single u]
  · rw [prod_eq_one fun i _ => Lagrange.eval_basis_self h.injective.injOn (mem_univ _),
      mul_one]
  · intro u' _ hu'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu'
    rw [prod_eq_zero (mem_univ i) (Lagrange.eval_basis_of_ne hi (mem_univ _)), mul_zero]
  · exact fun h' => absurd (mem_univ u) h'

/-- **Low-degree extension with individual degree**
[Goldreich, Exercise 7.12][Goldreich2007DraftR4]: for `H ⊆ F` (here embedded by `h`) and every
`f : H ^ m → F`, there is an `m`-variate polynomial of degree at most `|H| - 1` in each variable
that agrees with `f` on `H ^ m`. The polynomial evaluates to `lowDegreeExtension h f` everywhere.
The guideline's `f̂ x = ∑ a, f a * ∏ i, ∏ b ≠ a i, (x i - b) / (a i - b)` is this extension, since
`∏ b ≠ a i, (x i - b) / (a i - b)` is the Lagrange basis polynomial of `a i`. The source's `F` is
the finite field of the Theorem 7.12 construction; here `F` is any field. -/
theorem exists_degreeOf_le_eval_eq_lowDegreeExtension (h : H ↪ F) (f : (Fin m → H) → F) :
    ∃ P : MvPolynomial (Fin m) F, (∀ i, P.degreeOf i ≤ Fintype.card H - 1) ∧
      (∀ x, MvPolynomial.eval x P = lowDegreeExtension h f x) ∧
      ∀ u, MvPolynomial.eval (fun i => h (u i)) P = f u := by
  classical
  let L : H → Polynomial F := fun a => Lagrange.basis univ h a
  have hL : ∀ a, (L a).natDegree = Fintype.card H - 1 := fun a => by
    rw [Lagrange.natDegree_basis h.injective.injOn (mem_univ a), card_univ]
  let P : MvPolynomial (Fin m) F := ∑ u : Fin m → H,
    MvPolynomial.C (f u) * ∏ i, (L (u i)).toMvPolynomial i
  have heval : ∀ x, MvPolynomial.eval x P = lowDegreeExtension h f x := fun x => by
    simp only [P, lowDegreeExtension, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
      MvPolynomial.eval_toMvPolynomial, L]
  refine ⟨P, fun j => ?_, heval, fun u => by rw [heval, lowDegreeExtension_apply_embed]⟩
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans <| Finset.sup_le fun u _ => ?_
  refine (MvPolynomial.degreeOf_C_mul_le _ j _).trans <|
    (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
  calc ∑ i, ((L (u i)).toMvPolynomial i).degreeOf j
      ≤ ∑ i, if j = i then Fintype.card H - 1 else 0 :=
        sum_le_sum fun i _ => (degreeOf_toMvPolynomial_le _ i j).trans <| by rw [hL]
    _ = Fintype.card H - 1 := by simp

/-- **Interpolation on the grid**: for nonempty `H`, a polynomial of degree at most `|H| - 1` in
each variable is the low-degree extension of its values on the grid `H ^ m`,
`P(x) = ∑ u, P(h ∘ u) * ∏ i, L (u i) (x i)`. Its difference with the polynomial of
`exists_degreeOf_le_eval_eq_lowDegreeExtension` vanishes on the grid, so it is zero by the
combinatorial Nullstellensatz (`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`). -/
theorem eval_eq_lowDegreeExtension [Nonempty H] (h : H ↪ F) {P : MvPolynomial (Fin m) F}
    (hP : ∀ i, P.degreeOf i ≤ Fintype.card H - 1) (x : Fin m → F) :
    MvPolynomial.eval x P =
      lowDegreeExtension h (fun u => MvPolynomial.eval (fun i => h (u i)) P) x := by
  classical
  obtain ⟨Q, hQ, hQx, hQu⟩ :=
    exists_degreeOf_le_eval_eq_lowDegreeExtension h fun u => MvPolynomial.eval (fun i => h (u i)) P
  have hPQ : P - Q = 0 := by
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => univ.map h)
      (fun i => ?_) fun y hy => ?_
    · rw [card_map, card_univ]
      have := Fintype.card_pos (α := H)
      exact (MvPolynomial.degreeOf_sub_le i P Q).trans_lt (max_lt (by grind) (by grind))
    · choose u hu using fun i => mem_map.1 (hy i)
      obtain rfl : (fun i => h (u i)) = y := funext fun i => (hu i).2
      rw [map_sub, hQu]
      exact sub_self _
  rw [← hQx, sub_eq_zero.1 hPQ]

/-- **The low-degree extension is a Reed–Muller codeword** of degree `m * (|H| - 1)`: its
polynomial has degree at most `|H| - 1` in each of the `m` variables. -/
theorem lowDegreeExtension_mem_reedMuller (h : H ↪ F) (f : (Fin m → H) → F) :
    lowDegreeExtension h f ∈ reedMuller F m (m * (Fintype.card H - 1)) := by
  obtain ⟨P, hdeg, heval, -⟩ := exists_degreeOf_le_eval_eq_lowDegreeExtension h f
  exact mem_reedMuller.2 ⟨P,
    (MvPolynomial.totalDegree_le_card_mul_of_degreeOf_le hdeg).trans_eq (by rw [Fintype.card_fin]),
    funext heval⟩

end Cslib.Code

end

public section

namespace Cslib.Code

open Finset

/-- A constant table has the same constant extension at arbitrary field points.
The nonempty alphabet ensures that the Lagrange basis sums to one. -/
theorem lowDegreeExtension_const {F H : Type*} [Field F] [Fintype H] [DecidableEq H]
    [Nonempty H] {m : ℕ} (h : H ↪ F) (c : F) (x : Fin m → F) :
    lowDegreeExtension h (fun _ => c) x = c := by
  classical
  have hs (i : Fin m) : ∑ a : H, (Lagrange.basis univ h a).eval (x i) = 1 := by
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_one] using
      congrArg (Polynomial.eval (x i))
        (Lagrange.sum_basis h.injective.injOn univ_nonempty)
  rw [lowDegreeExtension, ← mul_sum,
    ← Fintype.prod_sum (κ := fun _ : Fin m => H)
      (fun i a => (Lagrange.basis univ h a).eval (x i))]
  simp only [hs, prod_const_one, mul_one]

end Cslib.Code

namespace Cslib.Code

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n D : ℕ}

/-- A Reed–Muller codeword below the strict unit-sum degree threshold loses its mask when
summed over the units. -/
theorem sum_units_mul_add_of_mem_reedMuller {f : (Fin n → F) → F}
    (hf : f ∈ reedMuller F n D) (hD : D < Fintype.card F - 1) (τ x : Fin n → F) :
    ∑ u : Fˣ, f (fun i => (u : F) * τ i + x i) = -f x := by
  obtain ⟨P, hP, rfl⟩ := mem_reedMuller.mp hf
  exact Cslib.ForMathlib.FiniteField.sum_units_eval_mul_add (hP.trans_lt hD) τ x

/-- Summing the masked extension at a grid point gives minus the original table entry.
The strict bound is on the total degree, not just on the alphabet size. -/
theorem sum_units_lowDegreeExtension_mul_add {H : Type*} [Fintype H] [DecidableEq H]
    (h : H ↪ F) (f : (Fin n → H) → F)
    (hD : n * (Fintype.card H - 1) < Fintype.card F - 1)
    (τ : Fin n → F) (a : Fin n → H) :
    ∑ u : Fˣ, lowDegreeExtension h f (fun i => (u : F) * τ i + h (a i)) = -f a := by
  rw [sum_units_mul_add_of_mem_reedMuller
    (lowDegreeExtension_mem_reedMuller h f) hD, lowDegreeExtension_apply_embed]

end Cslib.Code

namespace Cslib.Code

open Finset Polynomial

variable {F : Type*} [Field F] {D N S : ℕ}

/-- **Interpolation at power nodes** [OpenAI2026HamiltonianPermanent, proof of Theorem 11.2]: if
`u₀^0, …, u₀^D` are distinct and the integral polynomial `P` has degree at most `D` in each
variable, then `P(ξ)` is the low-degree extension, along the nodes `u₀^a`, of the grid values
`∑_{k ≤ S} [t^k] P(t^{a_1}, …, t^{a_N}) u₀^k`, whenever all the substituted polynomials have
degree at most `S`. Unfolded,
`P(ξ) = ∑_a (∑_{k ≤ S} [t^k] P(t^{a_1}, …, t^{a_N}) u₀^k) ∏_j L_{a_j}(ξ_j)`. -/
theorem eval_map_eq_lowDegreeExtension_powers (u₀ : F)
    (hu : Function.Injective fun a : Fin (D + 1) => u₀ ^ (a : ℕ))
    {P : MvPolynomial (Fin N) ℤ} (hP : ∀ j, P.degreeOf j ≤ D)
    (hS : ∀ a : Fin N → Fin (D + 1),
      (MvPolynomial.aeval (fun j => (X : ℤ[X]) ^ (a j : ℕ)) P).natDegree ≤ S)
    (ξ : Fin N → F) :
    MvPolynomial.eval ξ (MvPolynomial.map (Int.castRingHom F) P) =
      lowDegreeExtension ⟨fun a : Fin (D + 1) => u₀ ^ (a : ℕ), hu⟩
        (fun a => ∑ k ∈ range (S + 1),
          ((MvPolynomial.aeval (fun j => (X : ℤ[X]) ^ (a j : ℕ)) P).coeff k : F) * u₀ ^ k) ξ := by
  have hdeg (j : Fin N) : (MvPolynomial.map (Int.castRingHom F) P).degreeOf j ≤
      Fintype.card (Fin (D + 1)) - 1 := by
    rw [Fintype.card_fin, Nat.add_sub_cancel]
    exact MvPolynomial.degreeOf_le_iff.2 fun μ hμ =>
      MvPolynomial.degreeOf_le_iff.1 (hP j) μ (MvPolynomial.support_map_subset _ _ hμ)
  rw [eval_eq_lowDegreeExtension _ hdeg ξ]
  refine congrFun (congrArg (lowDegreeExtension _) (funext fun a => ?_)) ξ
  have h : (eval₂RingHom (Int.castRingHom F) u₀).comp
      (MvPolynomial.aeval fun j => (X : ℤ[X]) ^ (a j : ℕ)).toRingHom =
      (MvPolynomial.eval fun j => u₀ ^ (a j : ℕ)).comp (MvPolynomial.map (Int.castRingHom F)) :=
    MvPolynomial.ringHom_ext (fun c => by simp) (fun j => by simp)
  exact (RingHom.congr_fun h P).symm.trans
    (eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hS a)) u₀)

end Cslib.Code
