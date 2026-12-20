/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Analysis.InteriorEhlichZeller
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.GroupTheory.Perm.Fixing
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Quantum query lower bound for the Collision problem

This module proves the sharp `Ω(n^{1/3})` quantum query lower bound for the Collision problem with
range size `n` [Aaronson2002Collision], [AaronsonShi2004], [Kutin2005]: any `T`-query quantum
value-query algorithm (`Cslib.Quantum.runValue`) that distinguishes `2`-to-`1` functions
`f : Fin n → Fin n` from `1`-to-`1` functions `f : Fin n → Fin n` with bounded error `(1/3, 2/3)`
satisfies `n ≤ 76800 * T ^ 3` (`Cslib.Quantum.collision_query_lower_bound`), across every even
`n` and every per-symbol oracle unitary family `step`.

## Proof architecture

1. **Value-query indicator polynomiality**: generalizing [BealsBuhrmanCleveMoscaDeWolf2001] to
   `Cslib.Quantum.runValue`, the acceptance probability `measureProb (runValue step U ψ₀ f T) S`
   expands as a finite real linear combination of `(2 T)`-fold point-evaluation indicator products.
2. **Permutation-orbit symmetrization and unified bivariate polynomiality**: for `r₂ ∈ {1, 2}` and
   a canonical two-block function `twoBlockFun n m r₁ r₂` having `m / r₁` fibers of size `r₁` and
   `(n - m) / r₂` fibers of size `r₂`, averaging over `(π, σ) ∈ S_n × S_n` yields an exact
   bivariate polynomial `Q^{(r₂)} ∈ MvPolynomial (Fin 2) ℝ` of total degree at most `d` evaluating
   to the orbit average at every valid `(m, r₁)`.
3. **Midpoint bridge and linear-density interior bound**: at the even midpoint split
   `m₁ = 2 ⌊n / 4⌋`, `m₂ = n - m₁`, the two canonical functions `twoBlockFun n m₁ 2 1` and
   `twoBlockFun n m₂ 1 2` lie in the same `S_n × S_n`-orbit, so
   `Q^{(1)}(m₁, 2) = Q^{(2)}(m₂, 1) =: α`. Whichever side of `(a + b) / 2` contains `α` gives a
   jump of at least `1 / 6` between `r = 1` and `r = 2` at an interior point
   `m* ∈ [7n/16, 9n/16]`. Applying `Polynomial.abs_eval_le_two_mul_of_forall_nat_interior` along
   the `m`-slices bounds `Q(m*, r) ∈ [-1/2, 3/2]` for all integers `1 ≤ r ≤ ⌊n / (640 d)⌋`, and
   the Nisan–Szegedy discrete Markov lemma (`Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative`)
   yields `n ≤ 9600 d³` (`n ≤ 76800 T³` for `d = 2 T`).
4. **Statistical Difference (`SZK`) witness**: `collision_tv_dist_oneToOne` and
   `collision_tv_dist_twoToOne` compute the exact total variation distance between `(f(U), f(U'))`
   and `(U, U')` as `0` on `1`-to-`1` functions versus `3 / 4 ≥ 2 / 3` on `2`-to-`1` functions,
   witnessing the `PromiseSZK` reduction of [Aaronson2002Collision] and [SahaiVadhan2003].

## Main definitions

* `Cslib.Quantum.IsTwoToOne`: functions `Fin n → Fin n` whose every fiber has size `0` or `2`.
* `Cslib.Quantum.IsIndPolyMap`: functions `(Fin K → Fin N) → ℝ` representable as real linear
  combinations of `d`-fold point-evaluation indicator products.

## Main results

* `Cslib.Quantum.isTwoToOne_card_image`: twice the image size of a `2`-to-`1` function equals `n`.
* `Cslib.Quantum.IsTwoToOne.card_injective_comp`: exact birthday-paradox count of embeddings
  `e : Fin k ↪ Fin N` making `g ∘ e` injective.
* `Cslib.Quantum.IsIndPolyMap.{const,smul,add,sum,expect,comp}`: closure of `IsIndPolyMap d` under
  constants, linear combinations, uniform finite expectations, and arbitrary pre- and
  post-composition.
* `Cslib.Quantum.collision_isIndPoly_lower_bound`: `n ≤ 9600 * d ^ 3` for any `[0, 1]`-bounded
  degree-`d` indicator-product polynomial separating `1`-to-`1` from `2`-to-`1` functions with
  gap at least `1 / 3` [AaronsonShi2004], [Kutin2005].
* `Cslib.Quantum.collision_query_lower_bound`: `n ≤ 76800 * T ^ 3` for bounded-error `Collision`
  [Aaronson2002Collision], [AaronsonShi2004], [Kutin2005].
* `Cslib.Quantum.collision_query_lower_bound_measureOut`: `measureOut` readout form.
* `Cslib.Quantum.collision_tv_dist_oneToOne`, `Cslib.Quantum.collision_tv_dist_twoToOne`: exact
  `k = 2` statistical distance (`dist` on `PMF (Fin n × Fin n)`, `0` vs. `3 / 4`) matching
  `StatisticalDifference (2 / 3) (1 / 3)` [Aaronson2002Collision], [SahaiVadhan2003].

## Scope

This module proves the black-box quantum value-query lower bound (`n ≤ 76800 * T ^ 3`) for
distinguishing `2`-to-`1` from `1`-to-`1` functions `Fin n → Fin n` and the exact `k = 2` total
variation separation (`0` vs. `3 / 4`) witnessing the `StatisticalDifference (2 / 3) (1 / 3)`
promise reduction. It does not formalize the full relativized Turing-machine diagonalization
yielding a recursive oracle `A` with `SZK^A ⊄ BQP^A`.

## References

* [S. Aaronson, *Quantum Lower Bound for the Collision Problem*][Aaronson2002Collision].
* [S. Aaronson, Y. Shi, *Quantum Lower Bounds for the Collision and the Element Distinctness
  Problems*][AaronsonShi2004].
* [S. Kutin, *Quantum Lower Bound for the Collision Problem with Small Range*][Kutin2005].
* [R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum Lower Bounds by
  Polynomials*][BealsBuhrmanCleveMoscaDeWolf2001].
* [N. Nisan, M. Szegedy, *On the Degree of Boolean Functions as Real
  Polynomials*][NisanSzegedy1994].
* [A. Sahai, S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*][SahaiVadhan2003].
-/

public section

namespace Cslib.Quantum

open Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### `1`-to-`1` (`Function.Injective`) and `2`-to-`1` functions on `Fin n` -/

/-- A function `f : Fin n → Fin n` is `2`-to-`1` when every range element has preimage size either
`0` or `2`. -/
@[expose] def IsTwoToOne {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ y : Fin n,
    (Finset.univ.filter fun x : Fin n => f x = y).card = 0 ∨
    (Finset.univ.filter fun x : Fin n => f x = y).card = 2

private theorem injective_iff_card_fiber_eq_one {n : ℕ} (f : Fin n → Fin n) :
    Function.Injective f ↔
      ∀ y : Fin n, (Finset.univ.filter fun x : Fin n => f x = y).card = 1 := by
  constructor
  · intro hf y
    have hsurj : Function.Surjective f := Finite.injective_iff_surjective.1 hf
    obtain ⟨x₀, rfl⟩ := hsurj y
    have hfilt : (Finset.univ.filter fun x : Fin n => f x = f x₀) = {x₀} := by
      ext x
      simp [hf.eq_iff]
    rw [hfilt, card_singleton]
  · intro hcard x₁ x₂ heq
    have hmem₁ : x₁ ∈ Finset.univ.filter fun x : Fin n => f x = f x₁ := by simp
    have hmem₂ : x₂ ∈ Finset.univ.filter fun x : Fin n => f x = f x₁ := by simp [heq]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hcard (f x₁))
    rw [ha, mem_singleton] at hmem₁ hmem₂
    exact hmem₁.trans hmem₂.symm

private theorem isTwoToOne_card_fiber {n : ℕ} {f : Fin n → Fin n} (hf : IsTwoToOne f)
    (x : Fin n) : (Finset.univ.filter fun x' : Fin n => f x' = f x).card = 2 := by
  rcases hf (f x) with h0 | h2
  · have : 0 < (Finset.univ.filter fun x' : Fin n => f x' = f x).card := card_pos.2 ⟨x, by simp⟩
    omega
  · exact h2

/-- For any `2`-to-`1` function `f : Fin n → Fin n`, twice the image size equals `n`. -/
theorem isTwoToOne_card_image {n : ℕ} {f : Fin n → Fin n} (hf : IsTwoToOne f) :
    2 * (Finset.univ.image f).card = n := by
  have hsum :
      ∑ y ∈ Finset.univ.image f, (Finset.univ.filter fun x : Fin n => f x = y).card = n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := Finset.univ.image f) (f := f) (fun x _ => mem_image_of_mem f (mem_univ x))
    simpa using h1.symm
  have hconst : ∀ y ∈ Finset.univ.image f,
      (Finset.univ.filter fun x : Fin n => f x = y).card = 2 := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact isTwoToOne_card_fiber hf x
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum

private theorem isTwoToOne_comp_perm {n : ℕ} {f : Fin n → Fin n} (hf : IsTwoToOne f)
    (π σ : Equiv.Perm (Fin n)) : IsTwoToOne (σ ∘ f ∘ π) := by
  intro y
  have hbij : (Finset.univ.filter fun x : Fin n => (σ ∘ f ∘ π) x = y).card =
      (Finset.univ.filter fun x : Fin n => f x = σ.symm y).card := by
    refine Finset.card_bij (fun x _ => π x)
      (fun x hx => mem_filter.2 ⟨mem_univ _, by
        have h := (mem_filter.1 hx).2
        simp only [Function.comp] at h
        exact σ.injective (by simpa using h)⟩)
      (fun _ _ _ _ h => π.injective h)
      (fun z hz => ⟨π.symm z, mem_filter.2 ⟨mem_univ _, by
        have h := (mem_filter.1 hz).2
        simp [Function.comp, h]⟩, by simp⟩)
  rw [hbij]
  exact hf (σ.symm y)

/-- For a `2`-to-`1` map `g : Fin N → Fin N` and an embedding `e₀ : Fin k ↪ Fin N` with `g ∘ e₀`
injective, the preimage of `g (range e₀)` has cardinality `2 * k`. -/
private theorem card_preimage_image_twoToOne {N k : ℕ} {g : Fin N → Fin N}
    (hg : IsTwoToOne g) {e₀ : Fin k ↪ Fin N} (he₀ : Function.Injective (g ∘ e₀)) :
    (Finset.univ.filter fun x : Fin N => g x ∈ Finset.univ.image (g ∘ e₀)).card = 2 * k := by
  classical
  let forbImg : Finset (Fin N) := Finset.univ.image (g ∘ e₀)
  let forbDom : Finset (Fin N) := Finset.univ.filter fun x : Fin N => g x ∈ forbImg
  rw [Finset.card_eq_sum_card_fiberwise (s := forbDom) (t := forbImg) (f := g)
    (fun _ hx => (mem_filter.1 hx).2)]
  have h2 : ∀ y ∈ forbImg, (forbDom.filter fun x => g x = y).card = 2 := fun y hy => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    have hfilt : forbDom.filter (fun x => g x = g (e₀ i)) =
        Finset.univ.filter (fun x => g x = g (e₀ i)) :=
      Finset.ext fun x => by
        simp only [forbDom, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact fun hgx => hgx ▸ mem_image_of_mem (g ∘ e₀) (mem_univ i)
    dsimp only [Function.comp_apply]
    rw [hfilt]
    exact isTwoToOne_card_fiber hg (e₀ i)
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul,
    Finset.card_image_of_injective _ he₀, Finset.card_fin, mul_comm]

/-- Exact birthday-paradox embedding count for a `2`-to-`1` function `g : Fin N → Fin N`: the
number of embeddings `e : Fin k ↪ Fin N` for which `g ∘ e` is injective equals
`∏ j ∈ range k, (N - 2 * j)` (both sides vanish when `2 * k > N`). -/
theorem IsTwoToOne.card_injective_comp {N k : ℕ} {g : Fin N → Fin N}
    (hg : IsTwoToOne g) :
    (Finset.univ.filter fun e : Fin k ↪ Fin N => Function.Injective (g ∘ e)).card =
      ∏ j ∈ range k, (N - 2 * j) := by
  classical
  induction k with
  | zero =>
    have h1 : (Finset.univ.filter fun e : Fin 0 ↪ Fin N => Function.Injective (g ∘ e)) = univ :=
      Finset.ext fun _ => by simp [Function.Injective]
    rw [h1, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_zero, prod_range_zero]
  | succ k ih =>
    rw [prod_range_succ, ← ih]
    let S₁ : Finset (Fin (k + 1) ↪ Fin N) := univ.filter fun e => Function.Injective (g ∘ e)
    let S₀ : Finset (Fin k ↪ Fin N) := univ.filter fun e => Function.Injective (g ∘ e)
    let proj (e : Fin (k + 1) ↪ Fin N) : Fin k ↪ Fin N :=
      ⟨fun i => e i.castSucc, fun _ _ h => Fin.castSucc_injective k (e.injective h)⟩
    have hmaps : ∀ e ∈ S₁, proj e ∈ S₀ := fun e he =>
      mem_filter.2 ⟨mem_univ _, fun _ _ h => Fin.castSucc_injective k ((mem_filter.1 he).2 h)⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) hmaps]
    have hfiber : ∀ e₀ ∈ S₀, (S₁.filter fun e => proj e = e₀).card = N - 2 * k := fun e₀ he₀ => by
      have he₀_inj : Function.Injective (g ∘ e₀) := (mem_filter.1 he₀).2
      let forbDom : Finset (Fin N) := univ.filter fun x => g x ∈ univ.image (g ∘ e₀)
      have hgood_card : (univ.filter fun x : Fin N => x ∉ forbDom).card = N - 2 * k := by
        have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (· ∈ forbDom)
        have hdom : (univ.filter fun x : Fin N => x ∈ forbDom) = forbDom :=
          Finset.ext fun _ => by simp
        rw [hdom, card_preimage_image_twoToOne hg he₀_inj, card_univ, Fintype.card_fin] at hpart
        omega
      rw [← hgood_card]
      refine Finset.card_bij (fun e _ => e (Fin.last k))
        (fun e he => mem_filter.2 ⟨mem_univ _, fun hmem => by
          obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 hmem).2
          have heq_proj : e i.castSucc = e₀ i := congrArg (fun f => f i) (mem_filter.1 he).2
          exact Fin.castSucc_ne_last i
            ((mem_filter.1 (mem_filter.1 he).1).2
              (by simp only [Function.comp_apply, heq_proj]; exact hi))⟩)
        (fun e₁ he₁ e₂ he₂ hlast => Function.Embedding.ext fun i => Fin.lastCases hlast (fun j =>
          (congrArg (fun f => f j) (mem_filter.1 he₁).2).trans
            (congrArg (fun f => f j) (mem_filter.1 he₂).2).symm) i)
        (fun x hx => by
          have hgx_not : g x ∉ univ.image (g ∘ e₀) := fun h =>
            (mem_filter.1 hx).2 (mem_filter.2 ⟨mem_univ _, h⟩)
          let eFun : Fin (k + 1) → Fin N := Fin.snoc e₀ x
          have hge_inj : Function.Injective (g ∘ eFun) := fun a b => by
            refine Fin.lastCases ?_ (fun a' => ?_) a <;>
              refine Fin.lastCases ?_ (fun b' => ?_) b <;>
              intro hab <;>
              simp only [Function.comp_apply, eFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
            · rfl
            · exact absurd (hab ▸ mem_image_of_mem (g ∘ e₀) (mem_univ b')) hgx_not
            · exact absurd (hab.symm ▸ mem_image_of_mem (g ∘ e₀) (mem_univ a')) hgx_not
            · exact congrArg Fin.castSucc (he₀_inj hab)
          exact ⟨⟨eFun, fun _ _ h => hge_inj (congrArg g h)⟩,
            mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hge_inj⟩,
              Function.Embedding.ext fun j => by
                change eFun j.castSucc = e₀ j; simp [eFun]⟩,
            by change eFun (Fin.last k) = x; simp [eFun]⟩)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-! ### Value-query indicator polynomiality -/

/-- A function `P : (Fin K → Fin N) → ℝ` has indicator-product degree at most `d` if it is a real
linear combination of `d`-fold point-evaluation indicator products. -/
@[expose] def IsIndPolyMap {K N : ℕ} (d : ℕ) (P : (Fin K → Fin N) → ℝ) : Prop :=
  ∃ c : ((Fin d → Fin K) × (Fin d → Fin N)) → ℝ,
    ∀ f : Fin K → Fin N,
      P f = ∑ u, c u * ∏ j : Fin d, if f (u.1 j) = u.2 j then (1 : ℝ) else 0

/-- Any constant function on `Fin K → Fin N` (`0 < K`) is a degree-`d` indicator-product
polynomial. -/
theorem IsIndPolyMap.const {K N d : ℕ} (hK : 0 < K) (a : ℝ) :
    IsIndPolyMap d (fun _ : Fin K → Fin N => a) := by
  classical
  let xs₀ : Fin d → Fin K := fun _ => ⟨0, hK⟩
  refine ⟨fun u => if u.1 = xs₀ then a else 0, fun f => ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_eq_single xs₀]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (j : Fin d) (y : Fin N) =>
        if f (xs₀ j) = y then (1 : ℝ) else 0),
      Finset.prod_eq_one fun j _ => by simp, mul_one]
  · intro _ _ hx; simp [hx]
  · intro h; exact (h (mem_univ _)).elim

/-- Scalar multiplication preserves `IsIndPolyMap d`. -/
theorem IsIndPolyMap.smul {K N d : ℕ} {P : (Fin K → Fin N) → ℝ} (a : ℝ)
    (hP : IsIndPolyMap d P) : IsIndPolyMap d (fun f => a * P f) := by
  obtain ⟨c, hc⟩ := hP
  refine ⟨fun u => a * c u, fun f => ?_⟩
  simp only [hc f, Finset.mul_sum, mul_assoc]

/-- Pointwise addition preserves `IsIndPolyMap d`. -/
theorem IsIndPolyMap.add {K N d : ℕ} {P Q : (Fin K → Fin N) → ℝ}
    (hP : IsIndPolyMap d P) (hQ : IsIndPolyMap d Q) :
    IsIndPolyMap d (fun f => P f + Q f) := by
  obtain ⟨c₁, hc₁⟩ := hP
  obtain ⟨c₂, hc₂⟩ := hQ
  refine ⟨fun u => c₁ u + c₂ u, fun f => ?_⟩
  simp only [hc₁ f, hc₂ f, ← sum_add_distrib, add_mul]

/-- Finite sums preserve `IsIndPolyMap d`. -/
theorem IsIndPolyMap.sum {K N d : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin K → Fin N) → ℝ) (hP : ∀ i ∈ s, IsIndPolyMap d (P i)) :
    IsIndPolyMap d (fun f => ∑ i ∈ s, P i f) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, fun _ => by simp⟩
  | cons a s _ ih =>
    simpa only [Finset.sum_cons] using
      (hP a (mem_cons_self a s)).add (ih fun i hi => hP i (mem_cons_of_mem hi))

/-- Uniform expectations over finite index types preserve `IsIndPolyMap d`. -/
theorem IsIndPolyMap.expect {K N d : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → (Fin K → Fin N) → ℝ) (hP : ∀ i : ι, IsIndPolyMap d (P i)) :
    IsIndPolyMap d (fun f => 𝔼 i : ι, P i f) := by
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using
    (IsIndPolyMap.sum Finset.univ P fun i _ => hP i).smul (Fintype.card ι : ℝ)⁻¹

/-- Pre-composition with `h : Fin K → Fin K'` and post-composition with `r : Fin N' → Fin N`
preserves `IsIndPolyMap d`. -/
theorem IsIndPolyMap.comp {K K' N N' d : ℕ} {P : (Fin K → Fin N) → ℝ}
    (hP : IsIndPolyMap d P) (r : Fin N' → Fin N) (h : Fin K → Fin K') :
    IsIndPolyMap d (fun g : Fin K' → Fin N' => P (r ∘ g ∘ h)) := by
  classical
  obtain ⟨c, hc⟩ := hP
  have hterm : ∀ u : (Fin d → Fin K) × (Fin d → Fin N),
      IsIndPolyMap d (fun g : Fin K' → Fin N' =>
        c u * ∏ j : Fin d, if r (g (h (u.1 j))) = u.2 j then (1 : ℝ) else 0) := fun u => by
    have hsum := IsIndPolyMap.sum (Finset.univ : Finset (Fin d → Fin N'))
      (fun zs (g : Fin K' → Fin N') =>
        (c u * ∏ j : Fin d, if r (zs j) = u.2 j then (1 : ℝ) else 0) *
          ∏ j : Fin d, if g (h (u.1 j)) = zs j then (1 : ℝ) else 0)
      fun zs _ => ⟨Pi.single (h ∘ u.1, zs)
        (c u * ∏ j : Fin d, if r (zs j) = u.2 j then (1 : ℝ) else 0),
        fun g => by simp [Pi.single_apply, ite_mul]⟩
    have heq : (fun g : Fin K' → Fin N' =>
        ∑ zs : Fin d → Fin N',
          (c u * ∏ j : Fin d, if r (zs j) = u.2 j then (1 : ℝ) else 0) *
            ∏ j : Fin d, if g (h (u.1 j)) = zs j then (1 : ℝ) else 0) =
        fun g => c u * ∏ j : Fin d, if r (g (h (u.1 j))) = u.2 j then (1 : ℝ) else 0 := by
      funext g
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]
      congr 1
      rw [← Fintype.prod_sum (fun (j : Fin d) (z : Fin N') =>
        (if r z = u.2 j then (1 : ℝ) else 0) * if g (h (u.1 j)) = z then 1 else 0)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [mul_ite, mul_one, mul_zero]
    rwa [heq] at hsum
  have htot := IsIndPolyMap.sum Finset.univ _ fun u _ => hterm u
  have heq : (fun g : Fin K' → Fin N' =>
      ∑ u : (Fin d → Fin K) × (Fin d → Fin N),
        c u * ∏ j : Fin d, if r (g (h (u.1 j))) = u.2 j then (1 : ℝ) else 0) =
      fun g => P (r ∘ g ∘ h) := funext fun g => (hc (r ∘ g ∘ h)).symm
  rwa [heq] at htot

private noncomputable def indProd {n k : ℕ} (xs ys : Fin k → Fin n) (f : Fin n → Fin n) : ℂ :=
  ∏ j : Fin k, if f (xs j) = ys j then (1 : ℂ) else 0

private def finSuccPairEquiv (n t : ℕ) :
    (Fin n × Fin n) × ((Fin t → Fin n) × (Fin t → Fin n)) ≃
      ((Fin (t + 1) → Fin n) × (Fin (t + 1) → Fin n)) where
  toFun := fun ⟨⟨i, y⟩, ⟨xs, ys⟩⟩ => (Fin.cons i xs, Fin.cons y ys)
  invFun := fun ⟨xs, ys⟩ => ((xs 0, ys 0), (Fin.tail xs, Fin.tail ys))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp

private theorem amplitude_runValue_eq_sum_indProd {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (step : Fin n → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    (ψ₀ : ValueState (Fin n) V W) (t : ℕ) (p : Fin n × V × W) :
    ∃ c : ((Fin t → Fin n) × (Fin t → Fin n)) → ℂ,
      ∀ f : Fin n → Fin n,
        (runValue step U ψ₀ f t).ofLp p = ∑ u, c u * indProd u.1 u.2 f := by
  classical
  induction t generalizing p with
  | zero =>
    refine ⟨fun _ => (U 0 ψ₀).ofLp p, fun f => ?_⟩
    simp [runValue, indProd]
  | succ t ih =>
    choose c hc using ih
    let uCoeff (q : Fin n × V × W) : ℂ := (U (t + 1) (EuclideanSpace.single q 1)).ofLp p
    let sCoeff (y : Fin n) (v' v : V) : ℂ := (step y (EuclideanSpace.single v' 1)).ofLp v
    refine ⟨fun u =>
      ∑ v : V, ∑ w : W, ∑ v' : V,
        uCoeff (u.1 0, v, w) * sCoeff (u.2 0) v' v *
          c (u.1 0, v', w) (Fin.tail u.1, Fin.tail u.2), fun f => ?_⟩
    have hU : ∀ ψ : ValueState (Fin n) V W,
        (U (t + 1) ψ).ofLp p = ∑ q : Fin n × V × W, uCoeff q * ψ.ofLp q := fun ψ => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n × V × W) ℂ).sum_repr ψ]
      simp [uCoeff, map_sum, map_smul, mul_comm]
    have hS : ∀ (y : Fin n) (φ : EuclideanSpace ℂ V) (v : V),
        (step y φ).ofLp v = ∑ v' : V, sCoeff y v' v * φ.ofLp v' := fun y φ v => by
      conv_lhs => rw [← (EuclideanSpace.basisFun V ℂ).sum_repr φ]
      simp [sCoeff, map_sum, map_smul, mul_comm]
    rw [runValue, hU]
    have horacle : ∀ q : Fin n × V × W,
        (valueOracle step f (runValue step U ψ₀ f t)).ofLp q =
          ∑ y : Fin n, (if f q.1 = y then (1 : ℂ) else 0) *
            ∑ v' : V, sCoeff y v' q.2.1 * (runValue step U ψ₀ f t).ofLp (q.1, v', q.2.2) := by
      rintro ⟨i, v, w⟩
      rw [valueOracle_apply, hS]
      simp [Finset.sum_ite_eq]
    simp_rw [horacle, hc]
    rw [← Equiv.sum_comp (finSuccPairEquiv n t)]
    simp only [finSuccPairEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
    have hind : ∀ (i y : Fin n) (xs ys : Fin t → Fin n),
        indProd (Fin.cons i xs) (Fin.cons y ys) f =
          (if f i = y then (1 : ℂ) else 0) * indProd xs ys f := by
      intro i y xs ys
      simp [indProd, Fin.prod_univ_succ]
    sum_ring [hind, Fintype.sum_prod_type]

private def finTwoMulFunEquiv (n T : ℕ) :
    (Fin (2 * T) → Fin n) ≃ (Fin T → Fin n) × (Fin T → Fin n) :=
  ((Equiv.arrowCongr (finCongr (two_mul T)) (Equiv.refl _)).trans
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _))).trans
    (Equiv.sumArrowEquivProdArrow (Fin T) (Fin T) (Fin n))

private theorem indProd_mul_star_eq {n T : ℕ} (f : Fin n → Fin n)
    (u : (Fin (2 * T) → Fin n) × (Fin (2 * T) → Fin n)) :
    let e := finTwoMulFunEquiv n T
    indProd (e u.1).1 (e u.2).1 f * star (indProd (e u.1).2 (e u.2).2 f) =
      ((∏ j : Fin (2 * T), if f (u.1 j) = u.2 j then (1 : ℝ) else 0 : ℝ) : ℂ) := by
  rcases u with ⟨xs, ys⟩
  dsimp only
  have hstar : star (indProd (finTwoMulFunEquiv n T xs).2 (finTwoMulFunEquiv n T ys).2 f) =
      indProd (finTwoMulFunEquiv n T xs).2 (finTwoMulFunEquiv n T ys).2 f := by
    simp only [indProd, star_prod]
    exact prod_congr rfl fun _ _ => by split_ifs <;> simp
  rw [hstar, Complex.ofReal_prod,
    ← Equiv.prod_comp (finSumFinEquiv.trans (finCongr (two_mul T)).symm), Fintype.prod_sum_type]
  simp only [indProd, finTwoMulFunEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Equiv.symm_symm, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd, Function.comp_apply,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_symm, finCongr_apply]
  congr 1 <;> exact prod_congr rfl fun _ _ => by split_ifs <;> simp

private theorem norm_sq_sum_indProd_eq {n T : ℕ}
    (a : ((Fin T → Fin n) × (Fin T → Fin n)) → ℂ) (f : Fin n → Fin n) (z : ℂ)
    (hz : z = ∑ u, a u * indProd u.1 u.2 f) :
    let e := finTwoMulFunEquiv n T
    ‖z‖ ^ 2 = (∑ u : (Fin (2 * T) → Fin n) × (Fin (2 * T) → Fin n),
      (a ((e u.1).1, (e u.2).1) * star (a ((e u.1).2, (e u.2).2))) *
        ((∏ j : Fin (2 * T), if f (u.1 j) = u.2 j then (1 : ℝ) else 0 : ℝ) : ℂ)).re := by
  dsimp only
  set e := finTwoMulFunEquiv n T
  have hsq : ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hsq, hz, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  congr 1
  let ePair : ((Fin (2 * T) → Fin n) × (Fin (2 * T) → Fin n)) ≃
      ((Fin T → Fin n) × (Fin T → Fin n)) × ((Fin T → Fin n) × (Fin T → Fin n)) :=
    { toFun := fun ⟨xs, ys⟩ => (((e xs).1, (e ys).1), ((e xs).2, (e ys).2))
      invFun := fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ => (e.symm (x₁, x₂), e.symm (y₁, y₂))
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ePair]
  refine sum_congr rfl fun u _ => ?_
  simp only [ePair, Equiv.coe_fn_mk, map_mul]
  rw [← indProd_mul_star_eq f u]
  change _ = a ((e u.1).1, (e u.2).1) * (starRingEnd ℂ) (a ((e u.1).2, (e u.2).2)) *
    (indProd (e u.1).1 (e u.2).1 f * (starRingEnd ℂ) (indProd (e u.1).2 (e u.2).2 f))
  ring

/-- Measuring a `T`-query value-query algorithm yields a degree-`2 * T` indicator-product map. -/
theorem measureProb_runValue_eq_sum_indProd {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (step : Fin n → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    (ψ₀ : ValueState (Fin n) V W) (T : ℕ) (S : Finset (Fin n × V × W)) :
    IsIndPolyMap (2 * T) (fun f => measureProb (runValue step U ψ₀ f T) S) := by
  classical
  choose a ha using fun p => amplitude_runValue_eq_sum_indProd step U ψ₀ T p
  set e := finTwoMulFunEquiv n T
  refine ⟨fun u =>
    (∑ p ∈ S, a p ((e u.1).1, (e u.2).1) * star (a p ((e u.1).2, (e u.2).2))).re, fun f => ?_⟩
  dsimp only
  rw [measureProb]
  have hterm : ∀ p : Fin n × V × W,
      ‖(runValue step U ψ₀ f T).ofLp p‖ ^ 2 =
        (∑ u : (Fin (2 * T) → Fin n) × (Fin (2 * T) → Fin n),
          (a p ((e u.1).1, (e u.2).1) * star (a p ((e u.1).2, (e u.2).2))) *
            ((∏ j : Fin (2 * T), if f (u.1 j) = u.2 j then (1 : ℝ) else 0 : ℝ) : ℂ)).re :=
    fun p => norm_sq_sum_indProd_eq (a p) f _ (ha p f)
  sum_ring [hterm, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]

/-! ### Permutation-orbit averaging and embedding counts -/

private noncomputable def orbitAvg {n : ℕ} (f₀ : Fin n → Fin n)
    (P : (Fin n → Fin n) → ℝ) : ℝ :=
  (1 / ((n.factorial : ℝ) ^ 2)) *
    ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), P (σ ∘ f₀ ∘ π)

private theorem orbitAvg_le_of_forall {n : ℕ} (f₀ : Fin n → Fin n) (P : (Fin n → Fin n) → ℝ)
    {c : ℝ} (hP : ∀ π σ : Equiv.Perm (Fin n), P (σ ∘ f₀ ∘ π) ≤ c) :
    orbitAvg f₀ P ≤ c := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hcard : ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) = (n.factorial : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hle : ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), P (σ ∘ f₀ ∘ π) ≤
      ∑ _π : Equiv.Perm (Fin n), ∑ _σ : Equiv.Perm (Fin n), c :=
    Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun σ _ => hP π σ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hle
  calc orbitAvg f₀ P
      ≤ (1 / ((n.factorial : ℝ) ^ 2)) * ((n.factorial : ℝ) * ((n.factorial : ℝ) * c)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = c := by field_simp

private theorem le_orbitAvg_of_forall {n : ℕ} (f₀ : Fin n → Fin n) (P : (Fin n → Fin n) → ℝ)
    {c : ℝ} (hP : ∀ π σ : Equiv.Perm (Fin n), c ≤ P (σ ∘ f₀ ∘ π)) :
    c ≤ orbitAvg f₀ P := by
  have hneg : orbitAvg f₀ (fun f => -P f) ≤ -c :=
    orbitAvg_le_of_forall f₀ (fun f => -P f) fun π σ => neg_le_neg (hP π σ)
  have heq : orbitAvg f₀ (fun f => -P f) = -orbitAvg f₀ P := by
    simp [orbitAvg, Finset.sum_neg_distrib]
  linarith

private theorem orbitAvg_mem_Icc {n : ℕ} (f₀ : Fin n → Fin n) (P : (Fin n → Fin n) → ℝ)
    (hP : ∀ f, P f ∈ Set.Icc (0 : ℝ) 1) :
    orbitAvg f₀ P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_orbitAvg_of_forall f₀ P fun _ _ => (hP _).1,
    orbitAvg_le_of_forall f₀ P fun _ _ => (hP _).2⟩

private theorem orbitAvg_comp_perm {n : ℕ} (f₀ : Fin n → Fin n)
    (π₀ σ₀ : Equiv.Perm (Fin n)) (P : (Fin n → Fin n) → ℝ) :
    orbitAvg (σ₀ ∘ f₀ ∘ π₀) P = orbitAvg f₀ P := by
  unfold orbitAvg
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft π₀⁻¹)]
  refine sum_congr rfl fun π _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulRight σ₀⁻¹)]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  funext x
  simp [Function.comp]

private theorem card_perm_agree_on_embedding {n k : ℕ} (x y : Fin k ↪ Fin n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ j : Fin k, π (x j) = y j).card =
      (n - k).factorial := by
  let U : Finset (Fin n) := Finset.univ.image x
  let f : Fin n → Fin n := Function.extend x y id
  have hfx : ∀ j : Fin k, f (x j) = y j := fun j => x.injective.extend_apply y id j
  have hfinj : Set.InjOn f U := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    rw [hfx i, hfx j] at hab
    exact congrArg x (y.injective hab)
  have hcard := Equiv.Perm.card_filter_forall_eq_of_injOn U f hfinj
  rw [Fintype.card_fin, Finset.card_image_of_injective _ x.injective, Finset.card_fin] at hcard
  rw [← hcard]
  congr 1
  ext π
  simp only [mem_filter, mem_univ, true_and, U, mem_image]
  exact ⟨fun h _ ⟨j, hj⟩ => hj ▸ (h j).trans (hfx j).symm,
    fun h j => (h (x j) ⟨j, rfl⟩).trans (hfx j)⟩

private def embedIntoFibersEquiv {n k b : ℕ} (idx : Fin k → Fin b)
    (g : Fin b ↪ Fin n) (f₀ : Fin n → Fin n) :
    {h : Fin k ↪ Fin n // h ∈ Finset.univ.filter fun h : Fin k ↪ Fin n =>
      ∀ j : Fin k, f₀ (h j) = g (idx j)} ≃
      (∀ i : Fin b,
        {j : Fin k // j ∈ Finset.univ.filter fun j : Fin k => idx j = i} ↪
        {z : Fin n // z ∈ Finset.univ.filter fun z : Fin n => f₀ z = g i}) where
  toFun := fun ⟨h, hh⟩ i =>
    { toFun := fun ⟨j, hj⟩ =>
        ⟨h j, mem_filter.2 ⟨mem_univ _, by
          rw [(mem_filter.1 hh).2 j, (mem_filter.1 hj).2]⟩⟩
      inj' := fun ⟨_, _⟩ ⟨_, _⟩ heq =>
        Subtype.ext (h.injective (Subtype.ext_iff.1 heq)) }
  invFun := fun e =>
    ⟨{ toFun := fun j => (e (idx j) ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).val
       inj' := fun j₁ j₂ heq => by
         dsimp only at heq
         have hf₁ :=
           (mem_filter.1 (e (idx j₁) ⟨j₁, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).property).2
         have hf₂ :=
           (mem_filter.1 (e (idx j₂) ⟨j₂, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).property).2
         have hidx : idx j₁ = idx j₂ := g.injective (by rw [← hf₁, heq, hf₂])
         have hinj : ∀ (i₁ i₂ : Fin b) (h₁ : idx j₁ = i₁) (h₂ : idx j₂ = i₂), i₁ = i₂ →
             (e i₁ ⟨j₁, mem_filter.2 ⟨mem_univ _, h₁⟩⟩).val =
               (e i₂ ⟨j₂, mem_filter.2 ⟨mem_univ _, h₂⟩⟩).val → j₁ = j₂ := by
           intro i₁ i₂ h₁ h₂ hi heq'
           subst hi
           exact Subtype.ext_iff.1 ((e i₁).injective (Subtype.ext heq'))
         exact hinj (idx j₁) (idx j₂) rfl rfl hidx heq },
     mem_filter.2 ⟨mem_univ _, fun j =>
       (mem_filter.1 (e (idx j) ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).property).2⟩⟩
  left_inv := fun ⟨_, _⟩ => Subtype.ext (Function.Embedding.ext fun _ => rfl)
  right_inv := fun e => by
    funext i
    ext ⟨j, hj⟩
    have hji : idx j = i := (mem_filter.1 hj).2
    subst hji
    rfl

private theorem card_embed_into_fibers {n k b : ℕ} (idx : Fin k → Fin b) (g : Fin b ↪ Fin n)
    (f₀ : Fin n → Fin n) :
    (Finset.univ.filter fun h : Fin k ↪ Fin n => ∀ j : Fin k, f₀ (h j) = g (idx j)).card =
      ∏ i : Fin b,
        ((Finset.univ.filter fun z : Fin n => f₀ z = g i).card).descFactorial
          (Finset.univ.filter fun j : Fin k => idx j = i).card := by
  classical
  rw [← Fintype.card_coe, Fintype.card_congr (embedIntoFibersEquiv idx g f₀), Fintype.card_pi]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]

private theorem sum_perm_range_agree {n k b : ℕ} (x : Fin k ↪ Fin n) (v : Fin b ↪ Fin n)
    (idx : Fin k → Fin b) (f₀ : Fin n → Fin n) (π : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n),
        if ∀ j : Fin k, σ (f₀ (π (x j))) = v (idx j) then (1 : ℝ) else 0) =
      ∑ g : Fin b ↪ Fin n,
        if ∀ j : Fin k, f₀ (π (x j)) = g (idx j) then ((n - b).factorial : ℝ) else 0 := by
  classical
  have hsplit (σ : Equiv.Perm (Fin n)) :
      (if ∀ j : Fin k, σ (f₀ (π (x j))) = v (idx j) then (1 : ℝ) else 0) =
      ∑ g : Fin b ↪ Fin n,
        if (∀ j : Fin k, f₀ (π (x j)) = g (idx j)) ∧ (∀ i : Fin b, σ (g i) = v i)
        then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single (v.trans σ.symm.toEmbedding)]
    · simp [Equiv.eq_symm_apply]
    · intro g _ hne
      exact ite_eq_right fun h =>
        hne (Function.Embedding.ext fun i => (Equiv.eq_symm_apply σ).mpr (h.2 i))
    · simp
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun g _ => ?_
  by_cases hg : ∀ j : Fin k, f₀ (π (x j)) = g (idx j)
  · simp [hg, Finset.sum_boole, card_perm_agree_on_embedding]
  · simp [hg]

private theorem sum_perm_domain_agree {n k b : ℕ} (x : Fin k ↪ Fin n) (idx : Fin k → Fin b)
    (f₀ : Fin n → Fin n) (g : Fin b ↪ Fin n) :
    (∑ π : Equiv.Perm (Fin n),
        if ∀ j : Fin k, f₀ (π (x j)) = g (idx j) then ((n - b).factorial : ℝ) else 0) =
      ((n - b).factorial : ℝ) * ((n - k).factorial : ℝ) *
        ∏ i : Fin b,
          (((Finset.univ.filter fun z : Fin n => f₀ z = g i).card).descFactorial
            (Finset.univ.filter fun j : Fin k => idx j = i).card : ℝ) := by
  classical
  have hsplitπ (π : Equiv.Perm (Fin n)) :
      (if ∀ j : Fin k, f₀ (π (x j)) = g (idx j) then ((n - b).factorial : ℝ) else 0) =
      ∑ h : Fin k ↪ Fin n,
        if (∀ j : Fin k, f₀ (h j) = g (idx j)) ∧ (∀ j : Fin k, π (x j) = h j)
        then ((n - b).factorial : ℝ) else 0 := by
    rw [Finset.sum_eq_single (x.trans π.toEmbedding)]
    · simp
    · intro h _ hne
      exact ite_eq_right fun hh => hne (Function.Embedding.ext fun j => (hh.2 j).symm)
    · simp
  simp_rw [hsplitπ]
  rw [Finset.sum_comm]
  trans ∑ h : Fin k ↪ Fin n,
      if ∀ j : Fin k, f₀ (h j) = g (idx j)
      then ((n - k).factorial : ℝ) * ((n - b).factorial : ℝ) else 0
  · refine sum_congr rfl fun h _ => ?_
    by_cases hh : ∀ j : Fin k, f₀ (h j) = g (idx j)
    · simp [hh, Finset.sum_ite, card_perm_agree_on_embedding]
    · simp [hh]
  · simp [Finset.sum_ite, card_embed_into_fibers, mul_comm]

private theorem orbitAvg_indicator_embedding {n k b : ℕ} (hk : k ≤ n) (hb : b ≤ n)
    (x : Fin k ↪ Fin n) (v : Fin b ↪ Fin n) (idx : Fin k → Fin b)
    (f₀ : Fin n → Fin n) :
    orbitAvg f₀ (fun f => ∏ j : Fin k, if f (x j) = v (idx j) then (1 : ℝ) else 0) =
      (1 / ((n.descFactorial b : ℝ) * (n.descFactorial k : ℝ))) *
        ∑ g : Fin b ↪ Fin n,
          ∏ i : Fin b,
            (((Finset.univ.filter fun z : Fin n => f₀ z = g i).card).descFactorial
              (Finset.univ.filter fun j : Fin k => idx j = i).card : ℝ) := by
  classical
  unfold orbitAvg
  simp_rw [Finset.prod_boole, mem_univ, true_implies, Function.comp_apply, sum_perm_range_agree]
  rw [Finset.sum_comm]
  simp_rw [sum_perm_domain_agree, ← Finset.mul_sum]
  have hfb : ((n - b).factorial : ℝ) * (n.descFactorial b : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hb
  have hfk : ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hdb_pos : (0 : ℝ) < (n.descFactorial b : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hb
  have hdk_pos : (0 : ℝ) < (n.descFactorial k : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hk
  rw [← mul_assoc, show (1 / ((n.factorial : ℝ) ^ 2)) *
      (((n - b).factorial : ℝ) * ((n - k).factorial : ℝ)) =
      1 / ((n.descFactorial b : ℝ) * (n.descFactorial k : ℝ)) by field_simp; nlinarith]

/-! ### Canonical two-block functions and exact bivariate polynomiality -/

private def twoBlockFun (n m r₁ r₂ : ℕ) (hmn : m ≤ n) (x : Fin n) : Fin n :=
  if hx : (x : ℕ) < m then
    ⟨(x : ℕ) / r₁, lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hx hmn)⟩
  else
    ⟨m / r₁ + ((x : ℕ) - m) / r₂, by
      have h1 : m / r₁ ≤ m := Nat.div_le_self m r₁
      have h2 : ((x : ℕ) - m) / r₂ < n - m :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      omega⟩

private theorem card_fiber_twoBlockFun_fst {n m r₁ r₂ : ℕ} (hr₁ : 0 < r₁)
    (hmn : m ≤ n) (hd₁ : r₁ ∣ m) {y : Fin n} (hy₁ : (y : ℕ) < m / r₁) :
    (Finset.univ.filter fun x : Fin n => twoBlockFun n m r₁ r₂ hmn x = y).card = r₁ := by
  have hm_eq : (m / r₁) * r₁ = m := Nat.div_mul_cancel hd₁
  have hltm : ∀ t < r₁, (y : ℕ) * r₁ + t < m := fun t htr => by
    have := Nat.mul_le_mul_right r₁ hy₁
    nlinarith
  conv_rhs => rw [← Finset.card_range r₁]
  refine (Finset.card_bij
    (fun t ht => ⟨(y : ℕ) * r₁ + t, (hltm t (mem_range.1 ht)).trans_le hmn⟩)
    (fun t ht => mem_filter.2 ⟨mem_univ _, by
      have htr := mem_range.1 ht
      simp only [twoBlockFun, hltm t htr, ↓reduceDIte, Fin.ext_iff]
      rw [mul_comm (y : ℕ) r₁, Nat.mul_add_div hr₁, Nat.div_eq_of_lt htr, add_zero]⟩)
    (fun _ _ _ _ h => by simp only [Fin.mk.injEq] at h; omega)
    (fun x hx => by
      have heq := (mem_filter.1 hx).2
      have hxm : (x : ℕ) < m := by
        by_contra hnot
        simp only [twoBlockFun, hnot, ↓reduceDIte, Fin.ext_iff] at heq
        have : m / r₁ ≤ (y : ℕ) := heq ▸ Nat.le_add_right _ _
        omega
      simp only [twoBlockFun, hxm, ↓reduceDIte, Fin.ext_iff] at heq
      exact ⟨(x : ℕ) % r₁, mem_range.2 (Nat.mod_lt _ hr₁),
        Fin.ext (by dsimp only; rw [← heq, Nat.div_add_mod'])⟩)).symm

private theorem card_fiber_twoBlockFun_snd {n m r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hmn : m ≤ n) (hd₁ : r₁ ∣ m) (hd₂ : r₂ ∣ (n - m)) {y : Fin n}
    (hy₁ : m / r₁ ≤ (y : ℕ)) (hy₂ : (y : ℕ) < m / r₁ + (n - m) / r₂) :
    (Finset.univ.filter fun x : Fin n => twoBlockFun n m r₁ r₂ hmn x = y).card = r₂ := by
  set q := (y : ℕ) - m / r₁
  have hnm_eq : ((n - m) / r₂) * r₂ = n - m := Nat.div_mul_cancel hd₂
  have hltn : ∀ t < r₂, m + q * r₂ + t < n := fun t htr => by
    have := Nat.mul_le_mul_right r₂ (show q + 1 ≤ (n - m) / r₂ by omega)
    have : m + (n - m) = n := by omega
    nlinarith
  conv_rhs => rw [← Finset.card_range r₂]
  refine (Finset.card_bij (fun t ht => ⟨m + q * r₂ + t, hltn t (mem_range.1 ht)⟩)
    (fun t ht => mem_filter.2 ⟨mem_univ _, by
      have htr := mem_range.1 ht
      have hnotm : ¬ (m + q * r₂ + t < m) := by omega
      simp only [twoBlockFun, hnotm, ↓reduceDIte, Fin.ext_iff]
      rw [show m + q * r₂ + t - m = r₂ * q + t by rw [mul_comm q r₂]; omega,
        Nat.mul_add_div hr₂, Nat.div_eq_of_lt htr, add_zero]
      omega⟩)
    (fun _ _ _ _ h => by simp only [Fin.mk.injEq] at h; omega)
    (fun x hx => by
      have heq := (mem_filter.1 hx).2
      have hxm : ¬ ((x : ℕ) < m) := fun hlt => by
        simp only [twoBlockFun, hlt, ↓reduceDIte, Fin.ext_iff] at heq
        have : (x : ℕ) / r₁ < m / r₁ := by
          rwa [Nat.div_lt_iff_lt_mul hr₁, Nat.div_mul_cancel hd₁]
        omega
      simp only [twoBlockFun, hxm, ↓reduceDIte, Fin.ext_iff] at heq
      refine ⟨((x : ℕ) - m) % r₂, mem_range.2 (Nat.mod_lt _ hr₂), Fin.ext ?_⟩
      have hq : ((x : ℕ) - m) / r₂ = q := by omega
      have hdm := Nat.div_add_mod' ((x : ℕ) - m) r₂
      rw [hq] at hdm
      dsimp only
      omega)).symm

private theorem card_fiber_twoBlockFun {n m r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hmn : m ≤ n) (hd₁ : r₁ ∣ m) (hd₂ : r₂ ∣ (n - m)) (y : Fin n) :
    (Finset.univ.filter fun x : Fin n => twoBlockFun n m r₁ r₂ hmn x = y).card =
      if (y : ℕ) < m / r₁ then r₁
      else if (y : ℕ) < m / r₁ + (n - m) / r₂ then r₂
      else 0 := by
  split_ifs with hy₁ hy₂
  · exact card_fiber_twoBlockFun_fst hr₁ hmn hd₁ hy₁
  · exact card_fiber_twoBlockFun_snd hr₁ hr₂ hmn hd₁ hd₂ (Nat.le_of_not_lt hy₁) hy₂
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    by_cases hxm : (x : ℕ) < m
    · simp only [twoBlockFun, hxm, ↓reduceDIte, Fin.ext_iff]
      have hlt : (x : ℕ) / r₁ < m / r₁ := by
        rw [Nat.div_lt_iff_lt_mul hr₁, Nat.div_mul_cancel hd₁]
        exact hxm
      omega
    · simp only [twoBlockFun, hxm, ↓reduceDIte, Fin.ext_iff]
      have hlt : ((x : ℕ) - m) / r₂ < (n - m) / r₂ := by
        rw [Nat.div_lt_iff_lt_mul hr₂, Nat.div_mul_cancel hd₂]
        omega
      omega

private theorem isOneToOne_twoBlockFun {n m : ℕ} (hmn : m ≤ n) :
    Function.Injective (twoBlockFun n m 1 1 hmn) := by
  rw [injective_iff_card_fiber_eq_one]
  intro y
  rw [card_fiber_twoBlockFun Nat.one_pos Nat.one_pos hmn (one_dvd _) (one_dvd _)]
  simp only [Nat.div_one]
  split_ifs <;> omega

private theorem isTwoToOne_twoBlockFun {n m : ℕ} (hmn : m ≤ n) (hd₁ : 2 ∣ m) (hd₂ : 2 ∣ (n - m)) :
    IsTwoToOne (twoBlockFun n m 2 2 hmn) := by
  intro y
  rw [card_fiber_twoBlockFun (by norm_num) (by norm_num) hmn hd₁ hd₂]
  split_ifs <;> simp

private def blockSwapFun (n a b : ℕ) (hab : a + b ≤ n) (x : Fin n) : Fin n :=
  if hx₁ : (x : ℕ) < a then ⟨(x : ℕ) + b, by omega⟩
  else if hx₂ : (x : ℕ) < a + b then ⟨(x : ℕ) - a, by omega⟩
  else x

private theorem blockSwapFun_comp (n a b : ℕ) (hab : a + b ≤ n) (x : Fin n) :
    blockSwapFun n b a (by omega) (blockSwapFun n a b hab x) = x := by
  by_cases h1 : (x : ℕ) < a
  · simp only [blockSwapFun, h1, ↓reduceDIte]
    split_ifs <;> exact Fin.ext (by dsimp; omega)
  · by_cases h2 : (x : ℕ) < a + b <;> simp only [blockSwapFun, h1, h2, ↓reduceDIte] <;>
      split_ifs <;> first | rfl | exact Fin.ext (by dsimp; omega)

private def blockSwapPerm (n a b : ℕ) (hab : a + b ≤ n) : Equiv.Perm (Fin n) where
  toFun := blockSwapFun n a b hab
  invFun := blockSwapFun n b a (by omega)
  left_inv := blockSwapFun_comp n a b hab
  right_inv := blockSwapFun_comp n b a (by omega)

private theorem orbitAvg_twoBlockFun_bridge {n m₁ : ℕ} (hmn : m₁ ≤ n) (hd₁ : 2 ∣ m₁)
    (P : (Fin n → Fin n) → ℝ) :
    orbitAvg (twoBlockFun n m₁ 2 1 hmn) P =
      orbitAvg (twoBlockFun n (n - m₁) 1 2 (Nat.sub_le n m₁)) P := by
  set m₂ := n - m₁
  set a₁ := m₁ / 2
  have ha₁ : 2 * a₁ = m₁ := Nat.mul_div_cancel' hd₁
  have hm₁₂ : m₂ + m₁ = n := by omega
  let π₀ : Equiv.Perm (Fin n) := blockSwapPerm n m₂ m₁ (by omega)
  let σ₀ : Equiv.Perm (Fin n) := blockSwapPerm n a₁ m₂ (by omega)
  have hconj : (σ₀ ∘ twoBlockFun n m₁ 2 1 hmn ∘ π₀) =
      twoBlockFun n m₂ 1 2 (Nat.sub_le n m₁) := by
    funext x
    by_cases hx : (x : ℕ) < m₂
    · have hnotm₁ : ¬ ((x : ℕ) + m₁ < m₁) := by omega
      have h1 : ¬ (a₁ + ((x : ℕ) + m₁ - m₁) / 1 < a₁) := by omega
      have h2 : a₁ + ((x : ℕ) + m₁ - m₁) / 1 < a₁ + m₂ := by
        simp only [Nat.add_sub_cancel, Nat.div_one]
        omega
      simp only [Function.comp, π₀, σ₀, blockSwapPerm, blockSwapFun, twoBlockFun, hx, ↓reduceDIte,
        Equiv.coe_fn_mk, hnotm₁, h1, h2, a₁]
      ext
      simp
    · have hxlt : (x : ℕ) < m₂ + m₁ := by omega
      have hltm₁ : (x : ℕ) - m₂ < m₁ := by omega
      have h1 : ((x : ℕ) - m₂) / 2 < a₁ := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2), mul_comm, ha₁]
        exact hltm₁
      simp only [Function.comp, π₀, σ₀, blockSwapPerm, blockSwapFun, twoBlockFun, hx, hxlt,
        ↓reduceDIte, Equiv.coe_fn_mk, hltm₁, h1, a₁]
      ext
      simp [Nat.div_one, add_comm]
  rw [← hconj, orbitAvg_comp_perm]

private theorem descFactorial_mul_prod_eq {ι : Type*} (B : Finset ι) (c : ι → ℕ)
    (hc : ∀ i ∈ B, 1 ≤ c i) (m r : ℕ) (hr : 0 < r) (hd : r ∣ m) :
    ((m / r).descFactorial B.card : ℝ) * ∏ i ∈ B, (r.descFactorial (c i) : ℝ) =
      (∏ j ∈ range B.card, ((m : ℝ) - (j : ℝ) * (r : ℝ))) *
        ∏ i ∈ B, ∏ t ∈ Ico 1 (c i), ((r : ℝ) - (t : ℝ)) := by
  have hmr : ((m / r : ℕ) : ℝ) * (r : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hfactor : ∀ i ∈ B, (r.descFactorial (c i) : ℝ) =
      (r : ℝ) * ∏ t ∈ Ico 1 (c i), ((r : ℝ) - (t : ℝ)) := by
    intro i hi
    have hci : 1 ≤ c i := hc i hi
    have hnat : r.descFactorial (c i) = r * ∏ t ∈ Ico 1 (c i), (r - t) := by
      rw [Nat.descFactorial_eq_prod_range]
      have hsplit : range (c i) = insert 0 (Ico 1 (c i)) := by
        ext t
        simp only [mem_range, mem_insert, mem_Ico]
        omega
      rw [hsplit, prod_insert (by simp), Nat.sub_zero]
    rw [hnat, Nat.cast_mul, Nat.cast_prod]
    by_cases hle : c i ≤ r
    · congr 1
      refine prod_congr rfl fun t ht => Nat.cast_sub (le_trans (mem_Ico.1 ht).2.le hle)
    · have hmem : r ∈ Ico 1 (c i) := mem_Ico.2 ⟨hr, by omega⟩
      rw [Finset.prod_eq_zero hmem (by simp), Finset.prod_eq_zero hmem (by simp)]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc]
  congr 1
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hpow : (r : ℝ) ^ B.card = ∏ _j ∈ range B.card, (r : ℝ) := by
    rw [Finset.prod_const, card_range]
  rw [hpow, ← Finset.prod_mul_distrib]
  by_cases hle : B.card ≤ m / r
  · refine prod_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (le_trans (mem_range.1 hj).le hle), sub_mul, hmr]
  · have hmem : m / r ∈ range B.card := mem_range.2 (by omega)
    rw [Finset.prod_eq_zero hmem (by simp), Finset.prod_eq_zero hmem (by rw [hmr, sub_self])]

private noncomputable def twoBlockMonoPoly (n k b r₂ : ℕ) (c : Fin b → ℕ) :
    MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / ((n.descFactorial b : ℝ) * (n.descFactorial k : ℝ))) *
    ∑ B₁ : Finset (Fin b),
      ((∏ j ∈ range B₁.card,
          (MvPolynomial.X 0 - MvPolynomial.C (j : ℝ) * MvPolynomial.X 1)) *
        (∏ i ∈ B₁, ∏ t ∈ Ico 1 (c i), (MvPolynomial.X 1 - MvPolynomial.C (t : ℝ)))) *
      ((∏ j ∈ range B₁ᶜ.card,
          (MvPolynomial.C (n : ℝ) - MvPolynomial.X 0 -
            MvPolynomial.C ((j * r₂ : ℕ) : ℝ))) *
        MvPolynomial.C (∏ i ∈ B₁ᶜ, ∏ t ∈ Ico 1 (c i), ((r₂ : ℝ) - (t : ℝ))))

private theorem totalDegree_twoBlockMonoPoly_le {n k b r₂ : ℕ} {c : Fin b → ℕ}
    (hc : ∀ i, 1 ≤ c i) (hsum : ∑ i : Fin b, c i = k) :
    (twoBlockMonoPoly n k b r₂ c).totalDegree ≤ k := by
  unfold twoBlockMonoPoly
  total_degree
  rename_i B₁ _
  simp only [card_range, Nat.card_Ico]
  have hsumB₁ : B₁.card + ∑ i ∈ B₁, (c i - 1) = ∑ i ∈ B₁, c i := by
    rw [show B₁.card = ∑ _i ∈ B₁, 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := hc i; omega
  have hsumB₂ : B₁ᶜ.card ≤ ∑ i ∈ B₁ᶜ, c i := by
    rw [show B₁ᶜ.card = ∑ _i ∈ B₁ᶜ, 1 by simp]
    exact Finset.sum_le_sum fun i _ => hc i
  have htot : ∑ i ∈ B₁, c i + ∑ i ∈ B₁ᶜ, c i = k := by
    rw [Finset.sum_add_sum_compl, hsum]
  omega

private theorem sum_embed_twoBlock_eq {n b a₁ a₂ r₁ r₂ : ℕ} (ha₁₂ : a₁ + a₂ ≤ n)
    (c : Fin b → ℕ) :
    (∑ g : Fin b ↪ Fin n, ∏ i : Fin b,
        (if (g i : ℕ) < a₁ then (r₁.descFactorial (c i) : ℝ)
         else if (g i : ℕ) < a₁ + a₂ then (r₂.descFactorial (c i) : ℝ) else 0)) =
      ∑ B₁ : Finset (Fin b),
        (((a₁.descFactorial B₁.card : ℝ) * ∏ i ∈ B₁, (r₁.descFactorial (c i) : ℝ)) *
          ((a₂.descFactorial B₁ᶜ.card : ℝ) * ∏ i ∈ B₁ᶜ, (r₂.descFactorial (c i) : ℝ))) := by
  classical
  let goodG : Finset (Fin b ↪ Fin n) :=
    Finset.univ.filter fun g : Fin b ↪ Fin n => ∀ i : Fin b, (g i : ℕ) < a₁ + a₂
  have hdrop : (∑ g : Fin b ↪ Fin n, ∏ i : Fin b,
        (if (g i : ℕ) < a₁ then (r₁.descFactorial (c i) : ℝ)
         else if (g i : ℕ) < a₁ + a₂ then (r₂.descFactorial (c i) : ℝ) else 0)) =
      ∑ g ∈ goodG, ∏ i : Fin b,
        (if (g i : ℕ) < a₁ then (r₁.descFactorial (c i) : ℝ)
         else (r₂.descFactorial (c i) : ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ goodG)]
    · refine sum_congr rfl fun g hg => prod_congr rfl fun i _ => ?_
      have hlt : (g i : ℕ) < a₁ + a₂ := (mem_filter.1 hg).2 i
      simp only [hlt, ↓reduceIte]
    · intro g _ hnot
      obtain ⟨i, hi⟩ : ∃ i : Fin b, ¬ ((g i : ℕ) < a₁ + a₂) := by simpa [goodG] using hnot
      refine Finset.prod_eq_zero (mem_univ i) ?_
      split_ifs <;> first | rfl | omega
  rw [hdrop]
  let part (g : Fin b ↪ Fin n) : Finset (Fin b) :=
    Finset.univ.filter fun i : Fin b => (g i : ℕ) < a₁
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Finset (Fin b))))
    (g := part) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun B₁ _ => ?_
  have hconst : ∀ g ∈ goodG.filter (fun g => part g = B₁),
      (∏ i : Fin b, if (g i : ℕ) < a₁ then (r₁.descFactorial (c i) : ℝ)
        else (r₂.descFactorial (c i) : ℝ)) =
      (∏ i ∈ B₁, (r₁.descFactorial (c i) : ℝ)) * (∏ i ∈ B₁ᶜ, (r₂.descFactorial (c i) : ℝ)) := by
    intro g hg
    have hB : part g = B₁ := (mem_filter.1 hg).2
    rw [← Finset.prod_mul_prod_compl B₁]
    congr 1
    · exact prod_congr rfl fun i hi => by
        have hp : i ∈ part g := by rwa [hB]
        exact ite_eq_left (mem_filter.1 hp).2
    · exact prod_congr rfl fun i hi =>
        ite_eq_right fun hlt => mem_compl.1 hi (hB ▸ mem_filter.2 ⟨mem_univ _, hlt⟩)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcnt : (goodG.filter (fun g => part g = B₁)).card =
      a₁.descFactorial B₁.card * a₂.descFactorial B₁ᶜ.card := by
    rw [← Fintype.card_coe B₁, ← Fintype.card_coe B₁ᶜ, ← Fintype.card_fin a₁,
      ← Fintype.card_fin a₂, ← Fintype.card_embedding_eq, ← Fintype.card_embedding_eq,
      ← Fintype.card_prod, ← Finset.card_univ]
    let mkG : (({i : Fin b // i ∈ B₁} ↪ Fin a₁) × ({i : Fin b // i ∈ B₁ᶜ} ↪ Fin a₂)) →
        (Fin b ↪ Fin n) := fun ⟨e₁, e₂⟩ =>
      ((Equiv.sumCompl (· ∈ B₁)).symm.toEmbedding.trans
        (Function.Embedding.sumMap e₁
          ((Equiv.subtypeEquivRight fun _ => mem_compl.symm).toEmbedding.trans e₂))).trans
        (finSumFinEquiv.toEmbedding.trans (Fin.castLEOrderEmb ha₁₂).toEmbedding)
    have hmk_mem (e) (i : Fin b) (hi : i ∈ B₁) : (mkG e i : ℕ) = (e.1 ⟨i, hi⟩ : ℕ) := by
      simp [mkG, Equiv.sumCompl_symm_apply_of_pos hi]
    have hmk_nmem (e) (i : Fin b) (hi : i ∉ B₁) :
        (mkG e i : ℕ) = a₁ + (e.2 ⟨i, mem_compl.2 hi⟩ : ℕ) := by
      simp [mkG, Equiv.sumCompl_symm_apply_of_neg hi, Equiv.subtypeEquivRight_apply]
    refine (Finset.card_bij (fun e _ => mkG e)
      (fun e _ => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => by
        by_cases hi : i ∈ B₁
        · exact (hmk_mem e i hi).trans_lt ((e.1 ⟨i, hi⟩).isLt.trans_le (Nat.le_add_right _ _))
        · exact (hmk_nmem e i hi).trans_lt
            (Nat.add_lt_add_left (e.2 ⟨i, mem_compl.2 hi⟩).isLt a₁)⟩,
        Finset.ext fun i => by
          simp only [part, mem_filter, mem_univ, true_and]
          by_cases hi : i ∈ B₁
          · exact iff_of_true ((hmk_mem e i hi).trans_lt (e.1 ⟨i, hi⟩).isLt) hi
          · exact iff_of_false
              (Nat.not_lt.2 ((Nat.le_add_right a₁ _).trans_eq (hmk_nmem e i hi).symm)) hi⟩)
      (fun e _ e' _ h => Prod.ext
        (Function.Embedding.ext fun ⟨i, hi⟩ => Fin.ext <| by
          rw [← hmk_mem e i hi, ← hmk_mem e' i hi, h])
        (Function.Embedding.ext fun ⟨i, hi⟩ => Fin.ext <| by
          have h1 := congrArg (fun f : Fin b ↪ Fin n => (f i : ℕ)) h
          rw [hmk_nmem e i (mem_compl.1 hi), hmk_nmem e' i (mem_compl.1 hi)] at h1
          omega))
      (fun g hg => by
        have hgood := (mem_filter.1 (mem_filter.1 hg).1).2
        have hpart := (mem_filter.1 hg).2
        have hlt {i : Fin b} (hi : i ∈ B₁) : (g i : ℕ) < a₁ :=
          (mem_filter.1 (show i ∈ part g from hpart.symm ▸ hi)).2
        have hge {i : Fin b} (hi : i ∈ B₁ᶜ) : a₁ ≤ (g i : ℕ) :=
          Nat.le_of_not_lt fun h => mem_compl.1 hi (hpart ▸ mem_filter.2 ⟨mem_univ _, h⟩)
        let e₁ : {i : Fin b // i ∈ B₁} ↪ Fin a₁ :=
          ⟨fun p => ⟨(g p.val : ℕ), hlt p.property⟩,
            fun _ _ h => Subtype.ext (g.injective (Fin.ext (congrArg (Fin.val (n := a₁)) h)))⟩
        let e₂ : {i : Fin b // i ∈ B₁ᶜ} ↪ Fin a₂ :=
          ⟨fun p => ⟨(g p.val : ℕ) - a₁,
              Nat.sub_lt_left_of_lt_add (hge p.property) (hgood p.val)⟩,
            fun p₁ p₂ h => Subtype.ext (g.injective (Fin.ext <|
              ((Nat.sub_eq_iff_eq_add (hge p₁.property)).1 (congrArg (Fin.val (n := a₂)) h)).trans
                (Nat.sub_add_cancel (hge p₂.property))))⟩
        refine ⟨(e₁, e₂), mem_univ _, Function.Embedding.ext fun i => Fin.ext ?_⟩
        by_cases hi : i ∈ B₁
        · exact hmk_mem (e₁, e₂) i hi
        · exact (hmk_nmem (e₁, e₂) i hi).trans
            (Nat.add_sub_of_le (hge (mem_compl.2 hi))))).symm
  rw [hcnt, Nat.cast_mul]
  ring

private theorem eval_twoBlockMonoPoly {n k b m r₁ r₂ : ℕ} (hk : k ≤ n) (hb : b ≤ n)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hmn : m ≤ n) (hd₁ : r₁ ∣ m) (hd₂ : r₂ ∣ (n - m))
    (x : Fin k ↪ Fin n) (v : Fin b ↪ Fin n) (idx : Fin k → Fin b)
    (hsurj : Function.Surjective idx) :
    MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)]
      (twoBlockMonoPoly n k b r₂ (fun i => (Finset.univ.filter fun j => idx j = i).card)) =
    orbitAvg (twoBlockFun n m r₁ r₂ hmn)
      (fun f => ∏ j : Fin k, if f (x j) = v (idx j) then (1 : ℝ) else 0) := by
  classical
  set c : Fin b → ℕ := fun i => (Finset.univ.filter fun j : Fin k => idx j = i).card
  have hc : ∀ i : Fin b, 1 ≤ c i := fun i => by
    obtain ⟨j, rfl⟩ := hsurj i
    exact Finset.card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  set a₁ := m / r₁
  set a₂ := (n - m) / r₂
  have ha₁₂ : a₁ + a₂ ≤ n := by
    have h1 : a₁ ≤ m := Nat.div_le_self m r₁
    have h2 : a₂ ≤ n - m := Nat.div_le_self (n - m) r₂
    omega
  rw [orbitAvg_indicator_embedding hk hb x v idx (twoBlockFun n m r₁ r₂ hmn)]
  have heval_poly : MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] (twoBlockMonoPoly n k b r₂ c) =
      (1 / ((n.descFactorial b : ℝ) * (n.descFactorial k : ℝ))) *
        ∑ B₁ : Finset (Fin b),
          (((a₁.descFactorial B₁.card : ℝ) * ∏ i ∈ B₁, (r₁.descFactorial (c i) : ℝ)) *
            ((a₂.descFactorial B₁ᶜ.card : ℝ) * ∏ i ∈ B₁ᶜ, (r₂.descFactorial (c i) : ℝ))) := by
    unfold twoBlockMonoPoly
    simp only [map_mul, MvPolynomial.eval_C, map_sum, map_prod, map_sub, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    refine sum_congr rfl fun B₁ _ => ?_
    rw [descFactorial_mul_prod_eq B₁ c (fun i _ => hc i) m r₁ hr₁ hd₁,
      descFactorial_mul_prod_eq B₁ᶜ c (fun i _ => hc i) (n - m) r₂ hr₂ hd₂]
    congr 2
    refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_sub hmn, Nat.cast_mul]
  rw [heval_poly, ← sum_embed_twoBlock_eq ha₁₂ c]
  congr 1
  refine sum_congr rfl fun g _ => prod_congr rfl fun i _ => ?_
  rw [card_fiber_twoBlockFun hr₁ hr₂ hmn hd₁ hd₂]
  split_ifs
  · rfl
  · rfl
  · have hci := hc i
    have hzero : (0 : ℕ).descFactorial (c i) = 0 := by
      cases h : c i with
      | zero => omega
      | succ _ => simp [Nat.descFactorial_succ]
    change (0 : ℝ) = ((0 : ℕ).descFactorial (c i) : ℝ)
    simp [hzero]

private theorem exists_bivariate_poly_compat {n d r₂ : ℕ} (hdn : d ≤ n) (hr₂ : 0 < r₂)
    (xs ys : Fin d → Fin n) (hcompat : ∀ j₁ j₂ : Fin d, xs j₁ = xs j₂ → ys j₁ = ys j₂) :
    ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ d ∧
      ∀ (m r₁ : ℕ) (_hr₁ : 0 < r₁) (hmn : m ≤ n), r₁ ∣ m → r₂ ∣ (n - m) →
        MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] q =
          orbitAvg (twoBlockFun n m r₁ r₂ hmn)
            (fun f => ∏ j : Fin d, if f (xs j) = ys j then (1 : ℝ) else 0) := by
  classical
  let imX : Finset (Fin n) := Finset.univ.image xs
  let k : ℕ := imX.card
  have hk_le : k ≤ d := Finset.card_image_le.trans (by simp)
  have hkn : k ≤ n := hk_le.trans hdn
  let eX : Fin k ≃ {z : Fin n // z ∈ imX} := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let x : Fin k ↪ Fin n := ⟨fun j => (eX j).val, fun _ _ h => eX.injective (Subtype.ext h)⟩
  have hexJ : ∀ j : Fin k, ∃ j₀ : Fin d, xs j₀ = x j := fun j => by
    obtain ⟨j₀, -, hj₀⟩ := mem_image.1 (eX j).property
    exact ⟨j₀, hj₀⟩
  choose preX hpreX using hexJ
  let y' : Fin k → Fin n := fun j => ys (preX j)
  let imY : Finset (Fin n) := Finset.univ.image y'
  let b : ℕ := imY.card
  have hbn : b ≤ n := (Finset.card_image_le.trans (by simp)).trans hkn
  let eY : Fin b ≃ {z : Fin n // z ∈ imY} := (Fintype.equivFinOfCardEq (by simp [b])).symm
  let v : Fin b ↪ Fin n := ⟨fun i => (eY i).val, fun _ _ h => eY.injective (Subtype.ext h)⟩
  let idx : Fin k → Fin b := fun j => eY.symm ⟨y' j, mem_image_of_mem y' (mem_univ j)⟩
  have hidx_eq : ∀ j : Fin k, v (idx j) = y' j := fun j => by
    change (eY (eY.symm ⟨y' j, mem_image_of_mem y' (mem_univ j)⟩)).val = y' j
    rw [Equiv.apply_symm_apply]
  have hsurj : Function.Surjective idx := fun i => by
    obtain ⟨j, -, hj⟩ := mem_image.1 (eY i).property
    refine ⟨j, eY.injective (Subtype.ext ?_)⟩
    simp [idx, hj]
  have hind_eq : ∀ f : Fin n → Fin n,
      (∏ j : Fin d, if f (xs j) = ys j then (1 : ℝ) else 0) =
      (∏ j : Fin k, if f (x j) = v (idx j) then (1 : ℝ) else 0) := by
    intro f
    have hiff : (∀ j : Fin d, f (xs j) = ys j) ↔ (∀ j : Fin k, f (x j) = v (idx j)) := by
      refine ⟨fun h j => by rw [hidx_eq j, ← hpreX j]; exact h (preX j), fun h j₀ => ?_⟩
      let j : Fin k := eX.symm ⟨xs j₀, mem_image_of_mem xs (mem_univ j₀)⟩
      have hxj : x j = xs j₀ := by
        change (eX (eX.symm ⟨xs j₀, mem_image_of_mem xs (mem_univ j₀)⟩)).val = xs j₀
        rw [Equiv.apply_symm_apply]
      have hj := h j
      rw [hxj, hidx_eq j] at hj
      exact hj.trans (hcompat (preX j) j₀ ((hpreX j).trans hxj))
    simp_rw [Finset.prod_boole, mem_univ, true_implies, hiff]
  let c : Fin b → ℕ := fun i => (Finset.univ.filter fun j : Fin k => idx j = i).card
  have hc : ∀ i, 1 ≤ c i := fun i => by
    obtain ⟨j, rfl⟩ := hsurj i
    exact Finset.card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have hsumc : ∑ i : Fin b, c i = k := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin b))) (f := idx) (fun _ _ => mem_univ _)
    simpa [c] using h1.symm
  refine ⟨twoBlockMonoPoly n k b r₂ c,
    (totalDegree_twoBlockMonoPoly_le hc hsumc).trans hk_le,
    fun m r₁ hr₁ hmn hd₁ hd₂ => ?_⟩
  rw [eval_twoBlockMonoPoly hkn hbn hr₁ hr₂ hmn hd₁ hd₂ x v idx hsurj]
  exact congrArg (orbitAvg _) (funext fun f => (hind_eq f).symm)

private theorem exists_bivariate_poly_monomial {n d r₂ : ℕ} (hdn : d ≤ n) (hr₂ : 0 < r₂)
    (u : (Fin d → Fin n) × (Fin d → Fin n)) :
    ∃ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ d ∧
      ∀ (m r₁ : ℕ) (_hr₁ : 0 < r₁) (hmn : m ≤ n), r₁ ∣ m → r₂ ∣ (n - m) →
        MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] q =
          orbitAvg (twoBlockFun n m r₁ r₂ hmn)
            (fun f => ∏ j : Fin d, if f (u.1 j) = u.2 j then (1 : ℝ) else 0) := by
  rcases u with ⟨xs, ys⟩
  by_cases hcompat : ∀ j₁ j₂ : Fin d, xs j₁ = xs j₂ → ys j₁ = ys j₂
  · exact exists_bivariate_poly_compat hdn hr₂ xs ys hcompat
  · push Not at hcompat
    obtain ⟨j₁, j₂, hx, hy⟩ := hcompat
    refine ⟨0, by simp, fun m r₁ _ hmn _ _ => ?_⟩
    have hzero : ∀ f : Fin n → Fin n,
        (∏ j : Fin d, if f (xs j) = ys j then (1 : ℝ) else 0) = 0 := by
      intro f
      by_cases h1 : f (xs j₁) = ys j₁
      · have h2 : f (xs j₂) ≠ ys j₂ := by
          rw [← hx, h1]
          exact hy
        exact Finset.prod_eq_zero (mem_univ j₂) (by simp [h2])
      · exact Finset.prod_eq_zero (mem_univ j₁) (by simp [h1])
    simp only [map_zero, orbitAvg, hzero, Finset.sum_const_zero, mul_zero]

private theorem exists_bivariate_poly_isIndPoly {n d r₂ : ℕ}
    {P : (Fin n → Fin n) → ℝ} (hP_poly : IsIndPolyMap d P) (hdn : d ≤ n) (hr₂ : 0 < r₂) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ d ∧
      ∀ (m r₁ : ℕ) (_hr₁ : 0 < r₁) (hmn : m ≤ n), r₁ ∣ m → r₂ ∣ (n - m) →
        MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] Q =
          orbitAvg (twoBlockFun n m r₁ r₂ hmn) P := by
  classical
  obtain ⟨coeff, hP⟩ := hP_poly
  choose q hq_deg hq_eval using fun u => exists_bivariate_poly_monomial hdn hr₂ u
  refine ⟨∑ u, MvPolynomial.C (coeff u) * q u, ?_, fun m r₁ hr₁ hmn hd₁ hd₂ => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun u _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hq_deg u
  · simp only [map_sum, map_mul, MvPolynomial.eval_C]
    have hq_ev : ∀ u, MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] (q u) =
        orbitAvg (twoBlockFun n m r₁ r₂ hmn)
          (fun f => ∏ j : Fin d, if f (u.1 j) = u.2 j then (1 : ℝ) else 0) :=
      fun u => hq_eval u m r₁ hr₁ hmn hd₁ hd₂
    sum_ring [hq_ev, orbitAvg, hP]

/-! ### Univariate slices of bivariate polynomials and unified `n ≤ 9600 d³` bound -/

private theorem natDegree_aeval_linear_le {d : ℕ} (Q : MvPolynomial (Fin 2) ℝ)
    (hQ : Q.totalDegree ≤ d) (a₀ b₀ a₁ b₁ : ℝ) :
    (MvPolynomial.aeval
      ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
        Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁] Q).natDegree ≤ d := by
  classical
  have hlin : ∀ i : Fin 2,
      (![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
         Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁] i).natDegree ≤ 1 := by
    intro i
    fin_cases i <;> (dsimp; rw [← pow_one Polynomial.X]; compute_degree!)
  rw [MvPolynomial.as_sum Q, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs => ?_)
  dsimp only [Function.comp]
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [map_finsuppProd, Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hsup : ∑ i ∈ s.support,
      ((MvPolynomial.aeval ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
        Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁])
          (MvPolynomial.X (R := ℝ) i ^ s i)).natDegree ≤
      ∑ i ∈ s.support, s i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_pow, MvPolynomial.aeval_X]
    have hpow := Polynomial.natDegree_pow_le
      (p := ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
              Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁] i) (n := s i)
    exact hpow.trans (by simpa using Nat.mul_le_mul_left (s i) (hlin i))
  have hsle : s.sum (fun _ e => e) ≤ Q.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hs
  exact hsup.trans (hsle.trans hQ)

private theorem eval_aeval_linear (Q : MvPolynomial (Fin 2) ℝ) (a₀ b₀ a₁ b₁ x : ℝ) :
    (MvPolynomial.aeval
      ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
        Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁] Q).eval x =
    MvPolynomial.eval ![a₀ * x + b₀, a₁ * x + b₁] Q := by
  have h := MvPolynomial.comp_aeval_apply (Polynomial.aeval x)
    (f := ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
            Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁]) Q
  have h1 : (Polynomial.aeval x)
      ((MvPolynomial.aeval ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
        Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁]) Q) =
      (MvPolynomial.aeval ![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
        Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁] Q).eval x := rfl
  rw [← h1, h, MvPolynomial.aeval_eq_eval]
  have hvec : (fun i : Fin 2 => (Polynomial.aeval x)
      (![Polynomial.C a₀ * Polynomial.X + Polynomial.C b₀,
        Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁] i)) =
      ![a₀ * x + b₀, a₁ * x + b₁] := by
    ext i
    fin_cases i <;> simp
  rw [hvec]

private theorem eval_slice_mem_Icc_of_bivariate_grid {n d s mstar r : ℕ}
    {Q : MvPolynomial (Fin 2) ℝ} (hQ : Q.totalDegree ≤ d) (hd : 0 < d)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (hm1 : 7 * n ≤ 16 * mstar) (hm2 : 16 * mstar ≤ 9 * n)
    (hr1 : 1 ≤ r) (hrR : r ≤ n / (640 * d))
    (hgrid : ∀ r' j : ℕ, 1 ≤ r' → j * (s * r') ≤ n →
      MvPolynomial.eval ![(j * (s * r') : ℝ), (r' : ℝ)] Q ∈ Set.Icc (0 : ℝ) 1) :
    MvPolynomial.eval ![(mstar : ℝ), (r : ℝ)] Q ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2) := by
  set stepR := s * r
  have hstep_pos : 0 < stepR := Nat.mul_pos (by omega) (by omega)
  have hstep_le : stepR * (320 * d) ≤ n := by
    have h1 : (n / (640 * d)) * (640 * d) ≤ n := Nat.div_mul_le_self n (640 * d)
    have h2 : stepR ≤ 2 * (n / (640 * d)) := Nat.mul_le_mul hs2 hrR
    nlinarith
  set Nr : ℕ := n / stepR
  have hNr_ge : 320 * d ≤ Nr := (Nat.le_div_iff_mul_le hstep_pos).2 (by nlinarith)
  let p : Polynomial ℝ :=
    MvPolynomial.aeval
      ![Polynomial.C (stepR : ℝ) * Polynomial.X + Polynomial.C (0 : ℝ),
        Polynomial.C (0 : ℝ) * Polynomial.X + Polynomial.C (r : ℝ)] Q -
    Polynomial.C (1 / 2 : ℝ)
  have hp_deg : p.natDegree ≤ d :=
    Polynomial.natDegree_sub_C.le.trans (natDegree_aeval_linear_le Q hQ stepR 0 0 r)
  have hp_eval : ∀ y : ℝ, p.eval y =
      MvPolynomial.eval ![(y * (stepR : ℝ)), (r : ℝ)] Q - 1 / 2 := by
    intro y
    simp only [p, Polynomial.eval_sub, Polynomial.eval_C]
    congr 1
    simpa [mul_comm] using eval_aeval_linear Q stepR 0 0 r y
  have hp_grid : ∀ j : ℕ, j ≤ Nr → |p.eval (j : ℝ)| ≤ 1 / 2 := by
    intro j hj
    rw [hp_eval]
    have hjstep : j * stepR ≤ n :=
      (Nat.mul_le_mul_right stepR hj).trans (Nat.div_mul_le_self n stepR)
    have hmem := hgrid r j hr1 hjstep
    have heq : ![(j : ℝ) * (stepR : ℝ), (r : ℝ)] = ![(j * (s * r) : ℝ), (r : ℝ)] := by
      ext i
      fin_cases i <;> simp [stepR, Nat.cast_mul]
    rw [heq]
    exact abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  set x₀ : ℝ := (mstar : ℝ) / (stepR : ℝ)
  have hstepR_pos : (0 : ℝ) < stepR := by exact_mod_cast hstep_pos
  have hx₀_Icc : x₀ ∈ Set.Icc ((Nr : ℝ) / 4) (3 * (Nr : ℝ) / 4) := by
    have hNr_le : Nr * stepR ≤ n := Nat.div_mul_le_self n stepR
    have hNr_gt : n < (Nr + 1) * stepR := by
      rw [Nat.succ_mul]
      exact Nat.lt_div_mul_add hstep_pos
    have hstep_small : 320 * stepR ≤ n := by nlinarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hstepR_pos]
      cast_nlinarith [hNr_le, hm1]
    · rw [div_le_div_iff₀ hstepR_pos (by norm_num)]
      cast_nlinarith [hNr_gt, hstep_small, hm2]
  have hint := Polynomial.abs_eval_le_two_mul_of_forall_nat_interior
    hp_deg hNr_ge hp_grid hx₀_Icc
  rw [hp_eval, div_mul_cancel₀ _ hstepR_pos.ne'] at hint
  have hle := abs_le.1 hint
  exact ⟨by linarith, by linarith⟩

private theorem le_mul_cube_of_bivariate_gap {n d s mstar : ℕ} {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : Q.totalDegree ≤ d) (hd : 0 < d) (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hm1 : 7 * n ≤ 16 * mstar) (hm2 : 16 * mstar ≤ 9 * n)
    (hgrid : ∀ r j : ℕ, 1 ≤ r → j * (s * r) ≤ n →
      MvPolynomial.eval ![(j * (s * r) : ℝ), (r : ℝ)] Q ∈ Set.Icc (0 : ℝ) 1)
    (hgap : (1 / 6 : ℝ) ≤
      |MvPolynomial.eval ![(mstar : ℝ), 2] Q - MvPolynomial.eval ![(mstar : ℝ), 1] Q|) :
    n ≤ 9600 * d ^ 3 := by
  set R : ℕ := n / (640 * d)
  by_cases hR2 : R < 2
  · have hnd : n < 1280 * d := by
      have hlt : n < (R + 1) * (640 * d) := by
        rw [Nat.succ_mul]
        exact Nat.lt_div_mul_add (show 0 < 640 * d by omega)
      have hmul : (R + 1) * (640 * d) ≤ 2 * (640 * d) := Nat.mul_le_mul_right _ hR2
      omega
    have hd1 : d ≤ d ^ 3 := by
      have hsq : 1 ≤ d * d := Nat.mul_pos hd hd
      calc d = d * 1 := by ring
        _ ≤ d * (d * d) := Nat.mul_le_mul_left d hsq
        _ = d ^ 3 := by ring
    omega
  · push Not at hR2
    let h : Polynomial ℝ :=
      MvPolynomial.aeval
        ![Polynomial.C (0 : ℝ) * Polynomial.X + Polynomial.C (mstar : ℝ),
          Polynomial.C (1 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ)] Q
    have hh_deg : h.natDegree ≤ d := natDegree_aeval_linear_le Q hQ 0 mstar 1 1
    have hh_eval : ∀ x : ℝ, h.eval x = MvPolynomial.eval ![(mstar : ℝ), x + 1] Q := fun x => by
      simpa [h] using eval_aeval_linear Q 0 mstar 1 1 x
    have hh_grid : ∀ k : ℕ, k ≤ R - 1 → h.eval (k : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2) := by
      intro k hk
      rw [hh_eval]
      have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by simp
      rw [hcast]
      exact eval_slice_mem_Icc_of_bivariate_grid hQ hd hs1 hs2 hm1 hm2 (by omega) (by omega) hgrid
    have hdiff : (1 / 6 : ℝ) ≤ |h.eval 1 - h.eval 0| := by
      rw [hh_eval 1, hh_eval 0]
      norm_num
      exact hgap
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun z => h.eval z)
      (fun z => (Polynomial.derivative h).eval z) (by norm_num : (0 : ℝ) < 1)
      h.continuous.continuousOn (fun z _ => h.hasDerivAt z)
    have hderiv_ge : (1 / 6 : ℝ) ≤ |(Polynomial.derivative h).eval ξ| := by
      rw [hξ_eq]
      simpa using hdiff
    have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) (R - 1 : ℕ) := by
      have h1le : (1 : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ R - 1)
      exact ⟨hξ_mem.1.le, hξ_mem.2.le.trans h1le⟩
    have hns := Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative hh_deg
      (show 0 < R - 1 by omega) hh_grid hξ_Icc (by norm_num : (0 : ℝ) ≤ 1 / 6) hderiv_ge
    have hR_le : ((R - 1 : ℕ) : ℝ) ≤ 13 * (d : ℝ) ^ 2 := by nlinarith
    have hR_nat : R - 1 ≤ 13 * d ^ 2 := by exact_mod_cast hR_le
    have hR_bound : R ≤ 13 * d ^ 2 + 1 := by omega
    have hdiv_lt : n < (R + 1) * (640 * d) := by
      rw [Nat.succ_mul]
      exact Nat.lt_div_mul_add (show 0 < 640 * d by omega)
    nlinarith

/-! ### Main theorems: polynomial and quantum query `Ω(n^{1/3})` lower bounds for Collision -/

private theorem collision_isIndPoly_pos_deg {n d : ℕ} (hd2_n : 2 ∣ n)
    {P : (Fin n → Fin n) → ℝ} (hP_poly : IsIndPolyMap d P) {a b : ℝ} (hab : a + 1 / 3 ≤ b)
    (h1 : ∀ f : Fin n → Fin n, Function.Injective f → P f ≤ a)
    (h2 : ∀ f : Fin n → Fin n, IsTwoToOne f → b ≤ P f) : 0 < d := by
  by_contra hd0
  have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
  subst hd_eq
  obtain ⟨c, hc⟩ := hP_poly
  have hconst : ∀ f₁ f₂ : Fin n → Fin n, P f₁ = P f₂ := fun f₁ f₂ => by
    rw [hc f₁, hc f₂]
    exact sum_congr rfl fun _ _ => by simp
  have hp1 := h1 _ (isOneToOne_twoBlockFun (Nat.zero_le n))
  have hp2 := h2 _ (isTwoToOne_twoBlockFun (Nat.zero_le n) (dvd_zero 2) (by simpa using hd2_n))
  rw [hconst _ (twoBlockFun n 0 1 1 (Nat.zero_le n))] at hp2
  linarith

private theorem eval_bivariate_grid_mem_Icc {n s : ℕ} (hsn : s ∣ n)
    {P : (Fin n → Fin n) → ℝ} (hP_Icc : ∀ f, P f ∈ Set.Icc (0 : ℝ) 1)
    {Q : MvPolynomial (Fin 2) ℝ}
    (hQ_eval : ∀ (m r₁ : ℕ) (_hr₁ : 0 < r₁) (hmn : m ≤ n), r₁ ∣ m → s ∣ (n - m) →
      MvPolynomial.eval ![(m : ℝ), (r₁ : ℝ)] Q =
        orbitAvg (twoBlockFun n m r₁ s hmn) P) :
    ∀ r j : ℕ, 1 ≤ r → j * (s * r) ≤ n →
      MvPolynomial.eval ![(j * (s * r) : ℝ), (r : ℝ)] Q ∈ Set.Icc (0 : ℝ) 1 := by
  intro r j hr hj
  have hd_r : r ∣ j * (s * r) := ⟨j * s, by ring⟩
  have hd_s : s ∣ (n - j * (s * r)) := Nat.dvd_sub hsn ⟨j * r, by ring⟩
  have hvec : ![(j : ℝ) * ((s : ℕ) * (r : ℝ)), (r : ℝ)] =
      ![((j * (s * r) : ℕ) : ℝ), (r : ℝ)] := by
    ext i
    fin_cases i <;> simp
  rw [hvec, hQ_eval (j * (s * r)) r hr hj hd_r hd_s]
  exact orbitAvg_mem_Icc _ P hP_Icc

/-- **Polynomial Collision lower bound** [AaronsonShi2004], [Kutin2005]: for every even `n`, any
`[0, 1]`-bounded degree-`d` indicator-product polynomial `P : (Fin n → Fin n) → ℝ` that separates
`1`-to-`1` functions (`P f ≤ a`) from `2`-to-`1` functions (`b ≤ P f`) with gap `a + 1 / 3 ≤ b`
satisfies `n ≤ 9600 * d ^ 3`. -/
theorem collision_isIndPoly_lower_bound {n d : ℕ} (hn_even : Even n)
    {P : (Fin n → Fin n) → ℝ} (hP_poly : IsIndPolyMap d P)
    (hP_Icc : ∀ f, P f ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℝ} (hab : a + 1 / 3 ≤ b)
    (h1 : ∀ f : Fin n → Fin n, Function.Injective f → P f ≤ a)
    (h2 : ∀ f : Fin n → Fin n, IsTwoToOne f → b ≤ P f) :
    n ≤ 9600 * d ^ 3 := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact Nat.zero_le _
  have hd2_n : 2 ∣ n := even_iff_two_dvd.1 hn_even
  have hd_pos : 0 < d := collision_isIndPoly_pos_deg hd2_n hP_poly hab h1 h2
  by_cases hn_small : n ≤ 9600
  · have : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d hd_pos
    omega
  push Not at hn_small
  by_cases hdn : d ≤ n
  · obtain ⟨Q₁, hQ₁_deg, hQ₁_eval⟩ :=
      exists_bivariate_poly_isIndPoly (r₂ := 1) hP_poly hdn Nat.one_pos
    obtain ⟨Q₂, hQ₂_deg, hQ₂_eval⟩ :=
      exists_bivariate_poly_isIndPoly (r₂ := 2) hP_poly hdn (by norm_num)
    set m₁ : ℕ := 2 * (n / 4)
    set m₂ : ℕ := n - m₁
    have hm₁_le : m₁ ≤ n := by omega
    have hm₁_dvd : 2 ∣ m₁ := dvd_mul_right 2 _
    have hm₂_dvd : 2 ∣ m₂ := Nat.dvd_sub hd2_n hm₁_dvd
    have hbridge : MvPolynomial.eval ![(m₁ : ℝ), 2] Q₁ = MvPolynomial.eval ![(m₂ : ℝ), 1] Q₂ := by
      have hL := hQ₁_eval m₁ 2 (by norm_num) hm₁_le hm₁_dvd (one_dvd _)
      have hR := hQ₂_eval m₂ 1 Nat.one_pos (Nat.sub_le n m₁) (one_dvd _)
        (by simpa [m₂, Nat.sub_sub_self hm₁_le] using hm₁_dvd)
      norm_num at hL hR
      rw [hL, hR]
      exact orbitAvg_twoBlockFun_bridge hm₁_le hm₁_dvd P
    have hQ₁_one : MvPolynomial.eval ![(m₁ : ℝ), 1] Q₁ ≤ a := by
      have hev := hQ₁_eval m₁ 1 Nat.one_pos hm₁_le (one_dvd _) (one_dvd _)
      norm_num at hev
      rw [hev]
      exact orbitAvg_le_of_forall _ P fun π σ =>
        h1 _ (σ.injective.comp ((isOneToOne_twoBlockFun hm₁_le).comp π.injective))
    have hQ₂_two : b ≤ MvPolynomial.eval ![(m₂ : ℝ), 2] Q₂ := by
      have hev := hQ₂_eval m₂ 2 (by norm_num) (Nat.sub_le n m₁) hm₂_dvd
        (by simpa [m₂, Nat.sub_sub_self hm₁_le] using hm₁_dvd)
      norm_num at hev
      rw [hev]
      exact le_orbitAvg_of_forall _ P fun π σ => h2 _ (isTwoToOne_comp_perm
        (isTwoToOne_twoBlockFun (Nat.sub_le n m₁) hm₂_dvd
          (by simpa [m₂, Nat.sub_sub_self hm₁_le] using hm₁_dvd)) π σ)
    by_cases hα : (a + b) / 2 ≤ MvPolynomial.eval ![(m₁ : ℝ), 2] Q₁
    · refine le_mul_cube_of_bivariate_gap (s := 1) (mstar := m₁) hQ₁_deg hd_pos
        le_rfl (by omega) (by omega) (by omega)
        (eval_bivariate_grid_mem_Icc (one_dvd n) hP_Icc hQ₁_eval) ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    · push Not at hα
      refine le_mul_cube_of_bivariate_gap (s := 2) (mstar := m₂) hQ₂_deg hd_pos
        (by omega) le_rfl (by omega) (by omega)
        (eval_bivariate_grid_mem_Icc hd2_n hP_Icc hQ₂_eval) ?_
      rw [abs_of_nonneg (by linarith [hbridge])]
      linarith [hbridge]
  · push Not at hdn
    have : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd_pos
    nlinarith

/-- **Quantum query lower bound for Collision** [Aaronson2002Collision], [AaronsonShi2004],
[Kutin2005]: for every even `n` and every per-symbol oracle unitary family `step`, any `T`-query
quantum value-query algorithm that accepts every `2`-to-`1` function `f : Fin n → Fin n` with
probability at least `2 / 3` and every `1`-to-`1` function with probability at most `1 / 3`
satisfies `n ≤ 76800 * T ^ 3` (`T = Ω(n^{1/3})`). -/
theorem collision_query_lower_bound {n : ℕ} (hn_even : Even n)
    {V W : Type*} [Fintype V] [Fintype W]
    (step : Fin n → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin n × V × W))
    (h1 : ∀ f : Fin n → Fin n, Function.Injective f →
      measureProb (runValue step U ψ₀ f T) S ≤ 1 / 3)
    (h2 : ∀ f : Fin n → Fin n, IsTwoToOne f → 2 / 3 ≤ measureProb (runValue step U ψ₀ f T) S) :
    n ≤ 76800 * T ^ 3 := by
  have hP_poly := measureProb_runValue_eq_sum_indProd step U ψ₀ T S
  have hP_Icc : ∀ f : Fin n → Fin n,
      measureProb (runValue step U ψ₀ f T) S ∈ Set.Icc (0 : ℝ) 1 := fun f => by
    refine ⟨measureProb_nonneg _ S, ?_⟩
    have hle := measureProb_le_measureProb_univ (runValue step U ψ₀ f T) S
    rw [measureProb_univ, norm_runValue, hψ₀, one_pow] at hle
    exact hle
  have hbound := collision_isIndPoly_lower_bound hn_even hP_poly hP_Icc
    (a := 1 / 3) (b := 2 / 3) (by norm_num) h1 h2
  linarith

/-- Readout (`Cslib.Quantum.measureOut`) form of `Cslib.Quantum.collision_query_lower_bound`. -/
theorem collision_query_lower_bound_measureOut {n : ℕ} (hn_even : Even n)
    {V W : Type*} [Fintype V] [Fintype W]
    (step : Fin n → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin n) V W →ₗᵢ[ℂ] ValueState (Fin n) V W)
    {ψ₀ : ValueState (Fin n) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (out : Fin n × V × W → Bool)
    (h1 : ∀ f : Fin n → Fin n, Function.Injective f →
      measureOut (runValue step U ψ₀ f T) (by rw [norm_runValue, hψ₀]) out true ≤
        ENNReal.ofReal (1 / 3))
    (h2 : ∀ f : Fin n → Fin n, IsTwoToOne f →
      ENNReal.ofReal (2 / 3) ≤
        measureOut (runValue step U ψ₀ f T) (by rw [norm_runValue, hψ₀]) out true) :
    n ≤ 76800 * T ^ 3 := by
  let S : Finset (Fin n × V × W) := Finset.univ.filter fun p => out p = true
  have hS : ({a | out a = true} : Finset _) = S := by ext; simp [S]
  refine collision_query_lower_bound hn_even step U hψ₀ T S (fun f hf => ?_) (fun f hf => ?_)
  · have hm := h1 f hf
    rw [measureOut_eq_ofReal_measureProb, hS] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hm
  · have hm := h2 f hf
    rw [measureOut_eq_ofReal_measureProb, hS] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (measureProb_nonneg _ S)).1 hm

/-! ### Exact `SZK` (`StatisticalDifference`) statistical distance witness for Collision -/

/-- On any injective (`1`-to-`1`) function `f : Fin n → Fin n` (`[NeZero n]`), the `2`-sample
output distribution `(f(U₁), f(U₂))` has canonical statistical distance `0` from the uniform
distribution on `Fin n × Fin n` (witnessing the NO-side `≤ 1 / 3` of
`StatisticalDifference (2 / 3) (1 / 3)` [SahaiVadhan2003]). -/
theorem collision_tv_dist_oneToOne {n : ℕ} [NeZero n] {f : Fin n → Fin n}
    (hf : Function.Injective f) :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f))
      (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)) = 0 := by
  have hbij : Function.Bijective (Prod.map f f) :=
    ⟨hf.prodMap hf, (Finite.injective_iff_surjective.1 hf).prodMap
      (Finite.injective_iff_surjective.1 hf)⟩
  let e : (Fin n × Fin n) ≃ (Fin n × Fin n) := Equiv.ofBijective (Prod.map f f) hbij
  have heq : (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f) =
      Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  rw [heq, dist_self]

private theorem isTwoToOne_card_fiber_prod {n : ℕ} {f : Fin n → Fin n} (hf : IsTwoToOne f)
    (y : Fin n × Fin n) :
    (Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = y).card =
      if y ∈ Finset.univ.image f ×ˢ Finset.univ.image f then 4 else 0 := by
  classical
  have hfib : ∀ z : Fin n,
      (Finset.univ.filter fun x : Fin n => f x = z).card =
        if z ∈ Finset.univ.image f then 2 else 0 := by
    intro z
    split_ifs with hz
    · obtain ⟨x, -, rfl⟩ := mem_image.1 hz
      exact isTwoToOne_card_fiber hf x
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hfx
      exact hz (mem_image.2 ⟨x, mem_univ x, hfx⟩)
  rcases y with ⟨y₁, y₂⟩
  have heq : (Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = (y₁, y₂)) =
      (Finset.univ.filter fun x₁ : Fin n => f x₁ = y₁) ×ˢ
      (Finset.univ.filter fun x₂ : Fin n => f x₂ = y₂) := by
    ext ⟨x₁, x₂⟩
    simp
  rw [heq, card_product, hfib y₁, hfib y₂]
  by_cases h1 : y₁ ∈ Finset.univ.image f <;> by_cases h2 : y₂ ∈ Finset.univ.image f <;>
    simp [h1, h2]

private theorem uniformOfFintype_map_prod_toReal {n : ℕ} [NeZero n] (f : Fin n → Fin n)
    (y : Fin n × Fin n) :
    (((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f) y).toReal) =
      (((Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = y).card : ℝ) /
        ((n : ℝ) ^ 2)) := by
  classical
  rw [PMF.map_apply, tsum_fintype (L := SummationFilter.unconditional _)]
  have hsum : (∑ x : Fin n × Fin n,
        if y = Prod.map f f x then
          Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) x
        else 0) =
      ((Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = y).card : ENNReal) *
        (((n * n : ℕ) : ENNReal)⁻¹) := by
    have hite : ∀ x : Fin n × Fin n,
        (if y = Prod.map f f x then
          Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) x else 0) =
        if (f x.1, f x.2) = y then (((n * n : ℕ) : ENNReal)⁻¹) else 0 := by
      intro ⟨x₁, x₂⟩
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
        Fintype.card_fin, Prod.map_apply, eq_comm]
    simp_rw [hite]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  trans (((Finset.univ.filter fun x : Fin n × Fin n => (f x.1, f x.2) = y).card : ENNReal) *
      (((n * n : ℕ) : ENNReal)⁻¹)).toReal
  · congr 1
    refine (Finset.sum_congr rfl fun x _ => ?_).trans hsum
    by_cases h : y = Prod.map f f x <;> simp [h]
  · ennreal_to_real
    push_cast
    ring

/-- On any `2`-to-`1` function `f : Fin n → Fin n` (`[NeZero n]`), the `2`-sample output
distribution `(f(U₁), f(U₂))` has exact canonical statistical distance `3 / 4 ≥ 2 / 3` from the
uniform distribution on `Fin n × Fin n` (witnessing the YES-side `≥ 2 / 3` of
`StatisticalDifference (2 / 3) (1 / 3)` [Aaronson2002Collision], [SahaiVadhan2003]). -/
theorem collision_tv_dist_twoToOne {n : ℕ} [NeZero n] {f : Fin n → Fin n} (hf : IsTwoToOne f) :
    dist ((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f))
      (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)) = 3 / 4 := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let im : Finset (Fin n) := Finset.univ.image f
  have him : 2 * im.card = n := isTwoToOne_card_image hf
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hunif_toReal : ∀ y : Fin n × Fin n,
      (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) y).toReal = 1 / ((n : ℝ) ^ 2) := by
    intro y
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    ring
  change (∑ y : Fin n × Fin n,
      |((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f) y).toReal -
        (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) y).toReal|) / 2 = 3 / 4
  have hterm : ∀ y : Fin n × Fin n,
      |((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n)).map (Prod.map f f) y).toReal -
          (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin n) y).toReal| =
        if y ∈ im ×ˢ im then 3 / ((n : ℝ) ^ 2) else 1 / ((n : ℝ) ^ 2) := by
    intro y
    rw [uniformOfFintype_map_prod_toReal f y, hunif_toReal y, isTwoToOne_card_fiber_prod hf y]
    split_ifs
    · push_cast
      have hsub : (4 : ℝ) / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 = 3 / (n : ℝ) ^ 2 := by ring
      rw [hsub, abs_of_pos (by positivity)]
    · push_cast
      have hsub : (0 : ℝ) / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 = -(1 / (n : ℝ) ^ 2) := by ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  have hfilt1 : (Finset.univ.filter fun y : Fin n × Fin n => y ∈ im ×ˢ im) = im ×ˢ im := by
    ext y
    simp
  have hfilt2 : (Finset.univ.filter fun y : Fin n × Fin n => y ∉ im ×ˢ im) = (im ×ˢ im)ᶜ := by
    ext y
    simp
  rw [hfilt1, hfilt2, card_compl, card_product, Fintype.card_prod, Fintype.card_fin]
  have him_le : im.card * im.card ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.cast_sub him_le]
  have himR : (im.card : ℝ) = (n : ℝ) / 2 := by cast_linarith [him]
  push_cast
  rw [himR]
  field_simp
  ring

end Cslib.Quantum
