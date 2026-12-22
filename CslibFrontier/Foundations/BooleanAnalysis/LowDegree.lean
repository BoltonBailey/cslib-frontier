/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.MvPolynomial.Basic
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Low-degree functions on the Boolean cube

Reading the bits of `x : ι → Bool` as `0` and `1` in a commutative ring `R` (`BitString.bitVal`),
the monomial of a set `S` of coordinates is the function `x ↦ ∏_{i ∈ S} x i`
(`BitString.monomial`), and the functions of degree at most `D` are the `R`-linear combinations of
monomials of at most `D` coordinates (`BitString.lowDegree`). This is the degree of the multilinear
polynomial representing a function on the cube, without formal polynomials: on bits every monomial
is idempotent, so products of monomials are monomials (`BitString.monomial_mul`), products of spans
of monomials are spanned by the unions (`BitString.span_monomial_mul_le`), and degrees add under
multiplication (`BitString.mul_mem_lowDegree`). Evaluated at the bits read in `R`, Mathlib's
polynomials of total degree at most `D` give exactly the functions of degree at most `D`
(`BitString.lowDegree_eq_map_restrictTotalDegree`). Every function has degree at most the number
of coordinates (`BitString.mem_lowDegree_self`), and the functions of degree at most `D` span a
space of dimension at most the number of sets of at most `D` coordinates
(`BitString.finrank_lowDegree_le`), which is at most `(n + 1) ^ D` for `n` coordinates
(`BitString.card_filter_card_le_le_pow`).

These are the polynomials of Razborov's and Smolensky's approximation method
[Razborov1987], [Smolensky1987].

## Main definitions

* `Cslib.BitString.monomial`, `Cslib.BitString.lowDegree`.

## Main results

* `Cslib.BitString.span_monomial_mul_le`: the product of the spans of the monomials of two
  families of sets lies in the span of the monomials of their unions.
* `Cslib.BitString.mul_mem_lowDegree`: degrees add under multiplication.
* `Cslib.BitString.lowDegree_eq_map_restrictTotalDegree`: the functions of degree at most `D` are
  the evaluations at bits of the polynomials of total degree at most `D`.
* `Cslib.BitString.mem_lowDegree_self`: every function has degree at most the number of
  coordinates.
* `Cslib.BitString.finrank_lowDegree_le`: the dimension of the functions of degree at most `D`.
* `Cslib.BitString.card_filter_card_le_le_pow`: there are at most `(n + 1) ^ D` sets of at most
  `D` of `n` coordinates.
* `Cslib.BitString.card_filter_card_le_le_add_choose`: there are at most `C(n + D, D)` such sets,
  and `Cslib.BitString.card_filter_card_le_mono` shows their number is monotone in `n`; both follow
  from `Finset.card_filter_card_le_eq_sum_choose`.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

@[expose] public section

namespace Cslib.BitString

open Finset

variable (R : Type*) [CommRing R] {ι : Type*}

/-- The monomial of a set `S` of coordinates: the product of the selected bits, read in `R`. The
empty monomial is the constant `1`. -/
def monomial (S : Finset ι) (x : ι → Bool) : R :=
  ∏ i ∈ S, bitVal R (x i)

variable (ι) in
/-- The functions on the cube of degree at most `D`: the `R`-linear span of the monomials of at most
`D` coordinates. -/
def lowDegree (D : ℕ) : Submodule R ((ι → Bool) → R) :=
  Submodule.span R (monomial R '' {S | #S ≤ D})

variable {R}

/-- A monomial is `1` where all its coordinates are true and `0` elsewhere. -/
theorem monomial_apply (S : Finset ι) (x : ι → Bool) :
    monomial R S x = if ∀ i ∈ S, x i = true then 1 else 0 := by
  unfold monomial bitVal
  rw [prod_boole]

/-- The product of two monomials is the monomial of the union. -/
theorem monomial_mul [DecidableEq ι] (S T : Finset ι) :
    monomial R S * monomial R T = monomial R (S ∪ T) := by
  funext x
  simp only [Pi.mul_apply, monomial_apply, mem_union, or_imp, forall_and]
  split_ifs <;> simp_all

/-- The monomial of the empty set is the constant `1`. -/
@[simp] theorem monomial_empty : monomial R (∅ : Finset ι) = 1 :=
  funext fun _ => by simp [monomial]

/-- The monomial of a single coordinate `i` is the bit at `i`, read in `R`. -/
theorem monomial_singleton (i : ι) : monomial R {i} = fun x => bitVal R (x i) :=
  funext fun _ => by simp [monomial]

/-- The monomial of a set of at most `D` coordinates has degree at most `D`. -/
theorem monomial_mem_lowDegree {S : Finset ι} {D : ℕ} (hS : #S ≤ D) :
    monomial R S ∈ lowDegree R ι D :=
  Submodule.subset_span ⟨S, hS, rfl⟩

/-- The functions of degree at most `D` have degree at most `E` when `D ≤ E`. -/
theorem lowDegree_mono {D E : ℕ} (hDE : D ≤ E) : lowDegree R ι D ≤ lowDegree R ι E :=
  Submodule.span_mono (Set.image_mono fun _ hS => le_trans hS hDE)

/-- The constant function `1` has degree at most `D`, for every `D`. -/
theorem one_mem_lowDegree (D : ℕ) : (1 : (ι → Bool) → R) ∈ lowDegree R ι D :=
  monomial_empty (R := R) (ι := ι) ▸ monomial_mem_lowDegree (Nat.zero_le D)

/-- A constant function has degree at most `D`, for every `D`. -/
theorem const_mem_lowDegree (D : ℕ) (c : R) : (fun _ : ι → Bool => c) ∈ lowDegree R ι D :=
  (show c • (1 : (ι → Bool) → R) = fun _ => c from funext fun _ => by simp) ▸
    Submodule.smul_mem _ c (one_mem_lowDegree (R := R) (ι := ι) D)

/-- The bit at a coordinate `i`, read in `R`, has degree at most `1`. -/
theorem bitVal_mem_lowDegree (i : ι) :
    (fun x : ι → Bool => bitVal R (x i)) ∈ lowDegree R ι 1 :=
  monomial_singleton (R := R) i ▸ monomial_mem_lowDegree (by simp)

/-- Products of spans of monomials: if the union of a set in `𝒜` and a set in `ℬ` always lies in
`𝒞`, the product of the spans of the monomials of `𝒜` and of `ℬ` lies in the span of the
monomials of `𝒞`. -/
theorem span_monomial_mul_le [DecidableEq ι] {𝒜 ℬ 𝒞 : Set (Finset ι)}
    (h : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, A ∪ B ∈ 𝒞) :
    Submodule.span R (monomial R '' 𝒜) * Submodule.span R (monomial R '' ℬ) ≤
      Submodule.span R (monomial R '' 𝒞) := by
  rw [Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨A ∪ B, h A hA B hB, (monomial_mul A B).symm⟩

/-- Degrees add under multiplication. -/
theorem lowDegree_mul_le (a b : ℕ) :
    lowDegree R ι a * lowDegree R ι b ≤ lowDegree R ι (a + b) := by
  classical
  exact span_monomial_mul_le fun S hS T hT => (card_union_le S T).trans (Nat.add_le_add hS hT)

/-- The product of functions of degrees at most `a` and `b` has degree at most `a + b`. -/
theorem mul_mem_lowDegree {a b : ℕ} {f g : (ι → Bool) → R} (hf : f ∈ lowDegree R ι a)
    (hg : g ∈ lowDegree R ι b) : f * g ∈ lowDegree R ι (a + b) :=
  lowDegree_mul_le a b (Submodule.mul_mem_mul hf hg)

/-- The `k`-th power of a function of degree at most `a` has degree at most `k * a`. -/
theorem pow_mem_lowDegree {a : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι a) (k : ℕ) :
    f ^ k ∈ lowDegree R ι (k * a) := by
  induction k with
  | zero => simpa using one_mem_lowDegree (R := R) (ι := ι) 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_mem_lowDegree ih hf

/-- A product has degree at most the sum of the individual degree bounds. -/
theorem prod_mem_lowDegree_sum {α : Type*} (s : Finset α) {d : α → ℕ}
    {f : α → (ι → Bool) → R} (hf : ∀ i ∈ s, f i ∈ lowDegree R ι (d i)) :
    ∏ i ∈ s, f i ∈ lowDegree R ι (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_lowDegree (R := R) (ι := ι) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mul_mem_lowDegree (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- A product over `s` of functions of degree at most `a` has degree at most `#s * a`. -/
theorem prod_mem_lowDegree {α : Type*} (s : Finset α) {a : ℕ} {f : α → (ι → Bool) → R}
    (hf : ∀ i ∈ s, f i ∈ lowDegree R ι a) : ∏ i ∈ s, f i ∈ lowDegree R ι (#s * a) := by
  simpa using prod_mem_lowDegree_sum s (d := fun _ => a) hf

/-- A sum of functions of degree at most `a` has degree at most `a`. -/
theorem sum_mem_lowDegree {α : Type*} (s : Finset α) {a : ℕ} {f : α → (ι → Bool) → R}
    (hf : ∀ i ∈ s, f i ∈ lowDegree R ι a) : ∑ i ∈ s, f i ∈ lowDegree R ι a :=
  Submodule.sum_mem _ hf

/-- If `f` has degree at most `a`, so does `1 - f`. -/
theorem one_sub_mem_lowDegree {a : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι a) :
    1 - f ∈ lowDegree R ι a :=
  Submodule.sub_mem _ (one_mem_lowDegree a) hf

/-- Negating all the bits of the input preserves the degree. -/
theorem comp_not_mem_lowDegree {D : ℕ} {f : (ι → Bool) → R} (hf : f ∈ lowDegree R ι D) :
    (fun x => f fun i => !x i) ∈ lowDegree R ι D := by
  refine (Submodule.span_le.2 ?_ : lowDegree R ι D ≤
    (lowDegree R ι D).comap (LinearMap.funLeft R R fun (x : ι → Bool) i => !x i)) hf
  rintro _ ⟨S, hS, rfl⟩
  change (fun x : ι → Bool => monomial R S fun i => !x i) ∈ lowDegree R ι D
  exact (show (fun x : ι → Bool => monomial R S fun i => !x i) =
      ∏ i ∈ S, (1 - fun x : ι → Bool => bitVal R (x i)) from
    funext fun _ => by simp [monomial, Finset.prod_apply, bitVal_not]).symm ▸
    lowDegree_mono (by simpa using hS)
      (prod_mem_lowDegree S fun i _ => one_sub_mem_lowDegree (bitVal_mem_lowDegree i))

open MvPolynomial in
/-- **Low degree as total degree.** The functions of degree at most `D` are the evaluations at the
bits, read in `R`, of the multivariate polynomials of total degree at most `D`: a monomial `x^d`
evaluates to the monomial of the support of `d`, every bit being idempotent. -/
theorem lowDegree_eq_map_restrictTotalDegree (D : ℕ) :
    lowDegree R ι D = (restrictTotalDegree ι R D).map
      (aeval fun i (x : ι → Bool) => bitVal R (x i)).toLinearMap := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨S, hS, rfl⟩
    refine ⟨∏ i ∈ S, X i, (mem_restrictTotalDegree _ _ _).2 <| (totalDegree_finsetProd _ _).trans <|
      (sum_le_card_nsmul _ _ 1 fun _ _ => (totalDegree_monomial_le _ _).trans (by simp)).trans
        (by simpa using hS),
      funext fun _ => by simp [BitString.monomial, Finset.prod_apply]⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hd' : #d.support ≤ D := (card_eq_sum_ones _ ▸ sum_le_sum fun _ hi =>
      Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)).trans
        ((le_totalDegree hd).trans ((mem_restrictTotalDegree _ _ _).1 hp))
    convert Submodule.smul_mem _ (p.coeff d) (monomial_mem_lowDegree (R := R) hd') using 1
    funext x
    simp only [AlgHom.toLinearMap_apply, aeval_monomial, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul, Finsupp.prod, Finset.prod_apply, Pi.pow_apply, BitString.monomial]
    exact congrArg (p.coeff d * ·) (prod_congr rfl fun _ hi =>
      bitVal_pow _ (Finsupp.mem_support_iff.1 hi))

variable [Fintype ι]

/-- **Every function on the cube has degree at most the number of coordinates**: it is the sum,
over the points `a`, of its value at `a` times the indicator of `a`, a product of one function of
degree one per coordinate. -/
theorem mem_lowDegree_self (f : (ι → Bool) → R) : f ∈ lowDegree R ι (Fintype.card ι) := by
  classical
  have hf : f = ∑ a, f a • fun x : ι → Bool => ∏ i, if a i then bitVal R (x i)
      else 1 - bitVal R (x i) := funext fun x => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x (fun a _ hax => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hax
      rw [Finset.prod_eq_zero (mem_univ i)
        (by cases ha : a i <;> cases hx : x i <;> simp_all [bitVal]), mul_zero]) (by simp),
      Finset.prod_eq_one fun i _ => by cases x i <;> simp [bitVal], mul_one]
  rw [hf]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  simpa [card_univ, Finset.prod_fn] using prod_mem_lowDegree (R := R) (ι := ι) (a := 1) univ
    (f := fun i x => if a i then bitVal R (x i) else 1 - bitVal R (x i)) fun i _ => by
      split_ifs
      · exact bitVal_mem_lowDegree i
      · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)

/-- **The dimension of the functions of degree at most `D`** is at most the number of sets of at
most `D` coordinates. -/
theorem finrank_lowDegree_le [StrongRankCondition R] (D : ℕ) :
    Module.finrank R (lowDegree R ι D) ≤ #{S : Finset ι | #S ≤ D} := by
  classical
  rw [lowDegree, ← coe_filter_univ, ← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- There are at most `(n + 1) ^ D` sets of at most `D` of the `n` coordinates. -/
theorem card_filter_card_le_le_pow (D : ℕ) :
    #{S : Finset ι | #S ≤ D} ≤ (Fintype.card ι + 1) ^ D := by
  classical
  rw [card_filter_card_le_eq_sum_choose]
  exact Cslib.sum_range_choose_le_add_one_pow _ D

/-- Sets of at most `k` of `D` coordinates number at most `C(D + k, k)`, by Vandermonde's identity:
`C(D + k, k) = ∑_{i ≤ k} C(D, i) C(k, k - i)` and every `C(k, k - i)` is at least `1`. -/
theorem card_filter_card_le_le_add_choose (D k : ℕ) :
    #{T : Finset (Fin D) | #T ≤ k} ≤ (D + k).choose k := by
  rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin, Nat.add_choose_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => D.choose i * k.choose j) k]
  exact sum_le_sum fun i _ =>
    Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le k i))

/-- Sets of at most `k` coordinates out of `d` are no more numerous than out of `e ≥ d`. -/
theorem card_filter_card_le_mono {d e : ℕ} (hde : d ≤ e) (k : ℕ) :
    #{T : Finset (Fin d) | #T ≤ k} ≤ #{T : Finset (Fin e) | #T ≤ k} := by
  rw [card_filter_card_le_eq_sum_choose, card_filter_card_le_eq_sum_choose, Fintype.card_fin,
    Fintype.card_fin]
  exact sum_le_sum fun i _ => Nat.choose_le_choose i hde

/-- The empty set has at most `D` coordinates, so there is at least one such set. -/
theorem card_filter_card_le_pos (D : ℕ) : 0 < #{S : Finset ι | #S ≤ D} :=
  card_pos.2 ⟨∅, by simp⟩

end Cslib.BitString
