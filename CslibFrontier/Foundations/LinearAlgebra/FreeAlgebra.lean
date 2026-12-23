/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/LinearAlgebra/FreeAlgebra.lean)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Coefficients of non-commutative polynomials

The free algebra `FreeAlgebra R X` is the algebra of non-commutative polynomials in the variables
`X`. Its monomials are the words `FreeMonoid X`, which form the basis `basisFreeMonoid R X`. This
file names the coordinate of a word (`FreeAlgebra.coeff`) and proves the product rule: the
coefficient of `w` in `a * b` is a sum over the ways to split `w` into a prefix and a suffix
(`FreeAlgebra.coeff_mul`). A polynomial is *homogeneous of degree `d`* when all its words have
length `d` (`FreeAlgebra.IsHomogeneous`). Against a homogeneous left factor of degree `|u|` the
coefficients multiply: `coeff (u v) (a b) = coeff u a * coeff v b`
(`FreeAlgebra.coeff_mul_mul_of_isHomogeneous`).

`FreeMonoid.ofFn u` is the word `u 0 u 1 ⋯ u (k - 1)` of a tuple `u : Fin k → X`; every word of
length `k` has this form (`FreeMonoid.exists_ofFn_eq`), and the product of the words of a
`k`-tuple and an `m`-tuple determines both tuples (`FreeMonoid.ofFn_mul_ofFn_injective`).

## Main definitions

* `FreeAlgebra.coeff`: the coefficient of a word, as a linear map.
* `FreeAlgebra.IsHomogeneous`: homogeneity of a given degree.
* `Cslib.ForMathlib.FreeAlgebra.wordFilter`, `Cslib.ForMathlib.FreeAlgebra.homComponent`: filtering
  words and extracting homogeneous components.
* `FreeMonoid.ofFn`: the word of a tuple.

## Main results

* `FreeAlgebra.coeff_def`: `coeff` reads the coefficients of `equivMonoidAlgebraFreeMonoid`.
* `FreeAlgebra.ext_coeff`: polynomials with the same coefficients are equal.
* `FreeAlgebra.coeff_mul`: the product rule.
* `FreeAlgebra.IsHomogeneous.mul`: degrees add under multiplication.
* `FreeAlgebra.coeff_mul_mul_of_isHomogeneous`: coefficients multiply against a homogeneous left
  factor of matching degree.
* `Cslib.ForMathlib.FreeMonoid.length_pow`: length of a power of a word.
* `Cslib.ForMathlib.FreeAlgebra.coeff_wordFilter`,
  `Cslib.ForMathlib.FreeAlgebra.coeff_homComponent`,
  `Cslib.ForMathlib.FreeAlgebra.isHomogeneous_homComponent`: coefficients and homogeneity of word
  filters and homogeneous components.
* `Cslib.ForMathlib.FreeAlgebra.isHomogeneous_ι_pow`,
  `Cslib.ForMathlib.FreeAlgebra.coeff_of_pow_ι_pow`,
  `Cslib.ForMathlib.FreeAlgebra.length_le_of_coeff_mul_ne_zero`,
  `Cslib.ForMathlib.FreeAlgebra.eq_one_of_coeff_algebraMap_ne_zero`,
  `Cslib.ForMathlib.FreeAlgebra.eq_of_coeff_ι_ne_zero`: degree and support bounds on monomials
  and products.
-/

public section

namespace FreeMonoid

variable {X : Type*}

/-- The word `u 0 u 1 ⋯ u (k - 1)` of a tuple. -/
@[expose] def ofFn {k : ℕ} (u : Fin k → X) : FreeMonoid X :=
  ofList (List.ofFn u)

/-- The word of a `k`-tuple has length `k`. -/
@[simp] theorem length_ofFn {k : ℕ} (u : Fin k → X) : (ofFn u).toList.length = k :=
  List.length_ofFn

/-- The word of the empty tuple is empty. -/
@[simp] theorem ofFn_zero (u : Fin 0 → X) : ofFn u = 1 := rfl

/-- Appending a letter to a tuple appends it to the word. -/
theorem ofFn_snoc {k : ℕ} (u : Fin k → X) (x : X) :
    ofFn (Fin.snoc u x : Fin (k + 1) → X) = ofFn u * of x := by
  rw [ofFn, List.ofFn_succ', List.concat_eq_append]
  simp [ofFn]

/-- Every word of length `k` is the word of a tuple. -/
theorem exists_ofFn_eq {k : ℕ} (w : FreeMonoid X) (h : w.toList.length = k) :
    ∃ u : Fin k → X, ofFn u = w :=
  h ▸ ⟨w.toList.get, (congrArg ofList (List.ofFn_get w.toList)).trans (ofList_toList w)⟩

/-- Prepending a letter to a tuple prepends it to the word. -/
theorem ofFn_cons {k : ℕ} (x : X) (u : Fin k → X) :
    ofFn (Fin.cons x u : Fin (k + 1) → X) = of x * ofFn u := by
  simp [ofFn, List.ofFn_succ]

/-- Reversing a tuple with a prepended letter appends the letter to the reversed word. -/
theorem ofFn_cons_comp_rev {k : ℕ} (x : X) (u : Fin k → X) :
    ofFn ((Fin.cons x u : Fin (k + 1) → X) ∘ Fin.rev) = ofFn (u ∘ Fin.rev) * of x := by
  rw [← ofFn_snoc]
  exact congrArg ofFn (funext (Fin.lastCases (by simp) fun j => by simp [Fin.rev_castSucc]))

/-- A product of the words of a `k`-tuple and an `m`-tuple determines both tuples. -/
theorem ofFn_mul_ofFn_injective {k m : ℕ} {a a' : Fin k → X} {b b' : Fin m → X}
    (h : ofFn a * ofFn b = ofFn a' * ofFn b') : a = a' ∧ b = b' :=
  let ⟨h1, h2⟩ := List.append_inj (by simpa [ofFn] using congrArg toList h) (by simp)
  ⟨List.ofFn_injective h1, List.ofFn_injective h2⟩

/-- The word of a tuple determines the tuple. -/
theorem ofFn_inj {k : ℕ} {u v : Fin k → X} : ofFn u = ofFn v ↔ u = v :=
  ⟨fun h => List.ofFn_injective (congrArg toList h), fun h => h ▸ rfl⟩

/-- The product of the words of a `k`-tuple and an `m`-tuple is the word of the concatenated
`(k + m)`-tuple. -/
theorem ofFn_mul_ofFn {k m : ℕ} (a : Fin k → X) (b : Fin m → X) :
    ofFn a * ofFn b = ofFn (Fin.append a b) := by
  simp [ofFn, ← ofList_append, List.ofFn_fin_append]

/-- Renaming the letters of a word renames the entries of the tuple. -/
theorem map_ofFn {Y : Type*} (f : X → Y) {k : ℕ} (u : Fin k → X) :
    map f (ofFn u) = ofFn (f ∘ u) := by
  simp [ofFn, ← ofList_map, List.map_ofFn]

end FreeMonoid

namespace FreeAlgebra

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- The coefficient of the word `w` in `a`. -/
noncomputable def coeff (w : FreeMonoid X) : FreeAlgebra R X →ₗ[R] R :=
  (basisFreeMonoid R X).coord w

/-- `coeff` reads the coefficient through `equivMonoidAlgebraFreeMonoid`. -/
theorem coeff_def (w : FreeMonoid X) (a : FreeAlgebra R X) :
    coeff w a = (equivMonoidAlgebraFreeMonoid a).coeff w := by rfl

/-- Polynomials with the same coefficients are equal. -/
theorem ext_coeff {a b : FreeAlgebra R X} (h : ∀ w, coeff w a = coeff w b) : a = b :=
  (basisFreeMonoid R X).ext_elem h

/-- A nonzero polynomial has a word with a nonzero coefficient. -/
theorem exists_coeff_ne_zero {a : FreeAlgebra R X} (ha : a ≠ 0) : ∃ w, coeff w a ≠ 0 := by
  by_contra! h; exact ha (ext_coeff fun w => by simp [h])

/-- The basis vector of a word is its image under `ι`. -/
theorem basisFreeMonoid_apply (w : FreeMonoid X) :
    basisFreeMonoid R X w = FreeMonoid.lift (ι R) w := by
  simp [basisFreeMonoid, equivMonoidAlgebraFreeMonoid]

/-- The coefficients of a monomial. -/
theorem coeff_lift_ι (w w' : FreeMonoid X) :
    coeff w (FreeMonoid.lift (ι R) w' : FreeAlgebra R X) = Finsupp.single w' (1 : R) w := by
  rw [← basisFreeMonoid_apply, coeff, Module.Basis.coord_apply, Module.Basis.repr_self]

/-- The coefficients of a variable. -/
theorem coeff_ι (w : FreeMonoid X) (x : X) :
    coeff w (ι R x) = Finsupp.single (FreeMonoid.of x) (1 : R) w := by
  rw [← coeff_lift_ι, FreeMonoid.lift_eval_of]

/-- Renaming the variables along `f : X → Y` sends the monomial of a word `w` to the monomial of
`w.map f`. -/
theorem lift_map_monomial {Y : Type*} (f : X → Y) (w : FreeMonoid X) :
    FreeAlgebra.lift R (fun x => ι R (f x)) (FreeMonoid.lift (ι R) w) =
      FreeMonoid.lift (ι R) (FreeMonoid.map f w) :=
  DFunLike.congr_fun (FreeMonoid.hom_eq
    (f := (FreeAlgebra.lift R (fun x => ι R (f x))).toMonoidHom.comp (FreeMonoid.lift (ι R)))
    (g := (FreeMonoid.lift (ι R)).comp (FreeMonoid.map f)) fun _ => by simp) w

/-- Renaming the variables along an equivalence `e : X ≃ Y` renames the words: the coefficient of
`w.map e` in the image of `a` under the algebra map `x ↦ ι (e x)` is the coefficient of `w` in
`a`. -/
theorem coeff_lift_ι_equiv {Y : Type*} (e : X ≃ Y) (w : FreeMonoid X) (a : FreeAlgebra R X) :
    coeff (FreeMonoid.map e w) (FreeAlgebra.lift R (fun x => ι R (e x)) a) = coeff w a :=
  DFunLike.congr_fun ((basisFreeMonoid R X).ext
    (f₁ := (coeff (FreeMonoid.map e w)).comp (FreeAlgebra.lift R (fun x => ι R (e x))).toLinearMap)
    (f₂ := coeff w) fun w' => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, basisFreeMonoid_apply,
        lift_map_monomial, coeff_lift_ι]
      exact Finsupp.single_apply_left (f := FreeMonoid.map e)
        (fun _ _ h => by simpa using congrArg (FreeMonoid.map e.symm) h) _ _ _) a

/-- The coefficients of `1`. -/
theorem coeff_one (w : FreeMonoid X) :
    coeff w (1 : FreeAlgebra R X) = Finsupp.single 1 (1 : R) w := by
  simpa using coeff_lift_ι (R := R) w 1

/-- The coefficients of a scalar. -/
theorem coeff_algebraMap (w : FreeMonoid X) (r : R) :
    coeff w (algebraMap R (FreeAlgebra R X) r) = Finsupp.single 1 r w := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, coeff_one, smul_eq_mul]
  by_cases hw : w = 1 <;> simp [hw]

/-- The coefficient of a product: a sum over the splittings of the word. -/
theorem coeff_mul (w : FreeMonoid X) (a b : FreeAlgebra R X) :
    coeff w (a * b) = ∑ i ∈ Finset.range (w.toList.length + 1),
      coeff (FreeMonoid.ofList (w.toList.take i)) a *
        coeff (FreeMonoid.ofList (w.toList.drop i)) b := by
  classical
  let split (i : ℕ) : FreeMonoid X × FreeMonoid X :=
    (FreeMonoid.ofList (w.toList.take i), FreeMonoid.ofList (w.toList.drop i))
  rw [coeff_def, map_mul, MonoidAlgebra.coeff_mul_antidiag _ _ _
    ((Finset.range (w.toList.length + 1)).image split), Finset.sum_image fun i hi j hj hij => by
      have h := congrArg (fun p => p.1.toList.length) hij
      simp only [split, List.length_take, Finset.coe_range, Set.mem_Iio] at h hi hj; omega]
  · rfl
  · rintro ⟨p, q⟩
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq, split]
    exact ⟨fun ⟨i, _, h1, h2⟩ =>
        h1 ▸ h2 ▸ congrArg FreeMonoid.ofList (List.take_append_drop i w.toList),
      fun h => h ▸ ⟨p.toList.length, by rw [FreeMonoid.toList_mul, List.length_append]; omega,
        by simp, by simp⟩⟩

/-- `a` is homogeneous of degree `d`: every word with a nonzero coefficient has length `d`. -/
@[expose] def IsHomogeneous (a : FreeAlgebra R X) (d : ℕ) : Prop :=
  ∀ w : FreeMonoid X, coeff w a ≠ 0 → w.toList.length = d

/-- A homogeneous polynomial has no words of another length. -/
theorem IsHomogeneous.coeff_eq_zero {a : FreeAlgebra R X} {d : ℕ} (h : a.IsHomogeneous d)
    {w : FreeMonoid X} (hw : w.toList.length ≠ d) : coeff w a = 0 :=
  not_not.mp (mt (h w) hw)

/-- `0` is homogeneous of every degree. -/
theorem IsHomogeneous.zero {d : ℕ} : (0 : FreeAlgebra R X).IsHomogeneous d :=
  fun _ h => absurd (map_zero _) h

/-- Sums of homogeneous polynomials of degree `d` are homogeneous of degree `d`. -/
theorem IsHomogeneous.add {a b : FreeAlgebra R X} {d : ℕ} (ha : a.IsHomogeneous d)
    (hb : b.IsHomogeneous d) : (a + b).IsHomogeneous d := fun w hw =>
  by_contra fun hne => hw (by rw [map_add, ha.coeff_eq_zero hne, hb.coeff_eq_zero hne, add_zero])

/-- Scalar multiples of homogeneous polynomials are homogeneous. -/
theorem IsHomogeneous.smul {a : FreeAlgebra R X} {d : ℕ} (r : R) (ha : a.IsHomogeneous d) :
    (r • a).IsHomogeneous d := fun w hw =>
  by_contra fun hne => hw (by rw [map_smul, ha.coeff_eq_zero hne, smul_zero])

/-- Finite sums of homogeneous polynomials of degree `d` are homogeneous of degree `d`. -/
theorem IsHomogeneous.sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → FreeAlgebra R X)
    (hf : ∀ i ∈ s, (f i).IsHomogeneous d) : (∑ i ∈ s, f i).IsHomogeneous d := fun w hw =>
  let ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (coeff w) f s ▸ hw)
  hf i hi w hne

/-- The monomial of a word `w` is homogeneous of degree `|w|`. -/
theorem isHomogeneous_lift_ι (w : FreeMonoid X) :
    (FreeMonoid.lift (ι R) w : FreeAlgebra R X).IsHomogeneous w.toList.length := fun w' hw' =>
  by_contra fun hne => hw' <|
    coeff_lift_ι (R := R) w' w ▸ Finsupp.single_eq_of_ne fun h => hne (h ▸ rfl)

/-- `1` is homogeneous of degree `0`. -/
theorem isHomogeneous_one : (1 : FreeAlgebra R X).IsHomogeneous 0 := by
  simpa using isHomogeneous_lift_ι (R := R) (1 : FreeMonoid X)

/-- A variable is homogeneous of degree `1`. -/
theorem isHomogeneous_ι (x : X) : (ι R x).IsHomogeneous 1 := by
  simpa using isHomogeneous_lift_ι (R := R) (FreeMonoid.of x)

/-- Multiplicativity of coefficients against a homogeneous left factor. -/
theorem coeff_mul_mul_of_isHomogeneous {a : FreeAlgebra R X} (b : FreeAlgebra R X)
    (u v : FreeMonoid X) (ha : a.IsHomogeneous u.toList.length) :
    coeff (u * v) (a * b) = coeff u a * coeff v b := by
  rw [coeff_mul, Finset.sum_eq_single u.toList.length]
  · simp
  · intro i hmem hi
    rw [ha.coeff_eq_zero, zero_mul]
    simp only [Finset.mem_range, FreeMonoid.toList_mul, List.length_take,
      List.length_append] at hmem hi ⊢; omega
  · simp

/-- Degrees add under multiplication. -/
theorem IsHomogeneous.mul {a b : FreeAlgebra R X} {d e : ℕ} (ha : a.IsHomogeneous d)
    (hb : b.IsHomogeneous e) : (a * b).IsHomogeneous (d + e) := fun w hw => by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (coeff_mul w a b ▸ hw)
  have h1 := ha _ (left_ne_zero_of_mul hne)
  have h2 := hb _ (right_ne_zero_of_mul hne)
  simp only [Finset.mem_range, List.length_take, List.length_drop] at hi h1 h2; omega

/-- Renaming the variables along an equivalence preserves homogeneity. -/
theorem isHomogeneous_lift_ι_equiv {Y : Type*} (e : X ≃ Y) {a : FreeAlgebra R X} {d : ℕ} :
    (FreeAlgebra.lift R (fun x => ι R (e x)) a).IsHomogeneous d ↔ a.IsHomogeneous d :=
  ⟨fun h w hw => by simpa using h (FreeMonoid.map e w) (by rwa [coeff_lift_ι_equiv]),
    fun h w' hw' => by
      have hw := h (FreeMonoid.map e.symm w') (by
        rwa [← coeff_lift_ι_equiv e, show FreeMonoid.map e (FreeMonoid.map e.symm w') = w' by simp])
      simpa using hw⟩

end FreeAlgebra

namespace Cslib.ForMathlib.FreeMonoid

variable {X : Type*}

/-- The length of a power of a word is the exponent times the word's length. -/
@[simp] theorem length_pow (w : FreeMonoid X) (m : ℕ) :
    (w ^ m).toList.length = m * w.toList.length := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ, ih, Nat.succ_mul]

end Cslib.ForMathlib.FreeMonoid

namespace Cslib.ForMathlib.FreeAlgebra

open _root_.FreeAlgebra
open Cslib.ForMathlib.FreeMonoid

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- Only the one-letter word `of x` can have a nonzero coefficient in `ι R x`. -/
theorem eq_of_coeff_ι_ne_zero {x : X} {w : FreeMonoid X}
    (hw : coeff w (ι R x) ≠ 0) : w = FreeMonoid.of x := by
  by_contra h
  exact hw (by rw [coeff_ι, Finsupp.single_eq_of_ne h])

/-- The coefficient of `x ^ m` in `ι R x ^ m` is `1`. -/
theorem coeff_of_pow_ι_pow (x : X) (m : ℕ) :
    coeff (FreeMonoid.of x ^ m) (ι R x ^ m) = 1 := by
  rw [show ι R x ^ m = FreeMonoid.lift (ι R) (FreeMonoid.of x ^ m) by
    rw [map_pow, FreeMonoid.lift_eval_of], coeff_lift_ι, Finsupp.single_eq_same]

/-- Only the empty word can have a nonzero coefficient in a scalar. -/
theorem eq_one_of_coeff_algebraMap_ne_zero {r : R} {w : FreeMonoid X}
    (hw : coeff w (algebraMap R (FreeAlgebra R X) r) ≠ 0) : w = 1 := by
  by_contra h
  exact hw (by rw [coeff_algebraMap, Finsupp.single_eq_of_ne h])

/-- The words of a product are no longer than the sum of the longest words of the factors. -/
theorem length_le_of_coeff_mul_ne_zero {a b : FreeAlgebra R X} {p q : ℕ}
    (ha : ∀ w, coeff w a ≠ 0 → w.toList.length ≤ p)
    (hb : ∀ w, coeff w b ≠ 0 → w.toList.length ≤ q) {w : FreeMonoid X}
    (hw : coeff w (a * b) ≠ 0) : w.toList.length ≤ p + q := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (coeff_mul w a b ▸ hw)
  have h1 := ha _ (left_ne_zero_of_mul hne)
  have h2 := hb _ (right_ne_zero_of_mul hne)
  simp only [Finset.mem_range, List.length_take, List.length_drop] at hi h1 h2
  omega

/-- A power of a variable is homogeneous of degree equal to the exponent. -/
theorem isHomogeneous_ι_pow (x : X) (m : ℕ) : (ι R x ^ m : FreeAlgebra R X).IsHomogeneous m := by
  simpa [map_pow] using isHomogeneous_lift_ι (R := R) (FreeMonoid.of x ^ m)

/-- The linear endomorphism keeping only the words satisfying `p`. -/
noncomputable def wordFilter (p : FreeMonoid X → Prop) [DecidablePred p] :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  (basisFreeMonoid R X).constr R fun w => if p w then basisFreeMonoid R X w else 0

/-- `wordFilter p` fixes basis words satisfying `p` and annihilates the rest. -/
theorem wordFilter_basisFreeMonoid (p : FreeMonoid X → Prop) [DecidablePred p]
    (w : FreeMonoid X) :
    wordFilter (R := R) p (basisFreeMonoid R X w) =
      if p w then basisFreeMonoid R X w else 0 := by
  rw [wordFilter, Module.Basis.constr_basis]

/-- The coefficient of `w` in `wordFilter p a` is `coeff w a` when `p w`, and `0` otherwise. -/
theorem coeff_wordFilter (p : FreeMonoid X → Prop) [DecidablePred p] (w : FreeMonoid X)
    (a : FreeAlgebra R X) :
    coeff w (wordFilter (R := R) p a) = if p w then coeff w a else 0 := by
  have hb (v : FreeMonoid X) : coeff w (wordFilter (R := R) p (basisFreeMonoid R X v)) =
      if p w then coeff w (basisFreeMonoid R X v) else 0 := by
    rw [wordFilter_basisFreeMonoid, basisFreeMonoid_apply]
    by_cases hv : p v <;> by_cases hw : p w
    · simp [hv, hw]
    · simp [hv, hw, coeff_lift_ι, Finsupp.single_eq_of_ne fun h : w = v => hw (h ▸ hv)]
    · simp [hv, hw, coeff_lift_ι, Finsupp.single_eq_of_ne fun h : w = v => hv (h ▸ hw)]
    · simp [hv, hw]
  by_cases hw : p w
  · simpa [hw] using DFunLike.congr_fun ((basisFreeMonoid R X).ext
      (f₁ := coeff w ∘ₗ wordFilter (R := R) p) (f₂ := coeff w) fun v => by simpa [hw] using hb v) a
  · simpa [hw] using DFunLike.congr_fun ((basisFreeMonoid R X).ext
      (f₁ := coeff w ∘ₗ wordFilter (R := R) p) (f₂ := 0) fun v => by simpa [hw] using hb v) a

/-- The homogeneous component of degree `k`: the words of length `k`, with their coefficients. -/
noncomputable def homComponent (k : ℕ) : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  wordFilter fun w => w.toList.length = k

/-- The coefficient of `w` in `homComponent k a` is `coeff w a` when `|w| = k`, and `0`
otherwise. -/
theorem coeff_homComponent (k : ℕ) (w : FreeMonoid X) (a : FreeAlgebra R X) :
    coeff w (homComponent (R := R) k a) = if w.toList.length = k then coeff w a else 0 :=
  coeff_wordFilter _ w a

/-- `homComponent k a` is homogeneous of degree `k`. -/
theorem isHomogeneous_homComponent (k : ℕ) (a : FreeAlgebra R X) :
    (homComponent (R := R) k a).IsHomogeneous k := fun w hw =>
  by_contra fun h => hw (by rw [coeff_homComponent, ite_eq_right h])

end Cslib.ForMathlib.FreeAlgebra
