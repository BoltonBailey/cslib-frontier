/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.HashFamily
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Pi
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Probability.HashFamily.Transport

/-!
# Carter–Wegman polynomial evaluation

Over a finite field `F`, a message `m = (a₁, …, a_v)` of length at most `ℓ` is hashed with a key
`k ∈ F` by evaluating a polynomial at `k` [WegmanCarter1981]:

* `polynomialHash c k = ∑ i, c i * k ^ i` exposes the standard ascending fixed-length
  coefficient vector. It is the shared evaluator used by the polynomial `k`-wise independent
  family ([Vadhan2012], Section 3.5.5).
* `coeffPolyHash k x = x₀ k ^ (n - 1) + ⋯ + x_(n - 1)` evaluates a fixed-length
  coefficient vector by `n` Horner multiply-add rounds from zero. If `k` is sampled uniformly
  from a finite set injected into `F`, this family is `(n - 1) / |S|`-universal, sharpening
  the `n / |S|` bound of [BaumEtAl2026FAEST], Section 4.2.1, printed pp. 22–23. Under full-field
  sampling this is Boneh and Shoup's `Hfpoly` bound. Multiplying the evaluation by `k` gives their
  `Hfxpoly`, which is `n / |F|`-Δ-universal ([BonehShoup2023], Exercise 7.16).
* `polyHash k m = k ^ v + a₁ k ^ (v - 1) + ⋯ + a_v`, Boneh and Shoup's `Hpoly`
  ([BonehShoup2023], Equation 7.3). It is `ℓ / |F|`-universal ([BonehShoup2023], Lemma 7.2).
* `xpolyHash k m = k * polyHash k m`, their `Hxpoly` ([BonehShoup2023], Equation 7.23). It is
  `(ℓ + 1) / |F|`-Δ-universal ([BonehShoup2023], Lemma 7.8), which is what the Carter–Wegman MAC
  needs.

The leading `k ^ v` lets messages of different lengths be compared: the message polynomials are
monic of degree `v`, so distinct messages give distinct polynomials, and the difference of two of
them has at most `ℓ` roots. Both functions are computed by Horner's rule. The existing
`polynomialHash` instead exposes the standard ascending coefficient vector and a finite sum;
`coeffPolyHash` retains FAEST Figure 4.4 order and an executable one-pass fold. Reversing the
coefficient indices identifies the two APIs.

## Main definitions

* `Cslib.Probability.polynomialHash`: ascending fixed-length coefficient evaluation.
* `Cslib.Probability.coeffPolyHash`: fixed-length coefficient evaluation by Horner's rule.
* `Cslib.Probability.coeffPolyHashLinear`: coefficient evaluation as a linear map.
* `Cslib.Probability.polyHash`, `Cslib.Probability.xpolyHash`: variable-length polynomial
  evaluation hashes.
* `Cslib.Probability.xpolyHashMod`, `Cslib.Probability.polyHashMod`: polynomial hashes with
  input blocks and output modulo `N` and a key modulo the prime `p`.

## Main results

* `Cslib.Probability.polynomialHash_add`, `Cslib.Probability.polynomialHash_eq_eval`: additive
  coefficient evaluation and its agreement with bounded-degree polynomial evaluation.
* `Cslib.Probability.isUniversalHash_coeffPolyHash_of_embedding`: the evaluation point may be
  uniform in any finite set injected into the field.
* `Cslib.Probability.isUniversalHash_coeffPolyHash`: the full-field specialization.
* `Cslib.Probability.not_isUniversalHash_coeffPolyHash_variableLength`: the same evaluator
  has a probability-one collision when used across message lengths.
* `Cslib.Probability.isDeltaUniversalHash_mul_coeffPolyHash`: multiplying the fixed-length
  hash by its key bounds the probability of each hash difference.
* `Cslib.Probability.coeffPolyHash_eq_polynomialHash_rev`,
  `Cslib.Probability.polyHash_ofFn_eq`: bridges to the existing fixed- and variable-length APIs.
* `Cslib.Probability.isUniversalHash_polyHash`: `polyHash` is `ℓ / |F|`-universal.
* `Cslib.Probability.polyHash_two_blocks_eq_iff` and
  `Cslib.Probability.not_isUniversalHash_polyHash_zmod_pow_two`: distinct two-block messages
  are separated by some key. Modulo `2^(n+1)`, a three-block pair collides at every key.
* `Cslib.Probability.isDeltaUniversalHash_xpolyHash`: `xpolyHash` is `(ℓ + 1) / |F|`-Δ-universal.
* `Cslib.Probability.isDeltaUniversalHash_xpolyHashMod`: the reduced hash is
  `4 * (ℓ + 1) / N`-Δ-universal for `N ≤ p`.
* `Cslib.Probability.isUniversalHash_polyHashMod`: adding the last block after reducing
  the prefix digest gives a `4 * ℓ / N` collision bound.
* `Cslib.Probability.not_isDeltaUniversalHash_polyHash`: a one-block pair has the same hash
  difference under every key.

## References

* [M. N. Wegman, J. L. Carter, *New Hash Functions and Their Use in Authentication and Set
  Equality*][WegmanCarter1981]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 7.2.1 and 7.4.
* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], Section 4.2.
* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012], Section 3.5.5.
-/

@[expose] public section

namespace Cslib.Probability

open scoped ENNReal

section PolynomialHash

open Finset Polynomial

variable {R : Type*} [Semiring R]

/-- The polynomial hash with coefficient vector `c : Fin k → R`: the value at `x` of the
polynomial `∑ j < k, c j X ^ j`, of degree less than `k`. -/
def polynomialHash {k : ℕ} (c : Fin k → R) (x : R) : R :=
  ∑ j, c j * x ^ (j : ℕ)

/-- The polynomial hash is additive in its coefficient vector. -/
theorem polynomialHash_add {k : ℕ} (c d : Fin k → R) :
    polynomialHash (c + d) = polynomialHash c + polynomialHash d :=
  funext fun _ => by simp only [polynomialHash, Pi.add_apply, add_mul, sum_add_distrib]

/-- The polynomial hash with coefficients `c` evaluates any polynomial of degree less than `k`
whose coefficients are `c`. -/
theorem polynomialHash_eq_eval {k : ℕ} (P : R[X]) (hP : P.natDegree < k) (x : R) :
    polynomialHash (fun j : Fin k => P.coeff j) x = P.eval x :=
  (Fin.sum_univ_eq_sum_range (fun j => P.coeff j * x ^ j) k).trans (eval_eq_sum_range' hP x).symm

end PolynomialHash

variable {F : Type*} [Field F]

/-- Evaluate the fixed-length coefficient vector `x` at `k` by Horner's rule, from the
highest-degree coefficient to the constant coefficient.

The evaluator reads each of the `n` coefficients once and performs exactly `n` field
multiplications and `n` field additions. Besides the input and output, it keeps one field
accumulator and loop/index state. For a field encoding of size `b`, its input has `n * b` bits,
the evaluation point and output each have `b` bits, its running time is
`O(n * (T_mul + T_add))`, and its generic auxiliary state has `b + O(log n)` bits for the field
accumulator and loop index, before field-operation scratch space. Thus the number of retained
field elements is constant, but the total workspace is not independent of `n`. The generic fold
has a control description independent of `n`, apart from the supplied field-operation
descriptions. An unrolled specialization uses `O(n)` field-operation nodes and can omit the
runtime index. These operational counts alone do not establish polynomial time without encoded
field operations and a family-level sampler certificate. -/
def coeffPolyHash (k : F) {n : ℕ} (x : Fin n → F) : F :=
  Fin.foldl n (fun acc i => acc * k + x i) 0

/-- Horner evaluation of two coefficients gives a linear term and a constant term. -/
theorem coeffPolyHash_two (k : F) (x : Fin 2 → F) :
    coeffPolyHash k x = x 0 * k + x 1 := by
  simp [coeffPolyHash, Fin.foldl_succ]

/-- Source-order Horner evaluation is the existing ascending-coefficient `polynomialHash` after
reversing the coefficient indices. The Horner form remains separate because it follows FAEST
Figure 4.4 order and evaluates in one pass without first reversing the input. -/
theorem coeffPolyHash_eq_polynomialHash_rev (k : F) {n : ℕ} (x : Fin n → F) :
    coeffPolyHash k x = polynomialHash (x ∘ Fin.rev) k := by
  induction n with
  | zero => simp [coeffPolyHash, polynomialHash]
  | succ n ih =>
    rw [coeffPolyHash, Fin.foldl_succ_last, ← coeffPolyHash, ih]
    simp [polynomialHash, Fin.sum_univ_succ, Finset.sum_mul, mul_assoc, pow_succ, add_comm,
      Fin.rev_succ]

@[simp]
theorem coeffPolyHash_zero (k : F) (n : ℕ) : coeffPolyHash k (0 : Fin n → F) = 0 := by
  simp [coeffPolyHash_eq_polynomialHash_rev, polynomialHash]

theorem coeffPolyHash_add (k : F) {n : ℕ} (x y : Fin n → F) :
    coeffPolyHash k (x + y) = coeffPolyHash k x + coeffPolyHash k y := by
  simp [coeffPolyHash_eq_polynomialHash_rev, polynomialHash, add_mul, Finset.sum_add_distrib]

theorem coeffPolyHash_smul (k c : F) {n : ℕ} (x : Fin n → F) :
    coeffPolyHash k (c • x) = c • coeffPolyHash k x := by
  simp [coeffPolyHash_eq_polynomialHash_rev, polynomialHash, Finset.mul_sum, mul_assoc]

/-- For a fixed evaluation point, coefficient-vector evaluation is `F`-linear. -/
def coeffPolyHashLinear (k : F) (n : ℕ) : (Fin n → F) →ₗ[F] F where
  toFun := coeffPolyHash k
  map_add' := coeffPolyHash_add k
  map_smul' c x := by
    simpa only [RingHom.id_apply] using coeffPolyHash_smul (n := n) k c x

@[simp]
theorem coeffPolyHashLinear_apply (k : F) {n : ℕ} (x : Fin n → F) :
    coeffPolyHashLinear k n x = coeffPolyHash k x := rfl

/-- Boneh and Shoup's `Hpoly` ([BonehShoup2023], Equation 7.3): hash the message
`(a₁, …, a_v)` with the key `k` to `k ^ v + a₁ k ^ (v - 1) + ⋯ + a_v`, by Horner's rule. -/
def polyHash {F : Type*} [Semiring F] (k : F) (m : List F) : F :=
  m.foldl (fun acc a => acc * k + a) 1

/-- Keys `0` and `1` separate two-block messages over any ring. This rules out the
two-block collision at every key requested by [BonehShoup2023], Exercise 7.1 (v0.6, p. 277),
for the hash of Equation 7.3. -/
theorem polyHash_two_blocks_eq_iff {R : Type*} [Ring R] {a b c d : R} :
    (∀ k, polyHash k [a, b] = polyHash k [c, d]) ↔ a = c ∧ b = d :=
  ⟨fun h => have hb : b = d := by simpa [polyHash] using h 0
    ⟨by simpa [polyHash, hb] using h 1, hb⟩, fun ⟨h1, h2⟩ _ => h1 ▸ h2 ▸ rfl⟩

/-- Boneh and Shoup's `Hxpoly` ([BonehShoup2023], Equation 7.23): `k * polyHash k m`. -/
def xpolyHash (k : F) (m : List F) : F :=
  k * polyHash k m

/-- Lift the canonical input blocks modulo `N` to the prime field modulo `p`,
evaluate `Hxpoly`, and reduce the result modulo `N`.
[BonehShoup2023], v0.6, Exercise 7.23(b), printed p. 284. -/
def xpolyHashMod {p N : ℕ} [Fact p.Prime] (k : ZMod p) (m : List (ZMod N)) : ZMod N :=
  ZMod.cast (xpolyHash k (m.map (ZMod.cast : ZMod N → ZMod p)))

/-- The reduced `Hpoly` of [BonehShoup2023], v0.6, Exercise 7.23(d), printed p. 284.
The empty message hashes to zero. For a nonempty message, evaluate `Hxpoly` on the prefix
modulo `p`, reduce it to `ZMod N`, then add the final block modulo `N`. -/
def polyHashMod {p N : ℕ} [Fact p.Prime] (k : ZMod p) (m : List (ZMod N)) : ZMod N :=
  match m.getLast? with
  | none => 0
  | some a => xpolyHashMod k m.dropLast + a

open Polynomial

/-- The message polynomial `X ^ v + a₁ X ^ (v - 1) + ⋯ + a_v`: the coefficient list
`a_v, …, a₁, 1`. -/
private noncomputable def toPoly (m : List F) : F[X] := ofCoeffList (m.reverse ++ [1])

private theorem eval_toPoly (k : F) (m : List F) : (toPoly m).eval k = polyHash k m := by
  simp only [toPoly, eval_ofCoeffList, evalCoeffList, List.foldr_append, List.foldr_cons,
    List.foldr_nil, List.foldr_reverse, polyHash, add_comm, mul_comm k, zero_mul, zero_add]

/-- The coefficient polynomial `ofCoeffList (List.ofFn x).reverse`. -/
private noncomputable def coeffToPoly {n : ℕ} (x : Fin n → F) : F[X] :=
  ofCoeffList (List.ofFn x).reverse

private theorem eval_coeffToPoly (k : F) {n : ℕ} (x : Fin n → F) :
    (coeffToPoly x).eval k = coeffPolyHash k x := by
  simp only [coeffToPoly, eval_ofCoeffList, evalCoeffList, List.foldr_reverse, List.foldl_ofFn,
    coeffPolyHash, add_comm, mul_comm k]

/-- The variable-length monic evaluator on a fixed-length vector is the coefficient evaluator
plus the common leading term `k ^ n`. -/
theorem polyHash_ofFn_eq (k : F) {n : ℕ} (x : Fin n → F) :
    polyHash k (List.ofFn x) = k ^ n + coeffPolyHash k x := by
  rw [← eval_toPoly, ← eval_coeffToPoly, toPoly, coeffToPoly, ofCoeffList_append_singleton]
  simp [add_comm]

/-- Message polynomials are monic, of degree the length of the message. -/
private theorem monic_toPoly (m : List F) :
    (toPoly m).Monic ∧ (toPoly m).natDegree = m.length := by
  simpa [toPoly] using monic_ofCoeffList_append_one m.reverse

/-- Distinct messages have distinct polynomials. -/
private theorem toPoly_injective : Function.Injective (toPoly : List F → F[X]) := fun m m' h =>
  List.reverse_injective <| List.append_cancel_right <| ofCoeffList_injective_of_length_eq
    (by simpa [(monic_toPoly m).2, (monic_toPoly m').2] using congrArg natDegree h) h

private theorem coeffToPoly_injective (n : ℕ) :
    Function.Injective (coeffToPoly (F := F) (n := n)) := fun _ _ h =>
  List.ofFn_injective <| List.reverse_injective <| ofCoeffList_injective_of_length_eq (by simp) h

private theorem natDegree_coeffToPoly_le {n : ℕ} (x : Fin n → F) :
    (coeffToPoly x).natDegree ≤ n - 1 := by
  simpa [coeffToPoly] using natDegree_ofCoeffList_le (List.ofFn x).reverse

private theorem isUniversalHash_eval_of_embedding {S M : Type*} [Fintype S] [Nonempty S]
    (point : S ↪ F) (f : M → F[X]) (hf : Function.Injective f) (d : ℕ)
    (hdeg : ∀ m, (f m).natDegree ≤ d) :
    IsUniversalHash (PMF.uniformOfFintype S) (fun s m => (f m).eval (point s))
      ((d : ℝ≥0∞) / Fintype.card S) := by
  classical
  exact IsUniversalHash.of_card_le fun x y hxy => by
    simpa only [eval_sub, sub_eq_zero] using
      (card_le_natDegree_of_injOn_eval_eq_zero (sub_ne_zero.mpr (hf.ne hxy))
        point.injective.injOn fun _ hs => (Finset.mem_filter.mp hs).2).trans <|
        (natDegree_sub_le _ _).trans (max_le (hdeg x) (hdeg y))

/-- Polynomial evaluation at a point uniform in a finite subset of the field is
`(n - 1) / |S|`-universal. The injection makes the sampled evaluation points distinct. This
sharpens the `n / |S|` bound of [BaumEtAl2026FAEST], Section 4.2.1, printed pp. 22–23. -/
theorem isUniversalHash_coeffPolyHash_of_embedding {S : Type*} [Fintype S] [Nonempty S]
    (point : S ↪ F) (n : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype S)
      (fun s (x : Fin n → F) => coeffPolyHash (point s) x)
      ((↑(n - 1) : ℝ≥0∞) / Fintype.card S) := by
  simpa only [eval_coeffToPoly] using
    isUniversalHash_eval_of_embedding point coeffToPoly (coeffToPoly_injective n) (n - 1)
      natDegree_coeffToPoly_le

/-- **Exercise 7.16(a)** ([BonehShoup2023], v0.6, p. 281). Boneh and Shoup's `Hfpoly`
is `(n - 1) / |F|`-universal on length-`n` coefficient vectors for a uniform field element.
The bound holds over any finite field, including the source's prime fields. At length zero the
bound is zero, as there are no distinct coefficient vectors. -/
theorem isUniversalHash_coeffPolyHash [Fintype F] (n : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype F)
      (fun k (x : Fin n → F) => coeffPolyHash k x) ((↑(n - 1) : ℝ≥0∞) / Fintype.card F) :=
  isUniversalHash_coeffPolyHash_of_embedding (Function.Embedding.refl F) n

/-- Boneh and Shoup's `Hfpoly` (Equation 7.5) fails statistical universality on
variable-length messages ([BonehShoup2023], v0.6, Section 7.2.1, printed p. 257).
The empty message and the one-block message `[0]` hash to zero for every key. This is
the leading-zero collision from the source at the smallest length cap where it occurs.
The result holds for any field and any seed distribution. -/
theorem not_isUniversalHash_coeffPolyHash_variableLength (seed : PMF F) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsUniversalHash seed
      (fun k (m : {m : List F // m.length ≤ ℓ}) =>
        coeffPolyHash k (fun i : Fin m.val.length => m.val[i])) ε :=
  fun h => hε.not_ge (h.one_le_of_forall_eq (x := ⟨[], Nat.zero_le _⟩) (x' := ⟨[0], hℓ⟩)
    (by simp) fun _ => by simp [coeffPolyHash, Fin.foldl_succ])

/-- **`Hpoly` is `ℓ / |F|`-universal** ([BonehShoup2023], Lemma 7.2): two distinct messages of
length at most `ℓ` collide only at the roots of the nonzero difference of their polynomials. -/
theorem isUniversalHash_polyHash [Fintype F] (ℓ : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype F)
      (fun k (m : {m : List F // m.length ≤ ℓ}) => polyHash k m) (ℓ / Fintype.card F) := by
  simpa only [eval_toPoly, Function.Embedding.refl_apply, Function.comp_apply] using
    isUniversalHash_eval_of_embedding (.refl F) (toPoly ∘ Subtype.val)
      (toPoly_injective.comp Subtype.coe_injective) ℓ fun m =>
        (monic_toPoly m.val).2.trans_le m.property

/-- For the hash of Equation 7.3 modulo `2^(n+1)`, the three-block messages
`[2^n, -2^n, 0]` and `[0, 0, 0]` collide at every key. This gives the failure of
universality sought by [BonehShoup2023], Exercise 7.1 (v0.6, p. 277), with three blocks
in place of the requested two. The seed distribution can be arbitrary. -/
theorem not_isUniversalHash_polyHash_zmod_pow_two (n : ℕ) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (seed : PMF (ZMod (2 ^ (n + 1)))) {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsUniversalHash seed
      (fun k (m : {m : List (ZMod (2 ^ (n + 1))) // m.length ≤ ℓ}) => polyHash k m) ε := by
  let c : ZMod (2 ^ (n + 1)) := (2 ^ n : ℕ)
  have hc : c ≠ 0 := fun h => (Nat.pow_lt_pow_succ (by decide)).not_ge
    (Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hc2 : c + c = 0 := by rw [← Nat.cast_add, ← Nat.mul_two, ← pow_succ, ZMod.natCast_self]
  refine fun h => hε.not_ge (h.one_le_of_forall_eq (x := ⟨[c, -c, 0], hℓ⟩)
    (x' := ⟨[0, 0, 0], hℓ⟩) (by simpa using hc) fun k => ?_)
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self (ZMod.cast k)
  have hk : k * (k - 1) = (t : ZMod (2 ^ (n + 1))) + t := by
    simpa using congrArg (Int.cast (R := ZMod (2 ^ (n + 1)))) ht
  simp only [polyHash, List.foldl_cons, List.foldl_nil]
  linear_combination c * hk + t * hc2

private theorem isDeltaUniversalHash_mul_eval [Fintype F] {M : Type*}
    (f : M → F[X]) (hf : Function.Injective f) (ℓ : ℕ) (hdeg : ∀ m, (f m).natDegree ≤ ℓ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype F)
      (fun k m => k * (f m).eval k) ((ℓ + 1) / Fintype.card F) := by
  classical
  exact_mod_cast IsDeltaUniversalHash.of_card_le (c := ℓ + 1) fun m m' hne d => by
    have hD := sub_ne_zero.mpr (hf.ne hne)
    have hP : X * (f m - f m') - C d ≠ 0 := fun h =>
      absurd (congrArg natDegree (sub_eq_zero.mp h)) (by simp [natDegree_X_mul hD])
    simpa [sub_eq_zero, mul_sub] using (card_filter_eval_eq_zero_le hP Finset.univ).trans
      (by grind [natDegree_sub_le, natDegree_X_mul hD, natDegree_C, hdeg m, hdeg m'] : _ ≤ ℓ + 1)

/-- **Exercise 7.16(b)** ([BonehShoup2023], v0.6, p. 281). Boneh and Shoup's `Hfxpoly`,
which multiplies `Hfpoly` by the key, is `n / |F|`-Δ-universal for length-`n` coefficient
vectors and a uniform field element. The result also holds over non-prime finite fields. -/
theorem isDeltaUniversalHash_mul_coeffPolyHash [Fintype F] (n : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype F)
      (fun k (x : Fin n → F) => k * coeffPolyHash k x) (n / Fintype.card F) := by
  rcases n with _ | n
  · exact fun x y h => (h (Subsingleton.elim x y)).elim
  · simpa only [eval_coeffToPoly, Nat.cast_add, Nat.cast_one] using
      isDeltaUniversalHash_mul_eval coeffToPoly (coeffToPoly_injective (n + 1)) n
        natDegree_coeffToPoly_le

/-- **`Hxpoly` is `(ℓ + 1) / |F|`-Δ-universal** ([BonehShoup2023], Lemma 7.8): a difference `d`
of the hashes of two distinct messages occurs only at the roots of the nonzero polynomial
`X (f - g) - d` of degree at most `ℓ + 1`. -/
theorem isDeltaUniversalHash_xpolyHash [Fintype F] (ℓ : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype F)
      (fun k (m : {m : List F // m.length ≤ ℓ}) => xpolyHash k m)
      ((ℓ + 1) / Fintype.card F) := by
  simpa only [eval_toPoly, xpolyHash, Function.comp_apply] using
    isDeltaUniversalHash_mul_eval (toPoly ∘ Subtype.val)
      (toPoly_injective.comp Subtype.coe_injective) ℓ fun m =>
        (monic_toPoly m.val).2.trans_le m.property

/-- **Exercise 7.23(b)** ([BonehShoup2023], v0.6, printed p. 284).
For `0 < N ≤ p`, a private uniform key modulo the prime `p` gives the difference bound
`4 * (ℓ + 1) / N` for messages of at most `ℓ` blocks modulo `N`. -/
theorem isDeltaUniversalHash_xpolyHashMod {p N : ℕ} [Fact p.Prime] [NeZero N]
    (hNp : N ≤ p) (ℓ : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod p))
      (fun k (m : {m : List (ZMod N) // m.length ≤ ℓ}) => xpolyHashMod k m.val)
      (4 * (ℓ + 1) / N) :=
  (ZMod.card p ▸ (isDeltaUniversalHash_xpolyHash (F := ZMod p) ℓ).precompose
    (encode := fun m : {m : List (ZMod N) // m.length ≤ ℓ} =>
      (⟨m.val.map ZMod.cast, by simpa using m.property⟩ : {m : List (ZMod p) // m.length ≤ ℓ}))
    fun _ _ h => Subtype.ext <| List.map_injective_iff.mpr (ZMod.cast_injective_of_le hNp)
      (congrArg Subtype.val h)).zmod_cast_div hNp

/-- **Exercise 7.23(d)** ([BonehShoup2023], v0.6, printed p. 284).
For `0 < N ≤ p`, a private uniform key modulo the prime `p` gives a collision bound
`4 * ℓ / N` for messages of at most `ℓ` blocks modulo `N`. The empty message uses the zero
polynomial, while nonempty messages use monic prefix polynomials and a final block. -/
theorem isUniversalHash_polyHashMod {p N : ℕ} [Fact p.Prime] [NeZero N]
    (hNp : N ≤ p) (ℓ : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (ZMod p))
      (fun k (m : {m : List (ZMod N) // m.length ≤ ℓ}) => polyHashMod k m.val)
      (4 * ℓ / N) := by
  rcases ℓ with _ | ℓ
  · exact fun m m' h => (h <| Subtype.ext <|
      (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp m.property)).trans
        (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp m'.property)).symm).elim
  let encode (w : {w : List (ZMod N) // w.length ≤ ℓ + 1}) :
      {f : (ZMod p)[X] // f.natDegree ≤ ℓ} × ZMod N :=
    match w.val.getLast? with
    | none => (⟨0, by simp⟩, 0)
    | some a => (⟨toPoly (w.val.dropLast.map ZMod.cast), by
        simpa [(monic_toPoly _).2] using Nat.sub_le_sub_right w.property 1⟩, a)
  have hinj : Function.Injective encode := fun u v heq => Subtype.ext <| by
    cases hu : u.val.getLast? <;> cases hv : v.val.getLast? <;>
      simp only [encode, hu, hv, Prod.mk.injEq, Subtype.ext_iff,
        fun m => (monic_toPoly m).1.ne_zero, fun m => (monic_toPoly m).1.ne_zero.symm,
        false_and] at heq
    · rw [List.getLast?_eq_none_iff.mp hu, List.getLast?_eq_none_iff.mp hv]
    · obtain ⟨_, hus⟩ := List.getLast?_eq_some_iff.mp hu
      obtain ⟨_, hvs⟩ := List.getLast?_eq_some_iff.mp hv
      simpa [hus, hvs, heq.2] using
        List.map_injective_iff.mpr (ZMod.cast_injective_of_le hNp) (toPoly_injective heq.1)
  have heval (k : ZMod p) (w : {w : List (ZMod N) // w.length ≤ ℓ + 1}) :
      polyHashMod k w.val =
        (ZMod.cast (k * (encode w).1.val.eval k) : ZMod N) + (encode w).2 := by
    cases hw : w.val.getLast? <;>
      simp [polyHashMod, encode, hw, eval_toPoly, xpolyHashMod, xpolyHash]
  simpa only [heval, Nat.cast_add, Nat.cast_one] using
    ((ZMod.card p ▸ isDeltaUniversalHash_mul_eval Subtype.val Subtype.coe_injective ℓ
      Subtype.property).zmod_cast_div (N := N) hNp).isUniversalHash_add_tail.precompose hinj

/-- Boneh and Shoup's `Hpoly` fails `ε`-difference universality for every `ε < 1` as soon
as one-block messages are allowed ([BonehShoup2023], v0.6, Section 7.4, p. 269). The hashes of
`[1]` and `[0]` differ by `1` at every key. The source works over prime fields with a uniform
key, and the same pair works over any field for any seed distribution. -/
theorem not_isDeltaUniversalHash_polyHash (seed : PMF F) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsDeltaUniversalHash seed
      (fun k (m : {m : List F // m.length ≤ ℓ}) => polyHash k m) ε :=
  not_isDeltaUniversalHash_of_sub_const (x := ⟨[1], hℓ⟩) (x' := ⟨[0], hℓ⟩)
    (by simp) 1 (fun k => by simp [polyHash, add_comm]) hε

end Cslib.Probability
