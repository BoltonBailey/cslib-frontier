/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init  -- shake: keep
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Ring.Ordering.Defs
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.TypeStar

/-!
# Hilbert Nullstellensatz Complements, Ax–Grothendieck Sharpness, and Artin–Schreier Theory

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
pure-algebraic formalization built directly on Mathlib's `MvPolynomial.zeroLocus`,
`MvPolynomial.vanishingIdeal`, `IsSumSq`, `IsSemireal`, `IsFormallyReal`,
`Subsemiring.IsPreordering`, `Subsemiring.IsOrdering`, `IsRealClosed`, and
`QuadraticAlgebra R (-1) 0`.

## Main results

1. **Nullstellensatz complements & elimination:**
   * `span_X_sub_C_eq_ker_eval`: explicit generator identity
     `Ideal.span {X i - C (x i)} = ker (MvPolynomial.eval x)` over any commutative ring.
   * `isMaximal_iff_existsUnique_span_X_sub_C`: bijection between points `σ → K` and maximal
     ideals of `MvPolynomial σ K` with explicit generators `X i - C (x i)`.
   * `hilbert_weak_nullstellensatz_bezout_iff`: Bézout refutation characterization for finite
     polynomial systems over any algebraically closed field.
   * `elimination_ideal_closure` & `exists_snoc_root_of_leadingCoeff_ne_zero`: Zariski closure of
     coordinate projection via the elimination ideal, projection nonemptiness equivalence, and
     hypersurface fiber lifting away from the vanishing locus of the leading coefficient.
2. **Ax–Grothendieck sharpness (`Mathlib.FieldTheory.AxGrothendieck`):**
   * `ax_grothendieck_sharpness_counterexamples`: characteristic-`0` (`q ↦ q ^ 3` on `ℚ`),
     characteristic-`p` (`r ↦ r ^ p` on `RatFunc (ZMod p)`), and converse (`x ↦ x ^ 2 - x` on any
     algebraically closed field) sharpness counterexamples. (We write
     `algebraMap (Polynomial K) (RatFunc K) Polynomial.X`, definitionally equal to `RatFunc.X`,
     keeping `Real` out of the transitive public imports.)
3. **Artin–Schreier real-closed field theory:**
   * `isFormallyReal_iff_isSemireal`: equivalence of `IsFormallyReal K` and `IsSemireal K` for
     every field `K`.
   * `exists_le_isOrdering_of_isPreordering` & `artin_schreier_exists_isOrdering_iff`: Zorn
     extension of field preorderings to orderings and the Artin–Schreier ordering criterion.
   * `mem_isPreordering_iff_forall_isOrdering` & `artin_totally_positive_iff_isSumSq`: intersection
     of all orderings extending a preordering and Artin's total-positivity sum-of-squares theorem.
   * `rat_and_ratFunc_artin_positivity`: unique ordering and Lagrange 4-squares characterization on
     `ℚ`, together with `IsSemireal (RatFunc ℚ)` and separating orderings on `RatFunc ℚ`.
   * `isRealClosed_unique_isOrdering` & `isRealClosed_exists_linearOrder`: unique ordering
     `Subsemiring.sumSq R` (all squares) on every real-closed field `R`, and the induced canonical
     strictly ordered ring structure (`0 ≤ x ↔ IsSquare x`).
   * `isAlgClosed_quadraticAlgebra_neg_one`: Euler–Lagrange–Artin–Schreier theorem that
     `QuadraticAlgebra R (-1) 0` is algebraically closed whenever `IsRealClosed R`.
   * `isRealClosed_polynomial_ivt_and_rolle`: purely algebraic polynomial Intermediate Value and
     Rolle theorems over every ordered real-closed field.
   * `artin_schreier_exists_realClosure`: existence of an algebraic real closure inside
     `AlgebraicClosure K` extending any field ordering, of exact codimension `2`.
     (The companion finite-codimension theorem `artin_schreier_finite_codim_theorem` lives in
     `ArtinSchreierFiniteCodim.lean`.)

## References

* D. Hilbert (1893), *Über die vollen Invariantensysteme*, *Math. Ann.* 42;
  A. Grothendieck (1966), *ÉGA IV*; J. Ax (1968), *The elementary theory of finite fields*,
  *Ann. of Math.* 88.
* E. Artin and O. Schreier (1926/1927), *Algebraische Konstruktion reeller Körper* /
  *Eine Kennzeichnung der reell abgeschlossenen Körper*, *Abh. Math. Sem. Univ. Hamburg* 5;
  E. Artin (1927), *Über die Zerlegung definiter Funktionen in Quadrate*,
  *Abh. Math. Sem. Univ. Hamburg* 5; T. Y. Lam, *Introduction to Quadratic Forms over Fields*.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.NullstellensatzAndArtinSchreier

open scoped BigOperators

universe u v

/-! ### 1. Nullstellensatz explicit generators, Bézout certificate, and elimination -/

private theorem sub_C_eval_mem_span_X_sub_C {R : Type u} [CommRing R] {σ : Type v}
    (x : σ → R) (f : MvPolynomial σ R) :
    f - MvPolynomial.C (MvPolynomial.eval x f) ∈
      Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    have hEq : p + q - MvPolynomial.C (MvPolynomial.eval x (p + q)) =
        (p - MvPolynomial.C (MvPolynomial.eval x p)) +
          (q - MvPolynomial.C (MvPolynomial.eval x q)) := by
      simp only [map_add]
      ring
    rw [hEq]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hX : MvPolynomial.X i - MvPolynomial.C (x i) ∈
        Ideal.span (Set.range fun j : σ => MvPolynomial.X j - MvPolynomial.C (x j)) :=
      Ideal.subset_span ⟨i, rfl⟩
    have hEq : p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval x (p * MvPolynomial.X i)) =
        p * (MvPolynomial.X i - MvPolynomial.C (x i)) +
          MvPolynomial.C (x i) * (p - MvPolynomial.C (MvPolynomial.eval x p)) := by
      simp only [map_mul, MvPolynomial.eval_X]
      ring
    rw [hEq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_left _ _ hp)

/-- Explicit point-ideal generator identity over any commutative ring `R` and variable type `σ`:
`Ideal.span {X i - C (x i)} = ker (MvPolynomial.eval x)`. -/
theorem span_X_sub_C_eq_ker_eval {R : Type u} [CommRing R] {σ : Type v} (x : σ → R) :
    Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) =
      RingHom.ker (MvPolynomial.eval x) := by
  refine le_antisymm ?_ fun f hf => ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  · rw [RingHom.mem_ker] at hf
    simpa [hf] using sub_C_eval_mem_span_X_sub_C x f

/-- **Explicit Maximal-Ideal Spectrum Bijection:** over every algebraically closed field `K` and
finite variable type `σ`, the maximal ideals of `MvPolynomial σ K` are in bijection with `σ → K`
via `x ↦ Ideal.span {X i - C (x i)}`. -/
theorem isMaximal_iff_existsUnique_span_X_sub_C {K : Type u} [Field K] [IsAlgClosed K]
    {σ : Type v} [Finite σ] (M : Ideal (MvPolynomial σ K)) :
    M.IsMaximal ↔
      ∃! x : σ → K,
        M = Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) := by
  have hvan_eq : ∀ x : σ → K,
      MvPolynomial.vanishingIdeal K {x} =
        Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) := fun x => by
    rw [span_X_sub_C_eq_ker_eval]
    ext f
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval, RingHom.mem_ker]
  have hinj : Function.Injective
      (fun x : σ → K =>
        Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i))) := by
    intro x y hxy
    dsimp only at hxy
    funext i
    have hmem : MvPolynomial.X i - MvPolynomial.C (x i) ∈
        RingHom.ker (MvPolynomial.eval y) := by
      rw [← span_X_sub_C_eq_ker_eval, ← hxy]
      exact Ideal.subset_span ⟨i, rfl⟩
    simp only [RingHom.mem_ker, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      sub_eq_zero] at hmem
    exact hmem.symm
  rw [MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton]
  constructor
  · rintro ⟨x, hx⟩
    have hx' : M = Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) :=
      hx.trans (hvan_eq x)
    exact ⟨x, hx', fun y hy => hinj (hy.symm.trans hx')⟩
  · rintro ⟨x, hx, _⟩
    exact ⟨x, hx.trans (hvan_eq x).symm⟩

private theorem zeroLocus_nonempty_iff_ne_top {K : Type u} [Field K] [IsAlgClosed K]
    {σ : Type v} [Finite σ] (I : Ideal (MvPolynomial σ K)) :
    (MvPolynomial.zeroLocus K I).Nonempty ↔ I ≠ ⊤ := by
  rw [← Set.ne_empty_iff_nonempty, not_iff_not]
  constructor
  · intro hempty
    have hrad : I.radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I, hempty,
        MvPolynomial.vanishingIdeal_empty]
    exact Ideal.radical_eq_top.mp hrad
  · intro htop
    rw [htop, MvPolynomial.zeroLocus_top]
    rfl

/-- **Hilbert's Weak Nullstellensatz (Bézout Certificate Form):** over any algebraically closed
field `K`, a finite polynomial system `fs : ι → MvPolynomial σ K` has no common zero in `σ → K` if
and only if `1` lies in its ideal span (`∃ hs, ∑ j, hs j * fs j = 1`). -/
theorem hilbert_weak_nullstellensatz_bezout_iff {K : Type u} [Field K] [IsAlgClosed K]
    {σ : Type v} [Finite σ] {ι : Type*} [Fintype ι] (fs : ι → MvPolynomial σ K) :
    (∀ x : σ → K, ∃ j : ι, MvPolynomial.eval x (fs j) ≠ 0) ↔
      ∃ hs : ι → MvPolynomial σ K, ∑ j : ι, hs j * fs j = 1 := by
  let J : Ideal (MvPolynomial σ K) := Ideal.span (Set.range fs)
  have hnozero : (∀ x : σ → K, ∃ j : ι, MvPolynomial.eval x (fs j) ≠ 0) ↔ J = ⊤ := by
    rw [← not_iff_not]
    change (¬ ∀ x : σ → K, ∃ j : ι, MvPolynomial.eval x (fs j) ≠ 0) ↔ J ≠ ⊤
    rw [← zeroLocus_nonempty_iff_ne_top J]
    constructor
    · intro h
      push Not at h
      obtain ⟨x, hx⟩ := h
      refine ⟨x, ?_⟩
      rw [MvPolynomial.zeroLocus_span]
      rintro _ ⟨j, rfl⟩
      rw [MvPolynomial.aeval_eq_eval]
      exact hx j
    · rintro ⟨x, hx⟩ h
      rw [MvPolynomial.zeroLocus_span] at hx
      obtain ⟨j, hj⟩ := h x
      have hxj := hx (fs j) ⟨j, rfl⟩
      rw [MvPolynomial.aeval_eq_eval] at hxj
      exact hj hxj
  rw [hnozero, Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]

/-- **Elimination Ideal Closure Theorem:** for every `[Field K] [IsAlgClosed K]` and ideal
`I : Ideal (MvPolynomial (Fin (n + 1)) K)`, the Zariski closure of the coordinate projection
`z ↦ z ∘ Fin.castSucc` of `MvPolynomial.zeroLocus K I` is governed by the elimination ideal
`elimI := I.comap (MvPolynomial.rename Fin.castSucc)`, and projection preserves nonemptiness. -/
theorem elimination_ideal_closure {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :
    let elimI : Ideal (MvPolynomial (Fin n) K) :=
      I.comap (MvPolynomial.rename (Fin.castSucc : Fin n → Fin (n + 1))).toRingHom
    MvPolynomial.vanishingIdeal K
        ((fun z : Fin (n + 1) → K => z ∘ Fin.castSucc) '' MvPolynomial.zeroLocus K I) =
        elimI.radical ∧
      ((MvPolynomial.zeroLocus K I).Nonempty ↔ (MvPolynomial.zeroLocus K elimI).Nonempty) := by
  intro elimI
  refine ⟨?_, ?_⟩
  · ext f
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    have h1 : (∀ y ∈ (fun z : Fin (n + 1) → K => z ∘ Fin.castSucc) '' MvPolynomial.zeroLocus K I,
          MvPolynomial.aeval y f = 0) ↔
        MvPolynomial.rename Fin.castSucc f ∈
          MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      constructor
      · intro h z hz
        rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename, ← MvPolynomial.aeval_eq_eval]
        exact h (z ∘ Fin.castSucc) ⟨z, hz, rfl⟩
      · rintro h _ ⟨z, hz, rfl⟩
        have h' := h z hz
        rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename,
          ← MvPolynomial.aeval_eq_eval] at h'
        exact h'
    rw [h1, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I]
    simp only [elimI, Ideal.mem_radical_iff, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_pow]
  · rw [zeroLocus_nonempty_iff_ne_top I, zeroLocus_nonempty_iff_ne_top elimI]
    simp only [elimI, ne_eq, Ideal.eq_top_iff_one, Ideal.mem_comap, map_one]

/-- **Hypersurface Projection Lifting Lemma:** over an algebraically closed field `K`, any
hypersurface polynomial of degree `d ≥ 1` in the last coordinate `X_n` lifts every point `x` in
the basic open set where its leading `X_n`-coefficient does not vanish. -/
theorem exists_snoc_root_of_leadingCoeff_ne_zero {K : Type u} [Field K] [IsAlgClosed K]
    {n d : ℕ} (cs : Fin (d + 1) → MvPolynomial (Fin n) K) (x : Fin n → K)
    (hd : 1 ≤ d) (hlead : MvPolynomial.eval x (cs (Fin.last d)) ≠ 0) :
    ∃ t : K, MvPolynomial.eval (Fin.snoc x t)
      (∑ k : Fin (d + 1), MvPolynomial.rename Fin.castSucc (cs k) *
        MvPolynomial.X (Fin.last n) ^ k.val) = 0 := by
  let P : Polynomial K := ∑ k : Fin (d + 1), Polynomial.C (MvPolynomial.eval x (cs k)) *
    Polynomial.X ^ k.val
  have hPcoeff : ∀ k : ℕ, P.coeff k =
      if hk : k < d + 1 then MvPolynomial.eval x (cs ⟨k, hk⟩) else 0 := fun k => by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < d + 1
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj
        have hne : k ≠ j.val := fun h => hj (Fin.ext h.symm)
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hk, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : k ≠ j.val := by have := j.isLt; omega
      simp [hne]
  have hPdeg : P.natDegree = d := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by
      rw [hPcoeff d]
      simp only [Nat.lt_succ_self d, ↓reduceDIte]
      exact hlead))
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    change (Finset.univ.sup (Polynomial.natDegree ∘ fun k : Fin (d + 1) =>
      Polynomial.C (MvPolynomial.eval x (cs k)) * Polynomial.X ^ k.val)) ≤ d
    rw [Finset.sup_le_iff]
    intro k _
    dsimp only [Function.comp_apply]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.le_of_lt_succ k.isLt
  have hPdeg_ne : P.degree ≠ 0 := by
    have hPne : P ≠ 0 := fun h0 => by
      have hcd := hPcoeff d
      rw [h0, Polynomial.coeff_zero] at hcd
      simp only [Nat.lt_succ_self d, ↓reduceDIte] at hcd
      exact hlead hcd.symm
    rw [Polynomial.degree_eq_natDegree hPne, hPdeg]
    intro h0
    have hnat : d = 0 := WithBot.coe_eq_coe.mp h0
    omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P hPdeg_ne
  refine ⟨t, ?_⟩
  have heval : MvPolynomial.eval (Fin.snoc x t)
      (∑ k : Fin (d + 1), MvPolynomial.rename Fin.castSucc (cs k) *
        MvPolynomial.X (Fin.last n) ^ k.val) = P.eval t := by
    simp only [P, map_sum, map_mul, map_pow, MvPolynomial.eval_rename, MvPolynomial.eval_X,
      Fin.snoc_last, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcomp : Fin.snoc x t ∘ Fin.castSucc = x := by
      funext i; simp [Fin.snoc_castSucc]
    rw [hcomp]
  rw [heval]
  exact ht

/-! ### 2. Sharpness of the Ax–Grothendieck hypotheses (`Mathlib.FieldTheory.AxGrothendieck`) -/

/-- **Sharpness of Ax–Grothendieck Hypotheses (Char `0`, Char `p > 0`, and Converse Failure):**
`X ^ 3` on `ℚ`, Frobenius `X ^ p` on `RatFunc (ZMod p)`, and `X ^ 2 - X` on any algebraically
closed field `K`. -/
theorem ax_grothendieck_sharpness_counterexamples :
    (Function.Injective (fun q : ℚ => q ^ 3) ∧
      ¬ Function.Surjective (fun q : ℚ => q ^ 3) ∧
      ∀ q : ℚ, q ^ 3 ≠ 2) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        Function.Injective (fun r : RatFunc (ZMod p) => r ^ p) ∧
          ¬ Function.Surjective (fun r : RatFunc (ZMod p) => r ^ p) ∧
          ∀ r : RatFunc (ZMod p),
            r ^ p ≠ algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K],
        Function.Surjective (fun x : K => x ^ 2 - x) ∧
          ¬ Function.Injective (fun x : K => x ^ 2 - x) := by
  have hq_ne : ∀ q : ℚ, q ^ 3 ≠ 2 := by
    intro q hq
    have hnum : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
      have h1 : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
        have hq' := Rat.num_div_den q
        have hq2 : ((q.num : ℚ) / (q.den : ℚ)) ^ 3 = 2 := by rwa [hq']
        rw [div_pow] at hq2
        have hd : ((q.den : ℚ) ^ 3) ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr q.den_nz)
        exact (div_eq_iff hd).mp hq2
      have h2 : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast h1
      have h3 := congrArg Int.natAbs h2
      simpa [Int.natAbs_pow, Int.natAbs_mul] using h3
    have h2a : 2 ∣ q.num.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 3, hnum⟩
    have h2b : 2 ∣ q.den := by
      obtain ⟨k, hk⟩ := h2a
      have h4 : q.den ^ 3 = 2 * (2 * k ^ 3) := by rw [hk] at hnum; linarith
      exact Nat.prime_two.dvd_of_dvd_pow ⟨2 * k ^ 3, h4⟩
    have h2dvd1 : 2 ∣ 1 := q.reduced ▸ Nat.dvd_gcd h2a h2b
    omega
  refine ⟨⟨(Odd.strictMono_pow (by decide : Odd 3)).injective,
    fun hsurj => by obtain ⟨q, hq⟩ := hsurj 2; exact hq_ne q hq, hq_ne⟩, ?_, ?_⟩
  · intro p hp
    have hne : ∀ r : RatFunc (ZMod p),
        r ^ p ≠ algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X := by
      intro r hr
      have hnum : (r.num : Polynomial (ZMod p)) ^ p = Polynomial.X * r.denom ^ p := by
        have hr' := RatFunc.num_div_denom r
        have hr2 : (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r.num /
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r.denom) ^ p =
            algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X := by rwa [hr']
        rw [div_pow] at hr2
        have hdn : (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) r.denom) ^ p ≠ 0 :=
          pow_ne_zero p fun h0 =>
            RatFunc.denom_ne_zero r ((IsFractionRing.injective _ _) (h0.trans (map_zero _).symm))
        have heq := (div_eq_iff hdn).mp hr2
        rw [← map_pow, ← map_pow, ← map_mul] at heq
        exact IsFractionRing.injective _ _ heq
      have hdn0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
      have hdeg := congrArg Polynomial.natDegree hnum
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_mul (pow_ne_zero p hdn0),
        Polynomial.natDegree_pow] at hdeg
      have hp2 : 2 ≤ p := hp.out.two_le
      have hmod : (p * r.num.natDegree) % p = (p * r.denom.natDegree + 1) % p :=
        congrArg (· % p) hdeg
      rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
      omega
    have : CharP (RatFunc (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
    refine ⟨(frobenius (RatFunc (ZMod p)) p).injective, fun hsurj => ?_, hne⟩
    obtain ⟨r, hr⟩ := hsurj (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X)
    exact hne r hr
  · intro K _ _
    refine ⟨fun y => ?_, fun hinj => ?_⟩
    · let f : Polynomial K := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C y
      have hdeg : f.natDegree = 2 := by
        have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp)]
          simp
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [h1]), h1]
      have hdeg_ne : f.degree ≠ 0 := by
        have hf0 : f ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
        rw [Polynomial.degree_eq_natDegree hf0, hdeg]
        decide
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hdeg_ne
      refine ⟨x, ?_⟩
      rw [Polynomial.IsRoot.def] at hx
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hx
      exact hx
    · have h01 : (0 : K) ^ 2 - 0 = (1 : K) ^ 2 - 1 := by ring
      exact zero_ne_one (hinj h01)

/-! ### 3. Artin–Schreier orderings, Artin total positivity, and real-closed field theory -/

/-- For any field `K`, being formally real (`¬ IsSumNonzeroSq 0`) is equivalent to being semireal
(`-1` is not a sum of squares). -/
theorem isFormallyReal_iff_isSemireal (K : Type u) [Field K] :
    IsFormallyReal K ↔ IsSemireal K := by
  constructor
  · intro _
    refine ⟨fun {s} hs h1s => one_ne_zero (IsFormallyReal.eq_zero_of_add_right IsSumSq.one hs h1s)⟩
  · intro _
    refine IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs ha => ?_
    by_contra ha0
    have hmul : 1 + s * (a⁻¹ * a⁻¹) = 0 := by
      calc 1 + s * (a⁻¹ * a⁻¹)
          = (a * a + s) * (a⁻¹ * a⁻¹) := by
              rw [add_mul]
              congr 1
              calc (1 : K) = (a * a⁻¹) * (a * a⁻¹) := by rw [mul_inv_cancel₀ ha0, mul_one]
                _ = a * a * (a⁻¹ * a⁻¹) := by ring
        _ = 0 := by rw [ha, zero_mul]
    exact IsSumSq.one_add_ne_zero (hs.mul (IsSumSq.mul_self a⁻¹)) hmul

private theorem isOrdering_of_isPreordering_of_isSpanning {K : Type u} [Field K]
    {P : Subsemiring K} (hP : P.IsPreordering) (hS : P.IsSpanning) : P.IsOrdering := by
  refine Subsemiring.IsOrdering.of_isPrime_supportIdeal hS ?_
  have hbot : P.supportIdeal hS = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subsemiring.mem_supportIdeal, Subsemiring.mem_support] at hx
    exact Ideal.mem_bot.mpr (Subsemiring.isPointed_def.mp hP.isPointed hx.left hx.right)
  rw [hbot]
  exact Ideal.isPrime_bot

private def adjoinNegSubsemiring {K : Type u} [Field K] {T : Subsemiring K}
    (hT : T.IsPreordering) (a : K) : Subsemiring K where
  carrier := {z : K | ∃ t₁ ∈ T, ∃ t₂ ∈ T, z = t₁ - a * t₂}
  zero_mem' := ⟨0, T.zero_mem, 0, T.zero_mem, by ring⟩
  one_mem' := ⟨1, T.one_mem, 0, T.zero_mem, by ring⟩
  add_mem' := by
    rintro _ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact ⟨t₁ + s₁, T.add_mem ht₁ hs₁, t₂ + s₂, T.add_mem ht₂ hs₂, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact ⟨t₁ * s₁ + a * a * (t₂ * s₂),
      T.add_mem (T.mul_mem ht₁ hs₁) (T.mul_mem (hT.mul_self_mem a) (T.mul_mem ht₂ hs₂)),
      t₁ * s₂ + t₂ * s₁, T.add_mem (T.mul_mem ht₁ hs₂) (T.mul_mem ht₂ hs₁), by ring⟩

private theorem isPreordering_adjoinNeg {K : Type u} [Field K] {T : Subsemiring K}
    (hT : T.IsPreordering) {a : K} (ha : a ∉ T) :
    (adjoinNegSubsemiring hT a).IsPreordering where
  mem_of_isSquare {_} hx := ⟨_, hT.mem_of_isSquare hx, 0, T.zero_mem, by ring⟩
  neg_one_notMem := by
    rintro ⟨t₁, ht₁, t₂, ht₂, hEq⟩
    by_cases ht₂0 : t₂ = 0
    · rw [ht₂0, mul_zero, sub_zero] at hEq
      exact hT.neg_one_notMem (hEq ▸ ht₁)
    · have ha_eq : a = (t₁ + 1) * t₂ * (t₂⁻¹ * t₂⁻¹) := by
        have h1 : a * t₂ = t₁ + 1 := by linear_combination hEq
        calc a = a * (t₂ * t₂⁻¹) * (t₂ * t₂⁻¹) := by rw [mul_inv_cancel₀ ht₂0, mul_one, mul_one]
          _ = (a * t₂) * t₂ * (t₂⁻¹ * t₂⁻¹) := by ring
          _ = (t₁ + 1) * t₂ * (t₂⁻¹ * t₂⁻¹) := by rw [h1]
      exact ha (ha_eq ▸ T.mul_mem (T.mul_mem (T.add_mem ht₁ T.one_mem) ht₂)
        (hT.mul_self_mem t₂⁻¹))

/-- **Artin–Schreier Preordering Extension Theorem (Zorn's Lemma):** every preordering `T` on a
field `K` extends to a field ordering `P ≥ T`. -/
theorem exists_le_isOrdering_of_isPreordering {K : Type u} [Field K]
    {T : Subsemiring K} (hT : T.IsPreordering) :
    ∃ P : Subsemiring K, T ≤ P ∧ P.IsOrdering := by
  let S : Set (Subsemiring K) := {U : Subsemiring K | T ≤ U ∧ U.IsPreordering}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hch y₀ hy₀
    let ub : Subsemiring K :=
      { carrier := ⋃ U ∈ c, (U : Set K)
        zero_mem' := Set.mem_biUnion hy₀ y₀.zero_mem
        one_mem' := Set.mem_biUnion hy₀ y₀.one_mem
        add_mem' := fun {a b} ha hb => by
          obtain ⟨U₁, hU₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
          obtain ⟨U₂, hU₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
          rcases hch.total hU₁ hU₂ with h12 | h21
          · exact Set.mem_biUnion hU₂ (U₂.add_mem (h12 ha₁) hb₂)
          · exact Set.mem_biUnion hU₁ (U₁.add_mem ha₁ (h21 hb₂))
        mul_mem' := fun {a b} ha hb => by
          obtain ⟨U₁, hU₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
          obtain ⟨U₂, hU₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
          rcases hch.total hU₁ hU₂ with h12 | h21
          · exact Set.mem_biUnion hU₂ (U₂.mul_mem (h12 ha₁) hb₂)
          · exact Set.mem_biUnion hU₁ (U₁.mul_mem ha₁ (h21 hb₂)) }
    have hub_le : T ≤ ub := fun x hx => Set.mem_biUnion hy₀ ((hcS hy₀).left hx)
    have hub_pre : ub.IsPreordering :=
      { mem_of_isSquare := fun hx => Set.mem_biUnion hy₀ ((hcS hy₀).right.mem_of_isSquare hx)
        neg_one_notMem := fun h => by
          obtain ⟨U, hU, hmem⟩ := Set.mem_iUnion₂.mp h
          exact (hcS hU).right.neg_one_notMem hmem }
    exact ⟨ub, ⟨hub_le, hub_pre⟩, fun U hU x hx => Set.mem_biUnion hU hx⟩
  obtain ⟨P, _, hPmax⟩ := zorn_le_nonempty₀ S hchain T ⟨le_rfl, hT⟩
  obtain ⟨hTP, hPpre⟩ := hPmax.prop
  have hPspan : P.IsSpanning := by
    rw [Subsemiring.isSpanning_def]
    intro a
    by_cases ha : a ∈ P
    · exact Or.inl ha
    · right
      let P' : Subsemiring K := adjoinNegSubsemiring hPpre a
      have hP'pre : P'.IsPreordering := isPreordering_adjoinNeg hPpre ha
      have hPP' : P ≤ P' := fun x hx => ⟨x, hx, 0, P.zero_mem, by ring⟩
      have hEq : P = P' := hPmax.eq_of_le ⟨hTP.trans hPP', hP'pre⟩ hPP'
      rw [hEq]
      exact ⟨0, P.zero_mem, 1, P.one_mem, by ring⟩
  exact ⟨P, hTP, isOrdering_of_isPreordering_of_isSpanning hPpre hPspan⟩

/-- **Artin–Schreier Ordering Criterion (1926, `iff`):** a field `K` admits an ordering if and
only if `K` is semireal (`-1` is not a sum of squares). -/
theorem artin_schreier_exists_isOrdering_iff (K : Type u) [Field K] :
    (∃ P : Subsemiring K, P.IsOrdering) ↔ IsSemireal K := by
  constructor
  · rintro ⟨P, hP⟩
    exact IsSemireal.of_not_isSumSq_neg_one fun h =>
      hP.isPreordering.neg_one_notMem (hP.isPreordering.mem_of_isSumSq h)
  · intro _
    have hpre : (Subsemiring.sumSq K).IsPreordering :=
      Subsemiring.IsPreordering.of_sumSq_le le_rfl (by
        rw [Subsemiring.mem_sumSq]
        exact IsSemireal.not_isSumSq_neg_one K)
    obtain ⟨P, _, hP⟩ := exists_le_isOrdering_of_isPreordering hpre
    exact ⟨P, hP⟩

/-- **Preordering Intersection Theorem:** in a field `K`, any preordering `T` equals the
intersection of all field orderings `P ≥ T`. -/
theorem mem_isPreordering_iff_forall_isOrdering {K : Type u} [Field K]
    {T : Subsemiring K} (hT : T.IsPreordering) (a : K) :
    (∀ P : Subsemiring K, T ≤ P → P.IsOrdering → a ∈ P) ↔ a ∈ T := by
  constructor
  · intro hall
    by_contra hnot
    have hpre1 : (adjoinNegSubsemiring hT a).IsPreordering := isPreordering_adjoinNeg hT hnot
    obtain ⟨P, hsub, hP⟩ := exists_le_isOrdering_of_isPreordering hpre1
    have hTP : T ≤ P := fun x hx => hsub ⟨x, hx, 0, T.zero_mem, by ring⟩
    have hna : -a ∈ P := hsub ⟨0, T.zero_mem, 1, T.one_mem, by ring⟩
    have ha : a ∈ P := hall P hTP hP
    have ha0 : a = 0 := Subsemiring.isPointed_def.mp hP.isPreordering.isPointed ha hna
    exact hnot (ha0 ▸ T.zero_mem)
  · intro ha P hTP _
    exact hTP ha

/-- **E. Artin's Exact Total-Positivity Theorem (1927, `iff`):** in a semireal field `K`, an
element `a : K` belongs to every ordering of `K` iff `a` is a sum of squares in `K`. -/
theorem artin_totally_positive_iff_isSumSq {K : Type u} [Field K] [IsSemireal K] (a : K) :
    (∀ P : Subsemiring K, P.IsOrdering → a ∈ P) ↔ IsSumSq a := by
  have hpre : (Subsemiring.sumSq K).IsPreordering :=
    Subsemiring.IsPreordering.of_sumSq_le le_rfl (by
      rw [Subsemiring.mem_sumSq]
      exact IsSemireal.not_isSumSq_neg_one K)
  have hmem := mem_isPreordering_iff_forall_isOrdering hpre a
  rw [Subsemiring.mem_sumSq] at hmem
  refine Iff.trans ⟨fun h P _ hP => h P hP, fun h P hP => h P hP.isPreordering.sumSq_le hP⟩ hmem

private theorem leadingCoeff_mul_pos_of_nonneg {p₁ q₁ q₂ : Polynomial ℚ}
    (hp₁0 : p₁ ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hp₁ : 0 ≤ p₁.leadingCoeff * q₁.leadingCoeff) :
    0 < (p₁ * q₂).leadingCoeff * (q₁ * q₂).leadingCoeff := by
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
  have hne : p₁.leadingCoeff * q₁.leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp₁0)
      (Polynomial.leadingCoeff_ne_zero.mpr hq₁)
  have hpos : 0 < p₁.leadingCoeff * q₁.leadingCoeff := lt_of_le_of_ne hp₁ hne.symm
  have hsq : 0 < q₂.leadingCoeff ^ 2 :=
    sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq₂)
  have heq : (p₁.leadingCoeff * q₂.leadingCoeff) * (q₁.leadingCoeff * q₂.leadingCoeff) =
      (p₁.leadingCoeff * q₁.leadingCoeff) * q₂.leadingCoeff ^ 2 := by ring
  rw [heq]
  exact mul_pos hpos hsq

private theorem ratFunc_lc_sign_wellDefined {p₁ q₁ p₂ q₂ : Polynomial ℚ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (heq : algebraMap (Polynomial ℚ) (RatFunc ℚ) p₁ / algebraMap (Polynomial ℚ) (RatFunc ℚ) q₁ =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) p₂ / algebraMap (Polynomial ℚ) (RatFunc ℚ) q₂) :
    0 ≤ p₁.leadingCoeff * q₁.leadingCoeff ↔ 0 ≤ p₂.leadingCoeff * q₂.leadingCoeff := by
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  have hq₁' : ι q₁ ≠ 0 := fun h0 => hq₁ (hι_inj (h0.trans (map_zero ι).symm))
  have hq₂' : ι q₂ ≠ 0 := fun h0 => hq₂ (hι_inj (h0.trans (map_zero ι).symm))
  have hcross : p₁ * q₂ = p₂ * q₁ := by
    have h1 : ι p₁ * ι q₂ = ι p₂ * ι q₁ := (div_eq_div_iff hq₁' hq₂').mp heq
    rw [← map_mul, ← map_mul] at h1
    exact hι_inj h1
  have hlc : p₁.leadingCoeff * q₂.leadingCoeff = p₂.leadingCoeff * q₁.leadingCoeff := by
    have h := congrArg Polynomial.leadingCoeff hcross
    simpa only [Polynomial.leadingCoeff_mul] using h
  have hsq : (p₁.leadingCoeff * q₁.leadingCoeff) * q₂.leadingCoeff ^ 2 =
      (p₂.leadingCoeff * q₂.leadingCoeff) * q₁.leadingCoeff ^ 2 := by
    calc (p₁.leadingCoeff * q₁.leadingCoeff) * q₂.leadingCoeff ^ 2
        = (p₁.leadingCoeff * q₂.leadingCoeff) * (q₁.leadingCoeff * q₂.leadingCoeff) := by ring
      _ = (p₂.leadingCoeff * q₁.leadingCoeff) * (q₁.leadingCoeff * q₂.leadingCoeff) := by rw [hlc]
      _ = (p₂.leadingCoeff * q₂.leadingCoeff) * q₁.leadingCoeff ^ 2 := by ring
  have hpos1 : 0 < q₁.leadingCoeff ^ 2 :=
    sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq₁)
  have hpos2 : 0 < q₂.leadingCoeff ^ 2 :=
    sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq₂)
  exact ⟨fun h => nonneg_of_mul_nonneg_left (hsq ▸ mul_nonneg h (le_of_lt hpos2)) hpos1,
    fun h => nonneg_of_mul_nonneg_left (hsq.symm ▸ mul_nonneg h (le_of_lt hpos1)) hpos2⟩

private theorem ratFunc_lc_sign_add {p₁ q₁ p₂ q₂ : Polynomial ℚ}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hp₁ : 0 ≤ p₁.leadingCoeff * q₁.leadingCoeff) (hp₂ : 0 ≤ p₂.leadingCoeff * q₂.leadingCoeff) :
    0 ≤ (p₁ * q₂ + p₂ * q₁).leadingCoeff * (q₁ * q₂).leadingCoeff := by
  by_cases hp₁0 : p₁ = 0
  · subst hp₁0
    simp only [zero_mul, zero_add, Polynomial.leadingCoeff_mul]
    have h : (p₂.leadingCoeff * q₁.leadingCoeff) * (q₁.leadingCoeff * q₂.leadingCoeff) =
        (p₂.leadingCoeff * q₂.leadingCoeff) * q₁.leadingCoeff ^ 2 := by ring
    rw [h]
    exact mul_nonneg hp₂ (sq_nonneg _)
  · by_cases hp₂0 : p₂ = 0
    · subst hp₂0
      simp only [zero_mul, add_zero, Polynomial.leadingCoeff_mul]
      have h : (p₁.leadingCoeff * q₂.leadingCoeff) * (q₁.leadingCoeff * q₂.leadingCoeff) =
          (p₁.leadingCoeff * q₁.leadingCoeff) * q₂.leadingCoeff ^ 2 := by ring
      rw [h]
      exact mul_nonneg hp₁ (sq_nonneg _)
    · have h1pos : 0 < (p₁ * q₂).leadingCoeff * (q₁ * q₂).leadingCoeff :=
        leadingCoeff_mul_pos_of_nonneg hp₁0 hq₁ hq₂ hp₁
      have h2pos : 0 < (p₂ * q₁).leadingCoeff * (q₁ * q₂).leadingCoeff := by
        have h := leadingCoeff_mul_pos_of_nonneg hp₂0 hq₂ hq₁ hp₂
        rwa [mul_comm q₂ q₁] at h
      rcases lt_trichotomy (p₁ * q₂).natDegree (p₂ * q₁).natDegree with hlt | heq | hgt
      · rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt)]
        exact le_of_lt h2pos
      · have hsum_ne : (p₁ * q₂).leadingCoeff + (p₂ * q₁).leadingCoeff ≠ 0 := by
          intro h0
          have hmul : ((p₁ * q₂).leadingCoeff + (p₂ * q₁).leadingCoeff) *
              (q₁ * q₂).leadingCoeff = 0 := by rw [h0, zero_mul]
          linarith
        have hlc_sum : (p₁ * q₂ + p₂ * q₁).leadingCoeff =
            (p₁ * q₂).leadingCoeff + (p₂ * q₁).leadingCoeff := by
          rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, Polynomial.leadingCoeff]
          have hdeg : (p₁ * q₂ + p₂ * q₁).natDegree = (p₁ * q₂).natDegree := by
            refine le_antisymm
              ((Polynomial.natDegree_add_le _ _).trans (by rw [heq, max_self]))
              (Polynomial.le_natDegree_of_ne_zero ?_)
            rw [Polynomial.coeff_add, heq]
            rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, heq] at hsum_ne
            exact hsum_ne
          rw [hdeg, Polynomial.coeff_add, heq]
        rw [hlc_sum, add_mul]
        linarith
      · rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hgt)]
        exact le_of_lt h1pos

private theorem ratFunc_ordering_aux :
    ∃ P : Subsemiring (RatFunc ℚ), P.IsOrdering ∧
      algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X ∈ P := by
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  let P : Subsemiring (RatFunc ℚ) :=
    { carrier := {r | ∃ p q : Polynomial ℚ, q ≠ 0 ∧ r = ι p / ι q ∧
        0 ≤ p.leadingCoeff * q.leadingCoeff}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl, hp₁⟩ ⟨p₂, q₂, hq₂, rfl, hp₂⟩
        have hq₁' : ι q₁ ≠ 0 := fun h0 => hq₁ (hι_inj (h0.trans (map_zero ι).symm))
        have hq₂' : ι q₂ ≠ 0 := fun h0 => hq₂ (hι_inj (h0.trans (map_zero ι).symm))
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_,
          ratFunc_lc_sign_add hq₁ hq₂ hp₁ hp₂⟩
        rw [div_add_div _ _ hq₁' hq₂', map_add, map_mul, map_mul, map_mul]; ring
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl, hp₁⟩ ⟨p₂, q₂, hq₂, rfl, hp₂⟩
        refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by rw [div_mul_div_comm, map_mul, map_mul],
          ?_⟩
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
        have h : (p₁.leadingCoeff * p₂.leadingCoeff) * (q₁.leadingCoeff * q₂.leadingCoeff) =
            (p₁.leadingCoeff * q₁.leadingCoeff) * (p₂.leadingCoeff * q₂.leadingCoeff) := by ring
        rw [h]; exact mul_nonneg hp₁ hp₂ }
  have hPspan : P.IsSpanning := by
    rw [Subsemiring.isSpanning_def]
    intro r
    have hr := RatFunc.num_div_denom r
    have hq : r.denom ≠ 0 := RatFunc.denom_ne_zero r
    rcases le_total 0 (r.num.leadingCoeff * r.denom.leadingCoeff) with hle | hge
    · exact Or.inl ⟨r.num, r.denom, hq, hr.symm, hle⟩
    · exact Or.inr ⟨-r.num, r.denom, hq, by rw [map_neg, neg_div, hr],
        by rw [Polynomial.leadingCoeff_neg, neg_mul]; linarith⟩
  have hPneg1 : (-1 : RatFunc ℚ) ∉ P := by
    rintro ⟨p, q, hq, heq, hpq⟩
    have hneg : 0 ≤ (-1 : Polynomial ℚ).leadingCoeff * (1 : Polynomial ℚ).leadingCoeff :=
      (ratFunc_lc_sign_wellDefined one_ne_zero hq (by simpa using heq)).mpr hpq
    simp only [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_one, mul_one] at hneg
    linarith
  have hPpre : P.IsPreordering :=
    Subsemiring.IsPreordering.of_sumSq_le hPspan.sumSq_le hPneg1
  exact ⟨P, isOrdering_of_isPreordering_of_isSpanning hPpre hPspan,
    ⟨Polynomial.X, 1, one_ne_zero, by simp [ι], by simp⟩⟩

/-- **Concrete Orderings and Sum-of-Squares Positivity on `ℚ` and `ℚ(X)`:**
`ℚ` has the unique ordering `Subsemiring.nonneg ℚ` with Lagrange's 4-square characterization;
`RatFunc ℚ` is semireal and admits distinct orderings separating `X` and `-X`. -/
theorem rat_and_ratFunc_artin_positivity :
    (∀ P : Subsemiring ℚ, P.IsOrdering ↔ P = Subsemiring.nonneg ℚ) ∧
      (∀ q : ℚ, 0 ≤ q ↔ ∃ a b c d : ℚ, q = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ∧
      IsSemireal (RatFunc ℚ) ∧
      ∃ P₁ P₂ : Subsemiring (RatFunc ℚ),
        P₁.IsOrdering ∧ P₂.IsOrdering ∧
          algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X ∈ P₁ ∧
          -(algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) ∈ P₂ ∧ P₁ ≠ P₂ := by
  have hQord : (Subsemiring.nonneg ℚ).IsOrdering := by
    have hpre : (Subsemiring.nonneg ℚ).IsPreordering :=
      { mem_of_isSquare := fun hx => hx.nonneg
        neg_one_notMem := by simp }
    exact isOrdering_of_isPreordering_of_isSpanning hpre (Subsemiring.IsSpanning.nonneg ℚ)
  have h4sq : ∀ q : ℚ, 0 ≤ q ↔ ∃ a b c d : ℚ, q = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    intro q
    constructor
    · intro hq
      have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
      obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares (q.num.natAbs * q.den)
      refine ⟨(a : ℚ) / q.den, (b : ℚ) / q.den, (c : ℚ) / q.den, (d : ℚ) / q.den, ?_⟩
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hnat : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 =
          (q.num : ℚ) * (q.den : ℚ) := by
        have h1 : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℚ) =
            ((q.num.natAbs * q.den : ℕ) : ℚ) := by exact_mod_cast habcd
        have h2 : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum]
        push_cast at h1
        rw [h2] at h1
        exact h1
      calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        _ = ((q.num : ℚ) * (q.den : ℚ)) / (q.den : ℚ) ^ 2 := by
            rw [sq, mul_div_mul_right _ _ hd]
        _ = ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) / (q.den : ℚ) ^ 2 := by
            rw [hnat]
        _ = ((a : ℚ) / q.den) ^ 2 + ((b : ℚ) / q.den) ^ 2 +
            ((c : ℚ) / q.den) ^ 2 + ((d : ℚ) / q.den) ^ 2 := by
            simp only [div_pow, add_div]
    · rintro ⟨a, b, c, d, rfl⟩
      positivity
  have hQuniq : ∀ P : Subsemiring ℚ, P.IsOrdering ↔ P = Subsemiring.nonneg ℚ := by
    intro P
    refine ⟨fun hP => ?_, fun h => h ▸ hQord⟩
    have h4mem : ∀ q : ℚ, 0 ≤ q → q ∈ P := fun q hq => by
      obtain ⟨a, b, c, d, rfl⟩ := (h4sq q).mp hq
      exact P.add_mem (P.add_mem (P.add_mem (hP.isPreordering.pow_two_mem a)
        (hP.isPreordering.pow_two_mem b)) (hP.isPreordering.pow_two_mem c))
        (hP.isPreordering.pow_two_mem d)
    ext q
    rw [Subsemiring.mem_nonneg]
    refine ⟨fun hq => ?_, h4mem q⟩
    by_contra hlt
    push Not at hlt
    have hq0 : q = 0 :=
      Subsemiring.isPointed_def.mp hP.isPreordering.isPointed hq (h4mem (-q) (by linarith))
    linarith
  obtain ⟨P₁, hP₁, hXP₁⟩ := ratFunc_ordering_aux
  have hRFsr : IsSemireal (RatFunc ℚ) :=
    (artin_schreier_exists_isOrdering_iff (RatFunc ℚ)).mp ⟨P₁, hP₁⟩
  -- Pull back `P₁` along the sign-flip automorphism `X ↦ -X` to get `P₂` with `-X ∈ P₂`.
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  let negXPoly : Polynomial ℚ →+* Polynomial ℚ :=
    Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)
  have hnegX_comp : negXPoly.comp negXPoly = RingHom.id (Polynomial ℚ) := by
    ext
    · simp [negXPoly]
    · simp [negXPoly]
  have hnegX_inj : Function.Injective negXPoly :=
    Function.LeftInverse.injective (g := negXPoly) fun p => by
      have := RingHom.congr_fun hnegX_comp p
      simpa using this
  have hφ_inj : Function.Injective (ι.comp negXPoly) :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp hnegX_inj
  let φ : RatFunc ℚ →+* RatFunc ℚ := IsFractionRing.lift hφ_inj
  have hφX : φ (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) =
      -(algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) := by
    dsimp only [φ]
    rw [IsFractionRing.lift_algebraMap hφ_inj]
    change ι (Polynomial.eval₂ Polynomial.C (-Polynomial.X) Polynomial.X) = _
    rw [Polynomial.eval₂_X, map_neg]
  let P₂ : Subsemiring (RatFunc ℚ) := P₁.comap φ
  have hP₂span : P₂.IsSpanning := by
    rw [Subsemiring.isSpanning_def]
    intro r
    rcases Subsemiring.isSpanning_def.mp hP₁.isSpanning (φ r) with h | h
    · exact Or.inl h
    · exact Or.inr (show φ (-r) ∈ P₁ by rwa [map_neg])
  have hP₂pre : P₂.IsPreordering :=
    Subsemiring.IsPreordering.of_sumSq_le hP₂span.sumSq_le (fun h => by
      change φ (-1) ∈ P₁ at h
      rw [map_neg, map_one] at h
      exact hP₁.isPreordering.neg_one_notMem h)
  have hP₂ : P₂.IsOrdering := isOrdering_of_isPreordering_of_isSpanning hP₂pre hP₂span
  have hnXP₂ : -(algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X) ∈ P₂ := by
    change φ (-(algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X)) ∈ P₁
    rw [map_neg, hφX, neg_neg]
    exact hXP₁
  have hne : P₁ ≠ P₂ := fun heq => by
    have hX0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X = 0 :=
      Subsemiring.isPointed_def.mp hP₁.isPreordering.isPointed hXP₁ (heq ▸ hnXP₂)
    exact Polynomial.X_ne_zero
      ((IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)) (hX0.trans (map_zero _).symm))
  exact ⟨hQuniq, h4sq, hRFsr, P₁, P₂, hP₁, hP₂, hXP₁, hnXP₂, hne⟩

/-- **Unique Ordering on a Real-Closed Field:** on every `[IsRealClosed R]`, sums of squares
coincide with squares and `Subsemiring.sumSq R` is the unique ordering on `R`. -/
theorem isRealClosed_unique_isOrdering (R : Type u) [Field R] [IsRealClosed R] :
    (Subsemiring.sumSq R).IsOrdering ∧
      (∀ a : R, IsSumSq a ↔ IsSquare a) ∧
      ∀ P : Subsemiring R, P.IsOrdering ↔ P = Subsemiring.sumSq R := by
  have hFR : IsFormallyReal R := (isFormallyReal_iff_isSemireal R).mpr inferInstance
  have hpre : (Subsemiring.sumSq R).IsPreordering :=
    Subsemiring.IsPreordering.of_sumSq_le le_rfl (by
      rw [Subsemiring.mem_sumSq]
      exact IsSemireal.not_isSumSq_neg_one R)
  have hspan : (Subsemiring.sumSq R).IsSpanning := by
    rw [Subsemiring.isSpanning_def]
    intro a
    rcases IsRealClosed.isSquare_or_isSquare_neg a with h | h
    · exact Or.inl (Subsemiring.mem_sumSq.mpr h.isSumSq)
    · exact Or.inr (Subsemiring.mem_sumSq.mpr h.isSumSq)
  have hord : (Subsemiring.sumSq R).IsOrdering :=
    isOrdering_of_isPreordering_of_isSpanning hpre hspan
  have hsq_iff : ∀ a : R, IsSumSq a ↔ IsSquare a := fun a => by
    refine ⟨fun ha => ?_, fun ha => ha.isSumSq⟩
    rcases IsRealClosed.isSquare_or_isSquare_neg a with h | h
    · exact h
    · have ha0 : a = 0 := IsFormallyReal.eq_zero_of_isSumSq_of_isSumSq_neg ha h.isSumSq
      exact ha0 ▸ IsSquare.zero
  refine ⟨hord, hsq_iff, fun P => ⟨fun hP => ?_, fun h => h ▸ hord⟩⟩
  ext a
  refine ⟨fun ha => ?_, fun ha => hP.isPreordering.sumSq_le ha⟩
  rcases Subsemiring.isSpanning_def.mp hspan a with h | h
  · exact h
  · have hna : -a ∈ P := hP.isPreordering.sumSq_le h
    have ha0 : a = 0 := Subsemiring.isPointed_def.mp hP.isPreordering.isPointed ha hna
    exact ha0 ▸ (Subsemiring.sumSq R).zero_mem


/-- Every real-closed field `R` (`IsRealClosed R`) carries a canonical linear order making it a
strictly ordered ring (`0 ≤ x ↔ IsSquare x`). -/
theorem isRealClosed_exists_linearOrder (R : Type u) [Field R] [IsRealClosed R] :
    ∃ (instLO : LinearOrder R),
      let _ : LinearOrder R := instLO
      IsStrictOrderedRing R ∧ ∀ x : R, 0 ≤ x ↔ IsSquare x := by
  have hord : (Subsemiring.sumSq R).IsOrdering := (isRealClosed_unique_isOrdering R).left
  let _ : DecidablePred (· ∈ (Subsemiring.sumSq R).toAddSubmonoid) := Classical.decPred _
  let instLO : LinearOrder R :=
    LinearOrder.ofAddSubmonoid hord.isPreordering.isPointed hord.isSpanning
  let _ : LinearOrder R := instLO
  have _ : IsOrderedRing R := IsOrderedRing.ofSubsemiring hord.isPreordering.isPointed
  have _ : IsStrictOrderedRing R := IsOrderedRing.toIsStrictOrderedRing R
  exact ⟨instLO, inferInstance, fun _ => IsRealClosed.nonneg_iff_isSquare⟩

/-- Every element of `QuadraticAlgebra R (-1) 0` has a square root when `IsRealClosed R`. -/
private theorem exists_sq_eq_quadraticAlgebra_neg_one {R : Type u} [Field R] [IsRealClosed R] :
    letI : Fact (¬ IsSquare (-1 : R)) :=
      ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
    ∀ z : QuadraticAlgebra R (-1) 0, ∃ w : QuadraticAlgebra R (-1) 0, w ^ 2 = z := by
  let _ : Fact (¬ IsSquare (-1 : R)) :=
    ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
  obtain ⟨instLO, instSOR, h0le⟩ := isRealClosed_exists_linearOrder R
  let _ : LinearOrder R := instLO
  let _ : IsStrictOrderedRing R := instSOR
  have hsq_pos : ∀ x : R, 0 ≤ x → ∃ t : R, 0 ≤ t ∧ t ^ 2 = x := fun x hx => by
    obtain ⟨t, ht⟩ := (h0le x).mp hx
    rcases le_total 0 t with ht0 | ht0
    · exact ⟨t, ht0, by rw [sq, ht]⟩
    · exact ⟨-t, by linarith, by rw [sq, neg_mul_neg, ht]⟩
  intro ⟨a, b⟩
  obtain ⟨r, hr0, hr2⟩ := hsq_pos (a ^ 2 + b ^ 2) (by positivity)
  have hra : a ≤ r := by
    by_contra hlt
    push Not at hlt
    have h1 : r ^ 2 < a ^ 2 := by nlinarith
    have h2 : 0 ≤ b ^ 2 := sq_nonneg b
    linarith
  have hrna : -a ≤ r := by
    by_contra hlt
    push Not at hlt
    have h1 : r ^ 2 < (-a) ^ 2 := by nlinarith
    have h2 : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith
  have h2pos : (0 : R) < 2 := by linarith [zero_lt_one (α := R)]
  have h2ne : (2 : R) ≠ 0 := ne_of_gt h2pos
  obtain ⟨u, hu0, hu2⟩ := hsq_pos ((r + a) / 2) (div_nonneg (by linarith) (le_of_lt h2pos))
  obtain ⟨v, hv0, hv2⟩ := hsq_pos ((r - a) / 2) (div_nonneg (by linarith) (le_of_lt h2pos))
  have h2uv_sq : (2 * u * v) ^ 2 = b ^ 2 := by
    calc (2 * u * v) ^ 2 = 4 * u ^ 2 * v ^ 2 := by ring
      _ = 4 * ((r + a) / 2) * ((r - a) / 2) := by rw [hu2, hv2]
      _ = r ^ 2 - a ^ 2 := by field_simp [h2ne]; ring
      _ = b ^ 2 := by linarith
  have h2uv_nonneg : 0 ≤ 2 * u * v := by positivity
  by_cases hb : 0 ≤ b
  · have h2uv : 2 * u * v = b := by nlinarith
    refine ⟨⟨u, v⟩, ?_⟩
    rw [sq]
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [QuadraticAlgebra.re_mul]
      have hsq : u * u + -1 * v * v = u ^ 2 - v ^ 2 := by ring
      rw [hsq, hu2, hv2]
      field_simp [h2ne]; ring
    · simp only [QuadraticAlgebra.im_mul]
      linarith
  · have h2uv : 2 * u * v = -b := by nlinarith
    refine ⟨⟨u, -v⟩, ?_⟩
    rw [sq]
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [QuadraticAlgebra.re_mul]
      have hsq : u * u + -1 * -v * -v = u ^ 2 - v ^ 2 := by ring
      rw [hsq, hu2, hv2]
      field_simp [h2ne]; ring
    · simp only [QuadraticAlgebra.im_mul]
      linarith

/-- Every monic quadratic over `QuadraticAlgebra R (-1) 0` has a root when `IsRealClosed R`. -/
private theorem exists_root_quadratic_quadraticAlgebra_neg_one {R : Type u} [Field R]
    [IsRealClosed R] :
    letI : Fact (¬ IsSquare (-1 : R)) :=
      ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
    ∀ s p : QuadraticAlgebra R (-1) 0,
      ∃ z : QuadraticAlgebra R (-1) 0, z ^ 2 - s * z + p = 0 := by
  let _ : Fact (¬ IsSquare (-1 : R)) :=
    ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
  have h2ne : (2 : QuadraticAlgebra R (-1) 0) ≠ 0 := by
    intro h0
    have hre : (2 : R) = 0 := congrArg QuadraticAlgebra.re h0
    have h2R : ((2 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    exact h2R (by simp [hre])
  intro s p
  obtain ⟨w, hw⟩ := exists_sq_eq_quadraticAlgebra_neg_one ((s / 2) ^ 2 - p)
  refine ⟨s / 2 + w, ?_⟩
  calc (s / 2 + w) ^ 2 - s * (s / 2 + w) + p
      = w ^ 2 - ((s / 2) ^ 2 - p) + (s / 2 * 2 - s) * (s / 2 + w) := by ring
    _ = 0 := by rw [hw, sub_self, zero_add, div_mul_cancel₀ _ h2ne, sub_self, zero_mul]

private theorem two_mul_card_lt_pairs_fin (n : ℕ) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd).card = n * (n - 1) := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
  have hlt_gt : pairs.card =
      (Finset.univ.filter fun p : Fin n × Fin n => p.snd < p.fst).card := by
    refine Finset.card_bij (fun p _ => (p.snd, p.fst)) ?_ ?_ ?_
    · intro p hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      exact ⟨(p.snd, p.fst), by
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n => p.fst = p.snd).card = n := by
    refine (Finset.card_bij (fun p _ => p.fst) (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
    · intro i _; exact ⟨(i, i), by simp, rfl⟩
  have hunion : (pairs ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.snd < p.fst)) ∪
      (Finset.univ.filter fun p : Fin n × Fin n => p.fst = p.snd) = Finset.univ := by
    ext p
    simp only [pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.fst p.snd with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj1 : Disjoint pairs (Finset.univ.filter fun p : Fin n × Fin n => p.snd < p.fst) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
  have hdisj2 : Disjoint (pairs ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.snd < p.fst))
      (Finset.univ.filter fun p : Fin n × Fin n => p.fst = p.snd) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.elim (fun hlt => ne_of_lt hlt h2) (fun hgt => ne_of_gt hgt h2)
  have hcard_tot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← hlt_gt, hdiag] at hcard_tot
  cases n with
  | zero => simp at hcard_tot ⊢
  | succ n' => simp only [Nat.add_sub_cancel]; nlinarith

private theorem laplace_polyC_coeff_isSymmetric {R : Type u} [CommRing R] (n : ℕ) (c : R) (d : ℕ) :
    ((∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.fst < p.snd),
      (Polynomial.X - Polynomial.C
        (MvPolynomial.X p.fst + MvPolynomial.X p.snd +
          MvPolynomial.C c * MvPolynomial.X p.fst * MvPolynomial.X p.snd))).coeff d).IsSymmetric :=
  by
  intro σ
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
  let polyC : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ p ∈ pairs, (Polynomial.X - Polynomial.C
      (MvPolynomial.X p.fst + MvPolynomial.X p.snd +
        MvPolynomial.C c * MvPolynomial.X p.fst * MvPolynomial.X p.snd))
  have hmap_poly : polyC.map (MvPolynomial.rename σ).toRingHom = polyC := by
    simp only [polyC, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    let φ : Fin n × Fin n → Fin n × Fin n := fun p =>
      if σ p.fst < σ p.snd then (σ p.fst, σ p.snd) else (σ p.snd, σ p.fst)
    refine Finset.prod_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hne : σ p.fst ≠ σ p.snd := fun h => ne_of_lt hp (σ.injective h)
      dsimp only [φ]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    · intro p₁ hp₁ p₂ hp₂ hφ
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      dsimp only [φ] at hφ
      split_ifs at hφ with h1 h2
      · exact Prod.ext (σ.injective (congrArg Prod.fst hφ)) (σ.injective (congrArg Prod.snd hφ))
      · exfalso
        have hfst := σ.injective (congrArg Prod.fst hφ)
        have hsnd := σ.injective (congrArg Prod.snd hφ)
        exact lt_asymm hp₁ (hfst ▸ hsnd ▸ hp₂)
      · exfalso
        have hfst := σ.injective (congrArg Prod.fst hφ)
        have hsnd := σ.injective (congrArg Prod.snd hφ)
        exact lt_asymm hp₁ (hfst ▸ hsnd ▸ hp₂)
      · exact Prod.ext (σ.injective (congrArg Prod.snd hφ)) (σ.injective (congrArg Prod.fst hφ))
    · intro q hq
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let a := σ.symm q.fst; let b := σ.symm q.snd
      have hab : a ≠ b := fun h => ne_of_lt hq (σ.symm.injective h)
      by_cases hlt : a < b
      · exact ⟨(a, b), by simp [pairs, hlt], by dsimp only [φ, a, b]; simp [hq]⟩
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
        exact ⟨(b, a), by simp [pairs, hba], by
          dsimp only [φ, a, b]; have hn : ¬ q.snd < q.fst := lt_asymm hq; simp [hn]⟩
    · intro p _
      congr 2
      simp only [map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C, φ]
      split_ifs <;> ring
  have hc := congrArg (fun q : Polynomial (MvPolynomial (Fin n) R) => q.coeff d) hmap_poly
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hc

private theorem eval_esymmAlgEquiv_symm_eq {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {n : ℕ} {α : Fin n → L} {eVals : Fin n → R}
    (hesymm : ∀ j : Fin n,
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) R (j.val + 1)) = algebraMap R L (eVals j))
    (P : MvPolynomial (Fin n) R) (hP : P.IsSymmetric) :
    algebraMap R L
      (MvPolynomial.eval eVals
        ((MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm ⟨P, hP⟩)) =
      MvPolynomial.aeval α P := by
  let eSym := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  let Q := eSym.symm ⟨P, hP⟩
  have hQ : (MvPolynomial.esymmAlgHom (Fin n) R n Q : MvPolynomial (Fin n) R) = P :=
    congrArg Subtype.val (eSym.apply_symm_apply ⟨P, hP⟩)
  conv_rhs => rw [← hQ]
  have hcomp : ∀ q : MvPolynomial (Fin n) R,
      algebraMap R L (MvPolynomial.eval eVals q) =
        MvPolynomial.aeval α ((MvPolynomial.esymmAlgHom (Fin n) R n q).val) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a =>
      have hC : ((MvPolynomial.esymmAlgHom (Fin n) R n (MvPolynomial.C a)).val) =
          MvPolynomial.C a := by
        change ((MvPolynomial.esymmAlgHom (Fin n) R n (algebraMap R _ a)).val) = _
        rw [AlgHom.commutes]; rfl
      rw [MvPolynomial.eval_C, hC, MvPolynomial.aeval_C]
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, Subalgebra.coe_add, map_add, h₁, h₂]
    | mul_X q₁ j h₁ =>
      rw [map_mul, MvPolynomial.eval_X, map_mul, h₁]
      conv_rhs => rw [map_mul, Subalgebra.coe_mul, map_mul]
      congr 1
      have hX : ((MvPolynomial.esymmAlgHom (Fin n) R n (MvPolynomial.X j)).val) =
          MvPolynomial.esymm (Fin n) R (j.val + 1) := by simp [MvPolynomial.esymmAlgHom]
      rw [hX, hesymm j]
  exact hcomp Q

private theorem laplace_pair_poly_exists {R L : Type*} [Field R] [Field L] [Algebra R L]
    {n : ℕ} (f : Polynomial R) (α : Fin n → L)
    (hesymm : ∀ j : Fin n,
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) R (j.val + 1)) =
        algebraMap R L ((-1 : R) ^ (j.val + 1) * f.coeff (n - (j.val + 1))))
    (c : R) :
    ∃ Gc : Polynomial R, Gc.Monic ∧
      Gc.natDegree = (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd).card ∧
      Gc.map (algebraMap R L) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.fst < p.snd),
          (Polynomial.X - Polynomial.C
            (α p.fst + α p.snd + algebraMap R L c * (α p.fst * α p.snd))) := by
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
  let polyC : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ p ∈ pairs, (Polynomial.X - Polynomial.C
      (MvPolynomial.X p.fst + MvPolynomial.X p.snd +
        MvPolynomial.C c * MvPolynomial.X p.fst * MvPolynomial.X p.snd))
  have hsymm : ∀ d : ℕ, (polyC.coeff d).IsSymmetric := laplace_polyC_coeff_isSymmetric n c
  let eSym := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  let eVals : Fin n → R := fun j => (-1 : R) ^ (j.val + 1) * f.coeff (n - (j.val + 1))
  let Gc : Polynomial R :=
    ∑ d ∈ Finset.range (pairs.card + 1),
      Polynomial.monomial d (MvPolynomial.eval eVals (eSym.symm ⟨polyC.coeff d, hsymm d⟩))
  have hpolyC_deg : polyC.natDegree = pairs.card := by
    rw [show polyC = ∏ p ∈ pairs, _ from rfl,
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hGc_map : Gc.map (algebraMap R L) =
      ∏ p ∈ pairs, (Polynomial.X - Polynomial.C
        (α p.fst + α p.snd + algebraMap R L c * (α p.fst * α p.snd))) := by
    have hmap_polyC : polyC.map (MvPolynomial.aeval α).toRingHom =
        ∏ p ∈ pairs, (Polynomial.X - Polynomial.C
          (α p.fst + α p.snd + algebraMap R L c * (α p.fst * α p.snd))) := by
      simp only [polyC, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.prod_congr rfl fun p _ => ?_
      congr 2
      simp only [map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      ring
    rw [← hmap_polyC]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
    change (Gc.map (algebraMap R L)).coeff d = (polyC.map (MvPolynomial.aeval α).toRingHom).coeff d
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    simp only [Gc, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hd : d < pairs.card + 1
    · rw [Finset.sum_eq_single d]
      · simp only [Finsupp.single_eq_same]
        exact eval_esymmAlgEquiv_symm_eq hesymm (polyC.coeff d) (hsymm d)
      · intro j _ hj; exact Finsupp.single_eq_of_ne (Ne.symm hj)
      · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
    · have hgt : polyC.natDegree < d := by rw [hpolyC_deg]; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
      have hsum0 : ∑ x ∈ Finset.range (pairs.card + 1),
          (Finsupp.single x (MvPolynomial.eval eVals
            (eSym.symm ⟨polyC.coeff x, hsymm x⟩))) d = 0 :=
        Finset.sum_eq_zero fun x hx =>
          Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hx; omega)
      rw [hsum0, map_zero]
  have hGc_monic : Gc.Monic := by
    have hLmonic : (Gc.map (algebraMap R L)).Monic :=
      hGc_map ▸ Polynomial.monic_prod_of_monic pairs _ fun _ _ => Polynomial.monic_X_sub_C _
    rwa [Polynomial.monic_map_iff] at hLmonic
  have hGc_deg : Gc.natDegree = pairs.card := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap R L).injective, hGc_map,
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  exact ⟨Gc, hGc_monic, hGc_deg, hGc_map⟩

private theorem exists_root_quadraticAlgebra_of_pair_collision {R : Type u} [Field R]
    [IsRealClosed R] :
    letI : Fact (¬ IsSquare (-1 : R)) :=
      ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
    ∀ {n : ℕ} (f : Polynomial R) (α : Fin n → AlgebraicClosure (QuadraticAlgebra R (-1) 0)),
      (f.map ((algebraMap (QuadraticAlgebra R (-1) 0) _).comp (algebraMap R _)) =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) →
      ∀ (i j : Fin n) (c₁ c₂ : R) (w₁ w₂ : QuadraticAlgebra R (-1) 0),
        c₁ ≠ c₂ →
        α i + α j + algebraMap (QuadraticAlgebra R (-1) 0) _ (algebraMap R _ c₁) * (α i * α j) =
          algebraMap (QuadraticAlgebra R (-1) 0) _ w₁ →
        α i + α j + algebraMap (QuadraticAlgebra R (-1) 0) _ (algebraMap R _ c₂) * (α i * α j) =
          algebraMap (QuadraticAlgebra R (-1) 0) _ w₂ →
        ∃ z : QuadraticAlgebra R (-1) 0, Polynomial.aeval z f = 0 := by
  let _ : Fact (¬ IsSquare (-1 : R)) :=
    ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
  let C := QuadraticAlgebra R (-1) 0
  let L := AlgebraicClosure C
  let ιRC : R →+* C := algebraMap R C
  let ιCL : C →+* L := algebraMap C L
  let ιRL : R →+* L := ιCL.comp ιRC
  intro n f α hfL_prod i j c₁ c₂ w₁ w₂ hcne h1 h2
  have hdiff : ιRL (c₁ - c₂) * (α i * α j) = ιCL (w₁ - w₂) := by
    change ιCL (ιRC (c₁ - c₂)) * (α i * α j) = ιCL (w₁ - w₂)
    rw [map_sub, map_sub, map_sub]; linear_combination h1 - h2
  have hcdiff_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hcne
  let prodC : C := (ιRC (c₁ - c₂))⁻¹ * (w₁ - w₂)
  have hprod_eq : α i * α j = ιCL prodC := by
    have hneL : ιRL (c₁ - c₂) ≠ 0 := fun h0 =>
      hcdiff_ne (ιRL.injective (h0.trans (map_zero ιRL).symm))
    apply mul_left_cancel₀ hneL
    rw [hdiff]
    change ιCL (w₁ - w₂) = ιCL (ιRC (c₁ - c₂)) * ιCL prodC
    rw [← map_mul]
    congr 1
    dsimp only [prodC]
    have hneC : ιRC (c₁ - c₂) ≠ 0 := fun h0 =>
      hcdiff_ne (ιRC.injective (h0.trans (map_zero ιRC).symm))
    rw [← mul_assoc, mul_inv_cancel₀ hneC, one_mul]
  let sumC : C := w₁ - ιRC c₁ * prodC
  have hsum_eq : α i + α j = ιCL sumC := by
    have h1' : α i + α j + ιCL (ιRC c₁ * prodC) = ιCL w₁ := by
      rw [map_mul, ← hprod_eq]; exact h1
    rw [show sumC = w₁ - ιRC c₁ * prodC from rfl, map_sub]; linear_combination h1'
  obtain ⟨z, hz⟩ := exists_root_quadratic_quadraticAlgebra_neg_one sumC prodC
  have hquadL : (ιCL z - α i) * (ιCL z - α j) = 0 := by
    have h0 : ιCL (z ^ 2 - sumC * z + prodC) = 0 := by rw [hz, map_zero]
    simp only [map_add, map_sub, map_pow, map_mul, ← hsum_eq, ← hprod_eq] at h0
    linear_combination h0
  have hrootL : (f.map ιRL).eval (ιCL z) = 0 := by
    rw [hfL_prod, Polynomial.eval_prod]
    rcases mul_eq_zero.mp hquadL with hfst | hsnd
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sub_eq_zero.mp hfst])
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [sub_eq_zero.mp hsnd])
  refine ⟨z, ιCL.injective ?_⟩
  have hcomp : ιCL (Polynomial.aeval z f) = (f.map ιRL).eval (ιCL z) := by
    rw [Polynomial.aeval_def, Polynomial.eval_map]; exact Polynomial.hom_eval₂ f ιRC ιCL z
  rw [hcomp, hrootL, map_zero]

/-- Every monic polynomial over `[IsRealClosed R]` of degree `2 ^ k * m` (`Odd m`) has a root in
`QuadraticAlgebra R (-1) 0` (Laplace's symmetric-polynomial induction). -/
private theorem exists_root_quadraticAlgebra_of_monic {R : Type u} [Field R] [IsRealClosed R] :
    letI : Fact (¬ IsSquare (-1 : R)) :=
      ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
    ∀ (k : ℕ) (m : ℕ), Odd m → ∀ (f : Polynomial R), f.Monic → f.natDegree = 2 ^ k * m →
      ∃ z : QuadraticAlgebra R (-1) 0, Polynomial.aeval z f = 0 := by
  let _ : Fact (¬ IsSquare (-1 : R)) :=
    ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
  let C := QuadraticAlgebra R (-1) 0
  have : Infinite R := Infinite.of_injective (Nat.cast : ℕ → R) Nat.cast_injective
  intro k
  induction k with
  | zero =>
    intro m hm f _ hdeg
    obtain ⟨x, hx⟩ :=
      IsRealClosed.exists_isRoot_of_odd_natDegree (f := f) (by simpa [hdeg] using hm)
    exact ⟨algebraMap R C x, by rw [Polynomial.aeval_def, Polynomial.eval₂_at_apply, hx, map_zero]⟩
  | succ k ih =>
    intro m hm f hfmonic hdeg
    let n : ℕ := 2 ^ (k + 1) * m
    let L := AlgebraicClosure C
    let ιRC : R →+* C := algebraMap R C
    let ιCL : C →+* L := algebraMap C L
    let ιRL : R →+* L := ιCL.comp ιRC
    let _ : Algebra R L := ιRL.toAlgebra
    have hfL_monic : (f.map ιRL).Monic := hfmonic.map ιRL
    have hfL_deg : (f.map ιRL).natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective ιRL.injective, hdeg]
    have hrl_len : (f.map ιRL).roots.toList.length = n := by
      rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hfL_deg]
    let α : Fin n → L := fun i => (f.map ιRL).roots.toList[i.val]'(by omega)
    have hroots_eq : (f.map ιRL).roots = Finset.univ.val.map α := by
      rw [← Multiset.coe_toList (f.map ιRL).roots]
      have h2 : (f.map ιRL).roots.toList = (List.finRange n).map α :=
        List.ext_getElem (by simp [hrl_len]) (fun i _ _ => by simp [α])
      conv_lhs => rw [h2]
      rfl
    have hfL_prod : f.map ιRL = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)) := by
      have hsp := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (p := f.map ιRL) (IsAlgClosed.card_roots_eq_natDegree)
      rw [hfL_monic.leadingCoeff, map_one, one_mul, hroots_eq] at hsp
      rw [← hsp, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
    have hesymm_R : ∀ j : Fin n,
        MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) R (j.val + 1)) =
          ιRL ((-1 : R) ^ (j.val + 1) * f.coeff (n - (j.val + 1))) := fun j => by
      have h1 : MvPolynomial.aeval (R := R) α (MvPolynomial.esymm (Fin n) R (j.val + 1)) =
          (Finset.univ.val.map α).esymm (j.val + 1) := by
        rw [MvPolynomial.esymm_eq_multiset_esymm, Multiset.esymm, map_multiset_sum,
          Multiset.map_map, Multiset.powersetCard_map, Multiset.map_map,
          Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
        congr 1; refine Multiset.map_congr rfl fun s _ => ?_
        simp only [Function.comp_apply, map_multiset_prod, Multiset.map_map]
        congr 1; exact Multiset.map_congr rfl fun i _ => MvPolynomial.aeval_X α i
      have hvieta := Polynomial.coeff_eq_esymm_roots_of_card (p := f.map ιRL)
        (IsAlgClosed.card_roots_eq_natDegree) (k := n - (j.val + 1)) (by rw [hfL_deg]; omega)
      rw [hfL_deg, hfL_monic.leadingCoeff, one_mul, hroots_eq,
        Nat.sub_sub_self (Nat.succ_le_of_lt j.isLt), Polynomial.coeff_map] at hvieta
      have hmul := congrArg (fun x : L => (-1 : L) ^ (j.val + 1) * x) hvieta
      simp only [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow] at hmul
      rw [h1, ← hmul, map_mul, map_pow, map_neg, map_one]
    let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
    have hpairs_card : pairs.card = 2 ^ k * (m * (n - 1)) := by
      have h2 := two_mul_card_lt_pairs_fin n
      have hn_eq : n = 2 * (2 ^ k * m) := by dsimp only [n]; rw [pow_succ]; ring
      have hmul2 : 2 * pairs.card = 2 * (2 ^ k * (m * (n - 1))) := by rw [h2, hn_eq]; ring
      omega
    have hodd_pair : Odd (m * (n - 1)) := by
      refine hm.mul ?_
      have hn_even : Even n := ⟨2 ^ k * m, by dsimp only [n]; rw [pow_succ]; ring⟩
      obtain ⟨t, ht⟩ := hn_even
      have hm1 : 1 ≤ m := by obtain ⟨s, rfl⟩ := hm; omega
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hn2 : 2 ≤ n := by
        have h2 : 2 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
        have : 2 * 1 ≤ 2 ^ (k + 1) * m := Nat.mul_le_mul h2 hm1
        dsimp only [n]; omega
      exact ⟨t - 1, by omega⟩
    have hpair_of_c : ∀ c : R, ∃ p ∈ pairs, ∃ w : C,
        α p.fst + α p.snd + ιRL c * (α p.fst * α p.snd) = ιCL w := fun c => by
      obtain ⟨Gc, hGc_monic, hGc_deg, hGc_map⟩ := laplace_pair_poly_exists f α hesymm_R c
      obtain ⟨w, hw⟩ := ih (m * (n - 1)) hodd_pair Gc hGc_monic (hGc_deg.trans hpairs_card)
      have hevL : (Gc.map (algebraMap R L)).eval (ιCL w) = 0 := by
        have h1 : (Gc.map ιRL).eval (ιCL w) = ιCL (Polynomial.aeval w Gc) := by
          rw [Polynomial.eval_map, Polynomial.aeval_def]
          exact (Polynomial.hom_eval₂ Gc ιRC ιCL w).symm
        change (Gc.map ιRL).eval (ιCL w) = 0; rw [h1, hw, map_zero]
      rw [hGc_map, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hevL
      obtain ⟨p, hp, hpeq⟩ := hevL
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hpeq
      exact ⟨p, hp, w, hpeq.symm⟩
    choose pf hpf wf hwf using hpair_of_c
    obtain ⟨c₁, c₂, hcne, hpeq⟩ := Finite.exists_ne_map_eq_of_infinite pf
    have hwf2 : α (pf c₁).fst + α (pf c₁).snd + ιRL c₂ * (α (pf c₁).fst * α (pf c₁).snd) =
        ιCL (wf c₂) := by simpa only [hpeq] using hwf c₂
    exact exists_root_quadraticAlgebra_of_pair_collision f α hfL_prod (pf c₁).fst (pf c₁).snd
      c₁ c₂ (wf c₁) (wf c₂) hcne (hwf c₁) hwf2

/-- **Euler–Lagrange–Artin–Schreier Closure Theorem:** for every `[IsRealClosed R]`,
`QuadraticAlgebra R (-1) 0` (`= R(√(-1))`) is algebraically closed. -/
theorem isAlgClosed_quadraticAlgebra_neg_one (R : Type u) [Field R] [IsRealClosed R] :
    letI : Fact (¬ IsSquare (-1 : R)) :=
      ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
    IsAlgClosed (QuadraticAlgebra R (-1) 0) := by
  let _ : Fact (¬ IsSquare (-1 : R)) :=
    ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
  let C := QuadraticAlgebra R (-1) 0
  refine IsAlgClosed.of_exists_root C fun h hmonic hirr => ?_
  let conj : C →+* C := (QuadraticAlgebra.starAlgEquiv (R := R) (a := -1) (b := 0)).toRingHom
  have hconj_re : ∀ z : C, (conj z).re = z.re := fun z => by
    change (star z).re = z.re
    rw [QuadraticAlgebra.re_star]
    ring
  have hconj_im : ∀ z : C, (conj z).im = -z.im := fun z => by
    change (star z).im = -z.im
    rw [QuadraticAlgebra.im_star]
  have hconj_invol : ∀ z : C, conj (conj z) = z := fun z =>
    QuadraticAlgebra.ext (by rw [hconj_re, hconj_re]) (by rw [hconj_im, hconj_im, neg_neg])
  let H : Polynomial C := h * h.map conj
  have hH_conj : H.map conj = H := by
    have hcc : (h.map conj).map conj = h := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
      change ((h.map conj).map conj).coeff d = h.coeff d
      rw [Polynomial.coeff_map, Polynomial.coeff_map, hconj_invol]
    dsimp only [H]
    rw [Polynomial.map_mul, hcc, mul_comm]
  have hH_im0 : ∀ d : ℕ, (H.coeff d).im = 0 := fun d => by
    have hc : conj (H.coeff d) = H.coeff d := by
      have h1 := congrArg (fun p : Polynomial C => p.coeff d) hH_conj
      simpa only [Polynomial.coeff_map] using h1
    have him : -(H.coeff d).im = (H.coeff d).im := by
      have := congrArg QuadraticAlgebra.im hc
      rwa [hconj_im] at this
    have h2 : (2 : R) * (H.coeff d).im = 0 := by linear_combination -him
    have h2ne : (2 : R) ≠ 0 := by
      have h2R : ((2 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
      simpa only [Nat.cast_ofNat] using h2R
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  let F : Polynomial R :=
    ∑ d ∈ Finset.range (H.natDegree + 1), Polynomial.monomial d (H.coeff d).re
  have hF_map : F.map (algebraMap R C) = H := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
    change (F.map (algebraMap R C)).coeff d = H.coeff d
    rw [Polynomial.coeff_map]
    simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hd : d < H.natDegree + 1
    · rw [Finset.sum_eq_single d]
      · simp only [Finsupp.single_eq_same]
        exact QuadraticAlgebra.ext rfl (hH_im0 d).symm
      · intro j _ hj; exact Finsupp.single_eq_of_ne (Ne.symm hj)
      · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
    · have hgt : H.natDegree < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      have hsum0 : ∑ x ∈ Finset.range (H.natDegree + 1),
          (Finsupp.single x (H.coeff x).re) d = 0 :=
        Finset.sum_eq_zero fun x hx =>
          Finsupp.single_eq_of_ne (by have := Finset.mem_range.mp hx; omega)
      rw [hsum0, map_zero]
  have hH_monic : H.Monic := hmonic.mul (hmonic.map conj)
  have hF_monic : F.Monic := by
    have h1 : (F.map (algebraMap R C)).Monic := hF_map ▸ hH_monic
    rwa [Polynomial.monic_map_iff] at h1
  have hF_deg_pos : 0 < F.natDegree := by
    have hh_pos : 0 < h.natDegree := hirr.natDegree_pos
    have hH_deg : H.natDegree = h.natDegree + (h.map conj).natDegree :=
      hmonic.natDegree_mul' (hmonic.map conj).ne_zero
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap R C).injective, hF_map, hH_deg]
    omega
  obtain ⟨k, m, hm, hdeg⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hF_deg_pos)
  obtain ⟨z, hz⟩ := exists_root_quadraticAlgebra_of_monic k m hm F hF_monic hdeg
  have hHz : H.eval z = 0 := by
    rw [← hF_map, Polynomial.eval_map]
    exact hz
  rw [show H = h * h.map conj from rfl, Polynomial.eval_mul] at hHz
  rcases mul_eq_zero.mp hHz with hz0 | hcz0
  · exact ⟨z, hz0⟩
  · refine ⟨conj z, ?_⟩
    have hev : conj (h.eval (conj z)) = (h.map conj).eval z := by
      rw [Polynomial.eval_map]
      have hhom := Polynomial.hom_eval₂ h (RingHom.id C) conj (conj z)
      rw [RingHom.comp_id, hconj_invol] at hhom
      exact hhom
    have h0 : conj (h.eval (conj z)) = 0 := hev.trans hcz0
    have h1 := congrArg conj h0
    rwa [hconj_invol, map_zero] at h1

private theorem eq_algebraMap_neg_coeff_zero_of_minpoly_deg_one {K L : Type*} [Field K] [Field L]
    [Algebra K L] {z : L} (hz : IsIntegral K z) (hdeg : (minpoly K z).natDegree = 1) :
    z = algebraMap K L (-(minpoly K z).coeff 0) := by
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg)
  have hlc : (minpoly K z).coeff 1 = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]
    exact (minpoly.monic hz).leadingCoeff
  rw [hlc, map_one, one_mul] at hlin
  have h0 := minpoly.aeval K z
  rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
  rw [map_neg]
  exact eq_neg_of_add_eq_zero_left h0

/-- A product `p * g` whose left factor `p` is monic of degree `1` has a root `-p.coeff 0`. -/
theorem exists_isRoot_mul_of_monic_natDegree_one {K : Type*} [Field K]
    {p g : Polynomial K} (hpmonic : p.Monic) (hp1 : p.natDegree = 1) :
    ∃ x : K, (p * g).IsRoot x := by
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hp1)
  have hlc : p.coeff 1 = 1 := by
    rw [← hp1, ← Polynomial.leadingCoeff]; exact hpmonic.leadingCoeff
  rw [hlc, map_one, one_mul] at hlin
  refine ⟨-p.coeff 0, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_mul, hlin]
  simp

private theorem eval_quot_rootMultiplicity_ne_zero {K : Type*} [Field K]
    {p q : Polynomial K} {a : K} (hp0 : p ≠ 0)
    (hpq : p = (Polynomial.X - Polynomial.C a) ^ p.rootMultiplicity a * q) :
    q.eval a ≠ 0 := by
  intro h0
  obtain ⟨q', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hdvd : (Polynomial.X - Polynomial.C a) ^ (p.rootMultiplicity a + 1) ∣ p := by
    refine ⟨q', ?_⟩
    conv_lhs => rw [hpq]
    rw [pow_succ]
    ring
  have hle := (Polynomial.le_rootMultiplicity_iff hp0).mpr hdvd
  omega

/-- Any polynomial of positive degree over a field has a positive-degree monic irreducible
factor. -/
private theorem exists_monic_irreducible_dvd_of_natDegree_pos {K : Type u} [Field K]
    {g : Polynomial K} (hgpos : 0 < g.natDegree) :
    ∃ q : Polynomial K, q.Monic ∧ Irreducible q ∧ q ∣ g ∧ 0 < q.natDegree := by
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgpos; omega
  have hnotu : ¬ IsUnit g := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨q₀, hq₀irr, hq₀dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hg0
  let q : Polynomial K := Polynomial.C q₀.leadingCoeff⁻¹ * q₀
  have hqmonic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₀irr.ne_zero)]
  have hqirr : Irreducible q := by
    have hu : IsUnit (Polynomial.C q₀.leadingCoeff⁻¹) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero
        (Polynomial.leadingCoeff_ne_zero.mpr hq₀irr.ne_zero))).map Polynomial.C
    exact (associated_unit_mul_left q₀ _ hu).symm.irreducible hq₀irr
  have hqdvd : q ∣ g := by
    obtain ⟨r, hr⟩ := hq₀dvd
    refine ⟨Polynomial.C q₀.leadingCoeff * r, ?_⟩
    rw [hr]
    have h1 : q * (Polynomial.C q₀.leadingCoeff * r) =
        (Polynomial.C q₀.leadingCoeff * Polynomial.C q₀.leadingCoeff⁻¹) * (q₀ * r) := by
      dsimp only [q]; ring
    rw [h1, ← map_mul,
      mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq₀irr.ne_zero),
      map_one, one_mul]
  exact ⟨q, hqmonic, hqirr, hqdvd, hqirr.natDegree_pos⟩

/-- Any polynomial of odd degree over a field has a monic irreducible factor of odd degree. -/
theorem exists_monic_irreducible_odd_dvd {K : Type u} [Field K] (f : Polynomial K)
    (hodd : Odd f.natDegree) :
    ∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ f ∧ Odd p.natDegree := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind m ihm =>
    have hfpos : 0 < f.natDegree := by obtain ⟨k, hk⟩ := hodd; omega
    have hf0 : f ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hfpos; omega
    obtain ⟨q, hqmonic, hqirr, hqdvd, hqpos⟩ := exists_monic_irreducible_dvd_of_natDegree_pos hfpos
    by_cases hqodd : Odd q.natDegree
    · exact ⟨q, hqmonic, hqirr, hqdvd, hqodd⟩
    · obtain ⟨g₁, hg₁⟩ := hqdvd
      have hg₁0 : g₁ ≠ 0 := fun h0 => hf0 (by rw [hg₁, h0, mul_zero])
      have hdegsum : f.natDegree = q.natDegree + g₁.natDegree := by
        rw [hg₁, Polynomial.natDegree_mul hqmonic.ne_zero hg₁0]
      have hg₁lt : g₁.natDegree < m := by omega
      have hg₁odd : Odd g₁.natDegree := by
        have hqev : Even q.natDegree := Nat.not_odd_iff_even.mp hqodd
        obtain ⟨a, ha⟩ := hqev
        obtain ⟨b, hb⟩ := hodd
        exact ⟨b - a, by omega⟩
      obtain ⟨p, hpm, hpi, hpd, hpo⟩ := ihm g₁.natDegree hg₁lt g₁ hg₁odd rfl
      exact ⟨p, hpm, hpi, dvd_trans hpd ⟨q, by rw [hg₁, mul_comm]⟩, hpo⟩

private theorem isRealClosed_monic_irred_eq_quad_of_im_ne_zero {R : Type u} [Field R]
    [IsRealClosed R] :
    letI : Fact (¬ IsSquare (-1 : R)) :=
      ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
    ∀ {q : Polynomial R} {z : QuadraticAlgebra R (-1) 0},
      q.Monic → Irreducible q → Polynomial.aeval z q = 0 → z.im ≠ 0 →
      q = (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2) := by
  let _ : Fact (¬ IsSquare (-1 : R)) :=
    ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
  intro q z hqmonic hqirr hz him
  let p : Polynomial R := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
  have hp_deg : p.natDegree = 2 := by
    have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial R).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    rw [show p = (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2) from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [h1]), h1]
  have hpmonic : p.Monic := by
    have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial R).Monic :=
      (Polynomial.monic_X_sub_C z.re).pow 2
    have hdeg1 : ((Polynomial.X - Polynomial.C z.re) ^ 2 : Polynomial R).degree = 2 := by
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]; rfl
    exact h1.add_of_left (by rw [hdeg1]; exact Polynomial.degree_C_le.trans_lt (by decide))
  have hp_eval : Polynomial.aeval z p = 0 := by
    simp only [p, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    have hsub : z - algebraMap R (QuadraticAlgebra R (-1) 0) z.re = ⟨0, z.im⟩ :=
      QuadraticAlgebra.ext (sub_self z.re) (sub_zero z.im)
    rw [hsub, sq, ← map_pow]
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_zero]; ring
    · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_zero]; ring
  have hint : IsIntegral R z := ⟨p, hpmonic, hp_eval⟩
  have hmin_deg_ge2 : 2 ≤ (minpoly R z).natDegree := by
    have hpos : 0 < (minpoly R z).natDegree := minpoly.natDegree_pos hint
    by_contra hlt
    have hz_eq := eq_algebraMap_neg_coeff_zero_of_minpoly_deg_one hint (by omega)
    have him0 := congrArg QuadraticAlgebra.im hz_eq
    simp only [QuadraticAlgebra.algebraMap_im] at him0; exact him him0
  have hmin_eq_p : minpoly R z = p := by
    obtain ⟨r, hr⟩ := minpoly.dvd R z hp_eval
    have hr_ne : r ≠ 0 := fun h0 => hpmonic.ne_zero (by rw [hr, h0, mul_zero])
    have hdeg_sum := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_mul (minpoly.ne_zero hint) hr_ne, hp_deg] at hdeg_sum
    have hrmonic : r.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hr
      rw [hpmonic.leadingCoeff, Polynomial.leadingCoeff_mul,
        (minpoly.monic hint).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hrmonic (by omega), mul_one]
  obtain ⟨s, hs⟩ := hmin_eq_p ▸ minpoly.dvd R z hz
  rcases hqirr.isUnit_or_isUnit hs with hpu | hsu
  · exfalso; have := Polynomial.natDegree_eq_zero_of_isUnit hpu; omega
  · have hsmonic : s.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hs
      rw [hqmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hpmonic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hs, Polynomial.eq_one_of_monic_natDegree_zero hsmonic
      (Polynomial.natDegree_eq_zero_of_isUnit hsu), mul_one]

private theorem isRealClosed_monic_irreducible_classify {R : Type u} [Field R] [IsRealClosed R]
    {q : Polynomial R} (hqmonic : q.Monic) (hqirr : Irreducible q) :
    (∃ r : R, q = Polynomial.X - Polynomial.C r) ∨
      (∃ u v : R, v ≠ 0 ∧ q = (Polynomial.X - Polynomial.C u) ^ 2 + Polynomial.C (v ^ 2)) := by
  let _ : Fact (¬ IsSquare (-1 : R)) :=
    ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
  have _ : IsAlgClosed (QuadraticAlgebra R (-1) 0) := isAlgClosed_quadraticAlgebra_neg_one R
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (k := QuadraticAlgebra R (-1) 0) q
    (Polynomial.natDegree_pos_iff_degree_pos.mp hqirr.natDegree_pos).ne'
  by_cases him : z.im = 0
  · left
    have hz_eq : z = algebraMap R (QuadraticAlgebra R (-1) 0) z.re :=
      QuadraticAlgebra.ext rfl him
    have hroot : q.eval z.re = 0 := by
      apply (algebraMap R (QuadraticAlgebra R (-1) 0)).injective
      rw [map_zero, ← hz, hz_eq]
      exact (Polynomial.eval₂_at_apply (algebraMap R (QuadraticAlgebra R (-1) 0)) z.re).symm
    have hdvd : Polynomial.X - Polynomial.C z.re ∣ q := Polynomial.dvd_iff_isRoot.mpr hroot
    have hassoc : Associated (Polynomial.X - Polynomial.C z.re) q :=
      (Polynomial.irreducible_X_sub_C z.re).associated_of_dvd hqirr hdvd
    exact ⟨z.re, (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C z.re)
      hqmonic hassoc).symm⟩
  · exact Or.inr ⟨z.re, z.im, him,
      isRealClosed_monic_irred_eq_quad_of_im_ne_zero hqmonic hqirr hz him⟩

private theorem isRealClosed_eval_mul_pos_of_no_root {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (g : Polynomial R) (a b : R) (hab : a ≤ b)
    (hg0 : g ≠ 0) (hnoroot : ∀ c : R, a ≤ c → c ≤ b → g.eval c ≠ 0) :
    0 < g.eval a * g.eval b := by
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | ind d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd]; simp only [Polynomial.eval_C]
      exact mul_self_pos.mpr fun h0 =>
        hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
    · obtain ⟨q, hqmonic, hqirr, ⟨g₁, hg₁⟩, hqpos⟩ :=
        exists_monic_irreducible_dvd_of_natDegree_pos (by omega : 0 < g.natDegree)
      have hg₁0 : g₁ ≠ 0 := fun h0 => hg0 (by rw [hg₁, h0, mul_zero])
      have hg₁deg : g₁.natDegree < d := by
        have hsum := congrArg Polynomial.natDegree hg₁
        rw [hd, Polynomial.natDegree_mul hqmonic.ne_zero hg₁0] at hsum; omega
      have hq_noroot : ∀ c : R, a ≤ c → c ≤ b → q.eval c ≠ 0 := fun c hac hcb h0 =>
        hnoroot c hac hcb (by rw [hg₁, Polynomial.eval_mul, h0, zero_mul])
      have hg₁_noroot : ∀ c : R, a ≤ c → c ≤ b → g₁.eval c ≠ 0 := fun c hac hcb h0 =>
        hnoroot c hac hcb (by rw [hg₁, Polynomial.eval_mul, h0, mul_zero])
      have hq_prod_pos : 0 < q.eval a * q.eval b := by
        rcases isRealClosed_monic_irreducible_classify hqmonic hqirr with
          ⟨r, hqr⟩ | ⟨u, v, hv, hquv⟩
        · rw [hqr]; simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rcases lt_or_gt_of_ne (fun hr : a = r => by
            have := hq_noroot a le_rfl hab; rw [hqr] at this; simp [hr] at this) with hlt | hgt
          · have hbr : b < r := by
              by_contra hge; push Not at hge
              have := hq_noroot r (le_of_lt hlt) hge; rw [hqr] at this; simp at this
            exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hbr)
          · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (lt_of_lt_of_le hgt hab))
        · rw [hquv]
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
          exact mul_pos (by linarith [sq_nonneg (a - u)]) (by linarith [sq_nonneg (b - u)])
      have hg₁_prod_pos := ih g₁.natDegree hg₁deg g₁ hg₁0 hg₁_noroot rfl
      have hre : (q * g₁).eval a * (q * g₁).eval b =
          (q.eval a * q.eval b) * (g₁.eval a * g₁.eval b) := by
        simp only [Polynomial.eval_mul]; ring
      rw [hg₁, hre]; exact mul_pos hq_prod_pos hg₁_prod_pos

private theorem isRealClosed_ivt {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (g : Polynomial R) {a b : R}
    (hab : a ≤ b) (ha : g.eval a ≤ 0) (hb : 0 ≤ g.eval b) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ g.eval c = 0 := by
  by_cases hg0 : g = 0
  · exact ⟨a, le_rfl, hab, by simp [hg0]⟩
  · by_contra hno
    push Not at hno
    have hpos := isRealClosed_eval_mul_pos_of_no_root g a b hab hg0 hno
    have hnonpos : g.eval a * g.eval b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hb
    linarith

private theorem isRealClosed_rolle_adjacent {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {f₁ : Polynomial R} {a b' : R}
    (hf₁0 : f₁ ≠ 0) (hab' : a < b') (hf₁_a : f₁.eval a = 0) (hf₁_b' : f₁.eval b' = 0)
    (hno_mid : ∀ r : R, a < r → r < b' → f₁.eval r ≠ 0) :
    ∃ c : R, a < c ∧ c < b' ∧ (Polynomial.derivative f₁).eval c = 0 := by
  let j : ℕ := f₁.rootMultiplicity a
  have hj_pos : 1 ≤ j := by have := (Polynomial.rootMultiplicity_pos hf₁0).mpr hf₁_a; omega
  obtain ⟨q₁, hq₁⟩ := Polynomial.pow_rootMultiplicity_dvd f₁ a
  have hq₁0 : q₁ ≠ 0 := fun h0 => hf₁0 (by rw [hq₁, h0, mul_zero])
  have hq₁_a : q₁.eval a ≠ 0 := eval_quot_rootMultiplicity_ne_zero hf₁0 hq₁
  have hq₁_b' : q₁.eval b' = 0 := by
    have h0 := hf₁_b'
    rw [hq₁, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero j (sub_ne_zero.mpr (ne_of_gt hab')))
  let k : ℕ := q₁.rootMultiplicity b'
  have hk_pos : 1 ≤ k := by have := (Polynomial.rootMultiplicity_pos hq₁0).mpr hq₁_b'; omega
  obtain ⟨g, hg⟩ := Polynomial.pow_rootMultiplicity_dvd q₁ b'
  have hg0 : g ≠ 0 := fun h0 => hq₁0 (by rw [hg, h0, mul_zero])
  have hf₁_fac : f₁ = (Polynomial.X - Polynomial.C a) ^ j *
      (Polynomial.X - Polynomial.C b') ^ k * g := by rw [hq₁, hg, mul_assoc]
  have hg_pos : 0 < g.eval a * g.eval b' := by
    refine isRealClosed_eval_mul_pos_of_no_root g a b' (le_of_lt hab') hg0 fun c hac hcb' h0 => ?_
    rcases eq_or_lt_of_le hac with rfl | hlt1
    · exact hq₁_a (by rw [hg, Polynomial.eval_mul, h0, mul_zero])
    · rcases eq_or_lt_of_le hcb' with rfl | hlt2
      · exact eval_quot_rootMultiplicity_ne_zero hq₁0 hg h0
      · exact hno_mid c hlt1 hlt2 (by rw [hf₁_fac, Polynomial.eval_mul, h0, mul_zero])
  let h : Polynomial R :=
    Polynomial.C (j : R) * (Polynomial.X - Polynomial.C b') * g +
    Polynomial.C (k : R) * (Polynomial.X - Polynomial.C a) * g +
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b') * Polynomial.derivative g
  have hderiv_eq : Polynomial.derivative f₁ =
      (Polynomial.X - Polynomial.C a) ^ (j - 1) *
        (Polynomial.X - Polynomial.C b') ^ (k - 1) * h := by
    have hj1 : j = (j - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hf₁_fac]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
    conv_lhs => rw [hj1, hk1, pow_succ, pow_succ]
    dsimp only [h]; rw [← hj1, ← hk1]; ring
  have hprod_neg : h.eval a * h.eval b' < 0 := by
    have h_a : h.eval a = (j : R) * (a - b') * g.eval a := by simp [h]
    have h_b' : h.eval b' = (k : R) * (b' - a) * g.eval b' := by simp [h]
    rw [h_a, h_b']
    have hre : (j : R) * (a - b') * g.eval a * ((k : R) * (b' - a) * g.eval b') =
        -((j : R) * (k : R) * (b' - a) ^ 2 * (g.eval a * g.eval b')) := by ring
    rw [hre]
    have hpos : 0 < (j : R) * (k : R) * (b' - a) ^ 2 * (g.eval a * g.eval b') :=
      mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hab')))) hg_pos
    linarith
  obtain ⟨c, hac, hcb', hc0⟩ : ∃ c : R, a ≤ c ∧ c ≤ b' ∧ h.eval c = 0 := by
    rcases le_total (h.eval a) 0 with ha_le | ha_ge
    · exact isRealClosed_ivt h (le_of_lt hab') ha_le (by nlinarith)
    · obtain ⟨c, hac, hcb', hc0⟩ :=
        isRealClosed_ivt (-h) (le_of_lt hab') (by simp; linarith) (by simp; nlinarith)
      exact ⟨c, hac, hcb', by simpa using hc0⟩
  have hca_ne : c ≠ a := fun hca => by
    subst hca; rw [hc0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
  have hcb'_ne : c ≠ b' := fun hcb => by
    subst hcb; rw [hc0, mul_zero] at hprod_neg; exact lt_irrefl 0 hprod_neg
  exact ⟨c, lt_of_le_of_ne hac hca_ne.symm, lt_of_le_of_ne hcb' hcb'_ne, by
    rw [hderiv_eq, Polynomial.eval_mul, hc0, mul_zero]⟩

/-- **Polynomial Intermediate Value Theorem and Rolle's Theorem** over every ordered
`[IsRealClosed R]` field (`0 Real`, zero topology/analysis). -/
theorem isRealClosed_polynomial_ivt_and_rolle {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (f : Polynomial R) :
    (∀ a b : R, a ≤ b → f.eval a ≤ 0 → 0 ≤ f.eval b →
      ∃ c : R, a ≤ c ∧ c ≤ b ∧ f.eval c = 0) ∧
      ∀ a b : R, a < b → f.eval a = f.eval b →
        ∃ c : R, a < c ∧ c < b ∧ (Polynomial.derivative f).eval c = 0 := by
  refine ⟨fun a b hab ha hb => isRealClosed_ivt f hab ha hb, fun a b hab hfab => ?_⟩
  let f₁ : Polynomial R := f - Polynomial.C (f.eval a)
  have hf₁_deriv : Polynomial.derivative f₁ = Polynomial.derivative f := by simp [f₁]
  have hf₁_b : f₁.eval b = 0 := by simp [f₁, hfab]
  by_cases hf₁0 : f₁ = 0
  · have h2pos : (0 : R) < 2 := by linarith [zero_lt_one (α := R)]
    exact ⟨(a + b) / 2, by linarith, by linarith, by
      rw [← hf₁_deriv, hf₁0, map_zero, Polynomial.eval_zero]⟩
  · let S : Finset R := f₁.roots.toFinset.filter fun r => a < r ∧ r ≤ b
    have hbS : b ∈ S := by
      simp only [S, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hf₁0,
        Polynomial.IsRoot.def, hf₁_b, hab, le_rfl, and_self]
    let b' : R := S.min' ⟨b, hbS⟩
    have hb'spec := Finset.mem_filter.mp (Finset.min'_mem S ⟨b, hbS⟩)
    have hno_mid : ∀ r : R, a < r → r < b' → f₁.eval r ≠ 0 := fun r har hrb' h0 => by
      have hrS : r ∈ S := by
        simp only [S, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hf₁0,
          Polynomial.IsRoot.def, h0, har, le_trans (le_of_lt hrb') hb'spec.right.right, and_self]
      linarith [Finset.min'_le S r hrS]
    obtain ⟨c, hac, hcb', hc⟩ := isRealClosed_rolle_adjacent hf₁0 hb'spec.right.left (by simp [f₁])
      ((Polynomial.mem_roots hf₁0).mp (Multiset.mem_toFinset.mp hb'spec.left)) hno_mid
    exact ⟨c, hac, lt_of_lt_of_le hcb' hb'spec.right.right, hf₁_deriv ▸ hc⟩

private def weightedSquaresSubsemiring {E E' : Type u} [Field E] [Field E'] [Algebra E E']
    (Q_E : Subsemiring E) : Subsemiring E' where
  carrier := {w : E' | ∃ l : List (E × E'), (∀ p ∈ l, p.fst ∈ Q_E) ∧
    (l.map fun p => algebraMap E E' p.fst * p.snd ^ 2).sum = w}
  zero_mem' := ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩
  one_mem' := ⟨[(1, 1)], fun p hp => by
    simp only [List.mem_singleton] at hp; rw [hp]; exact Q_E.one_mem, by simp⟩
  add_mem' := fun ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩ =>
    ⟨l₁ ++ l₂, fun p hp => (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p), by simp [h₁, h₂]⟩
  mul_mem' := fun ⟨l₁, hl₁, h₁⟩ ⟨l₂, hl₂, h₂⟩ => by
    refine ⟨l₁.flatMap fun p₁ => l₂.map fun p₂ => (p₁.fst * p₂.fst, p₁.snd * p₂.snd), ?_, ?_⟩
    · intro p hp
      rw [List.mem_flatMap] at hp
      obtain ⟨p₁, hp₁, hp'⟩ := hp
      rw [List.mem_map] at hp'
      obtain ⟨p₂, hp₂, rfl⟩ := hp'
      exact Q_E.mul_mem (hl₁ p₁ hp₁) (hl₂ p₂ hp₂)
    · rw [← h₁, ← h₂]
      have hprod_sum : ∀ l : List (E × E'),
          ((l.flatMap fun p₁ => l₂.map fun p₂ => (p₁.fst * p₂.fst, p₁.snd * p₂.snd)).map
            fun p => algebraMap E E' p.fst * p.snd ^ 2).sum =
            (l.map fun p => algebraMap E E' p.fst * p.snd ^ 2).sum *
              (l₂.map fun p₂ => algebraMap E E' p₂.fst * p₂.snd ^ 2).sum := fun l => by
        induction l with
        | nil => simp
        | cons p₁ tl ih =>
          rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
            add_mul]
          congr 1
          have hrow : ∀ m : List (E × E'),
              ((m.map fun p₂ => (p₁.fst * p₂.fst, p₁.snd * p₂.snd)).map
                fun p => algebraMap E E' p.fst * p.snd ^ 2).sum =
                algebraMap E E' p₁.fst * p₁.snd ^ 2 *
                  (m.map fun p₂ => algebraMap E E' p₂.fst * p₂.snd ^ 2).sum := fun m => by
            induction m with
            | nil => simp
            | cons p₂ rest ihr =>
              rw [List.map_cons, List.map_cons, List.sum_cons, ihr, List.map_cons, List.sum_cons,
                map_mul, mul_pow]
              ring
          exact hrow l₂
      exact hprod_sum l₁

private theorem isPreordering_weightedSquares {E E' : Type u} [Field E] [Field E'] [Algebra E E']
    (Q_E : Subsemiring E)
    (hneg1 : ∀ l : List (E × E'), (∀ p ∈ l, p.fst ∈ Q_E) →
      (l.map fun p => algebraMap E E' p.fst * p.snd ^ 2).sum ≠ -1) :
    (weightedSquaresSubsemiring (E' := E') Q_E).IsPreordering where
  mem_of_isSquare := by
    rintro _ ⟨x, rfl⟩
    exact ⟨[(1, x)], fun p hp => by
      simp only [List.mem_singleton] at hp; rw [hp]; exact Q_E.one_mem, by simp [sq]⟩
  neg_one_notMem := fun ⟨l, hl, hsum⟩ => hneg1 l hl hsum

/-- Every element of `IntermediateField.adjoin F {α}` is a polynomial in `α` when `α` is a root
of an irreducible polynomial `p : Polynomial F`. -/
theorem adjoin_singleton_subset_range_aeval {F L : Type*} [Field F] [Field L] [Algebra F L]
    {α : L} {p : Polynomial F} (hpirr : Irreducible p) (hα : Polynomial.aeval α p = 0) :
    ∀ z ∈ IntermediateField.adjoin F ({α} : Set L),
      ∃ g : Polynomial F, Polynomial.aeval α g = z := by
  have hsub : IntermediateField.adjoin F ({α} : Set L) ≤
      { carrier := Set.range (Polynomial.aeval (R := F) α)
        zero_mem' := ⟨0, map_zero _⟩
        one_mem' := ⟨1, map_one _⟩
        add_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ + g₂, by rw [map_add, h₁, h₂]⟩
        mul_mem' := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ * g₂, by rw [map_mul, h₁, h₂]⟩
        inv_mem' := fun {w} ⟨g, hg⟩ => by
          by_cases hw0 : w = 0
          · subst hw0; exact ⟨0, by simp⟩
          · have hndvd : ¬ p ∣ g := fun ⟨q, hq⟩ =>
              hw0 (by rw [← hg, hq, map_mul, hα, zero_mul])
            obtain ⟨u, v, huv⟩ := hpirr.coprime_iff_not_dvd.mpr hndvd
            refine ⟨v, ?_⟩
            have hev := congrArg (Polynomial.aeval (R := F) α) huv
            rw [map_add, map_mul, map_mul, map_one, hα, mul_zero, zero_add, hg] at hev
            exact eq_inv_of_mul_eq_one_left hev
        algebraMap_mem' := fun r => ⟨Polynomial.C r, Polynomial.aeval_C α r⟩ :
        IntermediateField F L } := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨Polynomial.X, Polynomial.aeval_X α⟩
  exact fun z hz => hsub hz

private theorem realClosure_zorn_chain_ub {K : Type u} [Field K] {P : Subsemiring K}
    {c : Set (IntermediateField K (AlgebraicClosure K) × Subsemiring (AlgebraicClosure K))}
    (hcS : c ⊆ {p | (p.snd : Set (AlgebraicClosure K)) ⊆ (p.fst : Set (AlgebraicClosure K)) ∧
      (p.snd.comap (algebraMap p.fst (AlgebraicClosure K))).IsOrdering ∧
      ∀ x : K, x ∈ P ↔ algebraMap K (AlgebraicClosure K) x ∈ p.snd})
    (hch : IsChain (· ≤ ·) c) {y₀} (hy₀ : y₀ ∈ c) :
    ∃ ub ∈ {p : IntermediateField K (AlgebraicClosure K) × Subsemiring (AlgebraicClosure K) |
        (p.snd : Set (AlgebraicClosure K)) ⊆ (p.fst : Set (AlgebraicClosure K)) ∧
        (p.snd.comap (algebraMap p.fst (AlgebraicClosure K))).IsOrdering ∧
        ∀ x : K, x ∈ P ↔ algebraMap K (AlgebraicClosure K) x ∈ p.snd},
      ∀ z ∈ c, z ≤ ub := by
  let Ω := AlgebraicClosure K
  let E_ub : IntermediateField K Ω :=
    { carrier := ⋃ p ∈ c, (p.fst : Set Ω)
      zero_mem' := Set.mem_biUnion hy₀ (zero_mem y₀.fst)
      one_mem' := Set.mem_biUnion hy₀ (one_mem y₀.fst)
      add_mem' := fun {a b} ha hb => by
        obtain ⟨p₁, hp₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
        obtain ⟨p₂, hp₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
        rcases hch.total hp₁ hp₂ with h12 | h21
        · exact Set.mem_biUnion hp₂ (add_mem (h12.left ha₁) hb₂)
        · exact Set.mem_biUnion hp₁ (add_mem ha₁ (h21.left hb₂))
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨p₁, hp₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
        obtain ⟨p₂, hp₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
        rcases hch.total hp₁ hp₂ with h12 | h21
        · exact Set.mem_biUnion hp₂ (mul_mem (h12.left ha₁) hb₂)
        · exact Set.mem_biUnion hp₁ (mul_mem ha₁ (h21.left hb₂))
      inv_mem' := fun {a} ha => by
        obtain ⟨p, hp, ha'⟩ := Set.mem_iUnion₂.mp ha
        exact Set.mem_biUnion hp (inv_mem ha')
      algebraMap_mem' := fun r => Set.mem_biUnion hy₀ (IntermediateField.algebraMap_mem y₀.fst r) }
  let Q_ub : Subsemiring Ω :=
    { carrier := ⋃ p ∈ c, (p.snd : Set Ω)
      zero_mem' := Set.mem_biUnion hy₀ y₀.snd.zero_mem
      one_mem' := Set.mem_biUnion hy₀ y₀.snd.one_mem
      add_mem' := fun {a b} ha hb => by
        obtain ⟨p₁, hp₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
        obtain ⟨p₂, hp₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
        rcases hch.total hp₁ hp₂ with h12 | h21
        · exact Set.mem_biUnion hp₂ (p₂.snd.add_mem (h12.right ha₁) hb₂)
        · exact Set.mem_biUnion hp₁ (p₁.snd.add_mem ha₁ (h21.right hb₂))
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨p₁, hp₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
        obtain ⟨p₂, hp₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
        rcases hch.total hp₁ hp₂ with h12 | h21
        · exact Set.mem_biUnion hp₂ (p₂.snd.mul_mem (h12.right ha₁) hb₂)
        · exact Set.mem_biUnion hp₁ (p₁.snd.mul_mem ha₁ (h21.right hb₂)) }
  refine ⟨(E_ub, Q_ub), ⟨?_, ?_, ?_⟩, fun p hp =>
    ⟨fun x hx => Set.mem_biUnion hp hx, fun x hx => Set.mem_biUnion hp hx⟩⟩
  · intro x hx; obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_biUnion hp ((hcS hp).left hxp)
  · have hspan : (Q_ub.comap (algebraMap E_ub Ω)).IsSpanning := by
      rw [Subsemiring.isSpanning_def]; rintro ⟨a, ha⟩
      obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp ha
      rcases Subsemiring.isSpanning_def.mp (hcS hp).right.left.isSpanning ⟨a, hap⟩ with h1 | h2
      · exact Or.inl (Set.mem_biUnion hp h1)
      · exact Or.inr (Set.mem_biUnion hp h2)
    have hneg1 : (-1 : E_ub) ∉ Q_ub.comap (algebraMap E_ub Ω) := fun h => by
      obtain ⟨p, hp, hmem⟩ := Set.mem_iUnion₂.mp h
      exact (hcS hp).right.left.isPreordering.neg_one_notMem hmem
    exact isOrdering_of_isPreordering_of_isSpanning
      (Subsemiring.IsPreordering.of_sumSq_le hspan.sumSq_le hneg1) hspan
  · intro x
    refine ⟨fun hx => Set.mem_biUnion hy₀ (((hcS hy₀).right.right x).mp hx), fun hx => ?_⟩
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hx; exact ((hcS hp).right.right x).mpr hxp

private def realClosureSqrtField {K : Type u} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) {d : E} (hnsq : ¬ IsSquare d)
    {α : AlgebraicClosure K} (hα : α ^ 2 = d) : IntermediateField K (AlgebraicClosure K) where
  carrier := {z : AlgebraicClosure K |
    ∃ x y : E, z = (x : AlgebraicClosure K) + (y : AlgebraicClosure K) * α}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := fun ⟨x₁, y₁, h₁⟩ ⟨x₂, y₂, h₂⟩ =>
    ⟨x₁ + x₂, y₁ + y₂, by rw [h₁, h₂]; push_cast; ring⟩
  mul_mem' := fun ⟨x₁, y₁, h₁⟩ ⟨x₂, y₂, h₂⟩ =>
    ⟨x₁ * x₂ + d * (y₁ * y₂), x₁ * y₂ + y₁ * x₂, by
      rw [h₁, h₂]; push_cast
      calc ((x₁ : AlgebraicClosure K) + y₁ * α) * (x₂ + y₂ * α)
          = x₁ * x₂ + (y₁ * y₂) * α ^ 2 + (x₁ * y₂ + y₁ * x₂) * α := by ring
        _ = x₁ * x₂ + d * (y₁ * y₂) + (x₁ * y₂ + y₁ * x₂) * α := by rw [hα]; ring⟩
  inv_mem' := fun {z} ⟨x, y, hz⟩ => by
    by_cases hz0 : z = 0
    · subst hz0; exact ⟨0, 0, by simp⟩
    · have hden : x ^ 2 - d * y ^ 2 ≠ 0 := by
        intro h0
        by_cases hy0 : y = 0
        · rw [hy0] at h0
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            sub_zero] at h0
          exact hz0 (by rw [hz, eq_zero_of_pow_eq_zero h0, hy0]; simp)
        · apply hnsq; refine ⟨x * y⁻¹, ?_⟩
          have hd_eq : d * y ^ 2 = x ^ 2 := (sub_eq_zero.mp h0).symm
          calc d = (d * y ^ 2) * (y ^ 2)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hy0), mul_one]
            _ = x ^ 2 * (y ^ 2)⁻¹ := by rw [hd_eq]
            _ = (x * y⁻¹) * (x * y⁻¹) := by rw [sq, sq, mul_inv]; ring
      let denom := x ^ 2 - d * y ^ 2
      refine ⟨x * denom⁻¹, -(y * denom⁻¹), ?_⟩
      have hdenΩ : (denom : AlgebraicClosure K) ≠ 0 := fun h0 => hden (Subtype.ext h0)
      have hprod1 : z * (((x * denom⁻¹ : E) : AlgebraicClosure K) +
          ((-(y * denom⁻¹) : E) : AlgebraicClosure K) * α) = 1 := by
        rw [hz]; push_cast
        have hden_eq : (denom : AlgebraicClosure K) =
            (x : AlgebraicClosure K) ^ 2 -
              (d : AlgebraicClosure K) * (y : AlgebraicClosure K) ^ 2 := by
          change ((x ^ 2 - d * y ^ 2 : E) : AlgebraicClosure K) = _; push_cast; rfl
        calc ((x : AlgebraicClosure K) + y * α) *
              ((x : AlgebraicClosure K) * (denom : AlgebraicClosure K)⁻¹ +
                -((y : AlgebraicClosure K) * (denom : AlgebraicClosure K)⁻¹) * α)
            = ((x : AlgebraicClosure K) ^ 2 - (y : AlgebraicClosure K) ^ 2 * α ^ 2) *
                (denom : AlgebraicClosure K)⁻¹ := by ring
          _ = ((x : AlgebraicClosure K) ^ 2 -
                (d : AlgebraicClosure K) * (y : AlgebraicClosure K) ^ 2) *
                (denom : AlgebraicClosure K)⁻¹ := by rw [hα]; ring
          _ = (denom : AlgebraicClosure K) * (denom : AlgebraicClosure K)⁻¹ := by rw [← hden_eq]
          _ = 1 := mul_inv_cancel₀ hdenΩ
      exact (eq_inv_of_mul_eq_one_right hprod1).symm
  algebraMap_mem' := fun r => ⟨algebraMap K E r, 0, by simp⟩

private theorem realClosure_sqrt_neg_one_ne_weightedSum {K : Type u} [Field K]
    {E : IntermediateField K (AlgebraicClosure K)} {Q_E : Subsemiring E} (hQord : Q_E.IsOrdering)
    {d : E} (hd : d ∈ Q_E) (hnsq : ¬ IsSquare d) {α : AlgebraicClosure K} (hα : α ^ 2 = d) :
    let E' := realClosureSqrtField E hnsq hα
    let ιEE' : E →+* E' :=
      { toFun := fun x => ⟨x.val, ⟨x, 0, by simp⟩⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    letI : Algebra E E' := ιEE'.toAlgebra
    ∀ l : List (E × E'), (∀ p ∈ l, p.fst ∈ Q_E) →
      (l.map fun p => algebraMap E E' p.fst * p.snd ^ 2).sum ≠ -1 := by
  intro E' ιEE' l hl hsum
  let _ : Algebra E E' := ιEE'.toAlgebra
  let Ω := AlgebraicClosure K
  have hα_notE : α ∉ E := fun hmem =>
    hnsq ⟨⟨α, hmem⟩, Subtype.ext (by change (d : Ω) = α * α; rw [← sq, hα])⟩
  have hlin_ind : ∀ x y : E, (x : Ω) + (y : Ω) * α = 0 → x = 0 := fun x y hxy => by
    by_cases hy0 : y = 0
    · subst hy0; simp only [ZeroMemClass.coe_zero, zero_mul, add_zero] at hxy; exact Subtype.ext hxy
    · exfalso
      have hα_eq : α = (-(x * y⁻¹) : E) := by
        have hyΩ : (y : Ω) ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
        apply mul_left_cancel₀ hyΩ; push_cast
        rw [eq_neg_of_add_eq_zero_right hxy, mul_neg, mul_comm (x : Ω), ← mul_assoc,
          mul_inv_cancel₀ hyΩ, one_mul]
      exact hα_notE (hα_eq ▸ (-(x * y⁻¹) : E).property)
  choose rx ry hxy using fun p : E × E' => p.snd.property
  have hre_im : ∀ ls : List (E × E'),
      (((ls.map fun p => (algebraMap E E' p.fst * p.snd ^ 2 : E')).sum : E') : Ω) =
        (((ls.map fun p => p.fst * (rx p ^ 2 + d * ry p ^ 2)).sum : E) : Ω) +
        (((ls.map fun p => 2 * p.fst * rx p * ry p).sum : E) : Ω) * α := fun ls => by
    induction ls with
    | nil => simp
    | cons p tl ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have hcoe_add : ∀ a b : E', ((a + b : E') : Ω) = (a : Ω) + (b : Ω) := fun _ _ => rfl
      have hcoe_addE : ∀ a b : E, ((a + b : E) : Ω) = (a : Ω) + (b : Ω) := fun _ _ => rfl
      rw [hcoe_add, ih, hcoe_addE, hcoe_addE]
      have hterm : ((algebraMap E E' p.fst * p.snd ^ 2 : E') : Ω) =
          ((p.fst * (rx p ^ 2 + d * ry p ^ 2) : E) : Ω) +
          ((2 * p.fst * rx p * ry p : E) : Ω) * α := by
        change (p.fst : Ω) * (p.snd : Ω) ^ 2 = _; rw [hxy p]; push_cast
        calc (p.fst : Ω) * ((rx p : Ω) + (ry p : Ω) * α) ^ 2
            = p.fst * ((rx p : Ω) ^ 2 + (ry p : Ω) ^ 2 * α ^ 2) +
                2 * p.fst * rx p * ry p * α := by ring
          _ = p.fst * ((rx p : Ω) ^ 2 + d * (ry p : Ω) ^ 2) +
                2 * p.fst * rx p * ry p * α := by rw [hα]; ring
      rw [hterm]; ring
  have hzero : (((l.map fun p => p.fst * (rx p ^ 2 + d * ry p ^ 2)).sum + 1 : E) : Ω) +
      (((l.map fun p => 2 * p.fst * rx p * ry p).sum : E) : Ω) * α = 0 := by
    have hre := hre_im l
    rw [show (((l.map fun p => (algebraMap E E' p.fst * p.snd ^ 2 : E')).sum : E') : Ω) = -1 from
      by rw [hsum]; rfl] at hre
    change (((l.map fun p => p.fst * (rx p ^ 2 + d * ry p ^ 2)).sum : E) : Ω) + 1 +
      (((l.map fun p => 2 * p.fst * rx p * ry p).sum : E) : Ω) * α = 0
    linear_combination -hre
  have hre0 := hlin_ind _ _ hzero
  have hsum_QE : ∀ ls : List (E × E'), (∀ p ∈ ls, p.fst ∈ Q_E) →
      (ls.map fun p => p.fst * (rx p ^ 2 + d * ry p ^ 2)).sum ∈ Q_E := fun ls => by
    induction ls with
    | nil => intro _; exact Q_E.zero_mem
    | cons p tl ih =>
      intro hls; rw [List.map_cons, List.sum_cons]
      exact Q_E.add_mem (Q_E.mul_mem (hls p List.mem_cons_self)
        (Q_E.add_mem (hQord.isPreordering.pow_two_mem (rx p))
          (Q_E.mul_mem hd (hQord.isPreordering.pow_two_mem (ry p)))))
        (ih fun q hq => hls q (List.mem_cons_of_mem p hq))
  exact hQord.isPreordering.neg_one_notMem
    ((eq_neg_of_add_eq_zero_left hre0).symm ▸ hsum_QE l hl)

private theorem list_foldr_max_le (ls : List ℕ) (a : ℕ) (ha : a ∈ ls) : a ≤ ls.foldr max 0 := by
  induction ls with
  | nil => exact absurd ha List.not_mem_nil
  | cons b rest ihr =>
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact le_max_left _ _
    · exact (ihr hrest).trans (le_max_right _ _)

private theorem list_foldr_max_mem (ls : List ℕ) (hne : ls ≠ []) : ls.foldr max 0 ∈ ls := by
  induction ls with
  | nil => exact absurd rfl hne
  | cons b rest ihr =>
    cases rest with
    | nil => simp
    | cons c rest' =>
      rcases le_total b ((c :: rest').foldr max 0) with hle | hge
      · rw [List.foldr_cons, max_eq_right hle]
        exact List.mem_cons_of_mem b (ihr (List.cons_ne_nil c rest'))
      · rw [List.foldr_cons, max_eq_left hge]; exact List.mem_cons_self

private theorem list_sum_natDegree_le {E : Type*} [Semiring E] (ls : List (Polynomial E)) (d : ℕ)
    (h : ∀ q ∈ ls, q.natDegree ≤ d) : ls.sum.natDegree ≤ d := by
  induction ls with
  | nil => simp
  | cons q rest ihr =>
    rw [List.sum_cons]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h q List.mem_cons_self) (ihr fun r hr => h r (List.mem_cons_of_mem q hr)))

private theorem list_sum_coeff_weightedSq {E α : Type*} [Semiring E] (ls : List α)
    (w : α → E) (gs : α → Polynomial E) (k : ℕ) :
    (ls.map fun a => Polynomial.C (w a) * gs a ^ 2).sum.coeff k =
      (ls.map fun a => (Polynomial.C (w a) * gs a ^ 2).coeff k).sum := by
  induction ls with
  | nil => simp
  | cons a rest ihr =>
    rw [List.map_cons, List.sum_cons, Polynomial.coeff_add, ihr, List.map_cons, List.sum_cons]

private theorem weightedSum_poly_active_coeff_pos {E α : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] {active : List α} {w : α → E} {gs : α → Polynomial E} {D : ℕ}
    (hact : ∀ a ∈ active, 0 < w a ∧ gs a ≠ 0) (hD_le : ∀ a ∈ active, (gs a).natDegree ≤ D)
    (hD_ex : ∃ a ∈ active, (gs a).natDegree = D) (hD_pos : D ≠ 0) :
    0 < (1 + (active.map fun a => Polynomial.C (w a) * gs a ^ 2).sum).coeff (2 * D) := by
  rw [Polynomial.coeff_add, Polynomial.coeff_one,
    ite_eq_right_iff.mpr fun h => absurd h (by omega), zero_add, list_sum_coeff_weightedSq]
  have hterm_deg : ∀ a ∈ active,
      (Polynomial.C (w a) * gs a ^ 2).natDegree = 2 * (gs a).natDegree := fun a ha => by
    rw [Polynomial.natDegree_C_mul (ne_of_gt (hact a ha).left), Polynomial.natDegree_pow]
  have hcoeff_eq : ∀ a ∈ active, (gs a).natDegree = D →
      (Polynomial.C (w a) * gs a ^ 2).coeff (2 * D) = w a * (gs a).leadingCoeff ^ 2 :=
    fun a ha hdeq => by
    have hdeg := hterm_deg a ha; rw [hdeq] at hdeg
    rw [← hdeg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow]
  have hterm_nn : ∀ a ∈ active, 0 ≤ (Polynomial.C (w a) * gs a ^ 2).coeff (2 * D) := fun a ha => by
    by_cases hdeq : (gs a).natDegree = D
    · rw [hcoeff_eq a ha hdeq]; exact mul_nonneg (le_of_lt (hact a ha).left) (sq_nonneg _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [hterm_deg a ha]; have := hD_le a ha; omega)]
  obtain ⟨p₀, hp₀_mem, hp₀_deg⟩ := hD_ex
  have hp₀_pos : 0 < (Polynomial.C (w p₀) * gs p₀ ^ 2).coeff (2 * D) := by
    rw [hcoeff_eq p₀ hp₀_mem hp₀_deg]
    exact mul_pos (hact p₀ hp₀_mem).left
      (sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hact p₀ hp₀_mem).right))
  obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hp₀_mem
  have hsub_nn : ∀ ls : List α, (∀ a ∈ ls, a ∈ active) →
      0 ≤ (ls.map fun a => (Polynomial.C (w a) * gs a ^ 2).coeff (2 * D)).sum := fun ls => by
    induction ls with
    | nil => intro _; simp
    | cons a rest ihr =>
      intro hls; simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (hterm_nn a (hls a List.mem_cons_self))
        (ihr fun b hb => hls b (List.mem_cons_of_mem a hb))
  rw [hl_eq, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have h1 := hsub_nn l₁ fun a ha => hl_eq ▸ List.mem_append_left _ ha
  have h2 := hsub_nn l₂ fun a ha => hl_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ ha)
  linarith

private theorem weightedSum_poly_pos_and_even_deg {E α : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] {d_bound : ℕ} (hd_pos : 0 < d_bound)
    (l : List α) (w : α → E) (gs : α → Polynomial E)
    (hw : ∀ a ∈ l, 0 ≤ w a) (hdeg_lt : ∀ a ∈ l, (gs a).natDegree < d_bound) :
    let H : Polynomial E := 1 + (l.map fun a => Polynomial.C (w a) * gs a ^ 2).sum
    (∀ x : E, 0 < H.eval x) ∧ ∃ D : ℕ, D < d_bound ∧ H.natDegree = 2 * D := by
  intro H
  have hH_pos : ∀ x : E, 0 < H.eval x := fun x => by
    simp only [H, Polynomial.eval_add, Polynomial.eval_one]
    have hsum_nn : ∀ ls : List α, (∀ a ∈ ls, 0 ≤ w a) →
        0 ≤ ((ls.map fun a => Polynomial.C (w a) * gs a ^ 2).sum).eval x := fun ls => by
      induction ls with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hls
        simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow]
        exact add_nonneg (mul_nonneg (hls a List.mem_cons_self) (sq_nonneg _))
          (ih fun b hb => hls b (List.mem_cons_of_mem a hb))
    linarith [zero_lt_one (α := E), hsum_nn l hw]
  refine ⟨hH_pos, ?_⟩
  let _ := Classical.decEq E
  let active := l.filter fun a => w a ≠ 0 ∧ gs a ≠ 0
  have hH_eq_act : H = 1 + (active.map fun a => Polynomial.C (w a) * gs a ^ 2).sum := by
    dsimp only [H, active]; congr 1
    have hfilt : ∀ ls : List α,
        (ls.map fun a => Polynomial.C (w a) * gs a ^ 2).sum =
          ((ls.filter fun a => w a ≠ 0 ∧ gs a ≠ 0).map
            fun a => Polynomial.C (w a) * gs a ^ 2).sum := fun ls => by
      induction ls with
      | nil => simp
      | cons a tl ih =>
        rw [List.filter_cons, List.map_cons, List.sum_cons, ih]
        by_cases hact : w a ≠ 0 ∧ gs a ≠ 0
        · simp [hact]
        · have hterm0 : Polynomial.C (w a) * gs a ^ 2 = 0 := by
            rcases not_and_or.mp hact with h1 | h2
            · rw [not_not.mp h1, map_zero, zero_mul]
            · rw [not_not.mp h2, zero_pow (by decide : 2 ≠ 0), mul_zero]
          simp [hact, hterm0]
    exact hfilt l
  by_cases hact_empty : active = []
  · exact ⟨0, hd_pos, by rw [hH_eq_act, hact_empty, List.map_nil, List.sum_nil, add_zero,
      Polynomial.natDegree_one]⟩
  · let D : ℕ := (active.map fun a => (gs a).natDegree).foldr max 0
    have hD_le : ∀ a ∈ active, (gs a).natDegree ≤ D := fun a ha =>
      list_foldr_max_le _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hD_ex : ∃ a ∈ active, (gs a).natDegree = D := by
      obtain ⟨a, ha, hdeg⟩ := List.mem_map.mp
        (list_foldr_max_mem (active.map fun a => (gs a).natDegree) (by simp [hact_empty]))
      exact ⟨a, ha, hdeg⟩
    have hD_lt : D < d_bound := by
      obtain ⟨a, ha, hdeg⟩ := hD_ex; rw [← hdeg]; exact hdeg_lt a (List.mem_filter.mp ha).left
    have hact_pos : ∀ a ∈ active, 0 < w a ∧ gs a ≠ 0 := fun a ha => by
      have hf := List.mem_filter.mp ha
      simp only [decide_eq_true_eq] at hf
      exact ⟨lt_of_le_of_ne (hw a hf.left) (Ne.symm hf.right.left), hf.right.right⟩
    have hH_le : H.natDegree ≤ 2 * D := by
      rw [hH_eq_act]
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) (list_sum_natDegree_le _ _ fun q hq => ?_))
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_pow_le.trans (by have := hD_le a ha; omega))
    by_cases hD0 : D = 0
    · exact ⟨0, hd_pos, Nat.eq_zero_of_le_zero (by simpa [hD0] using hH_le)⟩
    · have hpos := weightedSum_poly_active_coeff_pos hact_pos hD_le hD_ex hD0
      exact ⟨D, hD_lt,
        le_antisymm hH_le (Polynomial.le_natDegree_of_ne_zero (hH_eq_act ▸ ne_of_gt hpos))⟩

private theorem realClosure_odd_poly_has_root {K : Type u} [Field K]
    {E : IntermediateField K (AlgebraicClosure K)} {Q_E : Subsemiring E} (hQord : Q_E.IsOrdering)
    (hmax_ext : ∀ (E' : IntermediateField K (AlgebraicClosure K)) (hle : E ≤ E')
      (Q'_E : Subsemiring E'), Q'_E.IsOrdering →
      (∀ x : E, x ∈ Q_E → (⟨x.val, hle x.property⟩ : E') ∈ Q'_E) → E' = E)
    (f : Polynomial E) (hf : Odd f.natDegree) : ∃ x : E, f.IsRoot x := by
  let Ω := AlgebraicClosure K
  let _ : DecidablePred (· ∈ Q_E.toAddSubmonoid) := Classical.decPred _
  let _ : LinearOrder E :=
    LinearOrder.ofAddSubmonoid hQord.isPreordering.isPointed hQord.isSpanning
  have _ : IsOrderedRing E := IsOrderedRing.ofSubsemiring hQord.isPreordering.isPointed
  have _ : IsStrictOrderedRing E := IsOrderedRing.toIsStrictOrderedRing E
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    have hf_odd : Odd f.natDegree := hn.symm ▸ hf
    obtain ⟨p, hpmonic, hpirr, ⟨g, rfl⟩, hpodd⟩ := exists_monic_irreducible_odd_dvd f hf_odd
    have hp_le_n : p.natDegree ≤ n := by
      rw [← hn]
      refine Polynomial.natDegree_le_of_dvd ⟨g, rfl⟩ fun h0 => ?_
      rw [h0, Polynomial.natDegree_zero] at hf_odd; obtain ⟨k, hk⟩ := hf_odd; omega
    by_cases hp1 : p.natDegree = 1
    · exact exists_isRoot_mul_of_monic_natDegree_one hpmonic hp1
    · exfalso
      have hp3 : 3 ≤ p.natDegree := by obtain ⟨t, ht⟩ := hpodd; omega
      obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero (k := Ω) p
        (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega : 0 < p.natDegree)).ne'
      have hβ_int : IsIntegral E β := ⟨p, hpmonic, hβ⟩
      have hmin_eq : minpoly E β = p :=
        Polynomial.eq_of_monic_of_associated (minpoly.monic hβ_int) hpmonic
          ((minpoly.irreducible hβ_int).associated_of_dvd hpirr (minpoly.dvd E β hβ))
      have hβ_notE : β ∉ E := fun hmem => by
        have hrootE : p.IsRoot ⟨β, hmem⟩ := (algebraMap E Ω).injective (by
          rw [map_zero, ← hβ]; exact (Polynomial.eval₂_at_apply (algebraMap E Ω) ⟨β, hmem⟩).symm)
        have hpeq := Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C ⟨β, hmem⟩)
          hpmonic ((Polynomial.irreducible_X_sub_C ⟨β, hmem⟩).associated_of_dvd hpirr
            (Polynomial.dvd_iff_isRoot.mpr hrootE))
        have hdeg1 : p.natDegree = 1 := by rw [← hpeq, Polynomial.natDegree_X_sub_C]
        omega
      let E'E : IntermediateField E Ω := IntermediateField.adjoin E ({β} : Set Ω)
      let E' : IntermediateField K Ω := E'E.restrictScalars K
      have hle : E ≤ E' := fun x hx => IntermediateField.algebraMap_mem E'E ⟨x, hx⟩
      let ιEE' : E →+* E' :=
        { toFun := fun x => ⟨x.val, hle x.property⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      let _ : Algebra E E' := ιEE'.toAlgebra
      have hrep : ∀ z : E', ∃ g : Polynomial E,
          g.natDegree < p.natDegree ∧ (z : Ω) = Polynomial.aeval β g := by
        intro z
        obtain ⟨g₀, hg₀⟩ := adjoin_singleton_subset_range_aeval hpirr hβ z.val z.property
        have hp_ne1 : p ≠ 1 := fun h1 => by rw [h1, Polynomial.natDegree_one] at hp3; omega
        refine ⟨g₀ %ₘ p, Polynomial.natDegree_modByMonic_lt g₀ hpmonic hp_ne1, ?_⟩
        have hev := congrArg (Polynomial.aeval β) (Polynomial.modByMonic_add_div g₀ p)
        rw [map_add, map_mul, hβ, zero_mul, add_zero] at hev
        exact hg₀.symm.trans hev.symm
      have hneg1 : ∀ l : List (E × E'), (∀ pair ∈ l, pair.fst ∈ Q_E) →
          (l.map fun pair => algebraMap E E' pair.fst * pair.snd ^ 2).sum ≠ -1 :=
        fun l hl hsum => by
        choose gs hgs_deg hgs_eq using fun pair : E × E' => hrep pair.snd
        let H : Polynomial E := 1 + (l.map fun pair => Polynomial.C pair.fst * gs pair ^ 2).sum
        have hH_β : Polynomial.aeval β H = 0 := by
          have h2_aux : ∀ ls : List (E × E'),
              Polynomial.aeval β ((ls.map fun pair => Polynomial.C pair.fst * gs pair ^ 2).sum) =
                (((ls.map fun pair =>
                  (algebraMap E E' pair.fst * pair.snd ^ 2 : E')).sum : E') : Ω) :=
            fun ls => by
              induction ls with
              | nil => simp
              | cons pair tl ih' =>
                rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, ih']
                have hcoe : ∀ a b : E', ((a + b : E') : Ω) = (a : Ω) + (b : Ω) := fun _ _ => rfl
                rw [hcoe]; congr 1; rw [map_mul, map_pow, Polynomial.aeval_C, ← hgs_eq pair]; rfl
          have hsumΩ : (((l.map fun pair =>
              (algebraMap E E' pair.fst * pair.snd ^ 2 : E')).sum : E') : Ω) = -1 := by
            rw [hsum]; rfl
          rw [show H = 1 + _ from rfl, map_add, map_one, h2_aux l, hsumΩ]; ring
        obtain ⟨s, hs⟩ := hmin_eq ▸ minpoly.dvd E β hH_β
        have hw : ∀ pair ∈ l, (0 : E) ≤ pair.fst := fun pair hp => by
          change pair.fst - 0 ∈ Q_E.toAddSubmonoid; rw [sub_zero]; exact hl pair hp
        obtain ⟨hH_pos, D, hD_lt, hH_deg⟩ :=
          weightedSum_poly_pos_and_even_deg (by omega : 0 < p.natDegree) l Prod.fst gs hw
            (fun pair _ => hgs_deg pair)
        have hH_pos' : ∀ x : E, 0 < H.eval x := hH_pos
        have hH_deg' : H.natDegree = 2 * D := hH_deg
        have hH_ne0 : H ≠ 0 := fun h0 => by
          have := hH_pos' 0; rw [h0, Polynomial.eval_zero] at this; exact lt_irrefl 0 this
        have hs0 : s ≠ 0 := fun h0 => hH_ne0 (by rw [hs, h0, mul_zero])
        have hdeg_s : s.natDegree + p.natDegree = 2 * D := by
          have h := congrArg Polynomial.natDegree hs
          rw [hH_deg', Polynomial.natDegree_mul hpmonic.ne_zero hs0] at h; omega
        obtain ⟨t, ht⟩ := hpodd
        obtain ⟨x₀, hx₀⟩ := ih s.natDegree (by omega) s ⟨D - t - 1, by omega⟩ rfl
        exact (ne_of_gt (hH_pos' x₀)) (by rw [hs, Polynomial.eval_mul, hx₀, mul_zero])
      obtain ⟨Q'_E, hTsub, hQ'ord⟩ := exists_le_isOrdering_of_isPreordering
        (isPreordering_weightedSquares (E' := E') Q_E hneg1)
      have hE'eq : E' = E := hmax_ext E' hle Q'_E hQ'ord fun x hx =>
        hTsub ⟨[(x, 1)], fun pair hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hx,
          by simp; rfl⟩
      exact hβ_notE (hE'eq ▸ IntermediateField.mem_adjoin_simple_self E β)

private theorem realClosure_finrank_eq_two {K : Type u} [Field K]
    (E : IntermediateField K (AlgebraicClosure K)) [IsRealClosed E] :
    Module.finrank E (AlgebraicClosure K) = 2 := by
  let Ω := AlgebraicClosure K
  let _ : Fact (¬ IsSquare (-1 : E)) :=
    ⟨fun h => IsSemireal.not_isSumSq_neg_one E h.isSumSq⟩
  have hAC_quad : IsAlgClosed (QuadraticAlgebra E (-1) 0) :=
    isAlgClosed_quadraticAlgebra_neg_one E
  obtain ⟨ι, hι2⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (by decide : 0 < 2)
  have hι_rel : ι * ι = (-1 : E) • (1 : Ω) + (0 : E) • ι := by rw [← sq, hι2]; simp
  let φ : QuadraticAlgebra E (-1) 0 →ₐ[E] Ω := QuadraticAlgebra.lift ⟨ι, hι_rel⟩
  have hφ_surj : Function.Surjective φ := fun z => by
    let M : IntermediateField E Ω := φ.fieldRange
    let eM : QuadraticAlgebra E (-1) 0 ≃ₐ[E] M := AlgEquiv.ofBijective
      (φ.codRestrict M.toSubalgebra fun w => ⟨w, rfl⟩)
      ⟨fun a b h => φ.injective (congrArg Subtype.val h), fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
    have hAC_M : IsAlgClosed M :=
      IsAlgClosed.of_ringEquiv (k := QuadraticAlgebra E (-1) 0) M eM.toRingEquiv
    have hz_intM : IsIntegral M z := by
      obtain ⟨g, hg0, hg⟩ := (AlgebraicClosure.isAlgebraic K).isAlgebraic z
      have hg_monic : (Polynomial.C g.leadingCoeff⁻¹ * g).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0)]
      refine ⟨(Polynomial.C g.leadingCoeff⁻¹ * g).map (algebraMap K M), hg_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap M Ω).comp (algebraMap K M) = algebraMap K Ω := rfl
      rw [hcomp, ← Polynomial.aeval_def, map_mul, hg, mul_zero]
    have hmin_deg : (minpoly M z).natDegree = 1 := by
      have hirr := minpoly.irreducible hz_intM
      have hdeg_ne : (minpoly M z).degree ≠ 0 :=
        (Polynomial.natDegree_pos_iff_degree_pos.mp (minpoly.natDegree_pos hz_intM)).ne'
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly M z) hdeg_ne
      have heq := Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C r)
        (minpoly.monic hz_intM) ((Polynomial.irreducible_X_sub_C r).associated_of_dvd hirr
          (Polynomial.dvd_iff_isRoot.mpr hr))
      rw [← heq, Polynomial.natDegree_X_sub_C]
    have hz_eq := eq_algebraMap_neg_coeff_zero_of_minpoly_deg_one hz_intM hmin_deg
    obtain ⟨w, hw⟩ := (-(minpoly M z).coeff 0 : M).property
    exact ⟨w, hw.trans hz_eq.symm⟩
  let eΩ : QuadraticAlgebra E (-1) 0 ≃ₐ[E] Ω := AlgEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩
  rw [← eΩ.toLinearEquiv.finrank_eq]
  exact QuadraticAlgebra.finrank_eq_two (-1) 0

/-- **Artin–Schreier Real Closure Existence Theorem (1926):** for every field `K` and ordering
`P : Subsemiring K`, there exists an algebraic intermediate field `E` between `K` and
`AlgebraicClosure K` that is real-closed (`IsRealClosed E`), extends `P`
(`x ∈ P ↔ IsSquare (algebraMap K E x)`), and has exact codimension
`Module.finrank E (AlgebraicClosure K) = 2`. -/
theorem artin_schreier_exists_realClosure {K : Type u} [Field K] {P : Subsemiring K}
    (hP : P.IsOrdering) :
    ∃ E : IntermediateField K (AlgebraicClosure K),
      IsRealClosed E ∧
        Algebra.IsAlgebraic K E ∧
        (∀ x : K, x ∈ P ↔ IsSquare (algebraMap K E x)) ∧
        Module.finrank E (AlgebraicClosure K) = 2 := by
  let Ω := AlgebraicClosure K
  let ιKΩ : K →+* Ω := algebraMap K Ω
  let S : Set (IntermediateField K Ω × Subsemiring Ω) :=
    {p | (p.snd : Set Ω) ⊆ (p.fst : Set Ω) ∧
      (p.snd.comap (algebraMap p.fst Ω)).IsOrdering ∧
      ∀ x : K, x ∈ P ↔ ιKΩ x ∈ p.snd}
  let baseQ : Subsemiring Ω := P.map ιKΩ
  have hbase : ((⊥ : IntermediateField K Ω), baseQ) ∈ S := by
    refine ⟨fun _ ⟨x, _, hx⟩ => hx ▸ IntermediateField.algebraMap_mem ⊥ x, ?_,
      fun x => ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => ιKΩ.injective hxy ▸ hy⟩⟩
    have hspan : (baseQ.comap (algebraMap (⊥ : IntermediateField K Ω) Ω)).IsSpanning := by
      rw [Subsemiring.isSpanning_def]; rintro ⟨_, x, rfl⟩
      rcases Subsemiring.isSpanning_def.mp hP.isSpanning x with hx | hnx
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨-x, hnx, map_neg ιKΩ x⟩
    have hneg1 : (-1 : (⊥ : IntermediateField K Ω)) ∉
        baseQ.comap (algebraMap (⊥ : IntermediateField K Ω) Ω) := fun ⟨x, hx, hx1⟩ => by
      have hxeq : x = -1 := ιKΩ.injective (by rw [map_neg, map_one]; exact hx1)
      exact hP.isPreordering.neg_one_notMem (hxeq ▸ hx)
    exact isOrdering_of_isPreordering_of_isSpanning
      (Subsemiring.IsPreordering.of_sumSq_le hspan.sumSq_le hneg1) hspan
  obtain ⟨⟨E, Q⟩, _, hmax⟩ := zorn_le_nonempty₀ S
    (fun c hcS hch y₀ hy₀ => realClosure_zorn_chain_ub hcS hch hy₀) (⊥, baseQ) hbase
  obtain ⟨hQsub, hQord, hQP⟩ := hmax.prop
  let Q_E : Subsemiring E := Q.comap (algebraMap E Ω)
  have _ : IsSemireal E := (artin_schreier_exists_isOrdering_iff E).mp ⟨Q_E, hQord⟩
  have hmax_ext : ∀ (E' : IntermediateField K Ω) (hle : E ≤ E') (Q'_E : Subsemiring E'),
      Q'_E.IsOrdering → (∀ x : E, x ∈ Q_E → (⟨x.val, hle x.property⟩ : E') ∈ Q'_E) → E' = E := by
    intro E' hle Q'_E hQ'ord hQ'ext
    let Q' : Subsemiring Ω := Q'_E.map (algebraMap E' Ω)
    have hQ'S : (E', Q') ∈ S := by
      refine ⟨fun _ ⟨z, _, hz⟩ => hz ▸ z.property, ?_,
        fun x => ⟨fun hx => ?_, fun ⟨z, hz, hzx⟩ => ?_⟩⟩
      · have hset : Q'.comap (algebraMap E' Ω) = Q'_E := by
          ext z; exact ⟨fun ⟨w, hw, hEq⟩ => Subtype.ext hEq ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
        rw [hset]; exact hQ'ord
      · have hxQ : ιKΩ x ∈ Q := (hQP x).mp hx
        exact ⟨⟨ιKΩ x, hle (hQsub hxQ)⟩, hQ'ext ⟨ιKΩ x, hQsub hxQ⟩ hxQ, rfl⟩
      · change (z : Ω) = ιKΩ x at hzx; by_contra hx
        have hnxQ := (hQP (-x)).mp ((Subsemiring.isSpanning_def.mp hP.isSpanning x).resolve_left hx)
        have hnz : -z ∈ Q'_E := (Subtype.ext (show ιKΩ (-x) = -(z : Ω) by rw [map_neg, hzx]) :
          (⟨ιKΩ (-x), hle (hQsub hnxQ)⟩ : E') = -z) ▸ hQ'ext ⟨ιKΩ (-x), hQsub hnxQ⟩ hnxQ
        have hz0 := Subsemiring.isPointed_def.mp hQ'ord.isPreordering.isPointed hz hnz
        have hx0 : x = 0 := ιKΩ.injective (by rw [← hzx, hz0]; exact (map_zero ιKΩ).symm)
        exact hx (hx0 ▸ P.zero_mem)
    exact (congrArg Prod.fst (hmax.eq_of_le hQ'S ⟨hle, fun a ha =>
      ⟨⟨a, hle (hQsub ha)⟩, hQ'ext ⟨a, hQsub ha⟩ ha, rfl⟩⟩)).symm
  have hsq_QE : ∀ d : E, d ∈ Q_E → IsSquare d := fun d hd => by
    by_contra hnsq
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (d : Ω) (by decide : 0 < 2)
    have hα_notE : α ∉ E := fun hmem =>
      hnsq ⟨⟨α, hmem⟩, Subtype.ext (by change (d : Ω) = α * α; rw [← sq, hα])⟩
    let E' := realClosureSqrtField E hnsq hα
    have hle : E ≤ E' := fun x hx => ⟨⟨x, hx⟩, 0, by simp⟩
    let ιEE' : E →+* E' :=
      { toFun := fun x => ⟨x.val, hle x.property⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let _ : Algebra E E' := ιEE'.toAlgebra
    obtain ⟨Q'_E, hTsub, hQ'ord⟩ := exists_le_isOrdering_of_isPreordering
      (isPreordering_weightedSquares (E' := E') Q_E
        (realClosure_sqrt_neg_one_ne_weightedSum hQord hd hnsq hα))
    have hE'eq : E' = E := hmax_ext E' hle Q'_E hQ'ord fun x hx =>
      hTsub ⟨[(x, 1)], fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hx,
        by simp; rfl⟩
    exact hα_notE (hE'eq ▸ (⟨0, 1, by simp⟩ : α ∈ E'))
  have hRC_E : IsRealClosed E :=
    { isSquare_or_isSquare_neg := fun a =>
        (Subsemiring.isSpanning_def.mp hQord.isSpanning a).elim
          (fun ha => Or.inl (hsq_QE a ha)) (fun hna => Or.inr (hsq_QE (-a) hna))
      exists_isRoot_of_odd_natDegree := fun {f} hf =>
        realClosure_odd_poly_has_root hQord hmax_ext f hf }
  have halg_KE : Algebra.IsAlgebraic K E := ⟨fun x => by
    obtain ⟨p, hp0, hp⟩ := (AlgebraicClosure.isAlgebraic K).isAlgebraic (x : Ω)
    refine ⟨p, hp0, Subtype.ext ?_⟩
    have hcomp : ((Polynomial.aeval x p : E) : Ω) = Polynomial.aeval (x : Ω) p := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      exact Polynomial.hom_eval₂ p (algebraMap K E) (algebraMap E Ω) x
    rw [hcomp, hp]; rfl⟩
  exact ⟨E, hRC_E, halg_KE,
    fun x => ⟨fun hx => hsq_QE _ ((hQP x).mp hx),
      fun hsq => (hQP x).mpr (hQord.isPreordering.mem_of_isSquare hsq)⟩,
    realClosure_finrank_eq_two E⟩


end Cslib.FieldTheory.NullstellensatzAndArtinSchreier
