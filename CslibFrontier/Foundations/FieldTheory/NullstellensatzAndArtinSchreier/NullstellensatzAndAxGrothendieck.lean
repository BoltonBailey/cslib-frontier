/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init  -- shake: keep
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.TypeStar

/-!
# Hilbert Nullstellensatz Complements, Elimination, and Ax–Grothendieck Sharpness

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
pure-algebraic Nullstellensatz complements, projection/elimination lemmas, and sharpness
counterexamples for `Mathlib.FieldTheory.AxGrothendieck`.

## Main results

* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.span_X_sub_C_eq_ker_eval`: explicit generator
  identity `Ideal.span {X i - C (x i)} = ker (MvPolynomial.eval x)` over any commutative ring.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isMaximal_iff_existsUnique_span_X_sub_C`:
  bijection between points `σ → K` and maximal ideals of `MvPolynomial σ K` with explicit
  generators `X i - C (x i)`.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.hilbert_weak_nullstellensatz_bezout_iff`:
  Bézout refutation characterization for finite polynomial systems over any algebraically closed
  field.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.elimination_ideal_closure`: Zariski closure of
  coordinate projection via the elimination ideal and projection nonemptiness equivalence.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.exists_snoc_root_of_leadingCoeff_ne_zero`:
  hypersurface fiber lifting away from the vanishing locus of the leading coefficient.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.ax_grothendieck_sharpness_counterexamples`:
  characteristic-`0` (`q ↦ q ^ 3` on `ℚ`), characteristic-`p` (`r ↦ r ^ p` on `RatFunc (ZMod p)`),
  and converse (`x ↦ x ^ 2 - x` on any algebraically closed field) sharpness counterexamples.

## References

* D. Hilbert (1893), *Über die vollen Invariantensysteme*, *Math. Ann.* 42;
  A. Grothendieck (1966), *ÉGA IV*; J. Ax (1968), *The elementary theory of finite fields*,
  *Ann. of Math.* 88.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.NullstellensatzAndArtinSchreier

open scoped BigOperators

universe u v

private theorem sub_C_eval_mem_span_X_sub_C {R : Type u} [CommRing R] {σ : Type v}
    (x : σ → R) (f : MvPolynomial σ R) :
    f - MvPolynomial.C (MvPolynomial.eval x f) ∈
      Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    convert Ideal.add_mem _ hp hq using 1
    simp only [map_add]
    ring
  | mul_X p i hp =>
    have hX : MvPolynomial.X i - MvPolynomial.C (x i) ∈
        Ideal.span (Set.range fun j : σ => MvPolynomial.X j - MvPolynomial.C (x j)) :=
      Ideal.subset_span ⟨i, rfl⟩
    convert Ideal.add_mem _ (Ideal.mul_mem_left _ p hX)
      (Ideal.mul_mem_left _ (MvPolynomial.C (x i)) hp) using 1
    simp only [map_mul, MvPolynomial.eval_X]
    ring

/-- Explicit point-ideal generator identity over any commutative ring `R` and variable type `σ`:
`Ideal.span {X i - C (x i)} = ker (MvPolynomial.eval x)`. -/
theorem span_X_sub_C_eq_ker_eval {R : Type u} [CommRing R] {σ : Type v} (x : σ → R) :
    Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) =
      RingHom.ker (MvPolynomial.eval x) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) fun f hf => by
    simpa [RingHom.mem_ker.mp hf] using sub_C_eval_mem_span_X_sub_C x f
  rintro _ ⟨i, rfl⟩
  simp [RingHom.mem_ker]

/-- **Explicit Maximal-Ideal Spectrum Bijection:** over every algebraically closed field `K` and
finite variable type `σ`, the maximal ideals of `MvPolynomial σ K` are in bijection with `σ → K`
via `x ↦ Ideal.span {X i - C (x i)}`. -/
theorem isMaximal_iff_existsUnique_span_X_sub_C {K : Type u} [Field K] [IsAlgClosed K]
    {σ : Type v} [Finite σ] (M : Ideal (MvPolynomial σ K)) :
    M.IsMaximal ↔
      ∃! x : σ → K,
        M = Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) := by
  have hvan : ∀ x : σ → K,
      MvPolynomial.vanishingIdeal K {x} =
        Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) := fun x => by
    rw [span_X_sub_C_eq_ker_eval]
    ext f
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval, RingHom.mem_ker]
  have hinj : Function.Injective fun x : σ → K =>
      Ideal.span (Set.range fun i : σ => MvPolynomial.X i - MvPolynomial.C (x i)) := fun x y hxy =>
    funext fun i => by
      have hmem : MvPolynomial.X i - MvPolynomial.C (x i) ∈ RingHom.ker (MvPolynomial.eval y) := by
        dsimp only at hxy
        rw [← span_X_sub_C_eq_ker_eval, ← hxy]
        exact Ideal.subset_span ⟨i, rfl⟩
      simpa only [RingHom.mem_ker, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        sub_eq_zero, eq_comm] using hmem
  rw [MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton]
  exact ⟨fun ⟨x, hx⟩ =>
      ⟨x, hx.trans (hvan x), fun y hy => hinj (hy.symm.trans (hx.trans (hvan x)))⟩,
    fun ⟨x, hx, _⟩ => ⟨x, hx.trans (hvan x).symm⟩⟩

private theorem zeroLocus_nonempty_iff_ne_top {K : Type u} [Field K] [IsAlgClosed K]
    {σ : Type v} [Finite σ] (I : Ideal (MvPolynomial σ K)) :
    (MvPolynomial.zeroLocus K I).Nonempty ↔ I ≠ ⊤ := by
  rw [← Set.ne_empty_iff_nonempty, not_iff_not]
  refine ⟨fun h => Ideal.radical_eq_top.mp ?_, fun h => h ▸ MvPolynomial.zeroLocus_top⟩
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I, h,
    MvPolynomial.vanishingIdeal_empty]

/-- **Hilbert's Weak Nullstellensatz (Bézout Certificate Form):** over any algebraically closed
field `K`, a finite polynomial system `fs : ι → MvPolynomial σ K` has no common zero in `σ → K` if
and only if `1` lies in its ideal span (`∃ hs, ∑ j, hs j * fs j = 1`). -/
theorem hilbert_weak_nullstellensatz_bezout_iff {K : Type u} [Field K] [IsAlgClosed K]
    {σ : Type v} [Finite σ] {ι : Type*} [Fintype ι] (fs : ι → MvPolynomial σ K) :
    (∀ x : σ → K, ∃ j : ι, MvPolynomial.eval x (fs j) ≠ 0) ↔
      ∃ hs : ι → MvPolynomial σ K, ∑ j : ι, hs j * fs j = 1 := by
  have hnozero : (∀ x : σ → K, ∃ j : ι, MvPolynomial.eval x (fs j) ≠ 0) ↔
      Ideal.span (Set.range fs) = ⊤ := by
    rw [← not_iff_not, ← ne_eq, ← zeroLocus_nonempty_iff_ne_top]
    simp only [Set.Nonempty, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.forall_mem_range,
      MvPolynomial.aeval_eq_eval, not_forall, not_exists, not_not]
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
    rw [MvPolynomial.mem_vanishingIdeal_iff,
      show (∀ y ∈ (fun z : Fin (n + 1) → K => z ∘ Fin.castSucc) '' MvPolynomial.zeroLocus K I,
          MvPolynomial.aeval y f = 0) ↔
        MvPolynomial.rename Fin.castSucc f ∈
          MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) by
        simp only [Set.forall_mem_image, MvPolynomial.mem_vanishingIdeal_iff,
          MvPolynomial.aeval_eq_eval, MvPolynomial.eval_rename],
      MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I]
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
  let P : Polynomial K :=
    ∑ k : Fin (d + 1), Polynomial.monomial k.val (MvPolynomial.eval x (cs k))
  have hPd : P.coeff d = MvPolynomial.eval x (cs (Fin.last d)) := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single (Fin.last d)]
    · simp
    · exact fun j _ hj => Finsupp.single_eq_of_ne fun h => hj (Fin.ext h.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  have hle : d ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (hPd ▸ hlead)
  obtain ⟨t, ht⟩ :=
    IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  refine ⟨t, ?_⟩
  have hcomp : Fin.snoc x t ∘ Fin.castSucc = x := funext fun i => by simp [Fin.snoc_castSucc]
  simpa only [P, Polynomial.IsRoot.def, map_sum, map_mul, map_pow, MvPolynomial.eval_rename, hcomp,
    MvPolynomial.eval_X, Fin.snoc_last, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using
    ht

private theorem rat_cube_ne_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  have hq2 : ((q.num : ℚ) / (q.den : ℚ)) ^ 3 = 2 := by rwa [Rat.num_div_den]
  rw [div_pow] at hq2
  have h2 : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by
    exact_mod_cast (div_eq_iff (pow_ne_zero 3 (Nat.cast_ne_zero.mpr q.den_nz))).mp hq2
  have hnum : q.num.natAbs ^ 3 = 2 * q.den ^ 3 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs h2
  obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 3, hnum⟩
  have h2b : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow (n := 3) ⟨2 * k ^ 3, by
    rw [hk] at hnum
    linarith⟩
  have h2dvd1 : 2 ∣ 1 := q.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ h2b
  omega

private theorem ratFunc_pow_prime_ne_X (p : ℕ) [hp : Fact p.Prime] (r : RatFunc (ZMod p)) :
    r ^ p ≠ algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) Polynomial.X := by
  intro hr
  let ι := algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p))
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  have hdn0 := RatFunc.denom_ne_zero r
  have hdn : (ι r.denom) ^ p ≠ 0 :=
    pow_ne_zero p fun h0 => hdn0 (hinj (h0.trans (map_zero ι).symm))
  rw [← RatFunc.num_div_denom r, div_pow] at hr
  have hnum : r.num ^ p = Polynomial.X * r.denom ^ p :=
    hinj (by simpa only [map_pow, map_mul] using (div_eq_iff hdn).mp hr)
  have hdeg := congrArg Polynomial.natDegree hnum
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_mul (pow_ne_zero p hdn0),
    Polynomial.natDegree_pow] at hdeg
  have hmod := congrArg (· % p) hdeg
  rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.out.one_lt] at hmod
  omega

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
  refine ⟨⟨(Odd.strictMono_pow (by decide : Odd 3)).injective,
    fun h => let ⟨q, hq⟩ := h 2; rat_cube_ne_two q hq, rat_cube_ne_two⟩, ?_, ?_⟩
  · intro p _
    have : CharP (RatFunc (ZMod p)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
    exact ⟨(frobenius (RatFunc (ZMod p)) p).injective,
      fun h => let ⟨r, hr⟩ := h _; ratFunc_pow_prime_ne_X p r hr, ratFunc_pow_prime_ne_X p⟩
  · intro K _ _
    refine ⟨fun y => ?_, fun hinj => zero_ne_one (hinj (by ring : (0 : K) ^ 2 - 0 = 1 ^ 2 - 1))⟩
    let f : Polynomial K := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C y
    have hdeg : f.natDegree = 2 := by
      dsimp only [f]
      compute_degree!
    obtain ⟨x, hx⟩ :=
      IsAlgClosed.exists_root f (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    exact ⟨x, by simpa only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hx⟩

end Cslib.FieldTheory.NullstellensatzAndArtinSchreier
