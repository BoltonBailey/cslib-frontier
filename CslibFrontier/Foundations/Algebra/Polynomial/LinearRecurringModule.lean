/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Algebra/LinearRecurrence.lean`)

public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Linear recurring sequences are polynomials modulo the characteristic polynomial

Fix a field `K` and a monic `f ∈ K[X]` of degree `L`. The sequences `u : ℕ → K` that satisfy the
linear recurrence of `f`, that is `aeval shift f u = 0`, or `minpoly u ∣ f`
(`Cslib.LinearRecurringSeq.minpoly_dvd_iff`), have three standard descriptions, which this file
proves.

**The Galois register.** Its states are the elements of `K[X] / (f)` (`AdjoinRoot f`), one clock
step multiplies the state by the root `X`, and the output is the linear *tap*
`Cslib.LinearRecurringSeq.galoisTap`: the coefficient of `X ^ (L - 1)` in the remainder modulo
`f`. Started from the state `g`, it outputs `Cslib.LinearRecurringSeq.galoisSeq hf g`, the
sequence `n ↦ tap (Xⁿ g)`. This map is a `K`-linear isomorphism from `AdjoinRoot f` onto the
solutions (`Cslib.LinearRecurringSeq.galoisEquiv`), and it turns multiplication by any `p` into
`aeval shift p` (`Cslib.LinearRecurringSeq.galoisSeq_mk_mul`). So the solutions, with `X` acting
as the shift, form a `K[X]`-module isomorphic to `K[X] / (f)`. Mathlib gives `AdjoinRoot f` no
`K[X]`-module instance, so this is stated as these two facts rather than as a single `K[X]`-linear
equivalence. The state `1` gives the *impulse response* `0, …, 0, 1, …`
([Lidl and Niederreiter, §8.2, p. 402][LidlNiederreiter1997];
`Cslib.LinearRecurringSeq.galoisSeq_one_apply_of_lt`). For irreducible `f` over a finite field,
`n ↦ ℓ(αⁿ g)` for a linear functional `ℓ` is the trace representation of
[Lidl and Niederreiter, Theorem 8.24, p. 406][LidlNiederreiter1997].

**The Fibonacci register** is Mathlib's: the state is the window of `L` consecutive terms
(`LinearRecurrence.toInit`) and the step is `LinearRecurrence.tupleSucc` of the recurrence
`Cslib.LinearRecurringSeq.recurrence f` of `f`. The linear isomorphism
`Cslib.LinearRecurringSeq.galoisToFibonacci`, `g ↦ (tap g, tap (X g), …, tap (X ^ (L - 1) g))`,
conjugates the two step maps (`Cslib.LinearRecurringSeq.galoisToFibonacci_root_mul`).

**Generating functions.** With the reciprocal polynomial `f* = X ^ L f(1 / X)`
(`Polynomial.reverse`), `u` is a solution exactly when `f* · ∑ uₙ Xⁿ` is a polynomial of degree
less than `L` (`Cslib.LinearRecurringSeq.aeval_shift_eq_zero_iff_reverse_mul`). For `f ≠ 0`,
`f*` has the leading coefficient of `f` as constant coefficient, so it is a unit of `K⟦X⟧`, and
`g ↦ g / f*` is a bijection from the polynomials of degree less than `L` onto the solutions
(`Cslib.LinearRecurringSeq.bijOn_genFun`). This is stated after
[Lidl and Niederreiter, Theorem 8.40, pp. 416–417][LidlNiederreiter1997], which works over a
finite field. The impulse response has generating function `X ^ (L - 1) / f*`.

**Periods.** The least period of the sequence from state `g` is the least period of `g` under
multiplication by the root (`Cslib.LinearRecurringSeq.minimalPeriod_shift_galoisSeq`); for the
impulse response it is `orderOf (AdjoinRoot.root f)`, the order of `f`
([Lidl and Niederreiter, Theorem 8.27, p. 408][LidlNiederreiter1997]). Over any field both
sides are `0` when the root has infinite multiplicative order: for example when `f.coeff 0 = 0`,
since the root is then not a unit, or for `f = X - 2` over `ℚ`. Over a finite field the root has
finite order exactly when `f.coeff 0 ≠ 0`; when `f.coeff 0 = 0` the impulse response is only
eventually periodic, and the source's order of `f` first removes the factor `X ^ h` of `f` (its
Definition 3.2, p. 84).

## Main definitions

* `Cslib.LinearRecurringSeq.recurrence`: the recurrence `u (n + L) = -∑ f.coeff i * u (n + i)`.
* `Cslib.LinearRecurringSeq.galoisTap`, `Cslib.LinearRecurringSeq.galoisSeq`: the output tap and
  the output sequences of the Galois register.
* `Cslib.LinearRecurringSeq.galoisEquiv`: the states of the Galois register are the solutions.
* `Cslib.LinearRecurringSeq.galoisToFibonacci`: Galois states to Fibonacci states.

## Main results

* `Cslib.LinearRecurringSeq.galoisSeq_mk_mul`, `Cslib.LinearRecurringSeq.galoisEquiv`: the module
  form.
* `Cslib.LinearRecurringSeq.galoisToFibonacci_root_mul`: the Fibonacci–Galois conjugacy.
* `Cslib.LinearRecurringSeq.minpoly_galoisSeq_one`,
  `Cslib.LinearRecurringSeq.minimalPeriod_shift_galoisSeq_one`: the impulse response has minimal
  polynomial `f` and least period `orderOf (AdjoinRoot.root f)`.
* `Cslib.LinearRecurringSeq.aeval_shift_eq_zero_iff_reverse_mul`,
  `Cslib.LinearRecurringSeq.bijOn_genFun`,
  `Cslib.LinearRecurringSeq.reverse_mul_mk_galoisSeq_one`: generating functions.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed., Ch. 8.
-/

public section

namespace Cslib.LinearRecurringSeq

open Polynomial AdjoinRoot
open scoped PowerSeries

variable {K : Type*} [Field K] {f : K[X]}

/-! ### The recurrence of a polynomial -/

/-- The linear recurrence `u (n + L) = -∑_{i < L} f.coeff i * u (n + i)` of a polynomial `f` of
degree `L`; for monic `f` its characteristic polynomial is `f` (`charPoly_recurrence`). -/
@[expose] noncomputable def recurrence (f : K[X]) : LinearRecurrence K :=
  ⟨f.natDegree, fun i => -f.coeff i⟩

/-- The characteristic polynomial of the recurrence of a monic `f` is `f`. -/
theorem charPoly_recurrence (hf : f.Monic) : (recurrence f).charPoly = f := by
  change monomial f.natDegree 1 - ∑ i : Fin f.natDegree, monomial (i : ℕ) (-f.coeff i) = f
  rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (-f.coeff i)) f.natDegree]
  conv_rhs => rw [hf.as_sum]
  simp only [← C_mul_X_pow_eq_monomial, map_neg, Finset.sum_neg_distrib, sub_neg_eq_add, C_1,
    one_mul]

/-- The solutions of the recurrence of a monic `f` are the sequences that `f` annihilates. -/
theorem mem_solSpace_recurrence (hf : f.Monic) {u : ℕ → K} :
    u ∈ (recurrence f).solSpace ↔ aeval shift f u = 0 := by
  rw [← LinearRecurrence.is_sol_iff_mem_solSpace, LinearRecurrence.isSolution_iff_aeval_shift,
    charPoly_recurrence hf]

/-! ### The Galois register -/

private theorem shift_apply (u : ℕ → K) (n : ℕ) : shift u n = u (n + 1) := by
  simpa using shift_pow_apply 1 u n

/-- The output tap of the Galois register: the coefficient of `X ^ (L - 1)` in the remainder of a
state modulo `f`. -/
@[expose] noncomputable def galoisTap (hf : f.Monic) : AdjoinRoot f →ₗ[K] K :=
  lcoeff K (f.natDegree - 1) ∘ₗ modByMonicHom hf

/-- The output of the Galois register started from the state `g`: term `n` is the tap of
`Xⁿ g`. -/
noncomputable def galoisSeq (hf : f.Monic) : AdjoinRoot f →ₗ[K] ℕ → K :=
  LinearMap.pi fun n => galoisTap hf ∘ₗ LinearMap.mulLeft K (root f ^ n)

/-- Term `n` of the output from `g` is the tap of `Xⁿ g`. -/
theorem galoisSeq_apply (hf : f.Monic) (g : AdjoinRoot f) (n : ℕ) :
    galoisSeq hf g n = galoisTap hf (root f ^ n * g) := by
  simp only [galoisSeq, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]

/-- One step of the Galois register shifts its output. -/
theorem galoisSeq_root_mul (hf : f.Monic) (g : AdjoinRoot f) :
    galoisSeq hf (root f * g) = shift (galoisSeq hf g) := funext fun n => by
  rw [shift_apply, galoisSeq_apply, galoisSeq_apply, pow_succ, mul_assoc]

/-- **The output map is `K[X]`-linear**: multiplying the state by `p` applies `p` to the output
sequence, with `X` acting as the shift. -/
theorem galoisSeq_mk_mul (hf : f.Monic) (p : K[X]) (g : AdjoinRoot f) :
    galoisSeq hf (mk f p * g) = aeval shift p (galoisSeq hf g) := by
  induction p using Polynomial.induction_on generalizing g with
  | C a =>
    rw [mk_C, aeval_C, Module.algebraMap_end_apply, ← map_smul, Algebra.smul_def]
    rfl
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, map_add, LinearMap.add_apply]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, (mk f).map_mul, mk_X, mul_assoc, ih, galoisSeq_root_mul,
      map_mul (aeval shift) (C a * X ^ n) X, aeval_X, mul_apply_eq_comp]

/-- The Galois register outputs solutions of the recurrence of `f`. -/
theorem aeval_shift_galoisSeq (hf : f.Monic) (g : AdjoinRoot f) :
    aeval shift f (galoisSeq hf g) = 0 := by
  rw [← galoisSeq_mk_mul, mk_self, zero_mul, map_zero]

/-- Different states give different outputs: the tap is a nondegenerate functional. -/
theorem galoisSeq_injective (hf : f.Monic) : Function.Injective (galoisSeq hf) :=
  (injective_iff_map_eq_zero _).2 fun g hg => by
    obtain ⟨p, rfl⟩ := mk_surjective g
    rw [← mk_leftInverse hf (mk f p), modByMonicHom_mk] at hg ⊢
    set r := p %ₘ f
    by_contra hr
    have hr0 : r ≠ 0 := fun h => hr (by rw [h, map_zero])
    have hd : r.natDegree < f.natDegree := natDegree_lt_natDegree hr0 (degree_modByMonic_lt _ hf)
    set d := f.natDegree - 1 - r.natDegree
    have hk := congrFun hg d
    rw [galoisSeq_apply, Pi.zero_apply, galoisTap, LinearMap.comp_apply, ← mk_X, ← map_pow,
      ← map_mul, modByMonicHom_mk, (modByMonic_eq_self_iff hf).2, lcoeff_apply,
      show f.natDegree - 1 = r.natDegree + d by omega, coeff_X_pow_mul] at hk
    · exact hr0 (leadingCoeff_eq_zero.1 hk)
    · rw [degree_mul, degree_X_pow, degree_eq_natDegree hr0, degree_eq_natDegree hf.ne_zero]
      exact_mod_cast (by omega : d + r.natDegree < f.natDegree)

/-- The Galois output map, with its values in the solution space of `f`. -/
private noncomputable def galoisSeqSol (hf : f.Monic) :
    AdjoinRoot f →ₗ[K] (recurrence f).solSpace :=
  (galoisSeq hf).codRestrict _ fun g => (mem_solSpace_recurrence hf).2 (aeval_shift_galoisSeq hf g)

/-- The Galois output map is a bijection onto the solutions: it is injective, and both spaces
have dimension `L`. -/
private theorem galoisSeqSol_bijective (hf : f.Monic) : Function.Bijective (galoisSeqSol hf) := by
  have := (powerBasis' hf).finite
  have := Module.Finite.of_basis (recurrence f).basis
  have hinj : Function.Injective (galoisSeqSol hf) := fun _ _ h =>
    galoisSeq_injective hf (congrArg Subtype.val h)
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [(powerBasis' hf).finrank, Module.finrank_eq_card_basis (recurrence f).basis, Fintype.card_fin]
  rfl

/-- **The states of the Galois register are the solutions**: `g ↦ (n ↦ tap (Xⁿ g))` is a
`K`-linear isomorphism from `K[X] / (f)` onto the solutions of the recurrence of `f`. With
`Cslib.LinearRecurringSeq.galoisSeq_mk_mul` it is an isomorphism of `K[X]`-modules. -/
noncomputable def galoisEquiv (hf : f.Monic) : AdjoinRoot f ≃ₗ[K] (recurrence f).solSpace :=
  LinearEquiv.ofBijective (galoisSeqSol hf) (galoisSeqSol_bijective hf)

/-- `galoisEquiv` sends a state to the output of the Galois register from it. -/
theorem coe_galoisEquiv (hf : f.Monic) (g : AdjoinRoot f) :
    (galoisEquiv hf g : ℕ → K) = galoisSeq hf g := by
  simp only [galoisEquiv, LinearEquiv.ofBijective_apply, galoisSeqSol, LinearMap.codRestrict_apply]

/-- Every solution of the recurrence of `f` is the output of the Galois register from some
state. -/
theorem exists_galoisSeq_eq (hf : f.Monic) {u : ℕ → K} (hu : aeval shift f u = 0) :
    ∃ g, galoisSeq hf g = u :=
  let ⟨g, hg⟩ := (galoisSeqSol_bijective hf).2 ⟨u, (mem_solSpace_recurrence hf).2 hu⟩
  ⟨g, congrArg Subtype.val hg⟩

/-! ### The Fibonacci register -/

/-- Galois states to Fibonacci states: `g ↦ (tap g, tap (X g), …, tap (X ^ (L - 1) g))`, the
first `L` outputs of the Galois register. -/
noncomputable def galoisToFibonacci (hf : f.Monic) :
    AdjoinRoot f ≃ₗ[K] Fin f.natDegree → K :=
  (galoisEquiv hf).trans (recurrence f).toInit

/-- The Fibonacci state of `g` lists the first `L` outputs of the Galois register from `g`. -/
theorem galoisToFibonacci_apply (hf : f.Monic) (g : AdjoinRoot f) (i : Fin f.natDegree) :
    galoisToFibonacci hf g i = galoisSeq hf g i :=
  coe_galoisEquiv hf g ▸ rfl

/-- **The Fibonacci and Galois registers are conjugate**: one step of the Galois register
(multiplication by the root) corresponds to one step `LinearRecurrence.tupleSucc` of the Fibonacci
register. -/
theorem galoisToFibonacci_root_mul (hf : f.Monic) (g : AdjoinRoot f) :
    galoisToFibonacci hf (root f * g) = (recurrence f).tupleSucc (galoisToFibonacci hf g) := by
  funext i
  simp only [LinearRecurrence.tupleSucc, LinearMap.coe_mk, AddHom.coe_mk, galoisToFibonacci_apply,
    galoisSeq_root_mul, shift_apply]
  split_ifs with h
  · rfl
  · have hsol := (mem_solSpace_recurrence hf).2 (aeval_shift_galoisSeq hf g) 0
    simp only [zero_add] at hsol
    rw [show (i : ℕ) + 1 = (recurrence f).order from Nat.le_antisymm i.isLt (not_lt.1 h)]
    exact hsol

/-! ### The impulse response and periods -/

/-- **The impulse response**: from the state `1` the Galois register outputs `0, …, 0, 1` in its
first `L` terms. -/
theorem galoisSeq_one_apply_of_lt (hf : f.Monic) {n : ℕ} (hn : n < f.natDegree) :
    galoisSeq hf 1 n = if n = f.natDegree - 1 then 1 else 0 := by
  rw [galoisSeq_apply, mul_one, galoisTap, LinearMap.comp_apply, ← mk_X, ← map_pow,
    modByMonicHom_mk, (modByMonic_eq_self_iff hf).2, lcoeff_apply, coeff_X_pow]
  · simp only [eq_comm]
  · rw [degree_X_pow, degree_eq_natDegree hf.ne_zero]
    exact_mod_cast hn

/-- The impulse response has minimal polynomial `f`. -/
theorem minpoly_galoisSeq_one (hf : f.Monic) : minpoly (galoisSeq hf 1) = f :=
  minpoly_eq_of_dvd hf (aeval_shift_galoisSeq hf 1) (mk_eq_zero.1 <| galoisSeq_injective hf <| by
    rw [← mul_one (mk f _), galoisSeq_mk_mul, aeval_minpoly, map_zero])

/-- The least period of the output from state `g` is the least period of `g` under the Galois
step. -/
theorem minimalPeriod_shift_galoisSeq (hf : f.Monic) (g : AdjoinRoot f) :
    Function.minimalPeriod shift (galoisSeq hf g) = Function.minimalPeriod (root f * ·) g :=
  Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt,
      ← Function.Semiconj.iterate_right (galoisSeq_root_mul hf) n g] using
      (galoisSeq_injective hf).eq_iff

/-- **The least period of the impulse response is the order of `f`**, `orderOf (root f)`, after
[Lidl and Niederreiter, Theorem 8.27, p. 408][LidlNiederreiter1997]. Here `K` is any field. When
`f.coeff 0 = 0`, both sides are `0` (the root is not a unit and the sequence is not purely
periodic), whereas the source's order of `f` first removes the factor `X ^ h` of `f`. -/
theorem minimalPeriod_shift_galoisSeq_one (hf : f.Monic) :
    Function.minimalPeriod shift (galoisSeq hf 1) = orderOf (root f) :=
  minimalPeriod_shift_galoisSeq hf 1

/-! ### Generating functions -/

/-- Coefficient `n + L` of `f* · ∑ uₙ Xⁿ` is term `n` of `aeval shift f u`. -/
theorem coeff_reverse_mul_mk_add (f : K[X]) (u : ℕ → K) (n : ℕ) :
    PowerSeries.coeff (n + f.natDegree) ((f.reverse : K⟦X⟧) * PowerSeries.mk u) =
      aeval shift f u n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, aeval_shift_apply]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  rw [← Finset.sum_subset
    (Finset.range_subset_range.2 (by omega : f.natDegree + 1 ≤ n + f.natDegree + 1))
    fun i _ hi => by
      have := not_lt.1 (Finset.mem_range.not.1 hi)
      rw [coeff_reverse, revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
        zero_mul], ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [coeff_reverse, revAt_le (by omega), show f.natDegree - (f.natDegree + 1 - 1 - i) = i by omega,
    show n + f.natDegree - (f.natDegree + 1 - 1 - i) = n + i by omega]

/-- **Generating functions of solutions**: `u` satisfies the recurrence of `f` exactly when
`f* · ∑ uₙ Xⁿ` is a polynomial of degree less than `L`, for the reciprocal polynomial
`f* = Polynomial.reverse f`; stated after the first half of
[Lidl and Niederreiter, Theorem 8.40, pp. 416–417][LidlNiederreiter1997]. -/
theorem aeval_shift_eq_zero_iff_reverse_mul (f : K[X]) (u : ℕ → K) :
    aeval shift f u = 0 ↔
      ∃ g : K[X], g.degree < f.natDegree ∧ (f.reverse : K⟦X⟧) * PowerSeries.mk u = g := by
  refine ⟨fun h => ⟨PowerSeries.trunc f.natDegree (f.reverse * PowerSeries.mk u),
      PowerSeries.degree_trunc_lt _ _, PowerSeries.ext fun n => ?_⟩,
    fun ⟨g, hg, h⟩ => funext fun n => ?_⟩
  · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [show n = n - f.natDegree + f.natDegree by omega, coeff_reverse_mul_mk_add, h,
        Pi.zero_apply]
  · rw [← coeff_reverse_mul_mk_add, h, Polynomial.coeff_coe, Pi.zero_apply,
      coeff_eq_zero_of_degree_lt (hg.trans_le (by exact_mod_cast Nat.le_add_left _ _))]

/-- **Solutions are the fractions `g / f*`**: for nonzero `f`, the map sending a polynomial `g` of
degree less than `L` to the coefficient sequence of `g / f*` is a bijection onto the sequences
that `f` annihilates; stated after
[Lidl and Niederreiter, Theorem 8.40, pp. 416–417][LidlNiederreiter1997] and the remark after it.
For `f = 0` it fails: every sequence is annihilated, but the only fraction is `0`. -/
theorem bijOn_genFun (hf : f ≠ 0) :
    Set.BijOn (fun (g : K[X]) (n : ℕ) => PowerSeries.coeff n ((g : K⟦X⟧) * (f.reverse : K⟦X⟧)⁻¹))
      {g | g.degree < f.natDegree} {u | aeval shift f u = 0} := by
  have hinv : (f.reverse : K⟦X⟧)⁻¹ * (f.reverse : K⟦X⟧) = 1 :=
    PowerSeries.inv_mul_cancel _ (by
      simpa only [Polynomial.constantCoeff_coe, coeff_zero_reverse] using leadingCoeff_ne_zero.2 hf)
  have key (g : K[X]) : (f.reverse : K⟦X⟧) *
      PowerSeries.mk (fun n => PowerSeries.coeff n ((g : K⟦X⟧) * (f.reverse : K⟦X⟧)⁻¹)) = g := by
    rw [show PowerSeries.mk (fun n => PowerSeries.coeff n ((g : K⟦X⟧) * (f.reverse : K⟦X⟧)⁻¹)) =
      g * (f.reverse : K⟦X⟧)⁻¹ from PowerSeries.ext fun n => PowerSeries.coeff_mk _ _,
      mul_comm, mul_assoc, hinv, mul_one]
  refine ⟨fun g hg => (aeval_shift_eq_zero_iff_reverse_mul f _).2 ⟨g, hg, key g⟩,
    fun g _ g' _ h => Polynomial.coe_injective (R := K)
      ((key g).symm.trans ((congrArg (fun v => (f.reverse : K⟦X⟧) * PowerSeries.mk v) h).trans
        (key g'))),
    fun u hu => ?_⟩
  obtain ⟨g, hg, h⟩ := (aeval_shift_eq_zero_iff_reverse_mul f u).1 hu
  have h' : (g : K⟦X⟧) * (f.reverse : K⟦X⟧)⁻¹ = PowerSeries.mk u := by
    rw [← h, mul_comm, ← mul_assoc, hinv, one_mul]
  exact ⟨g, hg,
    funext fun n => (congrArg (PowerSeries.coeff n) h').trans (PowerSeries.coeff_mk n u)⟩

/-- **The impulse response has generating function `X ^ (L - 1) / f*`.** -/
theorem reverse_mul_mk_galoisSeq_one (hf : f.Monic) (hL : 0 < f.natDegree) :
    (f.reverse : K⟦X⟧) * PowerSeries.mk (galoisSeq hf 1) = PowerSeries.X ^ (f.natDegree - 1) := by
  ext n
  rw [PowerSeries.coeff_X_pow]
  by_cases hn : n < f.natDegree
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n)]
    · rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_zero_reverse, hf.leadingCoeff,
        one_mul, galoisSeq_one_apply_of_lt hf hn]
    · rintro ⟨i, j⟩ hp hp0
      rw [Finset.mem_antidiagonal] at hp
      rw [PowerSeries.coeff_mk, galoisSeq_one_apply_of_lt hf (by omega),
        ite_eq_right (by grind), mul_zero]
    · simp
  · rw [show n = n - f.natDegree + f.natDegree by omega, coeff_reverse_mul_mk_add,
      aeval_shift_galoisSeq, Pi.zero_apply, ite_eq_right (by omega)]

end Cslib.LinearRecurringSeq
