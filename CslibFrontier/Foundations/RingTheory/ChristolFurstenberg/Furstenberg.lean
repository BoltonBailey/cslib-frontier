/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FormalSeries

import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.Christol
import CslibFrontier.Foundations.RingTheory.ChristolFurstenberg.FractionBridge
import Mathlib.FieldTheory.Finite.Basic

/-!
# Furstenberg Hadamard Closure, Ring Closure, and Rational Power Series

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) closure properties of
algebraic and rational formal power series: H. Furstenberg's (1967) finite-field Hadamard-product
and pointwise-combiner closure via Christol's automaton product, unary Cartier section closure,
arbitrary-field ring closure (`AlgebraicSeriesRingClosure`), integral-domain rationality implies
algebraicity (`isAlgebraicSeries_of_isRationalSeries`), and the characterization of rational
formal power series over finite fields as eventually periodic sequences
(`isRationalSeries_iff_eventuallyPeriodic`).

## Main definitions

* `Cslib.RingTheory.ChristolAutomaticSeries.hadamardMul`: Coefficientwise Hadamard product.
* `Cslib.RingTheory.ChristolAutomaticSeries.AlgebraicSeriesRingClosure`: Bundled ring closure
  of algebraic formal power series under polynomials, addition, negation, and Cauchy product.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsRationalSeries`: Rationality over `R[X]` for an
  integral domain `R`.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsEventuallyPeriodicSeq`: Eventual periodicity.

## Main results

* `Cslib.RingTheory.ChristolAutomaticSeries.furstenberg_hadamard_and_pointwise_algebraic`:
  Furstenberg Hadamard-product and arbitrary binary pointwise-combiner closure.
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_cartierOp`: Unary Cartier section
  closure of finite-field algebraic power series.
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_ring_closure`: Ring closure of
  algebraic power series over any field `F`.
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_of_isRationalSeries`: Every
  rational formal power series over any integral domain `R` is algebraic over `R[X]`.
* `Cslib.RingTheory.ChristolAutomaticSeries.isRationalSeries_iff_eventuallyPeriodic`: Over every
  finite field, a formal power series is rational iff its coefficient sequence is eventually
  periodic.

## Implementation notes

* `Christol` is imported privately because none of the public statements in this module mention
  automata, base-`q` digits, or fraction fields.
* `isAlgebraicSeries_of_isRationalSeries` is stated over an arbitrary `[CommRing R] [IsDomain R]`
  (dropping the unnecessary `[Field F] [Finite F]` assumptions while excluding zero-divisor rings
  where `B ≠ 0` collapses), while `isRationalSeries_iff_eventuallyPeriodic` is a standalone `↔`
  equivalence suitable for direct rewriting.
* `AlgebraicSeriesRingClosure.neg` drops the extraneous second series parameter and closes `-f`
  directly from `IsAlgebraicSeries f`.

## References

* H. Furstenberg, *Algebraic functions over finite fields*, *J. Algebra* **7**(2) (1967),
  271–277 (Theorem 2 proves the diagonal-of-rational-series theorem, with finite-field
  Hadamard-product closure as a corollary; proved here via Christol's automaton product).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.ChristolAutomaticSeries

open scoped BigOperators ChristolSeriesFrac

universe u

/-! ### Furstenberg Hadamard closure and Cartier closure -/

/-- Hadamard (coefficientwise) product `(f ⊙ g)_n = f_n * g_n` of two formal power series. -/
@[expose] def hadamardMul {R : Type u} [Mul R] (f g : FormalSeries R) : FormalSeries R :=
  ⟨fun n => f.coeff n * g.coeff n⟩

/-- H. Furstenberg's (1967) finite-field Hadamard-product closure (a corollary of Theorem 2, proved
here via Christol's automaton product) together with closure under arbitrary binary coefficientwise
combiners `φ : F → F → F`: if `f, g : FormalSeries F` are algebraic over `F[X]`, then both
`hadamardMul f g` and `⟨fun n => φ (f.coeff n) (g.coeff n)⟩` are algebraic over `F[X]`. -/
theorem furstenberg_hadamard_and_pointwise_algebraic {F : Type u} [Field F] [Finite F]
    {f g : FormalSeries F} (hf : IsAlgebraicSeries f) (hg : IsAlgebraicSeries g) :
    IsAlgebraicSeries (hadamardMul f g) ∧
    (∀ φ : F → F → F, IsAlgebraicSeries ⟨fun n => φ (f.coeff n) (g.coeff n)⟩) := by
  let : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  -- Build the synchronous product LSD automaton for an arbitrary binary combiner `φ`.
  have hpw : ∀ φ : F → F → F, IsAlgebraicSeries ⟨fun n => φ (f.coeff n) (g.coeff n)⟩ := by
    intro φ
    obtain ⟨S1, hFin1, A1, hA1⟩ := (christol_four_way_algebraic_iff f).algebraic_iff_automatic.mp hf
    obtain ⟨S2, hFin2, A2, hA2⟩ := (christol_four_way_algebraic_iff g).algebraic_iff_automatic.mp hg
    let A : FiniteLSDAutomaton q hq F (S1 × S2) :=
      { start := (A1.start, A2.start)
        step := fun p d => (A1.step p.fst d, A2.step p.snd d)
        out := fun p => φ (A1.out p.fst) (A2.out p.snd)
        zero_out := fun p => by
          dsimp only
          rw [A1.zero_out, A2.zero_out] }
    have hfold : ∀ (ds : List (Fin q)) (s1 : S1) (s2 : S2),
        ds.foldl A.step (s1, s2) = (ds.foldl A1.step s1, ds.foldl A2.step s2) := by
      intro ds
      induction ds with
      | nil =>
        intro _ _
        rfl
      | cons d ds ih =>
        intro s1 s2
        rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
        exact ih (A1.step s1 d) (A2.step s2 d)
    have hauto : IsQAutomatic q hq (fun n => φ (f.coeff n) (g.coeff n)) := by
      refine ⟨S1 × S2, inferInstance, A, fun n => ?_⟩
      dsimp only [FiniteLSDAutomaton.evalNat, FiniteLSDAutomaton.evalDigits, A]
      rw [hfold, ← hA1 n, ← hA2 n]
      rfl
    exact (christol_four_way_algebraic_iff
      ⟨fun n => φ (f.coeff n) (g.coeff n)⟩).algebraic_iff_automatic.mpr hauto
  exact ⟨hpw (fun a b => a * b), hpw⟩

/-- Unary Cartier section closure of finite-field algebraic power series: if `f : FormalSeries F`
is algebraic over `F[X]`, then `cartierOp q r f` is algebraic over `F[X]` for every `r < q`
(`q = Fintype.card F`). -/
theorem isAlgebraicSeries_cartierOp {F : Type u} [Field F] [Fintype F]
    {f : FormalSeries F} (hf : IsAlgebraicSeries f) (r : ℕ) (hr : r < Fintype.card F) :
    IsAlgebraicSeries (cartierOp (Fintype.card F) r f) := by
  set q := Fintype.card F
  have hiff_f := christol_four_way_algebraic_iff f
  have hf_fin : (seriesQKernel q f).Finite :=
    hiff_f.ore_iff_finite_qKernel.mp (hiff_f.algebraic_iff_ore.mp hf)
  have hsub : seriesQKernel q (cartierOp q r f) ⊆ seriesQKernel q f := by
    rintro h ⟨k, s, hs, rfl⟩
    refine ⟨k + 1, q * s + r, ?_, ?_⟩
    · rw [pow_succ']
      nlinarith
    · ext n
      dsimp only [cartierOp]
      congr 1
      ring
  have hc_fin : (seriesQKernel q (cartierOp q r f)).Finite := hf_fin.subset hsub
  have hiff_c := christol_four_way_algebraic_iff (cartierOp q r f)
  exact hiff_c.algebraic_iff_ore.mpr (hiff_c.ore_iff_finite_qKernel.mpr hc_fin)

/-! ### Arbitrary-field ring closure of algebraic series -/

section RingClosure

variable {F : Type u} [Field F]

private theorem isAlgebraicSeries_of_mem_finset_span_pows {N : ℕ}
    (t : Finset (FractionRing (FormalSeries F))) (ht : t.card ≤ N) (h : FormalSeries F)
    (hh : ∀ n : ℕ, algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) (h ^ n) ∈
      Submodule.span (FractionRing (Polynomial F)) (t : Set (FractionRing (FormalSeries F)))) :
    IsAlgebraicSeries h := by
  obtain ⟨c, ⟨i0, hci0⟩, hsum_poly⟩ := exists_poly_rel_of_mem_finset_span t ht
    (fun i : Fin (N + 1) => h ^ i.val) (fun i => hh i.val)
  let P : Polynomial (Polynomial F) := ∑ i : Fin (N + 1), Polynomial.monomial i.val (c i)
  have hP_ne : P ≠ 0 := fun h0 => hci0 <| by
    have hcoeff := congrArg (fun q => q.coeff i0.val) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single i0] at hcoeff
    · simpa only [Polynomial.coeff_monomial_apply, ↓reduceIte] using hcoeff
    · intro i _ hne
      have hne_val : i.val ≠ i0.val := fun heq => hne (Fin.ext heq)
      rw [Polynomial.coeff_monomial_apply, ite_eq_right hne_val.symm]
    · intro hmem'
      exact False.elim (hmem' (Finset.mem_univ i0))
  refine ⟨P, hP_ne, ?_⟩
  dsimp only [evalSeriesPoly, P]
  rw [Polynomial.eval₂_finsetSum]
  calc ∑ i : Fin (N + 1), Polynomial.eval₂ polyToSeries h (Polynomial.monomial i.val (c i))
      = ∑ i : Fin (N + 1), polyToSeries (c i) * h ^ i.val :=
        Finset.sum_congr rfl fun _ _ => Polynomial.eval₂_monomial polyToSeries h
    _ = 0 := hsum_poly

private theorem exists_prod_span_of_algebraic {f g : FormalSeries F}
    (hf : IsAlgebraicSeries f) (hg : IsAlgebraicSeries g) :
    ∃ (N : ℕ) (t : Finset (FractionRing (FormalSeries F))),
      t.card ≤ N ∧
      ∀ m n : ℕ,
        algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) f ^ m *
            algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) g ^ n ∈
          Submodule.span (FractionRing (Polynomial F))
            (t : Set (FractionRing (FormalSeries F))) := by
  classical
  let K := FractionRing (Polynomial F)
  let L := FractionRing (FormalSeries F)
  obtain ⟨Mf, hMf_monic, hdf_pos, hMf_aeval⟩ := exists_monic_aeval_zero_of_isAlgebraicSeries hf
  obtain ⟨Mg, hMg_monic, hdg_pos, hMg_aeval⟩ := exists_monic_aeval_zero_of_isAlgebraicSeries hg
  let x : L := algebraMap (FormalSeries F) L f
  let y : L := algebraMap (FormalSeries F) L g
  let gen : Fin Mf.natDegree × Fin Mg.natDegree → L := fun p => x ^ p.fst.val * y ^ p.snd.val
  let t : Finset L := Finset.univ.image gen
  let W : Submodule K L := Submodule.span K (t : Set L)
  have ht_card : t.card ≤ Mf.natDegree * Mg.natDegree :=
    le_trans Finset.card_image_le
      (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  refine ⟨Mf.natDegree * Mg.natDegree, t, ht_card, fun m n => ?_⟩
  have hx_mem := pow_mem_span_of_monic_aeval hMf_monic hdf_pos hMf_aeval m
  have hy_mem := pow_mem_span_of_monic_aeval hMg_monic hdg_pos hMg_aeval n
  refine Submodule.span_induction
    (p := fun u _ => ∀ v ∈ Submodule.span K (Set.range fun j : Fin Mg.natDegree => y ^ j.val),
      u * v ∈ W)
    ?_ ?_ ?_ ?_ hx_mem (y ^ n) hy_mem
  · rintro _ ⟨a, rfl⟩ v hv
    refine Submodule.span_induction (p := fun v _ => x ^ a.val * v ∈ W) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem gen (Finset.mem_univ (a, b))))
    · rw [mul_zero]
      exact W.zero_mem
    · intro u1 u2 _ _ h1 h2
      rw [mul_add]
      exact W.add_mem h1 h2
    · intro c u _ hu
      rw [mul_smul_comm]
      exact W.smul_mem c hu
  · intro v _
    rw [zero_mul]
    exact W.zero_mem
  · intro u1 u2 _ _ h1 h2 v hv
    rw [add_mul]
    exact W.add_mem (h1 v hv) (h2 v hv)
  · intro c u _ hu v hv
    rw [smul_mul_assoc]
    exact W.smul_mem c (hu v hv)

/-- Bundled ring closure of algebraic formal power series over a field `F`. -/
structure AlgebraicSeriesRingClosure (F : Type u) [Field F] : Prop where
  /-- Every polynomial embedded into `FormalSeries F` is algebraic. -/
  poly : ∀ p : Polynomial F, IsAlgebraicSeries (polyToSeries p)
  /-- Sum of two algebraic series is algebraic. -/
  add : ∀ {f g : FormalSeries F}, IsAlgebraicSeries f → IsAlgebraicSeries g →
    IsAlgebraicSeries (f + g)
  /-- Negation of an algebraic series is algebraic. -/
  neg : ∀ {f : FormalSeries F}, IsAlgebraicSeries f → IsAlgebraicSeries (-f)
  /-- Cauchy product of two algebraic series is algebraic. -/
  mul : ∀ {f g : FormalSeries F}, IsAlgebraicSeries f → IsAlgebraicSeries g →
    IsAlgebraicSeries (f * g)

/-- Ring closure of algebraic power series over any field `F` (`0`, `1`, `+`, `-`, `*`, and all
polynomials `polyToSeries p`). -/
theorem isAlgebraicSeries_ring_closure : AlgebraicSeriesRingClosure F where
  poly p := by
    let P : Polynomial (Polynomial F) := Polynomial.X - Polynomial.C p
    have hP_ne : P ≠ 0 := fun h0 => by
      have h1 := congrArg (fun q => q.coeff 1) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
        sub_zero, Polynomial.coeff_zero] at h1
      exact one_ne_zero h1
    refine ⟨P, hP_ne, ?_⟩
    dsimp only [evalSeriesPoly, P]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]
  add {f g} hf hg := by
    obtain ⟨N, t, ht_card, hxy_mem⟩ := exists_prod_span_of_algebraic hf hg
    refine isAlgebraicSeries_of_mem_finset_span_pows t ht_card (f + g) fun n => ?_
    rw [map_pow, map_add, add_pow]
    refine Submodule.sum_mem _ fun m _ => ?_
    have hsmul :
        algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) f ^ m *
            algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) g ^ (n - m) *
            (n.choose m : FractionRing (FormalSeries F)) =
          (n.choose m : FractionRing (Polynomial F)) •
            (algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) f ^ m *
              algebraMap (FormalSeries F) (FractionRing (FormalSeries F)) g ^ (n - m)) := by
      rw [Algebra.smul_def, map_natCast, mul_comm]
    rw [hsmul]
    exact Submodule.smul_mem _ (n.choose m : FractionRing (Polynomial F)) (hxy_mem m (n - m))
  neg {f} hf := by
    classical
    obtain ⟨Mf, hMf_monic, hdf_pos, hMf_aeval⟩ := exists_monic_aeval_zero_of_isAlgebraicSeries hf
    let K := FractionRing (Polynomial F)
    let L := FractionRing (FormalSeries F)
    let x : L := algebraMap (FormalSeries F) L f
    let t : Finset L := Finset.univ.image fun j : Fin Mf.natDegree => x ^ j.val
    have ht_card : t.card ≤ Mf.natDegree :=
      le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin])
    refine isAlgebraicSeries_of_mem_finset_span_pows t ht_card (-f) fun n => ?_
    rw [map_pow, map_neg, neg_eq_neg_one_mul, mul_pow]
    have hsmul : (-1 : L) ^ n * x ^ n = ((-1 : K) ^ n) • x ^ n := by
      rw [Algebra.smul_def, map_pow, map_neg, map_one]
    rw [hsmul]
    have hx_mem := pow_mem_span_of_monic_aeval hMf_monic hdf_pos hMf_aeval n
    have hsub : Set.range (fun j : Fin Mf.natDegree => x ^ j.val) ⊆ (t : Set L) := by
      rintro _ ⟨j, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact Submodule.smul_mem _ ((-1 : K) ^ n) (Submodule.span_mono hsub hx_mem)
  mul {f g} hf hg := by
    obtain ⟨N, t, ht_card, hxy_mem⟩ := exists_prod_span_of_algebraic hf hg
    refine isAlgebraicSeries_of_mem_finset_span_pows t ht_card (f * g) fun n => ?_
    rw [map_pow, map_mul, mul_pow]
    exact hxy_mem n n

end RingClosure

/-! ### Rational series and eventual periodicity -/

/-- `f ∈ R[[X]]` over an integral domain `R` is rational over `R[X]` if `B(X) * f(X) = A(X)` for
some `A, B ∈ R[X]`, `B ≠ 0`. -/
-- Integral-domain restriction prevents collapse on rings with zero divisors.
@[expose, nolint unusedArguments] def IsRationalSeries {R : Type u} [CommRing R] [IsDomain R]
    (f : FormalSeries R) : Prop :=
  ∃ A B : Polynomial R, B ≠ 0 ∧ polyToSeries B * f = polyToSeries A

/-- Eventual periodicity of a sequence `a : ℕ → α` (`∀ n ≥ N, a (n + p) = a n` with `p ≥ 1`). -/
@[expose] def IsEventuallyPeriodicSeq {α : Type u} (a : ℕ → α) : Prop :=
  ∃ N p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, N ≤ n → a (n + p) = a n

/-- Every rational formal power series over any integral domain `R` is algebraic over `R[X]`. -/
theorem isAlgebraicSeries_of_isRationalSeries {R : Type u} [CommRing R] [IsDomain R]
    {f : FormalSeries R} (hf : IsRationalSeries f) : IsAlgebraicSeries f := by
  rcases hf with ⟨A, B, hB_ne, hBA⟩
  let P : Polynomial (Polynomial R) := Polynomial.C B * Polynomial.X - Polynomial.C A
  have hP_ne : P ≠ 0 := fun h0 => by
    have h1 := congrArg (fun q => q.coeff 1) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ,
      sub_zero, Polynomial.coeff_zero] at h1
    exact hB_ne h1
  refine ⟨P, hP_ne, ?_⟩
  dsimp only [evalSeriesPoly, P]
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_C, hBA, sub_self]

private theorem exists_poly_shift_X_pow {R : Type u} [CommRing R] (P : Polynomial R) (t : ℕ)
    (hlow : ∀ n < t, P.coeff n = 0) :
    ∃ P0 : Polynomial R,
      (∀ i : ℕ, P0.coeff i = P.coeff (i + t)) ∧ Polynomial.X ^ t * P0 = P := by
  let P0 : Polynomial R :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (P.coeff (i + t))
  have hP0_coeff : ∀ i : ℕ, P0.coeff i = P.coeff (i + t) := fun i => by
    dsimp only [P0]
    rw [coeff_sum_range_monomial]
    by_cases hi : i < P.natDegree + 1
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  refine ⟨P0, hP0_coeff, ?_⟩
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hn : t ≤ n
  · simp only [hn, ↓reduceIte, hP0_coeff, Nat.sub_add_cancel hn]
  · simp only [hn, ↓reduceIte]
    exact (hlow n (by omega)).symm

/-- Over every finite field `F`, a formal power series is rational over `F[X]` iff its coefficient
sequence is eventually periodic. -/
theorem isRationalSeries_iff_eventuallyPeriodic {F : Type u} [Field F] [Finite F]
    (f : FormalSeries F) :
    IsRationalSeries f ↔ IsEventuallyPeriodicSeq f.coeff := by
  constructor
  -- Forward: cancel common `X ^ t`, extract a linear recurrence, and apply pigeonhole to windows.
  · rintro ⟨A, B, hB_ne, hBA⟩
    classical
    have hB_ex : ∃ n : ℕ, B.coeff n ≠ 0 := ⟨B.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hB_ne⟩
    let t := Nat.find hB_ex
    have ht_spec : B.coeff t ≠ 0 := Nat.find_spec hB_ex
    have ht_min : ∀ n < t, B.coeff n = 0 := fun n hn =>
      of_not_not fun hne => Nat.find_min hB_ex hn hne
    obtain ⟨B0, hB0_coeff, hB_fac⟩ := exists_poly_shift_X_pow B t ht_min
    have hA_low : ∀ n < t, A.coeff n = 0 := fun n hn => by
      have h1 := congrArg (fun s => s.coeff n) hBA
      rw [← hB_fac, map_mul, map_pow, (polyToSeries_spec (R := F)).map_X, mul_assoc,
        coeff_seriesX_pow_mul, (polyToSeries_spec (R := F)).coeff] at h1
      have hnot : ¬ t ≤ n := by omega
      simp only [hnot, ↓reduceIte] at h1
      exact h1.symm
    obtain ⟨A0, _, hA_fac⟩ := exists_poly_shift_X_pow A t hA_low
    have hXt_ne : (seriesX (R := F)) ^ t ≠ 0 := fun h0 => by
      have h1 := congrArg (fun s => s.coeff t) h0
      rw [coeff_seriesX_pow, formalSeries_coeff_zero] at h1
      simp only [↓reduceIte] at h1
      exact one_ne_zero h1
    have hB0A0 : polyToSeries B0 * f = polyToSeries A0 := by
      apply mul_left_cancel₀ hXt_ne
      rw [← mul_assoc, ← (polyToSeries_spec (R := F)).map_X, ← map_pow, ← map_mul,
        ← map_mul, hB_fac, hA_fac]
      exact hBA
    have hB0_zero : B0.coeff 0 ≠ 0 := by
      rw [hB0_coeff, zero_add]
      exact ht_spec
    let d := B0.natDegree
    let M := max (A0.natDegree + 1) d
    -- Extract the order-`d` homogeneous linear recurrence for `n ≥ M`.
    have hrec : ∀ n : ℕ, M ≤ n →
        f.coeff n =
          -(B0.coeff 0)⁻¹ *
            ∑ j : Fin d, B0.coeff (j.val + 1) * f.coeff (n - (j.val + 1)) := by
      intro n hn
      have hnA : A0.natDegree < n := by omega
      have hnd : d ≤ n := by omega
      have h0 : (polyToSeries B0 * f).coeff n = 0 := by
        rw [hB0A0, (polyToSeries_spec (R := F)).coeff]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hnA
      rw [formalSeries_coeff_mul] at h0
      simp only [(polyToSeries_spec (R := F)).coeff] at h0
      have htrunc :
          ∑ i ∈ Finset.range (n + 1), B0.coeff i * f.coeff (n - i) =
            ∑ i ∈ Finset.range (d + 1), B0.coeff i * f.coeff (n - i) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
        have hgt : d < i := by
          have := Finset.mem_range.not.mp hi
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [htrunc, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at h0
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ] at h0
      have hlin : B0.coeff 0 * f.coeff n =
          -∑ j : Fin d, B0.coeff (j.val + 1) * f.coeff (n - (j.val + 1)) :=
        eq_neg_of_add_eq_zero_left h0
      calc f.coeff n = (B0.coeff 0)⁻¹ * (B0.coeff 0 * f.coeff n) := by
            rw [← mul_assoc, inv_mul_cancel₀ hB0_zero, one_mul]
        _ = -(B0.coeff 0)⁻¹ * ∑ j : Fin d, B0.coeff (j.val + 1) * f.coeff (n - (j.val + 1)) := by
            rw [hlin, mul_neg, neg_mul]
    -- Split `d = 0` (eventually zero) vs `d > 0` (pigeonhole on length-`d` sliding windows).
    by_cases hd0 : d = 0
    · refine ⟨M, 1, le_refl 1, fun n hn => ?_⟩
      have hsum0 : ∀ m : ℕ, ∑ j : Fin d, B0.coeff (j.val + 1) * f.coeff (m - (j.val + 1)) = 0 :=
        fun m => Finset.sum_eq_zero fun j _ => by
          have := j.isLt
          omega
      rw [hrec (n + 1) (by omega), hrec n hn, hsum0 (n + 1), hsum0 n]
    · have hd_pos : 0 < d := by omega
      let win : ℕ → (Fin d → F) := fun k j => f.coeff (M + k + j.val)
      have hwin_step : ∀ k1 k2 : ℕ, win k1 = win k2 → win (k1 + 1) = win (k2 + 1) := by
        intro k1 k2 heq
        funext j
        dsimp only [win]
        by_cases hj : j.val + 1 < d
        · have h1 := congrFun heq ⟨j.val + 1, hj⟩
          dsimp only [win] at h1
          have ha1 : M + (k1 + 1) + j.val = M + k1 + (j.val + 1) := by omega
          have ha2 : M + (k2 + 1) + j.val = M + k2 + (j.val + 1) := by omega
          rw [ha1, ha2, h1]
        · have hj_eq : j.val + 1 = d := by
            have := j.isLt
            omega
          have ha1 : M + (k1 + 1) + j.val = M + k1 + d := by omega
          have ha2 : M + (k2 + 1) + j.val = M + k2 + d := by omega
          rw [ha1, ha2, hrec (M + k1 + d) (by omega), hrec (M + k2 + d) (by omega)]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hi_lt : d - (i.val + 1) < d := by omega
          have h1 := congrFun heq ⟨d - (i.val + 1), hi_lt⟩
          dsimp only [win] at h1
          have hs1 : M + k1 + d - (i.val + 1) = M + k1 + (d - (i.val + 1)) := by omega
          have hs2 : M + k2 + d - (i.val + 1) = M + k2 + (d - (i.val + 1)) := by omega
          rw [hs1, hs2, h1]
      obtain ⟨k1, k2, hne, hweq⟩ := Finite.exists_ne_map_eq_of_infinite win
      have hpair : ∃ a b : ℕ, a < b ∧ win a = win b := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨k1, k2, hlt, hweq⟩
        · exact ⟨k2, k1, hgt, hweq.symm⟩
      rcases hpair with ⟨a, b, hab, hwa⟩
      let p := b - a
      have hp : 1 ≤ p := by omega
      have hwin_per : ∀ r : ℕ, win (a + r + p) = win (a + r) := by
        intro r
        induction r with
        | zero =>
          have hab' : a + 0 + p = b := by omega
          rw [hab', add_zero, hwa]
        | succ r ih =>
          have h1 : a + (r + 1) + p = (a + r + p) + 1 := by omega
          have h2 : a + (r + 1) = (a + r) + 1 := by omega
          rw [h1, h2]
          exact hwin_step _ _ ih
      refine ⟨M + a, p, hp, fun n hn => ?_⟩
      have h0 := congrFun (hwin_per (n - (M + a))) ⟨0, hd_pos⟩
      dsimp only [win] at h0
      have hl : M + (a + (n - (M + a)) + p) + 0 = n + p := by omega
      have hr : M + (a + (n - (M + a))) + 0 = n := by omega
      rw [hl, hr] at h0
      exact h0
  -- Converse: multiply an eventually `p`-periodic series by `1 - X ^ p` to obtain a polynomial.
  · rintro ⟨N, p, hp, hper⟩
    let B : Polynomial F := 1 - Polynomial.X ^ p
    have hB_ne : B ≠ 0 := fun h0 => by
      have h1 := congrArg (fun q => q.coeff p) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_one,
        Polynomial.coeff_X_pow] at h1
      have hp0 : p ≠ 0 := by omega
      simp only [hp0, ↓reduceIte, zero_sub] at h1
      exact one_ne_zero (neg_eq_zero.mp h1)
    let A : Polynomial F :=
      ∑ i ∈ Finset.range (N + p), Polynomial.monomial i ((polyToSeries B * f).coeff i)
    refine ⟨A, B, hB_ne, ?_⟩
    ext n
    rw [(polyToSeries_spec (R := F)).coeff]
    dsimp only [A]
    rw [coeff_sum_range_monomial]
    by_cases hn : n < N + p
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte]
      dsimp only [B]
      rw [map_sub, map_one, map_pow, (polyToSeries_spec (R := F)).map_X, sub_mul, one_mul,
        formalSeries_coeff_sub, coeff_seriesX_pow_mul]
      have hpn : p ≤ n := by omega
      simp only [hpn, ↓reduceIte]
      have hper' := hper (n - p) (by omega)
      rw [Nat.sub_add_cancel hpn] at hper'
      rw [hper', sub_self]

end Cslib.RingTheory.ChristolAutomaticSeries
