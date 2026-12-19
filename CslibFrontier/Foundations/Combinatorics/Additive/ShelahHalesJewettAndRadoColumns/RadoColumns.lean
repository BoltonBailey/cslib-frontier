/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns.AdditiveRamsey
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases

/-!
# Rado's Columns-Condition Characterization of Partition-Regular Linear Systems

Self-contained, purely finitary, zero-`Real` / zero-`Complex` formalization of Rado's complete
columns-condition characterization (`iff`) of partition-regular homogeneous linear systems over the
positive integers [Rado1933]:

* Necessity (`exists_prime_radoColoring_no_mono_solution`): any integer matrix failing the rational
  columns condition admits a single prime `p` whose computable last-nonzero-digit `(p - 1)`-coloring
  `lastNonzeroBaseDigit p` has zero monochromatic positive-integer solutions.
* Sufficiency (`rado_partitionRegular_iff_columns`): any integer matrix satisfying Rado's columns
  condition is partition regular over the positive integers via Deuber's `(m, p, c)`-sets theorem
  (`deuber_mpc_monochromatic`) [Deuber1973].
* Single-equation specialization (`rado_singleEquation_iff`): `∑_j a_j x_j = 0` is partition
  regular iff `a = 0` or some subset containing a nonzero coefficient sums to `0`.

## Main definitions

* `Cslib.Combinatorics.RamseyAdditive.IsNatPosPartitionRegular`,
  `Cslib.Combinatorics.RamseyAdditive.SatisfiesRadoColumns`,
  `Cslib.Combinatorics.RamseyAdditive.lastNonzeroBaseDigit`: finite positive-integer partition
  regularity, Rado's rational columns condition, and the computable prime-adic Rado coloring.

## Main results

* `Cslib.Combinatorics.RamseyAdditive.exists_prime_radoColoring_no_mono_solution`,
  `Cslib.Combinatorics.RamseyAdditive.rado_partitionRegular_iff_columns`,
  `Cslib.Combinatorics.RamseyAdditive.rado_singleEquation_iff`: single-prime Rado obstruction and
  complete matrix and single-equation `iff` theorems.

## References

* [W. Deuber, *Partitionen und lineare Gleichungssysteme*][Deuber1973]
* [R. Rado, *Studien zur Kombinatorik*][Rado1933]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.RamseyAdditive

open Finset
open scoped BigOperators

/-- Finite positive-integer partition regularity of a homogeneous linear system `A x = 0`
(`A : Matrix (Fin s) (Fin t) ℤ`, [Rado1933]): for every `r ≥ 1` there exists `N ≥ 1` such that
every `r`-coloring of `{1, …, N}` contains a monochromatic solution `x ∈ {1, …, N}^t` of
`A x = 0`. -/
@[expose] def IsNatPosPartitionRegular {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℤ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, 1 ≤ N ∧ ∀ col : Fin N → Fin r,
    ∃ (x : Fin t → ℕ) (hx : ∀ j : Fin t, 1 ≤ x j ∧ x j ≤ N),
      A.mulVec (fun j => (x j : ℤ)) = 0 ∧
      ∀ j₁ j₂ : Fin t,
        col ⟨x j₁ - 1, Nat.sub_one_lt_of_le (hx j₁).left (hx j₁).right⟩ =
          col ⟨x j₂ - 1, Nat.sub_one_lt_of_le (hx j₂).left (hx j₂).right⟩

/-- Rado's columns condition ([Rado1933]): `Fin t` admits an ordered partition into nonempty blocks
`P_0, …, P_{q-1}` with `∑_{j ∈ P_0} A_j = 0` and, for every `u ≥ 1`, `∑_{j ∈ P_u} A_j` lying in
the `ℚ`-linear span of `{A_j | j ∈ ⋃_{v < u} P_v}`. -/
@[expose] def SatisfiesRadoColumns {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℤ) : Prop :=
  ∃ (q : ℕ) (P : Fin q → Finset (Fin t)),
    (∀ u : Fin q, (P u).Nonempty) ∧
    Pairwise (fun u v => Disjoint (P u) (P v)) ∧
    univ.biUnion P = univ ∧
    (∀ (u : Fin q), u.val = 0 → ∀ i : Fin s, ∑ j ∈ P u, A i j = 0) ∧
    (∀ (u : Fin q), 1 ≤ u.val →
      (fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∈
        Submodule.span ℚ
          { w : Fin s → ℚ |
            ∃ j ∈ (univ.filter (fun v : Fin q => v < u)).biUnion P,
              w = fun i : Fin s => (A i j : ℚ) })

/-- Computable last nonzero base-`p` digit `(n / p^{v_p(n)}) mod p` of a positive integer `n`. -/
@[expose] def lastNonzeroBaseDigit (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p ∧ p ∣ (n + 1) then
      lastNonzeroBaseDigit p ((n + 1) / p)
    else
      (n + 1) % p
termination_by n => n
decreasing_by exact Nat.div_lt_self (Nat.succ_pos n) h.left

/-- Rational span of the columns of `A` indexed by `S`. -/
private def colSpan {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℤ) (S : Finset (Fin t)) :
    Submodule ℚ (Fin s → ℚ) :=
  Submodule.span ℚ { w : Fin s → ℚ | ∃ j ∈ S, w = fun i : Fin s => (A i j : ℚ) }

private theorem prime_strip {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ e m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧ n = p ^ e * m ∧ lastNonzeroBaseDigit p n = m % p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ n' =>
      by_cases hdvd : p ∣ n' + 1
      · obtain ⟨e, m, hm_pos, hm_ndvd, hdiv_eq, hdig⟩ := ih ((n' + 1) / p)
          (Nat.div_lt_self (Nat.succ_pos n') hp.two_le)
          (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n') hdvd) hp.pos)
        refine ⟨e + 1, m, hm_pos, hm_ndvd, ?_, ?_⟩
        · have hmul := Nat.mul_div_cancel' hdvd
          rw [hdiv_eq] at hmul
          rw [← hmul, pow_succ']
          ring
        · rw [lastNonzeroBaseDigit, dite_eq_left ⟨hp.two_le, hdvd⟩]
          exact hdig
      · refine ⟨0, n' + 1, Nat.succ_pos n', hdvd, by simp, ?_⟩
        rw [lastNonzeroBaseDigit, dite_eq_right fun h => hdvd h.2]

private theorem lastNonzeroBaseDigit_bounds {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    1 ≤ lastNonzeroBaseDigit p n ∧ lastNonzeroBaseDigit p n < p := by
  obtain ⟨_, m, _, hm_ndvd, _, hdig⟩ := prime_strip hp n hn
  have hlt : m % p < p := Nat.mod_lt m hp.pos
  have hne : m % p ≠ 0 := fun h => hm_ndvd (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem rat_clear_den_cast {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((((D / q.den : ℕ) : ℤ) * q.num : ℤ) : ℚ) = (D : ℚ) * q := by
  have hmul : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num q, ← hmul]
  ring

private theorem exists_int_orth_of_not_mem_span {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℤ)
    (S : Finset (Fin t)) (v : Fin s → ℚ) (hv : v ∉ colSpan A S) :
    ∃ α : Fin s → ℤ,
      (∀ j ∈ S, ∑ i : Fin s, α i * A i j = 0) ∧
      (∑ i : Fin s, (α i : ℚ) * v i) ≠ 0 := by
  classical
  set W := colSpan A S
  let b := Module.Basis.ofVectorSpace ℚ ((Fin s → ℚ) ⧸ W)
  have hex : ∃ idx, (b.coord idx) (W.mkQ v) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hrepr0 : b.repr (W.mkQ v) = 0 := by
      ext idx
      exact hall idx
    exact hv ((Submodule.Quotient.mk_eq_zero W).mp
      (b.repr.injective (hrepr0.trans (map_zero b.repr).symm)))
  rcases hex with ⟨idx, hidx⟩
  let f : (Fin s → ℚ) →ₗ[ℚ] ℚ := (b.coord idx).comp W.mkQ
  let φ : Fin s → ℚ := fun i => f (Pi.single i 1)
  have hf_eq : ∀ w : Fin s → ℚ, (∑ i : Fin s, φ i * w i) = f w := fun w => by
    have hdecomp : w = ∑ i : Fin s, w i • Pi.single i (1 : ℚ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let D : ℕ := ∏ i : Fin s, (φ i).den
  have hD_pos : 1 ≤ D := Finset.one_le_prod fun i _ => (φ i).den_pos
  let α : Fin s → ℤ := fun i => ((D / (φ i).den : ℕ) : ℤ) * (φ i).num
  have hα_dot : ∀ w : Fin s → ℚ, (∑ i : Fin s, (α i : ℚ) * w i) = (D : ℚ) * f w := fun w => by
    calc (∑ i : Fin s, (α i : ℚ) * w i)
        = ∑ i : Fin s, (D : ℚ) * (φ i * w i) := Finset.sum_congr rfl fun i _ => by
            rw [rat_clear_den_cast (Finset.dvd_prod_of_mem (fun k => (φ k).den) (mem_univ i)),
              mul_assoc]
      _ = (D : ℚ) * f w := by rw [← Finset.mul_sum, hf_eq]
  refine ⟨α, fun j hj => ?_, ?_⟩
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hα_dot]
    have hmem : (fun i : Fin s => (A i j : ℚ)) ∈ W := Submodule.subset_span ⟨j, hj, rfl⟩
    simp [f, (Submodule.Quotient.mk_eq_zero W).mpr hmem]
  · rw [hα_dot]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hidx

private abbrev OrdPart (t : ℕ) : Type :=
  Σ q : Fin (t + 1),
    { P : Fin q.val → Finset (Fin t) //
      (∀ u : Fin q.val, (P u).Nonempty) ∧
      Pairwise (fun u v => Disjoint (P u) (P v)) ∧
      univ.biUnion P = univ }

private theorem rado_ordPart_witness {s t : ℕ} {A : Matrix (Fin s) (Fin t) ℤ}
    (hnot : ¬ SatisfiesRadoColumns A) (π : OrdPart t) :
    ∃ (u : Fin π.1.val) (α : Fin s → ℤ),
      (∀ v : Fin π.1.val, v < u → ∀ j ∈ π.2.val v, ∑ i : Fin s, α i * A i j = 0) ∧
      (∑ j ∈ π.2.val u, ∑ i : Fin s, α i * A i j) ≠ 0 := by
  rcases π with ⟨q, ⟨P, hPne, hPdisj, hPcov⟩⟩
  by_cases h0 : ∀ (u : Fin q.val), u.val = 0 → ∀ i : Fin s, ∑ j ∈ P u, A i j = 0
  · have h1 : ∃ u : Fin q.val, 1 ≤ u.val ∧
        (fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∉
          colSpan A ((univ.filter (fun v : Fin q.val => v < u)).biUnion P) := by
      by_contra hall
      push Not at hall
      exact hnot ⟨q.val, P, hPne, hPdisj, hPcov, h0, hall⟩
    rcases h1 with ⟨u, _, hu_not⟩
    obtain ⟨α, hα_orth, hα_ne⟩ := exists_int_orth_of_not_mem_span A _ _ hu_not
    refine ⟨u, α, fun v hv j hj =>
      hα_orth j (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩, hj⟩), fun hzero => hα_ne ?_⟩
    have hcast : ((∑ j ∈ P u, ∑ i : Fin s, α i * A i j : ℤ) : ℚ) = 0 := by
      rw [hzero, Int.cast_zero]
    rw [← hcast]
    push_cast
    sum_ring
  · push Not at h0
    rcases h0 with ⟨u, hu0, i₀, hi₀⟩
    refine ⟨u, Pi.single (M := fun _ => ℤ) i₀ (1 : ℤ),
      fun v hv _ _ => absurd (show v.val < u.val from hv) (by omega), ?_⟩
    simpa [Pi.single_apply] using hi₀

private theorem rado_ordPart_of_exponents {t : ℕ} (e : Fin t → ℕ) :
    ∃ (π : OrdPart t) (val : Fin π.1.val → ℕ),
      StrictMono val ∧ ∀ u : Fin π.1.val, ∀ j : Fin t, j ∈ π.2.val u ↔ e j = val u := by
  classical
  let E : Finset ℕ := univ.image e
  let eIso : Fin E.card ≃o E := E.orderIsoOfFin rfl
  have hcard_le : E.card ≤ t := (Finset.card_image_le).trans (by simp)
  let q : Fin (t + 1) := ⟨E.card, Nat.lt_succ_of_le hcard_le⟩
  let val : Fin q.val → ℕ := fun u => (eIso u).val
  let P : Fin q.val → Finset (Fin t) := fun u => univ.filter fun j : Fin t => e j = val u
  have hPne : ∀ u : Fin q.val, (P u).Nonempty := fun u => by
    rcases mem_image.mp (eIso u).property with ⟨j, _, hj⟩
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  have hPdisj : Pairwise fun u v => Disjoint (P u) (P v) := fun u v hne =>
    Finset.disjoint_left.mpr fun j hj1 hj2 =>
      hne (eIso.injective (Subtype.ext ((mem_filter.mp hj1).2.symm.trans (mem_filter.mp hj2).2)))
  have hPcov : univ.biUnion P = univ := by
    ext j
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    exact ⟨eIso.symm ⟨e j, mem_image_of_mem e (mem_univ j)⟩, by simp [P, val]⟩
  exact ⟨⟨q, ⟨P, hPne, hPdisj, hPcov⟩⟩, val, fun _ _ h => eIso.strictMono h, fun _ _ => by simp [P]⟩

private theorem rado_prime_divides_block_sum {s t p d : ℕ} (hp : p ≠ 0)
    {A : Matrix (Fin s) (Fin t) ℤ} {x e m : Fin t → ℕ}
    (hx_eq : ∀ j, x j = p ^ e j * m j) (hm_mod : ∀ j, m j % p = d)
    (hAx : A.mulVec (fun j => (x j : ℤ)) = 0)
    (π : OrdPart t) (val : Fin π.1.val → ℕ) (hval_mono : StrictMono val)
    (hP_iff : ∀ u : Fin π.1.val, ∀ j : Fin t, j ∈ π.2.val u ↔ e j = val u)
    (u₀ : Fin π.1.val) (α : Fin s → ℤ)
    (hα_kill : ∀ v : Fin π.1.val, v < u₀ → ∀ j ∈ π.2.val v, ∑ i : Fin s, α i * A i j = 0) :
    p ∣ d * (∑ j ∈ π.2.val u₀, ∑ i : Fin s, α i * A i j).natAbs := by
  let P := π.2.val
  let coeff (j : Fin t) : ℤ := ∑ i : Fin s, α i * A i j
  have hpart_sum : (∑ u : Fin π.1.val, ∑ j ∈ P u, coeff j * (x j : ℤ)) = 0 := by
    rw [← Finset.sum_biUnion (fun u _ v _ hne => π.2.property.2.1 hne), π.2.property.2.2]
    have h0 : (∑ i : Fin s, α i * (A.mulVec fun j => (x j : ℤ)) i) = 0 := by simp [hAx]
    rw [← h0]
    sum_ring [Matrix.mulVec, dotProduct, coeff]
  have hdvd_hi : ((p : ℤ) ^ (val u₀ + 1)) ∣
      ∑ u ∈ univ.filter (fun u : Fin π.1.val => u₀ < u), ∑ j ∈ P u, coeff j * (x j : ℤ) :=
    Finset.dvd_sum fun u hu => Finset.dvd_sum fun j hj => by
      have hpow : p ^ (val u₀ + 1) ∣ x j := hx_eq j ▸ dvd_mul_of_dvd_left
        (Nat.pow_dvd_pow p ((hP_iff u j).1 hj ▸ hval_mono (mem_filter.mp hu).2)) _
      exact dvd_mul_of_dvd_right (by exact_mod_cast hpow) (coeff j)
  have hdvd_u0 : ((p : ℤ) ^ (val u₀ + 1)) ∣ ∑ j ∈ P u₀, coeff j * (x j : ℤ) := by
    have hsplit : (∑ j ∈ P u₀, coeff j * (x j : ℤ)) +
        ∑ u ∈ univ.filter (fun u : Fin π.1.val => u₀ < u), ∑ j ∈ P u, coeff j * (x j : ℤ) = 0 := by
      rw [← hpart_sum, ← Finset.add_sum_erase univ _ (mem_univ u₀)]
      congr 1
      rw [← Finset.sum_subset fun u hu => mem_erase.mpr ⟨ne_of_gt (mem_filter.mp hu).2, mem_univ u⟩]
      intro u hu hnot_gt
      have hlt : u < u₀ := lt_of_le_of_ne
        (not_lt.mp fun h => hnot_gt (mem_filter.mpr ⟨mem_univ u, h⟩)) (mem_erase.mp hu).1
      exact Finset.sum_eq_zero fun j hj => by
        rw [show coeff j = 0 from hα_kill u hlt j hj, zero_mul]
    rw [show (∑ j ∈ P u₀, coeff j * (x j : ℤ)) =
        -(∑ u ∈ univ.filter (fun u : Fin π.1.val => u₀ < u), ∑ j ∈ P u, coeff j * (x j : ℤ)) by
      omega]
    exact dvd_neg.mpr hdvd_hi
  have hfactor : (∑ j ∈ P u₀, coeff j * (x j : ℤ)) =
      (p : ℤ) ^ val u₀ * ∑ j ∈ P u₀, coeff j * (m j : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [hx_eq j, (hP_iff u₀ j).1 hj]
      push_cast
      ring
  rw [hfactor, pow_succ] at hdvd_u0
  have hp_dvd_m : (p : ℤ) ∣ ∑ j ∈ P u₀, coeff j * (m j : ℤ) :=
    (mul_dvd_mul_iff_left (pow_ne_zero (val u₀) (Nat.cast_ne_zero.mpr hp))).mp hdvd_u0
  have hp_dvd_diff : (p : ℤ) ∣
      (∑ j ∈ P u₀, coeff j * (m j : ℤ)) - (d : ℤ) * ∑ j ∈ P u₀, coeff j := by
    rw [show (∑ j ∈ P u₀, coeff j * (m j : ℤ)) - (d : ℤ) * ∑ j ∈ P u₀, coeff j =
        ∑ j ∈ P u₀, coeff j * ((m j : ℤ) - (d : ℤ)) by sum_ring]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right
      ⟨((m j / p : ℕ) : ℤ), by
        have hdiv := Nat.div_add_mod (m j) p
        rw [hm_mod j] at hdiv
        omega⟩ _
  have hp_dvd_dS : (p : ℤ) ∣ (d : ℤ) * ∑ j ∈ P u₀, coeff j := by
    simpa only [sub_sub_cancel] using dvd_sub hp_dvd_m hp_dvd_diff
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd.mp hp_dvd_dS

/-- Rado's prime-adic obstruction lemma ([Rado1933]): if `A` (`1 ≤ t`) fails
`SatisfiesRadoColumns A`, there exists a single prime `p` whose `(p - 1)`-coloring
`lastNonzeroBaseDigit p` admits zero monochromatic positive-integer solutions to `A x = 0`. -/
theorem exists_prime_radoColoring_no_mono_solution {s t : ℕ} (ht : 1 ≤ t)
    {A : Matrix (Fin s) (Fin t) ℤ} (hnot : ¬ SatisfiesRadoColumns A) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : Fin t → ℕ, (∀ j : Fin t, 1 ≤ x j) →
      A.mulVec (fun j => (x j : ℤ)) = 0 →
      ∃ j₁ j₂ : Fin t, lastNonzeroBaseDigit p (x j₁) ≠ lastNonzeroBaseDigit p (x j₂) := by
  classical
  choose uWit αWit hα_kill hα_ne using rado_ordPart_witness hnot
  let Sval (π : OrdPart t) : ℤ := ∑ j ∈ π.2.val (uWit π), ∑ i : Fin s, αWit π i * A i j
  let M : ℕ := univ.sup fun π : OrdPart t => (Sval π).natAbs
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (M + 1)
  refine ⟨p, hp, fun x hx_pos hAx => ?_⟩
  by_contra hall_eq
  push Not at hall_eq
  let j₀ : Fin t := ⟨0, ht⟩
  have hd_bounds := lastNonzeroBaseDigit_bounds hp (hx_pos j₀)
  choose e m _ _ hx_eq hdig using fun j => prime_strip hp (x j) (hx_pos j)
  obtain ⟨π, val, hval_mono, hP_iff⟩ := rado_ordPart_of_exponents e
  have hp_dvd := rado_prime_divides_block_sum hp.ne_zero hx_eq
    (fun j => (hdig j).symm.trans (hall_eq j j₀)) hAx π val hval_mono hP_iff
    (uWit π) (αWit π) (hα_kill π)
  rcases hp.dvd_mul.mp hp_dvd with hd_dvd | hS_dvd
  · have := Nat.le_of_dvd hd_bounds.1 hd_dvd
    omega
  · have hle_S : p ≤ (Sval π).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (hα_ne π)) hS_dvd
    have hS_le_M : (Sval π).natAbs ≤ M :=
      Finset.le_sup (f := fun π' : OrdPart t => (Sval π').natAbs) (mem_univ π)
    omega

private theorem rado_columns_of_partitionRegular {s t : ℕ} (ht : 1 ≤ t)
    {A : Matrix (Fin s) (Fin t) ℤ} (hPR : IsNatPosPartitionRegular A) :
    SatisfiesRadoColumns A := by
  by_contra hnot
  obtain ⟨p, hp, hkill⟩ := exists_prime_radoColoring_no_mono_solution ht hnot
  have hr : 1 ≤ p - 1 := by
    have := hp.two_le
    omega
  obtain ⟨N, _, hN⟩ := hPR (p - 1) hr
  let col : Fin N → Fin (p - 1) := fun k =>
    ⟨lastNonzeroBaseDigit p (k.val + 1) - 1, by
      have := lastNonzeroBaseDigit_bounds hp (by omega : 1 ≤ k.val + 1)
      omega⟩
  obtain ⟨x, hx, hAx, hmono⟩ := hN col
  obtain ⟨j₁, j₂, hne⟩ := hkill x (fun j => (hx j).1) hAx
  have heq := congrArg Fin.val (hmono j₁ j₂)
  dsimp only [col] at heq
  rw [Nat.sub_add_cancel (hx j₁).1, Nat.sub_add_cancel (hx j₂).1] at heq
  have hb1 := lastNonzeroBaseDigit_bounds hp (hx j₁).1
  have hb2 := lastNonzeroBaseDigit_bounds hp (hx j₂).1
  omega

private theorem rado_span_coeffs_of_columns {s t m : ℕ} {A : Matrix (Fin s) (Fin t) ℤ}
    {P : Fin (m + 1) → Finset (Fin t)} {blk : Fin t → Fin (m + 1)}
    (hblk_eq : ∀ {k : Fin t} {u : Fin (m + 1)}, k ∈ P u → blk k = u)
    (hPspan : ∀ u : Fin (m + 1), 1 ≤ u.val →
      (fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∈
        colSpan A ((univ.filter (fun v : Fin (m + 1) => v < u)).biUnion P))
    (u : Fin (m + 1)) :
    ∃ ρ : Fin t → ℚ,
      (∀ k : Fin t, u ≤ blk k → ρ k = 0) ∧
      (1 ≤ u.val → ∀ i : Fin s,
        (∑ j ∈ P u, (A i j : ℚ)) + ∑ k : Fin t, ρ k * (A i k : ℚ) = 0) := by
  classical
  by_cases hu : 1 ≤ u.val
  · set S : Finset (Fin t) := (univ.filter (fun v : Fin (m + 1) => v < u)).biUnion P
    have hmem_neg : -(fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∈
        Submodule.span ℚ (Set.range fun j : S => fun i : Fin s => (A i j.val : ℚ)) := by
      have hset : { w : Fin s → ℚ | ∃ j ∈ S, w = fun i : Fin s => (A i j : ℚ) } =
          Set.range (fun j : S => fun i : Fin s => (A i j.val : ℚ)) := by
        ext w
        simp [eq_comm]
      rw [← hset]
      exact Submodule.neg_mem _ (hPspan u hu)
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem_neg
    rcases hmem_neg with ⟨g, hg⟩
    let ρ : Fin t → ℚ := fun k => if hk : k ∈ S then g ⟨k, hk⟩ else 0
    refine ⟨ρ, fun k hle => ?_, fun _ i => ?_⟩
    · have hk_not : k ∉ S := fun hkS => by
        rcases mem_biUnion.mp hkS with ⟨v, hv, hkv⟩
        rw [hblk_eq hkv] at hle
        exact not_lt.mpr hle (mem_filter.mp hv).2
      simp [ρ, hk_not]
    · have hgi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hgi
      have hsum_eq : (∑ k : Fin t, ρ k * (A i k : ℚ)) = ∑ k : S, g k * (A i k.val : ℚ) := by
        rw [← Finset.sum_subset (subset_univ S) (fun k _ hk => by simp [ρ, hk]),
          ← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun k _ => by simp [ρ, k.property]
      rw [hsum_eq, hgi, add_neg_cancel]
  · exact ⟨fun _ => 0, fun _ _ => rfl, fun h => absurd h hu⟩

private theorem rado_mulVec_zero_of_mpc {s t m c : ℕ} {A : Matrix (Fin s) (Fin t) ℤ}
    {P : Fin (m + 1) → Finset (Fin t)} (hPdisj : Pairwise fun u v => Disjoint (P u) (P v))
    (hPcov : univ.biUnion P = univ)
    (hP0 : ∀ u : Fin (m + 1), u.val = 0 → ∀ i : Fin s, ∑ j ∈ P u, A i j = 0)
    {blk : Fin t → Fin (m + 1)} (hblk_eq : ∀ {k : Fin t} {u : Fin (m + 1)}, k ∈ P u → blk k = u)
    {ρ : Fin (m + 1) → Fin t → ℚ}
    (hρ_zero : ∀ u k, u ≤ blk k → ρ u k = 0)
    (hρ_eq : ∀ u, 1 ≤ u.val → ∀ i : Fin s,
      (∑ j ∈ P u, (A i j : ℚ)) + ∑ k : Fin t, ρ u k * (A i k : ℚ) = 0)
    {b : Fin t → Fin (m + 1) → ℤ} (hb_cast : ∀ k u, (b k u : ℚ) = (c : ℚ) * ρ u k)
    {y : Fin (m + 1) → ℕ} {x : Fin t → ℕ}
    (hx_cast : ∀ k : Fin t,
      (x k : ℤ) = (c : ℤ) * (y (blk k) : ℤ) + ∑ u : Fin (m + 1), b k u * (y u : ℤ)) :
    A.mulVec (fun j => (x j : ℤ)) = 0 := by
  ext i
  apply Int.cast_injective (α := ℚ)
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Int.cast_zero, Int.cast_sum, Int.cast_mul]
  have hstep1 : (∑ k : Fin t, (A i k : ℚ) * ((x k : ℤ) : ℚ)) =
      (∑ u : Fin (m + 1), (c : ℚ) * (y u : ℚ) * ∑ j ∈ P u, (A i j : ℚ)) +
      (∑ u : Fin (m + 1), (c : ℚ) * (y u : ℚ) * ∑ k : Fin t, ρ u k * (A i k : ℚ)) := by
    have hexp : ∀ k : Fin t, (A i k : ℚ) * ((x k : ℤ) : ℚ) =
        (A i k : ℚ) * ((c : ℚ) * (y (blk k) : ℚ)) +
        ∑ u : Fin (m + 1), (c : ℚ) * (y u : ℚ) * (ρ u k * (A i k : ℚ)) := fun k => by
      rw [hx_cast k]
      push_cast
      sum_ring [hb_cast k]
    rw [Finset.sum_congr rfl fun k _ => hexp k, Finset.sum_add_distrib]
    congr 1
    · rw [← hPcov, Finset.sum_biUnion fun u _ v _ hne => hPdisj hne]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by
        rw [hblk_eq hj]
        ring
    · sum_ring
  rw [hstep1, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [← mul_add]
  by_cases hu0 : u.val = 0
  · have h1 : (∑ j ∈ P u, (A i j : ℚ)) = 0 := by exact_mod_cast hP0 u hu0 i
    have h2 : (∑ k : Fin t, ρ u k * (A i k : ℚ)) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hρ_zero u k (Fin.le_def.mpr (by omega)), zero_mul]
    rw [h1, h2, add_zero, mul_zero]
  · rw [hρ_eq u (by omega) i, mul_zero]

private theorem rado_partitionRegular_of_columns {s t : ℕ} (ht : 1 ≤ t)
    {A : Matrix (Fin s) (Fin t) ℤ} (hcol : SatisfiesRadoColumns A) :
    IsNatPosPartitionRegular A := by
  classical
  rcases hcol with ⟨q, P, _, hPdisj, hPcov, hP0, hPspan⟩
  have hq_pos : 1 ≤ q := by
    rcases mem_biUnion.mp (hPcov.symm ▸ mem_univ (⟨0, ht⟩ : Fin t)) with ⟨u, _, _⟩
    exact Nat.pos_of_ne_zero fun h => by
      subst h
      exact Fin.elim0 u
  cases q with
  | zero => omega
  | succ m =>
    have hblk_ex : ∀ k : Fin t, ∃ u : Fin (m + 1), k ∈ P u := fun k =>
      let ⟨u, _, hu⟩ := mem_biUnion.mp (hPcov.symm ▸ mem_univ k)
      ⟨u, hu⟩
    choose blk hblk_mem using hblk_ex
    have hblk_eq : ∀ {k : Fin t} {u : Fin (m + 1)}, k ∈ P u → blk k = u := fun hk => by
      by_contra hne
      exact Finset.disjoint_left.mp (hPdisj hne) (hblk_mem _) hk
    choose ρ hρ_zero hρ_eq using rado_span_coeffs_of_columns hblk_eq hPspan
    let c : ℕ := ∏ u : Fin (m + 1), ∏ k : Fin t, (ρ u k).den
    have hc_pos : 1 ≤ c :=
      Finset.one_le_prod fun u _ => Finset.one_le_prod fun k _ => (ρ u k).den_pos
    have hdvd_c : ∀ u k, (ρ u k).den ∣ c := fun u k =>
      dvd_trans (Finset.dvd_prod_of_mem (fun k' => (ρ u k').den) (mem_univ k))
        (Finset.dvd_prod_of_mem (fun u' => ∏ k' : Fin t, (ρ u' k').den) (mem_univ u))
    let b (k : Fin t) (u : Fin (m + 1)) : ℤ := ((c / (ρ u k).den : ℕ) : ℤ) * (ρ u k).num
    let p : ℕ := max 1 (univ.sup fun ku : Fin t × Fin (m + 1) => (b ku.1 ku.2).natAbs)
    intro r hr
    have hN_pos : 1 ≤ deuberBound m p c r := by
      obtain ⟨_, _, _, hy⟩ :=
        deuber_mpc_monochromatic m (le_max_left 1 _) hc_pos hr fun _ => ⟨0, hr⟩
      obtain ⟨hpos, hub, _, _⟩ := hy (Fin.last m) 0 (fun _ _ => rfl) (fun _ => by simp)
      exact hpos.trans hub
    refine ⟨deuberBound m p c r, hN_pos, fun col => ?_⟩
    obtain ⟨col₀, y, _, hy_mpc⟩ := deuber_mpc_monochromatic m (le_max_left 1 _) hc_pos hr col
    let xZ (k : Fin t) : ℤ := (c : ℤ) * (y (blk k) : ℤ) + ∑ u : Fin (m + 1), b k u * (y u : ℤ)
    have hx_prop : ∀ k : Fin t,
        ∃ (hpos : 1 ≤ (xZ k).toNat) (hub : (xZ k).toNat ≤ deuberBound m p c r),
          0 < xZ k ∧ col ⟨(xZ k).toNat - 1, Nat.sub_one_lt_of_le hpos hub⟩ = col₀ := fun k =>
      hy_mpc (blk k) (b k)
        (fun u hu => by simp [b, hρ_zero u k hu])
        (fun u => (Finset.le_sup (f := fun ku : Fin t × Fin (m + 1) => (b ku.1 ku.2).natAbs)
          (mem_univ (k, u))).trans (le_max_right 1 _))
    refine ⟨fun k => (xZ k).toNat, fun k => ⟨(hx_prop k).1, (hx_prop k).2.1⟩,
      rado_mulVec_zero_of_mpc hPdisj hPcov hP0 hblk_eq hρ_zero hρ_eq
        (fun k u => rat_clear_den_cast (hdvd_c u k))
        (fun k => Int.toNat_of_nonneg (hx_prop k).2.2.1.le),
      fun j₁ j₂ => (hx_prop j₁).2.2.2.trans (hx_prop j₂).2.2.2.symm⟩

/-- Rado's complete partition-regularity theorem ([Rado1933]): for every integer matrix
`A : Matrix (Fin s) (Fin t) ℤ` with `1 ≤ t` (including `s = 0`), `A x = 0` is partition regular
over the positive integers if and only if `A` satisfies Rado's columns condition. -/
theorem rado_partitionRegular_iff_columns {s t : ℕ} (ht : 1 ≤ t)
    (A : Matrix (Fin s) (Fin t) ℤ) :
    IsNatPosPartitionRegular A ↔ SatisfiesRadoColumns A :=
  ⟨rado_columns_of_partitionRegular ht, rado_partitionRegular_of_columns ht⟩

private theorem rado_singleEquation_mp {t : ℕ} {a : Fin t → ℤ}
    (hcol : SatisfiesRadoColumns (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j)) :
    (∀ j : Fin t, a j = 0) ∨ (∃ S : Finset (Fin t), (∃ j ∈ S, a j ≠ 0) ∧ ∑ j ∈ S, a j = 0) := by
  classical
  rcases hcol with ⟨q, P, _, _, hPcov, hP0, hPspan⟩
  by_cases hall0 : ∀ j : Fin t, a j = 0
  · exact Or.inl hall0
  · right
    push Not at hall0
    rcases hall0 with ⟨jStar, hjStar⟩
    let U : Finset (Fin q) := univ.filter fun u : Fin q => ∃ j ∈ P u, a j ≠ 0
    have hUne : U.Nonempty :=
      let ⟨u, _, hu⟩ := mem_biUnion.mp (hPcov.symm ▸ mem_univ jStar)
      ⟨u, mem_filter.mpr ⟨mem_univ u, jStar, hu, hjStar⟩⟩
    let uMin : Fin q := U.min' hUne
    refine ⟨P uMin, (mem_filter.mp (U.min'_mem hUne)).2, ?_⟩
    by_cases hu0 : uMin.val = 0
    · exact hP0 uMin hu0 0
    · have hspan := hPspan uMin (by omega)
      have hbot : colSpan (Matrix.of fun (_ : Fin 1) (k : Fin t) => a k)
          ((univ.filter (fun v : Fin q => v < uMin)).biUnion P) = ⊥ := by
        refine Submodule.span_eq_bot.mpr ?_
        rintro w ⟨j, hj, rfl⟩
        rcases mem_biUnion.mp hj with ⟨v, hv, hjv⟩
        have haj0 : a j = 0 := by
          by_contra hne
          exact not_le.mpr (mem_filter.mp hv).2
            (U.min'_le v (mem_filter.mpr ⟨mem_univ v, j, hjv, hne⟩))
        ext i
        fin_cases i
        simp [haj0]
      change (fun i => ∑ j ∈ P uMin, _) ∈ colSpan _ _ at hspan
      rw [hbot, Submodule.mem_bot] at hspan
      apply Int.cast_injective (α := ℚ)
      simpa only [Matrix.of_apply, Pi.zero_apply, Int.cast_sum, Int.cast_zero] using
        congrFun hspan 0

private theorem rado_singleEquation_one_block {t : ℕ} (ht : 1 ≤ t) {a : Fin t → ℤ}
    (hsum : ∑ j : Fin t, a j = 0) :
    SatisfiesRadoColumns (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j) :=
  ⟨1, fun _ => univ, fun _ => ⟨⟨0, ht⟩, mem_univ _⟩,
    fun u v hne => absurd (Subsingleton.elim u v) hne, by simp,
    fun _ _ i => by
      fin_cases i
      exact hsum,
    fun u hu => by omega⟩

private theorem rado_singleEquation_mpr {t : ℕ} (ht : 1 ≤ t) {a : Fin t → ℤ}
    (h : (∀ j : Fin t, a j = 0) ∨
      (∃ S : Finset (Fin t), (∃ j ∈ S, a j ≠ 0) ∧ ∑ j ∈ S, a j = 0)) :
    SatisfiesRadoColumns (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j) := by
  classical
  let A : Matrix (Fin 1) (Fin t) ℤ := Matrix.of fun _ j => a j
  rcases h with hall0 | ⟨S, ⟨j₀, hj₀S, haj₀⟩, hSsum⟩
  · exact rado_singleEquation_one_block ht (Finset.sum_eq_zero fun j _ => hall0 j)
  · by_cases hSuniv : S = univ
    · exact rado_singleEquation_one_block ht (hSuniv ▸ hSsum)
    · have hcomp_ne : (univ \ S).Nonempty :=
        Finset.sdiff_nonempty.mpr fun hsub => hSuniv (subset_antisymm (subset_univ S) hsub)
      let P : Fin 2 → Finset (Fin t) := fun u => if u = 0 then S else univ \ S
      refine ⟨2, P,
        fun u => by
          fin_cases u
          · exact ⟨j₀, hj₀S⟩
          · exact hcomp_ne,
        fun u v hne => by
          fin_cases u <;> fin_cases v <;>
            simp_all [P, disjoint_sdiff_self_left, disjoint_sdiff_self_right],
        by
          ext j
          simp [P, Fin.exists_fin_two, em],
        fun u hu0 i => by
          fin_cases u
          · fin_cases i
            simpa [P, A] using hSsum
          · simp at hu0,
        fun u hu1 => ?_⟩
      have hu_eq : u = 1 := Fin.ext (by omega)
      subst hu_eq
      have hj₀_mem : (fun i : Fin 1 => (A i j₀ : ℚ)) ∈
          colSpan A ((univ.filter (fun v : Fin 2 => v < 1)).biUnion P) :=
        Submodule.subset_span ⟨j₀, mem_biUnion.mpr
          ⟨0, mem_filter.mpr ⟨mem_univ 0, by decide⟩, by simp [P, hj₀S]⟩, rfl⟩
      let coeffQ : ℚ := (∑ j ∈ P 1, (A 0 j : ℚ)) / (a j₀ : ℚ)
      have hsmul : coeffQ • (fun i : Fin 1 => (A i j₀ : ℚ)) =
          fun i : Fin 1 => ∑ j ∈ P 1, (A i j : ℚ) := by
        ext i
        fin_cases i
        simp only [Pi.smul_apply, smul_eq_mul, coeffQ, A, Matrix.of_apply]
        exact div_mul_cancel₀ _ (Int.cast_ne_zero.mpr haj₀)
      rw [← hsmul]
      exact Submodule.smul_mem _ coeffQ hj₀_mem

/-- Rado's single-equation theorem ([Rado1933], including zero coefficients): for every
`a : Fin t → ℤ` (`1 ≤ t`), `∑_j a_j x_j = 0` is partition regular iff either `a = 0` or some
subset `S ⊆ Fin t` containing at least one nonzero coefficient sums to `0`. -/
theorem rado_singleEquation_iff {t : ℕ} (ht : 1 ≤ t) (a : Fin t → ℤ) :
    IsNatPosPartitionRegular (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j) ↔
      (∀ j : Fin t, a j = 0) ∨ (∃ S : Finset (Fin t), (∃ j ∈ S, a j ≠ 0) ∧ ∑ j ∈ S, a j = 0) :=
  (rado_partitionRegular_iff_columns ht _).trans
    ⟨rado_singleEquation_mp, rado_singleEquation_mpr ht⟩

end Cslib.Combinatorics.RamseyAdditive
