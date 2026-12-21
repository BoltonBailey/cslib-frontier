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
      ∃ e m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧ n = p ^ e * m ∧ lastNonzeroBaseDigit p n = m % p
  | 0, hn => by omega
  | n' + 1, _ => by
    by_cases hdvd : p ∣ n' + 1
    · have hlt : (n' + 1) / p < n' + 1 := Nat.div_lt_self (Nat.succ_pos n') hp.two_le
      obtain ⟨e, m, hm_pos, hm_ndvd, hdiv, hdig⟩ := prime_strip hp ((n' + 1) / p)
        (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n') hdvd) hp.pos)
      exact ⟨e + 1, m, hm_pos, hm_ndvd,
        by rw [pow_succ', mul_assoc, ← hdiv, Nat.mul_div_cancel' hdvd],
        by rw [lastNonzeroBaseDigit, dite_eq_left ⟨hp.two_le, hdvd⟩, hdig]⟩
    · exact ⟨0, n' + 1, Nat.succ_pos n', hdvd, by simp,
        by rw [lastNonzeroBaseDigit, dite_eq_right fun h => hdvd h.2]⟩

private theorem lastNonzeroBaseDigit_bounds {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    1 ≤ lastNonzeroBaseDigit p n ∧ lastNonzeroBaseDigit p n < p := by
  obtain ⟨_, m, _, hm_ndvd, _, hdig⟩ := prime_strip hp n hn
  exact ⟨Nat.pos_of_ne_zero fun h => hm_ndvd (Nat.dvd_of_mod_eq_zero (hdig ▸ h)),
    hdig ▸ Nat.mod_lt m hp.pos⟩

private theorem exists_int_clear_den {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ (D : ℕ) (b : ι → ℤ), 1 ≤ D ∧ ∀ i, (b i : ℚ) = (D : ℚ) * q i := by
  cases nonempty_fintype ι
  let D : ℕ := ∏ i : ι, (q i).den
  refine ⟨D, fun i => ((D / (q i).den : ℕ) : ℤ) * (q i).num,
    Finset.one_le_prod fun i _ => (q i).den_pos, fun i => ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num (q i), mul_comm (q i), ← mul_assoc]
  exact congrArg (· * q i) (by
    exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem (fun k => (q k).den) (mem_univ i)))

private theorem exists_int_orth_of_not_mem_span {s t : ℕ} (A : Matrix (Fin s) (Fin t) ℤ)
    (S : Finset (Fin t)) (v : Fin s → ℚ) (hv : v ∉ colSpan A S) :
    ∃ α : Fin s → ℤ,
      (∀ j ∈ S, ∑ i : Fin s, α i * A i j = 0) ∧
      (∑ i : Fin s, (α i : ℚ) * v i) ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ((Fin s → ℚ) ⧸ colSpan A S)
  have ⟨idx, hidx⟩ : ∃ idx, b.repr (Submodule.Quotient.mk v) idx ≠ 0 := by_contra fun hall =>
    hv ((Submodule.Quotient.mk_eq_zero _).mp (b.repr.injective <| Finsupp.ext fun idx => by
      simpa only [map_zero, zero_apply] using not_ne_iff.mp (not_exists.mp hall idx)))
  let f : (Fin s → ℚ) →ₗ[ℚ] ℚ := (b.coord idx).comp (colSpan A S).mkQ
  obtain ⟨D, α, hD, hα⟩ := exists_int_clear_den fun i => f (Pi.single i 1)
  have hα_dot (w : Fin s → ℚ) : (∑ i : Fin s, (α i : ℚ) * w i) = (D : ℚ) * f w := by
    conv_rhs => rw [show w = ∑ i : Fin s, w i • Pi.single i (1 : ℚ) from funext fun k => by
      simp [Finset.sum_apply, Pi.single_apply], map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hα i, map_smul, smul_eq_mul]
      ring
  refine ⟨α, fun j hj => Int.cast_injective (α := ℚ) (by
    push_cast
    rw [hα_dot]
    simp [f, (Submodule.Quotient.mk_eq_zero _).mpr
      (show (fun i : Fin s => (A i j : ℚ)) ∈ colSpan A S from Submodule.subset_span ⟨j, hj, rfl⟩)]),
    hα_dot v ▸ mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hidx⟩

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
  · have ⟨u, _, hu_not⟩ : ∃ u : Fin q.val, 1 ≤ u.val ∧
        (fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∉
          colSpan A ((univ.filter (fun v : Fin q.val => v < u)).biUnion P) := by_contra fun hall =>
      hnot ⟨q.val, P, hPne, hPdisj, hPcov, h0, by
        simpa only [colSpan, not_exists, not_and, not_not] using hall⟩
    obtain ⟨α, hα_orth, hα_ne⟩ := exists_int_orth_of_not_mem_span A _ _ hu_not
    refine ⟨u, α, fun v hv j hj =>
      hα_orth j (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv⟩, hj⟩), fun hzero => hα_ne ?_⟩
    rw [← Int.cast_zero (R := ℚ), ← hzero]
    push_cast
    sum_ring
  · obtain ⟨u, hu0, i₀, hi₀⟩ : ∃ u : Fin q.val, u.val = 0 ∧ ∃ i : Fin s, ∑ j ∈ P u, A i j ≠ 0 := by
      simpa only [not_forall, exists_prop] using h0
    exact ⟨u, Pi.single (M := fun _ => ℤ) i₀ (1 : ℤ),
      fun v hv _ _ => absurd (show v.val < u.val from hv) (by omega),
      by simpa [Pi.single_apply] using hi₀⟩

private theorem rado_ordPart_of_exponents {t : ℕ} (e : Fin t → ℕ) :
    ∃ (π : OrdPart t) (val : Fin π.1.val → ℕ),
      StrictMono val ∧ ∀ u : Fin π.1.val, ∀ j : Fin t, j ∈ π.2.val u ↔ e j = val u := by
  classical
  let E : Finset ℕ := univ.image e
  let eIso : Fin E.card ≃o E := E.orderIsoOfFin rfl
  let q : Fin (t + 1) := ⟨E.card, Nat.lt_succ_of_le (Finset.card_image_le.trans (by simp))⟩
  let val (u : Fin q.val) : ℕ := (eIso u).val
  let P (u : Fin q.val) : Finset (Fin t) := univ.filter fun j : Fin t => e j = val u
  refine ⟨⟨q, ⟨P, fun u => let ⟨j, _, hj⟩ := mem_image.mp (eIso u).property
      ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩,
    fun u v hne => Finset.disjoint_left.mpr fun j hj1 hj2 =>
      hne (eIso.injective (Subtype.ext ((mem_filter.mp hj1).2.symm.trans (mem_filter.mp hj2).2))),
    ?_⟩⟩, val, fun _ _ h => eIso.strictMono h, fun _ _ => by simp [P]⟩
  ext j
  exact ⟨fun _ => mem_univ j, fun _ => mem_biUnion.mpr
    ⟨eIso.symm ⟨e j, mem_image_of_mem e (mem_univ j)⟩, mem_univ _, by simp [P, val]⟩⟩

private theorem rado_prime_divides_block_sum {s t p d : ℕ} (hp : p ≠ 0)
    {A : Matrix (Fin s) (Fin t) ℤ} {x e m : Fin t → ℕ}
    (hx_eq : ∀ j, x j = p ^ e j * m j) (hm_mod : ∀ j, m j % p = d)
    (hAx : A.mulVec (fun j => (x j : ℤ)) = 0)
    (π : OrdPart t) (val : Fin π.1.val → ℕ) (hval_mono : StrictMono val)
    (hP_iff : ∀ u : Fin π.1.val, ∀ j : Fin t, j ∈ π.2.val u ↔ e j = val u)
    (u₀ : Fin π.1.val) (α : Fin s → ℤ)
    (hα_kill : ∀ v : Fin π.1.val, v < u₀ → ∀ j ∈ π.2.val v, ∑ i : Fin s, α i * A i j = 0) :
    p ∣ d * (∑ j ∈ π.2.val u₀, ∑ i : Fin s, α i * A i j).natAbs := by
  let coeff (j : Fin t) : ℤ := ∑ i : Fin s, α i * A i j
  have hpart_sum : (∑ u : Fin π.1.val, ∑ j ∈ π.2.val u, coeff j * (x j : ℤ)) = 0 := by
    rw [← Finset.sum_biUnion (fun u _ v _ hne => π.2.property.2.1 hne), π.2.property.2.2]
    simpa [hAx] using (show ∑ j : Fin t, coeff j * (x j : ℤ) =
      ∑ i, α i * (A.mulVec fun j => (x j : ℤ)) i by sum_ring [Matrix.mulVec, dotProduct, coeff])
  have hdvd : (p : ℤ) ^ (val u₀ + 1) ∣ ∑ u ∈ univ.erase u₀, ∑ j ∈ π.2.val u, coeff j * (x j : ℤ) :=
    Finset.dvd_sum fun u hu => Finset.dvd_sum fun j hj => by
      rcases lt_or_gt_of_ne (mem_erase.mp hu).1 with hlt | hgt
      · simp [coeff, hα_kill u hlt j hj]
      · exact dvd_mul_of_dvd_right (by exact_mod_cast (hx_eq j ▸ dvd_mul_of_dvd_left
          (Nat.pow_dvd_pow p ((hP_iff u j).1 hj ▸ hval_mono hgt)) (m j))) _
  have hp_dvd_m : (p : ℤ) ∣ ∑ j ∈ π.2.val u₀, coeff j * (m j : ℤ) := by
    rw [← Finset.add_sum_erase univ _ (mem_univ u₀)] at hpart_sum
    refine (mul_dvd_mul_iff_left (pow_ne_zero (val u₀) (Nat.cast_ne_zero.mpr hp))).mp ?_
    rw [← pow_succ, mul_sum, sum_congr rfl (g := fun j => coeff j * (x j : ℤ)) fun j hj => by
      push_cast [hx_eq j, (hP_iff u₀ j).1 hj]
      ring]
    exact eq_neg_of_add_eq_zero_left hpart_sum ▸ dvd_neg.mpr hdvd
  have hp_dvd_dS : (p : ℤ) ∣ (d : ℤ) * ∑ j ∈ π.2.val u₀, coeff j := by
    rw [show (d : ℤ) * ∑ j ∈ π.2.val u₀, coeff j = (∑ j ∈ π.2.val u₀, coeff j * (m j : ℤ)) -
        ∑ j ∈ π.2.val u₀, coeff j * ((m j : ℤ) - d) by sum_ring]
    exact dvd_sub hp_dvd_m (dvd_sum fun j _ => dvd_mul_of_dvd_right ⟨((m j / p : ℕ) : ℤ),
      sub_eq_of_eq_add (by exact_mod_cast hm_mod j ▸ (Nat.div_add_mod _ p).symm)⟩ _)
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
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes ((univ.sup fun π => (Sval π).natAbs) + 1)
  refine ⟨p, hp, fun x hx_pos hAx => by_contra fun hall_eq => ?_⟩
  push Not at hall_eq
  have hd_bounds := lastNonzeroBaseDigit_bounds hp (hx_pos ⟨0, ht⟩)
  choose e m _ _ hx_eq hdig using fun j => prime_strip hp (x j) (hx_pos j)
  obtain ⟨π, val, hval_mono, hP_iff⟩ := rado_ordPart_of_exponents e
  rcases hp.dvd_mul.mp (rado_prime_divides_block_sum hp.ne_zero hx_eq
      (fun j => (hdig j).symm.trans (hall_eq j ⟨0, ht⟩)) hAx π val hval_mono hP_iff
      (uWit π) (αWit π) (hα_kill π)) with hd_dvd | hS_dvd
  · exact absurd (Nat.le_of_dvd hd_bounds.1 hd_dvd) (by omega)
  · have hle : p ≤ (Sval π).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (hα_ne π)) hS_dvd
    have := Finset.le_sup (f := fun π' : OrdPart t => (Sval π').natAbs) (mem_univ π)
    omega

private theorem rado_columns_of_partitionRegular {s t : ℕ} (ht : 1 ≤ t)
    {A : Matrix (Fin s) (Fin t) ℤ} (hPR : IsNatPosPartitionRegular A) :
    SatisfiesRadoColumns A := by
  by_contra hnot
  obtain ⟨p, hp, hkill⟩ := exists_prime_radoColoring_no_mono_solution ht hnot
  obtain ⟨N, _, hN⟩ := hPR (p - 1) (Nat.le_sub_one_of_lt hp.one_lt)
  obtain ⟨x, hx, hAx, hmono⟩ := hN fun k => ⟨lastNonzeroBaseDigit p (k.val + 1) - 1, by
    have := lastNonzeroBaseDigit_bounds hp (by omega : 1 ≤ k.val + 1)
    omega⟩
  obtain ⟨j₁, j₂, hne⟩ := hkill x (fun j => (hx j).1) hAx
  have heq := congrArg Fin.val (hmono j₁ j₂)
  simp only [Nat.sub_add_cancel (hx j₁).1, Nat.sub_add_cancel (hx j₂).1] at heq
  have := lastNonzeroBaseDigit_bounds hp (hx j₁).1
  have := lastNonzeroBaseDigit_bounds hp (hx j₂).1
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
  · set S := (univ.filter (fun v : Fin (m + 1) => v < u)).biUnion P
    have hmem_neg : -(fun i : Fin s => ∑ j ∈ P u, (A i j : ℚ)) ∈
        Submodule.span ℚ ((fun j i => (A i j : ℚ)) '' (S : Set (Fin t))) :=
      (Set.ext fun w => by simp [Set.mem_image, eq_comm] :
        {w : Fin s → ℚ | ∃ j ∈ S, w = fun i => (A i j : ℚ)} =
          (fun j i => (A i j : ℚ)) '' (S : Set (Fin t))) ▸ Submodule.neg_mem _ (hPspan u hu)
    rw [Finsupp.mem_span_image_iff_linearCombination] at hmem_neg
    obtain ⟨ρ, hρ_supp, hρ_sum⟩ := hmem_neg
    refine ⟨ρ, fun k hle => by_contra fun hne => ?_, fun _ i => ?_⟩
    · obtain ⟨v, hv, hkv⟩ := mem_biUnion.mp
        ((Finsupp.mem_supported ℚ _).mp hρ_supp (Finsupp.mem_support_iff.mpr hne))
      exact not_lt.mpr (hblk_eq hkv ▸ hle) (mem_filter.mp hv).2
    · rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype ρ (fun k a => a • fun i => (A i k : ℚ)) fun _ => zero_smul _ _] at hρ_sum
      exact add_eq_zero_iff_eq_neg'.mpr (by simpa [Finset.sum_apply] using congrFun hρ_sum i)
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
  refine funext fun i => Int.cast_injective (α := ℚ) ?_
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Int.cast_zero, Int.cast_sum, Int.cast_mul,
    hx_cast, Int.cast_add, Int.cast_natCast, hb_cast]
  have hP : (∑ k : Fin t, (A i k : ℚ) * ((c : ℚ) * (y (blk k) : ℚ))) =
      ∑ u : Fin (m + 1), (c : ℚ) * (y u : ℚ) * ∑ j ∈ P u, (A i j : ℚ) := by
    rw [← hPcov, Finset.sum_biUnion fun u _ v _ hne => hPdisj hne]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_congr rfl fun j hj => by
      rw [hblk_eq hj]
      ring).trans (Finset.mul_sum _ _ _).symm
  calc _ = (∑ k : Fin t, (A i k : ℚ) * ((c : ℚ) * (y (blk k) : ℚ))) +
          ∑ u : Fin (m + 1), (c : ℚ) * (y u : ℚ) * ∑ k : Fin t, ρ u k * (A i k : ℚ) := by sum_ring
    _ = ∑ u : Fin (m + 1), (c : ℚ) * (y u : ℚ) *
          ((∑ j ∈ P u, (A i j : ℚ)) + ∑ k : Fin t, ρ u k * (A i k : ℚ)) := by
        rw [hP]
        sum_ring
    _ = 0 := Finset.sum_eq_zero fun u _ => by
        rcases Nat.eq_zero_or_pos u.val with hu0 | hu1
        · simp [show (∑ j ∈ P u, (A i j : ℚ)) = 0 by exact_mod_cast hP0 u hu0 i,
            fun k => hρ_zero u k (Fin.le_def.mpr (by omega))]
        · rw [hρ_eq u hu1 i, mul_zero]

private theorem rado_partitionRegular_of_columns {s t : ℕ} (ht : 1 ≤ t)
    {A : Matrix (Fin s) (Fin t) ℤ} (hcol : SatisfiesRadoColumns A) :
    IsNatPosPartitionRegular A := by
  classical
  rcases hcol with ⟨_ | m, P, _, hPdisj, hPcov, hP0, hPspan⟩
  · exact (mem_biUnion.mp (hPcov.symm ▸ mem_univ (⟨0, ht⟩ : Fin t))).elim fun u _ => Fin.elim0 u
  choose blk hblk_mem using fun k => (mem_biUnion.mp (hPcov.symm ▸ mem_univ k)).imp fun _ h => h.2
  have hblk_eq {k : Fin t} {u : Fin (m + 1)} (hk : k ∈ P u) : blk k = u :=
    by_contra fun hne => Finset.disjoint_left.mp (hPdisj hne) (hblk_mem k) hk
  choose ρ hρ_zero hρ_eq using rado_span_coeffs_of_columns hblk_eq hPspan
  obtain ⟨c, b, hc_pos, hb_cast⟩ := exists_int_clear_den fun ku : Fin t × Fin (m + 1) => ρ ku.2 ku.1
  let p : ℕ := max 1 (univ.sup fun ku : Fin t × Fin (m + 1) => (b ku).natAbs)
  intro r hr
  refine ⟨deuberBound m p c r, by
    obtain ⟨_, _, _, hy⟩ := deuber_mpc_monochromatic m (le_max_left 1 _) hc_pos hr fun _ => ⟨0, hr⟩
    obtain ⟨hpos, hub, _, _⟩ := hy (Fin.last m) 0 (fun _ _ => rfl) (fun _ => by simp)
    exact hpos.trans hub, fun col => ?_⟩
  obtain ⟨col₀, y, _, hy_mpc⟩ := deuber_mpc_monochromatic m (le_max_left 1 _) hc_pos hr col
  have hx_prop (k : Fin t) := hy_mpc (blk k) (fun u => b (k, u))
    (fun u hu => Int.cast_injective (α := ℚ) (by simp [hb_cast (k, u), hρ_zero u k hu]))
    fun u => (le_sup (f := fun ku => (b ku).natAbs) (mem_univ (k, u))).trans (le_max_right 1 _)
  exact ⟨fun k => ((c : ℤ) * (y (blk k) : ℤ) + ∑ u : Fin (m + 1), b (k, u) * (y u : ℤ)).toNat,
    fun k => ⟨(hx_prop k).1, (hx_prop k).2.1⟩,
    rado_mulVec_zero_of_mpc hPdisj hPcov hP0 hblk_eq hρ_zero hρ_eq
      (fun k u => hb_cast (k, u)) (fun k => Int.toNat_of_nonneg (hx_prop k).2.2.1.le),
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
  refine or_iff_not_imp_left.mpr fun hall0 => ?_
  obtain ⟨jStar, hjStar⟩ := not_forall.mp hall0
  let U : Finset (Fin q) := univ.filter fun u : Fin q => ∃ j ∈ P u, a j ≠ 0
  have hUne : U.Nonempty := (mem_biUnion.mp (hPcov.symm ▸ mem_univ jStar)).imp fun u hu =>
    mem_filter.mpr ⟨mem_univ u, jStar, hu.2, hjStar⟩
  let uMin : Fin q := U.min' hUne
  refine ⟨P uMin, (mem_filter.mp (U.min'_mem hUne)).2, ?_⟩
  by_cases hu0 : uMin.val = 0
  · exact hP0 uMin hu0 0
  · have hzero : (fun _ : Fin 1 => ∑ j ∈ P uMin, (a j : ℚ)) = 0 := by
      refine Submodule.span_induction (p := fun w _ => w = 0) ?_ rfl
        (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ h => by simp [h]) (hPspan uMin (by omega))
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨v, hv, hjv⟩ := mem_biUnion.mp hj
      exact funext fun _ => by
        simp [(by_contra fun hne => not_le.mpr (mem_filter.mp hv).2
          (U.min'_le v (mem_filter.mpr ⟨mem_univ v, j, hjv, hne⟩)) : a j = 0)]
    exact Int.cast_injective (α := ℚ) (by simpa using congrFun hzero 0)

private theorem rado_singleEquation_one_block {t : ℕ} (ht : 1 ≤ t) {a : Fin t → ℤ}
    (hsum : ∑ j : Fin t, a j = 0) :
    SatisfiesRadoColumns (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j) :=
  ⟨1, fun _ => univ, fun _ => ⟨⟨0, ht⟩, mem_univ _⟩,
    fun u v hne => absurd (Subsingleton.elim u v) hne, by simp,
    fun _ _ _ => hsum, fun u hu => by omega⟩

private theorem rado_singleEquation_mpr {t : ℕ} (ht : 1 ≤ t) {a : Fin t → ℤ}
    (h : (∀ j : Fin t, a j = 0) ∨
      (∃ S : Finset (Fin t), (∃ j ∈ S, a j ≠ 0) ∧ ∑ j ∈ S, a j = 0)) :
    SatisfiesRadoColumns (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j) := by
  classical
  rcases h with hall0 | ⟨S, ⟨j₀, hj₀S, haj₀⟩, hSsum⟩
  · exact rado_singleEquation_one_block ht (Finset.sum_eq_zero fun j _ => hall0 j)
  · by_cases hSuniv : S = univ
    · exact rado_singleEquation_one_block ht (hSuniv ▸ hSsum)
    · let P : Fin 2 → Finset (Fin t) := fun u => if u = 0 then S else univ \ S
      refine ⟨2, P,
        fun | 0 => ⟨j₀, hj₀S⟩ | 1 => sdiff_nonempty.mpr fun h => hSuniv (univ_subset_iff.mp h),
        fun | 0, 0, h | 1, 1, h => absurd rfl h
            | 0, 1, _ => disjoint_sdiff_self_right | 1, 0, _ => disjoint_sdiff_self_left,
        Finset.ext fun j => by simp [P, Fin.exists_fin_two, em],
        fun | 0, _, _ => by simpa [P] using hSsum | 1, hu0, _ => by simp at hu0,
        fun | 0, hu1 => by simp at hu1 | 1, _ => ?_⟩
      refine (show ((∑ j ∈ P 1, (a j : ℚ)) / (a j₀ : ℚ)) • (fun _ : Fin 1 => (a j₀ : ℚ)) =
          fun _ : Fin 1 => ∑ j ∈ P 1, (a j : ℚ) from funext fun _ =>
            div_mul_cancel₀ _ (Int.cast_ne_zero.mpr haj₀)) ▸
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j₀, mem_biUnion.mpr
          ⟨0, mem_filter.mpr ⟨mem_univ 0, by decide⟩, by simp [P, hj₀S]⟩, rfl⟩)

/-- Rado's single-equation theorem ([Rado1933], including zero coefficients): for every
`a : Fin t → ℤ` (`1 ≤ t`), `∑_j a_j x_j = 0` is partition regular iff either `a = 0` or some
subset `S ⊆ Fin t` containing at least one nonzero coefficient sums to `0`. -/
theorem rado_singleEquation_iff {t : ℕ} (ht : 1 ≤ t) (a : Fin t → ℤ) :
    IsNatPosPartitionRegular (Matrix.of fun (_ : Fin 1) (j : Fin t) => a j) ↔
      (∀ j : Fin t, a j = 0) ∨ (∃ S : Finset (Fin t), (∃ j ∈ S, a j ≠ 0) ∧ ∑ j ∈ S, a j = 0) :=
  (rado_partitionRegular_iff_columns ht _).trans
    ⟨rado_singleEquation_mp, rado_singleEquation_mpr ht⟩

end Cslib.Combinatorics.RamseyAdditive
