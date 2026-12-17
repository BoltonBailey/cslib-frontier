/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.Sylow

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Wielandt Binomials, Computable Sylow Enumeration, Group Cohomology, and Schreier Extensions

projective cocycle extensions, and Galois cohomology).

Strictly zero-`Real`, zero-`Complex`, zero-`CategoryTheory`, and zero-`noncomputable` development
built directly on Mathlib's `Sylow`, `AddMonoid.End`, `DihedralGroup`, and `QuaternionGroup`:

1. **Computable `p`-adic valuation, Wielandt's (1959) binomial lemma, computable Sylow enumeration,
   and Burnside–Sylow `p q` / `p ^ 2 q` structure:**
   * `maxPrimePowExp` provides a computable `p`-adic valuation bridged to Mathlib's noncomputable
     `Nat.factorization` (`maxPrimePowExp_eq_factorization`).
   * `wielandt_choose_prime_pow_not_dvd` proves H. Wielandt's prime-power binomial non-divisibility
     theorem `¬ p ^ (e + 1) ∣ Nat.choose (p ^ k * (p ^ e * m)) (p ^ k)` (and the `e = 0` case
     `wielandt_choose_prime_pow_not_dvd_prime`).
   * `sylowFinsets` and `sylowCount` enumerate and count Sylow `p`-subgroup carriers computably,
     bridged directly to Mathlib's `Sylow p G` via `mem_sylowFinsets_iff_exists_sylow`,
     `sylowCount_eq_card_sylow`, and `sylowCount_eq_one_iff_normal` (without duplicating Mathlib's
     Sylow I–III or Frattini theorems).
   * `isCyclic_of_card_eq_prime_mul_prime`, `exists_normal_sylow_of_card_pq_or_p2q`, and
     `not_isSimpleGroup_of_card_pq_or_p2q` prove Burnside–Sylow `p q` cyclicity and non-simplicity
     of groups of order `p q` or `p ^ 2 q` directly on Mathlib's `Sylow`.
2. **Low-degree group cohomology `H^0, H^1` on `ρ : G →* AddMonoid.End A` and Noether Theorem 90:**
   * Computable `gmodInvariants`, `CrossedHom1`, `principalDeriv1`, `IsCoboundary1`,
     `IsCohomologous1`, and `H1Vanishes` directly over `ρ : G →* AddMonoid.End A` (reusing Mathlib's
     `AddMonoid.End` with zero typeclass diamonds).
   * E. Noether's (1933) arbitrary-finite-group multiplicative `H^1(G, Lˣ) = 0`
     (`noether_H1_units_vanishes`), all-characteristic normal-trace existence
     (`exists_trace_eq_one_of_injective_ringAut`, valid even when `char L ∣ |G|`), and
     all-characteristic additive `H^1(G, L) = 0` (`noether_H1_additive_vanishes`), without
     `CategoryTheory` or base-field `Algebra K L` machinery.
3. **Normalized `2`-cocycles, Schreier extensions, Maschke–Schur annihilation, cyclic `H^2`, and
   Schur's `D_8` / `Q_8` cocycles:**
   * Computable `TwoCocycle`, `coboundary2`, `SchreierExt`, `schreierInl`, `schreierProj`, and
     O. Schreier's (1926) complete short-exact-sequence, classification
     (`schreierExt_iso_iff_isCohomologous2`), universal realization across independent universes
     (`exists_schreierExt_iso_of_extension`), and splitting
     (`isCohomologous2_zero_iff_exists_section`) theorems.
   * Maschke–Schur `|G|`-annihilation (`isCoboundary1_card_smul`, `isCoboundary2_card_smul`) and
     coprime cohomology vanishing / splitting (`h1Vanishes_of_coprime_card`,
     `h2Vanishes_of_coprime_card`, `exists_section_schreierExt_of_coprime_card`).
   * Explicit cyclic second cohomology `H^2(ZMod n, A) ≃ A^G / N(A)` (`cyclicStdCocycle`,
     `exists_isCohomologous2_cyclicStdCocycle`, `isCoboundary2_cyclicStdCocycle_iff`).
   * I. Schur's (1904) mutually non-cohomologous non-split central `2`-cocycles `schurCocycleD8`
     and `schurCocycleQ8` on `Multiplicative (ZMod 2 × ZMod 2)` over `ZMod 2`, with computable
     group isomorphisms `schurExtD8MulEquiv` to Mathlib's `DihedralGroup 4` and
     `schurExtQ8MulEquiv` to Mathlib's `QuaternionGroup 2`.

## Relationship to Mathlib and Sibling Modules

* Reuses Mathlib's zero-`Real` `Mathlib.GroupTheory.Sylow`, `Mathlib.Algebra.Group.End`
  (`AddMonoid.End`), `Mathlib.GroupTheory.SpecificGroups.Dihedral`, and
  `Mathlib.GroupTheory.SpecificGroups.Quaternion`.
* Mathlib's `RepresentationTheory.Homological.GroupCohomology.*` uses `CategoryTheory` and
  noncomputable bar resolutions and does not formalize Schreier factor-set extensions
  `SchreierExt`, additive all-characteristic Noether 90, or Schur's `D_8`/`Q_8` cocycles.
* Disjoint from `FrobeniusSolutionsSchurTransferAndWielandtNilpotency.lean` (Frobenius solutions,
  Schur transfer, Wielandt nilpotency), `JordanHolderSchreierSchurZassenhausAndFitting.lean`
  (Jordan–Hölder, non-abelian Schur–Zassenhaus, Fitting subgroup), and
  `AbelRuffiniGaloisSolvabilityKummerAndArtinSchreier.lean` (cyclic Hilbert 90).

## Main definitions

* `Cslib.GroupTheory.SylowAndGroupCohomology.maxPrimePowExp`, `IsSubgrpCarrierFinset`,
  `sylowFinsets`, `sylowCount`
* `Cslib.GroupTheory.SylowAndGroupCohomology.gmodInvariants`, `CrossedHom1`, `principalDeriv1`,
  `IsCoboundary1`, `IsCohomologous1`, `H1Vanishes`, `fieldUnitsAction`, `fieldAddAction`
* `Cslib.GroupTheory.SylowAndGroupCohomology.TwoCocycle`, `coboundary2`, `IsCoboundary2`,
  `IsCohomologous2`, `H2Vanishes`, `SchreierExt`, `schreierInl`, `schreierProj`
* `Cslib.GroupTheory.SylowAndGroupCohomology.cyclicStdCocycle`, `schurCocycleD8`,
  `schurCocycleQ8`, `schurExtD8MulEquiv`, `schurExtQ8MulEquiv`

## Main results

* `Cslib.GroupTheory.SylowAndGroupCohomology.maxPrimePowExp_eq_factorization`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.wielandt_choose_prime_pow_not_dvd`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.wielandt_choose_prime_pow_not_dvd_prime`
* `Cslib.GroupTheory.SylowAndGroupCohomology.mem_sylowFinsets_iff_exists_sylow`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.sylowCount_eq_card_sylow`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.sylowCount_eq_one_iff_normal`
* `Cslib.GroupTheory.SylowAndGroupCohomology.isCyclic_of_card_eq_prime_mul_prime`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.exists_normal_sylow_of_card_pq_or_p2q`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.not_isSimpleGroup_of_card_pq_or_p2q`
* `Cslib.GroupTheory.SylowAndGroupCohomology.CrossedHom1.map_one`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.isCohomologous1_equivalence`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.noether_H1_units_vanishes`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.exists_trace_eq_one_of_injective_ringAut`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.noether_H1_additive_vanishes`
* `Cslib.GroupTheory.SylowAndGroupCohomology.isCohomologous2_equivalence`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.schreierInl_injective`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.schreierProj_surjective`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.ker_schreierProj_eq_range_schreierInl`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.schreierExt_conj_inl`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.schreierExt_iso_iff_isCohomologous2`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.exists_schreierExt_iso_of_extension`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.isCohomologous2_zero_iff_exists_section`
* `Cslib.GroupTheory.SylowAndGroupCohomology.isCoboundary1_card_smul`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.isCoboundary2_card_smul`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.h1Vanishes_of_coprime_card`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.h2Vanishes_of_coprime_card`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.exists_section_schreierExt_of_coprime_card`
* `Cslib.GroupTheory.SylowAndGroupCohomology.exists_isCohomologous2_cyclicStdCocycle`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.isCoboundary2_cyclicStdCocycle_iff`
* `Cslib.GroupTheory.SylowAndGroupCohomology.not_isCoboundary2_schurCocycleD8`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.not_isCoboundary2_schurCocycleQ8`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.not_isCohomologous2_schurCocycleD8_schurCocycleQ8`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.not_nonempty_mulEquiv_schurExtD8_schurExtQ8`

## References

* H. Wielandt, *Ein Beweis für die Existenz der Sylowgruppen*, Arch. Math. 10 (1959), 401–402
  (locator not verified offline).
* I. Schur, *Über die Darstellung der endlichen Gruppen durch gebrochene lineare Substitutionen*,
  J. Reine Angew. Math. 127 (1904), 20–50 (locator not verified offline).
* O. Schreier, *Über die Erweiterung von Gruppen I*, Monatsh. Math. Phys. 34 (1926), 165–180
  (locator not verified offline).
* E. Noether, *Der Hauptgeschlechtssatz für relativ-galoissche Zahlkörper*, Math. Ann. 108 (1933),
  411–419 (locator not verified offline).
* S. Eilenberg and S. Mac Lane, *Cohomology theory in abstract groups I*, Ann. of Math. 48 (1947),
  51–78 (locator not verified offline).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SylowAndGroupCohomology

open scoped BigOperators

/-! ### 1. Computable `p`-adic valuation, Wielandt binomials, Sylow bridge, & Burnside `pq`/`p²q` -/

/-- Computable maximal exponent `a` such that `p ^ a ∣ n` (returns `0` if `p < 2` or `n = 0`). -/
@[expose] def maxPrimePowExp (p n : ℕ) : ℕ :=
  if h : 2 ≤ p ∧ 1 ≤ n ∧ p ∣ n then 1 + maxPrimePowExp p (n / p) else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.right.left (by omega)

private lemma maxPrimePowExp_zero (p : ℕ) : maxPrimePowExp p 0 = 0 := by
  rw [maxPrimePowExp]
  simp only [Nat.not_le_of_gt Nat.zero_lt_one, false_and, and_false, ↓reduceDIte]

private lemma maxPrimePowExp_core {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n →
      p ^ maxPrimePowExp p n ∣ n ∧
        ¬ p ^ (maxPrimePowExp p n + 1) ∣ n ∧
        n = p ^ maxPrimePowExp p n * (n / p ^ maxPrimePowExp p n) ∧
        ¬ p ∣ (n / p ^ maxPrimePowExp p n) := by
  intro n
  refine Nat.strongRecOn n fun m ih hm => ?_
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hd : p ∣ m
  · have hm_div_pos : 1 ≤ m / p := by
      rcases hd with ⟨k, rfl⟩
      have hk : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0; simp only [mul_zero] at hm; omega
      rw [Nat.mul_div_cancel_left k hp.pos]
      exact hk
    have hlt : m / p < m := Nat.div_lt_self hm (by omega)
    rcases ih (m / p) hlt hm_div_pos with ⟨hd1, hnd1, heq1, hnd2⟩
    have hstep : maxPrimePowExp p m = maxPrimePowExp p (m / p) + 1 := by
      rw [maxPrimePowExp]
      split_ifs with hc
      · omega
      · exact absurd ⟨hp2, hm, hd⟩ hc
    rw [hstep]
    have hmul : m = p * (m / p) := (Nat.mul_div_cancel' hd).symm
    have hpow_dvd : p ^ (maxPrimePowExp p (m / p) + 1) ∣ m := by
      rw [pow_succ']
      conv_rhs => rw [hmul]
      exact Nat.mul_dvd_mul_left p hd1
    have hpow_ndvd : ¬ p ^ (maxPrimePowExp p (m / p) + 1 + 1) ∣ m := by
      intro h
      rw [pow_succ'] at h
      conv_rhs at h => rw [hmul]
      exact hnd1 ((Nat.mul_dvd_mul_iff_left hp.pos).mp h)
    have hdiv_eq : m / p ^ (maxPrimePowExp p (m / p) + 1) =
        (m / p) / p ^ maxPrimePowExp p (m / p) := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    refine ⟨hpow_dvd, hpow_ndvd, ?_, ?_⟩
    · rw [hdiv_eq, pow_succ', mul_assoc, ← heq1, ← hmul]
    · rw [hdiv_eq]
      exact hnd2
  · have hstep : maxPrimePowExp p m = 0 := by
      rw [maxPrimePowExp]
      split_ifs with hc
      · exact absurd hc.right.right hd
      · rfl
    rw [hstep, pow_zero, zero_add, pow_one, Nat.div_one, one_mul]
    exact ⟨one_dvd m, hd, rfl, hd⟩

private lemma maxPrimePowExp_eq_of_dvd_not_dvd {p n a : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hd : p ^ a ∣ n) (hnd : ¬ p ^ (a + 1) ∣ n) :
    maxPrimePowExp p n = a := by
  rcases maxPrimePowExp_core hp n hn with ⟨hd', hnd', _, _⟩
  rcases lt_trichotomy (maxPrimePowExp p n) a with hlt | heq | hgt
  · exact absurd (dvd_trans (Nat.pow_dvd_pow p hlt) hd) hnd'
  · exact heq
  · exact absurd (dvd_trans (Nat.pow_dvd_pow p hgt) hd') hnd

/-- Bridge from computable `maxPrimePowExp p n` to Mathlib's `n.factorization p`. -/
theorem maxPrimePowExp_eq_factorization {p n : ℕ} (hp : p.Prime) :
    maxPrimePowExp p n = n.factorization p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [maxPrimePowExp_zero, Nat.factorization_zero, zero_apply]
  · exact maxPrimePowExp_eq_of_dvd_not_dvd hp hn (Nat.ordProj_dvd n p)
      (Nat.pow_succ_factorization_not_dvd hn.ne' hp)

private lemma maxPrimePowExp_eq_of_factor {p a m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    maxPrimePowExp p (p ^ a * m) = a := by
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    subst this; exact hm (dvd_zero p)
  have hpos : 1 ≤ p ^ a * m := Nat.mul_pos (pow_pos hp.pos a) hm_pos
  refine maxPrimePowExp_eq_of_dvd_not_dvd hp hpos (dvd_mul_right _ _) ?_
  intro hd
  rw [pow_succ] at hd
  have h1 : p ∣ m := by
    rcases hd with ⟨c, hc⟩
    have hc' : p ^ a * m = p ^ a * (p * c) := by rw [hc]; ring
    exact ⟨c, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) hc'⟩
  exact hm h1

private lemma maxPrimePowExp_mul {p x y : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    maxPrimePowExp p (x * y) = maxPrimePowExp p x + maxPrimePowExp p y := by
  rcases maxPrimePowExp_core hp x hx with ⟨_, _, hx_eq, hx_nd⟩
  rcases maxPrimePowExp_core hp y hy with ⟨_, _, hy_eq, hy_nd⟩
  have hmul : x * y = p ^ (maxPrimePowExp p x + maxPrimePowExp p y) *
      ((x / p ^ maxPrimePowExp p x) * (y / p ^ maxPrimePowExp p y)) := by
    conv_lhs => rw [hx_eq, hy_eq]
    rw [pow_add]
    ring
  rw [hmul]
  exact maxPrimePowExp_eq_of_factor hp fun h => (hp.dvd_mul.mp h).elim hx_nd hy_nd

private lemma maxPrimePowExp_prod {ι : Type*} {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    maxPrimePowExp p (∏ i ∈ s, f i) = ∑ i ∈ s, maxPrimePowExp p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact maxPrimePowExp_eq_of_dvd_not_dvd hp le_rfl (one_dvd 1) (by
      rw [zero_add, pow_one]; exact hp.not_dvd_one)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : ∀ i ∈ s, 1 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod1 : 1 ≤ ∏ i ∈ s, f i := Finset.one_le_prod hs1
    rw [maxPrimePowExp_mul hp ha1 hprod1, ih hs1]

private lemma maxPrimePowExp_choose_prime_pow {p k r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    maxPrimePowExp p (Nat.choose (p ^ k * r) (p ^ k)) = maxPrimePowExp p r := by
  set N := p ^ k
  have hN_pos : 1 ≤ N := pow_pos hp.pos k
  have hNr_ge : N ≤ N * r := Nat.le_mul_of_pos_right N hr
  have hchoose_pos : 1 ≤ Nat.choose (N * r) N := Nat.choose_pos hNr_ge
  have hfact_id : Nat.choose (N * r) N * (N - 1).factorial =
      r * ∏ j ∈ Finset.range (N - 1), (N * r - (j + 1)) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (N * r) N
    rw [Nat.descFactorial_eq_prod_range] at h1
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN_pos).symm
    have hprod_split :
        ∏ j ∈ Finset.range N, (N * r - j) =
        (N * r) * ∏ j ∈ Finset.range (N - 1), (N * r - (j + 1)) := by
      conv_lhs => rw [hN_eq, Finset.prod_range_succ']
      rw [Nat.sub_zero, mul_comm, ← hN_eq]
    have hfact_split : N.factorial = N * (N - 1).factorial := by
      conv_lhs => rw [hN_eq, Nat.factorial_succ, ← hN_eq]
    rw [hprod_split, hfact_split] at h1
    have hcancel : N * (Nat.choose (N * r) N * (N - 1).factorial) =
        N * (r * ∏ j ∈ Finset.range (N - 1), (N * r - (j + 1))) := by
      calc N * (Nat.choose (N * r) N * (N - 1).factorial)
          = N * (N - 1).factorial * Nat.choose (N * r) N := by ring
        _ = N * r * ∏ j ∈ Finset.range (N - 1), (N * r - (j + 1)) := h1.symm
        _ = N * (r * ∏ j ∈ Finset.range (N - 1), (N * r - (j + 1))) := by ring
    exact Nat.eq_of_mul_eq_mul_left hN_pos hcancel
  have hfact_prod : (N - 1).factorial = ∏ j ∈ Finset.range (N - 1), (j + 1) := by
    have h : ∀ m : ℕ, m.factorial = ∏ j ∈ Finset.range m, (j + 1) := by
      intro m
      induction m with
      | zero => simp only [Nat.factorial_zero, Finset.range_zero, Finset.prod_empty]
      | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih, mul_comm]
    exact h (N - 1)
  have hterm_eq : ∀ j ∈ Finset.range (N - 1),
      maxPrimePowExp p (N * r - (j + 1)) = maxPrimePowExp p (j + 1) := by
    intro j hj
    have hj_lt : j < N - 1 := Finset.mem_range.mp hj
    set t := j + 1
    have ht_pos : 1 ≤ t := Nat.succ_pos j
    have ht_lt : t < N := by omega
    have hsub_pos : 1 ≤ N * r - t := by omega
    set v := maxPrimePowExp p t
    rcases maxPrimePowExp_core hp t ht_pos with ⟨hd_t, hnd_t, _, _⟩
    have hv_lt : v < k := by
      by_contra hge
      have hle : p ^ k ≤ p ^ v := Nat.pow_le_pow_right hp.pos (Nat.le_of_not_lt hge)
      have hle_t : p ^ v ≤ t := Nat.le_of_dvd ht_pos hd_t
      omega
    have hvp1_dvd_Nr : p ^ (v + 1) ∣ N * r :=
      dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hv_lt) r
    have hv_dvd_Nr : p ^ v ∣ N * r := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ v)) hvp1_dvd_Nr
    refine maxPrimePowExp_eq_of_dvd_not_dvd hp hsub_pos (Nat.dvd_sub hv_dvd_Nr hd_t) ?_
    intro hbad
    have hadd : (N * r - t) + t = N * r := Nat.sub_add_cancel (by omega)
    exact hnd_t ((Nat.dvd_add_right hbad).mp (hadd.symm ▸ hvp1_dvd_Nr))
  have h1 : maxPrimePowExp p (Nat.choose (N * r) N * (N - 1).factorial) =
      maxPrimePowExp p (r * ∏ j ∈ Finset.range (N - 1), (N * r - (j + 1))) :=
    congrArg (maxPrimePowExp p) hfact_id
  have hprod_pos : 1 ≤ ∏ j ∈ Finset.range (N - 1), (N * r - (j + 1)) :=
    Finset.one_le_prod fun j hj => by have := Finset.mem_range.mp hj; omega
  rw [maxPrimePowExp_mul hp hchoose_pos (Nat.factorial_pos _),
    maxPrimePowExp_mul hp hr hprod_pos, hfact_prod,
    maxPrimePowExp_prod hp _ (fun j => j + 1) (fun j _ => Nat.succ_pos j),
    maxPrimePowExp_prod hp _ (fun j => N * r - (j + 1))
      (fun j hj => by have := Finset.mem_range.mp hj; omega)] at h1
  rw [Finset.sum_congr rfl hterm_eq] at h1
  omega

/-- H. Wielandt's general prime-power binomial non-divisibility lemma (1959):
`v_p(choose (p^k * p^e * m) (p^k)) = e`, hence `p ^ (e + 1) ∤ choose (p^k * (p^e * m)) (p^k)`. -/
theorem wielandt_choose_prime_pow_not_dvd {p k e m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    ¬ p ^ (e + 1) ∣ Nat.choose (p ^ k * (p ^ e * m)) (p ^ k) := by
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    subst this; exact hm (dvd_zero p)
  have hr_pos : 1 ≤ p ^ e * m := Nat.mul_pos (pow_pos hp.pos e) hm_pos
  have hchoose_pos : 1 ≤ Nat.choose (p ^ k * (p ^ e * m)) (p ^ k) :=
    Nat.choose_pos (Nat.le_mul_of_pos_right _ hr_pos)
  have hv : maxPrimePowExp p (Nat.choose (p ^ k * (p ^ e * m)) (p ^ k)) = e := by
    rw [maxPrimePowExp_choose_prime_pow hp hr_pos, maxPrimePowExp_eq_of_factor hp hm]
  have hnd := (maxPrimePowExp_core hp _ hchoose_pos).right.left
  rwa [hv] at hnd

/-- Prime-exponent (`e = 0`) case of Wielandt's binomial lemma: `p ∤ choose (p^a * m) (p^a)`. -/
theorem wielandt_choose_prime_pow_not_dvd_prime {p a m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    ¬ p ∣ Nat.choose (p ^ a * m) (p ^ a) := by
  have h := wielandt_choose_prime_pow_not_dvd (k := a) (e := 0) hp hm
  simpa only [pow_zero, one_mul, zero_add, pow_one] using h

/-- Subgroup closure predicate on a finite subset `S : Finset G`. -/
@[expose] def IsSubgrpCarrierFinset {G : Type*} [Group G] (S : Finset G) : Prop :=
  (1 : G) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S

/-- Computable `Decidable` instance for `IsSubgrpCarrierFinset S`. -/
instance instDecidableIsSubgrpCarrierFinset {G : Type*} [Group G] [DecidableEq G]
    (S : Finset G) : Decidable (IsSubgrpCarrierFinset S) :=
  inferInstanceAs (Decidable ((1 : G) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧ ∀ x ∈ S, x⁻¹ ∈ S))

/-- Computable `Finset` of carrier finsets of all Sylow `p`-subgroups of a finite group `G`. -/
@[expose] def sylowFinsets (G : Type*) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) :
    Finset (Finset G) :=
  let a := maxPrimePowExp p (Fintype.card G)
  (Finset.univ : Finset G).powerset.filter fun S =>
    S.card = p ^ a ∧ IsSubgrpCarrierFinset S

/-- Computable number `n_p` of Sylow `p`-subgroups of a finite group `G`. -/
@[expose] def sylowCount (G : Type*) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) : ℕ :=
  (sylowFinsets G p).card

private def subgrpOfCarrierFinset {G : Type*} [Group G] (S : Finset G)
    (hS : IsSubgrpCarrierFinset S) : Subgroup G where
  carrier := (S : Set G)
  one_mem' := hS.left
  mul_mem' ha hb := hS.right.left _ ha _ hb
  inv_mem' ha := hS.right.right _ ha

/-- Bridge from computable `sylowFinsets G p` to Mathlib's `Sylow p G`. -/
theorem mem_sylowFinsets_iff_exists_sylow {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [hp : Fact p.Prime] {S : Finset G} :
    S ∈ sylowFinsets G p ↔ ∃ P : Sylow p G, (S : Set G) = (P : Set G) := by
  simp only [sylowFinsets, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    maxPrimePowExp_eq_factorization hp.out]
  constructor
  · rintro ⟨hcard, hsub⟩
    let H : Subgroup G := subgrpOfCarrierFinset S hsub
    have hHcard : Nat.card H = p ^ (Nat.card G).factorization p := by
      change Nat.card {x : G // x ∈ S} = _
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard, Nat.card_eq_fintype_card]
    refine ⟨Sylow.ofCard H hHcard, ?_⟩
    rfl
  · rintro ⟨P, hSP⟩
    have hcard : S.card = p ^ (Fintype.card G).factorization p := by
      have hP := P.card_eq_multiplicity
      rw [Nat.card_eq_fintype_card (α := G)] at hP
      have hScard : Nat.card P = S.card := by
        have : Fintype P := Fintype.ofFinite P
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
        exact Fintype.card_congr
          { toFun := fun x => ⟨x.val, by
              have hx : x.val ∈ (P : Set G) := x.property
              rwa [← hSP] at hx⟩
            invFun := fun x => ⟨x.val, by
              have hx : x.val ∈ (S : Set G) := x.property
              rwa [hSP] at hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      omega
    have hsub : IsSubgrpCarrierFinset S := by
      have hmem : ∀ x : G, x ∈ S ↔ x ∈ (P : Subgroup G) := fun x => by
        rw [← Finset.mem_coe, hSP]; rfl
      refine ⟨(hmem 1).mpr P.one_mem, fun x hx y hy => ?_, fun x hx => ?_⟩
      · exact (hmem (x * y)).mpr (P.mul_mem ((hmem x).mp hx) ((hmem y).mp hy))
      · exact (hmem x⁻¹).mpr (P.inv_mem ((hmem x).mp hx))
    exact ⟨hcard, hsub⟩

/-- Computable `sylowCount G p` agrees with Mathlib's `Nat.card (Sylow p G)`. -/
theorem sylowCount_eq_card_sylow (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (p : ℕ) [hp : Fact p.Prime] :
    sylowCount G p = Nat.card (Sylow p G) := by
  classical
  rw [sylowCount, ← Fintype.card_coe (sylowFinsets G p), ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun S =>
        have hSm := Finset.mem_filter.mp S.property
        have hHcard : Nat.card (subgrpOfCarrierFinset S.val hSm.right.right) =
            p ^ (Nat.card G).factorization p := by
          change Nat.card {x : G // x ∈ S.val} = _
          rw [Nat.card_eq_fintype_card, Fintype.card_coe, hSm.right.left,
            maxPrimePowExp_eq_factorization hp.out, Nat.card_eq_fintype_card]
        Sylow.ofCard (subgrpOfCarrierFinset S.val hSm.right.right) hHcard
      invFun := fun P =>
        ⟨Finset.univ.filter fun g => g ∈ (P : Subgroup G),
          mem_sylowFinsets_iff_exists_sylow.mpr ⟨P, by ext x; simp⟩⟩
      left_inv := fun S => by
        apply Subtype.ext; ext x
        simp only [Sylow.coe_ofCard]
        change x ∈ Finset.univ.filter (fun g => g ∈ subgrpOfCarrierFinset S.val _) ↔ x ∈ S.val
        simp [subgrpOfCarrierFinset]
      right_inv := fun P => by
        apply Sylow.ext; ext x
        simp only [Sylow.coe_ofCard, subgrpOfCarrierFinset, Subgroup.mem_mk, Submonoid.mem_mk,
          Subsemigroup.mem_mk, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] }

/-- A Mathlib Sylow `p`-subgroup `P : Sylow p G` is normal iff computable `sylowCount G p = 1`. -/
theorem sylowCount_eq_one_iff_normal {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    sylowCount G p = 1 ↔ (P : Subgroup G).Normal := by
  rw [sylowCount_eq_card_sylow G p, P.card_eq_index_normalizer, Subgroup.index_eq_one]
  exact Subgroup.normalizer_eq_top_iff (H := (P : Subgroup G))

private lemma exists_elem_orderOf_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {P : Subgroup G} (hP : Nat.card P = p) :
    ∃ x ∈ P, orderOf x = p := by
  have : Fintype P := Fintype.ofFinite P
  have hne1 : ∃ x : P, x ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : Nat.card P ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => (hall a).trans (hall b).symm⟩
    have := hp.two_le; omega
  rcases hne1 with ⟨x, hx_ne⟩
  have hdvd : orderOf x ∣ p := by rw [← hP, Nat.card_eq_fintype_card]; exact orderOf_dvd_card
  have hne : orderOf x ≠ 1 := fun h => hx_ne (orderOf_eq_one_iff.mp h)
  have hord : orderOf x = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne
  exact ⟨x.val, x.property, by rwa [← Subgroup.orderOf_coe] at hord⟩

private lemma sylow_card_of_factor {G : Type*} [Group G] [Finite G] {p a m : ℕ}
    [hp : Fact p.Prime] (hm : ¬ p ∣ m) (hcard : Nat.card G = p ^ a * m) (P : Sylow p G) :
    Nat.card P = p ^ a ∧ (P : Subgroup G).index = m := by
  have hP := P.card_eq_multiplicity
  have hfac : (Nat.card G).factorization p = a := by
    rw [hcard, ← maxPrimePowExp_eq_factorization hp.out, maxPrimePowExp_eq_of_factor hp.out hm]
  rw [hfac] at hP
  refine ⟨hP, ?_⟩
  have hmul := Subgroup.card_mul_index (P : Subgroup G)
  rw [hP, hcard] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos a) hmul

private lemma sylow_normal_of_card_one {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (h1 : Nat.card (Sylow p G) = 1) : (P : Subgroup G).Normal := by
  rw [P.card_eq_index_normalizer, Subgroup.index_eq_one] at h1
  exact (Subgroup.normalizer_eq_top_iff (H := (P : Subgroup G))).mp h1

/-- Burnside–Sylow `p * q` cyclicity theorem: every group of order `p * q` (`p < q` primes,
`p ∤ q - 1`) is cyclic. -/
theorem isCyclic_of_card_eq_prime_mul_prime (G : Type*) [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hnd : ¬ p ∣ q - 1)
    (hcard : Nat.card G = p * q) :
    IsCyclic G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hq_nd_p : ¬ q ∣ p := fun h => by have := Nat.le_of_dvd hp.pos h; omega
  have hp_nd_q : ¬ p ∣ q := fun h => (hq.eq_one_or_self_of_dvd p h).elim hp.ne_one (by omega)
  have hcard_p : Nat.card G = p ^ 1 * q := by rw [pow_one]; exact hcard
  have hcard_q : Nat.card G = q ^ 1 * p := by rw [pow_one, mul_comm]; exact hcard
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  obtain ⟨Q⟩ := Sylow.nonempty (p := q) (G := G)
  obtain ⟨hP_card, hP_idx⟩ := sylow_card_of_factor hp_nd_q hcard_p P
  obtain ⟨hQ_card, hQ_idx⟩ := sylow_card_of_factor hq_nd_p hcard_q Q
  rw [pow_one] at hP_card hQ_card
  have hnp_dvd : Nat.card (Sylow p G) ∣ q := hP_idx ▸ P.card_dvd_index
  have hnq_dvd : Nat.card (Sylow q G) ∣ p := hQ_idx ▸ Q.card_dvd_index
  have hnp_mod : Nat.card (Sylow p G) % p = 1 := by
    have h := card_sylow_modEq_one p G
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h
  have hnq_mod : Nat.card (Sylow q G) % q = 1 := by
    have h := card_sylow_modEq_one q G
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] at h
  have hnq1 : Nat.card (Sylow q G) = 1 := by
    rcases hp.eq_one_or_self_of_dvd _ hnq_dvd with h1 | hp_eq
    · exact h1
    · rw [hp_eq, Nat.mod_eq_of_lt hpq] at hnq_mod; exact absurd hnq_mod hp.ne_one
  have hnp1 : Nat.card (Sylow p G) = 1 := by
    rcases hq.eq_one_or_self_of_dvd _ hnp_dvd with h1 | hq_eq
    · exact h1
    · rw [hq_eq] at hnp_mod
      have h1 : p ∣ q - 1 := by
        have := Nat.div_add_mod q p; have := hq.pos; exact ⟨q / p, by omega⟩
      exact absurd h1 hnd
  have hP_norm : (P : Subgroup G).Normal := sylow_normal_of_card_one P hnp1
  have hQ_norm : (Q : Subgroup G).Normal := sylow_normal_of_card_one Q hnq1
  have hinf_bot : ((P : Subgroup G) ⊓ (Q : Subgroup G)) = ⊥ := by
    have hd1 : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) ∣ p := by
      have h := Subgroup.card_dvd_of_le (H := (P : Subgroup G) ⊓ (Q : Subgroup G))
        (K := (P : Subgroup G)) inf_le_left
      rwa [hP_card] at h
    have hd2 : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) ∣ q := by
      have h := Subgroup.card_dvd_of_le (H := (P : Subgroup G) ⊓ (Q : Subgroup G))
        (K := (Q : Subgroup G)) inf_le_right
      rwa [hQ_card] at h
    have hcard1 : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) = 1 :=
      (hp.eq_one_or_self_of_dvd _ hd1).resolve_right fun heq => hp_nd_q (heq ▸ hd2)
    exact Subgroup.eq_bot_of_card_eq _ hcard1
  obtain ⟨x, hxP, hx_ord⟩ := exists_elem_orderOf_prime hp hP_card
  obtain ⟨y, hyQ, hy_ord⟩ := exists_elem_orderOf_prime hq hQ_card
  have hcomm_mem : x * y * x⁻¹ * y⁻¹ ∈ ((P : Subgroup G) ⊓ (Q : Subgroup G)) := by
    refine ⟨?_, ?_⟩
    · have h1 : y * x⁻¹ * y⁻¹ ∈ (P : Subgroup G) := hP_norm.conj_mem x⁻¹ (P.inv_mem hxP) y
      have : x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := by group
      exact this ▸ P.mul_mem hxP h1
    · exact Q.mul_mem (hQ_norm.conj_mem y hyQ x) (Q.inv_mem hyQ)
  rw [hinf_bot, Subgroup.mem_bot] at hcomm_mem
  have hcomm : Commute x y := by
    change x * y = y * x
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [hcomm_mem, one_mul]
  have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
    rw [hx_ord, hy_ord]; exact hp.coprime_iff_not_dvd.mpr hp_nd_q
  have hord_xy : orderOf (x * y) = Nat.card G := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx_ord, hy_ord, hcard]
  exact isCyclic_of_orderOf_eq_card (x * y) hord_xy

private lemma normal_sylow_of_card_prime_lt {G : Type*} [Group G] [Finite G] {r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hrs : r < s) (hcard : Nat.card G = r * s) :
    ∃ Q : Sylow s G, (Q : Subgroup G).Normal ∧ (Q : Subgroup G) ≠ ⊥ ∧ (Q : Subgroup G) ≠ ⊤ := by
  have : Fact s.Prime := ⟨hs⟩
  have hs_nd_r : ¬ s ∣ r := fun h => by have := Nat.le_of_dvd hr.pos h; omega
  have hcard_s : Nat.card G = s ^ 1 * r := by rw [pow_one, mul_comm]; exact hcard
  obtain ⟨Q⟩ := Sylow.nonempty (p := s) (G := G)
  obtain ⟨hQ_card, hQ_idx⟩ := sylow_card_of_factor hs_nd_r hcard_s Q
  rw [pow_one] at hQ_card
  have hns_dvd : Nat.card (Sylow s G) ∣ r := hQ_idx ▸ Q.card_dvd_index
  have hns_mod : Nat.card (Sylow s G) % s = 1 := by
    have h := card_sylow_modEq_one s G
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hs.one_lt] at h
  have hns1 : Nat.card (Sylow s G) = 1 := by
    rcases hr.eq_one_or_self_of_dvd _ hns_dvd with h1 | hr_eq
    · exact h1
    · rw [hr_eq, Nat.mod_eq_of_lt hrs] at hns_mod; exact absurd hns_mod hr.ne_one
  refine ⟨Q, sylow_normal_of_card_one Q hns1, fun hbot => ?_, fun htop => ?_⟩
  · rw [hbot, Subgroup.card_bot] at hQ_card; exact hs.ne_one hQ_card.symm
  · rw [htop, Subgroup.card_top, hcard] at hQ_card
    exact (lt_mul_of_one_lt_left hs.pos hr.one_lt).ne hQ_card.symm

/-- Every finite group of order `p * q` or `p ^ 2 * q` (distinct primes `p, q`) has a nontrivial
proper normal Sylow subgroup (`P : Sylow r G` for `r ∈ {p, q}`). -/
theorem exists_normal_sylow_of_card_pq_or_p2q (G : Type*) [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcard : Nat.card G = p * q ∨ Nat.card G = p ^ 2 * q) :
    ∃ r, (r = p ∨ r = q) ∧
      ∃ P : Sylow r G, (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G) ≠ ⊤ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp_nd_q : ¬ p ∣ q := fun h => (hq.eq_one_or_self_of_dvd p h).elim hp.ne_one hne
  have hq_nd_p : ¬ q ∣ p := fun h => (hp.eq_one_or_self_of_dvd q h).elim hq.ne_one hne.symm
  have hne_bot_top : ∀ {N : Subgroup G},
      1 < Nat.card N → Nat.card N < Nat.card G → N ≠ ⊥ ∧ N ≠ ⊤ := fun {N} h1 h2 =>
    ⟨fun hbot => by rw [hbot, Subgroup.card_bot] at h1; omega,
     fun htop => by rw [htop, Subgroup.card_top] at h2; omega⟩
  rcases hcard with hpq | hp2q
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨q, Or.inr rfl, normal_sylow_of_card_prime_lt hp hq hlt hpq⟩
    · exact ⟨p, Or.inl rfl, normal_sylow_of_card_prime_lt hq hp hgt (mul_comm p q ▸ hpq)⟩
  · have hcard_q : Nat.card G = q ^ 1 * p ^ 2 := by rw [pow_one, mul_comm]; exact hp2q
    have hq_nd_p2 : ¬ q ∣ p ^ 2 := fun h => hq_nd_p (hq.dvd_of_dvd_pow h)
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
    obtain ⟨Q⟩ := Sylow.nonempty (p := q) (G := G)
    obtain ⟨hP_card, hP_idx⟩ := sylow_card_of_factor hp_nd_q hp2q P
    obtain ⟨hQ_card, hQ_idx⟩ := sylow_card_of_factor hq_nd_p2 hcard_q Q
    rw [pow_one] at hQ_card
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnq_dvd : Nat.card (Sylow q G) ∣ p ^ 2 := hQ_idx ▸ Q.card_dvd_index
      have hnq_mod : Nat.card (Sylow q G) % q = 1 := by
        have h := card_sylow_modEq_one q G
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] at h
      rcases (Nat.dvd_prime_pow hp).mp hnq_dvd with ⟨r, hr_le, hr_eq⟩
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with rfl | rfl | rfl
      · rw [pow_zero] at hr_eq
        have hnt := hne_bot_top (hQ_card.symm ▸ hq.one_lt) (by
          rw [hQ_card, hp2q]
          exact lt_mul_of_one_lt_left hq.pos (Nat.one_lt_pow two_ne_zero hp.one_lt))
        exact ⟨q, Or.inr rfl, Q, sylow_normal_of_card_one Q hr_eq, hnt.left, hnt.right⟩
      · rw [pow_one] at hr_eq
        rw [hr_eq, Nat.mod_eq_of_lt hlt] at hnq_mod
        exact absurd hnq_mod hp.ne_one
      · rw [hr_eq] at hnq_mod
        have hq_dvd_p2_sub : q ∣ p ^ 2 - 1 := by
          have := Nat.div_add_mod (p ^ 2) q
          have : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
          exact ⟨p ^ 2 / q, by omega⟩
        have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
          have h := Nat.sq_sub_sq p 1
          rw [one_pow, mul_comm] at h
          exact h
        rw [hfac] at hq_dvd_p2_sub
        have hq_nd_pm1 : ¬ q ∣ p - 1 := fun h => by
          have hpm1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
          have := Nat.le_of_dvd hpm1_pos h
          omega
        have hq_dvd_pp1 : q ∣ p + 1 := (hq.dvd_mul.mp hq_dvd_p2_sub).resolve_left hq_nd_pm1
        have hq_le_pp1 : q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hq_dvd_pp1
        have hq_eq : q = p + 1 := by omega
        have hp2 : p = 2 := by
          rcases hp.eq_two_or_odd with h2 | hodd
          · exact h2
          · have hp_ge2 : 2 ≤ p := hp.two_le
            have h2_dvd_q : 2 ∣ q := ⟨(p + 1) / 2, by omega⟩
            rcases hq.eq_one_or_self_of_dvd 2 h2_dvd_q with h1 | h2q <;> omega
        have hq3 : q = 3 := by omega
        subst hp2 hq3
        have hG12 : Fintype.card G = 12 := by
          rw [← Nat.card_eq_fintype_card, hp2q]
          norm_num
        have hnq4 : sylowCount G 3 = 4 := by
          rw [sylowCount_eq_card_sylow G 3, hr_eq]
          norm_num
        have hP4 : Nat.card P = 4 := hP_card.trans (by norm_num)
        have hexp3 : maxPrimePowExp 3 12 = 1 :=
          maxPrimePowExp_eq_of_factor (p := 3) (a := 1) (m := 4) (by decide) (by decide)
        have hexp2 : maxPrimePowExp 2 12 = 2 :=
          maxPrimePowExp_eq_of_factor (p := 2) (a := 2) (m := 3) (by decide) (by decide)
        have hnp1 : sylowCount G 2 = 1 := by
          let U : Finset G := (sylowFinsets G 3).biUnion fun S => S.erase 1
          have hU_card : U.card = 8 := by
            rw [Finset.card_biUnion]
            · have hterm : ∀ S ∈ sylowFinsets G 3, (S.erase 1).card = 2 := by
                intro S hS
                have hSf := Finset.mem_filter.mp hS
                have hS3 : S.card = 3 := by rw [hSf.right.left, hG12, hexp3, pow_one]
                rw [Finset.card_erase_of_mem hSf.right.right.left, hS3]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
              change sylowCount G 3 * 2 = 8
              rw [hnq4]
            · intro S₁ hS₁ S₂ hS₂ hneS
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx₁ hx₂
              have hx1_ne : x ≠ 1 := (Finset.mem_erase.mp hx₁).left
              have hS₁f := Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)
              have hS₂f := Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)
              let Q₁ := subgrpOfCarrierFinset S₁ hS₁f.right.right
              let Q₂ := subgrpOfCarrierFinset S₂ hS₂f.right.right
              have hQcard : ∀ (S : Finset G) (hS : S ∈ sylowFinsets G 3),
                  Nat.card (subgrpOfCarrierFinset S (Finset.mem_filter.mp hS).right.right) = 3 :=
                fun S hS => by
                  change Nat.card {z : G // z ∈ S} = 3
                  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
                    (Finset.mem_filter.mp hS).right.left, hG12, hexp3, pow_one]
              have hQ₁3 : Nat.card Q₁ = 3 := hQcard S₁ (Finset.mem_coe.mp hS₁)
              have hQ₂3 : Nat.card Q₂ = 3 := hQcard S₂ (Finset.mem_coe.mp hS₂)
              have hdvd : Nat.card (Q₁ ⊓ Q₂ : Subgroup G) ∣ 3 :=
                hQ₁3 ▸ Subgroup.card_dvd_of_le inf_le_left
              have hge2 : 2 ≤ Nat.card (Q₁ ⊓ Q₂ : Subgroup G) := by
                have h1m : (1 : G) ∈ (Q₁ ⊓ Q₂ : Subgroup G) := Subgroup.one_mem _
                have hxm : x ∈ (Q₁ ⊓ Q₂ : Subgroup G) :=
                  ⟨(Finset.mem_erase.mp hx₁).right, (Finset.mem_erase.mp hx₂).right⟩
                have hpair : ({⟨1, h1m⟩, ⟨x, hxm⟩} : Finset (Q₁ ⊓ Q₂ : Subgroup G)).card = 2 :=
                  Finset.card_pair fun h => hx1_ne (congrArg Subtype.val h).symm
                rw [Nat.card_eq_fintype_card, ← hpair]
                exact Finset.card_le_univ _
              have hinf3 : Nat.card (Q₁ ⊓ Q₂ : Subgroup G) = 3 :=
                (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left (by omega)
              have hQ12 : Q₁ = Q₂ :=
                (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hinf3, hQ₁3])).symm.trans
                  (Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hinf3, hQ₂3]))
              exact hneS (Finset.ext fun z => SetLike.ext_iff.mp hQ12 z)
          have hdisj_all : ∀ S ∈ sylowFinsets G 2, Disjoint S U := by
            intro S hS
            rw [Finset.disjoint_left]
            intro x hxS hxU
            obtain ⟨P', hSP'⟩ := mem_sylowFinsets_iff_exists_sylow.mp hS
            rcases Finset.mem_biUnion.mp hxU with ⟨T, hT, hxT⟩
            have hx_ne : x ≠ 1 := (Finset.mem_erase.mp hxT).left
            obtain ⟨Q', hTQ'⟩ := mem_sylowFinsets_iff_exists_sylow.mp hT
            have hord_dvd : ∀ {H : Subgroup G} {k : ℕ}, x ∈ H → Nat.card H = k → orderOf x ∣ k :=
              fun {H} {k} hxH hHc => by
                have hord : orderOf (⟨x, hxH⟩ : H) ∣ Nat.card H :=
                  (Nat.card_eq_fintype_card (α := H)).symm ▸ orderOf_dvd_card
                rw [hHc, ← Subgroup.orderOf_coe (⟨x, hxH⟩ : H)] at hord
                exact hord
            have hxP' : x ∈ (P' : Subgroup G) := SetLike.mem_coe.mp (hSP' ▸ Finset.mem_coe.mpr hxS)
            have hxQ' : x ∈ (Q' : Subgroup G) :=
              SetLike.mem_coe.mp (hTQ' ▸ Finset.mem_coe.mpr (Finset.mem_erase.mp hxT).right)
            have hd4 : orderOf x ∣ 4 :=
              hord_dvd hxP' ((sylow_card_of_factor hp_nd_q hp2q P').left.trans (by norm_num))
            have hd3 : orderOf x ∣ 3 :=
              hord_dvd hxQ' ((sylow_card_of_factor hq_nd_p2 hcard_q Q').left.trans (pow_one 3))
            exact hx_ne (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hd4 hd3)))
          have huniq : ∀ S ∈ sylowFinsets G 2, S = Finset.univ \ U := by
            intro S hS
            have hsub : S ⊆ Finset.univ \ U := fun x hx =>
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp (hdisj_all S hS) hx⟩
            have hSc : S.card = 4 :=
              (Finset.mem_filter.mp hS).right.left.trans (by rw [hG12, hexp2]; norm_num)
            have hUc : (Finset.univ \ U).card = 4 := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hG12, hU_card]
            exact Finset.eq_of_subset_of_card_le hsub (by rw [hSc, hUc])
          have hge1 : 1 ≤ sylowCount G 2 :=
            (sylowCount_eq_card_sylow G 2).symm ▸ Nat.card_pos_iff.mpr ⟨⟨P⟩, inferInstance⟩
          have hle1 : sylowCount G 2 ≤ 1 :=
            Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ => (huniq S₁ hS₁).trans (huniq S₂ hS₂).symm
          omega
        have hnt := hne_bot_top (by rw [hP4]; omega)
          (by rw [hP4, Nat.card_eq_fintype_card, hG12]; omega)
        exact ⟨2, Or.inl rfl, P, (sylowCount_eq_one_iff_normal P).mp hnp1, hnt.left, hnt.right⟩
    · have hnp_dvd : Nat.card (Sylow p G) ∣ q := hP_idx ▸ P.card_dvd_index
      have hnp_mod : Nat.card (Sylow p G) % p = 1 := by
        have h := card_sylow_modEq_one p G
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h
      have hnp1 : Nat.card (Sylow p G) = 1 :=
        (hq.eq_one_or_self_of_dvd _ hnp_dvd).resolve_right fun hq_eq =>
          hq.ne_one (by rwa [hq_eq, Nat.mod_eq_of_lt hgt] at hnp_mod)
      have hnt := hne_bot_top (hP_card.symm ▸ Nat.one_lt_pow two_ne_zero hp.one_lt) (by
        rw [hP_card, hp2q]
        exact lt_mul_of_one_lt_right (pow_pos hp.pos 2) hq.one_lt)
      exact ⟨p, Or.inl rfl, P, sylow_normal_of_card_one P hnp1, hnt.left, hnt.right⟩

/-- No finite group of order `p * q` or `p ^ 2 * q` (distinct primes `p, q`) is simple. -/
theorem not_isSimpleGroup_of_card_pq_or_p2q (G : Type*) [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcard : Nat.card G = p * q ∨ Nat.card G = p ^ 2 * q) :
    ¬ IsSimpleGroup G := by
  intro hsimp
  obtain ⟨_, _, P, hN_norm, hN_bot, hN_top⟩ :=
    exists_normal_sylow_of_card_pq_or_p2q G hp hq hne hcard
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with h1 | h2
  · exact hN_bot h1
  · exact hN_top h2

/-! ### 2. Group Cohomology `H^0, H^1` on `G →* AddMonoid.End A` & Noether Theorem 90 -/

private lemma end_one_apply {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (a : A) : ρ 1 a = a := by
  rw [map_one]; rfl

private lemma end_mul_apply {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (g h : G) (a : A) : ρ (g * h) a = ρ g (ρ h a) := by
  rw [map_mul]; rfl

/-- Zero-th group cohomology `H^0(G, A) = A^G` for `ρ : G →* AddMonoid.End A`
as an `AddSubgroup A`. -/
@[expose] def gmodInvariants {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) : AddSubgroup A where
  carrier := {a : A | ∀ g : G, ρ g a = a}
  zero_mem' g := map_zero (ρ g)
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  neg_mem' ha g := by rw [map_neg, ha g]

/-- Crossed homomorphisms (`1`-cocycles / derivations) `Z^1(G, A)`
for `ρ : G →* AddMonoid.End A`. -/
@[ext]
structure CrossedHom1 {G A : Type*} [Group G] [AddCommGroup A] (ρ : G →* AddMonoid.End A) where
  /-- Underlying map `G → A`. -/
  toFun : G → A
  /-- Crossed homomorphism identity `d(g * h) = d(g) + ρ g (d h)`. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g + ρ g (toFun h)

/-- Computable pointwise `AddCommGroup` structure on `CrossedHom1 ρ`. -/
instance instAddCommGroupCrossedHom1 {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) : AddCommGroup (CrossedHom1 ρ) where
  zero := ⟨fun _ => 0, fun g _ => by rw [map_zero, add_zero]⟩
  add d₁ d₂ := ⟨fun g => d₁.toFun g + d₂.toFun g, fun g h => by
    rw [d₁.map_mul', d₂.map_mul', map_add]; abel⟩
  neg d := ⟨fun g => -d.toFun g, fun g h => by rw [d.map_mul', map_neg, neg_add]⟩
  sub d₁ d₂ := ⟨fun g => d₁.toFun g - d₂.toFun g, fun g h => by
    rw [d₁.map_mul', d₂.map_mul', map_sub]; abel⟩
  nsmul n d := ⟨fun g => n • d.toFun g, fun g h => by rw [d.map_mul', map_nsmul, smul_add]⟩
  zsmul z d := ⟨fun g => z • d.toFun g, fun g h => by rw [d.map_mul', map_zsmul, smul_add]⟩
  add_assoc _ _ _ := CrossedHom1.ext (funext fun _ => add_assoc _ _ _)
  zero_add _ := CrossedHom1.ext (funext fun _ => zero_add _)
  add_zero _ := CrossedHom1.ext (funext fun _ => add_zero _)
  add_comm _ _ := CrossedHom1.ext (funext fun _ => add_comm _ _)
  nsmul_zero _ := CrossedHom1.ext (funext fun _ => zero_smul _ _)
  nsmul_succ _ _ := CrossedHom1.ext (funext fun _ => succ_nsmul _ _)
  zsmul_zero' _ := CrossedHom1.ext (funext fun _ => zero_smul _ _)
  zsmul_succ' _ _ := CrossedHom1.ext (funext fun _ => SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := CrossedHom1.ext (funext fun _ => SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := CrossedHom1.ext (funext fun _ => neg_add_cancel _)
  sub_eq_add_neg _ _ := CrossedHom1.ext (funext fun _ => sub_eq_add_neg _ _)

/-- Principal derivation (`1`-coboundary) `g ↦ ρ g a - a`. -/
@[expose] def principalDeriv1 {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (a : A) : CrossedHom1 ρ where
  toFun g := ρ g a - a
  map_mul' g h := by
    rw [map_sub, end_mul_apply]
    abel

/-- `1`-coboundary predicate `d ∈ B^1(G, A)`. -/
@[expose] def IsCoboundary1 {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (d : CrossedHom1 ρ) : Prop :=
  ∃ a : A, d = principalDeriv1 ρ a

/-- `1`-cohomology equivalence relation `d₁ - d₂ ∈ B^1(G, A)`. -/
@[expose] def IsCohomologous1 {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (d₁ d₂ : CrossedHom1 ρ) : Prop :=
  IsCoboundary1 ρ (d₁ - d₂)

/-- Vanishing predicate `H^1(G, A) = 0` (`Z^1(G, A) = B^1(G, A)`). -/
@[expose] def H1Vanishes {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) : Prop :=
  ∀ d : CrossedHom1 ρ, IsCoboundary1 ρ d

/-- Every crossed homomorphism maps `1` to `0`. -/
theorem CrossedHom1.map_one {G A : Type*} [Group G] [AddCommGroup A] {ρ : G →* AddMonoid.End A}
    (d : CrossedHom1 ρ) : d.toFun 1 = 0 := by
  have h := d.map_mul' 1 1
  rw [mul_one, end_one_apply] at h
  exact left_eq_add.mp h

/-- `IsCohomologous1 ρ` is an equivalence relation on `CrossedHom1 ρ`. -/
theorem isCohomologous1_equivalence {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) : Equivalence (IsCohomologous1 ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d
    refine ⟨0, CrossedHom1.ext (funext fun g => ?_)⟩
    change d.toFun g - d.toFun g = ρ g 0 - 0
    rw [sub_self, map_zero, sub_zero]
  · rintro d₁ d₂ ⟨a, ha⟩
    refine ⟨-a, CrossedHom1.ext (funext fun g => ?_)⟩
    have hg := congrArg (fun d : CrossedHom1 ρ => d.toFun g) ha
    change d₂.toFun g - d₁.toFun g = ρ g (-a) - (-a)
    change d₁.toFun g - d₂.toFun g = ρ g a - a at hg
    rw [map_neg]
    calc d₂.toFun g - d₁.toFun g = -(d₁.toFun g - d₂.toFun g) := by abel
      _ = -(ρ g a - a) := congrArg Neg.neg hg
      _ = -ρ g a - -a := by abel
  · rintro d₁ d₂ d₃ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, CrossedHom1.ext (funext fun g => ?_)⟩
    have h1 := congrArg (fun d : CrossedHom1 ρ => d.toFun g) ha
    have h2 := congrArg (fun d : CrossedHom1 ρ => d.toFun g) hb
    change d₁.toFun g - d₃.toFun g = ρ g (a + b) - (a + b)
    change d₁.toFun g - d₂.toFun g = ρ g a - a at h1
    change d₂.toFun g - d₃.toFun g = ρ g b - b at h2
    rw [map_add]
    calc d₁.toFun g - d₃.toFun g = (d₁.toFun g - d₂.toFun g) + (d₂.toFun g - d₃.toFun g) := by abel
      _ = (ρ g a - a) + (ρ g b - b) := by rw [h1, h2]
      _ = ρ g a + ρ g b - (a + b) := by abel

/-- Multiplicative `G`-action on `Additive Lˣ` induced by `ρ : G →* (L ≃+* L)`. -/
@[expose] def fieldUnitsAction {G L : Type*} [Group G] [Field L]
    (ρ : G →* (L ≃+* L)) : G →* AddMonoid.End (Additive Lˣ) where
  toFun g :=
    { toFun := fun x => Additive.ofMul (Units.map (ρ g).toRingHom.toMonoidHom (Additive.toMul x))
      map_zero' := by
        apply Additive.toMul.injective; apply Units.ext; exact map_one (ρ g)
      map_add' := fun x y => by
        apply Additive.toMul.injective; apply Units.ext; exact map_mul (ρ g) _ _ }
  map_one' := by
    ext x
    change ((ρ 1 ((Additive.toMul x : Lˣ) : L))) = _
    rw [map_one]; rfl
  map_mul' g h := by
    ext x
    change ((ρ (g * h) ((Additive.toMul x : Lˣ) : L))) = _
    rw [map_mul]; rfl

/-- Additive `G`-action on `L` induced by `ρ : G →* (L ≃+* L)`. -/
@[expose] def fieldAddAction {G L : Type*} [Group G] [Field L]
    (ρ : G →* (L ≃+* L)) : G →* AddMonoid.End L where
  toFun g := (ρ g).toRingHom.toAddMonoidHom
  map_one' := by ext x; change ρ 1 x = x; rw [map_one]; rfl
  map_mul' g h := by ext x; change ρ (g * h) x = ρ g (ρ h x); rw [map_mul]; rfl

private lemma dedekind_ringAut_linear_indep {ι L : Type*} [Field L]
    (s : Finset ι) (σ : ι → (L ≃+* L))
    (hinj : ∀ i ∈ s, ∀ j ∈ s, σ i = σ j → i = j)
    (c : ι → L) (hsum : ∀ x : L, (∑ i ∈ s, c i * σ i x) = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  have hmain : ∀ n : ℕ, ∀ (t : Finset ι) (d : ι → L),
      t ⊆ s → t.card = n → (∀ x : L, (∑ i ∈ t, d i * σ i x) = 0) →
      ∀ i ∈ t, d i = 0 := by
    intro n
    induction n with
    | zero =>
      intro t _ _ hcard _ i hi
      rw [Finset.card_eq_zero.mp hcard] at hi
      exact absurd hi (Finset.notMem_empty i)
    | succ k ih =>
      intro t d ht_sub hcard hd_sum i hi
      by_contra hdi
      rcases Finset.eq_empty_or_nonempty (t.erase i) with hemp | hne
      · have ht_sing : t = {i} := by
          ext j
          simp only [Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hji
            have : j ∈ t.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
            rw [hemp] at this; exact Finset.notMem_empty j this
          · rintro rfl; exact hi
        have h1 := hd_sum 1
        rw [ht_sing, Finset.sum_singleton, map_one, mul_one] at h1
        exact hdi h1
      · rcases hne with ⟨j, hj_er⟩
        have hj_ne : j ≠ i := (Finset.mem_erase.mp hj_er).left
        have hj : j ∈ t := Finset.mem_of_mem_erase hj_er
        have hσ_ne : σ j ≠ σ i := fun heq => hj_ne (hinj j (ht_sub hj) i (ht_sub hi) heq)
        have hex_y : ∃ y : L, σ j y ≠ σ i y := by
          by_contra hall; push Not at hall; exact hσ_ne (RingEquiv.ext hall)
        rcases hex_y with ⟨y, hy⟩
        let d' : ι → L := fun r => d r * (σ r y - σ i y)
        have hd'_sum : ∀ x : L, (∑ r ∈ t.erase i, d' r * σ r x) = 0 := by
          intro x
          have h1 := hd_sum (y * x)
          have h2 := congrArg (σ i y * ·) (hd_sum x)
          rw [mul_zero, Finset.mul_sum] at h2
          have hdiff : (∑ r ∈ t, d' r * σ r x) = 0 := by
            calc ∑ r ∈ t, d' r * σ r x
                = ∑ r ∈ t, (d r * σ r (y * x) - σ i y * (d r * σ r x)) :=
                  Finset.sum_congr rfl fun r _ => by dsimp only [d']; rw [map_mul]; ring
              _ = (∑ r ∈ t, d r * σ r (y * x)) - ∑ r ∈ t, σ i y * (d r * σ r x) :=
                  Finset.sum_sub_distrib _ _
              _ = 0 := by rw [h1, h2, sub_zero]
          rw [← Finset.add_sum_erase _ _ hi] at hdiff
          have hdi0 : d' i * σ i x = 0 := by dsimp only [d']; rw [sub_self, mul_zero, zero_mul]
          rwa [hdi0, zero_add] at hdiff
        have her_card : (t.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hcard]; omega
        have hd'j : d' j = 0 :=
          ih (t.erase i) d' (Finset.Subset.trans (Finset.erase_subset i t) ht_sub) her_card
            hd'_sum j hj_er
        have hdj0 : d j = 0 := (mul_eq_zero.mp hd'j).resolve_right (sub_ne_zero.mpr hy)
        have hter_sum : ∀ x : L, (∑ r ∈ t.erase j, d r * σ r x) = 0 := fun x => by
          have h := hd_sum x
          rwa [← Finset.add_sum_erase _ _ hj, hdj0, zero_mul, zero_add] at h
        have herj_card : (t.erase j).card = k := by rw [Finset.card_erase_of_mem hj, hcard]; omega
        exact hdi (ih (t.erase j) d (Finset.Subset.trans (Finset.erase_subset j t) ht_sub)
          herj_card hter_sum i (Finset.mem_erase.mpr ⟨hj_ne.symm, hi⟩))
  exact hmain s.card s c Finset.Subset.rfl rfl hsum

/-- E. Noether's general non-abelian multiplicative Theorem 90 (`H^1(G, Lˣ) = 0`, 1933) for any
finite group acting faithfully by field automorphisms. -/
theorem noether_H1_units_vanishes {G L : Type*} [Group G] [Finite G] [Field L]
    (ρ : G →* (L ≃+* L)) (hinj : Function.Injective ρ) :
    H1Vanishes (fieldUnitsAction ρ) := by
  have : Fintype G := Fintype.ofFinite G
  intro d
  let u : G → L := fun g => ((Additive.toMul (d.toFun g) : Lˣ) : L)
  have hu_ne : ∀ g : G, u g ≠ 0 := fun g => (Additive.toMul (d.toFun g)).ne_zero
  have hu_mul : ∀ g h : G, u (g * h) = u g * ρ g (u h) := fun g h =>
    congrArg (fun x : Additive Lˣ => ((Additive.toMul x : Lˣ) : L)) (d.map_mul' g h)
  have hex_y : ∃ y : L, (∑ h : G, u h * ρ h y) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu_ne 1 (dedekind_ringAut_linear_indep Finset.univ (fun g => ρ g)
      (fun _ _ _ _ heq => hinj heq) u hall 1 (Finset.mem_univ 1))
  rcases hex_y with ⟨y, hz_ne⟩
  set z : L := ∑ h : G, u h * ρ h y
  have hgz : ∀ g : G, u g * ρ g z = z := by
    intro g
    dsimp only [z]
    rw [map_sum, Finset.mul_sum]
    have hterm : ∀ h : G, u g * ρ g (u h * ρ h y) = u (g * h) * ρ (g * h) y := fun h => by
      rw [map_mul, ← mul_assoc, ← hu_mul g h, map_mul]; rfl
    rw [Finset.sum_congr rfl (fun h _ => hterm h)]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  let x : Lˣ := (Units.mk0 z hz_ne)⁻¹
  refine ⟨Additive.ofMul x, CrossedHom1.ext (funext fun g => ?_)⟩
  apply Additive.toMul.injective
  apply Units.ext
  have hR : (((Additive.toMul ((principalDeriv1 (fieldUnitsAction ρ) (Additive.ofMul x)).toFun g)) :
      Lˣ) : L) = ρ g (x : L) * (x : L)⁻¹ := by
    rw [principalDeriv1]
    dsimp only [fieldUnitsAction]
    rw [toMul_sub, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rfl
  rw [hR]
  change u g = ρ g (x : L) * (x : L)⁻¹
  have hx_val : (x : L) = z⁻¹ := rfl
  rw [hx_val, inv_inv, map_inv₀]
  have hρz_ne : ρ g z ≠ 0 := fun h0 => hz_ne ((ρ g).injective (by rw [h0, map_zero]))
  have hEq : u g * ρ g z = (ρ g z)⁻¹ * z * ρ g z := by
    rw [hgz g, mul_assoc, mul_comm z (ρ g z), ← mul_assoc, inv_mul_cancel₀ hρz_ne, one_mul]
  exact mul_right_cancel₀ hρz_ne hEq

/-- All-characteristic existence of an element of trace `1` under any faithful finite group of field
automorphisms (valid even when `char L ∣ |G|`). -/
theorem exists_trace_eq_one_of_injective_ringAut {G L : Type*} [Group G] [Fintype G] [Field L]
    (ρ : G →* (L ≃+* L)) (hinj : Function.Injective ρ) :
    ∃ θ : L, (∑ g : G, ρ g θ) = 1 := by
  have hex_y : ∃ y : L, (∑ h : G, ρ h y) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact one_ne_zero (dedekind_ringAut_linear_indep Finset.univ (fun g => ρ g)
      (fun _ _ _ _ heq => hinj heq) (fun _ => (1 : L))
      (fun x => by simpa only [one_mul] using hall x) 1 (Finset.mem_univ 1))
  rcases hex_y with ⟨y, hs_ne⟩
  set s : L := ∑ h : G, ρ h y
  have hs_inv : ∀ g : G, ρ g s = s := fun g => by
    dsimp only [s]; rw [map_sum]
    have hterm : ∀ h : G, ρ g (ρ h y) = ρ (g * h) y := fun h => by rw [map_mul]; rfl
    rw [Finset.sum_congr rfl fun h _ => hterm h]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  refine ⟨s⁻¹ * y, ?_⟩
  rw [Finset.sum_congr rfl fun g _ => by rw [map_mul, map_inv₀, hs_inv g], ← Finset.mul_sum]
  exact inv_mul_cancel₀ hs_ne

/-- All-characteristic additive Hilbert–Noether Theorem 90 (`H^1(G, L) = 0`, including
`char L ∣ |G|`). -/
theorem noether_H1_additive_vanishes {G L : Type*} [Group G] [Finite G] [Field L]
    (ρ : G →* (L ≃+* L)) (hinj : Function.Injective ρ) :
    H1Vanishes (fieldAddAction ρ) := by
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨θ, hθ⟩ := exists_trace_eq_one_of_injective_ringAut ρ hinj
  intro d
  let a : L := -∑ h : G, d.toFun h * ρ h θ
  refine ⟨a, CrossedHom1.ext (funext fun g => ?_)⟩
  change d.toFun g = ρ g a - a
  dsimp only [a]
  rw [map_neg, map_sum, sub_neg_eq_add]
  have hterm : ∀ h : G, ρ g (d.toFun h * ρ h θ) =
      (d.toFun (g * h) - d.toFun g) * ρ (g * h) θ := fun h => by
    have hsub : ρ g (d.toFun h) = d.toFun (g * h) - d.toFun g :=
      eq_sub_of_add_eq' (d.map_mul' g h).symm
    have hcomp : ρ g (ρ h θ) = ρ (g * h) θ := by rw [map_mul ρ g h]; rfl
    rw [map_mul, hsub, hcomp]
  rw [Finset.sum_congr rfl fun h _ => hterm h]
  have hsplit : (∑ h : G, (d.toFun (g * h) - d.toFun g) * ρ (g * h) θ) =
      (∑ h : G, d.toFun (g * h) * ρ (g * h) θ) - d.toFun g * ∑ h : G, ρ (g * h) θ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => sub_mul _ _ _
  have hre1 : (∑ h : G, d.toFun (g * h) * ρ (g * h) θ) = ∑ h : G, d.toFun h * ρ h θ :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hre2 : (∑ h : G, ρ (g * h) θ) = 1 :=
    (Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)).trans hθ
  rw [hsplit, hre1, hre2, mul_one]
  abel

/-! ### 3. Normalized `2`-Cocycles, Schreier Extensions, Maschke–Schur, Cyclic `H^2`, & Schur -/

/-- Normalized inhomogeneous `2`-cocycles (`Z^2(G, A)`) for `ρ : G →* AddMonoid.End A`. -/
@[ext]
structure TwoCocycle {G A : Type*} [Group G] [AddCommGroup A] (ρ : G →* AddMonoid.End A) where
  /-- Underlying `2`-cochain `G × G → A`. -/
  toFun : G → G → A
  /-- Left normalization `f(1, g) = 0`. -/
  map_one_left : ∀ g : G, toFun 1 g = 0
  /-- Right normalization `f(g, 1) = 0`. -/
  map_one_right : ∀ g : G, toFun g 1 = 0
  /-- `2`-cocycle identity `ρ g (f h k) + f g (h * k) = f (g * h) k + f g h`. -/
  cocycle_eq : ∀ g h k : G,
    ρ g (toFun h k) + toFun g (h * k) = toFun (g * h) k + toFun g h

/-- Computable pointwise `AddCommGroup` structure on `TwoCocycle ρ`. -/
instance instAddCommGroupTwoCocycle {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) : AddCommGroup (TwoCocycle ρ) where
  zero := ⟨fun _ _ => 0, fun _ => rfl, fun _ => rfl, fun g _ _ => by rw [map_zero, add_zero]⟩
  add f₁ f₂ :=
    ⟨fun g h => f₁.toFun g h + f₂.toFun g h,
      fun g => by rw [f₁.map_one_left, f₂.map_one_left, add_zero],
      fun g => by rw [f₁.map_one_right, f₂.map_one_right, add_zero],
      fun g h k => by
        rw [map_add]
        have h1 := f₁.cocycle_eq g h k
        have h2 := f₂.cocycle_eq g h k
        calc ρ g (f₁.toFun h k) + ρ g (f₂.toFun h k) + (f₁.toFun g (h * k) + f₂.toFun g (h * k))
            = (ρ g (f₁.toFun h k) + f₁.toFun g (h * k)) +
              (ρ g (f₂.toFun h k) + f₂.toFun g (h * k)) := by abel
          _ = (f₁.toFun (g * h) k + f₁.toFun g h) + (f₂.toFun (g * h) k + f₂.toFun g h) := by
              rw [h1, h2]
          _ = f₁.toFun (g * h) k + f₂.toFun (g * h) k + (f₁.toFun g h + f₂.toFun g h) := by abel⟩
  neg f :=
    ⟨fun g h => -f.toFun g h,
      fun g => by rw [f.map_one_left, neg_zero],
      fun g => by rw [f.map_one_right, neg_zero],
      fun g h k => by rw [map_neg, ← neg_add, ← neg_add, f.cocycle_eq]⟩
  sub f₁ f₂ :=
    ⟨fun g h => f₁.toFun g h - f₂.toFun g h,
      fun g => by rw [f₁.map_one_left, f₂.map_one_left, sub_zero],
      fun g => by rw [f₁.map_one_right, f₂.map_one_right, sub_zero],
      fun g h k => by
        rw [map_sub]
        have h1 := f₁.cocycle_eq g h k
        have h2 := f₂.cocycle_eq g h k
        calc ρ g (f₁.toFun h k) - ρ g (f₂.toFun h k) + (f₁.toFun g (h * k) - f₂.toFun g (h * k))
            = (ρ g (f₁.toFun h k) + f₁.toFun g (h * k)) -
              (ρ g (f₂.toFun h k) + f₂.toFun g (h * k)) := by abel
          _ = (f₁.toFun (g * h) k + f₁.toFun g h) - (f₂.toFun (g * h) k + f₂.toFun g h) := by
              rw [h1, h2]
          _ = f₁.toFun (g * h) k - f₂.toFun (g * h) k + (f₁.toFun g h - f₂.toFun g h) := by abel⟩
  nsmul n f :=
    ⟨fun g h => n • f.toFun g h,
      fun g => by rw [f.map_one_left, smul_zero],
      fun g => by rw [f.map_one_right, smul_zero],
      fun g h k => by rw [map_nsmul, ← smul_add, ← smul_add, f.cocycle_eq]⟩
  zsmul z f :=
    ⟨fun g h => z • f.toFun g h,
      fun g => by rw [f.map_one_left, smul_zero],
      fun g => by rw [f.map_one_right, smul_zero],
      fun g h k => by rw [map_zsmul, ← smul_add, ← smul_add, f.cocycle_eq]⟩
  add_assoc _ _ _ := TwoCocycle.ext (funext fun _ => funext fun _ => add_assoc _ _ _)
  zero_add _ := TwoCocycle.ext (funext fun _ => funext fun _ => zero_add _)
  add_zero _ := TwoCocycle.ext (funext fun _ => funext fun _ => add_zero _)
  add_comm _ _ := TwoCocycle.ext (funext fun _ => funext fun _ => add_comm _ _)
  nsmul_zero _ := TwoCocycle.ext (funext fun _ => funext fun _ => zero_smul _ _)
  nsmul_succ _ _ := TwoCocycle.ext (funext fun _ => funext fun _ => succ_nsmul _ _)
  zsmul_zero' _ := TwoCocycle.ext (funext fun _ => funext fun _ => zero_smul _ _)
  zsmul_succ' _ _ := TwoCocycle.ext (funext fun _ => funext fun _ => SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TwoCocycle.ext (funext fun _ => funext fun _ => SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := TwoCocycle.ext (funext fun _ => funext fun _ => neg_add_cancel _)
  sub_eq_add_neg _ _ := TwoCocycle.ext (funext fun _ => funext fun _ => sub_eq_add_neg _ _)

/-- Normalized `2`-coboundary `(g, h) ↦ ρ g (c h) - c (g * h) + c g` for `c 1 = 0`. -/
@[expose] def coboundary2 {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (c : G → A) (hc : c 1 = 0) : TwoCocycle ρ where
  toFun g h := ρ g (c h) - c (g * h) + c g
  map_one_left g := by rw [end_one_apply, one_mul, hc, sub_self, add_zero]
  map_one_right g := by rw [hc, map_zero, mul_one, zero_sub, neg_add_cancel]
  cocycle_eq g h k := by
    rw [map_add, map_sub, ← end_mul_apply, mul_assoc]
    abel

/-- `2`-coboundary predicate `f ∈ B^2(G, A)`. -/
@[expose] def IsCoboundary2 {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) : Prop :=
  ∃ (c : G → A) (hc : c 1 = 0), f = coboundary2 ρ c hc

/-- `2`-cohomology equivalence relation `f₁ - f₂ ∈ B^2(G, A)`. -/
@[expose] def IsCohomologous2 {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f₁ f₂ : TwoCocycle ρ) : Prop :=
  IsCoboundary2 ρ (f₁ - f₂)

/-- Vanishing predicate `H^2(G, A) = 0` (`Z^2(G, A) = B^2(G, A)`). -/
@[expose] def H2Vanishes {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) : Prop :=
  ∀ f : TwoCocycle ρ, IsCoboundary2 ρ f

/-- `IsCohomologous2 ρ` is an equivalence relation on `TwoCocycle ρ`. -/
theorem isCohomologous2_equivalence {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) : Equivalence (IsCohomologous2 ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    refine ⟨fun _ => 0, rfl, TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
    change f.toFun g h - f.toFun g h = ρ g 0 - 0 + 0
    rw [sub_self, map_zero, sub_zero, add_zero]
  · rintro f₁ f₂ ⟨c, hc, hEq⟩
    refine ⟨fun g => -c g, by dsimp only; rw [hc, neg_zero],
      TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
    have hgh := congrArg (fun f : TwoCocycle ρ => f.toFun g h) hEq
    change f₂.toFun g h - f₁.toFun g h = ρ g (-c h) - (-c (g * h)) + (-c g)
    change f₁.toFun g h - f₂.toFun g h = ρ g (c h) - c (g * h) + c g at hgh
    rw [map_neg]
    have hneg := congrArg Neg.neg hgh
    calc f₂.toFun g h - f₁.toFun g h = -(f₁.toFun g h - f₂.toFun g h) := by abel
      _ = -(ρ g (c h) - c (g * h) + c g) := hneg
      _ = -ρ g (c h) - -c (g * h) + -c g := by abel
  · rintro f₁ f₂ f₃ ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
    refine ⟨fun g => c₁ g + c₂ g, by dsimp only; rw [hc₁, hc₂, add_zero],
      TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
    have hgh1 := congrArg (fun f : TwoCocycle ρ => f.toFun g h) h1
    have hgh2 := congrArg (fun f : TwoCocycle ρ => f.toFun g h) h2
    change f₁.toFun g h - f₃.toFun g h =
      ρ g (c₁ h + c₂ h) - (c₁ (g * h) + c₂ (g * h)) + (c₁ g + c₂ g)
    change f₁.toFun g h - f₂.toFun g h = ρ g (c₁ h) - c₁ (g * h) + c₁ g at hgh1
    change f₂.toFun g h - f₃.toFun g h = ρ g (c₂ h) - c₂ (g * h) + c₂ g at hgh2
    rw [map_add]
    calc f₁.toFun g h - f₃.toFun g h
        = (f₁.toFun g h - f₂.toFun g h) + (f₂.toFun g h - f₃.toFun g h) := by abel
      _ = (ρ g (c₁ h) - c₁ (g * h) + c₁ g) + (ρ g (c₂ h) - c₂ (g * h) + c₂ g) := by rw [hgh1, hgh2]
      _ = ρ g (c₁ h) + ρ g (c₂ h) - (c₁ (g * h) + c₂ (g * h)) + (c₁ g + c₂ g) := by abel

/-- O. Schreier's factor-set group extension carrier (1926, zero `Prod` diamond). -/
@[ext]
structure SchreierExt {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (_f : TwoCocycle ρ) where
  /-- Kernel coordinate in `A`. -/
  coeff : A
  /-- Quotient coordinate in `G`. -/
  base : G
  deriving DecidableEq

/-- Computable `Group` structure on O. Schreier's extension carrier `SchreierExt ρ f`. -/
instance instGroupSchreierExt {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) : Group (SchreierExt ρ f) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.coeff + ρ x.base y.coeff + f.toFun x.base y.base, x.base * y.base⟩
  inv x := ⟨-ρ x.base⁻¹ (x.coeff + f.toFun x.base x.base⁻¹), x.base⁻¹⟩
  mul_assoc x y z := by
    apply SchreierExt.ext
    · change x.coeff + ρ x.base y.coeff + f.toFun x.base y.base +
          ρ (x.base * y.base) z.coeff + f.toFun (x.base * y.base) z.base =
        x.coeff + ρ x.base (y.coeff + ρ y.base z.coeff + f.toFun y.base z.base) +
          f.toFun x.base (y.base * z.base)
      rw [map_add, map_add, end_mul_apply]
      have hc := f.cocycle_eq x.base y.base z.base
      calc x.coeff + ρ x.base y.coeff + f.toFun x.base y.base +
              ρ x.base (ρ y.base z.coeff) + f.toFun (x.base * y.base) z.base
          = x.coeff + ρ x.base y.coeff + ρ x.base (ρ y.base z.coeff) +
            (f.toFun (x.base * y.base) z.base + f.toFun x.base y.base) := by abel
        _ = x.coeff + ρ x.base y.coeff + ρ x.base (ρ y.base z.coeff) +
            (ρ x.base (f.toFun y.base z.base) + f.toFun x.base (y.base * z.base)) := by rw [← hc]
        _ = x.coeff + (ρ x.base y.coeff + ρ x.base (ρ y.base z.coeff) +
            ρ x.base (f.toFun y.base z.base)) + f.toFun x.base (y.base * z.base) := by abel
    · exact mul_assoc x.base y.base z.base
  one_mul x := by
    apply SchreierExt.ext
    · change 0 + ρ 1 x.coeff + f.toFun 1 x.base = x.coeff
      rw [end_one_apply, f.map_one_left, zero_add, add_zero]
    · exact one_mul x.base
  mul_one x := by
    apply SchreierExt.ext
    · change x.coeff + ρ x.base 0 + f.toFun x.base 1 = x.coeff
      rw [map_zero, f.map_one_right, add_zero, add_zero]
    · exact mul_one x.base
  inv_mul_cancel x := by
    apply SchreierExt.ext
    · change -ρ x.base⁻¹ (x.coeff + f.toFun x.base x.base⁻¹) + ρ x.base⁻¹ x.coeff +
          f.toFun x.base⁻¹ x.base = 0
      have hsymm : ρ x.base⁻¹ (f.toFun x.base x.base⁻¹) = f.toFun x.base⁻¹ x.base := by
        have hc := f.cocycle_eq x.base⁻¹ x.base x.base⁻¹
        rwa [mul_inv_cancel, inv_mul_cancel, f.map_one_right, f.map_one_left, add_zero,
          zero_add] at hc
      rw [map_add, hsymm]
      abel
    · exact inv_mul_cancel x.base

/-- Computable `Fintype` structure on `SchreierExt ρ f` via `Fintype.ofEquiv (A × G)`. -/
instance instFintypeSchreierExt {G A : Type*} [Group G] [Fintype G]
    [AddCommGroup A] [Fintype A] (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    Fintype (SchreierExt ρ f) :=
  Fintype.ofEquiv (A × G)
    ⟨fun p => ⟨p.fst, p.snd⟩, fun x => (x.coeff, x.base), fun _ => rfl, fun _ => rfl⟩

/-- Canonical kernel inclusion `Multiplicative A →* SchreierExt ρ f`. -/
@[expose] def schreierInl {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) : Multiplicative A →* SchreierExt ρ f where
  toFun a := ⟨Multiplicative.toAdd a, 1⟩
  map_one' := rfl
  map_mul' a b := by
    apply SchreierExt.ext
    · change Multiplicative.toAdd a + Multiplicative.toAdd b =
        Multiplicative.toAdd a + ρ 1 (Multiplicative.toAdd b) + f.toFun 1 1
      rw [end_one_apply, f.map_one_left, add_zero]
    · exact (mul_one 1).symm

/-- Canonical quotient projection `SchreierExt ρ f →* G`. -/
@[expose] def schreierProj {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) : SchreierExt ρ f →* G where
  toFun x := x.base
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `schreierInl ρ f` is injective. -/
theorem schreierInl_injective {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) : Function.Injective (schreierInl ρ f) :=
  fun _ _ hab => Multiplicative.toAdd.injective (congrArg SchreierExt.coeff hab)

/-- `schreierProj ρ f` is surjective. -/
theorem schreierProj_surjective {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) : Function.Surjective (schreierProj ρ f) :=
  fun g => ⟨⟨0, g⟩, rfl⟩

/-- Exactness at the middle of `1 → Multiplicative A → SchreierExt ρ f → G → 1`. -/
theorem ker_schreierProj_eq_range_schreierInl {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    (schreierProj ρ f).ker = (schreierInl ρ f).range := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
  exact ⟨fun hx => ⟨Multiplicative.ofAdd x.coeff, SchreierExt.ext rfl hx.symm⟩,
    by rintro ⟨a, rfl⟩; rfl⟩

/-- Conjugation by `⟨0, g⟩` in `SchreierExt ρ f` realizes the `G`-action `ρ g` on `A`. -/
theorem schreierExt_conj_inl {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) (g : G) (a : A) :
    (⟨0, g⟩ : SchreierExt ρ f) * ⟨a, 1⟩ * (⟨0, g⟩ : SchreierExt ρ f)⁻¹ = ⟨ρ g a, 1⟩ := by
  apply SchreierExt.ext
  · change 0 + ρ g a + f.toFun g 1 +
        ρ (g * 1) (-ρ g⁻¹ (0 + f.toFun g g⁻¹)) + f.toFun (g * 1) g⁻¹ = ρ g a
    rw [mul_one, f.map_one_right, zero_add, add_zero, zero_add, map_neg, ← end_mul_apply,
      mul_inv_cancel, end_one_apply]
    abel
  · change g * 1 * g⁻¹ = 1
    group

/-- O. Schreier's (1926) extension equivalence theorem: two factor-set extensions
`SchreierExt ρ f₁` and `SchreierExt ρ f₂` are equivalent over `A` and `G` iff `f₁` and `f₂` are
cohomologous. -/
theorem schreierExt_iso_iff_isCohomologous2 {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f₁ f₂ : TwoCocycle ρ) :
    (∃ φ : SchreierExt ρ f₁ ≃* SchreierExt ρ f₂,
      (∀ a : Multiplicative A, φ (schreierInl ρ f₁ a) = schreierInl ρ f₂ a) ∧
        ∀ x : SchreierExt ρ f₁, schreierProj ρ f₂ (φ x) = schreierProj ρ f₁ x) ↔
      IsCohomologous2 ρ f₁ f₂ := by
  constructor
  · rintro ⟨φ, hφ_inl, hφ_proj⟩
    let c : G → A := fun g => (φ ⟨0, g⟩).coeff
    have hc1 : c 1 = 0 := congrArg SchreierExt.coeff (map_one φ)
    have hφ_eq : ∀ (a : A) (g : G), φ ⟨a, g⟩ = ⟨a + c g, g⟩ := by
      intro a g
      have hdecomp : (⟨a, g⟩ : SchreierExt ρ f₁) =
          schreierInl ρ f₁ (Multiplicative.ofAdd a) * ⟨0, g⟩ := by
        apply SchreierExt.ext
        · change a = a + ρ 1 0 + f₁.toFun 1 g
          rw [map_zero, f₁.map_one_left, add_zero, add_zero]
        · exact (one_mul g).symm
      rw [hdecomp, map_mul, hφ_inl]
      apply SchreierExt.ext
      · change a + ρ 1 (φ ⟨0, g⟩).coeff + f₂.toFun 1 (φ ⟨0, g⟩).base = a + c g
        rw [end_one_apply, f₂.map_one_left, add_zero]
      · change 1 * (φ ⟨0, g⟩).base = g
        rw [one_mul]; exact hφ_proj ⟨0, g⟩
    refine ⟨c, hc1, TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
    have hmul := congrArg SchreierExt.coeff (map_mul φ (⟨0, g⟩ : SchreierExt ρ f₁) ⟨0, h⟩)
    have hL : (φ ((⟨0, g⟩ : SchreierExt ρ f₁) * ⟨0, h⟩)).coeff = f₁.toFun g h + c (g * h) := by
      have hprod : (⟨0, g⟩ : SchreierExt ρ f₁) * ⟨0, h⟩ = ⟨f₁.toFun g h, g * h⟩ := by
        apply SchreierExt.ext
        · change 0 + ρ g 0 + f₁.toFun g h = f₁.toFun g h
          rw [map_zero, add_zero, zero_add]
        · rfl
      rw [hprod, hφ_eq]
    have hR : (φ ⟨0, g⟩ * φ ⟨0, h⟩).coeff = c g + ρ g (c h) + f₂.toFun g h := by
      rw [hφ_eq 0 g, hφ_eq 0 h]
      change (0 + c g) + ρ g (0 + c h) + f₂.toFun g h = c g + ρ g (c h) + f₂.toFun g h
      rw [zero_add, zero_add]
    rw [hL, hR] at hmul
    change f₁.toFun g h - f₂.toFun g h = ρ g (c h) - c (g * h) + c g
    calc f₁.toFun g h - f₂.toFun g h
        = (f₁.toFun g h + c (g * h)) - c (g * h) - f₂.toFun g h := by abel
      _ = (c g + ρ g (c h) + f₂.toFun g h) - c (g * h) - f₂.toFun g h := by rw [hmul]
      _ = ρ g (c h) - c (g * h) + c g := by abel
  · rintro ⟨c, hc1, hEq⟩
    have hgh : ∀ g h : G, f₁.toFun g h - f₂.toFun g h = ρ g (c h) - c (g * h) + c g :=
      fun g h => congrArg (fun f : TwoCocycle ρ => f.toFun g h) hEq
    let φ : SchreierExt ρ f₁ ≃* SchreierExt ρ f₂ :=
      { toFun := fun x => ⟨x.coeff + c x.base, x.base⟩
        invFun := fun y => ⟨y.coeff - c y.base, y.base⟩
        left_inv := fun x => SchreierExt.ext (add_sub_cancel_right _ _) rfl
        right_inv := fun y => SchreierExt.ext (sub_add_cancel _ _) rfl
        map_mul' := fun x y => by
          apply SchreierExt.ext
          · change x.coeff + ρ x.base y.coeff + f₁.toFun x.base y.base + c (x.base * y.base) =
              (x.coeff + c x.base) + ρ x.base (y.coeff + c y.base) + f₂.toFun x.base y.base
            rw [map_add]
            have h := hgh x.base y.base
            calc x.coeff + ρ x.base y.coeff + f₁.toFun x.base y.base + c (x.base * y.base)
                = x.coeff + ρ x.base y.coeff + (f₁.toFun x.base y.base - f₂.toFun x.base y.base) +
                  f₂.toFun x.base y.base + c (x.base * y.base) := by abel
              _ = x.coeff + ρ x.base y.coeff +
                  (ρ x.base (c y.base) - c (x.base * y.base) + c x.base) +
                  f₂.toFun x.base y.base + c (x.base * y.base) := by rw [h]
              _ = x.coeff + c x.base + (ρ x.base y.coeff + ρ x.base (c y.base)) +
                  f₂.toFun x.base y.base := by abel
          · rfl }
    refine ⟨φ, fun a => SchreierExt.ext (by
      change Multiplicative.toAdd a + c 1 = Multiplicative.toAdd a; rw [hc1, add_zero]) rfl,
      fun _ => rfl⟩

/-- O. Schreier's (1926) realization theorem: every abelian group extension
`1 → Multiplicative A → E → G → 1` inducing `ρ : G →* AddMonoid.End A` is equivalent to
`SchreierExt ρ f` for some normalized `2`-cocycle `f : TwoCocycle ρ` (universe-polymorphic in
`G`, `A`, `E`). -/
theorem exists_schreierExt_iso_of_extension {G A E : Type*} [Group G] [AddCommGroup A] [Group E]
    (ρ : G →* AddMonoid.End A) (ι : Multiplicative A →* E) (π : E →* G)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π) (hker : π.ker = ι.range)
    (hact : ∀ (e : E) (a : A), e * ι (Multiplicative.ofAdd a) * e⁻¹ =
      ι (Multiplicative.ofAdd (ρ (π e) a))) :
    ∃ (f : TwoCocycle ρ) (φ : SchreierExt ρ f ≃* E),
      (∀ a : Multiplicative A, φ (schreierInl ρ f a) = ι a) ∧
        ∀ x : SchreierExt ρ f, π (φ x) = schreierProj ρ f x := by
  classical
  let σ : G → E := fun g => if g = 1 then 1 else Classical.choose (hπ_surj g)
  have hσ1 : σ 1 = 1 := by dsimp only [σ]; simp only [↓reduceIte]
  have hπσ : ∀ g : G, π (σ g) = g := fun g => by
    dsimp only [σ]; split_ifs with hg
    · rw [hg, map_one]
    · exact Classical.choose_spec (hπ_surj g)
  have hex_f : ∀ g h : G, ∃ a : A, ι (Multiplicative.ofAdd a) = σ g * σ h * (σ (g * h))⁻¹ := by
    intro g h
    have hmem_ker : σ g * σ h * (σ (g * h))⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hπσ, hπσ, hπσ, mul_inv_cancel]
    rw [hker] at hmem_ker
    rcases hmem_ker with ⟨u, hu⟩
    exact ⟨Multiplicative.toAdd u, hu⟩
  let fFun : G → G → A := fun g h => Classical.choose (hex_f g h)
  have hfFun : ∀ g h : G, ι (Multiplicative.ofAdd (fFun g h)) = σ g * σ h * (σ (g * h))⁻¹ :=
    fun g h => Classical.choose_spec (hex_f g h)
  have hfFun_mul : ∀ g h : G, σ g * σ h = ι (Multiplicative.ofAdd (fFun g h)) * σ (g * h) :=
    fun g h => by rw [hfFun g h, inv_mul_cancel_right]
  have hι_add : ∀ a b : A,
      ι (Multiplicative.ofAdd (a + b)) = ι (Multiplicative.ofAdd a) * ι (Multiplicative.ofAdd b) :=
    fun a b => by rw [ofAdd_add, map_mul]
  have hι_inj_add : ∀ a b : A,
      ι (Multiplicative.ofAdd a) = ι (Multiplicative.ofAdd b) → a = b :=
    fun _ _ h => Multiplicative.ofAdd.injective (hι_inj h)
  let f : TwoCocycle ρ :=
    { toFun := fFun
      map_one_left := fun g => hι_inj_add _ _ (by
        rw [hfFun 1 g, hσ1, one_mul, one_mul, mul_inv_cancel, ofAdd_zero, map_one])
      map_one_right := fun g => hι_inj_add _ _ (by
        rw [hfFun g 1, hσ1, mul_one, mul_one, mul_inv_cancel, ofAdd_zero, map_one])
      cocycle_eq := fun g h k => hι_inj_add _ _ (by
        have hL : σ g * (σ h * σ k) =
            ι (Multiplicative.ofAdd (ρ g (fFun h k) + fFun g (h * k))) * σ (g * (h * k)) := by
          rw [hfFun_mul h k, ← mul_assoc]
          have hconj := hact (σ g) (fFun h k)
          rw [hπσ g] at hconj
          have hcomm : σ g * ι (Multiplicative.ofAdd (fFun h k)) =
              ι (Multiplicative.ofAdd (ρ g (fFun h k))) * σ g := by
            rw [← hconj, inv_mul_cancel_right]
          rw [hcomm, mul_assoc, hfFun_mul g (h * k), ← mul_assoc, hι_add]
        have hR : (σ g * σ h) * σ k =
            ι (Multiplicative.ofAdd (fFun (g * h) k + fFun g h)) * σ (g * h * k) := by
          rw [hfFun_mul g h, mul_assoc, hfFun_mul (g * h) k, ← mul_assoc,
            add_comm (fFun (g * h) k) (fFun g h), hι_add]
        have heq := hL.symm.trans ((mul_assoc (σ g) (σ h) (σ k)).symm.trans hR)
        rw [mul_assoc g h k] at heq
        exact mul_right_cancel heq) }
  have hπ_inl : ∀ a : A, π (ι (Multiplicative.ofAdd a)) = 1 := fun a =>
    MonoidHom.mem_ker.mp (hker.symm ▸ ⟨Multiplicative.ofAdd a, rfl⟩)
  have hex_inv : ∀ e : E, ∃ a : A, e = ι (Multiplicative.ofAdd a) * σ (π e) := by
    intro e
    have hmem_ker : e * (σ (π e))⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hπσ, mul_inv_cancel]
    rw [hker] at hmem_ker
    rcases hmem_ker with ⟨u, hu⟩
    exact ⟨Multiplicative.toAdd u, by rw [ofAdd_toAdd, hu, inv_mul_cancel_right]⟩
  let φ : SchreierExt ρ f ≃* E :=
    { toFun := fun x => ι (Multiplicative.ofAdd x.coeff) * σ x.base
      invFun := fun e => ⟨Classical.choose (hex_inv e), π e⟩
      left_inv := fun x => by
        set e : E := ι (Multiplicative.ofAdd x.coeff) * σ x.base
        have hπe : π e = x.base := by dsimp only [e]; rw [map_mul, hπ_inl, one_mul, hπσ]
        apply SchreierExt.ext
        · set a' : A := Classical.choose (hex_inv e)
          have hspec : e = ι (Multiplicative.ofAdd a') * σ (π e) :=
            Classical.choose_spec (hex_inv e)
          rw [hπe] at hspec
          exact hι_inj_add _ _ (mul_right_cancel hspec.symm)
        · exact hπe
      right_inv := fun e => (Classical.choose_spec (hex_inv e)).symm
      map_mul' := fun x y => by
        change ι (Multiplicative.ofAdd (x.coeff + ρ x.base y.coeff + fFun x.base y.base)) *
            σ (x.base * y.base) =
          (ι (Multiplicative.ofAdd x.coeff) * σ x.base) *
            (ι (Multiplicative.ofAdd y.coeff) * σ y.base)
        have hconj := hact (σ x.base) y.coeff
        rw [hπσ x.base] at hconj
        have hcomm : σ x.base * ι (Multiplicative.ofAdd y.coeff) =
            ι (Multiplicative.ofAdd (ρ x.base y.coeff)) * σ x.base := by
          rw [← hconj, inv_mul_cancel_right]
        rw [hι_add, hι_add, mul_assoc, mul_assoc, ← hfFun_mul x.base y.base,
          ← mul_assoc (ι (Multiplicative.ofAdd (ρ x.base y.coeff))), ← hcomm]
        group }
  refine ⟨f, φ, fun a => by change ι a * σ 1 = ι a; rw [hσ1, mul_one], fun x => ?_⟩
  change π (ι (Multiplicative.ofAdd x.coeff) * σ x.base) = x.base
  rw [map_mul, hπσ, hπ_inl, one_mul]

/-- O. Schreier's (1926) splitting criterion: `SchreierExt ρ f` admits a group-homomorphism section
iff `f` is cohomologous to `0`. -/
theorem isCohomologous2_zero_iff_exists_section {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    IsCohomologous2 ρ f 0 ↔
      ∃ s : G →* SchreierExt ρ f, ∀ g : G, schreierProj ρ f (s g) = g := by
  constructor
  · rintro ⟨c, hc1, hEq⟩
    have hgh : ∀ g h : G, f.toFun g h = ρ g (c h) - c (g * h) + c g := fun g h => by
      have h' := congrArg (fun k : TwoCocycle ρ => k.toFun g h) hEq
      change f.toFun g h - 0 = ρ g (c h) - c (g * h) + c g at h'
      rwa [sub_zero] at h'
    refine ⟨{ toFun := fun g => ⟨-c g, g⟩
              map_one' := SchreierExt.ext (by change -c 1 = 0; rw [hc1, neg_zero]) rfl
              map_mul' := fun g h => SchreierExt.ext (by
                change -c (g * h) = -c g + ρ g (-c h) + f.toFun g h
                rw [map_neg, hgh g h]; abel) rfl }, fun _ => rfl⟩
  · rintro ⟨s, hs⟩
    let c : G → A := fun g => -(s g).coeff
    have hc1 : c 1 = 0 := by
      dsimp only [c]; rw [congrArg SchreierExt.coeff (map_one s)]; exact neg_zero
    refine ⟨c, hc1, TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
    have hmul := congrArg SchreierExt.coeff (map_mul s g h)
    have hR : (s g * s h).coeff = (s g).coeff + ρ g (s h).coeff + f.toFun g h := by
      have hbg : (s g).base = g := hs g
      have hbh : (s h).base = h := hs h
      change (s g).coeff + ρ (s g).base (s h).coeff + f.toFun (s g).base (s h).base = _
      rw [hbg, hbh]
    rw [hR] at hmul
    change f.toFun g h - 0 = ρ g (-(s h).coeff) - (-(s (g * h)).coeff) + (-(s g).coeff)
    rw [sub_zero, map_neg]
    calc f.toFun g h
        = ((s g).coeff + ρ g (s h).coeff + f.toFun g h) - ρ g (s h).coeff - (s g).coeff := by abel
      _ = (s (g * h)).coeff - ρ g (s h).coeff - (s g).coeff := by rw [← hmul]
      _ = -ρ g (s h).coeff - -(s (g * h)).coeff + -(s g).coeff := by abel

/-- Maschke–Schur `|G|`-annihilation of `H^1(G, A)`: `Fintype.card G • d` is a `1`-coboundary. -/
theorem isCoboundary1_card_smul {G A : Type*} [Group G] [Fintype G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (d : CrossedHom1 ρ) :
    IsCoboundary1 ρ (Fintype.card G • d) := by
  refine ⟨-∑ k : G, d.toFun k, CrossedHom1.ext (funext fun g => ?_)⟩
  change Fintype.card G • d.toFun g = ρ g (-∑ k : G, d.toFun k) - (-∑ k : G, d.toFun k)
  rw [map_neg, sub_neg_eq_add, map_sum]
  have hterm : ∀ k : G, ρ g (d.toFun k) = d.toFun (g * k) - d.toFun g := fun k =>
    eq_sub_of_add_eq' (d.map_mul' g k).symm
  have hre : (∑ k : G, d.toFun (g * k)) = ∑ k : G, d.toFun k :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, hre]
  abel

/-- Maschke–Schur `|G|`-annihilation of `H^2(G, A)`: `Fintype.card G • f` is a `2`-coboundary. -/
theorem isCoboundary2_card_smul {G A : Type*} [Group G] [Fintype G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    IsCoboundary2 ρ (Fintype.card G • f) := by
  let c : G → A := fun g => ∑ k : G, f.toFun g k
  have hc1 : c 1 = 0 := by dsimp only [c]; simp only [f.map_one_left, Finset.sum_const_zero]
  refine ⟨c, hc1, TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
  change Fintype.card G • f.toFun g h = ρ g (c h) - c (g * h) + c g
  dsimp only [c]
  rw [map_sum]
  have hre : (∑ k : G, f.toFun g k) = ∑ k : G, f.toFun g (h * k) :=
    (Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)).symm
  rw [hre, sub_add_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : G,
      ρ g (f.toFun h k) + f.toFun g (h * k) - f.toFun (g * h) k = f.toFun g h := fun k => by
    rw [f.cocycle_eq g h k]; abel
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_const, Finset.card_univ]

private lemma exists_zsmul_card_inv {G A : Type*} [Fintype G] [AddCommGroup A] [Fintype A]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card A)) :
    ∃ u : ℤ, ∀ x : A, u • (Fintype.card G • x) = x := by
  have hnsmul_card : ∀ x : A, Fintype.card A • x = 0 := fun x => by
    have : Fintype (Multiplicative A) := Fintype.ofEquiv A
      ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ => rfl, fun _ => rfl⟩
    have hc : Fintype.card (Multiplicative A) = Fintype.card A := Fintype.card_congr
      ⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ => rfl, fun _ => rfl⟩
    have h : (Multiplicative.ofAdd x) ^ Fintype.card A = 1 := hc ▸ pow_card_eq_one
    exact Multiplicative.ofAdd.injective (by simpa only [ofAdd_nsmul, ofAdd_zero] using h)
  have hzsmul_card : ∀ x : A, (Fintype.card A : ℤ) • x = 0 := fun x => by
    rw [natCast_zsmul]; exact hnsmul_card x
  have hbez := Nat.gcd_eq_gcd_ab (Fintype.card G) (Fintype.card A)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨Nat.gcdA (Fintype.card G) (Fintype.card A), fun x => ?_⟩
  rw [← natCast_zsmul, ← mul_smul]
  have hEq : Nat.gcdA (Fintype.card G) (Fintype.card A) * (Fintype.card G : ℤ) =
      1 + (-(Nat.gcdB (Fintype.card G) (Fintype.card A))) * (Fintype.card A : ℤ) := by linarith
  rw [hEq, add_smul, one_smul, mul_smul, hzsmul_card, smul_zero, add_zero]

/-- Coprime vanishing of `H^1(G, A)`: `Nat.Coprime |G| |A| → H^1(G, A) = 0`. -/
theorem h1Vanishes_of_coprime_card {G A : Type*} [Group G] [Fintype G] [AddCommGroup A]
    [Fintype A] (ρ : G →* AddMonoid.End A) (hcop : Nat.Coprime (Fintype.card G) (Fintype.card A)) :
    H1Vanishes ρ := by
  obtain ⟨u, hu⟩ := exists_zsmul_card_inv (G := G) (A := A) hcop
  intro d
  obtain ⟨a, ha⟩ := isCoboundary1_card_smul ρ d
  refine ⟨u • a, CrossedHom1.ext (funext fun g => ?_)⟩
  have hg := congrArg (fun k : CrossedHom1 ρ => u • k.toFun g) ha
  change u • (Fintype.card G • d.toFun g) = u • (ρ g a - a) at hg
  rwa [hu, smul_sub, ← map_zsmul] at hg

/-- Coprime vanishing of `H^2(G, A)`: `Nat.Coprime |G| |A| → H^2(G, A) = 0`. -/
theorem h2Vanishes_of_coprime_card {G A : Type*} [Group G] [Fintype G] [AddCommGroup A]
    [Fintype A] (ρ : G →* AddMonoid.End A) (hcop : Nat.Coprime (Fintype.card G) (Fintype.card A)) :
    H2Vanishes ρ := by
  obtain ⟨u, hu⟩ := exists_zsmul_card_inv (G := G) (A := A) hcop
  intro f
  obtain ⟨c, hc1, hEq⟩ := isCoboundary2_card_smul ρ f
  refine ⟨fun g => u • c g, by dsimp only; rw [hc1, smul_zero],
    TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
  have hgh := congrArg (fun k : TwoCocycle ρ => u • k.toFun g h) hEq
  change u • (Fintype.card G • f.toFun g h) = u • (ρ g (c h) - c (g * h) + c g) at hgh
  rwa [hu, smul_add, smul_sub, ← map_zsmul] at hgh

/-- Coprime abelian Schur–Zassenhaus splitting for Schreier factor-set extensions. -/
theorem exists_section_schreierExt_of_coprime_card {G A : Type*} [Group G] [Fintype G]
    [AddCommGroup A] [Fintype A] (ρ : G →* AddMonoid.End A)
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card A)) (f : TwoCocycle ρ) :
    ∃ s : G →* SchreierExt ρ f, ∀ g : G, schreierProj ρ f (s g) = g := by
  obtain ⟨c, hc1, hEq⟩ := h2Vanishes_of_coprime_card ρ hcop f
  exact (isCohomologous2_zero_iff_exists_section ρ f).mp ⟨c, hc1, by rwa [sub_zero]⟩

/-- Standard cyclic `2`-cocycle associated to an invariant `a ∈ A^G` for
`G = Multiplicative (ZMod n)`. -/
@[expose] def cyclicStdCocycle {n : ℕ} {A : Type*} [AddCommGroup A] [NeZero n]
    (ρ : Multiplicative (ZMod n) →* AddMonoid.End A) (a : A) (ha : a ∈ gmodInvariants ρ) :
    TwoCocycle ρ where
  toFun g h := if (Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val < n then 0 else a
  map_one_left g := by
    have hg : (Multiplicative.toAdd g).val < n := ZMod.val_lt _
    have h0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod n))).val = 0 := ZMod.val_zero
    simp only [h0, zero_add, hg, ↓reduceIte]
  map_one_right g := by
    have hg : (Multiplicative.toAdd g).val < n := ZMod.val_lt _
    have h0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod n))).val = 0 := ZMod.val_zero
    simp only [h0, add_zero, hg, ↓reduceIte]
  cocycle_eq g h k := by
    set x := Multiplicative.toAdd g
    set y := Multiplicative.toAdd h
    set z := Multiplicative.toAdd k
    have hx : x.val < n := ZMod.val_lt x
    have hy : y.val < n := ZMod.val_lt y
    have hz : z.val < n := ZMod.val_lt z
    have hxy_val : (x + y).val = (x.val + y.val) % n := ZMod.val_add x y
    have hyz_val : (y + z).val = (y.val + z.val) % n := ZMod.val_add y z
    change ρ g (if y.val + z.val < n then 0 else a) +
        (if x.val + (y + z).val < n then 0 else a) =
      (if (x + y).val + z.val < n then 0 else a) + (if x.val + y.val < n then 0 else a)
    have hga : ρ g a = a := ha g
    by_cases hxy : x.val + y.val < n <;> by_cases hyz : y.val + z.val < n
    · rw [show (x + y).val = x.val + y.val by rw [hxy_val, Nat.mod_eq_of_lt hxy],
        show (y + z).val = y.val + z.val by rw [hyz_val, Nat.mod_eq_of_lt hyz]]
      simp only [hxy, hyz, ↓reduceIte, map_zero]
      split_ifs <;> first | (abel; done) | (exfalso; omega)
    · rw [show (x + y).val = x.val + y.val by rw [hxy_val, Nat.mod_eq_of_lt hxy],
        show (y + z).val = y.val + z.val - n by
          rw [hyz_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
      simp only [hxy, hyz, ↓reduceIte, hga]
      split_ifs <;> first | (abel; done) | (exfalso; omega)
    · rw [show (x + y).val = x.val + y.val - n by
          rw [hxy_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
        show (y + z).val = y.val + z.val by rw [hyz_val, Nat.mod_eq_of_lt hyz]]
      simp only [hxy, hyz, ↓reduceIte, map_zero]
      split_ifs <;> first | (abel; done) | (exfalso; omega)
    · rw [show (x + y).val = x.val + y.val - n by
          rw [hxy_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
        show (y + z).val = y.val + z.val - n by
          rw [hyz_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
      simp only [hxy, hyz, ↓reduceIte, hga]
      split_ifs <;> first | (abel; done) | (exfalso; omega)

/-- Every `2`-cocycle on `Multiplicative (ZMod n)` is cohomologous to the standard cyclic cocycle
of its norm sum `∑ k < n, f(k, 1) ∈ A^G`. -/
theorem exists_isCohomologous2_cyclicStdCocycle {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]
    (ρ : Multiplicative (ZMod n) →* AddMonoid.End A) (f : TwoCocycle ρ) :
    ∃ ha : (∑ k ∈ Finset.range n,
        f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)) ∈ gmodInvariants ρ,
      IsCohomologous2 ρ f (cyclicStdCocycle ρ _ ha) := by
  have hof_add : ∀ x y : ZMod n,
      Multiplicative.ofAdd (x + y) = Multiplicative.ofAdd x * Multiplicative.ofAdd y :=
    fun _ _ => ofAdd_add _ _
  set af : A := ∑ k ∈ Finset.range n,
    f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)
  have hact1 : ρ (Multiplicative.ofAdd (1 : ZMod n)) af = af := by
    dsimp only [af]; rw [map_sum]
    have hterm : ∀ k : ℕ,
        ρ (Multiplicative.ofAdd (1 : ZMod n))
          (f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)) =
        f.toFun (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n)) (Multiplicative.ofAdd 1) +
          (f.toFun (Multiplicative.ofAdd (1 : ZMod n)) (Multiplicative.ofAdd (k : ZMod n)) -
           f.toFun (Multiplicative.ofAdd (1 : ZMod n))
             (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n))) := by
      intro k
      have hc := f.cocycle_eq (Multiplicative.ofAdd (1 : ZMod n))
        (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)
      have h1 : Multiplicative.ofAdd (1 : ZMod n) * Multiplicative.ofAdd (k : ZMod n) =
          Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n) := by
        rw [← hof_add, Nat.cast_add, Nat.cast_one, add_comm]
      have h2 : Multiplicative.ofAdd (k : ZMod n) * Multiplicative.ofAdd (1 : ZMod n) =
          Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n) := by
        rw [← hof_add, Nat.cast_add, Nat.cast_one]
      rw [h1, h2] at hc
      calc ρ (Multiplicative.ofAdd (1 : ZMod n))
            (f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1))
          = (ρ (Multiplicative.ofAdd (1 : ZMod n))
              (f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)) +
              f.toFun (Multiplicative.ofAdd 1) (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n))) -
            f.toFun (Multiplicative.ofAdd 1) (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n)) := by
            abel
        _ = (f.toFun (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n)) (Multiplicative.ofAdd 1) +
              f.toFun (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (k : ZMod n))) -
            f.toFun (Multiplicative.ofAdd 1) (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n)) := by
            rw [hc]
        _ = _ := by abel
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
    have htel :
        (∑ k ∈ Finset.range n,
          (f.toFun (Multiplicative.ofAdd (1 : ZMod n)) (Multiplicative.ofAdd (k : ZMod n)) -
           f.toFun (Multiplicative.ofAdd (1 : ZMod n))
             (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n)))) = 0 := by
      rw [Finset.sum_range_sub'
        (fun k => f.toFun (Multiplicative.ofAdd (1 : ZMod n))
          (Multiplicative.ofAdd (k : ZMod n))) n]
      simp only [Nat.cast_zero, ZMod.natCast_self, sub_self]
    have hshift :
        (∑ k ∈ Finset.range n,
          f.toFun (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n)) (Multiplicative.ofAdd 1)) =
        ∑ k ∈ Finset.range n,
          f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1) := by
      have h1 := Finset.sum_range_succ'
        (fun k => f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)) n
      have h2 := Finset.sum_range_succ
        (fun k => f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)) n
      have h0n :
          f.toFun (Multiplicative.ofAdd ((n : ℕ) : ZMod n)) (Multiplicative.ofAdd 1) =
          f.toFun (Multiplicative.ofAdd ((0 : ℕ) : ZMod n)) (Multiplicative.ofAdd 1) := by
        simp only [ZMod.natCast_self, Nat.cast_zero]
      rw [h0n] at h2
      exact add_right_cancel (h1.symm.trans h2)
    rw [htel, add_zero, hshift]
  have ha : af ∈ gmodInvariants ρ := by
    intro g
    have hnat : ∀ k : ℕ, ρ (Multiplicative.ofAdd (k : ZMod n)) af = af := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero, ofAdd_zero, end_one_apply]
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, add_comm, hof_add, end_mul_apply, ih, hact1]
    have hg : g = Multiplicative.ofAdd ((Multiplicative.toAdd g).val : ZMod n) := by
      rw [ZMod.natCast_zmod_val]; rfl
    rw [hg]; exact hnat (Multiplicative.toAdd g).val
  refine ⟨ha, ?_⟩
  let c : Multiplicative (ZMod n) → A := fun g =>
    ∑ j ∈ Finset.range (Multiplicative.toAdd g).val,
      f.toFun (Multiplicative.ofAdd (j : ZMod n)) (Multiplicative.ofAdd 1)
  have hc1 : c 1 = 0 := by
    dsimp only [c]
    have h0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod n))).val = 0 := ZMod.val_zero
    rw [h0, Finset.range_zero, Finset.sum_empty]
  let gCoc : TwoCocycle ρ := f + coboundary2 ρ c hc1
  have hgCoc_one : ∀ x : ZMod n,
      gCoc.toFun (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1) =
        if x.val + 1 < n then 0 else af := by
    intro x
    change f.toFun (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1) +
      (ρ (Multiplicative.ofAdd x) (c (Multiplicative.ofAdd 1)) -
        c (Multiplicative.ofAdd x * Multiplicative.ofAdd 1) + c (Multiplicative.ofAdd x)) = _
    have hc_at_1 : c (Multiplicative.ofAdd 1) = 0 := by
      dsimp only [c]
      by_cases hn1 : n = 1
      · subst hn1
        have hv : (1 : ZMod 1).val = 0 :=
          (ZMod.val_eq_zero (1 : ZMod 1)).mpr (Subsingleton.elim _ _)
        change ∑ j ∈ Finset.range (1 : ZMod 1).val, _ = 0
        rw [hv, Finset.range_zero, Finset.sum_empty]
      · have hv : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
        change ∑ j ∈ Finset.range (1 : ZMod n).val, _ = 0
        rw [hv, Finset.sum_range_one, Nat.cast_zero, ofAdd_zero, f.map_one_left]
    rw [hc_at_1, map_zero, zero_sub, ← hof_add]
    have hx_lt : x.val < n := ZMod.val_lt x
    split_ifs with hlt
    · have hval : (x + 1).val = x.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt hlt]
      have hcx1 : c (Multiplicative.ofAdd (x + 1)) =
          c (Multiplicative.ofAdd x) +
            f.toFun (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1) := by
        change ∑ j ∈ Finset.range (x + 1).val, _ = (∑ j ∈ Finset.range x.val, _) + _
        rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val]
      rw [hcx1]; abel
    · have hx1_zero : x + 1 = 0 := by
        have : ((x.val + 1 : ℕ) : ZMod n) = 0 := by
          rw [show x.val + 1 = n by omega, ZMod.natCast_self]
        rwa [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at this
      have hcx1 : c (Multiplicative.ofAdd (x + 1)) = 0 := by rw [hx1_zero, ofAdd_zero]; exact hc1
      have hsum_full :
          c (Multiplicative.ofAdd x) +
            f.toFun (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1) = af := by
        change (∑ j ∈ Finset.range x.val, _) +
          f.toFun (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1) = _
        have hrange : Finset.range n = Finset.range (x.val + 1) := congrArg Finset.range (by omega)
        conv_rhs => dsimp only [af]; rw [hrange, Finset.sum_range_succ]
        rw [ZMod.natCast_zmod_val]
      rw [hcx1]
      calc f.toFun (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1) +
            (-0 + c (Multiplicative.ofAdd x))
          = c (Multiplicative.ofAdd x) +
            f.toFun (Multiplicative.ofAdd x) (Multiplicative.ofAdd 1) := by abel
        _ = af := hsum_full
  have hgCoc_eq : gCoc = cyclicStdCocycle ρ af ha := by
    have hby_val : ∀ (m : ℕ), m < n → ∀ (x : ZMod n),
        gCoc.toFun (Multiplicative.ofAdd x) (Multiplicative.ofAdd (m : ZMod n)) =
          if x.val + m < n then 0 else af := by
      intro m
      induction m with
      | zero =>
        intro _ x
        have hx : x.val < n := ZMod.val_lt x
        rw [Nat.cast_zero, ofAdd_zero, gCoc.map_one_right, add_zero]
        simp only [hx, ↓reduceIte]
      | succ k ih =>
        intro hk1 x
        have hk : k < n := by omega
        have hx : x.val < n := ZMod.val_lt x
        have hc := gCoc.cocycle_eq (Multiplicative.ofAdd x)
          (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)
        have h1 : Multiplicative.ofAdd (k : ZMod n) * Multiplicative.ofAdd (1 : ZMod n) =
            Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n) := by
          rw [← hof_add, Nat.cast_add, Nat.cast_one]
        have h2 : Multiplicative.ofAdd x * Multiplicative.ofAdd (k : ZMod n) =
            Multiplicative.ofAdd (x + (k : ZMod n)) := (hof_add x (k : ZMod n)).symm
        rw [h1, h2] at hc
        have hk_val : ((k : ZMod n)).val = k := ZMod.val_natCast_of_lt hk
        have hgk1 :
            gCoc.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1) = 0 := by
          rw [hgCoc_one, hk_val]; simp only [hk1, ↓reduceIte]
        rw [hgk1, map_zero, zero_add] at hc
        rw [hc, hgCoc_one (x + (k : ZMod n)), ih hk x]
        have hxk_val : (x + (k : ZMod n)).val = (x.val + k) % n := by rw [ZMod.val_add, hk_val]
        have hxk_eq : (x + (k : ZMod n)).val =
            if x.val + k < n then x.val + k else x.val + k - n := by
          split_ifs with hlt
          · rw [hxk_val, Nat.mod_eq_of_lt hlt]
          · rw [hxk_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hxk_eq]
        split_ifs <;> first | (abel; done) | (exfalso; omega)
    refine TwoCocycle.ext (funext fun g => funext fun h => ?_)
    set x := Multiplicative.toAdd g
    set y := Multiplicative.toAdd h
    have hh_eq : h = Multiplicative.ofAdd (y.val : ZMod n) := by rw [ZMod.natCast_zmod_val]; rfl
    conv_lhs => rw [show g = Multiplicative.ofAdd x from rfl, hh_eq]
    rw [hby_val y.val (ZMod.val_lt y) x]
    rfl
  refine ⟨fun g => -c g, by dsimp only; rw [hc1, neg_zero],
    TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
  have hgh := congrArg (fun k : TwoCocycle ρ => k.toFun g h) hgCoc_eq
  change f.toFun g h + (ρ g (c h) - c (g * h) + c g) = (cyclicStdCocycle ρ af ha).toFun g h at hgh
  change f.toFun g h - (cyclicStdCocycle ρ af ha).toFun g h = ρ g (-c h) - (-c (g * h)) + (-c g)
  rw [map_neg]
  calc f.toFun g h - (cyclicStdCocycle ρ af ha).toFun g h
      = f.toFun g h - (f.toFun g h + (ρ g (c h) - c (g * h) + c g)) := by rw [← hgh]
    _ = -ρ g (c h) - -c (g * h) + -c g := by abel

/-- Kernel of the cyclic `H^2` map: `cyclicStdCocycle ρ a ha` is a coboundary iff `a` lies in the
image of the norm operator `b ↦ ∑ k < n, ρ(k)(b)`. -/
theorem isCoboundary2_cyclicStdCocycle_iff {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]
    (ρ : Multiplicative (ZMod n) →* AddMonoid.End A) (a : A) (ha : a ∈ gmodInvariants ρ) :
    IsCoboundary2 ρ (cyclicStdCocycle ρ a ha) ↔
      ∃ b : A, a = ∑ k ∈ Finset.range n, ρ (Multiplicative.ofAdd (k : ZMod n)) b := by
  have hn_pos : 0 < n := NeZero.pos n
  have hof_add : ∀ x y : ZMod n,
      Multiplicative.ofAdd (x + y) = Multiplicative.ofAdd x * Multiplicative.ofAdd y :=
    fun _ _ => ofAdd_add _ _
  constructor
  · rintro ⟨c, hc1, hEq⟩
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨a, by
        simp only [Finset.sum_range_one, Nat.cast_zero, ofAdd_zero, end_one_apply]⟩
    · refine ⟨c (Multiplicative.ofAdd 1), ?_⟩
      have hterm : ∀ k ∈ Finset.range n,
          (cyclicStdCocycle ρ a ha).toFun (Multiplicative.ofAdd (k : ZMod n))
            (Multiplicative.ofAdd 1) =
          ρ (Multiplicative.ofAdd (k : ZMod n)) (c (Multiplicative.ofAdd 1)) +
            (c (Multiplicative.ofAdd (k : ZMod n)) -
             c (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n))) := by
        intro k _
        have h := congrArg (fun f : TwoCocycle ρ =>
          f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)) hEq
        change _ = ρ (Multiplicative.ofAdd (k : ZMod n)) (c (Multiplicative.ofAdd 1)) -
            c (Multiplicative.ofAdd (k : ZMod n) * Multiplicative.ofAdd 1) +
            c (Multiplicative.ofAdd (k : ZMod n)) at h
        have hmul : Multiplicative.ofAdd (k : ZMod n) * Multiplicative.ofAdd (1 : ZMod n) =
            Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n) := by
          rw [← hof_add, Nat.cast_add, Nat.cast_one]
        rw [hmul] at h; rw [h]; abel
      have hsum_L :
          (∑ k ∈ Finset.range n,
            (cyclicStdCocycle ρ a ha).toFun (Multiplicative.ofAdd (k : ZMod n))
              (Multiplicative.ofAdd 1)) = a := by
        have hv1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
        have hrange_eq : Finset.range n = Finset.range ((n - 1) + 1) := by
          rw [Nat.sub_add_cancel hn_pos]
        rw [hrange_eq, Finset.sum_range_succ]
        have hrest :
            (∑ k ∈ Finset.range (n - 1),
              (cyclicStdCocycle ρ a ha).toFun (Multiplicative.ofAdd (k : ZMod n))
                (Multiplicative.ofAdd 1)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkl : k < n - 1 := Finset.mem_range.mp hk
          change (if ((k : ZMod n)).val + (1 : ZMod n).val < n then 0 else a) = 0
          rw [ZMod.val_natCast_of_lt (by omega), hv1]
          simp only [show k + 1 < n by omega, ↓reduceIte]
        rw [hrest, zero_add]
        change (if (((n - 1 : ℕ) : ZMod n)).val + (1 : ZMod n).val < n then 0 else a) = a
        rw [ZMod.val_natCast_of_lt (by omega), hv1]
        simp only [show ¬ (n - 1) + 1 < n by omega, ↓reduceIte]
      rw [← hsum_L, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have htel :
          (∑ k ∈ Finset.range n,
            (c (Multiplicative.ofAdd (k : ZMod n)) -
             c (Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod n)))) = 0 := by
        rw [Finset.sum_range_sub' (fun k => c (Multiplicative.ofAdd (k : ZMod n))) n]
        simp only [Nat.cast_zero, ZMod.natCast_self, sub_self]
      rw [htel, add_zero]
  · rintro ⟨b, rfl⟩
    let c : Multiplicative (ZMod n) → A := fun g =>
      ∑ j ∈ Finset.range (Multiplicative.toAdd g).val,
        ρ (Multiplicative.ofAdd (j : ZMod n)) b
    have hc1 : c 1 = 0 := by
      dsimp only [c]
      have h0 : (Multiplicative.toAdd (1 : Multiplicative (ZMod n))).val = 0 := ZMod.val_zero
      rw [h0, Finset.range_zero, Finset.sum_empty]
    refine ⟨c, hc1, TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
    set x := Multiplicative.toAdd g
    set y := Multiplicative.toAdd h
    have hx : x.val < n := ZMod.val_lt x
    have hy : y.val < n := ZMod.val_lt y
    change (if x.val + y.val < n then 0 else
        ∑ k ∈ Finset.range n, ρ (Multiplicative.ofAdd (k : ZMod n)) b) =
      ρ g (∑ j ∈ Finset.range y.val, ρ (Multiplicative.ofAdd (j : ZMod n)) b) -
        (∑ j ∈ Finset.range (x + y).val, ρ (Multiplicative.ofAdd (j : ZMod n)) b) +
        (∑ j ∈ Finset.range x.val, ρ (Multiplicative.ofAdd (j : ZMod n)) b)
    rw [map_sum]
    have hshift_term : ∀ j : ℕ,
        ρ g (ρ (Multiplicative.ofAdd (j : ZMod n)) b) =
        ρ (Multiplicative.ofAdd (((x.val + j : ℕ) : ZMod n))) b := fun j => by
      rw [← end_mul_apply]
      congr 1
      have hg_eq : g = Multiplicative.ofAdd (x.val : ZMod n) := by rw [ZMod.natCast_zmod_val]; rfl
      rw [hg_eq, ← hof_add, Nat.cast_add]
    rw [Finset.sum_congr rfl (fun j _ => hshift_term j)]
    have hcat :
        (∑ j ∈ Finset.range x.val, ρ (Multiplicative.ofAdd (j : ZMod n)) b) +
        (∑ j ∈ Finset.range y.val, ρ (Multiplicative.ofAdd ((x.val + j : ℕ) : ZMod n)) b) =
        ∑ k ∈ Finset.range (x.val + y.val), ρ (Multiplicative.ofAdd (k : ZMod n)) b :=
      (Finset.sum_range_add (fun k => ρ (Multiplicative.ofAdd (k : ZMod n)) b) x.val y.val).symm
    split_ifs with hlt
    · rw [show (x + y).val = x.val + y.val by rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]]
      calc (0 : A)
          = (∑ k ∈ Finset.range (x.val + y.val), ρ (Multiplicative.ofAdd (k : ZMod n)) b) -
            (∑ k ∈ Finset.range (x.val + y.val), ρ (Multiplicative.ofAdd (k : ZMod n)) b) :=
            (sub_self _).symm
        _ = _ := by rw [← hcat]; abel
    · have hval : (x + y).val = x.val + y.val - n := by
        rw [ZMod.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsplit : x.val + y.val = n + (x + y).val := by omega
      have hcat2 :
          (∑ k ∈ Finset.range (x.val + y.val), ρ (Multiplicative.ofAdd (k : ZMod n)) b) =
          (∑ k ∈ Finset.range n, ρ (Multiplicative.ofAdd (k : ZMod n)) b) +
          (∑ j ∈ Finset.range (x + y).val, ρ (Multiplicative.ofAdd (j : ZMod n)) b) := by
        rw [hsplit, Finset.sum_range_add]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_add, ZMod.natCast_self, zero_add]
      calc ∑ k ∈ Finset.range n, ρ (Multiplicative.ofAdd (k : ZMod n)) b
          = (∑ k ∈ Finset.range (x.val + y.val), ρ (Multiplicative.ofAdd (k : ZMod n)) b) -
            (∑ j ∈ Finset.range (x + y).val, ρ (Multiplicative.ofAdd (j : ZMod n)) b) := by
            rw [hcat2]; abel
        _ = _ := by rw [← hcat]; abel

/-- I. Schur's central `2`-cocycle on `V_4 = Multiplicative (ZMod 2 × ZMod 2)` over `ZMod 2`
realizing `DihedralGroup 4` (`D_8`). -/
@[expose] def schurCocycleD8 :
    TwoCocycle (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) where
  toFun u v := (Multiplicative.toAdd u).snd * (Multiplicative.toAdd v).fst
  map_one_left _ := zero_mul _
  map_one_right _ := mul_zero _
  cocycle_eq u v w := by
    change (Multiplicative.toAdd v).snd * (Multiplicative.toAdd w).fst +
        (Multiplicative.toAdd u).snd *
          ((Multiplicative.toAdd v).fst + (Multiplicative.toAdd w).fst) =
      ((Multiplicative.toAdd u).snd + (Multiplicative.toAdd v).snd) *
        (Multiplicative.toAdd w).fst +
      (Multiplicative.toAdd u).snd * (Multiplicative.toAdd v).fst
    ring

/-- I. Schur's central `2`-cocycle on `V_4 = Multiplicative (ZMod 2 × ZMod 2)` over `ZMod 2`
realizing `QuaternionGroup 2` (`Q_8`). -/
@[expose] def schurCocycleQ8 :
    TwoCocycle (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) where
  toFun u v :=
    (Multiplicative.toAdd u).fst * (Multiplicative.toAdd v).fst +
    (Multiplicative.toAdd u).fst * (Multiplicative.toAdd v).snd +
    (Multiplicative.toAdd u).snd * (Multiplicative.toAdd v).snd
  map_one_left _ := by change (0 : ZMod 2) * _ + 0 * _ + 0 * _ = 0; ring
  map_one_right _ := by change _ * (0 : ZMod 2) + _ * 0 + _ * 0 = 0; ring
  cocycle_eq u v w := by
    change ((Multiplicative.toAdd v).fst * (Multiplicative.toAdd w).fst +
        (Multiplicative.toAdd v).fst * (Multiplicative.toAdd w).snd +
        (Multiplicative.toAdd v).snd * (Multiplicative.toAdd w).snd) +
      ((Multiplicative.toAdd u).fst *
          ((Multiplicative.toAdd v).fst + (Multiplicative.toAdd w).fst) +
        (Multiplicative.toAdd u).fst *
          ((Multiplicative.toAdd v).snd + (Multiplicative.toAdd w).snd) +
        (Multiplicative.toAdd u).snd *
          ((Multiplicative.toAdd v).snd + (Multiplicative.toAdd w).snd)) =
      (((Multiplicative.toAdd u).fst + (Multiplicative.toAdd v).fst) *
          (Multiplicative.toAdd w).fst +
        ((Multiplicative.toAdd u).fst + (Multiplicative.toAdd v).fst) *
          (Multiplicative.toAdd w).snd +
        ((Multiplicative.toAdd u).snd + (Multiplicative.toAdd v).snd) *
          (Multiplicative.toAdd w).snd) +
      ((Multiplicative.toAdd u).fst * (Multiplicative.toAdd v).fst +
        (Multiplicative.toAdd u).fst * (Multiplicative.toAdd v).snd +
        (Multiplicative.toAdd u).snd * (Multiplicative.toAdd v).snd)
    ring

private lemma not_isCoboundary2_of_asym_v4
    (f : TwoCocycle (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)))
    (hasym : f.toFun (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) ≠
      f.toFun (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))) :
    ¬ IsCoboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) f := by
  rintro ⟨c, hc, hEq⟩
  have h1 := congrArg (fun g : TwoCocycle _ =>
    g.toFun (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0))) hEq
  have h2 := congrArg (fun g : TwoCocycle _ =>
    g.toFun (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))) hEq
  have hcomm : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (1, 0) =
      Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1) := by decide
  have hsym :
      (coboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) c hc).toFun
      (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) =
      (coboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) c hc).toFun
      (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) := by
    change c (Multiplicative.ofAdd (1, 0)) -
        c (Multiplicative.ofAdd (0, 1) * Multiplicative.ofAdd (1, 0)) +
        c (Multiplicative.ofAdd (0, 1)) =
      c (Multiplicative.ofAdd (0, 1)) -
        c (Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1)) +
        c (Multiplicative.ofAdd (1, 0))
    rw [hcomm]; abel
  exact hasym (h1.trans (hsym.trans h2.symm))

/-- Schur's `D_8` central `2`-cocycle is not a coboundary (the extension is non-split). -/
theorem not_isCoboundary2_schurCocycleD8 :
    ¬ IsCoboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
        schurCocycleD8 :=
  not_isCoboundary2_of_asym_v4 schurCocycleD8 (by decide)

/-- Schur's `Q_8` central `2`-cocycle is not a coboundary (the extension is non-split). -/
theorem not_isCoboundary2_schurCocycleQ8 :
    ¬ IsCoboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
        schurCocycleQ8 :=
  not_isCoboundary2_of_asym_v4 schurCocycleQ8 (by decide)

/-- Schur's `D_8` and `Q_8` central `2`-cocycles represent distinct classes in
`H^2(V_4, ZMod 2)`. -/
theorem not_isCohomologous2_schurCocycleD8_schurCocycleQ8 :
    ¬ IsCohomologous2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
      schurCocycleD8 schurCocycleQ8 := by
  rintro ⟨c, hc, hEq⟩
  have h1 := congrArg (fun f : TwoCocycle _ =>
    f.toFun (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0))) hEq
  have huu : Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (1, 0) = 1 := by
    decide
  have hdiag :
      (coboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) c hc).toFun
      (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) = 0 := by
    change c (Multiplicative.ofAdd (1, 0)) -
        c (Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (1, 0)) +
        c (Multiplicative.ofAdd (1, 0)) = 0
    rw [huu, hc, sub_zero]
    generalize c (Multiplicative.ofAdd (1, 0)) = x
    fin_cases x <;> decide
  rw [hdiag] at h1
  change schurCocycleD8.toFun (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) -
      schurCocycleQ8.toFun (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0)) = 0 at h1
  revert h1; decide

/-- Computable group isomorphism `SchreierExt 1 schurCocycleD8 ≃* DihedralGroup 4`. -/
@[expose] def schurExtD8MulEquiv :
    SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) schurCocycleD8 ≃*
      DihedralGroup 4 where
  toFun x :=
    match x.coeff, (Multiplicative.toAdd x.base).fst, (Multiplicative.toAdd x.base).snd with
    | 0, 0, 0 => DihedralGroup.r 0
    | 0, 1, 1 => DihedralGroup.r 1
    | 1, 0, 0 => DihedralGroup.r 2
    | 1, 1, 1 => DihedralGroup.r 3
    | 0, 1, 0 => DihedralGroup.sr 0
    | 0, 0, 1 => DihedralGroup.sr 1
    | 1, 1, 0 => DihedralGroup.sr 2
    | 1, 0, 1 => DihedralGroup.sr 3
  invFun
    | DihedralGroup.r 0 => ⟨0, Multiplicative.ofAdd (0, 0)⟩
    | DihedralGroup.r 1 => ⟨0, Multiplicative.ofAdd (1, 1)⟩
    | DihedralGroup.r 2 => ⟨1, Multiplicative.ofAdd (0, 0)⟩
    | DihedralGroup.r 3 => ⟨1, Multiplicative.ofAdd (1, 1)⟩
    | DihedralGroup.sr 0 => ⟨0, Multiplicative.ofAdd (1, 0)⟩
    | DihedralGroup.sr 1 => ⟨0, Multiplicative.ofAdd (0, 1)⟩
    | DihedralGroup.sr 2 => ⟨1, Multiplicative.ofAdd (1, 0)⟩
    | DihedralGroup.sr 3 => ⟨1, Multiplicative.ofAdd (0, 1)⟩
  left_inv := by
    intro ⟨c, b⟩
    have hb : b = Multiplicative.ofAdd (Multiplicative.toAdd b) := rfl
    rw [hb]
    generalize Multiplicative.toAdd b = p
    rcases p with ⟨a, d⟩
    fin_cases c <;> fin_cases a <;> fin_cases d <;> rfl
  right_inv := by
    rintro (i | i) <;> fin_cases i <;> rfl
  map_mul' := by
    intro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    have hb₁ : b₁ = Multiplicative.ofAdd (Multiplicative.toAdd b₁) := rfl
    have hb₂ : b₂ = Multiplicative.ofAdd (Multiplicative.toAdd b₂) := rfl
    rw [hb₁, hb₂]
    generalize Multiplicative.toAdd b₁ = p₁
    generalize Multiplicative.toAdd b₂ = p₂
    rcases p₁ with ⟨a₁, d₁⟩
    rcases p₂ with ⟨a₂, d₂⟩
    revert c₁ a₁ d₁ c₂ a₂ d₂
    decide

/-- Computable group isomorphism `SchreierExt 1 schurCocycleQ8 ≃* QuaternionGroup 2`. -/
@[expose] def schurExtQ8MulEquiv :
    SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) schurCocycleQ8 ≃*
      QuaternionGroup 2 where
  toFun x :=
    match x.coeff, (Multiplicative.toAdd x.base).fst, (Multiplicative.toAdd x.base).snd with
    | 0, 0, 0 => QuaternionGroup.a 0
    | 0, 1, 0 => QuaternionGroup.a 1
    | 1, 0, 0 => QuaternionGroup.a 2
    | 1, 1, 0 => QuaternionGroup.a 3
    | 0, 0, 1 => QuaternionGroup.xa 0
    | 0, 1, 1 => QuaternionGroup.xa 1
    | 1, 0, 1 => QuaternionGroup.xa 2
    | 1, 1, 1 => QuaternionGroup.xa 3
  invFun
    | QuaternionGroup.a 0 => ⟨0, Multiplicative.ofAdd (0, 0)⟩
    | QuaternionGroup.a 1 => ⟨0, Multiplicative.ofAdd (1, 0)⟩
    | QuaternionGroup.a 2 => ⟨1, Multiplicative.ofAdd (0, 0)⟩
    | QuaternionGroup.a 3 => ⟨1, Multiplicative.ofAdd (1, 0)⟩
    | QuaternionGroup.xa 0 => ⟨0, Multiplicative.ofAdd (0, 1)⟩
    | QuaternionGroup.xa 1 => ⟨0, Multiplicative.ofAdd (1, 1)⟩
    | QuaternionGroup.xa 2 => ⟨1, Multiplicative.ofAdd (0, 1)⟩
    | QuaternionGroup.xa 3 => ⟨1, Multiplicative.ofAdd (1, 1)⟩
  left_inv := by
    intro ⟨c, b⟩
    have hb : b = Multiplicative.ofAdd (Multiplicative.toAdd b) := rfl
    rw [hb]
    generalize Multiplicative.toAdd b = p
    rcases p with ⟨a, d⟩
    fin_cases c <;> fin_cases a <;> fin_cases d <;> rfl
  right_inv := by
    rintro (i | i) <;> fin_cases i <;> rfl
  map_mul' := by
    intro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    have hb₁ : b₁ = Multiplicative.ofAdd (Multiplicative.toAdd b₁) := rfl
    have hb₂ : b₂ = Multiplicative.ofAdd (Multiplicative.toAdd b₂) := rfl
    rw [hb₁, hb₂]
    generalize Multiplicative.toAdd b₁ = p₁
    generalize Multiplicative.toAdd b₂ = p₂
    rcases p₁ with ⟨a₁, d₁⟩
    rcases p₂ with ⟨a₂, d₂⟩
    revert c₁ a₁ d₁ c₂ a₂ d₂
    decide

/-- Schur's `D_8` and `Q_8` central extensions are non-isomorphic as abstract groups (`5 ≠ 1`
elements of order `2`). -/
theorem not_nonempty_mulEquiv_schurExtD8_schurExtQ8 :
    ¬ Nonempty
      (SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
          schurCocycleD8 ≃*
       SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
          schurCocycleQ8) := by
  rintro ⟨φ⟩
  let ED8 :=
    SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) schurCocycleD8
  let EQ8 :=
    SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) schurCocycleQ8
  have hd8_ord2 : (Finset.univ.filter fun x : ED8 => x ≠ 1 ∧ x ^ 2 = 1).card = 5 := by decide
  have hq8_ord2 : (Finset.univ.filter fun x : EQ8 => x ≠ 1 ∧ x ^ 2 = 1).card = 1 := by decide
  have hcard_eq :
      (Finset.univ.filter fun x : ED8 => x ≠ 1 ∧ x ^ 2 = 1).card =
      (Finset.univ.filter fun y : EQ8 => y ≠ 1 ∧ y ^ 2 = 1).card := by
    refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).right with ⟨hne, hsq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h1 => hne (φ.injective (h1.trans (map_one φ).symm)),
        by rw [← map_pow, hsq, map_one]⟩
    · intro _ _ _ _ h; exact φ.injective h
    · intro y hy
      rcases (Finset.mem_filter.mp hy).right with ⟨hne, hsq⟩
      exact ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h1 => hne (φ.symm.injective (h1.trans (map_one φ.symm).symm)),
        by rw [← map_pow, hsq, map_one]⟩, φ.apply_symm_apply y⟩
  rw [hd8_ord2, hq8_ord2] at hcard_eq
  omega

end Cslib.GroupTheory.SylowAndGroupCohomology
