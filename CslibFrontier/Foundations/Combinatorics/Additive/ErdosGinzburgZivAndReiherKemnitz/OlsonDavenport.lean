/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz.ReiherKemnitz
import CslibFrontier.Foundations.Combinatorics.Additive.ErdosGinzburgZivAndReiherKemnitz.ZeroSumCore
import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv

/-!
# Olson's Exact `p`-Group and Rank-`2` Davenport Constants

Self-contained, zero-`Real` / zero-`Complex` formalization of J. E. Olson's (1969) alternating
zero-sum congruence and exact Davenport constants for finite abelian `p`-groups and rank-`2`
groups `ZMod m × ZMod n` with `m ∣ n`.

## Main definitions

* `Cslib.Combinatorics.Additive.IsExactDavenportConst`: exact Davenport constant specification
  `D(G) = D`.

## Main results

* `Cslib.Combinatorics.Additive.olson_pGroup_zero_sum_alt_congruence`
* `Cslib.Combinatorics.Additive.olson_pGroup_davenport_exists`
* `Cslib.Combinatorics.Additive.olson_pGroup_davenport_sharp`
* `Cslib.Combinatorics.Additive.isExactDavenportConst_pGroup`
* `Cslib.Combinatorics.Additive.olson_rankTwo_davenport_exists`
* `Cslib.Combinatorics.Additive.olson_rankTwo_davenport_sharp`
* `Cslib.Combinatorics.Additive.isExactDavenportConst_zmod_prod`
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.Additive

open Finset ZeroSumCore Cslib.ForMathlib.Fin
open AddMonoidAlgebra (single single_pow prod_single one_def single_neg coeff_sum coeff_zero
  coeff_single)
open scoped BigOperators Pointwise

universe u

/-- Exact (`sInf`-free) Davenport-constant specification `D(G) = D`: every length-`D` sequence has a
nonempty zero-sum subsequence, while some length-`(D - 1)` sequence is zero-sum-free. -/
@[expose] def IsExactDavenportConst (G : Type u) [AddCommMonoid G] (D : ℕ) : Prop :=
  1 ≤ D ∧ (∀ s : Fin D → G, ∃ I : Finset (Fin D), I.Nonempty ∧ ∑ i ∈ I, s i = 0) ∧
    ∃ s : Fin (D - 1) → G, ∀ I : Finset (Fin (D - 1)), I.Nonempty → ∑ i ∈ I, s i ≠ 0

/-- **Olson's Alternating Zero-Sum Congruence (1969):** in every finite abelian `p`-group
`∀ i : Fin r, ZMod (p ^ e i)`, whenever `k > ∑ i, (p ^ e i - 1)`, the alternating sum of `(-1)^#I`
over all zero-sum subsets `I ⊆ Fin k` vanishes in `ZMod p`. -/
theorem olson_pGroup_zero_sum_alt_congruence {p r k : ℕ} [Fact p.Prime] (e : Fin r → ℕ)
    (hk : ∑ i : Fin r, (p ^ e i - 1) < k) (s : Fin k → ∀ i : Fin r, ZMod (p ^ e i)) :
    (∑ I ∈ univ.powerset.filter (fun I : Finset (Fin k) => ∑ j ∈ I, s j = 0),
      (-1 : ZMod p) ^ #I) = 0 := by
  have hp : p.Prime := Fact.out
  let G := ∀ i : Fin r, ZMod (p ^ e i)
  have : CharP (AddMonoidAlgebra (ZMod p) G) p := (Algebra.charP_iff (ZMod p) _ p).mp inferInstance
  let x (i : Fin r) : AddMonoidAlgebra (ZMod p) G :=
    single (Pi.single i (1 : ZMod (p ^ e i))) 1 - 1
  let φ := MvPolynomial.eval₂Hom (algebraMap (ZMod p) (AddMonoidAlgebra (ZMod p) G)) x
  let P (g : G) : MvPolynomial (Fin r) (ZMod p) := 1 - ∏ i, (1 + MvPolynomial.X i) ^ (g i).val
  have hxpow {i : Fin r} : x i ^ (p ^ e i) = 0 := by
    simp only [x, sub_pow_char_pow, single_pow, one_pow, ← Pi.single_smul, nsmul_eq_mul, mul_one,
      CharP.cast_eq_zero, Pi.single_zero, ← one_def, sub_self]
  have hφP (g : G) : φ (P g) = 1 - single g 1 := by
    have hdecomp : ∑ i : Fin r, (g i).val • (Pi.single i (1 : ZMod (p ^ e i)) : G) = g :=
      funext fun j => by
        have : NeZero (p ^ e j) := ⟨pow_ne_zero (e j) hp.ne_zero⟩
        simp [Finset.sum_apply, ← Pi.single_smul]
    simp only [P, φ, map_sub, map_one, map_prod, map_pow, map_add, MvPolynomial.eval₂Hom_X', x,
      add_sub_cancel, single_pow, one_pow, prod_single, prod_const_one, hdecomp]
  have hsupp : ∀ S : Finset (Fin k), ∀ d ∈ (∏ j ∈ S, P (s j)).support, #S ≤ ∑ i : Fin r, d i :=
    fun S => Finset.induction_on S (fun _ _ => Nat.zero_le _) fun j S hj ih d hd => by
      rw [prod_insert hj] at hd
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_add.mp (MvPolynomial.support_mul _ _ hd)
      have h1 : 1 ≤ ∑ i : Fin r, d₁ i := Nat.pos_of_ne_zero fun h0 =>
        MvPolynomial.mem_support_iff.mp
          ((show d₁ = 0 from Finsupp.ext fun i => sum_eq_zero_iff.mp h0 i (mem_univ i)) ▸ hd₁)
          (by simp [P, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero])
      have h2 := ih d₂ hd₂
      rw [card_insert_of_notMem hj, sum_congr rfl fun i _ => add_apply d₁ d₂ i, sum_add_distrib]
      omega
  have hφQ : φ (∏ j : Fin k, P (s j)) = 0 := by
    rw [MvPolynomial.as_sum (∏ j : Fin k, P (s j)), map_sum]
    refine sum_eq_zero fun d hd => ?_
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (lt_of_lt_of_le hk (by simpa using hsupp univ d hd))
    have hpow1 : 1 ≤ p ^ e i := Nat.one_le_pow (e i) p hp.pos
    have hi_supp : i ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
    rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod, prod_eq_zero hi_supp
      (by rw [← Nat.add_sub_of_le (by omega : p ^ e i ≤ d i), pow_add, hxpow, zero_mul]), mul_zero]
  have hprod : φ (∏ j : Fin k, P (s j)) = ∑ I ∈ (univ : Finset (Fin k)).powerset,
      single (∑ j ∈ I, s j) ((-1 : ZMod p) ^ #I) := by
    rw [map_prod, prod_congr rfl fun j _ => by
      rw [hφP (s j), sub_eq_add_neg, add_comm, ← single_neg], Finset.prod_add]
    exact sum_congr rfl fun I _ => by rw [prod_const_one, mul_one, prod_single, prod_const]
  simpa only [coeff_sum, coeff_zero, _root_.sum_apply, zero_apply, coeff_single,
    Finsupp.single_apply, eq_comm, ← sum_filter] using
    congrArg (fun a : AddMonoidAlgebra (ZMod p) G => a.coeff 0) (hprod.symm.trans hφQ)

/-- **Olson's `p`-Group Davenport Upper Bound (1969):** every sequence of length
`1 + ∑ i : Fin r, (p ^ e i - 1)` in `∀ i : Fin r, ZMod (p ^ e i)` contains a nonempty zero-sum
subsequence (paired with `olson_pGroup_davenport_sharp` in `isExactDavenportConst_pGroup`). -/
theorem olson_pGroup_davenport_exists {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ)
    (s : Fin (1 + ∑ i : Fin r, (p ^ e i - 1)) → ∀ i : Fin r, ZMod (p ^ e i)) :
    ∃ I : Finset (Fin (1 + ∑ i : Fin r, (p ^ e i - 1))), I.Nonempty ∧ ∑ j ∈ I, s j = 0 := by
  by_contra hno
  have hcong := olson_pGroup_zero_sum_alt_congruence e (Nat.lt_add_of_pos_left Nat.one_pos) s
  rw [show (univ : Finset (Fin (1 + ∑ i : Fin r, (p ^ e i - 1)))).powerset.filter
        (fun I => ∑ j ∈ I, s j = 0) = {∅} by
      ext I
      simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_singleton]
      exact ⟨fun h => by_contra fun hne => hno ⟨I, Finset.ne_empty_iff_nonempty.mp hne, h⟩,
        fun h => h ▸ sum_empty⟩,
    sum_singleton, card_empty, pow_zero] at hcong
  exact one_ne_zero hcong

/-- Unit-exact lower bound for Olson's `p`-group Davenport constant: repeating each basis vector
`p ^ e i - 1` times yields a zero-sum-free sequence of length `∑ i, (p ^ e i - 1)`. -/
theorem olson_pGroup_davenport_sharp {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ) :
    ∃ s : Fin (∑ i : Fin r, (p ^ e i - 1)) → ∀ i : Fin r, ZMod (p ^ e i),
      ∀ I : Finset (Fin (∑ i : Fin r, (p ^ e i - 1))), I.Nonempty → ∑ j ∈ I, s j ≠ 0 := by
  have hp : p.Prime := Fact.out
  let eqv : (Σ i : Fin r, Fin (p ^ e i - 1)) ≃ Fin (∑ i : Fin r, (p ^ e i - 1)) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin])
  let s : Fin (∑ i : Fin r, (p ^ e i - 1)) → ∀ i : Fin r, ZMod (p ^ e i) :=
    fun j => Pi.single (eqv.symm j).1 (1 : ZMod (p ^ e (eqv.symm j).1))
  refine ⟨s, fun I ⟨j₀, hj₀⟩ hsum => ?_⟩
  let i₀ : Fin r := (eqv.symm j₀).1
  let I₀ := I.filter fun j => (eqv.symm j).1 = i₀
  have hI₀_pos : 1 ≤ #I₀ := card_pos.mpr ⟨j₀, mem_filter.mpr ⟨hj₀, rfl⟩⟩
  have hI₀_le : #I₀ ≤ p ^ e i₀ - 1 :=
    (card_le_card (t := univ.image fun b : Fin (p ^ e i₀ - 1) => eqv ⟨i₀, b⟩) fun j hj => by
      rcases hy : eqv.symm j with ⟨a, b⟩
      have ha : a = i₀ := by simpa only [hy] using (mem_filter.mp hj).2
      subst ha
      exact mem_image.mpr ⟨b, mem_univ b, by rw [← hy, eqv.apply_symm_apply]⟩).trans
      (card_image_le.trans_eq (by simp only [card_univ, Fintype.card_fin]))
  have hzero : (#I₀ : ZMod (p ^ e i₀)) = 0 := by
    have h0 : (∑ j ∈ I, s j) i₀ = 0 := congrFun hsum i₀
    rw [← h0, Finset.sum_apply, ← sum_boole]
    exact sum_congr rfl fun j _ => by
      change (if (eqv.symm j).1 = i₀ then 1 else 0) =
        (Pi.single (eqv.symm j).1 (1 : ZMod (p ^ e (eqv.symm j).1)) : ∀ k, ZMod (p ^ e k)) i₀
      rcases eqv.symm j with ⟨a, _⟩
      by_cases ha : a = i₀
      · subst ha
        simp only [↓reduceIte, Pi.single_eq_same]
      · simp only [ha, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm ha)]
  have hpow_pos : 1 ≤ p ^ e i₀ := Nat.one_le_pow (e i₀) p hp.pos
  have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff #I₀ _).mp hzero) (by omega)
  omega

/-- Complete exact Davenport constant characterization for every finite abelian `p`-group. -/
theorem isExactDavenportConst_pGroup {p r : ℕ} [Fact p.Prime] (e : Fin r → ℕ) :
    IsExactDavenportConst (∀ i : Fin r, ZMod (p ^ e i)) (1 + ∑ i : Fin r, (p ^ e i - 1)) := by
  refine ⟨Nat.le_add_right 1 _, olson_pGroup_davenport_exists e, ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact olson_pGroup_davenport_sharp e

private theorem olson_zmod_prime_sq_exists {p : ℕ} [Fact p.Prime]
    (s : Fin (2 * p - 1) → ZMod p × ZMod p) :
    ∃ I : Finset (Fin (2 * p - 1)), I.Nonempty ∧ ∑ i ∈ I, s i = 0 := by
  have hp1 := (Fact.out : p.Prime).one_le
  have hdim : 1 + ∑ _i : Fin 2, (p ^ 1 - 1) = 2 * p - 1 := by
    rw [Fin.sum_univ_two, pow_one]
    omega
  let φ : ZMod p ≃+* ZMod (p ^ 1) := (pow_one p).symm ▸ RingEquiv.refl _
  let e : Fin (1 + ∑ _i : Fin 2, (p ^ 1 - 1)) ≃ Fin (2 * p - 1) := finCongr hdim
  obtain ⟨J, hJne, hJsum⟩ := olson_pGroup_davenport_exists (p := p) (fun _ : Fin 2 => 1)
    fun j i => φ (if i = 0 then (s (e j)).1 else (s (e j)).2)
  refine ⟨J.map e.toEmbedding, hJne.map, Prod.ext ?_ ?_⟩
  · simpa [Prod.fst_sum, sum_map, Finset.sum_apply, ← map_sum] using congrFun hJsum 0
  · simpa [Prod.snd_sum, sum_map, Finset.sum_apply, ← map_sum] using congrFun hJsum 1

private theorem olson_rankTwo_davenport_finset {m : ℕ} (hm : 1 ≤ m) :
    ∀ {n : ℕ}, 1 ≤ n → m ∣ n → ∀ (α : Type u) (S : Finset α),
      m + n - 1 ≤ #S → ∀ s : α → ZMod m × ZMod n,
        ∃ I ⊆ S, I.Nonempty ∧ ∑ i ∈ I, s i = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hn hdvd α S hS s
    classical
    by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨I, hIsub, hIpos, hIsum⟩ := lift_fin_subsequence (P := fun c v => 0 < c ∧ v = 0)
        (by omega : n ≤ #S) (fun i => (s i).2) fun t =>
          let ⟨K, _, hKc, hKs⟩ := ZMod.erdos_ginzburg_ziv (s := (univ : Finset (Fin (2 * n - 1))))
            (zeroPad (2 * n - 1) t) (by simp)
          let ⟨J, hJne, _, hJsum⟩ := exists_subset_of_zeroPad (by omega) t K (by omega)
          ⟨J, card_pos.mpr hJne, hJsum.trans hKs⟩
      exact ⟨I, hIsub, card_pos.mp hIpos, Prod.ext (Subsingleton.elim _ _)
        (by simpa only [Prod.snd_sum, Prod.snd_zero] using hIsum)⟩
    · obtain ⟨p, hp, ⟨m', rfl⟩⟩ := Nat.exists_prime_and_dvd hm1
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨q, hq⟩ := hdvd
      obtain ⟨n', rfl, hm'n'⟩ : ∃ n', n = p * n' ∧ m' ∣ n' :=
        ⟨m' * q, by rw [hq, mul_assoc], dvd_mul_right m' q⟩
      have hp2 := hp.two_le
      have hm'1 : 1 ≤ m' := Nat.pos_of_mul_pos_left (by omega : 0 < p * m')
      have hn'1 : 1 ≤ n' := Nat.pos_of_mul_pos_left (by omega : 0 < p * n')
      have hge2p : 2 * p ≤ p * m' + p * n' := by nlinarith
      have hsub_pm : (m' + n' - 2) * p = p * m' + p * n' - 2 * p := by
        rw [Nat.sub_mul, Nat.add_mul, mul_comm m' p, mul_comm n' p]
      let s_p : α → ZMod p × ZMod p := fun i =>
        (ZMod.castHom (dvd_mul_right p m') (ZMod p) (s i).1,
         ZMod.castHom (dvd_mul_right p n') (ZMod p) (s i).2)
      obtain ⟨𝒜, h𝒜c, h𝒜d, h𝒜⟩ := extract_disjoint_blocks
        (fun I => I.Nonempty ∧ #I ≤ p ∧ ∑ i ∈ I, s_p i = 0) p (fun _ h => h.1) (fun _ h => h.2.1)
        S (m' + n' - 2) (3 * p - 2) (fun R _ hR =>
          let ⟨I, h1, h2, h3, h4⟩ :=
            lift_fin_subsequence (P := fun c v => 0 < c ∧ c ≤ p ∧ v = 0) hR s_p
              fun t => (short_zero_sum_zmod_prod hp.one_le t).imp fun _ h => ⟨card_pos.mpr h.1, h.2⟩
          ⟨I, h1, card_pos.mp h2, h3, h4⟩) (by omega)
      have hbi_le : #(𝒜.biUnion id) ≤ (m' + n' - 2) * p := card_biUnion_le.trans <|
        (sum_le_sum fun I hI => (h𝒜 I hI).2.2.1).trans_eq (by rw [sum_const, smul_eq_mul, h𝒜c])
      obtain ⟨J, hJs, hJp, hJz⟩ := lift_fin_subsequence (P := fun c v => 0 < c ∧ v = 0)
        ((by omega : 2 * p - 1 ≤ #S - #(𝒜.biUnion id)).trans (le_card_sdiff (𝒜.biUnion id) S)) s_p
        fun t => (olson_zmod_prime_sq_exists t).imp fun _ => And.imp_left card_pos.mpr
      have hJd : ∀ I ∈ 𝒜, _root_.Disjoint J I := fun I hI =>
        sdiff_disjoint.mono hJs (subset_biUnion_of_mem id hI)
      have hA : ∀ I ∈ insert J 𝒜, I ⊆ S ∧ I.Nonempty ∧ ∑ i ∈ I, s_p i = 0 := fun I hI =>
        (mem_insert.mp hI).elim (· ▸ ⟨hJs.trans sdiff_subset, card_pos.mp hJp, hJz⟩)
          fun h => ⟨(h𝒜 I h).1, (h𝒜 I h).2.1, (h𝒜 I h).2.2.2⟩
      obtain ⟨ℬ, hℬs, ⟨I₀, hI₀⟩, hℬz⟩ := ih m' (lt_mul_of_one_lt_left (by omega) hp.one_lt)
        hm'1 hn'1 hm'n' (Finset α) (insert J 𝒜)
        (le_of_eq <| Eq.symm <| (card_insert_of_notMem
          (notMem_of_disjoint_nonempty (card_pos.mp hJp) hJd)).trans (by omega))
        fun I => (↑((∑ i ∈ I, (s i).1.val) / p), ↑((∑ i ∈ I, (s i).2.val) / p))
      obtain ⟨x₀, hx₀⟩ := (hA I₀ (hℬs hI₀)).2.1
      exact ⟨ℬ.biUnion id, biUnion_subset.mpr fun I hI => (hA I (hℬs hI)).1,
        ⟨x₀, mem_biUnion.mpr ⟨I₀, hI₀, hx₀⟩⟩,
        zmod_prod_sum_biUnion_eq_zero hp.one_le hm'1 hn'1 ℬ
          ((pairwise_disjoint_insert h𝒜d hJd).mono hℬs) s (fun I hI => (hA I (hℬs hI)).2.2) hℬz⟩

/-- **Olson's Rank-`2` Davenport Upper Bound (1969):** whenever `1 ≤ m`, `1 ≤ n`, and `m ∣ n`,
every sequence of length `m + n - 1` in `ZMod m × ZMod n` contains a nonempty zero-sum subsequence
(paired with `olson_rankTwo_davenport_sharp` in `isExactDavenportConst_zmod_prod`). -/
theorem olson_rankTwo_davenport_exists {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n)
    (s : Fin (m + n - 1) → ZMod m × ZMod n) :
    ∃ I : Finset (Fin (m + n - 1)), I.Nonempty ∧ ∑ i ∈ I, s i = 0 :=
  let ⟨I, _, hI⟩ := olson_rankTwo_davenport_finset hm hn hdvd (Fin (m + n - 1)) univ
    (by simp only [card_univ, Fintype.card_fin, le_refl]) s
  ⟨I, hI⟩

/-- Unit-exact `(m + n - 2)` zero-sum-free witness in `ZMod m × ZMod n`: `(1, 0)^{m-1}` and
`(0, 1)^{n-1}`. -/
theorem olson_rankTwo_davenport_sharp {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ s : Fin (m + n - 2) → ZMod m × ZMod n,
      ∀ I : Finset (Fin (m + n - 2)), I.Nonempty → ∑ i ∈ I, s i ≠ 0 := by
  let s : Fin (m + n - 2) → ZMod m × ZMod n := fun i => if i.val < m - 1 then (1, 0) else (0, 1)
  refine ⟨s, fun I hIne hsum => ?_⟩
  let I₁ := I.filter fun i => i.val < m - 1
  let I₂ := I.filter fun i => ¬ i.val < m - 1
  have hc₁ : #I₁ ≤ m - 1 :=
    (card_le_card (filter_subset_filter _ (subset_univ I))).trans_eq
      (Fin.card_filter_val_lt_of_le (by omega))
  have hc₂ : #I₂ ≤ n - 1 :=
    (card_le_card (filter_subset_filter _ (subset_univ I))).trans <| by
      simpa only [not_lt, card_filter_le_val] using (by omega : m + n - 2 - (m - 1) ≤ n - 1)
  have hpart : #I₁ + #I₂ = #I := card_filter_add_card_filter_not _
  have hIpos : 1 ≤ #I := card_pos.mpr hIne
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero,
    sum_congr rfl fun i _ => apply_ite Prod.fst _ _ _, sum_boole,
    sum_congr rfl fun i _ => (apply_ite Prod.snd _ _ _).trans (ite_not _ _ _).symm, sum_boole,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff] at hsum
  change m ∣ #I₁ ∧ n ∣ #I₂ at hsum
  have := Nat.eq_zero_of_dvd_of_lt hsum.1 (by omega)
  have := Nat.eq_zero_of_dvd_of_lt hsum.2 (by omega)
  omega

/-- Complete exact Davenport constant characterization for every rank-`2` finite abelian group
`ZMod m × ZMod n` with `1 ≤ m`, `1 ≤ n`, and `m ∣ n`. -/
theorem isExactDavenportConst_zmod_prod {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hdvd : m ∣ n) :
    IsExactDavenportConst (ZMod m × ZMod n) (m + n - 1) := by
  refine ⟨by omega, olson_rankTwo_davenport_exists hm hn hdvd, ?_⟩
  rw [show m + n - 1 - 1 = m + n - 2 by omega]
  exact olson_rankTwo_davenport_sharp hm hn

end Cslib.Combinatorics.Additive
