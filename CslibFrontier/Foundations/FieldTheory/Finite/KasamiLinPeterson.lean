/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.FieldTheory.Finite.ExponentReduction
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.FieldTheory.Finite.Basic

/-!
# Kasami–Lin–Peterson Exact `q`-ary Reed–Muller Weight and Warning's Second Theorem

Proves the Kasami–Lin–Peterson (1968) lower bound and unit-exact extremal construction for the
Hamming weight of multivariate polynomials of total degree at most `d` over every finite field `F`
(including `d ≥ q`), and deduces Warning's second theorem (1935) on nonempty common zero sets.

## Main definitions

* `Cslib.FieldTheory.Finite.kasamiLinPetersonWeight`: exact minimum nonzero Hamming weight of
  degree-`≤ d` polynomials in `n` variables over a `q`-element finite field.

## Main results

* `Cslib.FieldTheory.Finite.kasamiLinPetersonWeight_le_ncard_eval_ne_zero`: every nonzero-on-`Fⁿ`
  polynomial of degree `≤ d` is nonzero at least `kasamiLinPetersonWeight (Fintype.card F) n d`
  times.
* `Cslib.FieldTheory.Finite.exists_ncard_eval_ne_zero_eq_kasamiLinPetersonWeight`: unit-exact
  attainment of `kasamiLinPetersonWeight (Fintype.card F) n d`.
* `Cslib.FieldTheory.Finite.card_pow_le_ncard_common_zeros`: Warning's second theorem (1935):
  any system `P₁, …, Pᵣ` of degrees `≤ d i` with a common zero has at least
  `Fintype.card F ^ (n - ∑ i, d i)` common zeros.

## References

* T. Kasami, S. Lin, and W. W. Peterson, *New generalizations of the Reed–Muller codes—Part I:
  Primitive codes*, IEEE Trans. Inform. Theory 14 (1968), 189–199.
* E. Warning, *Bemerkung zur vorstehenden Arbeit von Herrn Chevalley*, Abh. Math. Sem. Univ.
  Hamburg 11 (1935), 76–83.
-/

assert_not_exists Real

public section

namespace Cslib.FieldTheory.Finite

open Finset MvPolynomial

universe u

/-- The Kasami–Lin–Peterson minimum nonzero weight of a degree-`≤ d` polynomial in `n` variables
over a `q`-element finite field: `(q - d % (q - 1)) * q ^ (n - 1 - d / (q - 1))` for
`d < n * (q - 1)`, and `1` for `n * (q - 1) ≤ d`. -/
@[expose] def kasamiLinPetersonWeight (q n d : ℕ) : ℕ :=
  if n * (q - 1) ≤ d then 1
  else (q - d % (q - 1)) * q ^ (n - 1 - d / (q - 1))

private theorem kasamiLinPetersonWeight_pos {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) :
    1 ≤ kasamiLinPetersonWeight q n d := by
  dsimp only [kasamiLinPetersonWeight]
  split_ifs with h
  · exact le_rfl
  · have hmod : d % (q - 1) < q - 1 := Nat.mod_lt d (by omega)
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))

private theorem kasamiLinPetersonWeight_step_le_of_le_mod {q n d k : ℕ} (hq : 2 ≤ q)
    (hk_d : k ≤ d) (ht_le : d / (q - 1) ≤ n) (hks : k ≤ d % (q - 1)) :
    (q - d % (q - 1)) * q ^ (n - d / (q - 1)) ≤
      (q - k) * kasamiLinPetersonWeight q n (d - k) := by
  set t := d / (q - 1)
  set s := d % (q - 1)
  have hq1_pos : 0 < q - 1 := by omega
  have hs_lt : s < q - 1 := Nat.mod_lt d hq1_pos
  have hdk_eq : d - k = (s - k) + t * (q - 1) := by
    have hdm : t * (q - 1) + s = d := by simpa [mul_comm] using Nat.div_add_mod d (q - 1)
    omega
  by_cases htn : t = n
  · subst htn
    rw [show kasamiLinPetersonWeight q t (d - k) = 1 from ite_eq_left (by omega),
      Nat.sub_self, pow_zero, mul_one, mul_one]
    omega
  · have hdk_lt : ¬(n * (q - 1) ≤ d - k) := by
      have : (t + 1) * (q - 1) ≤ n * (q - 1) := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this
      omega
    have hklp_dk : kasamiLinPetersonWeight q n (d - k) = (q - (s - k)) * q ^ (n - 1 - t) := by
      rw [kasamiLinPetersonWeight, ite_eq_right hdk_lt,
        hdk_eq, Nat.add_mul_div_right _ _ hq1_pos, Nat.div_eq_of_lt (by omega), zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hklp_dk, show n - t = 1 + (n - 1 - t) by omega, pow_add, pow_one, ← mul_assoc, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    zify [show s ≤ q by omega, show k ≤ q by omega, show s - k ≤ q by omega, hks]
    nlinarith

private theorem kasamiLinPetersonWeight_step_le_of_mod_lt {q n d k : ℕ} (hq : 2 ≤ q)
    (hk_d : k ≤ d) (hk_q : k ≤ q - 1) (ht_le : d / (q - 1) ≤ n) (hsk : d % (q - 1) < k) :
    (q - d % (q - 1)) * q ^ (n - d / (q - 1)) ≤
      (q - k) * kasamiLinPetersonWeight q n (d - k) := by
  set t := d / (q - 1)
  set s := d % (q - 1)
  have hq1_pos : 0 < q - 1 := by omega
  have ht_ge1 : 1 ≤ t := by
    by_contra ht0
    have hd_lt : d < q - 1 := by
      have : ¬q - 1 ≤ d := fun hle => ht0 (Nat.div_pos hle hq1_pos)
      omega
    have hs_eq : s = d := Nat.mod_eq_of_lt hd_lt
    dsimp only [s] at hsk
    omega
  let r' := q - 1 + s - k
  have hdm : t * (q - 1) + s = d := by simpa [mul_comm] using Nat.div_add_mod d (q - 1)
  have hsplit : t * (q - 1) = (q - 1) + (t - 1) * (q - 1) := by
    conv_lhs => rw [show t = 1 + (t - 1) by omega, add_mul, one_mul]
  have hdk_eq : d - k = r' + (t - 1) * (q - 1) := by
    dsimp only [r']
    omega
  have hdk_lt : ¬(n * (q - 1) ≤ d - k) := by
    have : t * (q - 1) ≤ n * (q - 1) := Nat.mul_le_mul_right _ ht_le
    dsimp only [r'] at hdk_eq ⊢
    omega
  have hklp_dk : kasamiLinPetersonWeight q n (d - k) = (q - r') * q ^ (n - t) := by
    rw [kasamiLinPetersonWeight, ite_eq_right hdk_lt,
      hdk_eq, Nat.add_mul_div_right _ _ hq1_pos, Nat.div_eq_of_lt (by dsimp only [r']; omega),
      zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by dsimp only [r']; omega),
      show n - 1 - (t - 1) = n - t by omega]
  rw [hklp_dk, ← mul_assoc, show q - r' = k - s + 1 by dsimp only [r']; omega]
  refine Nat.mul_le_mul_right _ ?_
  zify [show s ≤ q by omega, show k ≤ q by omega, show s ≤ k by omega, show 1 ≤ q by omega]
    at hk_q ⊢
  nlinarith

/-- Core arithmetic step in Kasami–Lin–Peterson's induction on `n`. -/
private theorem kasamiLinPetersonWeight_step_le {q n d k : ℕ} (hq : 2 ≤ q)
    (hk_d : k ≤ d) (hk_q : k ≤ q - 1) :
    kasamiLinPetersonWeight q (n + 1) d ≤
      (q - k) * kasamiLinPetersonWeight q n (d - k) := by
  by_cases htop : (n + 1) * (q - 1) ≤ d
  · rw [kasamiLinPetersonWeight, ite_eq_left htop]
    exact le_trans (by decide : 1 ≤ 1 * 1)
      (Nat.mul_le_mul (by omega) (kasamiLinPetersonWeight_pos hq n (d - k)))
  · have ht_le : d / (q - 1) ≤ n :=
      Nat.lt_succ_iff.mp <| Nat.div_lt_of_lt_mul <| by
        rw [Nat.succ_eq_add_one, mul_comm]
        omega
    rw [kasamiLinPetersonWeight, ite_eq_right htop,
      show n + 1 - 1 - d / (q - 1) = n - d / (q - 1) by omega]
    by_cases hks : k ≤ d % (q - 1)
    · exact kasamiLinPetersonWeight_step_le_of_le_mod hq hk_d ht_le hks
    · exact kasamiLinPetersonWeight_step_le_of_mod_lt hq hk_d hk_q ht_le (by omega)

private noncomputable def tailMonom {m : ℕ} (μ : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  μ.comapDomain Fin.succ (Fin.succ_injective m).injOn

private noncomputable def slicePoly {F : Type u} [Field F] {m : ℕ}
    (R : MvPolynomial (Fin (m + 1)) F) (j : ℕ) : MvPolynomial (Fin m) F :=
  ∑ μ ∈ R.support.filter (fun μ => μ 0 = j), monomial (tailMonom μ) (R.coeff μ)

private theorem slicePoly_coeff {F : Type u} [Field F] {m : ℕ}
    (R : MvPolynomial (Fin (m + 1)) F) (j : ℕ) {μ : Fin (m + 1) →₀ ℕ}
    (hμ : μ ∈ R.support) (hj : μ 0 = j) :
    (slicePoly R j).coeff (tailMonom μ) = R.coeff μ := by
  have htail_inj : ∀ {μ₁ μ₂ : Fin (m + 1) →₀ ℕ},
      μ₁ 0 = μ₂ 0 → tailMonom μ₁ = tailMonom μ₂ → μ₁ = μ₂ := by
    intro μ₁ μ₂ h0 ht
    ext v
    refine Fin.cases h0 (fun i => Finsupp.ext_iff.mp ht i) v
  dsimp only [slicePoly]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single μ]
  · simp [MvPolynomial.coeff_monomial]
  · intro μ' hμ' hne
    rw [MvPolynomial.coeff_monomial, ite_eq_right]
    exact fun heq => hne (htail_inj ((mem_filter.mp hμ').2.trans hj.symm) heq.symm)
  · exact fun hnot => absurd (mem_filter.mpr ⟨hμ, hj⟩) hnot

private theorem slicePoly_mem_support {F : Type u} [Field F] {m j : ℕ}
    {R : MvPolynomial (Fin (m + 1)) F} {μ' : Fin m →₀ ℕ} (hμ' : μ' ∈ (slicePoly R j).support) :
    ∃ μ ∈ R.support, μ 0 = j ∧ tailMonom μ = μ' := by
  rw [slicePoly, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hμ'
  obtain ⟨μ, hμ_f, hμ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ'
  rw [MvPolynomial.coeff_monomial] at hμ_ne
  split_ifs at hμ_ne with heq
  · exact ⟨μ, (mem_filter.mp hμ_f).1, (mem_filter.mp hμ_f).2, heq.symm⟩
  · exact absurd rfl hμ_ne

private theorem slicePoly_totalDegree_le {F : Type u} [Field F] {m k d' : ℕ}
    {R : MvPolynomial (Fin (m + 1)) F} (hR : R.totalDegree ≤ d') :
    (slicePoly R k).totalDegree ≤ d' - k := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun μ' hμ' => ?_
  obtain ⟨μ, hμ_mem, hμ0, rfl⟩ := slicePoly_mem_support hμ'
  have hsum : μ 0 + (tailMonom μ).sum (fun _ e => e) = μ.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype μ _ (fun _ => rfl),
      Finsupp.sum_fintype (tailMonom μ) _ (fun _ => rfl), Fin.sum_univ_succ]
    rfl
  have hle_R := MvPolynomial.le_totalDegree hμ_mem
  omega

private theorem slicePoly_degreeOf_le {F : Type u} [Field F] {m k q : ℕ}
    {R : MvPolynomial (Fin (m + 1)) F} (hR : ∀ i : Fin (m + 1), R.degreeOf i ≤ q - 1)
    (i : Fin m) : (slicePoly R k).degreeOf i ≤ q - 1 := by
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Finset.sup_le fun μ' hμ' => ?_
  obtain ⟨μ, hμ_mem, _, rfl⟩ := slicePoly_mem_support hμ'
  have hle_i : μ i.succ ≤ R.degreeOf i.succ := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun u => u i.succ) hμ_mem
  exact hle_i.trans (hR i.succ)

private theorem eval_cons_eq_sum_slicePoly {F : Type u} [Field F] {m : ℕ}
    (R : MvPolynomial (Fin (m + 1)) F) (a : F) (y : Fin m → F) :
    eval (Fin.cons a y) R = ∑ j ∈ range (R.degreeOf 0 + 1), eval y (slicePoly R j) * a ^ j := by
  classical
  have hpart : R.support = (range (R.degreeOf 0 + 1)).biUnion
      (fun j => R.support.filter fun μ => μ 0 = j) := by
    ext μ
    simp only [mem_biUnion, mem_range, mem_filter]
    refine ⟨fun hμ => ⟨μ 0, ?_, hμ, rfl⟩, fun ⟨_, _, hμ, _⟩ => hμ⟩
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun u : Fin (m + 1) →₀ ℕ => u 0) hμ)
  conv_lhs => rw [R.as_sum, map_sum, hpart]
  rw [Finset.sum_biUnion fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun μ h₁ h₂ =>
      hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slicePoly, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, mul_assoc]
  congr 1
  rw [Finsupp.prod_fintype μ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype (tailMonom μ) _ (fun _ => pow_zero _), Fin.prod_univ_succ,
    Fin.cons_zero, (mem_filter.mp hμ).2, mul_comm]
  simp only [tailMonom, Finsupp.comapDomain_apply, Fin.cons_succ]

private theorem card_fiber_eval_cons_ne_zero {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (R : MvPolynomial (Fin (m + 1)) F) {y : Fin m → F}
    (hy : eval y (slicePoly R (R.degreeOf 0)) ≠ 0) :
    Fintype.card F - R.degreeOf 0 ≤
      (univ.filter fun a : F => eval (Fin.cons a y) R ≠ 0).card := by
  set k := R.degreeOf 0
  let g : Polynomial F :=
    ∑ j ∈ range (k + 1), Polynomial.C (eval y (slicePoly R j)) * Polynomial.X ^ j
  have hg_eval : ∀ a : F, g.eval a = eval (Fin.cons a y) R := fun a => by
    rw [eval_cons_eq_sum_slicePoly]
    simp [g, k, Polynomial.eval_finsetSum]
  have hg_coeff : g.coeff k = eval y (slicePoly R k) := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k (fun j _ hne => by simp [hne.symm])
      (fun hnot => absurd (mem_range.mpr (Nat.lt_succ_self k)) hnot)]
    simp
  have hg_ne : g ≠ 0 := fun h0 => hy (by rw [← hg_coeff, h0, Polynomial.coeff_zero])
  have hg_deg : g.natDegree ≤ k := Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have hzero_le : (univ.filter fun a : F => eval (Fin.cons a y) R = 0).card ≤ k := by
    rw [show (univ.filter fun a : F => eval (Fin.cons a y) R = 0) =
        univ.filter fun a : F => g.eval a = 0 by
      ext a
      simp [hg_eval]]
    exact (Polynomial.card_filter_eval_eq_zero_le hg_ne univ).trans hg_deg
  have hpart_a : (univ.filter fun a : F => eval (Fin.cons a y) R = 0).card +
      (univ.filter fun a : F => eval (Fin.cons a y) R ≠ 0).card = Fintype.card F := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun a => eval (Fin.cons a y) R = 0)
    rwa [card_univ] at h
  omega

private theorem card_eval_ne_zero_succ_ge {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (R : MvPolynomial (Fin (m + 1)) F) (U : Finset (Fin m → F)) (c : ℕ)
    (hfiber : ∀ y ∈ U, c ≤ (univ.filter fun a : F => eval (Fin.cons a y) R ≠ 0).card) :
    c * U.card ≤ (univ.filter fun x : Fin (m + 1) → F => eval x R ≠ 0).card := by
  let S := U.sigma fun y => univ.filter fun a : F => eval (Fin.cons a y) R ≠ 0
  have hge : c * U.card ≤ S.card := by
    rw [Finset.card_sigma, show c * U.card = ∑ _y ∈ U, c by rw [sum_const, smul_eq_mul, mul_comm]]
    exact Finset.sum_le_sum hfiber
  refine hge.trans (Finset.card_le_card_of_injOn (fun ya => Fin.cons ya.2 ya.1)
    (fun ⟨_, _⟩ hya => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hya).2).2⟩) ?_)
  rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h
  exact Sigma.ext (funext fun j => by simpa using congrFun h j.succ)
    (heq_of_eq (by simpa using congrFun h 0))

private theorem kasamiLinPetersonWeight_le_card_reduced (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] :
    ∀ (m d' : ℕ) (R : MvPolynomial (Fin m) F),
      R.totalDegree ≤ d' →
      (∀ i : Fin m, R.degreeOf i ≤ Fintype.card F - 1) →
      (∃ x : Fin m → F, eval x R ≠ 0) →
      kasamiLinPetersonWeight (Fintype.card F) m d' ≤
        (univ.filter fun x : Fin m → F => eval x R ≠ 0).card
  | 0, d', _, _, _, ⟨x₀, hx₀⟩ => by
    have hklp0 : kasamiLinPetersonWeight (Fintype.card F) 0 d' = 1 := by
      dsimp only [kasamiLinPetersonWeight]
      simp
    rw [hklp0]
    exact Finset.card_pos.mpr ⟨x₀, mem_filter.mpr ⟨mem_univ _, hx₀⟩⟩
  | m + 1, d', R, hR_deg, hR_degOf, ⟨x₀, hx₀⟩ => by
    set q := Fintype.card F
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hsupp_ne : R.support.Nonempty :=
      MvPolynomial.support_nonempty.mpr fun h0 => hx₀ (by rw [h0, map_zero])
    set k := R.degreeOf 0
    obtain ⟨μ_max, hμ_mem, hμ_eq⟩ : ∃ μ ∈ R.support, k = μ 0 := by
      obtain ⟨μ, hmem, heq⟩ := Finset.exists_mem_eq_sup R.support hsupp_ne (fun μ => μ 0)
      exact ⟨μ, hmem, (MvPolynomial.degreeOf_eq_sup 0 R).trans heq⟩
    have hk_d : k ≤ d' := by
      calc k = μ_max 0 := hμ_eq
        _ ≤ μ_max.sum (fun _ e => e) := by
          by_cases hk0 : μ_max 0 = 0
          · simp [hk0]
          · exact Finset.single_le_sum (f := fun v => μ_max v) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hk0)
        _ ≤ R.totalDegree := MvPolynomial.le_totalDegree hμ_mem
        _ ≤ d' := hR_deg
    have hQk_ne : slicePoly R k ≠ 0 := fun h0 => by
      have hc := slicePoly_coeff R k hμ_mem hμ_eq.symm
      rw [h0, AddMonoidAlgebra.coeff_zero] at hc
      exact (MvPolynomial.mem_support_iff.mp hμ_mem) hc.symm
    have hQk_degOf : ∀ i : Fin m, (slicePoly R k).degreeOf i ≤ q - 1 :=
      slicePoly_degreeOf_le hR_degOf
    have hQk_nz : ∃ y : Fin m → F, eval y (slicePoly R k) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      apply hQk_ne
      refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (slicePoly R k) (fun _ => univ)
        (fun i => ?_) (fun y _ => hall0 y)
      rw [card_univ]
      exact (hQk_degOf i).trans_lt (by omega : q - 1 < q)
    let U := univ.filter fun y : Fin m → F => eval y (slicePoly R k) ≠ 0
    have hU_card := kasamiLinPetersonWeight_le_card_reduced F m (d' - k) (slicePoly R k)
      (slicePoly_totalDegree_le hR_deg) hQk_degOf hQk_nz
    have htotal := card_eval_ne_zero_succ_ge R U (q - k) fun y hy =>
      card_fiber_eval_cons_ne_zero R (mem_filter.mp hy).2
    exact (kasamiLinPetersonWeight_step_le hq2 hk_d (hR_degOf 0)).trans
      ((Nat.mul_le_mul_left (q - k) hU_card).trans htotal)

/-- **Kasami–Lin–Peterson theorem (1968), lower bound:** over every finite field `F`, every
polynomial `P : MvPolynomial (Fin n) F` of total degree at most `d` that is not identically zero on
`Fⁿ` is nonzero at least `kasamiLinPetersonWeight (Fintype.card F) n d` times. -/
theorem kasamiLinPetersonWeight_le_ncard_eval_ne_zero (F : Type u) [Field F] [Fintype F]
    {n d : ℕ} (P : MvPolynomial (Fin n) F) (hdeg : P.totalDegree ≤ d)
    (hne : ∃ x : Fin n → F, eval x P ≠ 0) :
    kasamiLinPetersonWeight (Fintype.card F) n d ≤
      Set.ncard {x : Fin n → F | eval x P ≠ 0} := by
  classical
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let Pred := reducePolyExponents q P
  have hev : ∀ x : Fin n → F, eval x Pred = eval x P :=
    eval_reducePolyExponents (RingHom.id F) P
  obtain ⟨x₀, hx₀⟩ := hne
  have hcard := kasamiLinPetersonWeight_le_card_reduced F n d Pred
    ((totalDegree_reducePolyExponents_le q P).trans hdeg)
    (degreeOf_reducePolyExponents_le hq P) ⟨x₀, by rwa [hev]⟩
  rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
  simpa only [hev] using hcard

private theorem eval_prod_one_sub_pow_ne_zero_iff {F : Type u} [Field F] [Fintype F]
    {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) F) (x : Fin n → F) :
    eval x (∏ i : Fin r, (1 - (P i) ^ (Fintype.card F - 1))) ≠ 0 ↔
      ∀ i : Fin r, eval x (P i) = 0 := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  rw [map_prod]
  constructor
  · intro hnz i
    by_contra hxi
    have hf0 : eval x (1 - (P i) ^ (q - 1)) = 0 := by
      rw [map_sub, map_one, map_pow, FiniteField.pow_card_sub_one_eq_one _ hxi, sub_self]
    exact hnz (Finset.prod_eq_zero (mem_univ i) hf0)
  · intro hall0
    have heq1 : (∏ i : Fin r, eval x (1 - (P i) ^ (q - 1))) = 1 :=
      Finset.prod_eq_one fun i _ => by
        rw [map_sub, map_one, map_pow, hall0 i, zero_pow (by omega), sub_zero]
    rw [heq1]
    exact one_ne_zero

private theorem prod_one_sub_X_pow_spec {F : Type u} [Field F] [Fintype F]
    {n k : ℕ} (f : Fin k → Fin n) :
    let P : MvPolynomial (Fin n) F := ∏ i : Fin k, (1 - (X (f i)) ^ (Fintype.card F - 1))
    P.totalDegree ≤ k * (Fintype.card F - 1) ∧
    ∀ x : Fin n → F, eval x P ≠ 0 ↔ ∀ i : Fin k, x (f i) = 0 :=
  ⟨by total_degree, fun x => by
    simpa only [eval_X] using
      eval_prod_one_sub_pow_ne_zero_iff (fun i => (X (f i) : MvPolynomial (Fin n) F)) x⟩

private theorem card_filter_prefix_zero_and_mem {F : Type u} [Field F] [Fintype F]
    {n t : ℕ} (ht : t < n) (S₀ : Finset F) :
    Set.ncard {x : Fin n → F | (∀ i : Fin t, x ⟨i.val, i.isLt.trans ht⟩ = 0) ∧ x ⟨t, ht⟩ ∉ S₀} =
      (Fintype.card F - S₀.card) * Fintype.card F ^ (n - 1 - t) := by
  classical
  rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]
  have hbij : (univ.filter fun x : Fin n → F =>
        (∀ i : Fin t, x ⟨i.val, i.isLt.trans ht⟩ = 0) ∧ x ⟨t, ht⟩ ∉ S₀).card =
      ((univ \ S₀) ×ˢ (univ : Finset (Fin (n - 1 - t) → F))).card := by
    refine Finset.card_bij
      (fun x _ => (x ⟨t, ht⟩, fun j : Fin (n - 1 - t) => x ⟨t + 1 + j.val, by omega⟩))
      (fun x hx => mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2⟩,
        mem_univ _⟩)
      (fun x₁ hx₁ x₂ hx₂ h => funext fun v => by
        have h₁ := (mem_filter.mp hx₁).2.1
        have h₂ := (mem_filter.mp hx₂).2.1
        by_cases hv_lt : v.val < t
        · exact (h₁ ⟨v.val, hv_lt⟩).trans (h₂ ⟨v.val, hv_lt⟩).symm
        · by_cases hv_eq : v.val = t
          · exact (Fin.ext hv_eq : v = ⟨t, ht⟩) ▸ congrArg Prod.fst h
          · simpa [show t + 1 + (v.val - (t + 1)) = v.val by omega] using
              congrFun (congrArg Prod.snd h) ⟨v.val - (t + 1), by omega⟩)
      (fun ⟨a, y⟩ hay => ⟨fun v => if hv_lt : v.val < t then 0
        else if hv_eq : v.val = t then a else y ⟨v.val - (t + 1), by omega⟩,
        mem_filter.mpr ⟨mem_univ _, fun i => dite_eq_left i.isLt, by
          dsimp only
          rw [dite_eq_right (Nat.lt_irrefl t), dite_eq_left rfl]
          exact (mem_sdiff.mp (mem_product.mp hay).1).2⟩,
        Prod.ext
          (by
            dsimp only
            rw [dite_eq_right (Nat.lt_irrefl t), dite_eq_left rfl]) <|
          funext fun j => by
            dsimp only
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            congr 1
            ext
            dsimp
            omega⟩)
  rw [hbij, card_product, Finset.card_sdiff_of_subset (subset_univ S₀), card_univ, card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- **Kasami–Lin–Peterson theorem (1968), unit-exact attainment:** for every finite field `F` and
all `n d : ℕ`, there exists `P : MvPolynomial (Fin n) F` with `P.totalDegree ≤ d` attaining exact
Hamming weight `kasamiLinPetersonWeight (Fintype.card F) n d`. -/
theorem exists_ncard_eval_ne_zero_eq_kasamiLinPetersonWeight (F : Type u) [Field F] [Fintype F]
    (n d : ℕ) :
    ∃ P : MvPolynomial (Fin n) F,
      P.totalDegree ≤ d ∧
      Set.ncard {x : Fin n → F | eval x P ≠ 0} =
        kasamiLinPetersonWeight (Fintype.card F) n d := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  by_cases htop : n * (q - 1) ≤ d
  · let P : MvPolynomial (Fin n) F := ∏ v : Fin n, (1 - (X v) ^ (q - 1))
    obtain ⟨hP_deg0, hP_nz0⟩ := prod_one_sub_X_pow_spec (F := F) (id : Fin n → Fin n)
    have hncard : Set.ncard {x : Fin n → F | eval x P ≠ 0} = 1 := by
      have hs : ({x : Fin n → F | eval x P ≠ 0} : Set _) = {0} := by
        ext x
        simpa only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff, Pi.zero_apply,
          id_eq] using hP_nz0 x
      rw [hs, Set.ncard_singleton]
    refine ⟨P, hP_deg0.trans htop, ?_⟩
    dsimp only [kasamiLinPetersonWeight]
    rw [ite_eq_left htop, hncard]
  · set t := d / (q - 1)
    set s := d % (q - 1)
    have hd_eq : t * (q - 1) + s = d := by
      simpa [mul_comm] using Nat.div_add_mod d (q - 1)
    have ht_lt : t < n := by
      by_contra hge
      have : n * (q - 1) ≤ t * (q - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hs_le_card : s ≤ #(univ : Finset F) := by
      rw [card_univ]
      exact (Nat.mod_lt d (show 0 < q - 1 by omega)).le.trans (Nat.sub_le q 1)
    obtain ⟨S₀, _, hS₀_card⟩ :=
      Finset.exists_subset_card_eq (s := (univ : Finset F)) hs_le_card
    let v_t : Fin n := ⟨t, ht_lt⟩
    let f_t : Fin t → Fin n := fun i => ⟨i.val, i.isLt.trans ht_lt⟩
    let P₁ : MvPolynomial (Fin n) F := ∏ i : Fin t, (1 - (X (f_t i)) ^ (q - 1))
    let P₂ : MvPolynomial (Fin n) F := ∏ a ∈ S₀, (X v_t - C a)
    obtain ⟨hP₁_deg, hP₁_nz⟩ := prod_one_sub_X_pow_spec (F := F) f_t
    have hP₁_deg' : P₁.totalDegree ≤ t * (q - 1) := hP₁_deg
    have hP_deg : (P₁ * P₂).totalDegree ≤ d := by
      dsimp only [P₂]
      total_degree [hP₁_deg', hS₀_card]
    have hset : {x : Fin n → F | eval x (P₁ * P₂) ≠ 0} =
        {x : Fin n → F | (∀ i : Fin t, x (f_t i) = 0) ∧ x v_t ∉ S₀} := by
      ext x
      dsimp only [P₂]
      rw [Set.mem_ofPred_eq, map_mul, mul_ne_zero_iff, hP₁_nz x, map_prod,
        Finset.prod_ne_zero_iff]
      exact and_congr_right fun _ => by simp [sub_ne_zero]
    refine ⟨P₁ * P₂, hP_deg, ?_⟩
    rw [hset, card_filter_prefix_zero_and_mem ht_lt S₀, hS₀_card, kasamiLinPetersonWeight,
      ite_eq_right htop]

/-- **Warning's second theorem (1935):** over every finite field `F`, if a system `P₁, …, Pᵣ` in
`n` variables with `(P i).totalDegree ≤ d i` has at least one common zero in `Fⁿ`, then it has at
least `Fintype.card F ^ (n - ∑ i, d i)` common zeros. -/
theorem card_pow_le_ncard_common_zeros (F : Type u) [Field F] [Fintype F]
    {n r : ℕ} (P : Fin r → MvPolynomial (Fin n) F) (d : Fin r → ℕ)
    (hdeg : ∀ i : Fin r, (P i).totalDegree ≤ d i)
    (hne : ∃ x : Fin n → F, ∀ i : Fin r, eval x (P i) = 0) :
    Fintype.card F ^ (n - ∑ i : Fin r, d i) ≤
      Set.ncard {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := by omega
  set S := ∑ i : Fin r, d i
  let Q : MvPolynomial (Fin n) F := ∏ i : Fin r, (1 - (P i) ^ (q - 1))
  have hQ_deg : Q.totalDegree ≤ S * (q - 1) := by
    dsimp only [Q]
    total_degree [hdeg]
    rw [← Finset.mul_sum, mul_comm]
  have hQ_iff (x : Fin n → F) : eval x Q ≠ 0 ↔ ∀ i : Fin r, eval x (P i) = 0 :=
    eval_prod_one_sub_pow_ne_zero_iff P x
  obtain ⟨x₀, hx₀⟩ := hne
  have hklp := kasamiLinPetersonWeight_le_ncard_eval_ne_zero F Q hQ_deg ⟨x₀, (hQ_iff x₀).mpr hx₀⟩
  have hset : {x : Fin n → F | eval x Q ≠ 0} = {x : Fin n → F | ∀ i : Fin r, eval x (P i) = 0} := by
    ext x
    simp [hQ_iff]
  rw [hset] at hklp
  have hklp_val : kasamiLinPetersonWeight q n (S * (q - 1)) = q ^ (n - S) := by
    dsimp only [kasamiLinPetersonWeight]
    by_cases hle : n ≤ S
    · rw [ite_eq_left (Nat.mul_le_mul_right (q - 1) hle), Nat.sub_eq_zero_of_le hle, pow_zero]
    · have hlt : ¬(n * (q - 1) ≤ S * (q - 1)) := by
        have : (S + 1) * (q - 1) ≤ n * (q - 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      rw [ite_eq_right hlt, Nat.mul_mod_left, Nat.sub_zero, Nat.mul_div_cancel S hq1_pos,
        ← pow_succ', show n - 1 - S + 1 = n - S by omega]
  rwa [hklp_val] at hklp

end Cslib.FieldTheory.Finite
