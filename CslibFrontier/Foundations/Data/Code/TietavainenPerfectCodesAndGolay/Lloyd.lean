/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic

import Mathlib.Algebra.Polynomial.Roots

/-!
# All-Alphabet Nonlinear Lloyd's Theorem

This module proves Lloyd's theorem (`lloyd_theorem`) in full generality over arbitrary finite
alphabets `α` of cardinality `q ≥ 2` (prime power or composite) and for unrestricted
(not necessarily linear) `e`-perfect codes `C` of length `n ≥ e ≥ 1`.

Using purely rational orthogonal character kernels `charKer z T f ∈ ℚ` without roots of unity or
`Real`, it proves that Lloyd's polynomial `lloydPoly q n e` splits completely over `e` distinct
integer roots `1 ≤ x₀ < ⋯ < x_{e-1} ≤ n`.

## Main results

* `Cslib.Code.TietavainenGolay.lloydPoly_eq_krawtchouk_comp`: shifted Krawtchouk identity
  `lloydPoly q (m + 1) e = (krawtchoukPoly ℚ q m e).comp (X - 1)`.
* `Cslib.Code.TietavainenGolay.lloydPoly_eval_zero`,
  `Cslib.Code.TietavainenGolay.lloydPoly_eval_one`: boundary evaluations of `lloydPoly`.
* `Cslib.Code.TietavainenGolay.lloyd_theorem`: all-alphabet (`∀ q ≥ 2`) nonlinear Lloyd's
  theorem.

## Implementation notes

* The rational kernel `charKer z T f = ∏ i ∈ T, (if f i = z i then q - 1 else -1)` avoids
  complex roots of unity and works uniformly over any finite alphabet `α`.
* The proof of `lloyd_theorem` is factored into three conceptual stages: spherical ball summation
  (`sum_charKer_ball`), perfection annihilation of active Krawtchouk degrees
  (`lloydPoly_annihilates_charKer_sum`), and Krawtchouk-inversion lower bound `e ≤ S.card`
  (`card_active_krawtchouk_degrees_ge`).
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Rational Polynomial and Lloyd Polynomial Identities -/

section LloydPolyBasics

/-- Lloyd's polynomial is a shifted Krawtchouk polynomial:
`Ψ_e(X; m + 1, q) = K_e(X - 1; m, q)`. -/
lemma lloydPoly_eq_krawtchouk_comp (q m e : ℕ) :
    lloydPoly q (m + 1) e =
      (Polynomial.krawtchoukPoly ℚ (q : ℚ) m e).comp (Polynomial.X - 1) := by
  induction e with
  | zero => simp [lloydPoly]
  | succ e ih =>
    unfold lloydPoly at ih ⊢
    rw [Finset.sum_range_succ, ih, Polynomial.krawtchoukPoly_succ_sub]
    ring

private lemma lloydPoly_natDegree {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    (lloydPoly q (m + 1) e).natDegree = e := by
  rw [lloydPoly_eq_krawtchouk_comp, Polynomial.natDegree_comp,
    Polynomial.natDegree_krawtchoukPoly (by positivity) m e,
    ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]

private lemma lloydPoly_leadingCoeff {q : ℕ} (hq : 1 ≤ q) (m e : ℕ) :
    (lloydPoly q (m + 1) e).leadingCoeff = (-(q : ℚ)) ^ e * (e.factorial : ℚ)⁻¹ := by
  rw [lloydPoly_eq_krawtchouk_comp, ← Polynomial.C_1,
    Polynomial.leadingCoeff_comp (Polynomial.natDegree_X_sub_C (1 : ℚ) ▸ one_ne_zero),
    (Polynomial.monic_X_sub_C 1).leadingCoeff, one_pow, mul_one,
    Polynomial.leadingCoeff_krawtchoukPoly (by positivity) m e, div_eq_mul_inv]

/-- Evaluation of `lloydPoly q n e` at `0` equals the Hamming sphere-packing volume. -/
lemma lloydPoly_eval_zero (q n e : ℕ) :
    (lloydPoly q n e).eval 0 = ∑ j ∈ range (e + 1), (n.choose j : ℚ) * ((q : ℚ) - 1) ^ j := by
  rw [lloydPoly, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun j _ => Polynomial.eval_krawtchoukPoly_zero (q : ℚ) n j

/-- Evaluation of `lloydPoly q (m + 1) e` at `1` equals `C(m, e) * (q - 1)^e`. -/
lemma lloydPoly_eval_one (q m e : ℕ) :
    (lloydPoly q (m + 1) e).eval 1 = (m.choose e : ℚ) * ((q : ℚ) - 1) ^ e := by
  rw [lloydPoly_eq_krawtchouk_comp, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, sub_self, Polynomial.eval_krawtchoukPoly_zero]

end LloydPolyBasics

/-! ### Rational Character Kernel, Spherical Eigenfunctions, and Gram Identity -/

section CharacterKernel

variable {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}

private def charKer (z : Fin n → α) (T : Finset (Fin n)) (f : T → α) : ℚ :=
  ∏ i : T, if f i = z i.val then (Fintype.card α : ℚ) - 1 else -1

private lemma sum_charKer_single (a : α) :
    ∑ b : α, (if a = b then (Fintype.card α : ℚ) - 1 else -1) = 0 := by
  have hexp : ∀ b : α, (if a = b then (Fintype.card α : ℚ) - 1 else -1) =
      (if a = b then (Fintype.card α : ℚ) else 0) - 1 := fun b => by
    split_ifs <;> ring
  simp [hexp, sum_sub_distrib]

private def charKerFactor (T : Finset (Fin n)) (f : T → α) (i : Fin n) (a : α) : ℚ :=
  if hi : i ∈ T then (if f ⟨i, hi⟩ = a then (Fintype.card α : ℚ) - 1 else -1) else 1

private lemma charKer_eq_prod_univ (z : Fin n → α) (T : Finset (Fin n)) (f : T → α) :
    charKer z T f = ∏ i : Fin n, charKerFactor T f i (z i) := by
  rw [← prod_subset (subset_univ T) fun i _ hi => by simp [charKerFactor, hi],
    ← prod_coe_sort T, charKer]
  exact prod_congr rfl fun i _ => by simp [charKerFactor, i.property]

private lemma sum_charKer_univ {T : Finset (Fin n)} (hT : 1 ≤ T.card) (f : T → α) :
    ∑ z : Fin n → α, charKer z T f = 0 := by
  simp_rw [charKer_eq_prod_univ]
  rw [← Fintype.prod_sum]
  obtain ⟨i₀, hi₀⟩ := card_pos.mp hT
  refine prod_eq_zero (mem_univ i₀) ?_
  simpa [charKerFactor, hi₀] using sum_charKer_single (f ⟨i₀, hi₀⟩)

omit [DecidableEq α] in
private lemma sum_powersetCard_prod_ite (A : Finset (Fin n)) (k : ℕ) :
    ∑ B ∈ (univ : Finset (Fin n)).powersetCard k,
        ∏ i ∈ B, (if i ∈ A then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) =
      (Polynomial.krawtchoukPoly ℚ (Fintype.card α : ℚ) n k).eval (A.card : ℚ) := by
  have hK := Polynomial.sum_powersetCard_eq_eval_krawtchoukPoly (Fintype.card α : ℚ) A k
  rw [Fintype.card_fin] at hK
  rw [← hK]
  refine sum_congr rfl fun B hB => ?_
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, inter_comm]
  have h2 := card_filter_add_card_filter_not (s := B) (p := (· ∈ A))
  rw [filter_mem_eq_inter, inter_comm, (mem_powersetCard.mp hB).2] at h2
  rw [show (B.filter (· ∉ A)).card = k - (A ∩ B).card by omega]

private lemma sum_charKer_sphere (c : Fin n → α) (T : Finset (Fin n)) (f : T → α) (j : ℕ) :
    ∑ z ∈ univ.filter (fun z : Fin n → α => codeWordDist z c = j), charKer z T f =
      (Polynomial.krawtchoukPoly ℚ (Fintype.card α : ℚ) n j).eval (T.card : ℚ) *
        charKer c T f := by
  rw [sphere_eq_biUnion_fibers c j, sum_biUnion (pairwiseDisjoint_filter_eq _ _ _),
    ← sum_powersetCard_prod_ite T j, sum_mul]
  refine sum_congr rfl fun Δ _ => ?_
  rw [← sum_coe_sort, Fintype.sum_equiv (sphereFiberEquiv c Δ) _
    (fun g => (∏ i ∈ univ \ Δ, charKerFactor T f i (c i)) *
      ∏ i : Δ, charKerFactor T f i.val (g i).val) fun z => by
      rw [charKer_eq_prod_univ, ← prod_sdiff (subset_univ Δ), ← prod_coe_sort Δ]
      congr 1
      refine prod_congr rfl fun i hi => congrArg _ <| by_contra fun h =>
        (mem_sdiff.mp hi).2 ((mem_filter.mp z.property).2 ▸ mem_filter.mpr ⟨mem_univ i, h⟩),
    ← mul_sum, ← Fintype.prod_sum (fun (i : Δ) (a : {a : α // a ≠ c i.val}) =>
      charKerFactor T f i.val a.val)]
  have hinner : ∀ i : Δ,
      ∑ a : {a : α // a ≠ c i.val}, charKerFactor T f i.val a.val =
        (if i.val ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1) *
          charKerFactor T f i.val (c i.val) := fun i => by
    have hsum := Fintype.sum_eq_add_sum_subtype_ne (charKerFactor T f i.val) (c i.val)
    by_cases hiT : i.val ∈ T
    · simp only [charKerFactor, hiT, dite_true, ite_true] at hsum ⊢
      rw [sum_charKer_single] at hsum
      linarith
    · simp only [charKerFactor, hiT, dite_false, ite_false, sum_const, card_univ, nsmul_eq_mul,
        mul_one] at hsum ⊢
      linarith
  simp_rw [hinner, prod_mul_distrib,
    prod_coe_sort Δ (fun i => if i ∈ T then (-1 : ℚ) else (Fintype.card α : ℚ) - 1),
    prod_coe_sort Δ (fun i => charKerFactor T f i (c i))]
  rw [mul_left_comm, prod_sdiff (subset_univ Δ), ← charKer_eq_prod_univ]

/-- Summing `charKer z T f` over the closed Hamming ball of radius `e` around `c` multiplies
`charKer c T f` by the Lloyd eigenvalue `(lloydPoly |α| n e).eval T.card`. -/
private lemma sum_charKer_ball (c : Fin n → α) (T : Finset (Fin n)) (f : T → α) (e : ℕ) :
    ∑ z ∈ univ.filter (fun z => codeWordDist z c ≤ e), charKer z T f =
      (lloydPoly (Fintype.card α) n e).eval (T.card : ℚ) * charKer c T f := by
  rw [show (univ.filter fun z : Fin n → α => codeWordDist z c ≤ e) =
      (range (e + 1)).biUnion fun j => univ.filter fun z => codeWordDist z c = j by
    ext z
    simp, sum_biUnion (pairwiseDisjoint_filter_eq _ _ _)]
  simp_rw [sum_charKer_sphere, ← sum_mul]
  rw [lloydPoly, Polynomial.eval_finsetSum]

private lemma sum_charKer_gram_single (a b : α) :
    ∑ x : α, (if x = a then (Fintype.card α : ℚ) - 1 else -1) *
        (if x = b then (Fintype.card α : ℚ) - 1 else -1) =
      (Fintype.card α : ℚ) * (if a = b then (Fintype.card α : ℚ) - 1 else -1) := by
  set q : ℚ := (Fintype.card α : ℚ) with hq
  have hexp : ∀ x : α,
      (if x = a then q - 1 else -1) * (if x = b then q - 1 else -1) =
        (if x = a then (if a = b then q * q else 0) else 0) -
          (if x = a then q else 0) - (if x = b then q else 0) + 1 := fun x => by
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all <;> ring
  simp only [hexp, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul, mul_one, ← hq]
  split_ifs <;> ring

private lemma sum_charKer_gram (z c : Fin n → α) (k : ℕ) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ f : T → α, charKer z T f * charKer c T f =
      (Fintype.card α : ℚ) ^ k *
        (Polynomial.krawtchoukPoly ℚ (Fintype.card α : ℚ) n k).eval
          (codeWordDist z c : ℚ) := by
  let D : Finset (Fin n) := univ.filter fun i => z i ≠ c i
  change _ = (Fintype.card α : ℚ) ^ k *
    (Polynomial.krawtchoukPoly ℚ (Fintype.card α : ℚ) n k).eval (D.card : ℚ)
  rw [← sum_powersetCard_prod_ite D k, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  simp_rw [charKer, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : T) (x : α) =>
    (if x = z i.val then (Fintype.card α : ℚ) - 1 else -1) *
      (if x = c i.val then (Fintype.card α : ℚ) - 1 else -1))]
  simp_rw [sum_charKer_gram_single]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe, (mem_powersetCard.mp hT).2,
    prod_coe_sort T (fun i => if z i = c i then (Fintype.card α : ℚ) - 1 else -1)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases h : z i = c i <;> simp [D, h]

/-! ### Lloyd's Theorem -/

/-- For an `e`-perfect code `C`, any nonzero character sum at weight `k ≥ 1` forces `k` to be a
root of `lloydPoly |α| n e`. -/
private lemma lloydPoly_annihilates_charKer_sum {e : ℕ} {C : Finset (Fin n → α)}
    (hC : IsPerfectCode e C) {k : ℕ} (hk : 1 ≤ k) (T : Finset (Fin n)) (hTk : T.card = k)
    (f : T → α) :
    (lloydPoly (Fintype.card α) n e).eval (k : ℚ) * (∑ c ∈ C, charKer c T f) = 0 := by
  have huniv : (C.biUnion fun c => univ.filter fun z => codeWordDist z c ≤ e) = univ := by
    ext z
    simpa using (hC z).exists
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α))
      (fun c => univ.filter fun z => codeWordDist z c ≤ e) :=
    fun c₁ h₁ c₂ h₂ hne => disjoint_left.mpr fun z hz₁ hz₂ =>
      hne ((hC z).unique ⟨h₁, (mem_filter.mp hz₁).2⟩ ⟨h₂, (mem_filter.mp hz₂).2⟩)
  rw [← hTk, mul_sum, sum_congr rfl fun c _ => (sum_charKer_ball c T f e).symm,
    ← sum_biUnion hdisj, huniv, sum_charKer_univ (hTk ▸ hk) f]

/-- Active nonzero Krawtchouk degrees `k ∈ {1, …, m + 1}` whose dual character sum does not
vanish on `C`. -/
private def activeKrawtchoukDegrees {m : ℕ} (C : Finset (Fin (m + 1) → α)) : Finset ℕ :=
  (Icc 1 (m + 1)).filter fun k =>
    ∃ T ∈ (univ : Finset (Fin (m + 1))).powersetCard k,
      ∃ f : T → α, ∑ c ∈ C, charKer c T f ≠ 0

/-- Krawtchouk-inversion lower bound: an `e`-perfect code of length `m + 1 ≥ e` has at least `e`
active nonzero dual degrees `k ∈ {1, …, m + 1}` with nonvanishing character sums. -/
private lemma card_active_krawtchouk_degrees_ge {m e : ℕ}
    (hq : 2 ≤ Fintype.card α) (hen : e ≤ m + 1)
    {C : Finset (Fin (m + 1) → α)} (hC : IsPerfectCode e C) :
    e ≤ (activeKrawtchoukDegrees C).card := by
  classical
  set q := Fintype.card α
  have hq_ne : (q : ℚ) ≠ 0 := by positivity
  set S : Finset ℕ := activeKrawtchoukDegrees C
  by_contra hlt
  -- Construct a word `z` at exact distance `e` from some codeword `c₀ ∈ C`.
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₀, ⟨hc₀C, _⟩, _⟩ := hC (fun _ => Classical.arbitrary α)
  choose diff hdiff using fun i => exists_ne (c₀ i)
  obtain ⟨E, -, hEcard⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (m + 1))))
    (by simpa using hen)
  let z : Fin (m + 1) → α := fun i => if i ∈ E then diff i else c₀ i
  have hdzc0 : codeWordDist z c₀ = e := by
    rw [codeWordDist, show (univ.filter fun i => z i ≠ c₀ i) = E by
      ext i
      by_cases hi : i ∈ E <;> simp [z, hi, hdiff i], hEcard]
  -- Expand the annihilator `g(X) = ∏_{k ∈ S} (X - k)` in the Krawtchouk basis of degree `≤ S.card`.
  let g : Polynomial ℚ := ∏ k ∈ S, (Polynomial.X - Polynomial.C (k : ℚ))
  obtain ⟨lam, hlam⟩ := Polynomial.exists_coeffs_eq_sum_krawtchoukPoly hq_ne (m + 1) S.card g
    (by rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card])
  let A : ℕ → ℚ := fun k =>
    ∑ c ∈ C, (Polynomial.krawtchoukPoly ℚ (q : ℚ) (m + 1) k).eval (codeWordDist z c : ℚ)
  have hA_zero : ∀ k ∈ Icc 1 (m + 1), k ∉ S → A k = 0 := fun k hkIcc hkS =>
    (mul_eq_zero.mp <| show (q : ℚ) ^ k * A k = 0 by
      simp only [A, mul_sum, q]
      simp_rw [← sum_charKer_gram]
      rw [sum_comm]
      refine sum_eq_zero fun T hT => (sum_comm (s := C)).trans <| sum_eq_zero fun f _ => ?_
      rw [← mul_sum, by_contra fun hne => hkS (mem_filter.mpr ⟨hkIcc, T, hT, f, hne⟩),
        mul_zero]).resolve_left (pow_ne_zero k hq_ne)
  -- Krawtchouk orthogonality makes `∑_k g(k) A_k = 0`, contradicting `g(0) * |C| ≠ 0`.
  have htot0 : ∑ k ∈ range (m + 2), g.eval (k : ℚ) * A k = 0 := by
    simp only [hlam, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    simp_rw [mul_assoc, ← mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp_rw [A, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun c hcC => ?_
    rw [Polynomial.krawtchoukPoly_orth (q : ℚ) j (codeWordDist_le_length z c), ite_eq_right_iff]
    intro hjeq
    have hj_lt := mem_range.mp hj
    have hcc0 := (hC z).unique ⟨hcC, by omega⟩ ⟨hc₀C, hdzc0.le⟩
    rw [hcc0, hdzc0] at hjeq
    omega
  refine mul_ne_zero (a := g.eval 0) ?_
    (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨c₀, hc₀C⟩)) (Eq.trans ?_ htot0)
  · simp only [g, Polynomial.eval_prod, prod_ne_zero_iff, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub, neg_ne_zero, Nat.cast_ne_zero]
    exact fun k hkS => Nat.one_le_iff_ne_zero.mp (mem_Icc.mp (mem_filter.mp hkS).1).1
  · symm
    rw [sum_eq_single 0]
    · simp [A]
    · intro k hk hne
      by_cases hkS : k ∈ S
      · simp [g, Polynomial.eval_prod, prod_eq_zero hkS]
      · rw [hA_zero k (mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp (mem_range.mp hk)⟩) hkS, mul_zero]
    · simp

/-- General `q`-ary nonlinear Lloyd's theorem (Lloyd 1957; Lenstra 1972): for every finite
alphabet `α` of size `q ≥ 2`, every `1 ≤ e ≤ n`, and every `e`-perfect code `C`, Lloyd's polynomial
`lloydPoly q n e` has `e` distinct integer roots in `{1, …, n}` and splits completely over them. -/
theorem lloyd_theorem {e : ℕ}
    (hq : 2 ≤ Fintype.card α) (he1 : 1 ≤ e) (hen : e ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    ∃ x : Fin e → ℕ,
      StrictMono x ∧
      (∀ i : Fin e, 1 ≤ x i ∧ x i ≤ n) ∧
      (∀ i : Fin e, (lloydPoly (Fintype.card α) n e).eval (x i : ℚ) = 0) ∧
      Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly (Fintype.card α) n e =
        Polynomial.C ((Fintype.card α : ℚ) ^ e) *
          ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)) := by
  classical
  set q := Fintype.card α
  have hq1 : 1 ≤ q := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set P := lloydPoly q (m + 1) e
  set S : Finset ℕ := activeKrawtchoukDegrees C
  have hS_roots : ∀ k ∈ S, P.eval (k : ℚ) = 0 := fun k hkS => by
    rcases mem_filter.mp hkS with ⟨hkIcc, T, hT, f, hne⟩
    exact (mul_eq_zero.mp (lloydPoly_annihilates_charKer_sum hC
      (mem_Icc.mp hkIcc).1 T (mem_powersetCard.mp hT).2 f)).resolve_right hne
  have hPne : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp <|
    lloydPoly_leadingCoeff hq1 m e ▸
      mul_ne_zero (pow_ne_zero e (neg_ne_zero.mpr (by positivity))) (by positivity)
  let SQ : Finset ℚ := S.image Nat.cast
  have hSQ_le : SQ.val ≤ P.roots := (Multiset.le_iff_subset SQ.nodup).mpr fun r hr => by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (Finset.mem_def.mpr hr)
    exact (Polynomial.mem_roots hPne).mpr (hS_roots k hk)
  have hSQ_card : SQ.card = S.card := card_image_of_injective S Nat.cast_injective
  have hdeg : P.natDegree = e := lloydPoly_natDegree hq1 m e
  have hS_eq : S.card = e := le_antisymm
    (hSQ_card ▸ ((Multiset.card_le_card hSQ_le).trans (Polynomial.card_roots' P)).trans_eq hdeg)
    (card_active_krawtchouk_degrees_ge hq hen hC)
  have hroots_eq : P.roots = SQ.val :=
    (Multiset.eq_of_le_of_card_le hSQ_le ((Polynomial.card_roots' P).trans_eq
      (by rw [hdeg, ← hS_eq, ← hSQ_card, Finset.card_def]))).symm
  let emb : Fin e ↪o ℕ := S.orderEmbOfFin hS_eq
  refine ⟨emb, emb.strictMono,
    fun i => mem_Icc.mp (mem_filter.mp (orderEmbOfFin_mem S hS_eq i)).1,
    fun i => hS_roots (emb i) (orderEmbOfFin_mem S hS_eq i), ?_⟩
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (by rw [hroots_eq, ← Finset.card_def, hSQ_card, hS_eq, hdeg] : P.roots.card = P.natDegree)
  have hSim : S = univ.image emb := by
    ext k
    simp [emb]
  rw [← hsplit, hroots_eq, show (SQ.val.map fun r => Polynomial.X - Polynomial.C r).prod =
      ∏ r ∈ SQ, (Polynomial.X - Polynomial.C r) from rfl,
    prod_image fun _ _ _ _ h => Nat.cast_injective h, hSim,
    prod_image fun _ _ _ _ h => emb.injective h,
    lloydPoly_leadingCoeff hq1 m e, ← mul_assoc, ← map_mul]
  congr 2
  rw [mul_assoc, mul_left_comm (e.factorial : ℚ), mul_inv_cancel₀ (by positivity), mul_one,
    ← mul_pow, neg_mul_neg, one_mul]

end CharacterKernel

end Cslib.Code.TietavainenGolay
