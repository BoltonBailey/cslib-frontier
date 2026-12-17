/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Hamming Codes, Binary Repetition Codes, and Radius-1 Classification

This module develops the constructive families and radius-`1` classification needed for the
Tietäväinen–van Lint–Zinoviev–Leontiev prime-power perfect-code classification:

* Alphabet transport for `IsPerfectCode` (`isPerfectCode_equiv_alphabet`),
* Binary odd-length repetition codes (`exists_binaryRepetition_perfect`),
* General `q`-ary projective Hamming `1`-perfect codes over `GaloisField p f`
  (`exists_hamming_perfect`),
* Trivial (`#C = 1`) vs. nontrivial (`#C ≥ 2`) threshold lemmas,
* Prime-power sphere-packing volume factorization (`sphereVol_eq_prime_pow_of_isPerfectCode`),
* Complete `e = 1` prime-power classification (`primePow_e_eq_one_classification`).

## Main definitions

* `Cslib.Code.TietavainenGolay.sphereVol`: closed Hamming ball volume
  `∑ j ≤ e, C(n, j) * (q - 1)^j`.

## Main results

* `Cslib.Code.TietavainenGolay.exists_binaryRepetition_perfect`: existence of an `e`-perfect
  binary repetition code of length `2e + 1` and cardinality `2`.
* `Cslib.Code.TietavainenGolay.exists_hamming_perfect`: existence of a `1`-perfect `q`-ary
  Hamming code of length `(q^r - 1) / (q - 1)` over any prime-power alphabet `|α| = p^f`.
* `Cslib.Code.TietavainenGolay.primePow_e_eq_one_classification`: every `1`-perfect code of
  length `n ≥ 2` over a prime-power alphabet has `q`-ary Hamming parameters.

## Implementation notes

* The projective Hamming parity-check construction is factored through normalized projective
  columns (`projectiveCols`), whose cardinality identity (`card_projectiveCols_mul`) and pairwise
  linear independence (`hammingParityCheck_minWeight_ge_three`) give a direct proof of minimum
  weight `≥ 3` and `1`-perfection.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Sphere Volume, Alphabet Transport, and Binary Repetition Codes -/

/-- Closed Hamming ball volume `∑ j ∈ range (e + 1), C(n, j) * (q - 1)^j`. -/
@[expose] def sphereVol (q n e : ℕ) : ℕ :=
  ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j

/-- Transporting an `e`-perfect code along a bijection of alphabets preserves cardinality and
`e`-perfection. -/
lemma isPerfectCode_equiv_alphabet {α : Type u} {β : Type*}
    [DecidableEq α] [DecidableEq β] {n e : ℕ} (eqv : α ≃ β)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    (C.image fun c i => eqv (c i)).card = C.card ∧
      IsPerfectCode e (C.image fun c i => eqv (c i)) := by
  let f : (Fin n → α) → (Fin n → β) := fun c i => eqv (c i)
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    funext i
    exact eqv.injective (congr_fun h i)
  have hdist : ∀ x y : Fin n → α, codeWordDist (f x) (f y) = codeWordDist x y := by
    intro x y
    unfold codeWordDist
    congr 1
    ext i
    simp [f, eqv.injective.ne_iff]
  refine ⟨Finset.card_image_of_injective C hf_inj, ?_⟩
  intro z
  let z' : Fin n → α := fun i => eqv.symm (z i)
  have hfz' : f z' = z := by
    funext i
    simp [f, z']
  obtain ⟨c, ⟨hcC, hdzc⟩, huniq⟩ := hC z'
  refine ⟨f c, ⟨Finset.mem_image_of_mem f hcC, by
    rw [← hfz', hdist]
    exact hdzc⟩, ?_⟩
  rintro y ⟨hy, hzy⟩
  obtain ⟨c', hc'C, rfl⟩ := Finset.mem_image.mp hy
  rw [← hfz', hdist] at hzy
  rw [huniq c' ⟨hc'C, hzy⟩]

/-- Binomial half-sum identity `2 * ∑_{j=0}^e C(2e + 1, j) = 2^(2e + 1)`. -/
lemma binary_half_choose_sum (e : ℕ) :
    2 * ∑ j ∈ range (e + 1), (2 * e + 1).choose j = 2 ^ (2 * e + 1) := by
  have htot : ∑ j ∈ range (2 * e + 2), (2 * e + 1).choose j = 2 ^ (2 * e + 1) :=
    Nat.sum_range_choose (2 * e + 1)
  have h2e : 2 * e + 2 = (e + 1) + (e + 1) := by omega
  have hsplit : ∑ j ∈ range (2 * e + 2), (2 * e + 1).choose j =
      (∑ j ∈ range (e + 1), (2 * e + 1).choose j) +
      (∑ j ∈ range (e + 1), (2 * e + 1).choose (e + 1 + j)) := by
    rw [h2e, Finset.sum_range_add]
  have hsym : ∑ j ∈ range (e + 1), (2 * e + 1).choose (e + 1 + j) =
      ∑ j ∈ range (e + 1), (2 * e + 1).choose j := by
    refine Finset.sum_bij (fun j _ => e - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj_lt := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := Finset.mem_range.mp hj₁
      have h2 := Finset.mem_range.mp hj₂
      omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨e - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      have hsub : 2 * e + 1 - (e - j) = e + 1 + j := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
  rw [hsplit, hsym] at htot
  omega

/-- Existence of an `e`-perfect binary repetition code of length `2e + 1` and size `2`. -/
lemma exists_binaryRepetition_perfect {α : Type u} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = 2) (e : ℕ) :
    ∃ C : Finset (Fin (2 * e + 1) → α), C.card = 2 ∧ IsPerfectCode e C := by
  let C2 : Finset (Fin (2 * e + 1) → ZMod 2) := {0, fun _ => 1}
  have hne : (0 : Fin (2 * e + 1) → ZMod 2) ≠ (fun _ => 1) := by
    intro h
    have h01 : (0 : ZMod 2) = 1 := congr_fun h ⟨0, by omega⟩
    have h01_ne : (0 : ZMod 2) ≠ 1 := by decide
    exact h01_ne h01
  have hC2card : C2.card = 2 := Finset.card_pair hne
  have hC2perf : IsPerfectCode e C2 := by
    apply isPerfectCode_of_minDist_of_card
    · intro c₁ hc₁ c₂ hc₂ hcne
      have hdist01 : codeWordDist (0 : Fin (2 * e + 1) → ZMod 2) (fun _ => 1) = 2 * e + 1 := by
        unfold codeWordDist
        have hall : (univ.filter fun i : Fin (2 * e + 1) => (0 : ZMod 2) ≠ 1) = univ := by
          ext i
          simp
        change (univ.filter fun i : Fin (2 * e + 1) => (0 : ZMod 2) ≠ 1).card = 2 * e + 1
        rw [hall, Finset.card_univ, Fintype.card_fin]
      simp only [C2, mem_insert, mem_singleton] at hc₁ hc₂
      rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
      · exact absurd rfl hcne
      · omega
      · rw [codeWordDist_comm]
        omega
      · exact absurd rfl hcne
    · rw [hC2card, ZMod.card]
      simpa using binary_half_choose_sum e
  have eqv : ZMod 2 ≃ α := Fintype.equivOfCardEq (by rw [ZMod.card, hq])
  obtain ⟨hcard, hperf⟩ := isPerfectCode_equiv_alphabet eqv hC2perf
  exact ⟨_, hcard.trans hC2card, hperf⟩

/-! ### Projective `q`-ary Hamming Codes -/

section ProjectiveHamming

/-- Normalized projective column representatives in `Fin r → F`: vectors whose first nonzero
coordinate equals `1`. -/
private def projectiveCols (F : Type*) [Field F] [Fintype F] [DecidableEq F] (r : ℕ) :
    Finset (Fin r → F) :=
  univ.filter fun v : Fin r → F => ∃ k : Fin r, v k = 1 ∧ ∀ j : Fin r, j < k → v j = 0

/-- Scaling projective representatives by nonzero field elements bijects onto `(Fin r → F) \ {0}`,
giving `|projectiveCols F r| * (|F| - 1) = |F|^r - 1`. -/
private lemma card_projectiveCols_mul (F : Type*) [Field F] [Fintype F] [DecidableEq F] (r : ℕ) :
    (projectiveCols F r).card * (Fintype.card F - 1) = Fintype.card F ^ r - 1 := by
  set cols := projectiveCols F r
  set P := cols ×ˢ (univ.erase (0 : F))
  set U := (univ : Finset (Fin r → F)).erase 0
  have hbij : P.card = U.card := by
    refine Finset.card_bij (fun vc _ => vc.snd • vc.fst) ?_ ?_ ?_
    · rintro ⟨v, c⟩ hvc
      rcases Finset.mem_product.mp hvc with ⟨hv, hc⟩
      dsimp only at hv hc
      rcases (Finset.mem_filter.mp hv).right with ⟨k, hvk, _⟩
      have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).left
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, mem_univ _⟩
      have hk0 : c * v k = 0 := congr_fun h0 k
      rw [hvk, mul_one] at hk0
      exact hc0 hk0
    · rintro ⟨v₁, c₁⟩ h1 ⟨v₂, c₂⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨hv₁, hc₁⟩
      rcases Finset.mem_product.mp h2 with ⟨hv₂, hc₂⟩
      dsimp only at hv₁ hc₁ hv₂ hc₂ heq
      rcases (Finset.mem_filter.mp hv₁).right with ⟨k₁, hvk₁, hlt₁⟩
      rcases (Finset.mem_filter.mp hv₂).right with ⟨k₂, hvk₂, hlt₂⟩
      have hc₁0 : c₁ ≠ 0 := (Finset.mem_erase.mp hc₁).left
      have hc₂0 : c₂ ≠ 0 := (Finset.mem_erase.mp hc₂).left
      have hk : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | heqk | hgt
        · have hk1 : c₁ * v₁ k₁ = c₂ * v₂ k₁ := congr_fun heq k₁
          rw [hvk₁, mul_one, hlt₂ k₁ hlt, mul_zero] at hk1
          exact absurd hk1 hc₁0
        · exact heqk
        · have hk2 : c₁ * v₁ k₂ = c₂ * v₂ k₂ := congr_fun heq k₂
          rw [hvk₂, mul_one, hlt₁ k₂ hgt, mul_zero] at hk2
          exact absurd hk2.symm hc₂0
      subst hk
      have hc_eq : c₁ = c₂ := by
        have hk1 : c₁ * v₁ k₁ = c₂ * v₂ k₁ := congr_fun heq k₁
        rwa [hvk₁, hvk₂, mul_one, mul_one] at hk1
      subst hc_eq
      have hv_eq : v₁ = v₂ := by
        funext i
        exact mul_left_cancel₀ hc₁0 (congr_fun heq i)
      exact Prod.ext hv_eq rfl
    · intro w hw
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).left
      let suppW : Finset (Fin r) := univ.filter fun i => w i ≠ 0
      have hne : suppW.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hw0
        funext i
        by_contra hwi
        have hmem : i ∈ suppW := Finset.mem_filter.mpr ⟨mem_univ i, hwi⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
      let k : Fin r := suppW.min' hne
      have hk_mem : k ∈ suppW := Finset.min'_mem suppW hne
      have hwk : w k ≠ 0 := (Finset.mem_filter.mp hk_mem).right
      let v : Fin r → F := (w k)⁻¹ • w
      have hv_mem : v ∈ cols := by
        refine Finset.mem_filter.mpr ⟨mem_univ v, k, ?_, ?_⟩
        · simp [v, inv_mul_cancel₀ hwk]
        · intro j hj
          have hwj : w j = 0 := by
            by_contra hnz
            have hj_mem : j ∈ suppW := Finset.mem_filter.mpr ⟨mem_univ j, hnz⟩
            have hle : k ≤ j := Finset.min'_le suppW j hj_mem
            exact absurd hj (not_lt.mpr hle)
          simp [v, hwj]
      refine ⟨(v, w k), Finset.mem_product.mpr ⟨hv_mem,
        Finset.mem_erase.mpr ⟨hwk, mem_univ _⟩⟩, ?_⟩
      funext i
      simp [v, mul_inv_cancel_left₀ hwk]
  rw [Finset.card_product, Finset.card_erase_of_mem (mem_univ (0 : F)),
    Finset.card_univ] at hbij
  rw [Finset.card_erase_of_mem (mem_univ (0 : Fin r → F)), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin] at hbij
  exact hbij

/-- Distinct normalized projective columns are pairwise linearly independent, so every nonzero
vector in the parity-check kernel has Hamming weight at least `3`. -/
private lemma hammingParityCheck_minWeight_ge_three {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n r : ℕ} (eCol : Fin n ≃ projectiveCols F r)
    {c : Fin n → F} (hHc : ∀ i : Fin r, ∑ j : Fin n, c j * (eCol j).val i = 0)
    (hne : c ≠ 0) :
    3 ≤ codeWordWeight c := by
  have hpos : 1 ≤ codeWordWeight c := Nat.pos_of_ne_zero (mt codeWordWeight_eq_zero.mp hne)
  by_contra hlt
  have h12 : codeWordWeight c = 1 ∨ codeWordWeight c = 2 := by omega
  rcases h12 with hw1 | hw2
  · -- Weight `1` contradicts the leading-`1` coordinate of `(eCol j₀)`.
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hw1
    have hj₀m : j₀ ∈ univ.filter fun i => c i ≠ 0 := hj₀ ▸ mem_singleton_self j₀
    have hcj0 : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀m).right
    have hother : ∀ j : Fin n, j ≠ j₀ → c j = 0 := by
      intro j hjne
      by_contra hnz
      have hmem : j ∈ univ.filter fun k => c k ≠ 0 := Finset.mem_filter.mpr ⟨mem_univ j, hnz⟩
      rw [hj₀, mem_singleton] at hmem
      exact hjne hmem
    rcases (Finset.mem_filter.mp (eCol j₀).property).right with ⟨k, hvk, _⟩
    have h0 := hHc k
    rw [Finset.sum_eq_single j₀ (fun j _ h => by rw [hother j h, zero_mul])
      (fun h => absurd (mem_univ j₀) h), hvk, mul_one] at h0
    exact hcj0 h0
  · -- Weight `2` forces the two columns to be equal, contradicting injectivity of `eCol`.
    obtain ⟨j₁, j₂, hjne, hj12⟩ := Finset.card_eq_two.mp hw2
    have hj₁m : j₁ ∈ univ.filter fun i => c i ≠ 0 := hj12 ▸ Finset.mem_insert_self j₁ {j₂}
    have hj₂m : j₂ ∈ univ.filter fun i => c i ≠ 0 :=
      hj12 ▸ Finset.mem_insert_of_mem (mem_singleton_self j₂)
    have hcj1 : c j₁ ≠ 0 := (Finset.mem_filter.mp hj₁m).right
    have hcj2 : c j₂ ≠ 0 := (Finset.mem_filter.mp hj₂m).right
    have hother : ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ → c j = 0 := by
      intro j h1 h2
      by_contra hnz
      have hmem : j ∈ univ.filter fun k => c k ≠ 0 := Finset.mem_filter.mpr ⟨mem_univ j, hnz⟩
      rw [hj12, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
    have hrel : ∀ i : Fin r, c j₁ * (eCol j₁).val i + c j₂ * (eCol j₂).val i = 0 := by
      intro i
      have h0 := hHc i
      have hsum2 : ∑ j : Fin n, c j * (eCol j).val i =
          ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), c j * (eCol j).val i := by
        symm
        refine Finset.sum_subset (subset_univ _) fun j _ hnot => ?_
        simp only [mem_insert, mem_singleton, not_or] at hnot
        rw [hother j hnot.left hnot.right, zero_mul]
      rw [hsum2, Finset.sum_pair hjne] at h0
      exact h0
    rcases (Finset.mem_filter.mp (eCol j₁).property).right with ⟨k₁, hvk₁, hlt₁⟩
    rcases (Finset.mem_filter.mp (eCol j₂).property).right with ⟨k₂, hvk₂, hlt₂⟩
    have hk : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | heqk | hgt
      · have h := hrel k₁
        rw [hvk₁, hlt₂ k₁ hlt, mul_one, mul_zero, add_zero] at h
        exact absurd h hcj1
      · exact heqk
      · have h := hrel k₂
        rw [hvk₂, hlt₁ k₂ hgt, mul_one, mul_zero, zero_add] at h
        exact absurd h hcj2
    subst hk
    have hcsum : c j₁ + c j₂ = 0 := by
      have h := hrel k₁
      simpa [hvk₁, hvk₂] using h
    have hcol_eq : eCol j₁ = eCol j₂ := by
      ext i
      have hi := hrel i
      have hc2 : c j₂ = -c j₁ := eq_neg_of_add_eq_zero_right hcsum
      rw [hc2, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hcj1)
    exact hjne (eCol.injective hcol_eq)

/-- Existence of a `1`-perfect `q`-ary Hamming code of length `(q^r - 1) / (q - 1)` over any
prime-power alphabet `|α| = p^f`. -/
lemma exists_hamming_perfect {α : Type u} [Fintype α] [DecidableEq α]
    {p f r : ℕ} (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f) :
    ∃ C : Finset (Fin ((p ^ (f * r) - 1) / (p ^ f - 1)) → α),
      C.card = (p ^ f) ^ ((p ^ (f * r) - 1) / (p ^ f - 1) - r) ∧
      IsPerfectCode 1 C := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fintype (GaloisField p f) := Fintype.ofFinite (GaloisField p f)
  have hFcard : Fintype.card (GaloisField p f) = p ^ f :=
    (Nat.card_eq_fintype_card (α := GaloisField p f)).symm.trans (GaloisField.card p f (by omega))
  have hq_ge2 : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  -- Index the `n = (q^r - 1) / (q - 1)` normalized projective columns of `GF(p^f)^r`.
  let cols := projectiveCols (GaloisField p f) r
  have hcols_mul : cols.card * (p ^ f - 1) = p ^ (f * r) - 1 := by
    have h := card_projectiveCols_mul (GaloisField p f) r
    rwa [hFcard, ← pow_mul] at h
  set n := (p ^ (f * r) - 1) / (p ^ f - 1)
  have hcols_card : cols.card = n := by
    have hpos : 0 < p ^ f - 1 := by omega
    calc cols.card = (cols.card * (p ^ f - 1)) / (p ^ f - 1) :=
          (Nat.mul_div_cancel _ hpos).symm
      _ = n := by rw [hcols_mul]
  have hn_mul : n * (p ^ f - 1) = p ^ (f * r) - 1 := by
    rw [← hcols_card, hcols_mul]
  have hr_le_n : r ≤ n := by
    have hpow_ge : 1 + r * (p ^ f - 1) ≤ p ^ (f * r) := by
      rw [pow_mul]
      have hbern : ∀ m : ℕ, 1 + m * (p ^ f - 1) ≤ (p ^ f) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]
          have h1 : (1 + m * (p ^ f - 1)) * (p ^ f) ≤ (p ^ f) ^ m * p ^ f :=
            Nat.mul_le_mul_right _ ih
          have h2 : 1 + (m + 1) * (p ^ f - 1) ≤ (1 + m * (p ^ f - 1)) * (p ^ f) := by
            have hq1 : 1 ≤ p ^ f := by omega
            zify [hq1]
            have hnn : (0 : ℤ) ≤ (m : ℤ) * ((p : ℤ) ^ f - 1) ^ 2 := by positivity
            linarith
          exact h2.trans h1
      exact hbern r
    have h1 : r * (p ^ f - 1) ≤ n * (p ^ f - 1) := by omega
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  -- Build the surjective parity-check map `H` and verify its kernel is `1`-perfect.
  let eCol : Fin n ≃ cols := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hcols_card])).symm
  let H : (Fin n → GaloisField p f) →ₗ[GaloisField p f] (Fin r → GaloisField p f) :=
    { toFun := fun x i => ∑ j : Fin n, x j * (eCol j).val i
      map_add' := fun x y => by
        ext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s x => by
        ext i
        simp [mul_assoc, ← Finset.mul_sum] }
  have hH_surj : Function.Surjective H := by
    have hbasis : ∀ s : Fin r, Pi.single s (1 : GaloisField p f) ∈ cols := by
      intro s
      refine Finset.mem_filter.mpr ⟨mem_univ _, s, by simp, fun j hj => ?_⟩
      simp [ne_of_lt hj]
    intro y
    refine ⟨∑ s : Fin r, y s • Pi.single (eCol.symm ⟨Pi.single s 1, hbasis s⟩) 1, ?_⟩
    rw [map_sum]
    ext i
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ s : Fin r,
        H (Pi.single (eCol.symm ⟨Pi.single s 1, hbasis s⟩) 1) i =
          (Pi.single s (1 : GaloisField p f) : Fin r → GaloisField p f) i := by
      intro s
      change ∑ j : Fin n,
        (Pi.single (eCol.symm ⟨Pi.single s 1, hbasis s⟩)
          (1 : GaloisField p f) : Fin n → GaloisField p f) j * (eCol j).val i = _
      rw [Finset.sum_eq_single (eCol.symm ⟨Pi.single s 1, hbasis s⟩)]
      · simp
      · intro j _ hne
        simp [hne]
      · intro h
        exact absurd (mem_univ _) h
    simp_rw [hterm]
    simp [Pi.single_apply]
  let C : Submodule (GaloisField p f) (Fin n → GaloisField p f) := LinearMap.ker H
  have hfrC : Module.finrank (GaloisField p f) C = n - r := by
    have hs := LinearMap.finrank_range_add_finrank_ker H
    rw [LinearMap.range_eq_top.mpr hH_surj, finrank_top,
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hs
    exact Nat.eq_sub_of_add_eq' hs
  let Cfin : Finset (Fin n → GaloisField p f) := univ.filter fun x => x ∈ C
  have hCcard : Cfin.card = (p ^ f) ^ (n - r) := by
    rw [card_finset_of_submodule, hfrC, hFcard]
  have hperfF : IsPerfectCode 1 Cfin := by
    apply isPerfectCode_of_minDist_of_card
    · intro c₁ hc₁ c₂ hc₂ hne
      rw [codeWordDist_sub]
      have hmem : c₁ - c₂ ∈ C := C.sub_mem (Finset.mem_filter.mp hc₁).right
        (Finset.mem_filter.mp hc₂).right
      exact hammingParityCheck_minWeight_ge_three eCol
        (fun i => congr_fun (LinearMap.mem_ker.mp hmem) i) (sub_ne_zero.mpr hne)
    · rw [hCcard, hFcard]
      have hvol : ∑ j ∈ range 2, n.choose j * (p ^ f - 1) ^ j = p ^ (f * r) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]
        have hpos : 1 ≤ p ^ (f * r) := Nat.one_le_pow _ _ hp.pos
        omega
      rw [hvol, pow_mul, ← pow_add, Nat.sub_add_cancel hr_le_n]
  have eqv : GaloisField p f ≃ α := Fintype.equivOfCardEq (by rw [hFcard, hq])
  obtain ⟨hcard', hperf'⟩ := isPerfectCode_equiv_alphabet eqv hperfF
  exact ⟨_, hcard'.trans hCcard, hperf'⟩

end ProjectiveHamming

/-! ### Triviality Thresholds and Radius-1 Prime-Power Classification -/

section RadiusOne

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Any `e`-perfect code with length `n ≤ e` over a nonempty alphabet is trivial (`C.card = 1`). -/
lemma card_eq_one_of_le_of_isPerfectCode {n e : ℕ}
    (hq : 0 < Fintype.card α) (hne : n ≤ e) {C : Finset (Fin n → α)}
    (hC : IsPerfectCode e C) : C.card = 1 := by
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hq
  obtain ⟨c₀, ⟨hc₀C, _⟩, huniq⟩ := hC (fun _ => a₀)
  rw [Finset.card_eq_one]
  refine ⟨c₀, ?_⟩
  ext c
  simp only [mem_singleton]
  exact ⟨fun hc => huniq c ⟨hc, (codeWordDist_le_length _ _).trans hne⟩, fun h => h ▸ hc₀C⟩

/-- Any `e`-perfect code with `e < n` over an alphabet of size `≥ 2` has at least `2` codewords. -/
lemma two_le_card_of_lt_of_isPerfectCode {n e : ℕ}
    (hq : 2 ≤ Fintype.card α) (hlt : e < n) {C : Finset (Fin n → α)}
    (hC : IsPerfectCode e C) : 2 ≤ C.card := by
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  obtain ⟨c₀, ⟨hc₀C, _⟩, _⟩ := hC (fun _ => a₀)
  have hex_diff : ∀ i : Fin n, ∃ b : α, b ≠ c₀ i := by
    intro i
    have hcard_er : (univ.erase (c₀ i)).card = Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (univ.erase (c₀ i)).card)
    exact ⟨b, (Finset.mem_erase.mp hb).left⟩
  choose diff hdiff using hex_diff
  let z : Fin n → α := fun i => if i.val < e + 1 then diff i else c₀ i
  have hdz : codeWordDist z c₀ = e + 1 := by
    unfold codeWordDist
    have hfilt : (univ.filter fun i : Fin n => z i ≠ c₀ i) =
        univ.filter fun i : Fin n => i.val < e + 1 := by
      ext i
      simp only [mem_filter, mem_univ, true_and, z]
      by_cases hi : i.val < e + 1 <;> simp [hi, hdiff i]
    rw [hfilt]
    have hbij : (univ.filter fun i : Fin n => i.val < e + 1).card = (range (e + 1)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).right
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        have hke := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, hke⟩, rfl⟩
    rw [hbij, Finset.card_range]
  obtain ⟨c₁, ⟨hc₁C, hdz1⟩, _⟩ := hC z
  have hne : c₁ ≠ c₀ := by
    intro h
    rw [h, hdz] at hdz1
    omega
  have hsub : ({c₀, c₁} : Finset (Fin n → α)) ⊆ C := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({c₀, c₁} : Finset (Fin n → α)).card := (Finset.card_pair hne.symm).symm
    _ ≤ C.card := Finset.card_le_card hsub

/-- Over a prime-power alphabet `|α| = p^f`, the Hamming ball volume of an `e`-perfect code is a
power of `p`, and `|C|` is the complementary power of `p`. -/
lemma sphereVol_eq_prime_pow_of_isPerfectCode {p f n e : ℕ}
    (hp : Nat.Prime p) (hq : Fintype.card α = p ^ f)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    ∃ s : ℕ, s ≤ n * f ∧ sphereVol (p ^ f) n e = p ^ s ∧ C.card = p ^ (n * f - s) := by
  have hpack := card_mul_sphereVol_eq_of_isPerfectCode hC
  rw [hq, ← pow_mul, mul_comm f n] at hpack
  change C.card * sphereVol (p ^ f) n e = p ^ (n * f) at hpack
  have hdvd : sphereVol (p ^ f) n e ∣ p ^ (n * f) :=
    ⟨C.card, by
      rw [mul_comm (sphereVol (p ^ f) n e)]
      exact hpack.symm⟩
  obtain ⟨s, hs_le, hs_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  refine ⟨s, hs_le, hs_eq, ?_⟩
  have hpos : 0 < p ^ s := Nat.pow_pos hp.pos
  have hmul : C.card * p ^ s = p ^ (n * f - s) * p ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hs_le, ← hs_eq, hpack]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- Every `1`-perfect code of length `n ≥ 2` over a prime-power alphabet `|α| = p^f` has `q`-ary
Hamming parameters `n = (p^(f*r) - 1) / (p^f - 1)` for some `r ≥ 2`. -/
lemma primePow_e_eq_one_classification {p f n : ℕ}
    (hp : Nat.Prime p) (hf : 1 ≤ f) (hq : Fintype.card α = p ^ f)
    (hn : 2 ≤ n) {C : Finset (Fin n → α)} (hC : IsPerfectCode 1 C) :
    ∃ r : ℕ, 2 ≤ r ∧ n = (p ^ (f * r) - 1) / (p ^ f - 1) ∧ C.card = (p ^ f) ^ (n - r) := by
  have hq2 : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  obtain ⟨s, hs_le, hvol, hcard⟩ := sphereVol_eq_prime_pow_of_isPerfectCode hp hq hC
  have hvol1 : sphereVol (p ^ f) n 1 = 1 + n * (p ^ f - 1) := by
    unfold sphereVol
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hvol1] at hvol
  -- Show `f ∣ s` by reducing `p^s ≡ 1 (mod p^f - 1)`.
  set r := s / f
  set t := s % f
  have hst : s = f * r + t := (Nat.div_add_mod s f).symm
  have ht_lt : t < f := Nat.mod_lt s (by omega)
  have hmod_fr : p ^ (f * r) % (p ^ f - 1) = 1 % (p ^ f - 1) := by
    rw [pow_mul]
    have hq_mod : p ^ f % (p ^ f - 1) = 1 % (p ^ f - 1) := by
      have h1 : p ^ f = 1 + 1 * (p ^ f - 1) := by omega
      conv_lhs =>
        arg 1
        rw [h1]
      exact Nat.add_mul_mod_self_right 1 1 (p ^ f - 1)
    induction r with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih, hq_mod, ← Nat.mul_mod, one_mul]
  have hps_mod : p ^ s % (p ^ f - 1) = 1 % (p ^ f - 1) := by
    rw [← hvol, Nat.add_mul_mod_self_right]
  have hpt_mod : p ^ t % (p ^ f - 1) = 1 % (p ^ f - 1) := by
    rw [hst, pow_add, Nat.mul_mod, hmod_fr, ← Nat.mul_mod, one_mul] at hps_mod
    exact hps_mod
  have hpt_lt : p ^ t < p ^ f := Nat.pow_lt_pow_right hp.one_lt ht_lt
  have hpt_pos : 1 ≤ p ^ t := Nat.one_le_pow _ _ hp.pos
  have ht0 : t = 0 := by
    by_contra htne
    have hq_ge3 : 3 ≤ p ^ f := by
      have hf2 : 2 ≤ f := by omega
      calc 3 ≤ 2 ^ 2 := by decide
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
        _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf2
    have h1lt : 1 < p ^ f - 1 := by omega
    have hpt_ge2 : 2 ≤ p ^ t := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
    by_cases hpt_eq : p ^ t = p ^ f - 1
    · rw [hpt_eq, Nat.mod_self, Nat.mod_eq_of_lt h1lt] at hpt_mod
      omega
    · have hpt_lt' : p ^ t < p ^ f - 1 := by omega
      rw [Nat.mod_eq_of_lt hpt_lt', Nat.mod_eq_of_lt h1lt] at hpt_mod
      omega
  have hs_eq : s = f * r := by omega
  rw [hs_eq] at hvol hs_le hcard
  -- Solve for `n`, verify `r ≥ 2`, and rewrite `|C|` as `(p^f)^(n - r)`.
  have hn_eq : n = (p ^ (f * r) - 1) / (p ^ f - 1) := by
    have hpos : 0 < p ^ f - 1 := by omega
    have hmul : n * (p ^ f - 1) = p ^ (f * r) - 1 := by omega
    calc n = (n * (p ^ f - 1)) / (p ^ f - 1) := (Nat.mul_div_cancel n hpos).symm
      _ = (p ^ (f * r) - 1) / (p ^ f - 1) := by rw [hmul]
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr01 : r = 0 ∨ r = 1 := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (by omega)
    rcases hr01 with hr0 | hr1
    · rw [hr0, mul_zero, pow_zero] at hvol
      have hpos_mul : 1 ≤ n * (p ^ f - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · rw [hr1, mul_one] at hvol
      have hge : 1 + 2 * (p ^ f - 1) ≤ 1 + n * (p ^ f - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) 1
      omega
  refine ⟨r, hr2, hn_eq, ?_⟩
  have hrn : r ≤ n := by
    have hmul : r * f ≤ n * f := by
      rw [mul_comm]
      exact hs_le
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  rw [hcard, ← pow_mul, mul_comm f (n - r), Nat.sub_mul, mul_comm r f]

end RadiusOne

end Cslib.Code.TietavainenGolay
