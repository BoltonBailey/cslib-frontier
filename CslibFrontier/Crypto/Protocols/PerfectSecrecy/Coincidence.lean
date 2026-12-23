/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Vigenere
public import CslibFrontier.Probability.IID.CollisionCount

/-!
# Coincidences of the Vigenère cipher: the kappa test and the mutual index

**The kappa test.** Write a word against itself shifted by `s` places and count the columns where
the two copies agree: `coincidencesAt s x`.
* `coincidencesAt_vigenereWord_of_dvd`: at a shift that the period `p` divides, both copies are
  under the same key letter, so a Vigenère cryptogram has exactly the plaintext's coincidences.
* `sum_iid_mul_coincidencesAt`: for `n` letters drawn independently from `μ` and a shift `s > 0`,
  the expected number of coincidences is `(n − s)` times the collision probability `∑ₐ μ(a)²`.
* `sum_coincidencesAt_vigenereWord`, `sum_mul_coincidencesAt_vigenereWord`: at a shift the period
  does not divide, the copies are under different key letters, and over all keys of period `p` the
  count is `(n − s) |G|^(p − 1)` whatever the plaintext: with a uniformly random key the expected
  number of coincidences is `(n − s) / |G|`, the rate of random text.
* `collisionCount_eq_sum_coincidencesAt`: a word's collisions are its coincidences summed over
  every shift, so `sum_collisionCount_vigenereWord` gives the collisions of a Vigenère cryptogram
  over all keys, exactly.

Kullback [Kullback, §24a–f, pp. 81–83, and §26b, pp. 84–85][Kullback1938] counts the
coincidences between superimposed texts. He says that texts enciphered so that letters the same
distance from the start undergo the same encipherment show the same coincidences as the plaintexts
(§24a), which is `coincidencesAt_vigenereWord_of_dvd`; that two letters drawn at random coincide
with probability the sum of the squares of the letter probabilities, so that `N` superimposed pairs
give `N p` coincidences on average (§24b–f), which is `sum_iid_mul_coincidencesAt` for two
independent texts; and he gives the expected numbers for rows a period apart and for random text
(§26b). Friedman [Friedman, p. 11][Friedman1935] says that at the true period the repetitions in a
column come from the same secondary alphabet, and his footnote 3 there gives the ratios `.066` and
`.038`, from his and Kullback's later analyses. Neither states the counts over all keys for a fixed
plaintext, nor that a word's collisions are its coincidences summed over the shifts.

**The mutual index.** Stinson and Paterson's `M_g` [Stinson and Paterson, eq. (2.1),
p. 47][StinsonPaterson2019] compares the letter frequencies of a column, slid back by `g`, with a
letter distribution `μ`: `mutualIndex μ y g`.
* `sum_iid_mul_mutualIndex`: for a column of `n > 0` letters drawn independently from `μ` and
  shifted by `k`, the expected `M_g` is `∑ₐ μ(a) μ(a + g − k)`.
* `sum_iid_mul_mutualIndex_le`, `sum_iid_mul_mutualIndex_eq_iff`: it is at most the collision
  probability [Stinson and Paterson, Exercise 2.22, p. 55][StinsonPaterson2019], an instance of the
  rearrangement inequality of part (a) with `q = p`. It is reached at `g = k`, and at no other `g`
  unless `μ` is invariant under the shift by `g − k`; the equality case is not in the book. The
  proof gives the shortfall exactly, as half the squared distance from `μ` to its shift.

## Main definitions

* `coincidencesAt`: the coincidences of a word at a shift.
* `mutualIndex`: Stinson and Paterson's `M_g`.

## Main results

* `coincidencesAt_vigenereWord_of_dvd`, `sum_iid_mul_coincidencesAt`,
  `sum_coincidencesAt_vigenereWord`, `sum_mul_coincidencesAt_vigenereWord`,
  `collisionCount_eq_sum_coincidencesAt`, `sum_collisionCount_vigenereWord`.
* `sum_iid_mul_mutualIndex`, `sum_iid_mul_mutualIndex_le`, `sum_iid_mul_mutualIndex_eq_iff`.

## References

* [S. Kullback, *Statistical Methods in Cryptanalysis*][Kullback1938]
* [W. F. Friedman, *The Index of Coincidence and Its Applications in
  Cryptanalysis*][Friedman1935]
* [D. R. Stinson and M. B. Paterson, *Cryptography: Theory and Practice*][StinsonPaterson2019]
-/

public section

namespace Cslib.Crypto.Protocols.PerfectSecrecy

open Finset Cslib.Probability.PMF

/-! ### Coincidences at a shift -/

section Shift

variable {α : Type*} [DecidableEq α]

/-- The coincidences of a word with itself shifted by `s` places: the positions `i` with
`x i = x (i + s)`. -/
@[expose] def coincidencesAt {n : ℕ} (s : ℕ) (x : Fin n → α) : ℕ :=
  #{i : Fin (n - s) | x ⟨i, by omega⟩ = x ⟨i + s, by omega⟩}

/-- **Collisions from coincidences.** A word's collisions are its coincidences summed over every
shift: each pair of equal positions `i < j` is counted once, at the shift `j − i`. -/
theorem collisionCount_eq_sum_coincidencesAt {n : ℕ} (x : Fin n → α) :
    collisionCount x = ∑ s ∈ Ico 1 n, coincidencesAt s x := by
  unfold collisionCount coincidencesAt
  rw [← card_sigma]
  refine card_bij' (fun ij h => ⟨ij.2 - ij.1, ⟨ij.1, by
      have := (mem_filter.1 h).2.1; simp only [Fin.lt_def] at this; omega⟩⟩)
    (fun si _ => (⟨si.2, by omega⟩, ⟨si.2 + si.1, by omega⟩)) ?_ ?_ ?_ ?_
  · intro ij h
    obtain ⟨hlt, heq⟩ := (mem_filter.1 h).2
    simp only [Fin.lt_def] at hlt
    simp only [mem_sigma, mem_Ico, mem_filter, mem_univ, true_and]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    convert heq using 2
    ext; simp only; omega
  · intro si h
    obtain ⟨h1, heq⟩ := mem_sigma.1 h
    obtain ⟨h1, -⟩ := mem_Ico.1 h1
    simp only [mem_filter, mem_univ, true_and] at heq
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
    exact ⟨by omega, heq⟩
  · intro ij h
    have := (mem_filter.1 h).2.1
    simp only [Fin.lt_def] at this
    ext
    · rfl
    · simp only; omega
  · intro si h
    obtain ⟨h1, -⟩ := mem_Ico.1 (mem_sigma.1 h).1
    obtain ⟨s, i⟩ := si
    have e : (i : ℕ) + s - i = s := by omega
    exact Sigma.ext e ((Fin.heq_ext_iff (congrArg (n - ·) e)).2 rfl)

end Shift

/-! ### The expected coincidences of independent letters -/

section IID

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two distinct positions of independent letters drawn from `p` agree with chance `∑ₐ p(a)²`. -/
private theorem sum_prod_mul_ite_eq (p : α → ℝ) (hp : ∑ a, p a = 1) {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) :
    ∑ w : Fin n → α, (∏ k, p (w k)) * (if w i = w j then 1 else 0) = ∑ a, p a ^ 2 := by
  have hind : ∀ w : Fin n → α, (if w i = w j then (1 : ℝ) else 0) =
      ∑ a, (if w i = a then 1 else 0) * (if w j = a then 1 else 0) := by
    simp_all
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let h : Fin n → α → ℝ := fun k c =>
    p c * ((if k = i then (if c = a then 1 else 0) else 1) *
      (if k = j then (if c = a then 1 else 0) else 1))
  have hw : ∀ w : Fin n → α, (∏ k, p (w k)) *
      ((if w i = a then 1 else 0) * (if w j = a then 1 else 0)) = ∏ k, h k (w k) := by
    intro w
    simp only [h, Finset.prod_mul_distrib]
    simp_all
  simp_rw [hw]
  rw [← Fintype.prod_sum (fun k c => h k c)]
  have hv : ∀ k, ∑ c, h k c = (if k = i then p a else 1) * (if k = j then p a else 1) := by
    intro k
    by_cases hki : k = i
    · simp [h, hki, hij]
    · by_cases hkj : k = j
      · simp [h, hkj, hij.symm]
      · simp [h, hki, hkj, hp]
  simp_rw [hv, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
  ring

/-- **The expected coincidences at a shift.** For `n` letters drawn independently from `μ` and a
shift `s > 0`, the expected number of coincidences at `s` is `(n − s)` times the collision
probability of `μ`. Kullback (§24b–f) gives this mean for two independent texts; here it is a word
against its own shift, whose pairs are not independent, but the mean is the same. -/
theorem sum_iid_mul_coincidencesAt (μ : PMF α) {n s : ℕ} (hs : 0 < s) :
    ∑ x, (iid μ n x).toReal * coincidencesAt s x = (n - s : ℕ) * collisionProbability μ := by
  rw [collisionProbability_eq_sum]
  simp_rw [coincidencesAt, card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ i : Fin (n - s), ∑ x : Fin n → α, (iid μ n x).toReal *
      ((if x ⟨i, by omega⟩ = x ⟨i + s, by omega⟩ then 1 else 0 : ℕ) : ℝ) =
        ∑ a, (μ a).toReal ^ 2 := by
    intro i
    rw [← sum_prod_mul_ite_eq (fun a => (μ a).toReal) (sum_toReal μ)
      (i := ⟨i, lt_of_lt_of_le i.isLt (Nat.sub_le n s)⟩)
      (j := ⟨(i : ℕ) + s, Nat.add_lt_of_lt_sub i.isLt⟩) (by simp only [ne_eq, Fin.mk.injEq]; omega)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [iid_apply, ENNReal.toReal_prod]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

end IID

/-! ### The kappa test for the Vigenère -/

section Vigenere

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {n p s : ℕ} [NeZero p]

/-- **The kappa test, exactly.** At a shift that the period `p` divides, a Vigenère cryptogram has
exactly the plaintext's coincidences (Kullback, §24a, says this of any encipherment that treats
letters the same distance from the start alike). -/
theorem coincidencesAt_vigenereWord_of_dvd (hs : p ∣ s) (k : Fin p → G) (m : Fin n → G) :
    coincidencesAt s (vigenereWord G n p k m) = coincidencesAt s m := by
  unfold coincidencesAt
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  obtain ⟨t, rfl⟩ := hs
  have hk : (Fin.ofNat p (i + p * t) : Fin p) = Fin.ofNat p i := by
    ext; simp [Nat.add_mul_mod_self_left]
  simp only [vigenereWord, hk, add_left_inj]

variable [Fintype G]

omit [NeZero p] in
/-- For two different key letters `a ≠ b`, the keys with `k a = k b + c` are as many as the keys
on the other `p − 1` letters. -/
private theorem card_key_eq_add {a b : Fin p} (hab : a ≠ b) (c : G) :
    Fintype.card {k : Fin p → G // k a = k b + c} = Fintype.card G ^ (p - 1) := by
  let e : {k : Fin p → G // k a = k b + c} ≃ ({j // j ≠ a} → G) :=
    { toFun k j := k.val j.val
      invFun r := ⟨fun j => if h : j = a then r ⟨b, hab.symm⟩ + c else r ⟨j, h⟩, by
        simp [hab.symm]⟩
      left_inv k := by
        ext j
        by_cases h : j = a
        · subst h; simp [k.prop]
        · simp [h]
      right_inv r := by
        funext ⟨j, hj⟩
        simp [hj] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl (· = a),
    Fintype.card_subtype_eq, Fintype.card_fin]

/-- **The kappa test at a shift the period does not divide.** Summed over all keys of period `p`,
the coincidences at the shift `s` of a Vigenère cryptogram of `n` letters are
`(n − s) |G|^(p − 1)`, whatever the plaintext. -/
theorem sum_coincidencesAt_vigenereWord (hs : ¬p ∣ s) (m : Fin n → G) :
    ∑ k : Fin p → G, coincidencesAt s (vigenereWord G n p k m) =
      (n - s) * Fintype.card G ^ (p - 1) := by
  simp_rw [coincidencesAt, card_filter]
  rw [Finset.sum_comm]
  have : ∀ i : Fin (n - s), ∑ k : Fin p → G,
      (if vigenereWord G n p k m ⟨i, by omega⟩ = vigenereWord G n p k m ⟨i + s, by omega⟩
        then 1 else 0) = Fintype.card G ^ (p - 1) := by
    intro i
    have hab : (Fin.ofNat p i : Fin p) ≠ Fin.ofNat p (i + s) := by
      intro h
      have h' : (i + s : ℕ) ≡ i + 0 [MOD p] := by
        simpa [Nat.ModEq, Fin.ext_iff] using h.symm
      exact hs (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ h'))
    rw [Finset.sum_boole, ← card_key_eq_add hab (m ⟨i + s, by omega⟩ - m ⟨i, by omega⟩),
      ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun k => ?_)
    simp only [vigenereWord]
    rw [← sub_eq_zero, ← sub_eq_zero (a := k _)]
    constructor <;> intro h <;> (convert h using 1; abel)
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **The rate of random text.** With a uniformly random key of period `p` and a shift `s` that `p`
does not divide, the expected number of coincidences at `s` in a Vigenère cryptogram of `n` letters
is `(n − s) / |G|`, whatever the plaintext. -/
theorem sum_mul_coincidencesAt_vigenereWord (hs : ¬p ∣ s) (m : Fin n → G) :
    ∑ k : Fin p → G, (1 / Fintype.card (Fin p → G) : ℝ) *
        coincidencesAt s (vigenereWord G n p k m) =
      (n - s : ℕ) / Fintype.card G := by
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_coincidencesAt_vigenereWord hs m,
    Fintype.card_fun, Fintype.card_fin]
  have hp : p = p - 1 + 1 := (Nat.sub_add_cancel (Nat.pos_of_neZero p)).symm
  conv_lhs => rw [hp]
  push_cast
  field_simp
  ring

/-- **The collisions of a Vigenère cryptogram, over all keys.** Summed over all keys of period `p`,
the shifts that `p` divides keep the plaintext's coincidences, and every other shift `s` gives
`(n − s) |G|^(p − 1)`, whatever the plaintext. -/
theorem sum_collisionCount_vigenereWord (m : Fin n → G) :
    ∑ k : Fin p → G, collisionCount (vigenereWord G n p k m) =
      ∑ s ∈ Ico 1 n, if p ∣ s then Fintype.card G ^ p * coincidencesAt s m
        else (n - s) * Fintype.card G ^ (p - 1) := by
  simp_rw [collisionCount_eq_sum_coincidencesAt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · simp [coincidencesAt_vigenereWord_of_dvd hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
  · exact sum_coincidencesAt_vigenereWord hs m

end Vigenere

/-! ### The mutual index -/

section MutualIndex

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- How far a rearrangement falls short: `∑ f(a)² − ∑ f(a) f(σ a)` is half the squared distance
from `f` to `f ∘ σ`. -/
private theorem sum_sq_sub_sum_mul_perm {ι : Type*} [Fintype ι] (f : ι → ℝ) (σ : Equiv.Perm ι) :
    ∑ a, f a ^ 2 - ∑ a, f a * f (σ a) = (∑ a, (f a - f (σ a)) ^ 2) / 2 := by
  have h : ∑ a, f (σ a) ^ 2 = ∑ a, f a ^ 2 := Equiv.sum_comp σ (fun a => f a ^ 2)
  have e : ∑ a, (f a - f (σ a)) ^ 2 =
      ∑ a, f a ^ 2 + ∑ a, f (σ a) ^ 2 - 2 * ∑ a, f a * f (σ a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, h]; ring

/-- Stinson and Paterson's `M_g` (eq. (2.1), p. 47): the letter frequencies of the column `y`, slid
back by `g`, against the letter distribution `μ`: `∑ₐ μ(a) f_{a+g} / n`. -/
@[expose] noncomputable def mutualIndex (μ : PMF G) {n : ℕ} (y : Fin n → G) (g : G) : ℝ :=
  (∑ a, (μ a).toReal * occurrenceCount y (a + g)) / n

/-- **The expected `M_g`.** For a column of `n > 0` letters drawn independently from `μ` and
shifted by `k`, `M_g` is expected to be `∑ₐ μ(a) μ(a + g − k)`. -/
theorem sum_iid_mul_mutualIndex (μ : PMF G) {n : ℕ} (hn : 0 < n) (k g : G) :
    ∑ x, (iid μ n x).toReal * mutualIndex μ (fun i => x i + k) g =
      ∑ a, (μ a).toReal * (μ (a + g - k)).toReal := by
  have hc : ∀ (x : Fin n → G) (a : G),
      (occurrenceCount (fun i => x i + k) (a + g) : ℝ) = occurrenceCount x (a + g - k) := by
    intro x a
    simp only [occurrenceCount_eq_sum, ← eq_sub_iff_add_eq]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp_rw [mutualIndex, hc, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ a, ∑ x : Fin n → G, (iid μ n x).toReal *
      ((μ a).toReal * (occurrenceCount x (a + g - k) : ℝ)) =
        (μ a).toReal * (n * (μ (a + g - k)).toReal) := by
    intro a
    rw [← sum_iid_mul_occurrenceCount μ (a + g - k) n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp_rw [this]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by field_simp

/-- **`M_g` is largest at the true shift** (Stinson and Paterson, Exercise 2.22). The expected
`M_g` of a column shifted by `k` is at most the collision probability of `μ`, its value at
`g = k`. -/
theorem sum_iid_mul_mutualIndex_le (μ : PMF G) {n : ℕ} (hn : 0 < n) (k g : G) :
    ∑ x, (iid μ n x).toReal * mutualIndex μ (fun i => x i + k) g ≤ collisionProbability μ := by
  rw [sum_iid_mul_mutualIndex μ hn, collisionProbability_eq_sum]
  have h := sum_sq_sub_sum_mul_perm (fun a => (μ a).toReal) (Equiv.addRight (g - k))
  have : 0 ≤ (∑ a, ((μ a).toReal - (μ (a + (g - k))).toReal) ^ 2) / 2 :=
    div_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _) zero_le_two
  simp only [Equiv.coe_addRight] at h
  simp only [add_sub_assoc]
  linarith

/-- **When `M_g` reaches the collision probability.** The expected `M_g` of a column shifted by `k`
equals the collision probability of `μ` exactly when `μ` is invariant under the shift by
`g − k`; so at `g = k`, and at no other `g` unless `μ` has that symmetry. -/
theorem sum_iid_mul_mutualIndex_eq_iff (μ : PMF G) {n : ℕ} (hn : 0 < n) (k g : G) :
    ∑ x, (iid μ n x).toReal * mutualIndex μ (fun i => x i + k) g = collisionProbability μ ↔
      ∀ a, μ (a + (g - k)) = μ a := by
  rw [sum_iid_mul_mutualIndex μ hn, collisionProbability_eq_sum]
  have h := sum_sq_sub_sum_mul_perm (fun a => (μ a).toReal) (Equiv.addRight (g - k))
  simp only [Equiv.coe_addRight] at h
  simp only [add_sub_assoc]
  have hsq : ∑ a, ((μ a).toReal - (μ (a + (g - k))).toReal) ^ 2 = 0 ↔
      ∀ a, μ (a + (g - k)) = μ a := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _]
    refine forall_congr' fun a => ?_
    simp only [mem_univ, forall_const, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
    rw [eq_comm, ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [← hsq]
  constructor
  · intro he; rw [he, sub_self] at h; linarith
  · intro hz; rw [hz, zero_div] at h; linarith

end MutualIndex

end Cslib.Crypto.Protocols.PerfectSecrecy
