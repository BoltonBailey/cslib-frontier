/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Vigenere
public import CslibFrontier.Probability.IID.CollisionCount
public import CslibFrontier.Probability.IID.CrossCollisionCount
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Leakage
import Mathlib.Data.Int.CardIntervalMod

/-!
# Coincidences of the Vigenère cipher: the kappa test, the mutual index, cyclic shifts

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

**Cyclic shifts.** Write a word of `n` letters on a circle, turn it by `r` places against a second
word, and count the places where they agree: `cyclicCoincidencesAt r x y`. Bauer calls this count,
divided by `n`, the Kappa of the two texts.
* `sum_cyclicCoincidencesAt`: summed over every turn, the count is the number of pairs of equal
  letters between the two words, `crossCollisionCount x y = ∑ₐ nₐ(x) nₐ(y)`.
* `sum_cyclicCoincidencesAt_self`: for one word against itself, the turns other than `0` give twice
  its collisions, `∑ₐ nₐ (nₐ − 1)`.
* `cyclicCoincidencesAt_vigenereWord_of_dvd`: when the period divides both the length and the turn,
  a Vigenère cryptogram has exactly the plaintext's cyclic coincidences.
* `sum_cyclicCoincidencesAt_dvd`: the nonzero turns that are multiples of `u ∣ n` give the ordered
  pairs of distinct positions with equal letters within the columns of a depth of width `u`.
* `expected_ioc_independentAlphabets`: an i.i.d. message enciphered by `p` independent uniformly
  random alphabets in turn has expected index of coincidence
  `(1/p)·(L − p)/(L − 1)·κₚ + ((p − 1)/p)·L/(L − 1)·κᵣ`.

The first two are Bauer's Kappa-Chi and Kappa-Phi theorems [Bauer, §16.3.2 and §16.4.1,
pp. 307–308][Bauer2002], stated there as means: the mean of the Kappas over all turns is Chi, and
over the turns other than `0` it is Phi. The third is his Theorem 1 of §17.1 [Bauer, p. 311]
[Bauer2002] for one key, which he states for the expected Kappa and with `d ∣ M`. The fourth is
his Kappa–Phi⁽ᵘ⁾ theorem [Bauer, §17.5.2, p. 327][Bauer2002], whose normalization is off as
printed (see its docstring), and the last is Sinkov's formula [Sinkov, p. 69][Sinkov1966], which
he states without proof ("can be shown to be").

## Main definitions

* `coincidencesAt`: the coincidences of a word at a shift.
* `mutualIndex`: Stinson and Paterson's `M_g`.
* `cyclicCoincidencesAt`: the coincidences of two words at a cyclic shift.

## Main results

* `coincidencesAt_vigenereWord_of_dvd`, `sum_iid_mul_coincidencesAt`,
  `sum_coincidencesAt_vigenereWord`, `sum_mul_coincidencesAt_vigenereWord`,
  `collisionCount_eq_sum_coincidencesAt`, `sum_collisionCount_vigenereWord`.
* `sum_iid_mul_mutualIndex`, `sum_iid_mul_mutualIndex_le`, `sum_iid_mul_mutualIndex_eq_iff`.
* `sum_cyclicCoincidencesAt`, `sum_cyclicCoincidencesAt_self`,
  `cyclicCoincidencesAt_vigenereWord_of_dvd`, `sum_cyclicCoincidencesAt_dvd`,
  `card_mul_card_apply_eq_apply`, `expected_ioc_independentAlphabets`.

## References

* [S. Kullback, *Statistical Methods in Cryptanalysis*][Kullback1938]
* [W. F. Friedman, *The Index of Coincidence and Its Applications in
  Cryptanalysis*][Friedman1935]
* [D. R. Stinson and M. B. Paterson, *Cryptography: Theory and Practice*][StinsonPaterson2019]
* [F. L. Bauer, *Decrypted Secrets*][Bauer2002]
* [A. Sinkov, *Elementary Cryptanalysis*][Sinkov1966]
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

/-! ### Coincidences at a cyclic shift -/

section Cyclic

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- The coincidences of `x`, turned cyclically by `r` places, against `y`: the positions `i` with
`x (i + r) = y i`. -/
@[expose] def cyclicCoincidencesAt (r : Fin n) (x y : Fin n → α) : ℕ :=
  #{i | x (i + r) = y i}

/-- **Kappa-Chi.** Summed over every cyclic turn, the coincidences of two words of one length are
the pairs of equal letters between them. -/
theorem sum_cyclicCoincidencesAt (x y : Fin n → α) :
    ∑ r, cyclicCoincidencesAt r x y = crossCollisionCount x y := by
  rcases n with _ | n
  · simp [crossCollisionCount]
  simp only [cyclicCoincidencesAt, crossCollisionCount, card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_comm,
    Finset.sum_comm (γ := Fin (n + 1)) (f := fun j i => if x j = y i then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Fintype.sum_equiv (Equiv.addLeft i) _ _ fun r => rfl

/-- A word against itself: the pairs of equal letters are twice its collisions plus its length. -/
private theorem crossCollisionCount_self (x : Fin n → α) :
    crossCollisionCount x x = 2 * collisionCount x + n := by
  have hswap : #{ij : Fin n × Fin n | ij.2 < ij.1 ∧ x ij.1 = x ij.2} = collisionCount x := by
    refine card_bij' (fun ij _ => ij.swap) (fun ij _ => ij.swap) ?_ ?_ ?_ ?_ <;>
      simp +contextual
  have hdiag : #{ij : Fin n × Fin n | ij.1 = ij.2} = n := by
    rw [card_filter, Fintype.sum_prod_type]
    simp
  have hsplit : crossCollisionCount x x = collisionCount x +
      #{ij : Fin n × Fin n | ij.1 = ij.2} +
        #{ij : Fin n × Fin n | ij.2 < ij.1 ∧ x ij.1 = x ij.2} := by
    simp only [crossCollisionCount, collisionCount, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun ⟨a, b⟩ _ => ?_
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · simp
    · simp [h, h.ne', h.not_gt]
  omega

/-- **Kappa-Phi.** Summed over every cyclic turn other than `0`, the coincidences of a word with
itself are twice its collisions. -/
theorem sum_cyclicCoincidencesAt_self [NeZero n] (x : Fin n → α) :
    ∑ r ∈ univ.erase 0, cyclicCoincidencesAt r x x = 2 * collisionCount x := by
  have h0 : cyclicCoincidencesAt 0 x x = n := by simp [cyclicCoincidencesAt]
  have h := sum_cyclicCoincidencesAt x x
  rw [← Finset.add_sum_erase _ _ (mem_univ 0), h0, crossCollisionCount_self] at h
  omega

/-- With `u ∣ n`, a cyclic shift of `Fin n` is a multiple of `u` exactly when it keeps each
position in its residue class mod `u`. -/
private theorem dvd_val_sub_iff {u : ℕ} (hu : u ∣ n) (i j : Fin n) :
    u ∣ ((j - i : Fin n) : ℕ) ↔ (j : ℕ) % u = (i : ℕ) % u := by
  rw [Fin.val_sub, Nat.dvd_mod_iff hu, show n - i + j = n + j - i by omega,
    ← Nat.modEq_iff_dvd' (by omega)]
  unfold Nat.ModEq
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hu, zero_add, Nat.mod_mod]
  exact eq_comm

/-- **The Kappa–Phi⁽ᵘ⁾ theorem, cyclically** [Bauer, §17.5.2, p. 327][Bauer2002]: when `u ∣ n`,
the coincidences at the nonzero shifts that are multiples of `u` add up to the ordered pairs of
equal letters within the columns of a depth of width `u`, that is, to the sum of the columns'
`φ`. The mean of Kappa over those `n/u − 1` shifts is therefore this count over `n (n/u − 1)`.
Bauer glosses `Phi⁽ᵘ⁾` as this mean, and his normalization `u/(n(n−1))` of the sum of the
columns' `φ` differs from it by the factor `(n − u)/(n − 1)` (read literally, with the turns
`u ρ` for `ρ < n` taken mod `n`, his sum differs by an added term instead). His example,
`12 · 190/(187 · 186)`, has `12 ∤ 187`; its columns of 16 and 15 letters have `2730` ordered pairs,
so the properly normalized value is `190/2730`. -/
theorem sum_cyclicCoincidencesAt_dvd [NeZero n] {u : ℕ} (hu : u ∣ n) (x : Fin n → α) :
    ∑ r ∈ univ.filter (fun r : Fin n => r ≠ 0 ∧ u ∣ (r : ℕ)), cyclicCoincidencesAt r x x =
      #{ij : Fin n × Fin n | ij.1 ≠ ij.2 ∧ (ij.1 : ℕ) % u = (ij.2 : ℕ) % u ∧ x ij.1 = x ij.2} := by
  simp only [cyclicCoincidencesAt, card_filter, sum_filter, Fintype.sum_prod_type]
  have h : ∀ r : Fin n, (if r ≠ 0 ∧ u ∣ (r : ℕ) then ∑ i, if x (i + r) = x i then 1 else 0
      else 0) = ∑ i, if (r ≠ 0 ∧ u ∣ (r : ℕ)) ∧ x (i + r) = x i then 1 else 0 := fun r => by
    split_ifs with hr <;> simp [hr]
  rw [Finset.sum_congr rfl fun r _ => h r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_equiv (Equiv.addLeft i) _ (fun j => if ((j - i : Fin n) ≠ 0 ∧
    u ∣ ((j - i : Fin n) : ℕ)) ∧ x j = x i then 1 else 0) fun r => by simp [add_comm i r]]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dvd_val_sub_iff hu, ne_eq, sub_eq_zero, and_assoc, eq_comm (a := i),
    eq_comm (a := (i : ℕ) % u), eq_comm (a := x i)]

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {p : ℕ} [NeZero p]

/-- **The cyclic kappa test.** When the period divides the length and the turn, both copies are
under the same key letter, so two plaintexts under one Vigenère key keep their cyclic
coincidences, a plaintext against itself among them. -/
theorem cyclicCoincidencesAt_vigenereWord_of_dvd (hn : p ∣ n) {r : Fin n} (hr : p ∣ (r : ℕ))
    (k : Fin p → G) (m₁ m₂ : Fin n → G) :
    cyclicCoincidencesAt r (vigenereWord G n p k m₁) (vigenereWord G n p k m₂) =
      cyclicCoincidencesAt r m₁ m₂ := by
  unfold cyclicCoincidencesAt
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  have hk : (Fin.ofNat p ((i + r : Fin n) : ℕ) : Fin p) = Fin.ofNat p (i : ℕ) := by
    ext
    simp only [Fin.val_add, Fin.ofNat_eq_cast, Fin.val_natCast]
    rw [Nat.mod_mod_of_dvd _ hn, Nat.add_mod, Nat.mod_eq_zero_of_dvd hr, add_zero, Nat.mod_mod]
  simp only [vigenereWord, hk, add_left_inj]

end Cyclic

/-! ### Independent random alphabets -/

section IndependentAlphabets

variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℕ}

private theorem card_fiber_eq {c c' : Fin p} (hc : c ≠ c') (a b y y' z : α) :
    #{k : Fin p → Equiv.Perm α | k c a = y ∧ k c' b = z} =
      #{k : Fin p → Equiv.Perm α | k c a = y' ∧ k c' b = z} := by
  let Φ : (Fin p → Equiv.Perm α) → Fin p → Equiv.Perm α :=
    fun k => Function.update k c (Equiv.swap y y' * k c)
  have hΦ : ∀ k, Φ (Φ k) = k := fun k => by
    funext d
    by_cases hd : d = c
    · subst hd; ext x; simp [Φ]
    · simp [Φ, Function.update_of_ne hd]
  refine card_bij' (fun k _ => Φ k) (fun k _ => Φ k) ?_ ?_ (fun k _ => hΦ k) (fun k _ => hΦ k) <;>
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    simp [Φ, Function.update_of_ne hc.symm, hk.1, hk.2]

/-- **Letters in different columns match with probability `1/|α|`** under independent uniformly
random alphabets: of the keys, exactly one in `|α|` sends `a` in column `c` and `b` in column `c'`
to the same letter. -/
theorem card_mul_card_apply_eq_apply {c c' : Fin p} (hc : c ≠ c') (a b : α) :
    Fintype.card α * #{k : Fin p → Equiv.Perm α | k c a = k c' b} =
      Fintype.card (Fin p → Equiv.Perm α) := by
  set N := #{k : Fin p → Equiv.Perm α | k c a = a ∧ k c' b = a}
  have hF : ∀ y z, #{k : Fin p → Equiv.Perm α | k c a = y ∧ k c' b = z} = N := by
    intro y z
    rw [card_fiber_eq hc a b y a z]
    have := card_fiber_eq hc.symm b a z a a
    simp only [and_comm] at this
    exact this
  have hdiag : #{k : Fin p → Equiv.Perm α | k c a = k c' b} =
      ∑ y : α, #{k : Fin p → Equiv.Perm α | k c a = y ∧ k c' b = y} := by
    rw [card_eq_sum_card_fiberwise (f := fun k => k c' b) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun y _ => ?_
    congr 1; ext k; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h2⟩
  have hall : Fintype.card (Fin p → Equiv.Perm α) =
      ∑ y : α, ∑ z : α, #{k : Fin p → Equiv.Perm α | k c a = y ∧ k c' b = z} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun k => k c a) (t := univ)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun y _ => ?_
    rw [card_eq_sum_card_fiberwise (f := fun k => k c' b) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun z _ => ?_
    congr 1; ext k; simp
  rw [hdiag, hall]
  simp only [hF, sum_const, card_univ, smul_eq_mul]

variable {L : ℕ} [NeZero p]

omit [DecidableEq α] [Fintype α] in
/-- Written in `p` columns with `p ∣ L`, each column has `L/p` positions. -/
private theorem card_column_eq (hdvd : p ∣ L) (i : Fin L) :
    #{j : Fin L | column p i = column p j} = L / p := by
  have h := Nat.count_modEq_card (b := L) (Nat.pos_of_neZero p) i
  simp only [Nat.mod_eq_zero_of_dvd hdvd, Nat.not_lt_zero, ↓reduceIte, add_zero,
    Nat.count_eq_card_filter_range] at h
  rw [← h]
  refine card_bij (fun j _ => (j : ℕ)) (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext h)
    fun x hx => ?_
  · simp only [mem_filter, mem_univ, true_and, mem_range] at hj ⊢
    exact ⟨j.isLt, (by simpa [column, Fin.ext_iff] using hj.symm : (j : ℕ) % p = i % p)⟩
  · simp only [mem_filter, mem_range] at hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, column, Fin.ext_iff]
    exact hx.2.symm

/-- **One ordered pair of positions**: `|α|` times its expected coincidence, over the message and
the keys, is the number of keys times `|α| κₚ` for distinct positions of one column, `1` for
positions of different columns, and `0` for one position twice. -/
private theorem card_mul_expected_pair (q : α → ℝ) (hq : ∑ a, q a = 1) (i j : Fin L) :
    (Fintype.card α : ℝ) * ∑ m : Fin L → α, ∑ k : Fin p → Equiv.Perm α, (∏ t, q (m t)) *
        (if i ≠ j ∧ k (column p i) (m i) = k (column p j) (m j) then 1 else 0) =
      Fintype.card (Fin p → Equiv.Perm α) * (Fintype.card α *
        ((if column p i = column p j then 1 else 0) - if i = j then 1 else 0) * ∑ a, q a ^ 2 +
          (1 - if column p i = column p j then 1 else 0)) := by
  by_cases hij : i = j
  · subst hij; simp
  by_cases hc : column p i = column p j
  · rw [ite_eq_left hc, ite_eq_right hij]
    have hin : ∀ m : Fin L → α, ∑ k : Fin p → Equiv.Perm α, (∏ t, q (m t)) *
        (if i ≠ j ∧ k (column p i) (m i) = k (column p j) (m j) then (1 : ℝ) else 0) =
          Fintype.card (Fin p → Equiv.Perm α) * ((∏ t, q (m t)) * if m i = m j then 1 else 0) :=
      fun m => by
        have hk : ∀ k : Fin p → Equiv.Perm α,
            (i ≠ j ∧ k (column p i) (m i) = k (column p j) (m j)) ↔ m i = m j := fun k => by
          rw [hc, (k (column p j)).injective.eq_iff]; exact ⟨And.right, And.intro hij⟩
        simp only [hk, sum_const, card_univ, nsmul_eq_mul]
    rw [sum_congr rfl fun m _ => hin m, ← mul_sum, sum_prod_mul_ite_eq q hq hij]
    ring
  · rw [ite_eq_right hc, ite_eq_right hij, mul_sum]
    have hk : ∀ m : Fin L → α, (Fintype.card α : ℝ) * ∑ k : Fin p → Equiv.Perm α,
        (∏ t, q (m t)) * (if i ≠ j ∧ k (column p i) (m i) = k (column p j) (m j) then 1 else 0) =
          (∏ t, q (m t)) * Fintype.card (Fin p → Equiv.Perm α) := fun m => by
      rw [← mul_sum, mul_left_comm]
      congr 1
      have h := congrArg (Nat.cast : ℕ → ℝ) (card_mul_card_apply_eq_apply (p := p) hc (m i) (m j))
      rw [card_filter] at h
      push_cast at h
      simpa only [ne_eq, hij, not_false_eq_true, true_and] using h
    rw [sum_congr rfl fun m _ => hk m, ← sum_mul, ← Fintype.prod_sum (fun _ x => q x)]
    simp [hq]

/-- **Sinkov's expected index of coincidence of `p` alphabets** [Sinkov, p. 69][Sinkov1966]: an
i.i.d. message of `L` letters, with `p ∣ L`, enciphered by `p` independent uniformly random
alphabets used in turn has expected index of coincidence
`(1/p)·(L − p)/(L − 1)·κₚ + ((p − 1)/p)·L/(L − 1)·κᵣ`, where `κₚ = ∑ₐ q(a)²` and `κᵣ = 1/|α|`. -/
theorem expected_ioc_independentAlphabets (q : α → ℝ) (hq : ∑ a, q a = 1)
    (hdvd : p ∣ L) (hL : 2 ≤ L) :
    (∑ m : Fin L → α, (∏ k, q (m k)) * ∑ k : Fin p → Equiv.Perm α, (#{ij : Fin L × Fin L |
        ij.1 ≠ ij.2 ∧ k (column p ij.1) (m ij.1) = k (column p ij.2) (m ij.2)} : ℝ)) /
        (Fintype.card (Fin p → Equiv.Perm α) * (L * (L - 1))) =
      1 / p * ((L - p) / (L - 1)) * ∑ a, q a ^ 2 +
        (p - 1) / p * (L / (L - 1)) * (1 / Fintype.card α) := by
  have : Nonempty α := by by_contra h; simp [not_nonempty_iff.1 h] at hq
  have hrow : ∀ i : Fin L, ∑ j : Fin L, (if column p i = column p j then (1 : ℝ) else 0) =
      L / p := fun i => by
    rw [← Nat.cast_div hdvd (by exact_mod_cast NeZero.ne p), ← card_column_eq hdvd i]
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hswap : ∑ m : Fin L → α, (∏ k, q (m k)) * ∑ k : Fin p → Equiv.Perm α,
      (#{ij : Fin L × Fin L | ij.1 ≠ ij.2 ∧ k (column p ij.1) (m ij.1) =
        k (column p ij.2) (m ij.2)} : ℝ) = ∑ ij : Fin L × Fin L, ∑ m : Fin L → α,
      ∑ k : Fin p → Equiv.Perm α, (∏ t, q (m t)) * if ij.1 ≠ ij.2 ∧
        k (column p ij.1) (m ij.1) = k (column p ij.2) (m ij.2) then 1 else 0 := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
    exact (sum_congr rfl fun _ _ => Finset.sum_comm (β := ℝ)).trans (Finset.sum_comm (β := ℝ))
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_neZero p
  rw [hswap, div_eq_iff (by positivity), ← mul_right_inj' hn.ne', mul_sum,
    sum_congr rfl fun ij _ => card_mul_expected_pair q hq ij.1 ij.2, ← mul_sum]
  simp only [Fintype.sum_prod_type, sum_add_distrib, ← mul_sum, ← sum_mul, mul_sub, sum_sub_distrib,
    hrow, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  push_cast
  ring

end IndependentAlphabets

end Cslib.Crypto.Protocols.PerfectSecrecy
