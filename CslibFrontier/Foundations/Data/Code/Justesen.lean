/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.AsymptoticallyGood
public import CslibFrontier.Foundations.Data.Code.Concatenation
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finiteness

/-!
# Justesen codes

Let `F` be a finite field whose elements are written as `b` bits through an additive bijection
`φ : F ≃+ BitString b`, so that `F` has `q = 2 ^ b` elements; every field of characteristic two with
`2 ^ b` elements has such a bijection (`Cslib.nonempty_addEquiv_bitString`). The *Justesen
code* [Justesen1972], [GuruswamiRudraSudan2019] of outer dimension `K` concatenates the Reed–Solomon
code of dimension `K` whose evaluation points are the `q - 1` nonzero elements `u` of `F` with inner
codes that vary with the position: the symbol `a` at the position `u` becomes the `2 * b` bits of
`(a, u * a)`, its *Wozencraft encoding* `Cslib.Code.wozencraft` (`Cslib.Code.justesen`,
`Cslib.Code.justesenCode`). No search over inner codes is involved, which is what makes the
construction explicit.

Nonzero symbols at distinct positions have distinct Wozencraft encodings, since `(a, u * a)`
determines `a` and then `u` (`Cslib.Code.wozencraft_inj`). Two distinct Reed–Solomon codewords
differ at `s ≥ q - K` positions; the differences of their inner blocks there are `s` distinct
nonzero binary words of length `2 * b`, at most `V(r) = ∑_{j ≤ r} C(2 * b, j)` of which have
weight at most `r` (`Cslib.BitString.card_filter_weight_le`). So their Justesen
encodings are at distance at least `(q - K - V(r)) * (r + 1)` for every `r`
(`Cslib.Code.le_minDist_justesenCode`), by the counting bound
`Cslib.Code.sub_card_mul_le_sum_hammingNorm`.

With the binomial estimate `V(r) * 4 ^ (2 * b) ≤ 4 ^ r * 5 ^ (2 * b)`
(`Cslib.Code.sum_range_choose_mul_four_pow_le`), this shows that Justesen codes are
*asymptotically good* (`Cslib.Code.IsAsymptoticallyGood`): for `b = 16 * s` and
`K = 2 ^ (16 * s - 1)`, the Justesen code is a binary code of length
`n = 32 * s * (2 ^ (16 * s) - 1)` with `2 ^ k` codewords, where `n ≤ 4 * k`, and minimum distance
at least `n / 128` (`Cslib.Code.card_le_mul_minDist_justesenCode`,
`Cslib.Code.isAsymptoticallyGood_justesenCode`); the lengths grow without bound with `s`, while the
rate stays at least `1 / 4` and the relative distance at least `1 / 128`. These constants are not
optimized: estimating `V(r)` by the binary entropy function `H` instead gives relative distance
approaching `(1 - 2 R) H⁻¹(1 / 2) ≈ 0.11 * (1 - 2 R)` at rate `R < 1 / 2`
[GuruswamiRudraSudan2019]; this is not formalized here.

## Main definitions

* `Cslib.Code.wozencraft`: the Wozencraft inner encoding with a given multiplier.
* `Cslib.Code.wozencraftBitWith`: bit selection from its two coefficient words.
* `Cslib.Code.justesen`: the Justesen encoding of an outer word.
* `Cslib.Code.justesenCode`: the Justesen code.

## Main results

* `Cslib.Code.wozencraft_inj`: nonzero symbols at distinct positions have distinct encodings.
* `Cslib.Code.sub_card_mul_le_sum_hammingNorm`: many distinct words have large total weight.
* `Cslib.Code.le_minDist_justesenCode`: the minimum distance of Justesen codes.
* `Cslib.Code.card_justesenCode`: the number of codewords.
* `Cslib.Code.card_le_mul_minDist_justesenCode`: the relative distance of Justesen codes at rate at
  least `1 / 4`.
* `Cslib.Code.isAsymptoticallyGood_justesenCode`: Justesen codes are asymptotically good.

## References

* [J. Justesen, *Class of constructive asymptotically good algebraic codes*][Justesen1972]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*]
  [GuruswamiRudraSudan2019]
-/

@[expose] public section

namespace Cslib.Code

open Finset

/-! ### Weights of distinct words -/

section Weights

variable {σ κ β : Type*} [Fintype κ] [DecidableEq κ] [Fintype β] [DecidableEq β] [Zero β]

/-- **Distinct words are heavy.** If `g` is injective on `S`, the words `g u` for `u ∈ S` have
total weight at least `(#S - V) * (r + 1)`, where `V` is the number of words of weight at most
`r`. -/
theorem sub_card_mul_le_sum_hammingNorm {S : Finset σ} {g : σ → κ → β} (hg : Set.InjOn g S)
    (r : ℕ) :
    (#S - #{x : κ → β | hammingNorm x ≤ r}) * (r + 1) ≤ ∑ u ∈ S, hammingNorm (g u) := by
  classical
  have hlight : #{u ∈ S | hammingNorm (g u) ≤ r} ≤ #{x : κ → β | hammingNorm x ≤ r} :=
    card_le_card_of_injOn g (fun _ hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩)
      (hg.mono (coe_subset.2 (filter_subset _ S)))
  have hsplit := card_filter_add_card_filter_not (s := S) fun u => hammingNorm (g u) ≤ r
  exact (Nat.mul_le_mul_right _ (by omega : _ ≤ #{u ∈ S | ¬hammingNorm (g u) ≤ r})).trans
    ((card_nsmul_le_sum _ _ _ fun _ hu => Nat.succ_le_of_lt (not_le.1 (mem_filter.1 hu).2)).trans
      (sum_le_sum_of_subset (filter_subset _ S)))

end Weights

/-- **A binomial estimate** for the size of a Hamming ball: `V * 4 ^ ℓ ≤ 4 ^ r * 5 ^ ℓ` for
`V = ∑_{j ≤ r} C(ℓ, j)`, derived from `Cslib.sum_range_choose_mul_pow_le`. -/
theorem sum_range_choose_mul_four_pow_le (ℓ r : ℕ) :
    (∑ j ∈ range (r + 1), ℓ.choose j) * 4 ^ ℓ ≤ 4 ^ r * 5 ^ ℓ :=
  sum_range_choose_mul_pow_le 4 ℓ r

/-! ### The Wozencraft encoding -/

variable {F : Type*} [Field F] {b : ℕ}

/-- The *Wozencraft encoding* of the symbol `a` with multiplier `u`: the binary word on
`Fin 2 × Fin b` holding the bits of `a` in its first half and the bits of `u * a` in its second,
read through the additive bijection `φ : F ≃+ BitString b`. -/
def wozencraft (φ : F ≃+ BitString b) (u a : F) : Fin 2 × Fin b → Bool :=
  fun j => φ (if j.1 = 0 then a else u * a) j.2

/-- Read bit `bit` of the evaluation word at half zero, or of the point times the evaluation
at any positive half index, using the supplied field multiplication on words.
A bit beyond the selected word is read as `false`. -/
def wozencraftBitWith (mul : List Bool → List Bool → List Bool)
    (point evaluation : List Bool) (half bit : ℕ) : Bool :=
  (if half = 0 then evaluation else mul point evaluation).getD bit false

/-- The Wozencraft encoding with a fixed multiplier is additive. -/
theorem wozencraft_sub (φ : F ≃+ BitString b) (u a a' : F) :
    wozencraft φ u (a - a') = wozencraft φ u a - wozencraft φ u a' := by
  funext j
  by_cases h : j.1 = 0 <;> simp [wozencraft, h, mul_sub]

/-- The Wozencraft encoding with a fixed multiplier is injective: the first half of the encoding
holds the bits of the symbol. -/
theorem wozencraft_injective (φ : F ≃+ BitString b) (u : F) :
    Function.Injective (wozencraft φ u) :=
  fun _ _ h => φ.injective (funext fun t => by simpa [wozencraft] using congrFun h (0, t))

/-- **Distinct inner codes.** The Wozencraft encoding of a nonzero symbol determines the symbol and
the multiplier: nonzero symbols at distinct positions of a Justesen codeword have distinct
encodings. -/
theorem wozencraft_inj (φ : F ≃+ BitString b) {u u' a a' : F} (ha : a ≠ 0)
    (h : wozencraft φ u a = wozencraft φ u' a') : u = u' ∧ a = a' := by
  have hfirst : a = a' :=
    φ.injective (funext fun t => by simpa [wozencraft] using congrFun h (0, t))
  exact ⟨mul_right_cancel₀ ha (φ.injective (funext fun t => by
    simpa [wozencraft, hfirst] using congrFun h (1, t))), hfirst⟩

/-! ### Justesen codes -/

/-- The *Justesen encoding* of an outer word `c` on the nonzero elements of `F`: the concatenation
whose block at the position `u` is the Wozencraft encoding of `c u` with multiplier `u`. -/
def justesen (φ : F ≃+ BitString b) (c : Fˣ → F) : Fˣ × (Fin 2 × Fin b) → Bool :=
  concat (fun p : Fˣ × F => wozencraft φ (p.1 : F) p.2) fun u => (u, c u)

/-- The Justesen encoding is injective. -/
theorem justesen_injective (φ : F ≃+ BitString b) : Function.Injective (justesen φ) :=
  fun _ _ h => funext fun u =>
    wozencraft_injective φ u (funext fun j => congrFun h (u, j))

/-- The *Justesen code* of outer dimension `K`: the Justesen encodings of the codewords of the
Reed–Solomon code of dimension `K` whose evaluation points are the nonzero elements of `F`. -/
noncomputable def justesenCode (φ : F ≃+ BitString b) (K : ℕ) :
    Set (Fˣ × (Fin 2 × Fin b) → Bool) :=
  justesen φ '' (reedSolomon (fun u : Fˣ => (u : F)) K : Set (Fˣ → F))

variable [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- A field written as `b` bits has `2 ^ b` elements. -/
private theorem card_eq_two_pow (φ : F ≃+ BitString b) : Fintype.card F = 2 ^ b := by
  rw [Fintype.card_congr φ.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **The distance of Justesen codes** [Justesen1972]. For a field with `q` elements written as
`b` bits, the Justesen code of outer dimension `K` has minimum distance at least
`(q - K - V(r)) * (r + 1)` for every `r`, where `V(r) = ∑_{j ≤ r} C(2 * b, j)` is the number of
binary words of length `2 * b` and weight at most `r`. -/
theorem le_minDist_justesenCode (φ : F ≃+ BitString b) (K r : ℕ) :
    (((Fintype.card F - K - ∑ j ∈ range (r + 1), (2 * b).choose j) * (r + 1) : ℕ) : ℕ∞) ≤
      minDist (justesenCode φ K) := by
  classical
  refine le_minDist_iff.2 ?_
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hne
  have hS := Nat.cast_le.1 (le_minDist_iff.1
    (le_minDist_reedSolomon (F := F) Units.val_injective K) c hc c' hc' fun h => hne (h ▸ rfl))
  rw [Fintype.card_units, hammingDist] at hS
  have hweight := sub_card_mul_le_sum_hammingNorm (r := r) (S := {u : Fˣ | c u ≠ c' u})
    (g := fun u => wozencraft φ u (c' u - c u)) fun _ hu _ _ h => Units.val_injective
      (wozencraft_inj φ (sub_ne_zero.2 (Ne.symm (mem_filter.1 (mem_coe.1 hu)).2)) h).1
  simp only [← BitString.weight_eq_hammingNorm, BitString.card_filter_weight_le,
    Fintype.card_prod, Fintype.card_fin] at hweight
  refine Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (by omega) _)).trans
    (hweight.trans ((sum_le_sum_of_subset (subset_univ _)).trans_eq ?_)))
  rw [justesen, justesen, hammingDist_concat]
  exact sum_congr rfl fun _ _ => by
    rw [BitString.weight_eq_hammingNorm, hammingDist_eq_hammingNorm, neg_add_eq_sub,
      ← wozencraft_sub]

omit [DecidableEq F] in
/-- **The number of Justesen codewords.** For a field with `q` elements written as `b` bits and
`K ≤ q - 1`, the Justesen code of outer dimension `K` has `q ^ K = 2 ^ (b * K)` codewords. -/
theorem card_justesenCode (φ : F ≃+ BitString b) {K : ℕ} (hK : K ≤ Fintype.card F - 1) :
    Nat.card (justesenCode φ K) = 2 ^ (b * K) := by
  classical
  rw [justesenCode, Nat.card_image_of_injective (justesen_injective φ), SetLike.coe_sort_coe,
    Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F),
    finrank_reedSolomon Units.val_injective (by rwa [Fintype.card_units]), card_eq_two_pow φ,
    ← pow_mul]

/-- For `s ≥ 1`, the Hamming ball of radius `s` in `32 s` bits has at most `2 ^ (16 s - 2)`
words. -/
private theorem sum_range_choose_two_mul_sixteen_mul_le {s : ℕ} (hs : 1 ≤ s) :
    ∑ j ∈ range (s + 1), (2 * (16 * s)).choose j ≤ 2 ^ (16 * s - 2) := by
  refine Nat.le_of_mul_le_mul_right (?_ : _ ≤ _ * (4 ^ (2 * (16 * s)) * 4)) (by positivity)
  refine ((Nat.mul_assoc _ _ _).symm.trans_le
    (Nat.mul_le_mul_right 4 (sum_range_choose_mul_four_pow_le _ _))).trans
    ((Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : s ≠ 0) 4)).trans ?_)
  rw [show 4 ^ s * 5 ^ (2 * (16 * s)) * 4 ^ s = (4 * 5 ^ 32 * 4) ^ s by
    rw [mul_pow, mul_pow, ← pow_mul, show 32 * s = 2 * (16 * s) by ring]]
  refine (Nat.pow_le_pow_left (by norm_num : _ ≤ 2 ^ 80) s).trans_eq ?_
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

/-- **The relative distance of Justesen codes at rate at least `1 / 4`** [Justesen1972]. Let `s ≥ 1`
and let `F` be a field written as `b = 16 * s` bits, which then has `2 ^ (16 * s)` elements. The
Justesen code of outer dimension `K = 2 ^ (16 * s - 1)` is a binary code of length
`n = 32 * s * (2 ^ (16 * s) - 1)` whose minimum distance `d` satisfies `n ≤ 128 * d`. -/
theorem card_le_mul_minDist_justesenCode {s : ℕ} (hs : 1 ≤ s) (φ : F ≃+ BitString (16 * s)) :
    (Fintype.card (Fˣ × (Fin 2 × Fin (16 * s))) : ℕ∞) ≤
      128 * minDist (justesenCode φ (2 ^ (16 * s - 1))) := by
  have hpow : 2 ^ (16 * s) = 4 * 2 ^ (16 * s - 2) :=
    (congrArg (2 ^ ·) (by omega : 16 * s = 2 + (16 * s - 2))).trans (pow_add 2 2 _)
  have hhalf : 2 ^ (16 * s - 1) = 2 * 2 ^ (16 * s - 2) :=
    (congrArg (2 ^ ·) (by omega : 16 * s - 1 = (16 * s - 2) + 1)).trans (pow_succ' 2 _)
  have hsub : 2 ^ (16 * s - 2) ≤ 4 * 2 ^ (16 * s - 2) - 2 ^ (16 * s - 1) -
      ∑ j ∈ range (s + 1), (2 * (16 * s)).choose j := by
    have := sum_range_choose_two_mul_sixteen_mul_le hs
    omega
  refine le_trans ?_ (mul_le_mul_right (le_minDist_justesenCode φ (2 ^ (16 * s - 1)) s) 128)
  rw [← Nat.cast_ofNat (n := 128), ← Nat.cast_mul, Nat.cast_le]
  simp only [Fintype.card_prod, Fintype.card_units, card_eq_two_pow φ, Fintype.card_fin, hpow]
  nlinarith [Nat.sub_le (4 * 2 ^ (16 * s - 2)) 1]

/-- **Justesen codes are asymptotically good** [Justesen1972]. Given for each `s` a field `F s`
written as `16 * (s + 1)` bits through `φ s : F s ≃+ BitString (16 * (s + 1))`, the Justesen codes
`justesenCode (φ s) (2 ^ (16 * (s + 1) - 1))` form an asymptotically good family of binary codes:
their lengths `32 * (s + 1) * (2 ^ (16 * (s + 1)) - 1)` grow without bound, with rate at least
`1 / 4` and relative distance at least `1 / 128`. -/
theorem isAsymptoticallyGood_justesenCode
    {F : ℕ → Type*} [∀ s, Field (F s)] [∀ s, Fintype (F s)] [∀ s, DecidableEq (F s)]
    (φ : ∀ s, F s ≃+ BitString (16 * (s + 1))) :
    IsAsymptoticallyGood fun s => justesenCode (φ s) (2 ^ (16 * (s + 1) - 1)) where
  exists_le_card N := ⟨N, by
    simp only [Fintype.card_prod, Fintype.card_units, card_eq_two_pow (φ N), Fintype.card_fin]
    nlinarith [Nat.le_sub_one_of_lt (Nat.one_lt_two_pow (by omega : 16 * (N + 1) ≠ 0))]⟩
  exists_rate := ⟨4, by norm_num, fun s => ⟨16 * (s + 1) * 2 ^ (16 * (s + 1) - 1), by
    have hpow : 2 ^ (16 * (s + 1)) = 2 * 2 ^ (16 * (s + 1) - 1) :=
      (congrArg (2 ^ ·) (by omega : 16 * (s + 1) = (16 * (s + 1) - 1) + 1)).trans (pow_succ' 2 _)
    simp only [Fintype.card_prod, Fintype.card_units, card_eq_two_pow (φ s), Fintype.card_fin, hpow]
    nlinarith [Nat.sub_le (2 * 2 ^ (16 * (s + 1) - 1)) 1], by
    rw [Fintype.card_bool, card_justesenCode (φ s) ((card_eq_two_pow (φ s)).symm ▸
      Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))]⟩⟩
  exists_minDist := ⟨128, by norm_num,
    fun s => by simpa using card_le_mul_minDist_justesenCode (Nat.succ_pos s) (φ s)⟩

end Cslib.Code
