/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Foundations.Data.Code.HammingBound

/-!
# Shortened binary Hamming codes and distance-3 cube partitions

If a binary parity-check matrix `H : Matrix κ ι Bool` has nonzero, pairwise distinct columns, every
nonzero word in `parityCheckCode H` has Hamming weight at least `3`, so `parityCheckCode H` and all
of its syndrome cosets `syndrome H ⁻¹' {s}` have minimum distance at least `3`
(`three_le_minDist_parityCheckCode_of_injective`, `minDist_parityCheckCode_le_syndrome_preimage`).

The original `SystematicBinary` interface puts the parity bits first. For any binary matrix
`P`, it identifies the image of `d ↦ (P d, d)` with the kernel of `[I | P]`.

Taking column `i : Fin n` to be the `⌈log₂ (n + 1)⌉`-bit binary numeral of `i + 1` gives the
shortened binary Hamming parity-check matrix `hammingCheckMatrix n` (at `n = 2 ^ m - 1`, the
classic `[2 ^ m - 1, 2 ^ m - 1 - m, 3]` Hamming code [MacWilliamsSloane1977, Chapter 1, §7]). For
`n ≥ 3` its minimum distance is exactly `3` (`minDist_hammingParityCheckCode`), since the numerals
of `1`, `2` and `3` sum to zero. At length `n = 2 ^ m - 1` the code has `2 ^ (n - m)` words
(`card_hammingParityCheckCode`) and is perfect: every word is within distance `1` of a codeword
(`exists_hammingDist_le_one_hammingParityCheckCode`), because the `m` parity checks leave at least
`2 ^ (n - m)` words and the Hamming bound at radius `1` allows at most
`2 ^ n / (n + 1) = 2 ^ (n - m)`. These are the only lengths with a binary perfect
single-error-correcting code: if a code of minimum distance at least `3` covers the cube with its
radius-`1` balls, then `n + 1` divides `2 ^ n`
(`exists_three_le_minDist_and_forall_exists_hammingDist_le_one_iff`). For general `n`, its
`2 ^ ⌈log₂ (n + 1)⌉ ≤ max 1 (2 * n)` syndrome fibers partition the Boolean cube `Fin n → Bool` into
pairwise-disjoint codes of minimum distance at least `3`, formalizing Lemma 1 of
[Sergeev2026UniqueDisjointness, §2, p. 3] (`exists_partition_minDist_three`). Transporting the
syndrome coloring along `Finset.equivFin` colors the subsets of any finite set `S : Finset α` with
at most `max 1 (2 * S.card)` colors so that distinct subsets of `S` in the same color class have
symmetric difference of size at least `3` (`three_le_card_symmDiff_of_finsetHammingSyndrome_eq`).

## Main definitions

* `Cslib.Code.SystematicBinary.encode` and `Cslib.Code.SystematicBinary.checkMatrix`:
  the systematic word `(P d, d)` and its check matrix `[I | P]`.
* `Cslib.Code.hammingCheckMatrix`: the `⌈log₂ (n + 1)⌉ × n` binary Hamming parity-check matrix.
* `Cslib.Code.finsetHammingSyndrome`: the induced Hamming syndrome coloring on subsets of a finite
  set `S : Finset α`.

## Main results

* `Cslib.Code.SystematicBinary.range_encode`: the systematic encoder fills the check kernel.
* `Cslib.Code.SystematicBinary.three_le_hammingDist_encode`: nonzero distinct check columns
  separate the encodings of distinct messages by at least three bits.
* `Cslib.Code.minDist_parityCheckCode_le_syndrome_preimage`: every syndrome coset of a linear
  parity-check code over a commutative ring has minimum distance at least that of the kernel.
* `Cslib.Code.three_le_minDist_parityCheckCode_of_injective`: nonzero, pairwise distinct binary
  parity-check columns force minimum distance at least `3`.
* `Cslib.Code.three_le_minDist_hammingParityCheckCode`,
  `Cslib.Code.three_le_minDist_hammingSyndrome_preimage`: the shortened binary Hamming code and its
  syndrome fibers have minimum distance at least `3`.
* `Cslib.Code.minDist_hammingParityCheckCode`: for `n ≥ 3`, the shortened binary Hamming code has
  minimum distance exactly `3`.
* `Cslib.Code.card_hammingParityCheckCode`: at length `n = 2 ^ m - 1`, the binary Hamming code
  has `2 ^ (n - m)` words.
* `Cslib.Code.exists_hammingDist_le_one_hammingParityCheckCode`: at length `n = 2 ^ m - 1`, the
  binary Hamming code is perfect: every word is within distance `1` of a codeword.
* `Cslib.Code.exists_three_le_minDist_and_forall_exists_hammingDist_le_one_iff`: a binary perfect
  single-error-correcting code of length `n` exists iff `n + 1` is a power of `2`.
* `Cslib.Code.two_pow_clog_succ_le_two_mul`, `Cslib.Code.two_pow_clog_succ_le_max`: the syndrome
  count `2 ^ ⌈log₂ (n + 1)⌉` is at most `2 * n` for `1 ≤ n` (and `max 1 (2 * n)` for all `n`).
* `Cslib.Code.exists_partition_minDist_three`: Lemma 1 of [Sergeev2026UniqueDisjointness]: for
  `1 ≤ n`, `Fin n → Bool` partitions into `2 * n` pairwise-disjoint `3`-codes.
* `Cslib.Code.three_le_card_symmDiff_of_finsetHammingSyndrome_eq`: distinct subsets of `S` with the
  same `finsetHammingSyndrome` differ on at least `3` elements.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977], Chapter 1, §7
* [I. S. Sergeev, *Upper Bounds for the Monotone Rank of the Unique Disjointness Matrix*]
  [Sergeev2026UniqueDisjointness], §2, Lemma 1, p. 3
-/

public section

namespace Cslib.Code

open Finset Function Matrix

section General

/-- Every syndrome coset `syndrome H ⁻¹' {s}` of a parity-check matrix over a commutative ring has
minimum distance at least that of `parityCheckCode H`. -/
theorem minDist_parityCheckCode_le_syndrome_preimage {κ ι R : Type*} [Fintype ι] [CommRing R]
    [DecidableEq R] (H : Matrix κ ι R) (s : κ → R) :
    minDist (parityCheckCode H : Set (ι → R)) ≤ minDist (syndrome H ⁻¹' {s}) :=
  le_minDist_iff.2 fun x hx y hy hxy => hammingDist_eq_hammingNorm x y ▸
    (le_minDist_iff_hammingNorm _).1 le_rfl (-x + y)
      (by simp_all [Matrix.mulVec_add, Matrix.mulVec_neg]) (neg_add_eq_zero.not.2 hxy)

/-- If a binary parity-check matrix `H : Matrix κ ι Bool` has nonzero, pairwise distinct columns,
then `parityCheckCode H` has minimum distance at least `3`. -/
theorem three_le_minDist_parityCheckCode_of_injective {κ ι : Type*} [Fintype ι]
    {H : Matrix κ ι Bool} (hne : ∀ i, (fun k => H k i) ≠ 0)
    (hinj : Function.Injective fun i k => H k i) :
    3 ≤ minDist (parityCheckCode H : Set (ι → Bool)) := by
  classical
  refine (le_minDist_iff_hammingNorm (parityCheckCode H)).2 fun x hx hx0 => ?_
  have hsum : ∑ i ∈ ({i | x i ≠ 0} : Finset ι), (H · i) = 0 := funext fun k => by
    rw [Finset.sum_apply, ← congrFun (mem_parityCheckCode.1 hx) k, Matrix.mulVec, dotProduct,
      sum_filter]
    exact sum_congr rfl fun i _ =>
      (by decide : ∀ a b : Bool, (if b ≠ 0 then a else 0) = a * b) (H k i) (x i)
  refine Nat.cast_le.2 (by_contra fun hlt => ?_)
  match h : hammingNorm x with
  | 0 => exact hx0 (hammingNorm_eq_zero.1 h)
  | 1 => exact (card_eq_one.1 h).elim fun i hi => hne i (by simpa [hi] using hsum)
  | 2 => exact (card_eq_two.1 h).elim fun i ⟨j, hij, heq⟩ => hij (hinj (by
      simpa [heq, sum_pair hij, BitString.add_cancel_right] using congrArg (· + (H · j)) hsum))
  | _ + 3 => exact hlt (h ▸ Nat.le_add_left 3 _)

end General

namespace SystematicBinary

open BitString

variable {r k : ℕ} (P : Matrix (Fin r) (Fin k) Bool)

/-- The parity block comes first, followed by the message in its original order. -/
@[expose] def encode (d : BitString k) : BitString (r + k) :=
  Fin.append (P *ᵥ d) d

/-- The check matrix `[I | P]` for the systematic encoder with parity matrix `P`. -/
@[expose] def checkMatrix : Matrix (Fin r) (Fin (r + k)) Bool :=
  Matrix.of fun j => Fin.append (Pi.single j 1) (P j)

theorem encode_injective : Injective (encode P) :=
  LeftInverse.injective (g := sndBits) fun d => sndBits_append _ d

/-- Each syndrome bit compares a received parity bit with the parity of the received data. -/
theorem syndrome_append (p : BitString r) (d : BitString k) :
    syndrome (checkMatrix P) (Fin.append p d) = p + P *ᵥ d := by
  rw [syndrome_eq]
  funext j
  change Fin.append (Pi.single j 1) (P j) ⬝ᵥ Fin.append p d = _
  rw [BitString.dotProduct_append, single_one_dotProduct]
  rfl

/-- Every word satisfying the checks is obtained by encoding its last `k` bits. -/
theorem range_encode :
    Set.range (encode P) = (parityCheckCode (checkMatrix P) : Set (BitString (r + k))) := by
  ext x
  rw [SetLike.mem_coe, mem_parityCheckCode, ← syndrome_eq]
  constructor
  · rintro ⟨d, rfl⟩
    rw [encode, syndrome_append, BitString.add_self]
  · intro hx
    refine ⟨sndBits x, ?_⟩
    have he := syndrome_append P (fstBits x) (sndBits x)
    rw [append_fstBits_sndBits, hx] at he
    have hp : P *ᵥ sndBits x = fstBits x := by
      rw [← zero_add (P *ᵥ sndBits x), he, BitString.add_cancel_right]
    rw [encode, hp, append_fstBits_sndBits]

/-- Distinct messages differ in at least three encoded bits when the columns of
`[I | P]` are nonzero and pairwise distinct. -/
theorem three_le_hammingDist_encode
    (hne : ∀ i, (fun j => checkMatrix P j i) ≠ 0)
    (hinj : Injective fun i j => checkMatrix P j i) {a b : BitString k} (hab : a ≠ b) :
    3 ≤ hammingDist (encode P a) (encode P b) := by
  have bound := three_le_minDist_parityCheckCode_of_injective (H := checkMatrix P) hne hinj
  rw [← range_encode] at bound
  exact_mod_cast bound.trans (minDist_le_hammingDist (Set.mem_range_self a)
    (Set.mem_range_self b) ((encode_injective P).ne hab))

end SystematicBinary

section Hamming

/-- The parity-check matrix of the shortened binary Hamming code of length `n`: column `i` is the
`⌈log₂ (n + 1)⌉`-bit binary numeral of `i + 1` (nonzero and injective). At `n = 2 ^ m - 1` (`m ≥ 1`)
this is the standard `[2 ^ m - 1, 2 ^ m - 1 - m, 3]` binary Hamming parity-check matrix
[MacWilliamsSloane1977, Chapter 1, §7]; for general `n`, its syndrome fibers realize the coset
restriction `(c, 0⃗) ∈ C_s` of [Sergeev2026UniqueDisjointness, §2, Lemma 1, p. 3]. -/
@[expose] def hammingCheckMatrix (n : ℕ) :
    Matrix (Fin (Nat.clog 2 (n + 1))) (Fin n) Bool :=
  fun k i => BitString.indexBits (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) k

private theorem hammingCheckMatrix_col_ne_zero (n : ℕ) (i : Fin n) :
    (fun k => hammingCheckMatrix n k i) ≠ 0 := fun h0 =>
  Nat.add_one_ne_zero i.val <| Fin.mk.inj <|
    BitString.indexBits_injective (n := n + 1) (a₂ := ⟨0, Nat.succ_pos n⟩) <|
      h0.trans (funext fun _ => by simp [BitString.indexBits, show (0 : Bool) = false from rfl])

private theorem hammingCheckMatrix_col_injective (n : ℕ) :
    Function.Injective fun i k => hammingCheckMatrix n k i := fun _ _ hij =>
  Fin.ext (Nat.succ.inj (Fin.mk.inj (BitString.indexBits_injective (n := n + 1) hij)))

/-- The shortened binary Hamming code `parityCheckCode (hammingCheckMatrix n)` has minimum distance
at least `3`. -/
theorem three_le_minDist_hammingParityCheckCode (n : ℕ) :
    3 ≤ minDist (parityCheckCode (hammingCheckMatrix n) : Set (Fin n → Bool)) :=
  three_le_minDist_parityCheckCode_of_injective
    (hammingCheckMatrix_col_ne_zero n)
    (hammingCheckMatrix_col_injective n)

/-- For `n ≥ 3` the shortened binary Hamming code has minimum distance exactly `3`: the first three
columns of `hammingCheckMatrix n`, the numerals of `1`, `2` and `3`, sum to zero. -/
theorem minDist_hammingParityCheckCode {n : ℕ} (hn : 3 ≤ n) :
    minDist (parityCheckCode (hammingCheckMatrix n) : Set (Fin n → Bool)) = 3 := by
  refine le_antisymm ?_ (three_le_minDist_hammingParityCheckCode n)
  let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let w : Fin n → Bool := fun i => decide (i ∈ S)
  have hnorm : hammingNorm w = 3 := by
    rw [hammingNorm, show ({i | w i ≠ 0} : Finset (Fin n)) = S from
      Finset.ext fun _ => by simp [w, show (0 : Bool) = false from rfl]]
    simp [S, Fin.ext_iff]
  have hw : w ∈ parityCheckCode (hammingCheckMatrix n) :=
    mem_parityCheckCode.2 <| funext fun k => by
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← sum_subset (subset_univ S) fun i _ hi => by
      simp [w, hi, show false = (0 : Bool) from rfl]]
    simpa [S, w, hammingCheckMatrix, BitString.indexBits, show true = (1 : Bool) from rfl,
      show (3 : ℕ).testBit k = ((1 : ℕ).testBit k ^^ (2 : ℕ).testBit k) from Nat.testBit_xor 1 2 k]
      using (by decide : ∀ a b : Bool, a + (b + (a ^^ b)) = 0)
        ((1 : ℕ).testBit k) ((2 : ℕ).testBit k)
  exact ((le_minDist_iff_hammingNorm _).1 le_rfl w hw (hammingNorm_pos_iff.1 (by omega))).trans_eq
    (by simp [hnorm])

/-- Every syndrome fiber of `hammingCheckMatrix n` has minimum distance at least `3`. -/
theorem three_le_minDist_hammingSyndrome_preimage (n : ℕ)
    (s : BitString (Nat.clog 2 (n + 1))) :
    3 ≤ minDist (syndrome (hammingCheckMatrix n) ⁻¹' {s}) :=
  (three_le_minDist_hammingParityCheckCode n).trans
    (minDist_parityCheckCode_le_syndrome_preimage (hammingCheckMatrix n) s)

/-- A Hamming ball of radius `1` in `Fin n → Bool` has `n + 1` words. -/
private theorem card_hammingBall_one (n : ℕ) :
    #{y : Fin n → Bool | hammingDist (0 : Fin n → Bool) y ≤ 1} = n + 1 := by
  simpa using card_filter_hammingDist_le_one (q := 2) (fun _ => rfl) (0 : Fin n → Bool)

/-- The words of `parityCheckCode (hammingCheckMatrix n)`, as a `Finset`, are more than `2 * 1`
apart: the hypothesis of the Hamming bound at radius `1`. -/
private theorem two_lt_minDist_filter_mem_hammingParityCheckCode (n : ℕ) :
    2 * ((1 : ℕ) : ℕ∞) < minDist (({x : Fin n → Bool | x ∈ parityCheckCode (hammingCheckMatrix n)} :
      Finset (Fin n → Bool)) : Set (Fin n → Bool)) := by
  simpa only [coe_filter, mem_univ, true_and, SetLike.setOfPred_mem_eq, Nat.cast_one, mul_one] using
    lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) (three_le_minDist_hammingParityCheckCode n)

/-- **The binary Hamming code has `2 ^ (n - m)` words** at length `n = 2 ^ m - 1`, so it is the
`[2 ^ m - 1, 2 ^ m - 1 - m, 3]` code. Its `m` parity checks leave at least `2 ^ (n - m)` words
(`pow_card_le_card_parityCheckCode`), and since its minimum distance is at least `3`, the Hamming
bound at radius `1` allows at most `2 ^ n / (n + 1) = 2 ^ (n - m)`. -/
theorem card_hammingParityCheckCode {n m : ℕ} (hn : n + 1 = 2 ^ m) :
    Nat.card (parityCheckCode (hammingCheckMatrix n)) = 2 ^ (n - m) := by
  have hlow := pow_card_le_card_parityCheckCode (hammingCheckMatrix n)
  have hup := card_mul_card_filter_hammingDist_le_le_prod
    (two_lt_minDist_filter_mem_hammingParityCheckCode n) 0
  rw [(card_hammingBall_one n).trans hn, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hup
  simp only [hn, Nat.clog_pow _ _ Nat.one_lt_two, Fintype.card_bool, Fintype.card_fin, prod_const,
    card_univ] at hlow hup
  exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos m) <| (le_antisymm hup hlow).trans <| by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_add_one_iff.1 (hn.symm ▸ Nat.lt_two_pow_self))]

/-- **The binary Hamming code is perfect**: at length `n = 2 ^ m - 1`, every word is within
distance `1` of a codeword, which is unique because the minimum distance is at least `3`
(`eq_of_hammingDist_le_of_two_mul_lt_minDist`). The code meets the Hamming bound at radius `1`
(`card_hammingParityCheckCode`), so its radius-`1` balls cover the cube
(`card_mul_card_filter_hammingDist_le_eq_prod_iff`). -/
theorem exists_hammingDist_le_one_hammingParityCheckCode {n m : ℕ} (hn : n + 1 = 2 ^ m)
    (y : Fin n → Bool) : ∃ x ∈ parityCheckCode (hammingCheckMatrix n), hammingDist x y ≤ 1 := by
  simpa using (card_mul_card_filter_hammingDist_le_eq_prod_iff
    (two_lt_minDist_filter_mem_hammingParityCheckCode n) 0).1 (by
      rw [(card_hammingBall_one n).trans hn, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        card_hammingParityCheckCode hn, ← pow_add,
        Nat.sub_add_cancel (Nat.lt_add_one_iff.1 (hn.symm ▸ Nat.lt_two_pow_self))]
      simp) y

/-- **Binary perfect single-error-correcting codes exist exactly at the Hamming lengths**: some code
in `Fin n → Bool` with minimum distance at least `3` has every word within distance `1` of a
codeword iff `n + 1` is a power of `2`. Such a code meets the Hamming bound at radius `1`
(`card_mul_card_filter_hammingDist_le_eq_prod_iff`), so `|C| * (n + 1) = 2 ^ n` and `n + 1` divides
`2 ^ n`; conversely, at `n = 2 ^ m - 1` the binary Hamming code is such a code
(`exists_hammingDist_le_one_hammingParityCheckCode`). -/
theorem exists_three_le_minDist_and_forall_exists_hammingDist_le_one_iff (n : ℕ) :
    (∃ C : Set (Fin n → Bool), 3 ≤ minDist C ∧ ∀ y, ∃ x ∈ C, hammingDist x y ≤ 1) ↔
      ∃ m, n + 1 = 2 ^ m := by
  refine ⟨fun ⟨C, hC, hcov⟩ => ?_, fun ⟨m, hm⟩ =>
    ⟨_, three_le_minDist_hammingParityCheckCode n,
      exists_hammingDist_le_one_hammingParityCheckCode hm⟩⟩
  have h := (card_mul_card_filter_hammingDist_le_eq_prod_iff (C := C.toFinite.toFinset) (r := 1)
    (by simpa using lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) hC) 0).2 (by simpa using hcov)
  simp only [card_hammingBall_one, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin] at h
  exact ((Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ h)).imp fun _ h => h.2

/-- For `1 ≤ n`, the number of Hamming syndromes `2 ^ ⌈log₂ (n + 1)⌉` is at most `2 * n`. -/
theorem two_pow_clog_succ_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.clog 2 (n + 1) ≤ 2 * n := by
  simpa only [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel (show 1 ≤ Nat.clog 2 (n + 1)
    from Nat.clog_pos Nat.one_lt_two (by omega))] using Nat.mul_le_mul_left 2
    (Nat.lt_add_one_iff.1 (Nat.pow_pred_clog_lt_self 2 (x := n + 1) (by omega)))

/-- For every `n : ℕ`, `2 ^ ⌈log₂ (n + 1)⌉ ≤ max 1 (2 * n)`. -/
theorem two_pow_clog_succ_le_max (n : ℕ) :
    2 ^ Nat.clog 2 (n + 1) ≤ max 1 (2 * n) :=
  (Nat.eq_zero_or_pos n).elim (fun h => by simp [h]) fun hn =>
    (two_pow_clog_succ_le_two_mul hn).trans (le_max_right _ _)

/-- **Cube partition into `3`-codes** ([Sergeev2026UniqueDisjointness, §2, Lemma 1, p. 3]): for
`1 ≤ n`, the Boolean cube `Fin n → Bool` can be partitioned into `2 * n` pairwise-disjoint subsets
each having minimum Hamming distance at least `3`. -/
theorem exists_partition_minDist_three {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Fin (2 * n) → Set (Fin n → Bool),
      Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧ ∀ i, 3 ≤ minDist (P i) := by
  let e : BitString (Nat.clog 2 (n + 1)) ↪ Fin (2 * n) :=
    (BitString.equivFin _).toEmbedding.trans (Fin.castLEEmb (two_pow_clog_succ_le_two_mul hn))
  refine ⟨fun i => (e ∘ syndrome (hammingCheckMatrix n)) ⁻¹' {i},
    fun _ _ hij => Set.disjoint_left.2 fun _ h₁ h₂ => hij (h₁.symm.trans h₂),
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨e (syndrome (hammingCheckMatrix n) x), rfl⟩,
    fun _ => le_minDist_iff.2 fun x hx y hy hxy =>
      le_minDist_iff.1 (three_le_minDist_hammingSyndrome_preimage n _)
        x rfl y (e.injective (hy.trans hx.symm)) hxy⟩

/-- Hamming syndrome of a subset `a` inside a finite ground set `S : Finset α`, obtained by
transporting the indicator of `a` on `S` along `S.equivFin`. -/
noncomputable def finsetHammingSyndrome {α : Type*} [DecidableEq α] (S a : Finset α) :
    BitString (Nat.clog 2 (S.card + 1)) :=
  syndrome (hammingCheckMatrix S.card) fun i => decide ((S.equivFin.symm i : α) ∈ a)

/-- Two distinct subsets `a, b ⊆ S` with the same `finsetHammingSyndrome S` differ on at least `3`
elements: `3 ≤ (symmDiff a b).card`. -/
theorem three_le_card_symmDiff_of_finsetHammingSyndrome_eq {α : Type*} [DecidableEq α]
    {S a b : Finset α} (ha : a ⊆ S) (hb : b ⊆ S) (hab : a ≠ b)
    (hsyn : finsetHammingSyndrome S a = finsetHammingSyndrome S b) :
    3 ≤ (symmDiff a b).card := by
  have heq : (symmDiff a b).card = hammingDist (fun i => decide ((S.equivFin.symm i : α) ∈ a))
      (fun i => decide ((S.equivFin.symm i : α) ∈ b)) := by
    clear hsyn
    rw [hammingDist,
      ← card_image_of_injective _ (Subtype.val_injective.comp S.equivFin.symm.injective)]
    refine congrArg card (Finset.ext fun x => ?_)
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_symmDiff]
    exact ⟨fun hx => ⟨S.equivFin ⟨x, hx.elim (fun h => ha h.1) (fun h => hb h.1)⟩, by grind⟩,
      fun ⟨_, _, _⟩ => by grind⟩
  exact heq.symm ▸ (Nat.cast_le.1 <| le_minDist_iff.1
    (three_le_minDist_hammingSyndrome_preimage S.card (finsetHammingSyndrome S a)) _ rfl _
    hsyn.symm fun h => hab (symmDiff_eq_bot.1 (card_eq_zero.1 (by simp [heq, h]))))

end Hamming

end Cslib.Code
