/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRank
public import CslibFrontier.Computability.Circuit.Arithmetic.Word
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.Fields
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ListProd
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.RealLog

/-!
# Word polynomials and iterated matrix multiplication

The hard polynomials of Limaye, Srinivasan and Tavenas [LimayeSrinivasanTavenas2021, §2.2]. A
*word* is a tuple `w : Fin d → ℤ` (`Cslib.Circuits.Arithmetic.Word`). Its variables `X(w)`
(`WordVar w`) form `d` blocks, block `i` having `2 ^ |w i|` variables labelled by the bit strings
of length `|w i|`; here a bit string of length `a` is a number below `2 ^ a`, its first bit the
least significant. The blocks with `0 ≤ w i` are *positive* (`wordPos w`), the others *negative*
(`wordNeg w`). A set-multilinear monomial `m` on all blocks (`WordChoice w`) has a *positive
string* `σ(m⁺)`, the labels of its positive variables concatenated in order, and a *negative
string* `σ(m⁻)`. LST's word polynomial `P_w` is the sum of the monomials whose two strings are
prefix-related: the shorter is a prefix of the longer (`wordPolyAllSinks`).

The word polynomial *with sink `τ`* (`wordPoly K w τ`) is the sum of the monomials whose shorter
string is a prefix of the longer one with rest exactly `τ`: `σ(m⁺) = σ(m⁻) τ` when
`∑ i, w i ≥ 0`, and `σ(m⁻) = σ(m⁺) τ` otherwise. LST's `P_w` is the sum of these over all `τ` of
length `|∑ i, w i|` (`sum_wordPoly`).

* **Full rank** (LST §2.2, p. 7, "the matrices `M_w(P_w)` are full-rank"). For each sink, the
  relative-rank matrix of `wordPoly K w τ` with rows the positive and columns the negative blocks
  has rank equal to the smaller of its dimensions (`rank_relMatrix_wordPoly`), so its relative rank
  is `2 ^ (-|∑ i, w i| / 2)` (`relRank_wordPoly`), the largest value LST Claim 7(1) allows.
* **Lemma 8** (LST §2.2 and §8). If `w` is `b`-unbiased (`IsUnbiased w b`: every prefix sum has
  absolute value at most `b`) and `2 ^ b ≤ n`, then `wordPoly K w τ` is a projection of the
  iterated matrix multiplication polynomial `imm K n d`, the entry `(0, 0)` of the product of `d`
  generic `n × n` matrices (`isProjection_wordPoly_imm`). The substitution `wordSubst` maps each
  variable of matrix `i` to a variable of block `i` of `X(w)` or to `0` (`wordSubst_eq_inl`,
  `wordSubst_eq_inr`), so it maps set-multilinear computations to set-multilinear computations.

The proof follows LST's branching program (Lemma 22): after reading the first `i` blocks, the
state is the unmatched rest of the longer string (`wordRestAt`), a string of length
`|∑ j < i, w j| ≤ b`, and each block changes it by one step (`wordStep`, `wordRestAt_succ`), whose
label is determined by its two ends (`wordStep_inj`). Expanding the entry of the matrix product as
a sum over paths (`Matrix.list_prod_ofFn_apply`), exactly one path of states contributes each
monomial with rest `τ`, and none contributes the others.

**Original.** LST's branching program identifies all the vertices of its last layer, so the last
matrix of their substitution has sums of variables as entries and the substitution is linear, not
a projection (their proof of Lemma 8, §8, p. 20, speaks of "linear substitutions"). Fixing one
sink `τ` keeps one vertex of the last layer instead: the substitution becomes a projection, and
full rank holds for every sink. The fixed-sink polynomial, the numeric encoding of bit strings,
the step function `wordStep` and the non-asymptotic hypotheses `IsUnbiased w b` and `2 ^ b ≤ n`
are original to this formalization.

## Main definitions

* `Cslib.Circuits.Arithmetic.prefixRest`: comparison of two bit strings.
* `Cslib.Circuits.Arithmetic.wordStringLen`, `Cslib.Circuits.Arithmetic.wordStringVal`,
  `Cslib.Circuits.Arithmetic.wordPrefixSum`: the lengths and values of the strings read from the
  first blocks of a word, and its prefix sums.
* `Cslib.Circuits.Arithmetic.wordRest`: comparison of the positive and negative strings of a
  monomial.
* `Cslib.Circuits.Arithmetic.wordPoly`: the word polynomial with sink `τ`.
* `Cslib.Circuits.Arithmetic.wordPolyAllSinks`: LST's word polynomial `P_w`.
* `Cslib.Circuits.Arithmetic.imm`: the iterated matrix multiplication polynomial `IMM_{n,d}`.
* `Cslib.Circuits.Arithmetic.wordSubst`: the substitution of Lemma 8.

## Main results

* `Cslib.Circuits.Arithmetic.coeff_wordPoly`: the coefficients of the word polynomial.
* `Cslib.Circuits.Arithmetic.isSetMultilinear_wordPoly`: it is set-multilinear on all blocks.
* `Cslib.Circuits.Arithmetic.sum_wordPoly`: `P_w` is the sum of the word polynomials with
  the sinks of length `|∑ i, w i|`.
* `Cslib.Circuits.Arithmetic.rank_relMatrix_wordPoly`,
  `Cslib.Circuits.Arithmetic.relRank_wordPoly`: full rank.
* `Cslib.Circuits.Arithmetic.projection_imm`: a projection of `IMM_{n,d}` as a sum over paths.
* `Cslib.Circuits.Arithmetic.projection_wordSubst_imm`,
  `Cslib.Circuits.Arithmetic.isProjection_wordPoly_imm`: LST Lemma 8, fixed-sink form.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], ECCC TR21-081 revision 1, §2 (words, unbiasedness),
  §2.2 (word polynomials, full rank, Lemma 8) and §8 (Lemma 22 and the proof of Lemma 8).
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

/-! ### Bit strings as numbers -/

section Strings

/-- The comparison of two bit strings. A bit string of length `a` is encoded as a number below
`2 ^ a`, its first bit least significant: the concatenation of `A` (length `a`) and `B` is
`A + 2 ^ a * B`, the prefix of length `b` of `A` is `A % 2 ^ b`, and the rest is `A / 2 ^ b`.
When the shorter of the strings `A` (length `a`) and `B` (length `b`) is a prefix of the longer,
`prefixRest A a B b` is `some` of the rest of the longer one, a string of length `|a - b|`;
otherwise it is `none`. -/
def prefixRest (A a B b : ℕ) : Option ℕ :=
  if b ≤ a then if A % 2 ^ b = B then some (A / 2 ^ b) else none
  else if B % 2 ^ a = A then some (B / 2 ^ a) else none

/-- Characterization of `prefixRest` when the first string is at least as long. -/
private theorem prefixRest_eq_some_of_ge {A a B b s : ℕ} (hB : B < 2 ^ b) (hba : b ≤ a) :
    prefixRest A a B b = some s ↔ A = B + 2 ^ b * s := by
  rw [prefixRest, ite_eq_left hba]
  split_ifs with h
  · exact ⟨fun h' => by rw [← Option.some.inj h', ← h, Nat.mod_add_div],
      fun h' => by rw [h', Nat.add_mul_div_left_of_lt s hB]⟩
  · exact ⟨by simp, fun h' => absurd (by rw [h', Nat.add_mul_mod_of_lt s hB]) h⟩

/-- Characterization of `prefixRest` when the first string is strictly shorter. -/
private theorem prefixRest_eq_some_of_lt {A a B b s : ℕ} (hA : A < 2 ^ a) (hab : a < b) :
    prefixRest A a B b = some s ↔ B = A + 2 ^ a * s := by
  rw [prefixRest, ite_eq_right (not_le.mpr hab)]
  simpa [prefixRest, hab.le] using prefixRest_eq_some_of_ge (A := B) (a := b) (s := s) hA hab.le

/-- `prefixRest` is symmetric in its two strings. -/
private theorem prefixRest_comm {A a B b : ℕ} (hA : A < 2 ^ a) (hB : B < 2 ^ b) :
    prefixRest A a B b = prefixRest B b A a := by
  by_cases h : a = b
  · subst h
    simp [prefixRest, Nat.mod_eq_of_lt hA, Nat.div_eq_of_lt hA, Nat.mod_eq_of_lt hB,
      Nat.div_eq_of_lt hB, eq_comm]
  · by_cases h1 : b ≤ a <;> simp [prefixRest, h1, show a ≤ b ↔ ¬ b ≤ a by omega]

/-- The rest of the longer string has length `|a - b|`. -/
private theorem prefixRest_lt {A a B b s : ℕ} (hA : A < 2 ^ a) (hB : B < 2 ^ b)
    (h : prefixRest A a B b = some s) : s < 2 ^ ((a : ℤ) - b).natAbs := by
  unfold prefixRest at h
  split_ifs at h with hab <;> obtain rfl := Option.some.inj h <;>
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
  · rwa [show ((a : ℤ) - b).natAbs + b = a by omega]
  · rwa [show ((a : ℤ) - b).natAbs + a = b by omega]

/-- One step of the branching program for word polynomials. The state is the unmatched rest `s`
of the longer string read so far, `e` is the signed excess (the length of the positive string
read minus that of the negative one, so `s < 2 ^ |e|`), and the next block has signed length `k`
and label `β`. A block on the side of the excess is appended to the rest; a block on the other
side must agree with the beginning of the rest, or, when it is longer, begin with the rest, and
the unmatched part of the longer one remains. -/
def wordStep (e : ℤ) (s : ℕ) (k : ℤ) (β : ℕ) : Option ℕ :=
  if 0 ≤ e * k then some (s + 2 ^ e.natAbs * β)
  else if k.natAbs ≤ e.natAbs then
    if s % 2 ^ k.natAbs = β then some (s / 2 ^ k.natAbs) else none
  else if β % 2 ^ e.natAbs = s then some (β / 2 ^ e.natAbs) else none

private theorem wordStep_neg (e : ℤ) (s : ℕ) (k : ℤ) (β : ℕ) :
    wordStep (-e) s k β = wordStep e s (-k) β := by
  simp only [wordStep, Int.natAbs_neg, neg_mul, mul_neg]

/-- A step is determined by its source and target: at most one label leads from `s` to `t`. -/
private theorem wordStep_inj {e : ℤ} {s : ℕ} {k : ℤ} {β β' t : ℕ} (h : wordStep e s k β = some t)
    (h' : wordStep e s k β' = some t) : β = β' := by
  unfold wordStep at h h'
  split_ifs at h h' <;> simp only [Option.some.injEq] at h h'
  · exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel (h.trans h'.symm))
  · exact ‹s % _ = β›.symm.trans ‹_›
  · rw [← Nat.mod_add_div β (2 ^ e.natAbs), ← Nat.mod_add_div β' (2 ^ e.natAbs), ‹β % _ = s›,
      ‹β' % _ = s›, h, h']

/-- **Appending a positive block**: comparing after appending `β` (length `k`) to the first string
is one `wordStep` after comparing before. -/
private theorem prefixRest_append {A a B b β k : ℕ} (hA : A < 2 ^ a) (hB : B < 2 ^ b)
    (hβ : β < 2 ^ k) :
    prefixRest (A + 2 ^ a * β) (a + k) B b =
      (prefixRest A a B b).bind fun s => wordStep ((a : ℤ) - b) s k β := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : β = 0 := by simpa using hβ
    cases prefixRest A a B b <;> simp [wordStep]
  rcases le_or_gt b a with hba | hab
  · have hpow : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hba]
    simp only [prefixRest, ite_eq_left (by omega : b ≤ a + k), ite_eq_left hba, wordStep,
      ite_eq_left (show (0 : ℤ) ≤ ((a : ℤ) - b) * k from mul_nonneg (by omega) (by omega)),
      show ((a : ℤ) - b).natAbs = a - b by omega, hpow, mul_assoc,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]
    split_ifs <;> rfl
  · have hstep (s : ℕ) : wordStep ((a : ℤ) - b) s k β = prefixRest s (b - a) β k := by
      simp only [wordStep, ite_eq_right (not_le.mpr (mul_neg_of_neg_of_pos (a := (a : ℤ) - b)
        (b := k) (by omega) (by omega))), show ((a : ℤ) - b).natAbs = b - a by omega,
        Int.natAbs_natCast, prefixRest]
    simp only [hstep]
    rcases le_or_gt k (b - a) with hkb | hkb
    · ext t
      simp [Option.bind_eq_some_iff, prefixRest_comm (Nat.add_two_pow_mul_lt hA hβ) hB,
        prefixRest_eq_some_of_ge (Nat.add_two_pow_mul_lt hA hβ) (by omega : a + k ≤ b),
        prefixRest_eq_some_of_lt hA hab, prefixRest_eq_some_of_ge hβ hkb,
        pow_add, mul_add, mul_assoc, add_assoc]
    · have hlt : A + 2 ^ a * (β % 2 ^ (b - a)) < 2 ^ b := by
        simpa [Nat.add_sub_cancel' hab.le] using
          Nat.add_two_pow_mul_lt hA (Nat.mod_lt β (Nat.two_pow_pos (b - a)))
      have hsp : A + 2 ^ a * β = A + 2 ^ a * (β % 2 ^ (b - a)) + 2 ^ b * (β / 2 ^ (b - a)) := by
        rw [show 2 ^ b = 2 ^ a * 2 ^ (b - a) by rw [← pow_add, Nat.add_sub_cancel' hab.le],
          add_assoc, mul_assoc, ← mul_add, Nat.mod_add_div]
      simp only [prefixRest, ite_eq_left (by omega : b ≤ a + k), ite_eq_right (not_le.mpr hab),
        ite_eq_right (not_le.mpr hkb), hsp,
        Nat.add_mul_mod_of_lt _ hlt, Nat.add_mul_div_left_of_lt _ hlt]
      by_cases h2 : B % 2 ^ a = A
      · simp only [h2, ↓reduceIte, Option.bind_some]
        conv_lhs => rw [← Nat.mod_add_div B (2 ^ a), h2]
        simp
      · have hne : A + 2 ^ a * (β % 2 ^ (b - a)) ≠ B :=
          fun h => h2 (by rw [← h, Nat.add_mul_mod_of_lt _ hA])
        simp [h2, hne]

/-- **Appending a negative block**: comparing after appending `β` (length `k`) to the second
string is one `wordStep`, with signed length `-k`, after comparing before. -/
private theorem prefixRest_append_right {A a B b β k : ℕ} (hA : A < 2 ^ a) (hB : B < 2 ^ b)
    (hβ : β < 2 ^ k) :
    prefixRest A a (B + 2 ^ b * β) (b + k) =
      (prefixRest A a B b).bind fun s => wordStep ((a : ℤ) - b) s (-(k : ℤ)) β := by
  rw [prefixRest_comm hA (Nat.add_two_pow_mul_lt hB hβ), prefixRest_append hB hA hβ,
    prefixRest_comm hB hA]
  simp only [← wordStep_neg, neg_sub]

end Strings

/-! ### Prefixes of a word -/

section Prefixes

variable (p : ℤ → Prop) [DecidablePred p] (W : ℕ → ℤ) (D : ℕ → ℕ)

/-- The total length of the blocks `j < i` whose signed length `W j` satisfies `p`: with `p` the
nonnegative (negative) integers, the length of the positive (negative) string read from the first
`i` blocks of a word. -/
def wordStringLen (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if p (W j) then (W j).natAbs else 0

/-- The concatenation of the labels `D j` of the blocks `j < i` whose signed length satisfies
`p`, as a number with the first bit least significant. -/
def wordStringVal (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if p (W j) then 2 ^ wordStringLen p W j * D j else 0

/-- The signed length `∑ j < i, W j` of the first `i` blocks. -/
def wordPrefixSum (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, W j

/-- The comparison of the positive and the negative strings read from the first `i` blocks. -/
def wordRestAt (i : ℕ) : Option ℕ :=
  prefixRest (wordStringVal (0 ≤ ·) W D i) (wordStringLen (0 ≤ ·) W i)
    (wordStringVal (· < 0) W D i) (wordStringLen (· < 0) W i)

variable {p W D}

private theorem wordStringLen_succ (i : ℕ) :
    wordStringLen p W (i + 1) = wordStringLen p W i + if p (W i) then (W i).natAbs else 0 :=
  Finset.sum_range_succ _ i

private theorem wordStringVal_succ (i : ℕ) :
    wordStringVal p W D (i + 1) =
      wordStringVal p W D i + if p (W i) then 2 ^ wordStringLen p W i * D i else 0 :=
  Finset.sum_range_succ _ i

/-- The string read from the first `i` blocks has the length `wordStringLen`. -/
private theorem wordStringVal_lt (hD : ∀ j, D j < 2 ^ (W j).natAbs) (i : ℕ) :
    wordStringVal p W D i < 2 ^ wordStringLen p W i := by
  induction i with
  | zero => simp [wordStringVal, wordStringLen]
  | succ i ih =>
    rw [wordStringVal_succ, wordStringLen_succ]
    split_ifs <;> [exact Nat.add_two_pow_mul_lt ih (hD i); simpa using ih]

/-- The signed excess of the positive string over the negative string is the prefix sum. -/
private theorem wordStringLen_sub (i : ℕ) :
    (wordStringLen (0 ≤ ·) W i : ℤ) - wordStringLen (· < 0) W i = wordPrefixSum W i := by
  simp only [wordStringLen, wordPrefixSum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

@[simp]
private theorem wordRestAt_zero : wordRestAt W D 0 = some 0 := by
  simp [wordRestAt, wordStringVal, wordStringLen, prefixRest]

/-- **The branching program reads a word**: comparing the strings of the first `i + 1` blocks is
one `wordStep` after comparing those of the first `i`. -/
private theorem wordRestAt_succ (hD : ∀ j, D j < 2 ^ (W j).natAbs) (i : ℕ) :
    wordRestAt W D (i + 1) =
      (wordRestAt W D i).bind fun s => wordStep (wordPrefixSum W i) s (W i) (D i) := by
  rw [wordRestAt, wordStringVal_succ, wordStringVal_succ, wordStringLen_succ, wordStringLen_succ,
    wordRestAt, ← wordStringLen_sub]
  by_cases h : 0 ≤ W i
  · simp [h, not_lt.mpr h, prefixRest_append (wordStringVal_lt hD i) (wordStringVal_lt hD i) (hD i),
      Int.natAbs_of_nonneg h]
  · simp [h, not_le.mp h,
      prefixRest_append_right (wordStringVal_lt hD i) (wordStringVal_lt hD i) (hD i),
      Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]

/-- The rest after the first `i` blocks has length `|∑ j < i, W j|`. -/
private theorem wordRestAt_lt (hD : ∀ j, D j < 2 ^ (W j).natAbs) {i s : ℕ}
    (h : wordRestAt W D i = some s) : s < 2 ^ (wordPrefixSum W i).natAbs :=
  wordStringLen_sub i ▸ prefixRest_lt (wordStringVal_lt hD i) (wordStringVal_lt hD i) h

/-- Once the strings disagree, they disagree on every longer prefix. -/
private theorem wordRestAt_eq_none (hD : ∀ j, D j < 2 ^ (W j).natAbs) {i j : ℕ}
    (h : wordRestAt W D i = none) (hij : i ≤ j) : wordRestAt W D j = none :=
  Nat.le_induction h (fun _ _ ih => by rw [wordRestAt_succ hD, ih, Option.bind_none]) j hij

end Prefixes

/-! ### The word polynomial -/

variable {d : ℕ}

/-- A word `w : Fin d → ℤ`, extended by zeros to a sequence. -/
def wordSeq (w : Fin d → ℤ) (j : ℕ) : ℤ :=
  if h : j < d then w ⟨j, h⟩ else 0

@[simp]
theorem wordSeq_val (w : Fin d → ℤ) (i : Fin d) : wordSeq w i = w i := by
  simp [wordSeq]

variable {w : Fin d → ℤ}

/-- The labels of a choice, extended by zeros to a sequence. -/
def WordChoice.digits (x : WordChoice w) (j : ℕ) : ℕ :=
  if h : j < d then x ⟨j, h⟩ else 0

theorem WordChoice.digits_lt (x : WordChoice w) (j : ℕ) :
    x.digits j < 2 ^ (wordSeq w j).natAbs := by
  dsimp only [WordChoice.digits, wordSeq]
  split_ifs <;> simp

@[simp]
theorem WordChoice.digits_val (x : WordChoice w) (i : Fin d) : x.digits i = x i := by
  simp [WordChoice.digits]

variable (w) in
/-- The comparison of the positive string `σ(m⁺)` and the negative string `σ(m⁻)` of the
monomial `m` chosen by `x`: `σ(m⁺)` concatenates the labels of the positive blocks in order, and
`σ(m⁻)` those of the negative blocks. It is `some τ` when the shorter string is a prefix of the
longer one, with rest `τ`, and `none` otherwise. -/
def wordRest (x : WordChoice w) : Option ℕ :=
  wordRestAt (wordSeq w) x.digits d

/-- **The word polynomial with sink `τ`**: the sum of the set-multilinear monomials
`m = ∏ i, x_i` of `X(w)` whose positive string `σ(m⁺)` and negative string `σ(m⁻)` are
prefix-related with rest `τ`, so that `σ(m⁺) = σ(m⁻) τ` when `∑ i, w i ≥ 0` and
`σ(m⁻) = σ(m⁺) τ` otherwise. The word polynomial `P_w` of LST §2.2 is the sum of these over all
`τ`; fixing the sink is original (see the module docstring). -/
noncomputable def wordPoly (K : Type*) [CommSemiring K] (w : Fin d → ℤ) (τ : ℕ) :
    MvPolynomial (WordVar w) K :=
  ∑ x : WordChoice w, if wordRest w x = some τ then ∏ i, X ⟨i, x i⟩ else 0

/-- The exponent vector of the monomial chosen by `x`. -/
noncomputable def wordMono (x : WordChoice w) : WordVar w →₀ ℕ :=
  ∑ i, Finsupp.single ⟨i, x i⟩ 1

theorem wordMono_apply (x : WordChoice w) (j : Fin d) (β : Fin (2 ^ (w j).natAbs)) :
    wordMono x ⟨j, β⟩ = if x j = β then 1 else 0 := by
  classical
  rw [wordMono, sum_apply, Finset.sum_eq_single j (fun _ _ hij => by simp [hij.symm]) (by simp)]
  simp [Finsupp.single_apply, eq_comm]

theorem wordMono_injective : Function.Injective (wordMono (w := w)) := fun x y h => funext fun i =>
  by_contra fun hne => by simpa [wordMono_apply, Ne.symm hne] using congrArg (· ⟨i, x i⟩) h

theorem prod_X_eq_monomial {K : Type*} [CommSemiring K] (x : WordChoice w) :
    ∏ i, (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K) = monomial (wordMono x) 1 :=
  (monomial_sum_one Finset.univ _).symm

variable {K : Type*} [CommSemiring K]

/-- The coefficients of the word polynomial: a set-multilinear monomial has coefficient `1` when
its strings are prefix-related with rest `τ`, and `0` otherwise. -/
theorem coeff_wordPoly (τ : ℕ) (y : WordChoice w) :
    (wordPoly K w τ).coeff (wordMono y) = if wordRest w y = some τ then 1 else 0 := by
  classical
  rw [wordPoly, coeff_sum, Finset.sum_eq_single y (fun _ _ hxy => by
    split_ifs <;>
      simp [prod_X_eq_monomial, coeff_monomial, wordMono_injective.ne hxy.symm]) (by simp)]
  split_ifs <;> simp [prod_X_eq_monomial]

/-- A product of one variable from each block of `s` is set-multilinear on `s`. -/
theorem isSetMultilinear_prod_X (x : WordChoice w) (s : Finset (Fin d)) :
    IsSetMultilinear Sigma.fst s (∏ i ∈ s, (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K)) := by
  induction s using Finset.induction_on with
  | empty => simpa using isSetMultilinear_C (K := K) (Sigma.fst : WordVar w → Fin d) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.insert_eq]
    exact (isSetMultilinear_X (K := K) (Sigma.fst : WordVar w → Fin d) ⟨a, x a⟩).mul ih
      (Finset.disjoint_singleton_left.mpr ha)

/-- The word polynomial is set-multilinear on all blocks of `X(w)`. -/
theorem isSetMultilinear_wordPoly (τ : ℕ) :
    IsSetMultilinear Sigma.fst Finset.univ (wordPoly K w τ) :=
  Finset.sum_induction _ _ (fun _ _ => IsSetMultilinear.add) IsSetMultilinear.zero fun x _ => by
    split_ifs <;> [exact isSetMultilinear_prod_X x _; exact IsSetMultilinear.zero]

/-- **LST's word polynomial** `P_w` (LST §2.2): the sum of the set-multilinear monomials of `X(w)`
whose positive and negative strings are prefix-related. -/
noncomputable def wordPolyAllSinks (K : Type*) [CommSemiring K] (w : Fin d → ℤ) :
    MvPolynomial (WordVar w) K :=
  ∑ x : WordChoice w, if (wordRest w x).isSome then ∏ i, X ⟨i, x i⟩ else 0

/-- The rest of a monomial's strings has length `|∑ i, w i|`. -/
theorem wordRest_lt {x : WordChoice w} {τ : ℕ} (h : wordRest w x = some τ) :
    τ < 2 ^ (∑ i, w i).natAbs := by
  simpa [wordPrefixSum, ← Fin.sum_univ_eq_sum_range] using wordRestAt_lt x.digits_lt h

/-- LST's word polynomial `P_w` is the sum of the word polynomials with the sinks of length
`|∑ i, w i|`. -/
theorem sum_wordPoly :
    ∑ τ ∈ Finset.range (2 ^ (∑ i, w i).natAbs), wordPoly K w τ = wordPolyAllSinks K w := by
  simp only [wordPoly]
  rw [Finset.sum_comm, wordPolyAllSinks]
  exact Finset.sum_congr rfl fun x _ => by
    rcases h : wordRest w x with _ | s <;> [simp; simp [wordRest_lt h]]

/-! ### Full rank -/

section Rank

/-- The variable chosen in block `j` by a choice `r` on a set of blocks containing `j`. -/
private def blockDigit {S : Finset (Fin d)} (r : BlockChoice (Sigma.fst : WordVar w → Fin d) S)
    (j : Fin d) (h : j ∈ S) : Fin (2 ^ (w j).natAbs) :=
  Equiv.sigmaSubtype j (r ⟨j, h⟩)

@[simp]
private theorem blockDigit_spec {S : Finset (Fin d)}
    (r : BlockChoice (Sigma.fst : WordVar w → Fin d) S) (j : Fin d) (h : j ∈ S) :
    (r ⟨j, h⟩ : WordVar w) = ⟨j, blockDigit r j h⟩ :=
  congrArg Subtype.val ((Equiv.sigmaSubtype j).symm_apply_apply (r ⟨j, h⟩)).symm

/-- The choice on all blocks made of a choice `r` on the positive and `c` on the negative
blocks. -/
private def wordMerge (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w))
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w)) : WordChoice w :=
  fun i => if h : 0 ≤ w i then blockDigit r i (mem_wordBlocks.mpr h)
    else blockDigit c i (mem_wordBlocks.mpr (not_le.mp h))

private theorem blockMonomial_add_blockMonomial (r : BlockChoice (Sigma.fst : WordVar w → Fin d)
    (wordPos w)) (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w)) :
    blockMonomial Sigma.fst (wordPos w) r + blockMonomial Sigma.fst (wordNeg w) c =
      wordMono (wordMerge r c) := by
  classical
  ext ⟨j, β⟩
  by_cases h : 0 ≤ w j <;>
    simp [add_apply, blockMonomial_apply, wordMono_apply, wordMerge, mem_wordBlocks,
      lt_iff_not_ge, h]

variable (w) in
/-- The size `2 ^ |w j|` of block `j` if its signed length satisfies `p`, and `1` otherwise. -/
private def sideSize (p : ℤ → Prop) [DecidablePred p] (j : Fin d) : ℕ :=
  2 ^ (if p (w j) then (w j).natAbs else 0)

private theorem prod_sideSize (p : ℤ → Prop) [DecidablePred p] :
    ∏ j, sideSize w p j = 2 ^ wordStringLen p (wordSeq w) d := by
  simp only [sideSize, Finset.prod_pow_eq_pow_sum]
  simp [wordStringLen, ← Fin.sum_univ_eq_sum_range]

/-- The labels of a choice `x` in the blocks whose signed length satisfies `p`, and `0`
elsewhere. -/
private def sideDigits (p : ℤ → Prop) [DecidablePred p] (x : WordChoice w) (j : Fin d) :
    Fin (sideSize w p j) :=
  ⟨if p (w j) then x j else 0, by
    unfold sideSize
    split_ifs
    · exact (x j).isLt
    · simp⟩

/-- The mixed-radix value of the labels on one side is the string of that side. -/
private theorem finPiFinEquiv_sideDigits (p : ℤ → Prop) [DecidablePred p] (x : WordChoice w) :
    (finPiFinEquiv (sideDigits p x) : ℕ) = wordStringVal p (wordSeq w) x.digits d := by
  rw [finPiFinEquiv_apply, wordStringVal, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlen :
      ∏ j : Fin i, sideSize w p (Fin.castLE i.is_lt.le j) =
        2 ^ wordStringLen p (wordSeq w) i := by
    simp only [sideSize, Finset.prod_pow_eq_pow_sum, wordStringLen, ← Fin.sum_univ_eq_sum_range]
    exact congrArg (2 ^ ·)
      (Finset.sum_congr rfl fun j _ => by simp [← wordSeq_val w (Fin.castLE i.is_lt.le j)])
  rw [hlen, sideDigits, wordSeq_val, WordChoice.digits_val]
  split_ifs <;> simp [mul_comm]

/-- The labels of a choice `r` on the blocks satisfying `p`, as a tuple with the factor `1` in the
other blocks. -/
private def choiceDigits (p : ℤ → Prop) [DecidablePred p]
    (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordBlocks w p)) (j : Fin d) :
    Fin (sideSize w p j) :=
  if h : p (w j) then
    ⟨blockDigit r j (mem_wordBlocks.mpr h), by
      unfold sideSize
      rw [ite_eq_left h]
      exact (blockDigit r j _).isLt⟩
  else ⟨0, by simp [sideSize, h]⟩

private theorem choiceDigits_injective (p : ℤ → Prop) [DecidablePred p] :
    Function.Injective (choiceDigits (w := w) p) := fun r r' h => funext fun ⟨j, hj⟩ => by
  have := congrArg (fun y => (y j : ℕ)) h
  simp only [choiceDigits, dite_eq_left (mem_wordBlocks.mp hj)] at this
  exact Subtype.ext <| by rw [blockDigit_spec, blockDigit_spec, Fin.ext this]

private theorem choiceDigits_surjective (p : ℤ → Prop) [DecidablePred p] :
    Function.Surjective (choiceDigits (w := w) p) := fun y =>
  ⟨fun j => (Equiv.sigmaSubtype (j : Fin d)).symm
      ⟨y j, by simpa [sideSize, mem_wordBlocks.mp j.property] using (y j).isLt⟩,
    funext fun j => Fin.ext <| by
      by_cases h : p (w j)
      · simp [choiceDigits, h, blockDigit]
      · have : (y j : ℕ) = 0 := by simpa [sideSize, h] using (y j).isLt
        simp [choiceDigits, h, this]⟩

private theorem sideDigits_wordMerge_pos
    (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w))
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w)) :
    sideDigits (0 ≤ ·) (wordMerge r c) = choiceDigits (0 ≤ ·) r :=
  funext fun j => Fin.ext <| by
    by_cases h : 0 ≤ w j <;> simp [sideDigits, choiceDigits, wordMerge, h]

private theorem sideDigits_wordMerge_neg
    (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w))
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w)) :
    sideDigits (· < 0) (wordMerge r c) = choiceDigits (· < 0) c :=
  funext fun j => Fin.ext <| by
    by_cases h : 0 ≤ w j
    · simp [sideDigits, choiceDigits, not_lt.mpr h]
    · simp [sideDigits, choiceDigits, wordMerge, h, not_le.mp h]

/-- The bijection encoding the string chosen by `r` on the blocks satisfying `p`. -/
private noncomputable def choiceEquiv (p : ℤ → Prop) [DecidablePred p] :
    BlockChoice (Sigma.fst : WordVar w → Fin d) (wordBlocks w p) ≃
      Fin (2 ^ wordStringLen p (wordSeq w) d) :=
  (Equiv.ofBijective (choiceDigits p) ⟨choiceDigits_injective p, choiceDigits_surjective p⟩).trans
    (finPiFinEquiv.trans (finCongr (prod_sideSize p)))

private theorem card_blockChoice_wordBlocks (p : ℤ → Prop) [DecidablePred p] :
    Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordBlocks w p)) =
      2 ^ wordStringLen p (wordSeq w) d :=
  (Fintype.card_congr (choiceEquiv p)).trans (Fintype.card_fin _)

/-- The relative-rank matrix of the word polynomial: the entry for the choices `r` on the positive
and `c` on the negative blocks is `1` when their strings are prefix-related with rest `τ`. -/
private theorem relMatrix_wordPoly_apply (τ : ℕ)
    (r : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w))
    (c : BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w)) :
    relMatrix Sigma.fst (wordPos w) (wordNeg w) (wordPoly K w τ) r c =
      if prefixRest (choiceEquiv (0 ≤ ·) r) (wordStringLen (0 ≤ ·) (wordSeq w) d)
          (choiceEquiv (· < 0) c) (wordStringLen (· < 0) (wordSeq w) d) = some τ then 1 else 0 := by
  rw [relMatrix_apply, blockMonomial_add_blockMonomial, coeff_wordPoly, wordRest, wordRestAt,
    ← finPiFinEquiv_sideDigits, ← finPiFinEquiv_sideDigits, sideDigits_wordMerge_pos,
    sideDigits_wordMerge_neg]
  rfl

private theorem sum_eq_wordStringLen_sub : (∑ i, w i) =
    (wordStringLen (0 ≤ ·) (wordSeq w) d : ℤ) - wordStringLen (· < 0) (wordSeq w) d := by
  simp [wordStringLen_sub, wordPrefixSum, ← Fin.sum_univ_eq_sum_range]

/-- **Full rank** (LST §2.2): the relative-rank matrix of the word polynomial with sink `τ` has
rank equal to the smaller of its numbers of rows and columns, for every sink `τ` of the right
length `|∑ i, w i|`. -/
theorem rank_relMatrix_wordPoly {K : Type*} [Field K] {τ : ℕ}
    (hτ : τ < 2 ^ (∑ i, w i).natAbs) :
    (relMatrix Sigma.fst (wordPos w) (wordNeg w) (wordPoly K w τ)).rank =
      min (Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordPos w)))
        (Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordNeg w))) := by
  rw [sum_eq_wordStringLen_sub] at hτ
  set a := wordStringLen (0 ≤ ·) (wordSeq w) d
  set b := wordStringLen (· < 0) (wordSeq w) d
  have hle (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q]
      (hqp : wordStringLen q (wordSeq w) d ≤ wordStringLen p (wordSeq w) d)
      (hτ' : τ < 2 ^ (wordStringLen p (wordSeq w) d - wordStringLen q (wordSeq w) d)) :
      Fintype.card (BlockChoice (Sigma.fst : WordVar w → Fin d) (wordBlocks w q)) ≤
        (Matrix.of fun r c =>
          if prefixRest (choiceEquiv (w := w) p r) (wordStringLen p (wordSeq w) d)
              (choiceEquiv (w := w) q c) (wordStringLen q (wordSeq w) d) = some τ then
            (1 : K) else 0).rank :=
    Matrix.card_le_rank_of_submatrix_eq_diagonal _
      (fun c => (choiceEquiv p).symm
        ⟨(choiceEquiv q c : ℕ) + 2 ^ wordStringLen q (wordSeq w) d * τ, by
          simpa [Nat.add_sub_cancel' hqp] using
            Nat.add_two_pow_mul_lt (choiceEquiv (w := w) q c).isLt hτ'⟩)
      id (d := 1) (fun _ => one_ne_zero) <| Matrix.ext fun c c' => by
        simp [prefixRest_eq_some_of_ge (s := τ) (choiceEquiv q c').isLt hqp, Fin.val_inj,
          Matrix.diagonal_apply]
  refine le_antisymm (le_min (Matrix.rank_le_card_height _) (Matrix.rank_le_card_width _)) ?_
  rw [card_blockChoice_wordBlocks, card_blockChoice_wordBlocks]
  rcases le_total b a with h | h
  · rw [min_eq_right (Nat.pow_le_pow_right two_pos h), ← card_blockChoice_wordBlocks]
    convert hle (0 ≤ ·) (· < 0) h
      (by rwa [show ((a : ℤ) - b).natAbs = a - b by omega] at hτ) using 2
    exact Matrix.ext fun r c => relMatrix_wordPoly_apply τ r c
  · rw [min_eq_left (Nat.pow_le_pow_right two_pos h), ← card_blockChoice_wordBlocks,
      ← Matrix.rank_transpose]
    convert hle (· < 0) (0 ≤ ·) h
      (by rwa [show ((a : ℤ) - b).natAbs = b - a by omega] at hτ) using 2
    exact Matrix.ext fun c r => by
      rw [Matrix.transpose_apply, relMatrix_wordPoly_apply,
        prefixRest_comm (choiceEquiv (0 ≤ ·) r).isLt (choiceEquiv (· < 0) c).isLt]
      rfl

/-- **Relative rank of the word polynomial** (LST §2.2): it is `2 ^ (-|∑ i, w i| / 2)`, the
largest value the imbalance bound allows. -/
theorem relRank_wordPoly {K : Type*} [Field K] {τ : ℕ} (hτ : τ < 2 ^ (∑ i, w i).natAbs) :
    relRank Sigma.fst (wordPos w) (wordNeg w) (wordPoly K w τ) =
      (2 : ℝ) ^ (-((∑ i, w i).natAbs : ℝ) / 2) := by
  rw [relRank, rank_relMatrix_wordPoly hτ, card_blockChoice_wordBlocks,
    card_blockChoice_wordBlocks, sum_eq_wordStringLen_sub]
  set a := wordStringLen (0 ≤ ·) (wordSeq w) d
  set b := wordStringLen (· < 0) (wordSeq w) d
  rcases le_total b a with h | h <;>
    [rw [min_eq_right (Nat.pow_le_pow_right two_pos h),
       show ((a : ℤ) - b).natAbs = a - b by omega];
     rw [min_eq_left (Nat.pow_le_pow_right two_pos h),
       show ((a : ℤ) - b).natAbs = b - a by omega]] <;>
    · push_cast [Nat.cast_sub h]
      real_log

end Rank

/-! ### Iterated matrix multiplication -/

section IMM

/-- The generic matrix `X_i` of iterated matrix multiplication: its entry `(a, c)` is the variable
`(i, a, c)`. -/
noncomputable def immMatrix (K : Type*) [CommSemiring K] (n d : ℕ) (i : Fin d) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin d × Fin n × Fin n) K) :=
  Matrix.of fun a c => X (i, a, c)

/-- **Iterated matrix multiplication** `IMM_{n,d}`: the entry `(0, 0)` of the product
`X_0 X_1 ⋯ X_{d-1}` of `d` generic `n × n` matrices on disjoint sets of variables. Its variables
`(i, a, c)` are split into the `d` blocks `i`, the entries of `X_i`. -/
noncomputable def imm (K : Type*) [CommSemiring K] (n d : ℕ) [NeZero n] :
    MvPolynomial (Fin d × Fin n × Fin n) K :=
  (List.ofFn (immMatrix K n d)).prod 0 0

/-- A projection of `IMM_{n,d}` is a sum over the paths `0 = p 0, p 1, …, p d = 0` of products of
the substituted entries. -/
theorem projection_imm {σ : Type*} {n : ℕ} [NeZero n] (ρ : Fin d × Fin n × Fin n → σ ⊕ K) :
    projection ρ (imm K n d) = ∑ p : Fin (d + 1) → Fin n,
      if p 0 = 0 ∧ p (Fin.last d) = 0 then
        ∏ i : Fin d, Sum.elim X (fun a => C a) (ρ (i, p i.castSucc, p i.succ)) else 0 := by
  change ((projection ρ).mapMatrix (List.ofFn (immMatrix K n d)).prod) 0 0 = _
  rw [map_list_prod, List.map_ofFn, Matrix.list_prod_ofFn_apply]
  simp only [Function.comp_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, immMatrix,
    Matrix.of_apply, projection_X]

end IMM

/-! ### Word polynomials are projections of IMM -/

section Projection

private theorem wordPrefixSum_wordSeq {t : ℕ} (ht : t ≤ d) :
    wordPrefixSum (wordSeq w) t = ∑ i : Fin d with i.val < t, w i := by
  rw [wordPrefixSum, show Finset.range t = (Finset.range d).filter (· < t) from
    Finset.ext fun _ => by simp only [Finset.mem_range, Finset.mem_filter]; omega,
    Finset.sum_filter, ← Fin.sum_univ_eq_sum_range, Finset.sum_filter]
  simp

/-- The rest after one more block, for a word indexed by `Fin d`. -/
private theorem wordRestAt_castSucc (x : WordChoice w) (i : Fin d) :
    wordRestAt (wordSeq w) x.digits ((i : ℕ) + 1) =
      (wordRestAt (wordSeq w) x.digits i).bind
        fun s => wordStep (wordPrefixSum (wordSeq w) i) s (w i) (x i) := by
  rw [wordRestAt_succ x.digits_lt, wordSeq_val, WordChoice.digits_val]

/-- The state at layer `i + 1` that the column `c` of matrix `i` stands for: the sink `τ` at the
last layer, and `c` itself elsewhere. -/
def wordTarget (τ : ℕ) (i : Fin d) (c : ℕ) : ℕ :=
  if (i : ℕ) + 1 = d then τ else c

/-- **The substitution of Lemma 8**: the variable `(i, a, c)` of `IMM_{n,d}` becomes the variable
`⟨i, β⟩` of block `i` of `X(w)` when the branching program for the word polynomial with sink `τ`
has an edge labelled `β` from state `a` at layer `i` to state `wordTarget τ i c` at layer `i + 1`,
and `0` when it has no such edge. -/
noncomputable def wordSubst (w : Fin d → ℤ) (τ n : ℕ) (K : Type*) [Zero K] :
    Fin d × Fin n × Fin n → WordVar w ⊕ K :=
  fun (i, a, c) => if h : ∃ β : Fin (2 ^ (w i).natAbs),
      wordStep (wordPrefixSum (wordSeq w) i) a (w i) β = some (wordTarget τ i c)
    then Sum.inl ⟨i, h.choose⟩ else Sum.inr 0

/-- The substitution of Lemma 8 respects the blocks: a variable of block `i` of `IMM_{n,d}`
becomes a variable of block `i` of `X(w)`. -/
theorem wordSubst_eq_inl {τ n : ℕ} {i : Fin d} {a c : Fin n} {v : WordVar w}
    (h : wordSubst w τ n K (i, a, c) = Sum.inl v) : v.1 = i := by
  dsimp only [wordSubst] at h
  split_ifs at h
  exact congrArg Sigma.fst (Sum.inl.inj h).symm

/-- The substitution of Lemma 8 substitutes no constant but `0`. -/
theorem wordSubst_eq_inr {τ n : ℕ} {i : Fin d} {a c : Fin n} {k : K}
    (h : wordSubst w τ n K (i, a, c) = Sum.inr k) : k = 0 := by
  dsimp only [wordSubst] at h
  split_ifs at h
  exact (Sum.inr.inj h).symm

/-- The substituted entry `(a, c)` of matrix `i` is the label of the edge from `a` to
`wordTarget τ i c`, written as a sum over the possible labels. -/
private theorem elim_wordSubst (τ : ℕ) {n : ℕ} (i : Fin d) (a c : Fin n) :
    Sum.elim X (fun k => C k) (wordSubst w τ n K (i, a, c)) =
      ∑ β : Fin (2 ^ (w i).natAbs),
        if wordStep (wordPrefixSum (wordSeq w) i) a (w i) β = some (wordTarget τ i c) then
          (X ⟨i, β⟩ : MvPolynomial (WordVar w) K) else 0 := by
  rw [wordSubst]
  split_ifs with h
  · rw [Finset.sum_eq_single h.choose
      (fun _ _ hβ => ite_eq_right fun h' => hβ (Fin.ext (wordStep_inj h' h.choose_spec))) (by simp)]
    simp [h.choose_spec]
  · simp [not_exists.mp h]

variable {n : ℕ} [NeZero n]

/-- A path of states through the branching program of the word polynomial with sink `τ` that
reads the choice `x`, as a path through the indices of `IMM_{n,d}` from `0` to `0`. -/
private def IsWordPath (τ : ℕ) (x : WordChoice w) (p : Fin (d + 1) → Fin n) : Prop :=
  (p 0 = 0 ∧ p (Fin.last d) = 0) ∧ ∀ i : Fin d,
    wordStep (wordPrefixSum (wordSeq w) i) (p i.castSucc) (w i) (x i) =
      some (wordTarget τ i (p i.succ))

private theorem IsWordPath.wordRestAt_eq {τ : ℕ} {x : WordChoice w} {p : Fin (d + 1) → Fin n}
    (hp : IsWordPath τ x p) (hτ : τ < 2 ^ (∑ i, w i).natAbs) :
    ∀ (i : ℕ) (hi : i ≤ d),
      wordRestAt (wordSeq w) x.digits i = some (if i = d then τ else (p ⟨i, by omega⟩).val)
  | 0, _ => by
    split_ifs with h
    · subst h
      simp [show τ = 0 by simpa using hτ]
    · simp [show (⟨0, _⟩ : Fin (d + 1)) = 0 from rfl, hp.1.1]
  | i + 1, hi => by
    rw [wordRestAt_castSucc x ⟨i, by omega⟩, IsWordPath.wordRestAt_eq hp hτ i (by omega),
      ite_eq_right (by omega), Option.bind_some]
    exact hp.2 ⟨i, by omega⟩

private theorem IsWordPath.unique {τ : ℕ} {x : WordChoice w} {p q : Fin (d + 1) → Fin n}
    (hτ : τ < 2 ^ (∑ i, w i).natAbs) (hp : IsWordPath τ x p) (hq : IsWordPath τ x q) : p = q :=
  funext fun j => by
    by_cases hj : (j : ℕ) = d
    · obtain rfl : j = Fin.last d := Fin.ext hj
      exact hp.1.2.trans hq.1.2.symm
    · simpa [ite_eq_right hj, Fin.ext_iff] using
        (hp.wordRestAt_eq hτ j (by omega)).symm.trans (hq.wordRestAt_eq hτ j (by omega))

/-- When the strings of `x` are prefix-related with rest `τ`, the states of the branching program
form a path through the indices of `IMM_{n,d}`. -/
private theorem exists_isWordPath {b : ℕ} (hw : IsUnbiased w b) (hn : 2 ^ b ≤ n) {τ : ℕ}
    {x : WordChoice w} (hx : wordRest w x = some τ) : ∃ p : Fin (d + 1) → Fin n,
      IsWordPath τ x p := by
  have hsome (i : ℕ) (hi : i ≤ d) : (wordRestAt (wordSeq w) x.digits i).isSome :=
    Option.isSome_iff_ne_none.mpr fun h => by
      simp [wordRest, wordRestAt_eq_none x.digits_lt h hi] at hx
  have hlt (i : ℕ) (hi : i ≤ d) : (wordRestAt (wordSeq w) x.digits i).get (hsome i hi) < n :=
    (wordRestAt_lt x.digits_lt (Option.some_get (hsome i hi)).symm).trans_le <|
      (Nat.pow_le_pow_right two_pos (wordPrefixSum_wordSeq hi ▸ hw i hi)).trans hn
  refine ⟨fun j => if (j : ℕ) = d then 0 else ⟨_, hlt j (by omega)⟩, ⟨⟨?_, by simp⟩, fun i => ?_⟩⟩
  · ext
    dsimp only
    split_ifs <;> simp
  · have hstep := wordRestAt_castSucc x i
    rw [← Option.some_get (hsome i i.isLt.le), Option.bind_some] at hstep
    simp only [Fin.val_castSucc, Fin.val_succ, i.isLt.ne, ↓reduceIte, wordTarget, ← hstep]
    split_ifs with h
    · rwa [h]
    · exact (Option.some_get (hsome (i + 1) i.isLt)).symm

/-- **LST Lemma 8, fixed-sink form** (the substitution): substituting `wordSubst` into
`IMM_{n,d}` gives the word polynomial with sink `τ`, for a `b`-unbiased word and `2 ^ b ≤ n`. -/
theorem projection_wordSubst_imm {b : ℕ} (hw : IsUnbiased w b) (hn : 2 ^ b ≤ n)
    {τ : ℕ} (hτ : τ < 2 ^ (∑ i, w i).natAbs) :
    projection (wordSubst w τ n K) (imm K n d) = wordPoly K w τ := by
  rw [projection_imm]
  simp only [elim_wordSubst, Finset.prod_univ_sum, Fintype.piFinset_univ, Fintype.prod_ite_zero,
    Finset.ite_sum_zero, ← ite_and]
  rw [Finset.sum_comm, wordPoly]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : wordRest w x = some τ
  · obtain ⟨p₀, hp₀⟩ := exists_isWordPath hw hn hx
    rw [ite_eq_left hx, Finset.sum_eq_single p₀]
    · simp [hp₀.1, hp₀.2]
    · exact fun p _ hp => ite_eq_right fun h => hp (IsWordPath.unique hτ h hp₀)
    · simp
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right fun h =>
      hx (by simpa [wordRest] using IsWordPath.wordRestAt_eq h hτ d le_rfl)

/-- **LST Lemma 8, fixed-sink form**: the word polynomial with sink `τ` of a `b`-unbiased word is
a projection of `IMM_{n,d}` for every `n ≥ 2 ^ b`. The substitution `wordSubst` maps each variable
of block `i` of `IMM_{n,d}` to a variable of block `i` of `X(w)` or to `0`
(`wordSubst_eq_inl`, `wordSubst_eq_inr`). -/
theorem isProjection_wordPoly_imm {b : ℕ} (hw : IsUnbiased w b) (hn : 2 ^ b ≤ n)
    {τ : ℕ} (hτ : τ < 2 ^ (∑ i, w i).natAbs) :
    IsProjection (wordPoly K w τ) (imm K n d) :=
  ⟨wordSubst w τ n K, projection_wordSubst_imm hw hn hτ⟩

end Projection

end Cslib.Circuits.Arithmetic
