/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.AffineHash
public import CslibFrontier.Crypto.Computational.InaccessibleEntropy.Basic
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Crypto.Computational.OneWay.Collision
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.UniformRelabel

/-!
# Inaccessible average max-entropy from any one-way function

Given any uniform `OneWay` function `f`, output-length normalization
(`OneWay.exists_fixedOutputLength`) produces a one-way function `g` sending `n`-bit inputs to
`m(n)`-bit outputs. Following `[HHRVW2020]`, Section 4.2, Theorem 4.5 (pp. 21–25), we combine `g`
with the constructible `3`-wise independent Boolean affine hash family `affineHash` on `m(n)`-bit
strings (`isThreeWiseIndependentHash_affineHash`) and a dyadic `(Nat.log 2 n + 1)`-bit prefix
index `r` truncated at `min r n`:
$$F_0(x, A, b, r) = \bigl(A, b, r, \mathrm{zeroPadPrefix}\;n\;r\;(A\,g(x) + b)\bigr).$$

Parameterizing the light-sibling set by a polynomial threshold exponent `c : ℕ`,
$$\widetilde{L}_c(y_0, r) =
  \{y_0\} \cup \{y \mid 4 (n + 1)^c |g^{-1}(y)| \le 2^{n - \min(r, n)}\},$$
establishes `[HHRVW2020]`, Theorem 4.5 against uniform strict-PPT adversaries (with an
adversary-independent accessible-set family for each `c`, stronger than Definition 3.9's
adversary-dependent quantifier):

1. **Claim 4.6** (`rompelBase_escape_le_mul_inversion`, pp. 21–22): sampling a prefix-colliding
   affine seed via `adjustAffineSeed` (`toReal_map_adjustAffineSeed_eq`) turns any adversary `A`
   into a uniform strict-PPT `g`-inverter (`rompelBaseInverter`) whose inversion success is at least
   `1 / (4 * (n + 1) ^ c)` of `A`'s escape probability outside `L_{0, c}`.
2. **Claim 4.8** (`le_rompelBase_heavy_sibling_prob`, p. 23): for `gFin x ≠ gFin x*` with
   `|gFin⁻¹(gFin x)| ≤ |gFin⁻¹(gFin x*)| ≤ 2^(n - r)`, `3`-wise independence and Markov's
   inequality show that uniform resampling from `F₀⁻¹(F₀(x, s, r))` hits `(x*, s, r)` with
   probability at least `2^(-n) / 8`.
3. **Claim 4.7** (`rompelBase_accessible_le_conditionalEntropy_sub`, pp. 21, 23–25): Markov's
   inequality on `collisionProbability` bounds heavy fibers `|gFin⁻¹(gFin x*)| ≥ 2^(n - c⌊log₂ n⌋)`,
   and for every remaining distinct-image pair with `|gFin⁻¹(gFin x)| ≤ |gFin⁻¹(gFin x*)|`, all
   `c * Nat.log 2 n + 1` truncation lengths `r_j = n - (Nat.log 2 |gFin⁻¹(gFin x*)| + 1 + j)`
   simultaneously satisfy Claim 4.8 and exclude `gFin x*` from `rompelLightImages c`, yielding a
   gap of at least `(c * Nat.log 2 n + 1) / (64 * (n + 1))` (recovering `1 / (64 * (n + 1))` at
   `c = 0`).
4. **Theorem 4.5** (`OneWay.rompelBase_logGap`, p. 21): for a `OneWay` function `g` with fixed
   output length `m(n)`, the single uniform polynomial-time function family
   `rompelBaseEvalWord g outLen` achieves an eventual `d * Real.logb 2 n / n` entropy gap for every
   constant `d > 0`. `OneWay.rompelFamily` packages each threshold exponent `c` as an
   `InaccessibleEntropyFamily` with integer denominator
   `rompelGapDenom c n = 64 * (n + 1) / (c * Nat.log 2 n + 1) + 1`.
   `OneWay.exists_rompelBase_logGap` and `OneWay.exists_inaccessibleEntropyFamily` apply this to an
   arbitrary `OneWay` function, after normalizing its output length.

`F₀` differs from the source's $F(x, g, i) = (g(f(x))_{1, \dots, i}, g, i)$ on
$\{0,1\}^n \times G \times [n]$ in three ways:

* **The hash family.** `affineHash` from `m(n)` to `n` bits is one of the constructible `3`-wise
  independent families that Theorem 4.5 allows, but its seed has `n * m(n) + n` bits. The input
  width is `rompelBaseInLen n m = n + (n * m + n) + (Nat.log 2 n + 1)`, which is `Θ(n * m(n))` and
  so `Θ(n ^ 2)` even for length-preserving `g`. The source's `O(n)` width, which its Theorem 5.2
  (p. 26) uses, needs a `3`-wise independent family with `O(n)`-bit descriptions.
* **The prefix length.** It is `min r n` for a uniform `(Nat.log 2 n + 1)`-bit number `r`, so it
  ranges over `{0, …, n}` with extra mass at `n`, instead of being uniform on `[n]`.
* **The one-way function.** The source takes a length-preserving `f`. Here `g` has any fixed
  output length `m(n)`, and `OneWay.exists_fixedOutputLength` pads an arbitrary `OneWay` function to
  such a `g`.

## Main definitions

* `Cslib.Crypto.rompelTruncWidth`, `Cslib.Crypto.rompelSeedWidth`, `Cslib.Crypto.rompelBaseInLen`,
  `Cslib.Crypto.rompelBaseOutLen`, `Cslib.Crypto.rompelGapDenom`: bit-width and gap-denominator
  schedules of $F_0$.
* `Cslib.Crypto.RompelBaseInput`, `Cslib.Crypto.RompelBaseOutput`: structured finite views of
  $F_0$'s inputs and outputs, with bit-string equivalences `rompelBaseInputEquiv` and
  `rompelBaseOutputEquiv`.
* `Cslib.Crypto.rompelBaseHashFin`, `Cslib.Crypto.rompelBaseEvalWord`: finite and word-level
  evaluators of $F_0$.
* `Cslib.Crypto.rompelLightImages`, `Cslib.Crypto.rompelAccessibleInputSet`,
  `Cslib.Crypto.rompelAccessibleSet`: polynomial-threshold light-sibling sets and accessible
  preimage sets $L_{0, c}$.
* `Cslib.Crypto.rompelBaseInverter`: uniform strict-PPT OWF inverter reduction from $F_0$ escape.

## Main results

* `Cslib.Crypto.computableInPolyTime_rompelBaseEvalWord`: plain polynomial-time certificate for
  `rompelBaseEvalWord`.
* `Cslib.Crypto.isPPT_rompelBaseInverter`: plain uniform strict-PPT certificate for
  `rompelBaseInverter`.
* `Cslib.Crypto.rompelBase_escape_le_mul_inversion`: Claim 4.6 (`[HHRVW2020]`, pp. 21–22).
* `Cslib.Crypto.le_rompelBase_heavy_sibling_prob`: Claim 4.8 (`[HHRVW2020]`, p. 23).
* `Cslib.Crypto.rompelBase_accessible_le_conditionalEntropy_sub`: Claim 4.7
  (`[HHRVW2020]`, pp. 21, 23–25).
* `Cslib.Crypto.OneWay.rompelBase_logGap`: Theorem 4.5 (`[HHRVW2020]`, p. 21) for `F₀`, with the
  deviations above: one fixed base family achieving eventual gap `d * Real.logb 2 n / n` for every
  `d > 0`.
* `Cslib.Crypto.OneWay.exists_rompelBase_logGap`,
  `Cslib.Crypto.OneWay.exists_inaccessibleEntropyFamily`: the same family from an arbitrary
  `OneWay` function, and an `InaccessibleEntropyFamily` from it.

## References

* [I. Haitner, T. Holenstein, O. Reingold, S. Vadhan, H. Wee, *Inaccessible Entropy II: IE
  Functions and Universal One-Way Hashing*, Section 4.2, Theorem 4.5 and Claims 4.6–4.8,
  pp. 21–25][HHRVW2020]
* [J. Rompel, *One-Way Functions are Necessary and Sufficient for Secure Signatures*, Section 3,
  pp. 388–391][Rompel1990]
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Cslib.BitString.LinearHash Finset Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Bit-width schedule and structured input/output views -/

/-- Bit width $\lfloor \log_2 n \rfloor + 1$ of the truncation-length field in $F_0$, large enough
to represent every $r \in \{0, \dots, n\}$ injectively (`n < 2 ^ rompelTruncWidth n`). -/
@[expose] def rompelTruncWidth (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Affine seed bit width $n m + n$ for hashing $m$-bit images to $n$-bit digests. -/
@[expose] def rompelSeedWidth (n m : ℕ) : ℕ := n * m + n

/-- Total input bit width $n + (n m + n) + (\lfloor \log_2 n \rfloor + 1)$ of $F_0$. -/
@[expose] def rompelBaseInLen (n m : ℕ) : ℕ := n + rompelSeedWidth n m + rompelTruncWidth n

/-- Total output bit width $(n m + n) + (\lfloor \log_2 n \rfloor + 1) + n$ of $F_0$. -/
@[expose] def rompelBaseOutLen (n m : ℕ) : ℕ := rompelSeedWidth n m + rompelTruncWidth n + n

/-- Integer entropy-gap denominator
$\lfloor 64 (n + 1) / (c \lfloor \log_2 n \rfloor + 1) \rfloor + 1$ at polynomial light-image
threshold exponent `c`. -/
@[expose] def rompelGapDenom (c n : ℕ) : ℕ :=
  64 * (n + 1) / (c * Nat.log 2 n + 1) + 1

@[fun_prop]
theorem computableInPolyTime_rompelTruncWidth :
    ComputableInPolyTime rompelTruncWidth encUnary encUnary := by
  fun_prop [rompelTruncWidth]

@[fun_prop]
theorem computableInPolyTime_rompelGapDenom (c : ℕ) :
    ComputableInPolyTime (rompelGapDenom c) encUnary encUnary := by
  fun_prop [rompelGapDenom]

theorem rompelGapDenom_pos (c n : ℕ) : 1 ≤ rompelGapDenom c n :=
  Nat.succ_pos _

theorem lt_two_pow_rompelTruncWidth (n : ℕ) : n < 2 ^ rompelTruncWidth n := by
  simpa only [rompelTruncWidth] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n

theorem two_pow_rompelTruncWidth_le (n : ℕ) : 2 ^ rompelTruncWidth n ≤ 2 * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · rw [rompelTruncWidth, Nat.pow_succ]
    linarith [Nat.pow_log_le_self 2 hn.ne']

/-- Structured input `(preimage, hashRows, hashShift, truncBits)` to `[HHRVW2020]`'s base function
$F_0$ (Section 4.2, Theorem 4.5, p. 21). -/
structure RompelBaseInput (n m : ℕ) where
  /-- Uniform `n`-bit input $x$ to the normalized one-way function $g$. -/
  preimage : BitString n
  /-- Matrix rows of the Boolean affine hash `BitString m → BitString n`. -/
  hashRows : Fin n → BitString m
  /-- Shift vector of the Boolean affine hash $h_{A, b}$. -/
  hashShift : BitString n
  /-- `(Nat.log 2 n + 1)`-bit word encoding the saturating prefix length $r \le n$. -/
  truncBits : BitString (rompelTruncWidth n)
  deriving DecidableEq, Fintype

instance (n m : ℕ) : Nonempty (RompelBaseInput n m) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Saturating prefix length $r = \min(n, \mathrm{binaryValue}(\mathrm{truncBits})) \le n$. -/
@[expose] def RompelBaseInput.truncIndex {n m : ℕ} (z : RompelBaseInput n m) : ℕ :=
  BitString.boundedBinaryValue n (List.ofFn z.truncBits)

theorem RompelBaseInput.truncIndex_le {n m : ℕ} (z : RompelBaseInput n m) : z.truncIndex ≤ n :=
  BitString.boundedBinaryValue_le n (List.ofFn z.truncBits)

/-- Pack a `RompelBaseInput n m` into a word of length `rompelBaseInLen n m`. -/
@[expose] def RompelBaseInput.packWord {n m : ℕ} (z : RompelBaseInput n m) : List Bool :=
  List.ofFn z.preimage ++ packAffineSeed (z.hashRows, z.hashShift) ++ List.ofFn z.truncBits

@[simp] theorem RompelBaseInput.length_packWord {n m : ℕ} (z : RompelBaseInput n m) :
    z.packWord.length = rompelBaseInLen n m := by
  simp [RompelBaseInput.packWord, rompelBaseInLen, rompelSeedWidth]; omega

/-- Unpack a word into a `RompelBaseInput n m`. -/
@[expose] def RompelBaseInput.unpackWord (n m : ℕ) (w : List Bool) : RompelBaseInput n m :=
  let sLen := rompelSeedWidth n m
  let rest := w.drop n
  let seed := unpackAffineSeed n m (rest.take sLen)
  { preimage := BitString.ofList n (w.take n)
    hashRows := seed.1
    hashShift := seed.2
    truncBits := BitString.ofList (rompelTruncWidth n) (rest.drop sLen) }

@[simp] theorem RompelBaseInput.unpackWord_packWord {n m : ℕ} (z : RompelBaseInput n m) :
    RompelBaseInput.unpackWord n m z.packWord = z := by
  rcases z with ⟨_, rows, shift, _⟩
  simp only [RompelBaseInput.packWord, RompelBaseInput.unpackWord, rompelSeedWidth,
    List.append_assoc, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    List.take_left' (length_packAffineSeed (rows, shift)),
    List.drop_left' (length_packAffineSeed (rows, shift)),
    unpackAffineSeed_packAffineSeed, BitString.ofList_ofFn]

theorem RompelBaseInput.packWord_unpackWord {n m : ℕ} {w : List Bool}
    (hw : w.length = rompelBaseInLen n m) :
    (RompelBaseInput.unpackWord n m w).packWord = w := by
  have hx : (w.take n).length = n := by simp [hw, rompelBaseInLen]; omega
  have hs : ((w.drop n).take (rompelSeedWidth n m)).length = rompelSeedWidth n m := by
    simp [hw, rompelBaseInLen]; omega
  have ht : ((w.drop n).drop (rompelSeedWidth n m)).length = rompelTruncWidth n := by
    simp [hw, rompelBaseInLen]
  simp only [RompelBaseInput.unpackWord, RompelBaseInput.packWord, Prod.mk.eta,
    packAffineSeed_unpackAffineSeed hs, BitString.ofFn_ofList hx, BitString.ofFn_ofList ht,
    List.append_assoc, List.take_append_drop]

/-- Exact bit-string equivalence between `RompelBaseInput n m` and
`BitString (rompelBaseInLen n m)`. -/
@[expose] def rompelBaseInputEquiv (n m : ℕ) :
    RompelBaseInput n m ≃ BitString (rompelBaseInLen n m) where
  toFun z := BitString.ofList (rompelBaseInLen n m) z.packWord
  invFun b := RompelBaseInput.unpackWord n m (List.ofFn b)
  left_inv z := by
    dsimp only
    rw [BitString.ofFn_ofList z.length_packWord, RompelBaseInput.unpackWord_packWord]
  right_inv b := by
    dsimp only
    rw [RompelBaseInput.packWord_unpackWord List.length_ofFn, BitString.ofList_ofFn]

@[simp] theorem ofFn_rompelBaseInputEquiv {n m : ℕ} (z : RompelBaseInput n m) :
    List.ofFn (rompelBaseInputEquiv n m z) = z.packWord :=
  BitString.ofFn_ofList z.length_packWord

/-- Structured output `(hashRows, hashShift, truncBits, prefixDigest)` of `[HHRVW2020]`'s base
function $F_0$ (Section 4.2, Theorem 4.5, p. 21). -/
structure RompelBaseOutput (n m : ℕ) where
  /-- Matrix rows of the Boolean affine hash $h_{A, b}$. -/
  hashRows : Fin n → BitString m
  /-- Shift vector of the Boolean affine hash $h_{A, b}$. -/
  hashShift : BitString n
  /-- `(Nat.log 2 n + 1)`-bit word encoding the saturating prefix length $r$. -/
  truncBits : BitString (rompelTruncWidth n)
  /-- Zero-padded `r`-bit prefix of $h_{A, b}(g(x))$. -/
  prefixDigest : BitString n
  deriving DecidableEq, Fintype

/-- Pack a `RompelBaseOutput n m` into a word of length `rompelBaseOutLen n m`. -/
@[expose] def RompelBaseOutput.packWord {n m : ℕ} (y : RompelBaseOutput n m) : List Bool :=
  packAffineSeed (y.hashRows, y.hashShift) ++ List.ofFn y.truncBits ++ List.ofFn y.prefixDigest

@[simp] theorem RompelBaseOutput.length_packWord {n m : ℕ} (y : RompelBaseOutput n m) :
    y.packWord.length = rompelBaseOutLen n m := by
  simp [RompelBaseOutput.packWord, rompelBaseOutLen, rompelSeedWidth]; omega

/-- Unpack a word into a `RompelBaseOutput n m`. -/
@[expose] def RompelBaseOutput.unpackWord (n m : ℕ) (w : List Bool) : RompelBaseOutput n m :=
  let sLen := rompelSeedWidth n m
  let tLen := rompelTruncWidth n
  let seed := unpackAffineSeed n m (w.take sLen)
  let rest := w.drop sLen
  { hashRows := seed.1
    hashShift := seed.2
    truncBits := BitString.ofList tLen (rest.take tLen)
    prefixDigest := BitString.ofList n (rest.drop tLen) }

@[simp] theorem RompelBaseOutput.unpackWord_packWord {n m : ℕ} (y : RompelBaseOutput n m) :
    RompelBaseOutput.unpackWord n m y.packWord = y := by
  rcases y with ⟨rows, shift, _, _⟩
  simp only [RompelBaseOutput.packWord, RompelBaseOutput.unpackWord, rompelSeedWidth,
    List.append_assoc, List.take_left' (length_packAffineSeed (rows, shift)),
    List.drop_left' (length_packAffineSeed (rows, shift)),
    List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    unpackAffineSeed_packAffineSeed, BitString.ofList_ofFn]

theorem RompelBaseOutput.packWord_unpackWord {n m : ℕ} {w : List Bool}
    (hw : w.length = rompelBaseOutLen n m) :
    (RompelBaseOutput.unpackWord n m w).packWord = w := by
  have hs : (w.take (rompelSeedWidth n m)).length = rompelSeedWidth n m := by
    simp [hw, rompelBaseOutLen]; omega
  have ht : ((w.drop (rompelSeedWidth n m)).take (rompelTruncWidth n)).length =
      rompelTruncWidth n := by
    simp [hw, rompelBaseOutLen]; omega
  have hd : ((w.drop (rompelSeedWidth n m)).drop (rompelTruncWidth n)).length = n := by
    simp [hw, rompelBaseOutLen]
  simp only [RompelBaseOutput.unpackWord, RompelBaseOutput.packWord, Prod.mk.eta,
    packAffineSeed_unpackAffineSeed hs, BitString.ofFn_ofList ht, BitString.ofFn_ofList hd,
    List.append_assoc, List.take_append_drop]

/-- Exact bit-string equivalence between `RompelBaseOutput n m` and
`BitString (rompelBaseOutLen n m)`. -/
@[expose] def rompelBaseOutputEquiv (n m : ℕ) :
    RompelBaseOutput n m ≃ BitString (rompelBaseOutLen n m) where
  toFun y := BitString.ofList (rompelBaseOutLen n m) y.packWord
  invFun b := RompelBaseOutput.unpackWord n m (List.ofFn b)
  left_inv y := by
    dsimp only
    rw [BitString.ofFn_ofList y.length_packWord, RompelBaseOutput.unpackWord_packWord]
  right_inv b := by
    dsimp only
    rw [RompelBaseOutput.packWord_unpackWord List.length_ofFn, BitString.ofList_ofFn]

/-! ### Finite and word-level evaluators of $F_0$ -/

/-- Finite evaluator $F_0(x, A, b, r) = (A, b, r, \mathrm{zeroPadPrefix}\;n\;r\;(A\,g(x) + b))$
(`[HHRVW2020]`, Section 4.2, Theorem 4.5, p. 21). -/
@[expose] def rompelBaseHashFin {n m : ℕ} (gFin : BitString n → BitString m)
    (z : RompelBaseInput n m) : RompelBaseOutput n m where
  hashRows := z.hashRows
  hashShift := z.hashShift
  truncBits := z.truncBits
  prefixDigest := zeroPadPrefix n z.truncIndex
    (Cslib.BitString.LinearHash.affineHash (z.hashRows, z.hashShift) (gFin z.preimage))

theorem rompelBaseHashFin_eq_iff {n m : ℕ} (gFin : BitString n → BitString m)
    (z' z : RompelBaseInput n m) :
    rompelBaseHashFin gFin z' = rompelBaseHashFin gFin z ↔
      z'.hashRows = z.hashRows ∧ z'.hashShift = z.hashShift ∧ z'.truncBits = z.truncBits ∧
        prefixProj n z.truncIndex
          (Cslib.BitString.LinearHash.affineHash (z.hashRows, z.hashShift) (gFin z'.preimage)) =
          prefixProj n z.truncIndex
            (Cslib.BitString.LinearHash.affineHash (z.hashRows, z.hashShift)
              (gFin z.preimage)) := by
  cases z'
  cases z
  simp only [rompelBaseHashFin, RompelBaseOutput.mk.injEq, RompelBaseInput.truncIndex]
  refine and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun h3 => ?_
  rw [h1, h2, h3, zeroPadPrefix_eq_iff_prefixProj_eq]
  rfl

/-- Word-level evaluator of `[HHRVW2020]`'s base function $F_0$
(Section 4.2, Theorem 4.5, p. 21). -/
@[expose] def rompelBaseEvalWord (g : List Bool → List Bool) (outLen : ℕ → ℕ)
    (n : ℕ) (zWord : List Bool) : List Bool :=
  let m := outLen n
  let sLen := rompelSeedWidth n m
  let tLen := rompelTruncWidth n
  let x := BitString.listRow n 0 (zWord.take n)
  let rest := zWord.drop n
  let seed := BitString.listRow sLen 0 (rest.take sLen)
  let rBits := BitString.listRow tLen 0 (rest.drop sLen)
  let r := BitString.boundedBinaryValue n rBits
  let gx := BitString.listRow m 0 (g x)
  let fullHash := wordAffineHash n seed gx
  seed ++ rBits ++ (fullHash.take r ++ List.replicate (n - r) false)

@[simp] theorem length_rompelBaseEvalWord (g : List Bool → List Bool) (outLen : ℕ → ℕ)
    (n : ℕ) (zWord : List Bool) :
    (rompelBaseEvalWord g outLen n zWord).length = rompelBaseOutLen n (outLen n) := by
  let r := BitString.boundedBinaryValue n
    (BitString.listRow (rompelTruncWidth n) 0 ((zWord.drop n).drop (rompelSeedWidth n (outLen n))))
  have hr : r ≤ n := BitString.boundedBinaryValue_le n _
  simp only [rompelBaseEvalWord, rompelBaseOutLen, List.length_append, BitString.length_listRow,
    List.length_take, length_wordAffineHash, List.length_replicate]
  change rompelSeedWidth n (outLen n) + rompelTruncWidth n + (min r n + (n - r)) = _
  omega

/-- On packed inputs, `rompelBaseEvalWord` computes `rompelBaseHashFin` exactly. -/
theorem rompelBaseEvalWord_packWord (g : List Bool → List Bool) (outLen : ℕ → ℕ) {n : ℕ}
    (z : RompelBaseInput n (outLen n)) :
    rompelBaseEvalWord g outLen n z.packWord =
      (rompelBaseHashFin (wordToFinMap n (outLen n) g) z).packWord := by
  have hs := length_packAffineSeed (z.hashRows, z.hashShift)
  simp only [rompelBaseEvalWord, RompelBaseInput.packWord, RompelBaseOutput.packWord,
    rompelBaseHashFin, rompelSeedWidth, List.append_assoc, List.take_left' List.length_ofFn,
    List.drop_left' List.length_ofFn, List.take_left' hs, List.drop_left' hs,
    BitString.listRow_zero, BitString.ofList_ofFn, BitString.ofFn_ofList hs]
  rw [wordAffineHash_eq_ofFn, unpackAffineSeed_packAffineSeed, ofFn_zeroPadPrefix,
    Nat.min_eq_left z.truncIndex_le]
  rfl

theorem wordToFinMap_rompelBaseEvalWord (g : List Bool → List Bool) (outLen : ℕ → ℕ) {n : ℕ}
    (z : RompelBaseInput n (outLen n)) :
    wordToFinMap (rompelBaseInLen n (outLen n)) (rompelBaseOutLen n (outLen n))
        (rompelBaseEvalWord g outLen n) (rompelBaseInputEquiv n (outLen n) z) =
      rompelBaseOutputEquiv n (outLen n)
        (rompelBaseHashFin (wordToFinMap n (outLen n) g) z) := by
  rw [wordToFinMap, ofFn_rompelBaseInputEquiv, rompelBaseEvalWord_packWord, rompelBaseOutputEquiv]
  rfl

/-- Plain polynomial-time certificate for `rompelBaseEvalWord`. -/
@[fun_prop]
theorem computableInPolyTime_rompelBaseEvalWord {g : List Bool → List Bool} {outLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => rompelBaseEvalWord g outLen p.1 p.2)
      (encProd encUnary encBits) encBits := by
  realize_ppt [rompelBaseEvalWord, rompelSeedWidth]

/-! ### Accessible preimage sets $L_{0, c}$ and the OWF inverter reduction (Claim 4.6) -/

/-- Light sibling images
$\widetilde{L}_c(y_0, r) = \{y_0\} \cup \{y \mid 4 (n + 1)^c |g^{-1}(y)| \le 2^{n - \min(r, n)}\}$
with polynomial threshold exponent `c` (`[HHRVW2020]`, Section 4.2, Theorem 4.5, p. 21; setting
`c = 0` recovers the constant threshold $2^{n - \min(r, n)} / 4$). -/
@[expose] def rompelLightImages {n m : ℕ} (c : ℕ) (gFin : BitString n → BitString m)
    (y₀ : BitString m) (r : ℕ) : Finset (BitString m) :=
  insert y₀ (univ.filter fun y => 4 * (n + 1) ^ c * #(fiberSet gFin y) ≤ 2 ^ (n - min r n))

theorem self_mem_rompelLightImages {n m : ℕ} (c : ℕ) (gFin : BitString n → BitString m)
    (y₀ : BitString m) (r : ℕ) : y₀ ∈ rompelLightImages c gFin y₀ r :=
  mem_insert_self y₀ _

/-- Accessible preimage set
$L_{0, c}(z) = \{z' \in F_0^{-1}(F_0(z)) \mid g(x') \in \widetilde{L}_c(g(x), r)\}$ on
`RompelBaseInput n m` (`[HHRVW2020]`, Section 4.2, Theorem 4.5, p. 21). -/
@[expose] def rompelAccessibleInputSet {n m : ℕ} (c : ℕ) (gFin : BitString n → BitString m)
    (z : RompelBaseInput n m) : Finset (RompelBaseInput n m) :=
  (fiberSet (rompelBaseHashFin gFin) (rompelBaseHashFin gFin z)).filter fun z' =>
    gFin z'.preimage ∈ rompelLightImages c gFin (gFin z.preimage) z.truncIndex

theorem self_mem_rompelAccessibleInputSet {n m : ℕ} (c : ℕ) (gFin : BitString n → BitString m)
    (z : RompelBaseInput n m) : z ∈ rompelAccessibleInputSet c gFin z :=
  mem_filter.mpr ⟨self_mem_fiberSet _ z, self_mem_rompelLightImages c _ _ _⟩

theorem rompelAccessibleInputSet_subset_fiber {n m : ℕ} (c : ℕ) (gFin : BitString n → BitString m)
    (z : RompelBaseInput n m) :
    rompelAccessibleInputSet c gFin z ⊆
      fiberSet (rompelBaseHashFin gFin) (rompelBaseHashFin gFin z) :=
  filter_subset _ _

/-- Accessible preimage set $L_{0, c}$ transported to `BitString (rompelBaseInLen n (outLen n))`. -/
@[expose] def rompelAccessibleSet (c : ℕ) (g : List Bool → List Bool) (outLen : ℕ → ℕ) (n : ℕ)
    (b : BitString (rompelBaseInLen n (outLen n))) :
    Finset (BitString (rompelBaseInLen n (outLen n))) :=
  (rompelAccessibleInputSet c (wordToFinMap n (outLen n) g)
    ((rompelBaseInputEquiv n (outLen n)).symm b)).map
      (rompelBaseInputEquiv n (outLen n)).toEmbedding

theorem self_mem_rompelAccessibleSet (c : ℕ) (g : List Bool → List Bool) (outLen : ℕ → ℕ) (n : ℕ)
    (b : BitString (rompelBaseInLen n (outLen n))) :
    b ∈ rompelAccessibleSet c g outLen n b :=
  mem_map_equiv.mpr (self_mem_rompelAccessibleInputSet c _ _)

theorem rompelAccessibleSet_subset_fiber (c : ℕ) (g : List Bool → List Bool) (outLen : ℕ → ℕ)
    (n : ℕ) (b : BitString (rompelBaseInLen n (outLen n))) :
    rompelAccessibleSet c g outLen n b ⊆
      fiberSet (wordToFinMap (rompelBaseInLen n (outLen n)) (rompelBaseOutLen n (outLen n))
          (rompelBaseEvalWord g outLen n))
        (wordToFinMap (rompelBaseInLen n (outLen n)) (rompelBaseOutLen n (outLen n))
          (rompelBaseEvalWord g outLen n) b) := by
  intro b' hb'
  obtain ⟨z', hz', rfl⟩ := mem_map.mp hb'
  rw [mem_fiberSet]
  conv_rhs => rw [← (rompelBaseInputEquiv n (outLen n)).apply_symm_apply b]
  simp only [Equiv.coe_toEmbedding, wordToFinMap_rompelBaseEvalWord,
    (mem_fiberSet _ _ _).mp (rompelAccessibleInputSet_subset_fiber c _ _ hz')]

/-- Uniform strict-PPT inverter reduction (`[HHRVW2020]`, Section 4.2, Claim 4.6, pp. 21–22):
on challenge image `y`, sample uniform `x` and `rBits`, sample a prefix-colliding affine seed via
`wordAdjustAffineSeed`, run `A` on `x ++ seed ++ rBits`, and output the `n`-bit prefix. -/
@[expose] noncomputable def rompelBaseInverter (g : List Bool → List Bool) (outLen : ℕ → ℕ)
    (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) (y : List Bool) :
    ProbComp (List Bool) := do
  let x ← Cslib.BitString.sampleList n
  let rBits ← Cslib.BitString.sampleList (rompelTruncWidth n)
  let rawSeed ← Cslib.BitString.sampleList (rompelSeedWidth n (outLen n))
  let seed := wordAdjustAffineSeed n (outLen n)
    (Cslib.BitString.boundedBinaryValue n rBits) y (g x) rawSeed
  let raw ← A n (x ++ seed ++ rBits)
  return raw.take n

/-- Plain uniform strict-PPT certificate for `rompelBaseInverter`. -/
theorem isPPT_rompelBaseInverter {g : List Bool → List Bool} {outLen : ℕ → ℕ}
    {A : ℕ → List Bool → ProbComp (List Bool)}
    (hg : ComputableInPolyTime g encBits encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hA : IsPPT encBits A) :
    IsPPT encBits (rompelBaseInverter g outLen A) := by
  realize_ppt [rompelBaseInverter, rompelSeedWidth]

private def rompelTupleEquiv (n m : ℕ) :
    (BitString n × ((Fin n → BitString m) × BitString n) × BitString (rompelTruncWidth n)) ≃
      RompelBaseInput n m where
  toFun t := ⟨t.1, t.2.1.1, t.2.1.2, t.2.2⟩
  invFun z := (z.preimage, (z.hashRows, z.hashShift), z.truncBits)
  left_inv t := by rcases t with ⟨x, ⟨rows, shift⟩, rBits⟩; rfl
  right_inv z := by cases z; rfl

private theorem uniformList_seed_eq_map (k n : ℕ) :
    Cslib.BitString.uniformList (k * n + k) =
      (PMF.uniformOfFintype ((Fin k → BitString n) × BitString k)).map packAffineSeed := by
  rw [Cslib.BitString.uniformList, ← PMF.uniformOfFintype_map_equiv (affineSeedEquiv k n).symm,
    PMF.map_comp]
  exact congrArg (PMF.uniformOfFintype _).map (funext ofFn_affineSeedEquiv_symm)

private theorem uniformList_rompelBaseInLen_eq (n m : ℕ) :
    Cslib.BitString.uniformList (rompelBaseInLen n m) =
      (PMF.uniformOfFintype (BitString n)).bind fun x =>
        (PMF.uniformOfFintype (BitString (rompelTruncWidth n))).bind fun rBits =>
          (PMF.uniformOfFintype ((Fin n → BitString m) × BitString n)).map fun s =>
            (RompelBaseInput.mk x s.1 s.2 rBits).packWord := by
  rw [Cslib.BitString.uniformList]
  relabel_uniform ((Equiv.prodCongr (Equiv.refl (BitString n)) (Equiv.prodComm _ _)).trans
    ((rompelTupleEquiv n m).trans (rompelBaseInputEquiv n m))) with t
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, ofFn_rompelBaseInputEquiv]
  rfl

private abbrev rompelEscPred (c : ℕ) (g : List Bool → List Bool) (outLen : ℕ → ℕ) (n : ℕ)
    (z : RompelBaseInput n (outLen n)) (raw : List Bool) : Prop :=
  raw.length = rompelBaseInLen n (outLen n) ∧
    rompelBaseEvalWord g outLen n raw = rompelBaseEvalWord g outLen n z.packWord ∧
    Cslib.BitString.ofList (rompelBaseInLen n (outLen n)) raw ∉
      rompelAccessibleSet c g outLen n (rompelBaseInputEquiv n (outLen n) z)

open Classical in
private theorem rompelBase_escape_succProbability_eq (c : ℕ) (g : List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    (Game.succProbability (ProbComp.eval
      (accessibleEscapeGame (rompelBaseEvalWord g outLen)
        (fun k => rompelBaseInLen k (outLen k)) (rompelAccessibleSet c g outLen) A n)) : ℝ) =
    ∑ x : BitString n, ((PMF.uniformOfFintype (BitString n)) x).toReal *
      ∑ rBits : BitString (rompelTruncWidth n),
        ((PMF.uniformOfFintype (BitString (rompelTruncWidth n))) rBits).toReal *
        ∑ s : (Fin n → BitString (outLen n)) × BitString n,
          ((PMF.uniformOfFintype ((Fin n → BitString (outLen n)) × BitString n)) s).toReal *
            ((ProbComp.eval (A n (RompelBaseInput.mk x s.1 s.2 rBits).packWord) >>= fun raw =>
              PMF.pure (decide (rompelEscPred c g outLen n ⟨x, s.1, s.2, rBits⟩ raw)))
                true).toReal := by
  simp only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, accessibleEscapeGame,
    Cslib.BitString.eval_sampleList, pmf_norm]
  rw [uniformList_rompelBaseInLen_eq n (outLen n)]
  simp only [pmf_norm, PMF.bind_apply_toReal]
  rfl

private theorem g_ofFn_eq_ofFn_wordToFinMap {g : List Bool → List Bool} {n m : ℕ}
    (hlen : ∀ w : List Bool, w.length = n → (g w).length = m) (x : BitString n) :
    g (List.ofFn x) = List.ofFn (wordToFinMap n m g x) :=
  (Cslib.BitString.ofFn_ofList (hlen (List.ofFn x) List.length_ofFn)).symm

private theorem two_pow_eq_sub_mul {n r : ℕ} (hr : r ≤ n) :
    (2 : ℝ) ^ n = (2 : ℝ) ^ (n - r) * (2 : ℝ) ^ r := by
  rw [← pow_add, Nat.sub_add_cancel hr]

private theorem rompelBase_inversion_succProbability_eq (c : ℕ) (g : List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ)
    (hlen : ∀ w : List Bool, w.length = n → (g w).length = outLen n) :
    let gFin := wordToFinMap n (outLen n) g
    (4 * (n + 1 : ℝ) ^ c) * (Game.succProbability (ProbComp.eval
      (inversionGame g (rompelBaseInverter g outLen A) n)) : ℝ) =
    ∑ x : BitString n, ((PMF.uniformOfFintype (BitString n)) x).toReal *
      ∑ rBits : BitString (rompelTruncWidth n),
        ((PMF.uniformOfFintype (BitString (rompelTruncWidth n))) rBits).toReal *
        ∑ y : BitString (outLen n),
          (4 * (n + 1 : ℝ) ^ c) * (((PMF.uniformOfFintype (BitString n)).map gFin) y).toReal *
          ∑ s : (Fin n → BitString (outLen n)) × BitString n,
            (((PMF.uniformOfFintype ((Fin n → BitString (outLen n)) × BitString n)).map
              (adjustAffineSeed (Cslib.BitString.boundedBinaryValue n (List.ofFn rBits))
                (y + gFin x))) s).toReal *
            ((ProbComp.eval (A n (RompelBaseInput.mk x s.1 s.2 rBits).packWord) >>= fun raw =>
              PMF.pure (g (raw.take n) == List.ofFn y)) true).toReal := by
  intro gFin
  have heval :
      ProbComp.eval (inversionGame g (rompelBaseInverter g outLen A) n) =
      ((PMF.uniformOfFintype (BitString n)).map gFin).bind fun y =>
        (PMF.uniformOfFintype (BitString n)).bind fun x =>
          (PMF.uniformOfFintype (BitString (rompelTruncWidth n))).bind fun rBits =>
            ((PMF.uniformOfFintype ((Fin n → BitString (outLen n)) × BitString n)).map
              (adjustAffineSeed (Cslib.BitString.boundedBinaryValue n (List.ofFn rBits))
                (y + gFin x))).bind fun s =>
              ProbComp.eval (A n (RompelBaseInput.mk x s.1 s.2 rBits).packWord) >>=
                fun raw => PMF.pure (g (raw.take n) == List.ofFn y) := by
    simp only [inversionGame, inversionExperiment, rompelBaseInverter,
      Cslib.BitString.eval_sampleList, pmf_norm, rompelSeedWidth]
    rw [uniformList_seed_eq_map n (outLen n)]
    simp only [Cslib.BitString.uniformList, pmf_norm, g_ofFn_eq_ofFn_wordToFinMap hlen,
      wordAdjustAffineSeed_eq_packAffineSeed, Cslib.BitString.ofList_ofFn,
      unpackAffineSeed_packAffineSeed, RompelBaseInput.packWord, Prod.mk.eta]
    rfl
  sum_ring [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal, heval, PMF.bind_apply_toReal]

open Classical in
private theorem rompelBase_escape_seed_toReal_le (c : ℕ) (g : List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ)
    (hlen : ∀ w : List Bool, w.length = n → (g w).length = outLen n)
    (x : BitString n) (rBits : BitString (rompelTruncWidth n))
    (s : (Fin n → BitString (outLen n)) × BitString n) :
    let gFin := wordToFinMap n (outLen n) g
    let r := Cslib.BitString.boundedBinaryValue n (List.ofFn rBits)
    ((ProbComp.eval (A n (RompelBaseInput.mk x s.1 s.2 rBits).packWord) >>= fun raw =>
        PMF.pure (decide (rompelEscPred c g outLen n ⟨x, s.1, s.2, rBits⟩ raw))) true).toReal ≤
      ∑ y ∈ (rompelLightImages c gFin (gFin x) r)ᶜ,
        if prefixProj n r (Cslib.BitString.LinearHash.affineHash s y) =
            prefixProj n r (Cslib.BitString.LinearHash.affineHash s (gFin x)) then
          ((ProbComp.eval (A n (RompelBaseInput.mk x s.1 s.2 rBits).packWord) >>= fun raw =>
            PMF.pure (g (raw.take n) == List.ofFn y)) true).toReal
        else 0 := by
  intro gFin r
  let m := outLen n
  let pA := ProbComp.eval (A n (RompelBaseInput.mk x s.1 s.2 rBits).packWord)
  let hitPref (y : BitString m) : Prop :=
    prefixProj n r (Cslib.BitString.LinearHash.affineHash s y) =
      prefixProj n r (Cslib.BitString.LinearHash.affineHash s (gFin x))
  have hkey (raw : List Bool) (hesc : rompelEscPred c g outLen n ⟨x, s.1, s.2, rBits⟩ raw) :
      let y := gFin (RompelBaseInput.unpackWord n m raw).preimage
      y ∈ (rompelLightImages c gFin (gFin x) r)ᶜ ∧ hitPref y ∧ g (raw.take n) = List.ofFn y := by
    rcases hesc with ⟨hlen_raw, heval_raw, hnot_acc⟩
    let z : RompelBaseInput n m := ⟨x, s.1, s.2, rBits⟩
    let z' := RompelBaseInput.unpackWord n m raw
    have hpack' : z'.packWord = raw := RompelBaseInput.packWord_unpackWord hlen_raw
    have hhash : rompelBaseHashFin gFin z' = rompelBaseHashFin gFin z := by
      simpa only [m, z, gFin, rompelBaseEvalWord_packWord, RompelBaseOutput.unpackWord_packWord]
        using congrArg (RompelBaseOutput.unpackWord n (outLen n))
          ((congrArg (rompelBaseEvalWord g outLen n) hpack').trans heval_raw)
    refine ⟨mem_compl.mpr fun hlight => hnot_acc ?_,
      ((rompelBaseHashFin_eq_iff gFin z' z).mp hhash).2.2.2, ?_⟩
    · rw [rompelAccessibleSet, mem_map_equiv]
      refine mem_filter.mpr ⟨(mem_fiberSet _ _ _).mpr ?_, ?_⟩
      · simpa only [rompelBaseInputEquiv, Equiv.coe_fn_symm_mk,
          Cslib.BitString.ofFn_ofList hlen_raw, Equiv.symm_apply_apply, m] using hhash
      · simpa only [rompelBaseInputEquiv, Equiv.coe_fn_symm_mk,
          Cslib.BitString.ofFn_ofList hlen_raw, Equiv.symm_apply_apply, gFin, m, z,
          RompelBaseInput.truncIndex, r] using hlight
    · nth_rw 1 [← hpack']
      rw [RompelBaseInput.packWord, List.append_assoc,
        List.take_left' (List.length_ofFn (f := z'.preimage)), g_ofFn_eq_ofFn_wordToFinMap hlen]
  rw [← sum_filter]
  suffices (pA.bind fun raw =>
      PMF.pure (decide (rompelEscPred c g outLen n ⟨x, s.1, s.2, rBits⟩ raw))) true ≤
      ∑ y ∈ (rompelLightImages c gFin (gFin x) r)ᶜ.filter hitPref,
        (pA.bind fun raw => PMF.pure (g (raw.take n) == List.ofFn y)) true by
    ennreal_to_real using this
  simp only [PMF.bind_apply, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable,
    ← mul_sum]
  refine tsum_le_tsum fun raw => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hesc : rompelEscPred c g outLen n ⟨x, s.1, s.2, rBits⟩ raw
  · obtain ⟨hy_mem, hpref, hg_eq⟩ := hkey raw hesc
    simpa [hesc, hg_eq] using single_le_sum
      (f := fun y => (PMF.pure (g (raw.take n) == List.ofFn y)) true)
      (fun _ _ => zero_le) (mem_filter.mpr ⟨hy_mem, hpref⟩)
  · simp [hesc]

private theorem one_le_rompelBase_heavy_image_mass {n m r : ℕ} (c : ℕ) (hr_le : r ≤ n)
    (gFin : BitString n → BitString m) {y₀ y : BitString m}
    (hy_not : y ∉ rompelLightImages c gFin y₀ r) :
    (1 : ℝ) ≤
      (4 * (n + 1 : ℝ) ^ c) *
        (((PMF.uniformOfFintype (BitString n)).map gFin) y).toReal * (2 : ℝ) ^ r := by
  have hy_heavy : (2 : ℝ) ^ (n - r) ≤ 4 * (n + 1 : ℝ) ^ c * (#(fiberSet gFin y) : ℝ) :=
    mod_cast (Nat.lt_of_not_le fun hle =>
      hy_not (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ y, by rwa [Nat.min_eq_left hr_le]⟩))).le
  have hcard_sub : Nat.card {a : BitString n // gFin a = y} = #(fiberSet gFin y) :=
    Nat.card_eq_fintype_card.trans (card_fiberSet_eq_fintypeCard gFin y).symm
  rw [PMF.uniformOfFintype_map_apply, hcard_sub, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Cslib.BitString.card, Nat.cast_pow, Nat.cast_ofNat,
    two_pow_eq_sub_mul hr_le, mul_div_assoc', div_mul_eq_mul_div, one_le_div (by positivity)]
  exact mul_le_mul_of_nonneg_right hy_heavy (by positivity)

/-- **`[HHRVW2020]`, Section 4.2, Claim 4.6 (pp. 21–22)**: for any fixed-output-length function `g`
(`(g w).length = outLen n` on `n`-bit inputs), any polynomial light-image threshold exponent `c`,
and any adversary `A`, escaping `rompelAccessibleSet c` with a fixed-width colliding preimage occurs
with probability at most `4 * (n + 1) ^ c` times the inversion success of
`rompelBaseInverter g outLen A`. -/
theorem rompelBase_escape_le_mul_inversion (c : ℕ) (g : List Bool → List Bool) (outLen : ℕ → ℕ)
    (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ)
    (hlen : ∀ w : List Bool, w.length = n → (g w).length = outLen n) :
    (Game.succProbability (ProbComp.eval
      (accessibleEscapeGame (rompelBaseEvalWord g outLen)
        (fun k => rompelBaseInLen k (outLen k)) (rompelAccessibleSet c g outLen) A n)) : ℝ) ≤
      (4 * (n + 1 : ℝ) ^ c) * (Game.succProbability (ProbComp.eval
        (inversionGame g (rompelBaseInverter g outLen A) n)) : ℝ) := by
  classical
  let m := outLen n
  let gFin : BitString n → BitString m := wordToFinMap n m g
  rw [rompelBase_escape_succProbability_eq c g outLen A n,
    rompelBase_inversion_succProbability_eq c g outLen A n hlen]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun rBits _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  let r := Cslib.BitString.boundedBinaryValue n (List.ofFn rBits)
  let S := (Fin n → BitString m) × BitString n
  let u := PMF.uniformOfFintype S
  let invProb (s : S) (y : BitString m) : ℝ :=
    ((ProbComp.eval (A n (RompelBaseInput.mk x s.1 s.2 rBits).packWord) >>= fun raw =>
      PMF.pure (g (raw.take n) == List.ofFn y)) true).toReal
  have hr_le : r ≤ n := Cslib.BitString.boundedBinaryValue_le n _
  calc
    _ ≤ ∑ s : S, (u s).toReal * ∑ y ∈ (rompelLightImages c gFin (gFin x) r)ᶜ,
          if prefixProj n r (Cslib.BitString.LinearHash.affineHash s y) =
              prefixProj n r (Cslib.BitString.LinearHash.affineHash s (gFin x))
            then invProb s y else 0 :=
      sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (rompelBase_escape_seed_toReal_le c g outLen A n hlen x rBits s) ENNReal.toReal_nonneg
    _ ≤ _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine le_trans (sum_le_sum fun y hy => ?_)
        (sum_le_univ_sum_of_nonneg fun _ => by positivity)
      have hy_not : y ∉ rompelLightImages c gFin (gFin x) r := mem_compl.mp hy
      have hmass := one_le_rompelBase_heavy_image_mass c hr_le gFin hy_not
      refine sum_le_sum fun s _ => ?_
      split_ifs with hpref
      · have hadj := toReal_map_adjustAffineSeed_eq r
          (fun (h : y = gFin x) => hy_not (h ▸ self_mem_rompelLightImages c _ _ _)) hpref
        rw [Nat.min_eq_left hr_le] at hadj
        have hmul := mul_le_mul_of_nonneg_right hmass
          (by positivity : 0 ≤ (u s).toReal * invProb s y)
        rw [one_mul] at hmul
        refine hmul.trans_eq ?_
        dsimp only [r, S, m, u, invProb] at hadj ⊢
        rw [hadj]
        ring
      · rw [mul_zero]
        positivity

/-! ### Sibling isolation via 3-wise independence (Claim 4.8) and the entropy gap (Claim 4.7) -/

private theorem card_prefixProj_eq_of_restrict (n m r : ℕ) (hr : r ≤ n)
    (T : Finset (BitString m)) (hT : #T ≤ 3) (y₁ : BitString m) (hy₁ : y₁ ∈ T)
    (P : (Fin n → BitString m) × BitString n → Prop) [DecidablePred P]
    (hP : ∀ s, P s ↔ ∀ u ∈ T,
      prefixProj n r (Cslib.BitString.LinearHash.affineHash s u) =
        prefixProj n r (Cslib.BitString.LinearHash.affineHash s y₁)) :
    (#(univ.filter P) : ℝ) =
      (Fintype.card ((Fin n → BitString m) × BitString n) : ℝ) / ((2 : ℝ) ^ r) ^ (#T - 1) := by
  let S := (Fin n → BitString m) × BitString n
  let H (s : S) (y : BitString m) := prefixProj n r (Cslib.BitString.LinearHash.affineHash s y)
  have hexp := (isThreeWiseIndependentHash_prefixProj_affineHash n m r).expect_restrict (𝕜 := ℝ)
    hT (fun y : T → BitString (min r n) => if ∀ u, y u = y ⟨y₁, hy₁⟩ then 1 else 0)
  have hfilter : (univ.filter fun y : T → BitString (min r n) => ∀ u, y u = y ⟨y₁, hy₁⟩) =
      univ.image fun w _ => w := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hy => ⟨y ⟨y₁, hy₁⟩, funext fun u => (hy u).symm⟩,
      fun ⟨w, hw⟩ u => (congrFun hw u).symm.trans (congrFun hw ⟨y₁, hy₁⟩)⟩
  have hinj : Function.Injective fun w : BitString (min r n) => fun _ : T => w :=
    fun _ _ h => congrFun h ⟨y₁, hy₁⟩
  simp only [Fintype.expect_eq_sum_div_card, sum_boole, hfilter, card_image_of_injective _ hinj,
    card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin,
    Nat.min_eq_left hr, Nat.cast_pow, Nat.cast_ofNat] at hexp
  have hcard_T : 1 ≤ #T := card_pos.mpr ⟨y₁, hy₁⟩
  rw [← Nat.sub_add_cancel hcard_T, pow_add, pow_one] at hexp
  have hS : (Fintype.card S : ℝ) ≠ 0 := mod_cast Fintype.card_ne_zero
  rw [div_eq_iff hS] at hexp
  have hexp' : (#(univ.filter P) : ℝ) =
      (2 : ℝ) ^ r / (((2 : ℝ) ^ r) ^ (#T - 1) * (2 : ℝ) ^ r) * (Fintype.card S : ℝ) := by
    rw [← hexp]
    congr 2
    ext s
    simp only [mem_filter, mem_univ, true_and, hP s]
    exact ⟨fun h ⟨u, hu⟩ => h u hu, fun h u hu => h ⟨u, hu⟩⟩
  rw [hexp']
  dsimp only [S]
  field_simp

private theorem card_prefixProj_pair_eq (n m r : ℕ) (hr : r ≤ n)
    {y₁ y₂ : BitString m} (h₁₂ : y₁ ≠ y₂) :
    (#(univ.filter fun s : (Fin n → BitString m) × BitString n =>
        prefixProj n r (Cslib.BitString.LinearHash.affineHash s y₂) =
          prefixProj n r (Cslib.BitString.LinearHash.affineHash s y₁)) : ℝ) =
      (Fintype.card ((Fin n → BitString m) × BitString n) : ℝ) / (2 : ℝ) ^ r := by
  have hcard : #({y₁, y₂} : Finset (BitString m)) = 2 := card_pair h₁₂
  simpa [hcard] using card_prefixProj_eq_of_restrict n m r hr {y₁, y₂} (by omega) y₁ (by simp) _
    (fun s => by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and])

private theorem card_prefixProj_triple_eq (n m r : ℕ) (hr : r ≤ n)
    {y₁ y₂ y₃ : BitString m} (h₁₂ : y₁ ≠ y₂) (h₁₃ : y₁ ≠ y₃) (h₂₃ : y₂ ≠ y₃) :
    (#(univ.filter fun s : (Fin n → BitString m) × BitString n =>
        prefixProj n r (Cslib.BitString.LinearHash.affineHash s y₂) =
          prefixProj n r (Cslib.BitString.LinearHash.affineHash s y₁) ∧
          prefixProj n r (Cslib.BitString.LinearHash.affineHash s y₃) =
            prefixProj n r (Cslib.BitString.LinearHash.affineHash s y₁)) : ℝ) =
      (Fintype.card ((Fin n → BitString m) × BitString n) : ℝ) / ((2 : ℝ) ^ r) ^ 2 := by
  have hcard : #({y₁, y₂, y₃} : Finset (BitString m)) = 3 := by
    rw [card_insert_of_notMem (by simp [h₁₂, h₁₃]), card_pair h₂₃]
  simpa [hcard] using card_prefixProj_eq_of_restrict n m r hr {y₁, y₂, y₃} (by omega) y₁ (by simp)
    _ (fun s => by simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, true_and])

private theorem card_subset_rompelBaseHashFin_fiber_eq {n m : ℕ}
    (gFin : BitString n → BitString m) (x : BitString n)
    (s : (Fin n → BitString m) × BitString n) (rBits : BitString (rompelTruncWidth n))
    (A : Finset (RompelBaseInput n m))
    (hA : A ⊆ fiberSet (rompelBaseHashFin gFin)
      (rompelBaseHashFin gFin ⟨x, s.1, s.2, rBits⟩)) :
    #A = #(univ.filter fun x' : BitString n =>
      RompelBaseInput.mk x' s.1 s.2 rBits ∈ A) := by
  have hmk {z' : RompelBaseInput n m} (hz' : z' ∈ A) :
      RompelBaseInput.mk z'.preimage s.1 s.2 rBits = z' := by
    obtain ⟨h1, h2, h3, _⟩ := (rompelBaseHashFin_eq_iff gFin z' ⟨x, s.1, s.2, rBits⟩).mp
      ((mem_fiberSet _ _ _).mp (hA hz'))
    cases z'; simp only at h1 h2 h3; subst h1 h2 h3; rfl
  exact card_bij (fun z' _ => z'.preimage)
    (fun z' hz' => mem_filter.mpr ⟨mem_univ _, (hmk hz').symm ▸ hz'⟩)
    (fun z₁ hz₁ z₂ hz₂ hpre => by rw [← hmk hz₁, ← hmk hz₂, hpre])
    (fun x' hx' => ⟨⟨x', s.1, s.2, rBits⟩, (mem_filter.mp hx').2, rfl⟩)

private theorem rompelBase_sum_otherColl_le {n m r : ℕ} (hr : r ≤ n)
    (gFin : BitString n → BitString m) {x xStar : BitString n} (hne : gFin x ≠ gFin xStar) :
    (∑ s ∈ univ.filter (fun s : (Fin n → BitString m) × BitString n =>
        prefixProj n r (Cslib.BitString.LinearHash.affineHash s (gFin xStar)) =
          prefixProj n r (Cslib.BitString.LinearHash.affineHash s (gFin x))),
      (#((univ.filter fun x' : BitString n => gFin x' ≠ gFin x ∧ gFin x' ≠ gFin xStar).filter
        fun x' => prefixProj n r (Cslib.BitString.LinearHash.affineHash s (gFin x')) =
          prefixProj n r (Cslib.BitString.LinearHash.affineHash s (gFin x))) : ℝ)) ≤
      (2 : ℝ) ^ (n - r) *
        (#(univ.filter fun s : (Fin n → BitString m) × BitString n =>
          prefixProj n r (Cslib.BitString.LinearHash.affineHash s (gFin xStar)) =
            prefixProj n r (Cslib.BitString.LinearHash.affineHash s (gFin x))) : ℝ) := by
  let S := (Fin n → BitString m) × BitString n
  let H (s : S) (y : BitString m) := prefixProj n r (Cslib.BitString.LinearHash.affineHash s y)
  let otherDom : Finset (BitString n) :=
    univ.filter fun x' => gFin x' ≠ gFin x ∧ gFin x' ≠ gFin xStar
  have hexchange : (∑ s ∈ univ.filter (fun s : S => H s (gFin xStar) = H s (gFin x)),
        #(otherDom.filter fun x' => H s (gFin x') = H s (gFin x))) =
      ∑ x' ∈ otherDom, #(univ.filter fun s : S =>
        H s (gFin xStar) = H s (gFin x) ∧ H s (gFin x') = H s (gFin x)) := by
    simp only [card_eq_sum_ones, sum_filter]
    have hpull (P : Prop) [Decidable P] (f : BitString n → ℕ) :
        (if P then ∑ x' ∈ otherDom, f x' else 0) = ∑ x' ∈ otherDom, if P then f x' else 0 := by
      split_ifs <;> simp
    simp only [hpull]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp_all
  rw [← Nat.cast_sum, hexchange, Nat.cast_sum,
    sum_congr rfl fun x' hx' =>
      let ⟨h₁₃, h₂₃⟩ := (mem_filter.mp hx').2
      card_prefixProj_triple_eq n m r hr hne h₁₃.symm h₂₃.symm, sum_const, nsmul_eq_mul]
  have hdom : (#otherDom : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa [Cslib.BitString.card] using (Nat.cast_le (α := ℝ)).mpr (card_le_univ otherDom)
  refine (mul_le_mul_of_nonneg_right hdom (by positivity)).trans_eq ?_
  rw [two_pow_eq_sub_mul hr, card_prefixProj_pair_eq n m r hr hne]
  field_simp

/-- **`[HHRVW2020]`, Section 4.2, Claim 4.8 (p. 23)**: for distinct images `gFin x ≠ gFin xStar`
with `#(fiberSet gFin (gFin x)) ≤ #(fiberSet gFin (gFin xStar)) ≤ 2 ^ (n - r)` (`r ≤ n`),
uniformly sampling an affine seed `s` and then a uniform preimage from the `F₀`-fiber of
`(x, s, rBits)` (at truncation index `r`) yields `(xStar, s, rBits)` with probability at least
`((2 : ℝ) ^ n)⁻¹ / 8`. -/
theorem le_rompelBase_heavy_sibling_prob {n m : ℕ} {gFin : BitString n → BitString m}
    {x xStar : BitString n} {rBits : BitString (rompelTruncWidth n)}
    (hne : gFin x ≠ gFin xStar)
    (hfib_le : #(fiberSet gFin (gFin x)) ≤ #(fiberSet gFin (gFin xStar)))
    (hstar_le : #(fiberSet gFin (gFin xStar)) ≤
      2 ^ (n - Cslib.BitString.boundedBinaryValue n (List.ofFn rBits))) :
    (((2 : ℝ) ^ n)⁻¹ / 8) ≤
      ∑ s : (Fin n → BitString m) × BitString n,
        ((PMF.uniformOfFintype ((Fin n → BitString m) × BitString n)) s).toReal *
          ((if RompelBaseInput.mk xStar s.1 s.2 rBits ∈
              fiberSet (rompelBaseHashFin gFin)
                (rompelBaseHashFin gFin ⟨x, s.1, s.2, rBits⟩) then (1 : ℝ) else 0) /
            #(fiberSet (rompelBaseHashFin gFin)
              (rompelBaseHashFin gFin ⟨x, s.1, s.2, rBits⟩))) := by
  let r := Cslib.BitString.boundedBinaryValue n (List.ofFn rBits)
  have hr : r ≤ n := Cslib.BitString.boundedBinaryValue_le n _
  let S := (Fin n → BitString m) × BitString n
  let H (s : S) (y : BitString m) := prefixProj n r (Cslib.BitString.LinearHash.affineHash s y)
  let collInputs (s : S) : Finset (BitString n) :=
    univ.filter fun x' => H s (gFin x') = H s (gFin x)
  have hmem_input (s : S) (x' : BitString n) :
      RompelBaseInput.mk x' s.1 s.2 rBits ∈
        fiberSet (rompelBaseHashFin gFin) (rompelBaseHashFin gFin ⟨x, s.1, s.2, rBits⟩) ↔
      H s (gFin x') = H s (gFin x) := by
    simp only [mem_fiberSet, rompelBaseHashFin_eq_iff, RompelBaseInput.truncIndex, true_and]
    rfl
  let E : Finset S := univ.filter fun s => H s (gFin xStar) = H s (gFin x)
  let otherColl (s : S) : Finset (BitString n) :=
    (univ.filter fun x' => gFin x' ≠ gFin x ∧ gFin x' ≠ gFin xStar).filter fun x' =>
      H s (gFin x') = H s (gFin x)
  let Egood : Finset S := E.filter fun s => #(otherColl s) ≤ 2 * 2 ^ (n - r)
  let Ebad : Finset S := E.filter fun s => ¬ (#(otherColl s) ≤ 2 * 2 ^ (n - r))
  -- Markov's inequality on `E`: at least half of `s ∈ E` have `#(otherColl s) ≤ 2 * 2 ^ (n - r)`.
  have hEgood_ge : (#E : ℝ) / 2 ≤ (#Egood : ℝ) := by
    have hpart : (#Egood : ℝ) + (#Ebad : ℝ) = (#E : ℝ) :=
      mod_cast card_filter_add_card_filter_not (s := E)
        (p := fun s => #(otherColl s) ≤ 2 * 2 ^ (n - r))
    have hbad : 2 * (#Ebad : ℝ) * (2 : ℝ) ^ (n - r) ≤ ∑ s ∈ E, (#(otherColl s) : ℝ) := by
      rw [mul_comm 2, mul_assoc, ← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun s hs => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (show Ebad ⊆ E from filter_subset _ E)
          fun s _ _ => Nat.cast_nonneg (α := ℝ) (#(otherColl s)))
      exact_mod_cast (Nat.lt_of_not_le (mem_filter.mp hs).2).le
    have hEbad_le : 2 * (#Ebad : ℝ) ≤ (#E : ℝ) :=
      le_of_mul_le_mul_right ((hbad.trans (rompelBase_sum_otherColl_le hr gFin hne)).trans_eq
        (mul_comm _ _)) (by positivity)
    linarith
  have hcoll_le {s : S} (hs : s ∈ Egood) : #(collInputs s) ≤ 4 * 2 ^ (n - r) := by
    have hsub : collInputs s ⊆
        (fiberSet gFin (gFin x) ∪ fiberSet gFin (gFin xStar)) ∪ otherColl s := fun x' hx' => by
      simp only [collInputs, otherColl, mem_union, mem_fiberSet, mem_filter, mem_univ,
        true_and] at hx' ⊢
      tauto
    have h2 := (mem_filter.mp hs).2
    have hstar : #(fiberSet gFin (gFin xStar)) ≤ 2 ^ (n - r) := hstar_le
    linarith [card_le_card hsub,
      card_union_le (fiberSet gFin (gFin x) ∪ fiberSet gFin (gFin xStar)) (otherColl s),
      card_union_le (fiberSet gFin (gFin x)) (fiberSet gFin (gFin xStar))]
  have hS_pos : (0 : ℝ) < Fintype.card S := mod_cast Fintype.card_pos (α := S)
  calc
    (((2 : ℝ) ^ n)⁻¹ / 8)
      = (#E : ℝ) / 2 * ((Fintype.card S : ℝ)⁻¹ * (4 * (2 : ℝ) ^ (n - r))⁻¹) := by
        rw [card_prefixProj_pair_eq n m r hr hne, two_pow_eq_sub_mul hr]
        field_simp
        ring
    _ ≤ (#Egood : ℝ) * ((Fintype.card S : ℝ)⁻¹ * (4 * (2 : ℝ) ^ (n - r))⁻¹) := by gcongr
    _ = ∑ _s ∈ Egood, ((Fintype.card S : ℝ)⁻¹ * (4 * (2 : ℝ) ^ (n - r))⁻¹) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Egood, _ := sum_le_sum fun s hs => by
        have hmem_s := (hmem_input s xStar).mpr (mem_filter.mp (mem_filter.mp hs).1).2
        have hfib_card : #(fiberSet (rompelBaseHashFin gFin)
            (rompelBaseHashFin gFin ⟨x, s.1, s.2, rBits⟩)) = #(collInputs s) := by
          simpa only [collInputs, hmem_input s] using
            card_subset_rompelBaseHashFin_fiber_eq gFin x s rBits _ Subset.rfl
        simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          hmem_s, ↓reduceIte, hfib_card, one_div]
        have hpos : (0 : ℝ) < #(collInputs s) :=
          mod_cast card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos (mod_cast hcoll_le hs)) (by positivity)
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => by positivity

private noncomputable abbrev rompelSdiffWeight {n m : ℕ} (c : ℕ)
    (gFin : BitString n → BitString m) (x xStar : BitString n)
    (s : (Fin n → BitString m) × BitString n)
    (rBits : BitString (rompelTruncWidth n)) : ℝ :=
  (if RompelBaseInput.mk xStar s.1 s.2 rBits ∈
      fiberSet (rompelBaseHashFin gFin) (rompelBaseHashFin gFin ⟨x, s.1, s.2, rBits⟩) \
        rompelAccessibleInputSet c gFin ⟨x, s.1, s.2, rBits⟩ then (1 : ℝ) else 0) /
    #(fiberSet (rompelBaseHashFin gFin) (rompelBaseHashFin gFin ⟨x, s.1, s.2, rBits⟩))

private theorem two_pow_mul_log_le_succ_pow (c n : ℕ) :
    2 ^ (c * Nat.log 2 n) ≤ (n + 1) ^ c := by
  rw [Nat.mul_comm, pow_mul]
  refine Nat.pow_le_pow_left ?_ c
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · exact (Nat.pow_log_le_self 2 hn.ne').trans (Nat.le_succ n)

private theorem le_rompelBase_goodLightPair_term {n m : ℕ} (c : ℕ)
    (ht : c * Nat.log 2 n ≤ n) (gFin : BitString n → BitString m)
    {x xStar : BitString n} (hne : gFin x ≠ gFin xStar)
    (hfib_le : #(fiberSet gFin (gFin x)) ≤ #(fiberSet gFin (gFin xStar)))
    (hstar_lt : #(fiberSet gFin (gFin xStar)) < 2 ^ (n - c * Nat.log 2 n)) :
    (c * Nat.log 2 n + 1 : ℝ) *
        (((2 : ℝ) ^ n)⁻¹ / (8 * (2 ^ rompelTruncWidth n : ℝ))) ≤
      ∑ rBits : BitString (rompelTruncWidth n), ((2 ^ rompelTruncWidth n : ℝ)⁻¹) *
        ∑ s : (Fin n → BitString m) × BitString n,
          ((PMF.uniformOfFintype ((Fin n → BitString m) × BitString n)) s).toReal *
            rompelSdiffWeight c gFin x xStar s rBits := by
  let t := c * Nat.log 2 n
  let k := Nat.log 2 #(fiberSet gFin (gFin xStar))
  have hfib_pos : 1 ≤ #(fiberSet gFin (gFin xStar)) := card_fiberSet_pos gFin xStar
  have hk_lt : k < n - t :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hstar_lt
  have hpow_k_le : 2 ^ k ≤ #(fiberSet gFin (gFin xStar)) := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow_succ : #(fiberSet gFin (gFin xStar)) < 2 ^ (k + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  let rOf (j : ℕ) : ℕ := n - (k + 1 + j)
  let rBitsOf (j : ℕ) : BitString (rompelTruncWidth n) :=
    Cslib.BitString.ofList (rompelTruncWidth n)
      (Cslib.BitString.binaryWord (rompelTruncWidth n) (rOf j))
  let F (rBits : BitString (rompelTruncWidth n)) : ℝ :=
    (2 ^ rompelTruncWidth n : ℝ)⁻¹ *
      ∑ s : (Fin n → BitString m) × BitString n,
        ((PMF.uniformOfFintype ((Fin n → BitString m) × BitString n)) s).toReal *
          rompelSdiffWeight c gFin x xStar s rBits
  have hbv (j : ℕ) : Cslib.BitString.boundedBinaryValue n (List.ofFn (rBitsOf j)) = rOf j := by
    have hr_lt := lt_of_le_of_lt (Nat.sub_le n (k + 1 + j)) (lt_two_pow_rompelTruncWidth n)
    rw [Cslib.BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hr_lt),
      Cslib.BitString.boundedBinaryValue_eq, Cslib.BitString.binaryValue_binaryWord,
      Nat.min_eq_right (Nat.sub_le n (k + 1 + j))]
  have hinj : Set.InjOn rBitsOf ↑(range (t + 1)) := fun j₁ hj₁ j₂ hj₂ heq => by
    have hr_eq : rOf j₁ = rOf j₂ := by rw [← hbv j₁, ← hbv j₂, heq]
    simp only [mem_coe, mem_range, rOf] at hj₁ hj₂ hr_eq
    omega
  have hterm (j : ℕ) (hj : j ∈ range (t + 1)) :
      ((2 : ℝ) ^ n)⁻¹ / (8 * (2 ^ rompelTruncWidth n : ℝ)) ≤ F (rBitsOf j) := by
    have hj_lt := mem_range.mp hj
    have hsub_r : n - rOf j = k + 1 + j := by dsimp only [rOf]; omega
    have hstar_le : #(fiberSet gFin (gFin xStar)) ≤
        2 ^ (n - Cslib.BitString.boundedBinaryValue n (List.ofFn (rBitsOf j))) := by
      rw [hbv j, hsub_r]
      exact hlt_pow_succ.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hnot_light : gFin xStar ∉ rompelLightImages c gFin (gFin x) (rOf j) := by
      intro hmem
      rcases mem_insert.mp hmem with heq | hfilt
      · exact hne heq.symm
      · have hle4 := (mem_filter.mp hfilt).2
        rw [Nat.min_eq_left (Nat.sub_le _ _), hsub_r] at hle4
        have hlt : 2 ^ (k + 1 + j) < 4 * 2 ^ (c * Nat.log 2 n) * 2 ^ k := by
          dsimp only [t] at hj_lt
          exact (Nat.pow_lt_pow_right (by decide)
            (by omega : k + 1 + j < k + c * Nat.log 2 n + 2)).trans_eq (by ring)
        have hlow := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (two_pow_mul_log_le_succ_pow c n))
          hpow_k_le
        omega
    refine le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left
      ((le_rompelBase_heavy_sibling_prob hne hfib_le hstar_le).trans (sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)) (by positivity))
    simp only [rompelSdiffWeight, mem_sdiff, rompelAccessibleInputSet, mem_filter,
      RompelBaseInput.truncIndex, hbv j]
    exact div_le_div_of_nonneg_right
      (if_congr ⟨fun h => h.1, fun h => ⟨h, fun ⟨_, hl⟩ => hnot_light hl⟩⟩ rfl rfl).ge
      (by positivity)
  calc
    (c * Nat.log 2 n + 1 : ℝ) * (((2 : ℝ) ^ n)⁻¹ / (8 * (2 ^ rompelTruncWidth n : ℝ)))
      = ∑ _j ∈ range (t + 1), (((2 : ℝ) ^ n)⁻¹ / (8 * (2 ^ rompelTruncWidth n : ℝ))) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast [t]; ring
    _ ≤ ∑ j ∈ range (t + 1), F (rBitsOf j) := sum_le_sum hterm
    _ = ∑ rBits ∈ (range (t + 1)).image rBitsOf, F rBits := (sum_image hinj).symm
    _ ≤ ∑ rBits, F rBits := sum_le_univ_sum_of_nonneg fun _ => by positivity

private theorem rompelBase_escape_density_sum_eq {n m : ℕ} (c : ℕ)
    (gFin : BitString n → BitString m) :
    (∑ z : RompelBaseInput n m, ((PMF.uniformOfFintype (RompelBaseInput n m)) z).toReal *
      ((#(fiberSet (rompelBaseHashFin gFin) (rompelBaseHashFin gFin z) \
          rompelAccessibleInputSet c gFin z) : ℝ) /
        #(fiberSet (rompelBaseHashFin gFin) (rompelBaseHashFin gFin z)))) =
    ∑ p : BitString n × BitString n, ((2 ^ n : ℝ)⁻¹) *
      ∑ rBits : BitString (rompelTruncWidth n), ((2 ^ rompelTruncWidth n : ℝ)⁻¹) *
        ∑ s : (Fin n → BitString m) × BitString n,
          ((PMF.uniformOfFintype ((Fin n → BitString m) × BitString n)) s).toReal *
            rompelSdiffWeight c gFin p.1 p.2 s rBits := by
  let S := (Fin n → BitString m) × BitString n
  have hcard_Z : (Fintype.card (RompelBaseInput n m) : ℝ) =
      (2 ^ n : ℝ) * (2 ^ rompelTruncWidth n : ℝ) * (Fintype.card S : ℝ) := by
    rw [← Fintype.card_congr (rompelTupleEquiv n m), Fintype.card_prod, Fintype.card_prod]
    simp only [Cslib.BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
  conv_lhs => rw [← (rompelTupleEquiv n m).sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs => rw [Fintype.sum_prod_type, sum_comm]
  have step (rBits : BitString (rompelTruncWidth n)) (s : S) :
      ((PMF.uniformOfFintype (RompelBaseInput n m))
          (rompelTupleEquiv n m (x, s, rBits))).toReal *
        ((#(fiberSet (rompelBaseHashFin gFin)
            (rompelBaseHashFin gFin (rompelTupleEquiv n m (x, s, rBits))) \
            rompelAccessibleInputSet c gFin (rompelTupleEquiv n m (x, s, rBits))) : ℝ) /
          #(fiberSet (rompelBaseHashFin gFin)
            (rompelBaseHashFin gFin (rompelTupleEquiv n m (x, s, rBits))))) =
      ∑ xStar : BitString n,
        ((2 ^ n : ℝ)⁻¹) * ((2 ^ rompelTruncWidth n : ℝ)⁻¹) *
          ((PMF.uniformOfFintype S) s).toReal * rompelSdiffWeight c gFin x xStar s rBits := by
    simp only [rompelTupleEquiv, Equiv.coe_fn_mk, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hcard_Z, rompelSdiffWeight]
    rw [card_subset_rompelBaseHashFin_fiber_eq gFin x s rBits _ sdiff_subset,
      card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
    sum_ring
  sum_ring [step]

private theorem le_rompelBase_goodLightPairs_frac {n m : ℕ} (c : ℕ)
    (ht : c * Nat.log 2 n ≤ n) (gFin : BitString n → BitString m) :
    (1 - (4 * (2 : ℝ) ^ (c * Nat.log 2 n) - 3) *
        PMF.collisionProbability ((PMF.uniformOfFintype (BitString n)).map gFin)) / 2 ≤
      (#(univ.filter fun p : BitString n × BitString n => gFin p.1 ≠ gFin p.2 ∧
          #(fiberSet gFin (gFin p.1)) ≤ #(fiberSet gFin (gFin p.2)) ∧
          #(fiberSet gFin (gFin p.2)) < 2 ^ (n - c * Nat.log 2 n)) : ℝ) /
        ((2 ^ n : ℝ) * (2 ^ n : ℝ)) := by
  let t := c * Nat.log 2 n
  let lightDom : Finset (BitString n) :=
    univ.filter fun x => #(fiberSet gFin (gFin x)) < 2 ^ (n - t)
  let goodLightPairs : Finset (BitString n × BitString n) :=
    univ.filter fun p => gFin p.1 ≠ gFin p.2 ∧
      #(fiberSet gFin (gFin p.1)) ≤ #(fiberSet gFin (gFin p.2)) ∧
      #(fiberSet gFin (gFin p.2)) < 2 ^ (n - t)
  let eqPairs : Finset (BitString n × BitString n) := univ.filter fun p => gFin p.1 = gFin p.2
  have hcoll_eq : PMF.collisionProbability ((PMF.uniformOfFintype (BitString n)).map gFin) =
      (#eqPairs : ℝ) / ((2 ^ n : ℝ) * (2 ^ n : ℝ)) := by
    rw [PMF.collisionProbability_map]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Cslib.BitString.card,
      ENNReal.toReal_natCast]
    push_cast
    rw [← Fintype.sum_prod_type fun p : BitString n × BitString n =>
        if gFin p.1 = gFin p.2 then ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ else 0,
      ← sum_filter, sum_const, nsmul_eq_mul]
    dsimp only [eqPairs]
    ring
  have hcover_nat : 2 ^ n * 2 ^ n ≤ #eqPairs + 2 * #lightDomᶜ * 2 ^ n + 2 * #goodLightPairs := by
    have huniv : (univ : Finset (BitString n × BitString n)) ⊆
        eqPairs ∪ (lightDomᶜ ×ˢ univ ∪ univ ×ˢ lightDomᶜ) ∪
          (goodLightPairs ∪ goodLightPairs.image Prod.swap) := fun ⟨x₁, x₂⟩ _ => by
      simp only [eqPairs, lightDom, goodLightPairs, mem_union, mem_filter, mem_product,
        mem_compl, mem_univ, mem_image, Prod.exists, true_and, and_true, not_lt]
      by_cases heq : gFin x₁ = gFin x₂
      · exact Or.inl (Or.inl heq)
      · rcases lt_or_ge #(fiberSet gFin (gFin x₁)) (2 ^ (n - t)) with h₁ | h₁
        · rcases lt_or_ge #(fiberSet gFin (gFin x₂)) (2 ^ (n - t)) with h₂ | h₂
          · rcases le_total #(fiberSet gFin (gFin x₁)) #(fiberSet gFin (gFin x₂)) with hle | hge
            · exact Or.inr (Or.inl ⟨heq, hle, h₂⟩)
            · exact Or.inr (Or.inr ⟨x₂, x₁, ⟨Ne.symm heq, hge, h₁⟩, rfl⟩)
          · exact Or.inl (Or.inr (Or.inr h₂))
        · exact Or.inl (Or.inr (Or.inl h₁))
    have h1 := (card_le_card huniv).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    have h2 := card_union_le (lightDomᶜ ×ˢ (univ : Finset (BitString n))) (univ ×ˢ lightDomᶜ)
    simp only [card_univ, Fintype.card_prod, card_product, Cslib.BitString.card] at h1 h2
    linarith [card_image_le (s := goodLightPairs) (f := Prod.swap)]
  have hmain : (2 ^ n : ℝ) * (2 ^ n : ℝ) ≤
      (4 * (2 : ℝ) ^ t - 3) * (#eqPairs : ℝ) + 2 * (#goodLightPairs : ℝ) := by
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · have hzero : 2 ^ n * 2 ^ n ≤ #eqPairs + 2 * #goodLightPairs := by
        by_cases hdom : lightDomᶜ = ∅
        · simpa only [hdom, card_empty, mul_zero, zero_mul, add_zero] using hcover_nat
        · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hdom
          have hall (y : BitString n) : gFin y = gFin x :=
            (mem_fiberSet gFin _ y).mp
              ((eq_of_subset_of_card_le (subset_univ (fiberSet gFin (gFin x)))
                (by simpa only [lightDom, mem_compl, ht0, mem_filter, mem_univ, true_and, not_lt,
                  tsub_zero, card_univ, Cslib.BitString.card] using hx)) ▸ mem_univ y)
          have heq_univ : eqPairs = univ := eq_univ_iff_forall.mpr fun ⟨y₁, y₂⟩ =>
            mem_filter.mpr ⟨mem_univ _, (hall y₁).trans (hall y₂).symm⟩
          simp only [heq_univ, card_univ, Fintype.card_prod, Cslib.BitString.card,
            le_add_iff_nonneg_right, Nat.zero_le]
      have hzero_r : (2 ^ n : ℝ) * (2 ^ n : ℝ) ≤ (#eqPairs : ℝ) + 2 * (#goodLightPairs : ℝ) :=
        mod_cast hzero
      rw [ht0, pow_zero]
      linarith
    · have hcard_eq : #eqPairs = ∑ x : BitString n, #(fiberSet gFin (gFin x)) := by
        simp only [eqPairs, fiberSet, card_filter, Fintype.sum_prod_type]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [eq_comm]
      have hmarkov : #lightDomᶜ * 2 ^ (n - t) ≤ #eqPairs := by
        rw [← smul_eq_mul, ← sum_const, hcard_eq]
        exact (sum_le_sum fun x hx => by
            simpa only [lightDom, mem_compl, mem_filter, mem_univ, true_and, not_lt] using hx).trans
          (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      have hdom_mul : 2 * #lightDomᶜ * 2 ^ n ≤ 2 * 2 ^ t * #eqPairs :=
        (show 2 * #lightDomᶜ * 2 ^ n = 2 * 2 ^ t * (#lightDomᶜ * 2 ^ (n - t)) by
          rw [show 2 ^ n = 2 ^ (n - t) * 2 ^ t from by rw [← pow_add, Nat.sub_add_cancel ht]]
          ring).trans_le (Nat.mul_le_mul_left _ hmarkov)
      have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ t :=
        mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) ht_pos
      have h1_r : (2 ^ n : ℝ) * (2 ^ n : ℝ) ≤
          (#eqPairs : ℝ) + 2 * (2 : ℝ) ^ t * (#eqPairs : ℝ) + 2 * (#goodLightPairs : ℝ) :=
        mod_cast hcover_nat.trans (Nat.add_le_add_right (Nat.add_le_add_left hdom_mul _) _)
      nlinarith [Nat.cast_nonneg (α := ℝ) #eqPairs]
  rw [hcoll_eq, div_le_div_iff₀ (by norm_num) (by positivity),
    sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  dsimp only [t] at hmain
  linarith

/-- **`[HHRVW2020]`, Section 4.2, Claim 4.7 (pp. 21, 23–25)**: unconditional finite-`n` lower bound
on the entropy gap between `PMF.conditionalEntropy` of `rompelBaseHashFin gFin` and
`accessibleSetExpectation (rompelAccessibleInputSet c gFin)`. -/
theorem rompelBase_accessibleInput_le_conditionalEntropy_sub {n m : ℕ} (c : ℕ)
    (ht : c * Nat.log 2 n ≤ n) (gFin : BitString n → BitString m) :
    accessibleSetExpectation (rompelAccessibleInputSet c gFin) ≤
      PMF.conditionalEntropy
        ((PMF.uniformOfFintype (RompelBaseInput n m)).map fun z =>
          (rompelBaseHashFin gFin z, z)) -
        (c * Nat.log 2 n + 1 : ℝ) *
          (1 - (4 * (2 : ℝ) ^ (c * Nat.log 2 n) - 3) *
            PMF.collisionProbability ((PMF.uniformOfFintype (BitString n)).map gFin)) /
          (16 * (2 ^ rompelTruncWidth n : ℝ)) := by
  have hbase := le_conditionalEntropy_sub_accessibleSetExpectation
    (rompelBaseHashFin gFin) (rompelAccessibleInputSet c gFin)
    (self_mem_rompelAccessibleInputSet c gFin) (rompelAccessibleInputSet_subset_fiber c gFin)
  let good : Finset (BitString n × BitString n) :=
    univ.filter fun p => gFin p.1 ≠ gFin p.2 ∧
      #(fiberSet gFin (gFin p.1)) ≤ #(fiberSet gFin (gFin p.2)) ∧
      #(fiberSet gFin (gFin p.2)) < 2 ^ (n - c * Nat.log 2 n)
  have hprob :
      (c * Nat.log 2 n + 1 : ℝ) *
          (1 - (4 * (2 : ℝ) ^ (c * Nat.log 2 n) - 3) *
            PMF.collisionProbability ((PMF.uniformOfFintype (BitString n)).map gFin)) /
          (16 * (2 ^ rompelTruncWidth n : ℝ)) ≤
        ∑ z : RompelBaseInput n m, ((PMF.uniformOfFintype (RompelBaseInput n m)) z).toReal *
          ((#(fiberSet (rompelBaseHashFin gFin) (rompelBaseHashFin gFin z) \
              rompelAccessibleInputSet c gFin z) : ℝ) /
            #(fiberSet (rompelBaseHashFin gFin) (rompelBaseHashFin gFin z))) := by
    rw [rompelBase_escape_density_sum_eq c gFin]
    calc
      _ = ((1 - (4 * (2 : ℝ) ^ (c * Nat.log 2 n) - 3) *
            PMF.collisionProbability ((PMF.uniformOfFintype (BitString n)).map gFin)) / 2) *
            ((c * Nat.log 2 n + 1 : ℝ) / (8 * (2 ^ rompelTruncWidth n : ℝ))) := by ring
      _ ≤ ((#good : ℝ) / ((2 ^ n : ℝ) * (2 ^ n : ℝ))) *
            ((c * Nat.log 2 n + 1 : ℝ) / (8 * (2 ^ rompelTruncWidth n : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_rompelBase_goodLightPairs_frac c ht gFin) (by positivity)
      _ = ∑ _p ∈ good, ((2 ^ n : ℝ)⁻¹ * ((c * Nat.log 2 n + 1 : ℝ) *
            (((2 : ℝ) ^ n)⁻¹ / (8 * (2 ^ rompelTruncWidth n : ℝ))))) := by
          rw [sum_const, nsmul_eq_mul]; field_simp
      _ ≤ ∑ p ∈ good, _ := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (let ⟨hne, hfib, hstar⟩ := (mem_filter.mp hp).2
           le_rompelBase_goodLightPair_term c ht gFin hne hfib hstar) (by positivity)
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (by positivity)
          (sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
              (div_nonneg (by split_ifs <;> positivity) (by positivity))))
  linarith

/-- Bit-string transport of `rompelBase_accessibleInput_le_conditionalEntropy_sub` (`[HHRVW2020]`,
Section 4.2, Claim 4.7, pp. 21, 23–25): when `c * Nat.log 2 n ≤ n` and the weighted output collision
probability `(4 * 2 ^ (c * Nat.log 2 n) - 3) * collisionProbability` of `g` on `n`-bit inputs is at
most `1 / 2`, the entropy gap on `BitString (rompelBaseInLen n (outLen n))` is at least
`(c * Nat.log 2 n + 1) / (64 * (n + 1))`. -/
theorem rompelBase_accessible_le_conditionalEntropy_sub (c : ℕ) (g : List Bool → List Bool)
    (outLen : ℕ → ℕ) (n : ℕ) (ht : c * Nat.log 2 n ≤ n)
    (hlen : ∀ w : List Bool, w.length = n → (g w).length = outLen n)
    (hcoll : (4 * (2 : ℝ) ^ (c * Nat.log 2 n) - 3) *
      PMF.collisionProbability ((Cslib.BitString.uniformList n).map g) ≤ 1 / 2) :
    accessibleSetExpectation (rompelAccessibleSet c g outLen n) ≤
      PMF.conditionalEntropy
        ((PMF.uniformOfFintype (BitString (rompelBaseInLen n (outLen n)))).map fun b =>
          (wordToFinMap (rompelBaseInLen n (outLen n)) (rompelBaseOutLen n (outLen n))
            (rompelBaseEvalWord g outLen n) b, b)) -
        (c * Nat.log 2 n + 1 : ℝ) / (64 * (n + 1 : ℝ)) := by
  let m := outLen n
  let gFin : BitString n → BitString m := wordToFinMap n m g
  let eIn := rompelBaseInputEquiv n m
  let eOut := rompelBaseOutputEquiv n m
  have hacc : accessibleSetExpectation (rompelAccessibleSet c g outLen n) =
      accessibleSetExpectation (rompelAccessibleInputSet c gFin) := by
    rw [accessibleSetExpectation, accessibleSetExpectation, ← eIn.sum_comp]
    refine sum_congr rfl fun z _ => ?_
    simp [PMF.uniformOfFintype_apply, Fintype.card_congr eIn, rompelAccessibleSet, eIn, gFin, m]
  have hcond :
      PMF.conditionalEntropy
        ((PMF.uniformOfFintype (BitString (rompelBaseInLen n m))).map fun b =>
          (wordToFinMap (rompelBaseInLen n m) (rompelBaseOutLen n m)
            (rompelBaseEvalWord g outLen n) b, b)) =
      PMF.conditionalEntropy
        ((PMF.uniformOfFintype (RompelBaseInput n m)).map fun z =>
          (rompelBaseHashFin gFin z, z)) := by
    rw [← PMF.uniformOfFintype_map_equiv eIn, PMF.map_comp]
    simp only [PMF.conditionalEntropy, PMF.map_comp, Function.comp_def,
      wordToFinMap_rompelBaseEvalWord, gFin, m, eIn]
    congr 1
    · exact PMF.entropy_map_eq_of_eq_iff _ _ _ fun _ _ => by
        simp only [Prod.mk.injEq, Equiv.apply_eq_iff_eq]
    · exact PMF.entropy_map_eq_of_eq_iff _ _ _ fun _ _ => by simp only [Equiv.apply_eq_iff_eq]
  have hcoll_fin : (4 * (2 : ℝ) ^ (c * Nat.log 2 n) - 3) *
      PMF.collisionProbability ((PMF.uniformOfFintype (BitString n)).map gFin) ≤ 1 / 2 := by
    have hmap : (Cslib.BitString.uniformList n).map g =
        ((PMF.uniformOfFintype (BitString n)).map gFin).map List.ofFn := by
      rw [Cslib.BitString.uniformList, PMF.map_comp, PMF.map_comp]
      exact congrArg (PMF.uniformOfFintype _).map (funext (g_ofFn_eq_ofFn_wordToFinMap hlen))
    rwa [hmap, PMF.collisionProbability_map_of_injective _ _ List.ofFn_injective] at hcoll
  have htrunc : (2 ^ rompelTruncWidth n : ℝ) ≤ 2 * (n + 1 : ℝ) :=
    mod_cast two_pow_rompelTruncWidth_le n
  have hfrac : (c * Nat.log 2 n + 1 : ℝ) / (64 * (n + 1 : ℝ)) ≤
      (c * Nat.log 2 n + 1 : ℝ) *
        (1 - (4 * (2 : ℝ) ^ (c * Nat.log 2 n) - 3) *
          PMF.collisionProbability ((PMF.uniformOfFintype (BitString n)).map gFin)) /
        (16 * (2 ^ rompelTruncWidth n : ℝ)) := by
    calc
      (c * Nat.log 2 n + 1 : ℝ) / (64 * (n + 1 : ℝ))
        = (c * Nat.log 2 n + 1 : ℝ) * (1 / 2) / (16 * (2 * (n + 1 : ℝ))) := by field_simp; ring
      _ ≤ (c * Nat.log 2 n + 1 : ℝ) * (1 / 2) / (16 * (2 ^ rompelTruncWidth n : ℝ)) := by gcongr
      _ ≤ _ := by gcongr; linarith
  rw [hacc, hcond]
  linarith [rompelBase_accessibleInput_le_conditionalEntropy_sub c ht gFin]

/-! ### Theorem 4.5: logarithmic entropy gap from any one-way function -/

theorem inv_rompelGapDenom_le (c n : ℕ) :
    1 / (rompelGapDenom c n : ℝ) ≤ (c * Nat.log 2 n + 1 : ℝ) / (64 * (n + 1 : ℝ)) := by
  rw [div_le_div_iff₀ (mod_cast rompelGapDenom_pos c n) (by positivity), one_mul]
  exact_mod_cast (Nat.lt_mul_div_succ (64 * (n + 1)) (Nat.succ_pos (c * Nat.log 2 n))).le

theorem logGap_le_inv_rompelGapDenom {d : ℝ} (hd : 0 < d) {c n : ℕ}
    (hc : 256 * d ≤ c) (hn : 2 ≤ n) (ht : c * Nat.log 2 n ≤ n) :
    d * Real.logb 2 n / n ≤ 1 / (rompelGapDenom c n : ℝ) := by
  have hlog1 : (1 : ℝ) ≤ Nat.log 2 n :=
    mod_cast Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using hn)
  have hlogb : Real.logb 2 n ≤ 2 * (Nat.log 2 n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity)
      (mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le :
        (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1))
    simp only [Nat.cast_ofNat, Real.logb_two_pow, Nat.cast_add, Nat.cast_one] at h1
    linarith
  have hdiv : (64 * (n + 1) / (c * Nat.log 2 n + 1)) * (c * Nat.log 2 n) ≤ 64 * (n + 1) :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self _ _)
  have hprod_nat : rompelGapDenom c n * (c * Nat.log 2 n) ≤ 128 * n := by
    dsimp only [rompelGapDenom]
    rw [add_mul, one_mul]
    omega
  have hprod : (rompelGapDenom c n : ℝ) * (c * Nat.log 2 n) ≤ 128 * n := mod_cast hprod_nat
  have hdmul : 128 * (d * Real.logb 2 n) ≤ (c : ℝ) * (Nat.log 2 n : ℝ) := by
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (mod_cast rompelGapDenom_pos c n)]
  linarith [mul_le_mul_of_nonneg_left hdmul (Nat.cast_nonneg (rompelGapDenom c n))]

private theorem mul_log_le_self_of_four_mul_sq_le (c n : ℕ) (hn : 4 * c * c ≤ n) :
    c * Nat.log 2 n ≤ n := by
  nlinarith [Nat.mul_log_le_add_sq Nat.one_lt_two (2 * c) n]

/-- Construct an `InaccessibleEntropyFamily` at polynomial light-image threshold exponent `c` from
any fixed-output-length `OneWay` function `g`. Note that `inLen`, `outLen`, and `evalWord` are
independent of `c`. -/
def OneWay.rompelFamily {g : List Bool → List Bool} {outLen : ℕ → ℕ}
    (c : ℕ) (hg : OneWay g) (hlen : ∀ w : List Bool, (g w).length = outLen w.length)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    InaccessibleEntropyFamily where
  inLen := fun n => rompelBaseInLen n (outLen n)
  outLen := fun n => rompelBaseOutLen n (outLen n)
  denom := rompelGapDenom c
  evalWord := rompelBaseEvalWord g outLen
  accSet := rompelAccessibleSet c g outLen
  polyTime_inLen := by unfold rompelBaseInLen rompelSeedWidth; fun_prop
  polyTime_outLen := by unfold rompelBaseOutLen rompelSeedWidth; fun_prop
  polyTime_denom := computableInPolyTime_rompelGapDenom c
  denom_pos := rompelGapDenom_pos c
  polyTime_evalWord := computableInPolyTime_rompelBaseEvalWord hg.polyTime houtLen
  length_evalWord := fun n z _ => length_rompelBaseEvalWord g outLen n z
  self_mem_accSet := self_mem_rompelAccessibleSet c g outLen
  accSet_subset_fiber := rompelAccessibleSet_subset_fiber c g outLen
  eventually_entropy_gap := by
    have hcoll_ev := hg.output_collision_negligible.eventually_le_inv_polynomial
      (p := fun n => 8 * (n + 1) ^ c) (by fun_prop) (fun _ => by positivity)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hcoll_ev
    refine ⟨max N₀ (4 * c * c), fun n hn => ?_⟩
    have ht : c * Nat.log 2 n ≤ n :=
      mul_log_le_self_of_four_mul_sq_le c n (le_trans (le_max_right _ _) hn)
    have hc_nn := hN₀ n (le_trans (le_max_left _ _) hn)
    have hnonneg := PMF.collisionProbability_nonneg ((Cslib.BitString.uniformList n).map g)
    rw [Real.coe_toNNReal _ hnonneg] at hc_nn
    have hpow_le : (2 : ℝ) ^ (c * Nat.log 2 n) ≤ (n + 1 : ℝ) ^ c :=
      mod_cast two_pow_mul_log_le_succ_pow c n
    have hc : (4 * (2 : ℝ) ^ (c * Nat.log 2 n) - 3) *
        PMF.collisionProbability ((Cslib.BitString.uniformList n).map g) ≤ 1 / 2 := by
      rcases le_or_gt (4 * (2 : ℝ) ^ (c * Nat.log 2 n) - 3) 0 with hneg | _
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg hnonneg).trans (by norm_num)
      · calc
          _ ≤ (4 * (n + 1 : ℝ) ^ c) * (1 / (8 * (n + 1 : ℝ) ^ c)) :=
            mul_le_mul (by linarith) (by exact_mod_cast hc_nn) hnonneg (by positivity)
          _ = 1 / 2 := by field_simp; ring
    have hgap := rompelBase_accessible_le_conditionalEntropy_sub c g outLen n ht
      (fun w hw => hw ▸ hlen w) hc
    exact hgap.trans (sub_le_sub_left (inv_rompelGapDenom_le c n) _)
  escape_negligible := fun A hA => by
    have hinv_ppt := isPPT_rompelBaseInverter hg.polyTime houtLen hA
    have hinv_neg := (hg.inversion_negligible _ hinv_ppt).polynomiallyBounded_mul
      (p := fun n => 4 * (n + 1) ^ c) (by fun_prop)
    refine negligible_of_le hinv_neg fun n => ?_
    exact_mod_cast rompelBase_escape_le_mul_inversion c g outLen A n (fun w hw => hw ▸ hlen w)

/-- **`[HHRVW2020]`, Section 4.2, Theorem 4.5 (p. 21)** for the concrete family
`rompelBaseEvalWord g outLen`. Take a uniform `OneWay` function `g` with output length
`outLen n` on `n`-bit inputs, a constant `d > 0`, and the light-image threshold exponent
`c = Nat.ceil (256 * d) + 1`. The accessible-set family `rompelAccessibleSet c g outLen` then has
average max-entropy eventually at most `conditionalEntropy - d * Real.logb 2 n / n`, and every
uniform strict-PPT adversary escapes it with negligible probability.

The function differs from the source's $F(x, g, i) = (g(f(x))_{1, \dots, i}, g, i)$ in three
ways:
* The hash is the affine family `affineHash` with an `n * outLen n + n`-bit seed, so the input
  width is `rompelBaseInLen n (outLen n) = n + (n * outLen n + n) + (Nat.log 2 n + 1)`. The source
  instead gets an `O(n)` width, using a family with `O(n)`-bit descriptions (Theorem 5.2, p. 26).
* The prefix length is `min r n` for a uniform `(Nat.log 2 n + 1)`-bit `r`, instead of uniform
  `i ∈ [n]`.
* `g` has a fixed output length `outLen n` rather than being length-preserving. -/
theorem OneWay.rompelBase_logGap {g : List Bool → List Bool} {outLen : ℕ → ℕ}
    (hg : OneWay g) (hlen : ∀ w : List Bool, (g w).length = outLen w.length)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) {d : ℝ} (hd : 0 < d) :
    let c := Nat.ceil (256 * d) + 1
    (∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
      accessibleSetExpectation (rompelAccessibleSet c g outLen n) ≤
        PMF.conditionalEntropy
          ((PMF.uniformOfFintype (BitString (rompelBaseInLen n (outLen n)))).map fun b =>
            (wordToFinMap (rompelBaseInLen n (outLen n)) (rompelBaseOutLen n (outLen n))
              (rompelBaseEvalWord g outLen n) b, b)) -
          d * Real.logb 2 n / n) ∧
    (∀ A : ℕ → List Bool → ProbComp (List Bool),
      Probability.IsPPT encBits A →
        Negligible (fun n =>
          Game.succProbability (ProbComp.eval
            (accessibleEscapeGame (rompelBaseEvalWord g outLen)
              (fun k => rompelBaseInLen k (outLen k))
              (rompelAccessibleSet c g outLen) A n)))) := by
  intro c
  let F := hg.rompelFamily c hlen houtLen
  obtain ⟨N₀, hN₀⟩ := F.eventually_entropy_gap
  have hc : 256 * d ≤ (c : ℝ) := (Nat.le_ceil _).trans (by push_cast [c]; linarith)
  refine ⟨⟨max N₀ (max 2 (4 * c * c)), fun n hn => ?_⟩, F.escape_negligible⟩
  have hn_r := le_trans (le_max_right _ _) hn
  have ht := mul_log_le_self_of_four_mul_sq_le c n (le_trans (le_max_right _ _) hn_r)
  exact (hN₀ n (le_trans (le_max_left _ _) hn)).trans
    (sub_le_sub_left (logGap_le_inv_rompelGapDenom hd hc (le_trans (le_max_left _ _) hn_r) ht) _)

/-- `OneWay.rompelBase_logGap` applied to an arbitrary uniform `OneWay` function `f`, after
`OneWay.exists_fixedOutputLength` normalizes its output length. The result is a single uniform
polynomial-time fixed-width function family `(inLen, outLen, evalWord)`. For every constant
`d > 0`, it has a family of fiber-contained accessible preimage sets with an eventual
`d * Real.logb 2 n / n` entropy gap against all uniform strict-PPT adversaries.

The conclusion does not bound the input width `inLen n`, so its gap, stated in the security
parameter `n`, is not the quantitative content of Theorem 4.5. That content is
`OneWay.rompelBase_logGap`, whose statement names the width
`n + (n * m(n) + n) + (Nat.log 2 n + 1)` for the normalized output length `m(n)`. That length is
internal to `OneWay.exists_fixedOutputLength`, so this statement cannot name the width. -/
theorem OneWay.exists_rompelBase_logGap {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ (inLen outLen : ℕ → ℕ) (evalWord : ℕ → List Bool → List Bool),
      ComputableInPolyTime inLen encUnary encUnary ∧
      ComputableInPolyTime outLen encUnary encUnary ∧
      ComputableInPolyTime (fun p : ℕ × List Bool => evalWord p.1 p.2)
        (encProd encUnary encBits) encBits ∧
      (∀ n z, z.length = inLen n → (evalWord n z).length = outLen n) ∧
      ∀ d : ℝ, 0 < d →
        ∃ accSet : (n : ℕ) → BitString (inLen n) → Finset (BitString (inLen n)),
          (∀ n z, z ∈ accSet n z) ∧
          (∀ n z, accSet n z ⊆
            fiberSet (wordToFinMap (inLen n) (outLen n) (evalWord n))
              (wordToFinMap (inLen n) (outLen n) (evalWord n) z)) ∧
          (∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
            accessibleSetExpectation (accSet n) ≤
              PMF.conditionalEntropy
                ((PMF.uniformOfFintype (BitString (inLen n))).map fun z =>
                  (wordToFinMap (inLen n) (outLen n) (evalWord n) z, z)) -
                d * Real.logb 2 n / n) ∧
          (∀ A : ℕ → List Bool → ProbComp (List Bool),
            Probability.IsPPT encBits A →
              Negligible (fun n =>
                Game.succProbability (ProbComp.eval
                  (accessibleEscapeGame evalWord inLen accSet A n)))) := by
  obtain ⟨g, outLen, hg, hlen, houtLen⟩ := hf.exists_fixedOutputLength
  let F₀ := hg.rompelFamily 0 hlen houtLen
  exact ⟨F₀.inLen, F₀.outLen, F₀.evalWord, F₀.polyTime_inLen, F₀.polyTime_outLen,
    F₀.polyTime_evalWord, F₀.length_evalWord, fun d hd =>
      let ⟨hgap, hesc⟩ := hg.rompelBase_logGap hlen houtLen hd
      ⟨_, self_mem_rompelAccessibleSet _ g outLen,
        rompelAccessibleSet_subset_fiber _ g outLen, hgap, hesc⟩⟩

/-- Every uniform `OneWay` function yields a uniform polynomial-time `InaccessibleEntropyFamily`:
`OneWay.rompelFamily` for its fixed-output-length normalization. -/
theorem OneWay.exists_inaccessibleEntropyFamily {f : List Bool → List Bool} (hf : OneWay f) :
    Nonempty InaccessibleEntropyFamily :=
  let ⟨_, _, hg, hlen, houtLen⟩ := hf.exists_fixedOutputLength
  ⟨hg.rompelFamily 0 hlen houtLen⟩

end Cslib.Crypto
