/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Computability.LocallyDecodable.TwoQueryExponential
import CslibFrontier.Foundations.Data.Code.BerlekampWelch.Compute
import CslibFrontier.Foundations.Data.Code.ExpanderCode
import CslibFrontier.Foundations.Data.Code.GuruswamiSudan
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.HammingCode
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Code.Singleton
import CslibFrontier.Probability.Coding.SymmetricChannel

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Error-Correcting Codes" =>
%%%
tag := "error-correcting-codes"
%%%

How do you send a message so that it survives some errors? You add redundancy: send more symbols
than the message needs, chosen so that the original can still be worked out when a few of them are
damaged. An error-correcting code is a way of doing this. QR codes, storage devices and many proofs
in complexity theory rely on them.

This chapter starts with the simplest code, asks how good a code can be, and then follows one small
message through a Reed–Solomon code: encoding it, damaging it and recovering it. It ends with a code
from which any one bit of the message can be recovered by reading only two positions.

```
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Foundations.Data.Code.BerlekampWelch.Compute
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.Singleton

open Cslib Polynomial
```

```lean -show
open Cslib Polynomial
```

# Distance
%%%
tag := "ecc-distance"
%%%

To protect one bit, send it three times. If one of the three copies is flipped, the other two still
agree, so a majority vote recovers the bit.

A _code_ is a set of words of the same length, called _codewords_. Here there are two:

```lean
def repetition : Finset (Fin 3 → Bool) :=
  {fun _ => false, fun _ => true}
```

Mathlib's {name}`hammingDist` counts the positions in which two words differ. The _minimum
distance_ of a code, {name}`Cslib.Code.minDist`, is the smallest distance between two different
codewords. It has type `ℕ∞`, the natural numbers with `⊤` added, because a code with at most one
codeword has no such pair, and its minimum distance is `⊤`. The two words above differ in all three
positions:

```lean
theorem three_le_minDist_repetition :
    3 ≤ Code.minDist (repetition : Set (Fin 3 → Bool)) := by
  rw [Code.le_minDist_iff]
  intro x hx y hy hxy
  have h : ∀ x ∈ repetition, ∀ y ∈ repetition, x ≠ y →
      3 ≤ hammingDist x y := by decide
  exact_mod_cast h x hx y hy hxy
```

The minimum distance tells us how many errors can be corrected. Suppose that at most `e` symbols
were damaged, and that `2 * e` is less than the minimum distance. Then only one codeword is within
distance `e` of the received word, because two of them would be too close to each other:

```lean
example {n e : ℕ} {A : Type} [DecidableEq A] {C : Set (Fin n → A)}
    (he : 2 * (e : ℕ∞) < Code.minDist C) {x y w : Fin n → A}
    (hx : x ∈ C) (hy : y ∈ C)
    (hxw : hammingDist x w ≤ e) (hyw : hammingDist y w ≤ e) :
    x = y :=
  Code.eq_of_hammingDist_le_of_two_mul_lt_minDist he hx hy hxw hyw
```

For the repetition code, `e = 1` is allowed. This theorem says that the answer is unique. It does
not say how to find it, which is the subject of _Fixing Errors_ below.

# Limits on Codes
%%%
tag := "ecc-limits"
%%%

We would like many codewords, far apart, in few positions. These goals conflict, and two classical
bounds say how much.

The _Hamming bound_ counts words. If more than `2 * r` positions separate any two codewords, then
the balls of radius `r` around the codewords do not overlap, so together they contain at most as
many words as there are. Over an alphabet with `q` letters, a ball of radius `r` contains
`∑ j ≤ r, n.choose j * (q - 1) ^ j` words:

```lean
example {n q r : ℕ} {C : Finset (Fin n → Fin q)}
    (hC : 2 * (r : ℕ∞) < Code.minDist (C : Set (Fin n → Fin q))) :
    C.card * ∑ j ∈ Finset.range (r + 1), n.choose j * (q - 1) ^ j
      ≤ q ^ n := by
  simpa using Code.card_mul_sum_choose_le_of_two_mul_lt_minDist
    (fun _ => Fintype.card_fin q) hC
```

With three bits and `r = 1`, each ball has four words out of eight, so there is room
for only two codewords. No code of this length and distance has more codewords than the repetition
code.

The _Singleton bound_ deletes positions. If the minimum distance is at least `d`, codewords remain
different after any `d - 1` positions are removed, so there are at most as many codewords as words
in the remaining positions. For `d ≥ 1` and `d ≤ n`, that is `n - d + 1` positions:

```lean
example {n q d : ℕ} [NeZero q] {C : Finset (Fin n → Fin q)}
    (hd : (d : ℕ∞) ≤ Code.minDist (C : Set (Fin n → Fin q))) :
    C.card ≤ q ^ (n - d + 1) := by
  simpa using Code.card_le_pow_of_le_minDist hd
```

The codes in the next section meet this bound exactly.

# Reed–Solomon Codes
%%%
tag := "ecc-reed-solomon"
%%%

Two points determine a line. So if you send four points of a line instead of two, any two of them
are enough to recover it. Reed–Solomon codes use this idea with polynomials of any degree.

The symbols come from a field. Ours is `ZMod 7`, the integers modulo `7`, which is a field because
`7` is prime. Lean needs to be told so:

```lean
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
```

Our message is the pair `3, 2`, read as the polynomial `3 + 2 * x`. We send its values at the
points `0`, `1`, `2` and `3`:

```lean
def points : Fin 4 → ZMod 7 := ![0, 1, 2, 3]

def sent : Fin 4 → ZMod 7 := ![3, 5, 0, 2]

example : ∀ i, sent i = 3 + 2 * points i := by decide
```

The third value is `0` because `3 + 2 * 2 = 7`.

In general, {name}`Cslib.Code.reedSolomon` `α k` consists of the values at the points `α i` of all
polynomials of degree less than `k`. The function {name}`Cslib.Code.reedSolomonEncode` maps `k`
coefficients to those values:

```lean
example : Code.reedSolomonEncode points 2 ![3, 2] = sent := by
  funext i
  rw [Code.reedSolomonEncode_eval_eq_sum, Fin.sum_univ_two]
  revert i
  decide
```

Two different polynomials of degree less than `k` agree on at most `k - 1` points. So if the `n`
points are distinct and `1 ≤ k ≤ n`, the minimum distance is `n - k + 1`, the largest that the
Singleton bound allows for a code with this many codewords:

```lean
example {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    {α : Fin n → F} (hα : Function.Injective α)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Code.minDist (Code.reedSolomon α k : Set (Fin n → F)) =
      (n - k + 1 : ℕ) := by
  simpa using Code.minDist_reedSolomon hα hk (by simpa using hkn)
```

Our code has `n = 4` and `k = 2`, so its minimum distance is `3`, as for the repetition code. But it
sends a message of two symbols in four, instead of one in three.

Sometimes symbols are lost rather than changed, and we know which ones are missing. These are
called _erasures_. Then any `k` symbols at distinct points recover the message, by interpolation:

```lean
example {F : Type} [Field F] {n k : ℕ} {α : Fin n → F}
    {S : Finset (Fin n)} (hα : Set.InjOn α S) (hS : k ≤ S.card)
    (msg : Fin k → F) :
    Code.reedSolomonErasureDecode α k S
      (fun i => Code.reedSolomonEncode α k msg i) = msg :=
  Code.reedSolomonErasureDecode_reedSolomonEncode_eq hα hS msg
```

# Fixing Errors
%%%
tag := "ecc-decoding"
%%%

Errors are harder than erasures, because we do not know where they are. Suppose that the second
symbol arrives as `1` instead of `5`:

```lean
def received : Fin 4 → ZMod 7 := ![3, 1, 0, 2]

example : hammingDist sent received = 1 := by decide
```

Trying every codeword would work here, but not for a long message. The _Berlekamp–Welch decoder_
solves linear equations instead. Let `p` be the polynomial that was sent, let `w` be the received
word, and let `E` be a nonzero polynomial that is `0` at the points where errors occurred. Then

```
p (α i) * E (α i) = w i * E (α i)
```

at every point: where there is no error, `p (α i) = w i`, and where there is one, both sides are
`0`. We know neither `p` nor `E`, but if we write `Q` for the product `p * E`, the equations
`Q (α i) = w i * E (α i)` are linear in the coefficients of `Q` and `E`. Solving them and dividing
`Q` by `E` gives `p`. The library calls these the key equations
({name}`Cslib.Code.BerlekampWelch.IsSolution`).

The function {name}`Cslib.Code.berlekampWelchCoeffs` carries this out. Its arguments are the
points, the number of errors to correct, the number of coefficients `k`, and the received word. On
our damaged word it returns the coefficients of `3 + 2 * x`:

```lean
example :
    Code.berlekampWelchCoeffs points 1 2 received = some [3, 2] := by
  decide +kernel
```

Here `decide +kernel` asks Lean's kernel to run the decoder.

The general theorem is about {name}`Cslib.Code.berlekampWelch`, which returns a polynomial. If the
points are distinct and `2 * e + k ≤ n`, the decoder returns `p` exactly when `p` has degree less
than `k` and its values differ from the received word in at most `e` positions:

```lean
example {F : Type} [Field F] [DecidableEq F] {n e k : ℕ}
    {α w : Fin n → F} {p : F[X]} (hα : Function.Injective α)
    (hn : 2 * e + k ≤ n) :
    Code.berlekampWelch α e k w = some p ↔
      p.degree < k ∧
        hammingDist (fun i => p.eval (α i)) w ≤ e :=
  Code.berlekampWelch_eq_some_iff hα (by simpa using hn)
```

So if at most `e` errors occurred, the decoder returns the polynomial that was sent. If there were
more, it may return `none` or a different polynomial. For `k ≥ 1`, the condition `2 * e + k ≤ n`
says exactly that `2 * e` is less than the minimum distance, as in the theorem on unique decoding
above.

Under the same conditions, `berlekampWelchCoeffs` computes the coefficients of the same polynomial
({name}`Cslib.Code.map_ofCoeffList_berlekampWelchCoeffs`). The library proves that its answer is
correct, but does not state a bound on its running time.

# Reading One Bit
%%%
tag := "ecc-local"
%%%

The decoder above reads the whole received word, even if we want only one symbol of the message.
Some codes allow much less. In the _Hadamard code_, two positions are enough to recover any one
bit, with good probability.

The code encodes `n` bits as `2 ^ n` bits, one for every string `a` of `n` bits. The bit at
position `a` is the inner product of the message with `a`, modulo two. In other words, it is the
parity of the message bits selected by `a`:

```lean
open BitString

def bits : Fin 3 → Bool := ![true, false, true]

example : hadamardCode bits ![true, true, false] = true := by decide

example : hadamardCode bits ![true, false, true] = false := by decide
```

The first position selects the bits `true` and `false`, and the second selects `true` and `true`.
The encodings of two different messages differ in exactly half of the positions, so for `n ≥ 1` the
minimum distance is `2 ^ (n - 1)`:

```lean
example {n : ℕ} [NeZero n] :
    Code.minDist (Set.range (hadamardCode (ι := Fin n))) =
      (2 ^ (n - 1) : ℕ) := by
  simpa using minDist_range_hadamardCode (ι := Fin n)
```

Bit `i` of the message is stored in the codeword, at the position that selects only bit `i`,
written `Pi.single i true`. But reading it there is risky, because that very position may be
damaged. Instead, use the fact that the code is linear: for any string `y`, the bit at position `a`
is the exclusive or of the bits at positions `y` and `a + y`, where `+` is the bitwise exclusive
or. The function {name}`Cslib.BitString.selfCorrect` `f a y` reads those two positions of `f`:

```lean
example {n : ℕ} (x a y : Fin n → Bool) :
    selfCorrect (hadamardCode x) a y = hadamardCode x a :=
  selfCorrect_hadamardCode x a y
```

If `y` is chosen uniformly at random, then each of the two positions is uniformly random, so each
is damaged only with small probability. Let `ε` be a bound on the fraction of damaged positions.
Then the answer is right with probability at least `1 - 2 * ε`, whichever positions are damaged.
Below, `𝔼 y` is the average over all strings `y`, so the average of a function that is `1` or `0`
is a probability:

```lean
open scoped BigOperators in
example {n : ℕ} {f : (Fin n → Bool) → Bool}
    {x : Fin n → Bool} {ε : ℝ}
    (h : (hammingDist f (hadamardCode x) : ℝ) / 2 ^ n ≤ ε)
    (i : Fin n) :
    1 - 2 * ε ≤
      𝔼 y, if selfCorrect f (Pi.single i true) y = x i
        then 1 else 0 :=
  one_sub_two_mul_le_expect_selfCorrect_eq_apply
    (by simpa using h) i
```

For example, damage one of the eight positions of our codeword. The theorem promises the right
answer with probability at least `1 - 2 / 8`, which is six choices of `y` out of eight. Here that
is exactly what happens, for each of the three bits:

```lean
def damaged (a : Fin 3 → Bool) : Bool :=
  hadamardCode bits a ^^ (a 0 && a 1 && !a 2)

example : hammingDist damaged (hadamardCode bits) = 1 := by decide

example : ∀ i, (Finset.univ.filter fun y =>
    selfCorrect damaged (Pi.single i true) y = bits i).card = 6 := by
  decide
```

The bound is useful when fewer than a quarter of the positions are damaged, since otherwise it is
no better than guessing. The price is length: the codeword has `2 ^ n` bits. The library also
proves that some exponential growth is unavoidable for two queries. For fixed positive error
fraction and advantage over guessing, and long enough messages, the length of such a binary code is
at least exponential in `n` ({name}`Cslib.Code.IsLocallyDecodable.exp_le_card`).

# Where to Go Next
%%%
tag := "ecc-next"
%%%

* *Perfect codes.* The binary Hamming code corrects one error in `n = 2 ^ m - 1` bits, and every
  word is within distance `1` of a codeword
  ({name}`Cslib.Code.exists_hammingDist_le_one_hammingParityCheckCode`).
* *List decoding.* With more errors, several codewords may be equally plausible. The Johnson bound
  says when there are only a few ({name}`Cslib.Code.card_filter_hammingDist_le_le`), and
  {name}`Cslib.Code.guruswamiSudan` is a list decoder for Reed–Solomon codes.
* *Codes from graphs.* A bipartite graph in which small sets of vertices have enough neighbors
  gives a code with large distance ({name}`Cslib.BitString.ExpanderCode.lt_minDist`).
* *Noisy channels.* When errors are random, there are linear codes of any rate below the capacity
  of a symmetric channel for which decoding errors are exponentially unlikely
  ({name}`Cslib.Code.exists_linear_qarySymmetric_error_le`).
* *Codes in proof systems.* The modules on [proximity gaps][proximity] study how far a combination
  of words can be from a Reed–Solomon code, which is used to analyze succinct proofs.

The [area guide][foundations-guide] lists the main modules on codes and the mathematics around
them. The bounds are due to Hamming, _Error detecting and error correcting codes_, and Singleton,
_Maximum distance q-nary codes_; the codes to Reed and Solomon, _Polynomial codes over certain
finite fields_. The library's docstrings give exact references.

[proximity]: https://github.com/cslib-community/cslib-frontier/tree/main/CslibFrontier/Foundations/Data/Code/ProximityGap
[foundations-guide]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Foundations/AGENTS.md
