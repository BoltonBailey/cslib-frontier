/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.BlockDomain
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.LengthPrepending
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomOracle -- shake: keep
public import CslibFrontier.Crypto.Primitives.BlockCipher.LengthPrependedCBCMAC
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Crypto.Computational.PseudorandomFunction.GuardedGame
import CslibFrontier.Foundations.Data.BitString.List.ZipWith
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.Flatten

/-!
# Computational PRF and MAC Security for CBC-MAC and Length-Prepended CBC-MAC

This module lifts the finite uniform-random-function bound of
`CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC` to uniform computational
pseudorandom-function (`PRF`) and adaptive chosen-message MAC (`SUFCMA`, `EUFCMA`) security over a
length-preserving keyed block-function family (`PseudorandomFunction`), routing length-prepended
CBC-MAC through `GuardedGame` precomposition onto basic prefix-free CBC-MAC, completing #6046:

1. **Prefix-free CBC-MAC is a computational prefix-free PRF** ([BonehShoup2023], Section 6.4.1,
   Theorem 6.3, printed pp. 226–229): for any `PseudorandomFunction family` and unary
   polynomial-time block-count cap `ℓ : ℕ → ℕ`, basic zero-IV CBC-MAC (`cbcMacFamily family`) is
   indistinguishable from a uniform random function on nonempty whole-block messages of at most
   `ℓ n` blocks (`nonemptyBlockWordValid id ℓ`) against every uniform strict oracle-PPT prefix-free
   distinguisher (`PseudorandomFunction.prefixFreePRF_cbcMac`), via the certified reduction
   `cbcMacToPrfDistinguisher` and concrete game-hop bound `advantage_cbcMac_le`. Specializing to
   fixed `ℓ n`-block messages (`0 < ℓ n`) gives standard `PseudorandomFunctionOver` security
   (`PseudorandomFunction.prfOver_cbcMac`) and `MACScheme` `SUFCMA` security
   (`PseudorandomFunction.sufCma_cbcFixedBlockMAC`, with `EUFCMA` via `MACScheme.SUFCMA.eufCma`).
   A CBC-MAC length-extension step after [BonehShoup2023], Section 6.4.3 (pp. 230–231), shows
   that basic CBC-MAC fails `MACSUFCMAOn` and `PseudorandomFunctionOn` on the nonempty 2-block
   domain `nonemptyBlockWordValid id (fun _ => 2)` for every block function family. The
   corresponding cascade proofs remain open in #5801.
2. **Length-prepended CBC-MAC is a variable-length PRF and adaptive MAC** ([BonehShoup2023],
   Section 6.4.1 Theorem 6.3, pp. 226–229, Section 6.6.1 Method 1 via Section 6.6 Theorem 6.8,
   pp. 235-236, and Section 6.3 Theorem 6.2, statement p. 224, proof pp. 224-225):
   prepending the `n`-bit little-endian binary block count `BitString.lowBits n (msg.length / n)`
   makes whole-block messages of `0` to `L n` blocks (empty message included) prefix-free whenever
   `L n < 2 ^ n`, which holds eventually for every unary polynomial-time schedule `L`. Under
   `PseudorandomFunction family` and `ComputableInPolyTime L encUnary encUnary` alone,
   `lengthPrependedCbcMacFamily family` is a full variable-length computational PRF on
   `boundedBlockWordValid id L` (`PseudorandomFunction.prfOn_lengthPrependedCbcMac`) and satisfies
   adaptive chosen-message unforgeability on the same domain
   (`PseudorandomFunction.macSufCmaOn_lengthPrependedCbcMac`, equivalent to `MACEUFCMAOn` via
   `macSufCmaOn_iff_macEufCmaOn`), as well as `MACScheme.SUFCMA` at any unary polynomial-time
   block-count schedule `k` including `k n = 0`
   (`PseudorandomFunction.sufCma_lengthPrependedBlockMAC`).

## Deviations from [BonehShoup2023] Theorems 6.2, 6.3, and 6.8

* **Concrete Method 1 specialization of Theorem 6.8.** [BonehShoup2023], Section 6.6, Theorem 6.8
  (printed p. 235) states PRF security for an arbitrary prefix-free PRF composed with an arbitrary
  prefix-free encoding (see `Cslib.Crypto.PRF.IsPrefixFreeEncoding` in
  `CslibFrontier.Crypto.Primitives.PRF.PrefixFreeEncoding`). Here `lengthPrependedCbcMacFamily`
  formalizes the concrete Section 6.6.1 Method 1 composition (`prependLengthWord` followed by basic
  CBC-MAC) over `{0,1}^n` whole-block messages of `0` to `L n` blocks (including the `0`-block
  empty message, so the prepended chain has `1` to `L n + 1` blocks).
* **Uniform strict oracle-PPT adversaries and flat bit-word messages.** Following the asymptotic
  reading of [BonehShoup2023], Sections 2.3 and 4.4.5, adversaries are uniform strict `IsOraclePPT`
  programs over `List Bool` with `n`-bit keys and blocks (`|X| = 2 ^ n`), and queries outside the
  declared whole-block domain (`nonemptyBlockWordValid id ℓ` or `boundedBlockWordValid id L`)
  receive `[]` without invoking the keyed family or recording a MAC query, matching
  `prfRealGame` and `MACScheme.sufCmaGame`.
* **Execution-based prefix-freeness on valid queries.** [BonehShoup2023], Section 4.6.1,
  Definition 4.5 (printed p. 152) and Section 6.4 (p. 225) require all queries of a prefix-free PRF
  adversary to lie in `X_{>0}^{≤ ℓ}` with no query a proper prefix of another (repeated identical
  queries permitted). Because invalid word queries are answered with `[]` in both worlds without
  reaching CBC-MAC, `IsPrefixFreeOn valid outLen` imposes no-proper-prefix among valid queries along
  runs against deterministic oracles that map valid queries to `outLen`-bit words and invalid words
  to `[]`. On adversaries whose queries all lie in `nonemptyBlockWordValid id ℓ n`, the two
  conditions coincide.
* **Little-endian block-count block.** `prependLengthWord` writes `v = msg.length / n` as
  `BitString.lowBits n v`, matching `List.ofFn (blockCountBlock h v)` where
  [BonehShoup2023], Section 6.6.1, Method 1 (p. 235) writes an `n`-bit binary representation of `v`.

## Main definitions

* `cbcMacWord`, `cbcMacFamily`, `lengthPrependedCbcMacWord`,
  `lengthPrependedCbcMacFamily`: polynomial-time word-level basic and length-prepended CBC-MAC.
* `nonemptyBlockWordValid id`, `boundedBlockWordValid id`: the word-level query domains for both
  forms of CBC-MAC.
* `cbcInputCodec`: `OracleCodec` bridge to `CBCOracleSpec`.
* `cbcMacStep`, `cbcMacQueries`, `cbcMacQuery`, `cbcMacToPrfDistinguisher`, `lengthPrependedQuery`,
  `lengthPrependedToPrfDistinguisher`, `restrictLengthDistinguisher`: certified function-oracle PRF
  reductions.
* `macSigningPairOracleOn`, `macSufCmaGameOn`, `MACSUFCMAOn`, `MACEUFCMAOn`,
  `lengthPrependedMacToPrfDistinguisher`, `cbcExtensionForger`, `cbcFixedBlockMAC`,
  `cbcFixedBlockMacToPrfDistinguisher`, `lengthPrependedBlockMAC`: domain-restricted and
  `MACScheme` adaptive chosen-message security games, certified reductions, and extension forger.

## Main results

* `cbcMacWord_eq_nil_of_not_dvd`, `cbcMacFamily_eq_nil_of_not_dvd`,
  `lengthPrependedCbcMacWord_eq_nil_of_not_dvd`, `lengthPrependedCbcMacFamily_eq_nil_of_not_dvd`:
  unaligned words fail closed to `[]`.
* `cbcMacWord_append_block`: one-step chaining on aligned words.
* `cbcMacFamily_append_congr`: appending a common suffix to aligned messages preserves equal tags.

* `computableInPolyTime_cbcMacFamily`, `computableInPolyTime_lengthPrependedCbcMacFamily`,
  `ofFn_blockCountBlock`: polynomial-time evaluation and exact bit-level agreement with
  `blockCountBlock`.
* `isQueryBounded_cbcMacQueries`, `isQueryBounded_cbcMacToPrfDistinguisher`,
  `isOraclePPT_cbcMacToPrfDistinguisher`, `advantage_cbcMac_le`,
  `PseudorandomFunction.prefixFreePRF_cbcMac`, `PseudorandomFunction.prfOver_cbcMac`: query-blowup
  certificates, certified reduction, concrete advantage bound, and asymptotic prefix-free /
  fixed-block PRF security for basic CBC-MAC ([BonehShoup2023], Theorem 6.3, pp. 226–229).
* `isQueryBounded_lengthPrependedToPrfDistinguisher`,
  `isOraclePPT_lengthPrependedToPrfDistinguisher`, `advantage_lengthPrependedCbcMac_le`,
  `PseudorandomFunction.prfOn_lengthPrependedCbcMac`,
  `PseudorandomFunction.prfOver_lengthPrependedCbcMac`: query-blowup and certified reduction,
  concrete advantage bound, and variable-length / fixed-block PRF security for length-prepended
  CBC-MAC ([BonehShoup2023], Theorems 6.3 and 6.8, pp. 226–229 and 235–236).
* `isQueryBounded_restrictLengthDistinguisher`, `isOraclePPT_restrictLengthDistinguisher`:
  query preservation and oracle-PPT certificates for `restrictLengthDistinguisher`.
* `eval_macSufCmaGameOn_eq_macEufCmaGameOn`, `macSufCmaOn_iff_macEufCmaOn`,
  `succProbability_macSufCmaGameOn_le`,
  `PseudorandomFunctionOn.macSufCmaOn`, `isOraclePPT_lengthPrependedMacToPrfDistinguisher`,
  `succProbability_macSufCmaGameOn_lengthPrependedCbcMac_le`,
  `PseudorandomFunction.macSufCmaOn_lengthPrependedCbcMac`: certified forger-to-PRF reductions,
  concrete forgery bounds, and adaptive `MACSUFCMAOn` security on variable-length whole-block
  messages ([BonehShoup2023], Theorems 6.2, 6.3, and 6.8).
* `isOraclePPT_cbcExtensionForger`, `eval_macSufCmaGameOn_cbcMacFamily_cbcExtensionForger`,
  `not_macSufCmaOn_cbcMacFamily`, `not_prfOn_cbcMacFamily`: CBC-MAC length-extension step for
  #5801 after [BonehShoup2023], Section 6.4.3 (pp. 230–231), on
  `nonemptyBlockWordValid id (fun _ => 2)`.
* `isQueryBounded_cbcFixedBlockMacToPrfDistinguisher`,
  `isOraclePPT_cbcFixedBlockMacToPrfDistinguisher`,
  `succProbability_sufCmaGame_cbcFixedBlockMAC_le`,
  `PseudorandomFunction.sufCma_cbcFixedBlockMAC`,
  `PseudorandomFunction.sufCma_lengthPrependedBlockMAC`: `MACScheme` `SUFCMA` corollaries.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.4.1 (Attack Game 4.2 and Definition 4.2, pp. 132–133),
  Section 4.6.1 (Definition 4.5, p. 152), Section 6.1 (Attack Game 6.1 and Definition 6.2,
  pp. 218-219), Section 6.3 (pp. 223-225: construction p. 223, Theorem 6.2 statement p. 224,
  proof pp. 224-225), Section 6.4.1 (Figure 6.3a and Theorem 6.3,
  pp. 226–229), Section 6.4.3 (pp. 230–231), and Sections 6.6–6.6.1 (Theorem 6.8 and Method 1,
  pp. 235–236).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open Cslib.Crypto.PRF (boundedBlockWordValid nonemptyBlockWordValid
  boundedBlockWordValid_spec computableInPolyTime_boundedBlockWordValid
  computableInPolyTime_nonemptyBlockWordValid nonemptyBlockWordValid_spec
  boundedBlockWordValid_blockCount_le nonemptyBlockWordValid_of_length_eq)
open scoped NNReal ENNReal

/-! ### Section 1: Word-Level Basic and Length-Prepended CBC-MAC -/

/-- Word-level basic CBC-MAC ([BonehShoup2023], Section 6.4.1, Figure 6.3a, printed p. 226):
on block-aligned inputs (`n ∣ msg.length`), starting from the `n`-bit zero block
`List.replicate n false`, XOR the chaining block with each `n`-bit block of `msg` and apply
`family key` truncated to `n` bits; unaligned inputs (`msg.length % n ≠ 0`) fail closed to `[]`.
Truncating step outputs keeps the chaining state bounded on all inputs while leaving `n`-bit
block evaluations unchanged. -/
@[expose]
def cbcMacWord (family : List Bool → List Bool → List Bool) (n : ℕ)
    (key msg : List Bool) : List Bool :=
  if msg.length % n == 0 then
    (BitString.listRows (msg.length / n) n msg).foldl
      (fun state block => (family key (List.zipWith xor state block)).take n)
      (List.replicate n false)
  else
    []

/-- Unaligned inputs (`¬ n ∣ msg.length`) fail closed to `[]` under `cbcMacWord`. -/
theorem cbcMacWord_eq_nil_of_not_dvd (family : List Bool → List Bool → List Bool) {n : ℕ}
    (key : List Bool) {msg : List Bool} (hmsg : ¬ n ∣ msg.length) :
    cbcMacWord family n key msg = [] := by
  have hmod : (msg.length % n == 0) = false :=
    beq_false_of_ne (mt Nat.dvd_of_mod_eq_zero hmsg)
  simp only [cbcMacWord, hmod, Bool.false_eq_true, ↓reduceIte]

/-- Appending one full block to an aligned word advances the CBC-MAC state by one step.
In particular, equal tags stay equal after appending the same block, the CBC-MAC extension
property used in [BonehShoup2023], v0.6, §7.2.2, printed p. 258. -/
theorem cbcMacWord_append_block (family : List Bool → List Bool → List Bool) {n : ℕ}
    (hn : 0 < n) (key : List Bool) {msg block : List Bool} (hmsg : n ∣ msg.length)
    (hblock : block.length = n) :
    cbcMacWord family n key (msg ++ block) =
      (family key (List.zipWith xor (cbcMacWord family n key msg) block)).take n := by
  have halign : n ∣ (msg ++ block).length := by
    rw [List.length_append, hblock]
    exact dvd_add hmsg (dvd_refl n)
  have hrow : BitString.listRows (block.length / n) n block = [block] := by
    simpa only [List.length_singleton, List.flatten_singleton, hblock, Nat.div_self hn] using
      BitString.listRows_flatten [block] fun _ hm => (List.mem_singleton.mp hm) ▸ hblock
  simp only [cbcMacWord, Nat.mod_eq_zero_of_dvd hmsg, Nat.mod_eq_zero_of_dvd halign,
    beq_self_eq_true, ↓reduceIte, BitString.listRows_append_aligned hmsg, hrow,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Keyed-family presentation of basic CBC-MAC at block width `key.length`. -/
@[expose]
def cbcMacFamily (family : List Bool → List Bool → List Bool) (key msg : List Bool) : List Bool :=
  cbcMacWord family key.length key msg

/-- Unaligned inputs (`¬ key.length ∣ msg.length`) fail closed to `[]` under `cbcMacFamily`. -/
theorem cbcMacFamily_eq_nil_of_not_dvd (family : List Bool → List Bool → List Bool)
    (key : List Bool) {msg : List Bool} (hmsg : ¬ key.length ∣ msg.length) :
    cbcMacFamily family key msg = [] :=
  cbcMacWord_eq_nil_of_not_dvd family key hmsg

/-- Equal CBC-MAC tags on aligned messages remain equal after appending any common suffix. -/
theorem cbcMacFamily_append_congr (family : List Bool → List Bool → List Bool)
    {key left right suffix : List Bool} (hLeft : key.length ∣ left.length)
    (hRight : key.length ∣ right.length)
    (hEq : cbcMacFamily family key left = cbcMacFamily family key right) :
    cbcMacFamily family key (left ++ suffix) = cbcMacFamily family key (right ++ suffix) := by
  by_cases hSuf : key.length ∣ suffix.length
  · have hL : key.length ∣ (left ++ suffix).length := by
      rw [List.length_append]
      exact dvd_add hLeft hSuf
    have hR : key.length ∣ (right ++ suffix).length := by
      rw [List.length_append]
      exact dvd_add hRight hSuf
    simp only [cbcMacFamily, cbcMacWord, Nat.mod_eq_zero_of_dvd hLeft,
      Nat.mod_eq_zero_of_dvd hRight, Nat.mod_eq_zero_of_dvd hL, Nat.mod_eq_zero_of_dvd hR,
      beq_self_eq_true, ↓reduceIte] at hEq ⊢
    rw [BitString.listRows_append_aligned hLeft, BitString.listRows_append_aligned hRight,
      List.foldl_append, List.foldl_append, hEq]
  · have hL : ¬ key.length ∣ (left ++ suffix).length := by
      rwa [List.length_append, Nat.dvd_add_right hLeft]
    have hR : ¬ key.length ∣ (right ++ suffix).length := by
      rwa [List.length_append, Nat.dvd_add_right hRight]
    rw [cbcMacFamily_eq_nil_of_not_dvd family key hL,
      cbcMacFamily_eq_nil_of_not_dvd family key hR]

/-- Word-level length-prepended CBC-MAC ([BonehShoup2023], Section 6.6.1, Method 1,
printed p. 235): prepend the `n`-bit binary block count `msg.length / n` and evaluate
`cbcMacWord`. Unaligned inputs (`msg.length % n ≠ 0`) fail closed to `[]`. -/
@[expose]
def lengthPrependedCbcMacWord (family : List Bool → List Bool → List Bool) (n : ℕ)
    (key msg : List Bool) : List Bool :=
  cbcMacWord family n key (prependLengthWord n msg)

/-- Unaligned inputs (`¬ n ∣ msg.length`) fail closed to `[]` under
`lengthPrependedCbcMacWord`. -/
theorem lengthPrependedCbcMacWord_eq_nil_of_not_dvd (family : List Bool → List Bool → List Bool)
    {n : ℕ} (key : List Bool) {msg : List Bool} (hmsg : ¬ n ∣ msg.length) :
    lengthPrependedCbcMacWord family n key msg = [] := by
  refine cbcMacWord_eq_nil_of_not_dvd family key ?_
  rwa [prependLengthWord, List.length_append, BitString.length_lowBits,
    Nat.dvd_add_right (dvd_refl n)]

/-- Keyed-family presentation of length-prepended CBC-MAC at block width `key.length`. -/
@[expose]
def lengthPrependedCbcMacFamily (family : List Bool → List Bool → List Bool)
    (key msg : List Bool) : List Bool :=
  lengthPrependedCbcMacWord family key.length key msg

/-- Unaligned inputs (`¬ key.length ∣ msg.length`) fail closed to `[]` under
`lengthPrependedCbcMacFamily`. -/
theorem lengthPrependedCbcMacFamily_eq_nil_of_not_dvd (family : List Bool → List Bool → List Bool)
    (key : List Bool) {msg : List Bool} (hmsg : ¬ key.length ∣ msg.length) :
    lengthPrependedCbcMacFamily family key msg = [] :=
  lengthPrependedCbcMacWord_eq_nil_of_not_dvd family key hmsg

private theorem foldl_cbcStep_length {g : List Bool → List Bool} {n : ℕ}
    (hg : ∀ x : List Bool, x.length = n → (g x).length = n)
    {state : List Bool} (hstate : state.length = n) {ms : List (List Bool)}
    (hms : ∀ m ∈ ms, m.length = n) :
    (ms.foldl (fun s b => (g (List.zipWith xor s b)).take n) state).length = n := by
  induction ms generalizing state with
  | nil => exact hstate
  | cons m ms ih =>
    have hgLen := hg (List.zipWith xor state m) (by simp [hstate, hms m List.mem_cons_self])
    exact ih (by simp [hgLen]) fun b hb => hms b (List.mem_cons_of_mem _ hb)

/-- When `family key` maps `n`-bit blocks to `n`-bit blocks, `cbcMacWord` outputs `n` bits on every
block-aligned message (`n ∣ msg.length`). -/
theorem length_cbcMacWord {family : List Bool → List Bool → List Bool} {n : ℕ} {key : List Bool}
    (hlen : ∀ x : List Bool, x.length = n → (family key x).length = n) (msg : List Bool)
    (hmsg : n ∣ msg.length) :
    (cbcMacWord family n key msg).length = n := by
  simp only [cbcMacWord, Nat.mod_eq_zero_of_dvd hmsg, beq_self_eq_true, ↓reduceIte]
  exact foldl_cbcStep_length hlen List.length_replicate
    (fun _ hm => BitString.length_of_mem_listRows hm)

/-- When `family` is length-preserving, `cbcMacFamily family key msg` has `key.length` bits on
every block-aligned message (`key.length ∣ msg.length`). -/
theorem length_cbcMacFamily {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (key msg : List Bool) (hmsg : key.length ∣ msg.length) :
    (cbcMacFamily family key msg).length = key.length :=
  length_cbcMacWord (hlen key) msg hmsg

/-- When `family key` maps `n`-bit blocks to `n`-bit blocks, `lengthPrependedCbcMacWord` outputs `n`
bits on every block-aligned message (`n ∣ msg.length`). -/
theorem length_lengthPrependedCbcMacWord {family : List Bool → List Bool → List Bool} {n : ℕ}
    {key : List Bool} (hlen : ∀ x : List Bool, x.length = n → (family key x).length = n)
    (msg : List Bool) (hmsg : n ∣ msg.length) :
    (lengthPrependedCbcMacWord family n key msg).length = n :=
  length_cbcMacWord hlen (prependLengthWord n msg) (by
    rw [prependLengthWord, List.length_append, BitString.length_lowBits]
    exact dvd_add (dvd_refl n) hmsg)

/-- When `family` is length-preserving, `lengthPrependedCbcMacFamily family key msg` has
`key.length` bits on every block-aligned message (`key.length ∣ msg.length`). -/
theorem length_lengthPrependedCbcMacFamily {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (key msg : List Bool) (hmsg : key.length ∣ msg.length) :
    (lengthPrependedCbcMacFamily family key msg).length = key.length :=
  length_lengthPrependedCbcMacWord (hlen key) msg hmsg

@[local fun_prop]
private theorem computableInPolyTime_cbcMacWord_with
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {width : α → ℕ} {key msg : α → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hkey : ComputableInPolyTime key input encBits)
    (hmsg : ComputableInPolyTime msg input encBits) :
    ComputableInPolyTime (fun a => cbcMacWord family (width a) (key a) (msg a))
      input encBits := by
  have hfold : ComputableInPolyTime
      (fun a => (BitString.listRows ((msg a).length / width a) (width a) (msg a)).foldl
        (fun state block => (family (key a) (List.zipWith xor state block)).take (width a))
        (List.replicate (width a) false)) input encBits :=
    ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encBits) (encL := encList encBits) (encP := encProd encUnary encBits)
      (encB := encBits)
      (par := fun a => (width a, key a))
      (list := fun a => BitString.listRows ((msg a).length / width a) (width a) (msg a))
      (init := fun a => List.replicate (width a) false)
      (step := fun wk state block => (family wk.2 (List.zipWith xor state block)).take wk.1)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (growth := fun a => width a) hwidth.polyBounded
      (fun a state block _ => by
        simp only [encBits_apply]
        exact (List.length_take_le _ _).trans (Nat.le_add_left _ _))
  realize_ppt [cbcMacWord]

/-- `cbcMacFamily family` is computable in deterministic polynomial time whenever `family` is. -/
theorem computableInPolyTime_cbcMacFamily
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × List Bool => cbcMacFamily family p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [cbcMacFamily]

/-- `lengthPrependedCbcMacFamily family` is computable in deterministic polynomial time whenever
`family` is. -/
theorem computableInPolyTime_lengthPrependedCbcMacFamily
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => lengthPrependedCbcMacFamily family p.1 p.2)
      (encProd encBits encBits) encBits := by
  realize_ppt [lengthPrependedCbcMacFamily, lengthPrependedCbcMacWord, prependLengthWord]

/-- The `n`-bit block `blockCountBlock h k` flattens to `BitString.lowBits n k.val`. -/
theorem ofFn_blockCountBlock {n L : ℕ} (h : L < 2 ^ n) (k : Fin (L + 1)) :
    List.ofFn (blockCountBlock h k) = BitString.lowBits n k.val := by
  have hsymm : blockCountBlock h k = fun i : Fin n => k.val.testBit i.val := by
    apply (BitString.equivFin n).injective
    rw [blockCountBlock, Equiv.apply_symm_apply]
    exact Fin.ext (BitString.val_equivFin_testBit (k.isLt.trans_le h)).symm
  rw [hsymm, BitString.lowBits_eq_ofFn]

private theorem foldl_cbcStep_map_ofFn {n : ℕ} {f : List Bool → List Bool}
    {g : BitString n → BitString n}
    (hfg : ∀ x : BitString n, (f (List.ofFn x)).take n = List.ofFn (g x))
    (iv : BitString n) (bs : List (BitString n)) :
    (bs.map List.ofFn).foldl (fun state block => (f (List.zipWith xor state block)).take n)
      (List.ofFn iv) = List.ofFn (cbcMacBlocks g iv bs) := by
  induction bs generalizing iv with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.foldl_cons, ← BitString.ofFn_add, hfg, cbcMacBlocks_cons]
    exact ih (g (iv + b))

private theorem cbcMacWord_eq_ofFn_cbcMacBlocks {n : ℕ} {f : List Bool → List Bool}
    {g : BitString n → BitString n}
    (hfg : ∀ x : BitString n, (f (List.ofFn x)).take n = List.ofFn (g x))
    {msg : List Bool} (hmsg : n ∣ msg.length) :
    cbcMacWord (fun _ => f) n [] msg =
      List.ofFn (cbcMacBlocks g 0 (BitString.toBlocks n msg)) := by
  have hzero : List.replicate n false = List.ofFn (0 : BitString n) := by
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp [OfNat.ofNat, Zero.zero]
  simp only [cbcMacWord, Nat.mod_eq_zero_of_dvd hmsg, beq_self_eq_true, ↓reduceIte,
    BitString.listRows_eq_map_ofFn_toBlocks, hzero]
  exact foldl_cbcStep_map_ofFn hfg 0 _

/-! ### Section 3: Typed Codec Bridge to `CBCOracleSpec` -/

private def encodeBlockList {n : ℕ} (bs : List (BitString n)) : List Bool :=
  bs.flatMap List.ofFn

private theorem length_encodeBlockList {n : ℕ} (bs : List (BitString n)) :
    (encodeBlockList bs).length = bs.length * n := by
  simp [encodeBlockList, List.length_flatMap]

private theorem cbcInputBlocks_injective {n ℓ : ℕ} :
    Function.Injective (cbcInputBlocks (n := n) (ℓ := ℓ)) := by
  rintro ⟨k, f⟩ ⟨k', f'⟩ h
  obtain rfl : k = k' := Fin.ext <| by
    simpa only [length_cbcInputBlocks, Nat.add_right_cancel_iff] using congrArg List.length h
  exact congrArg (Sigma.mk k) (List.ofFn_injective h)

private def decodeCBCWord (n ℓ : ℕ) (w : List Bool) : Option (CBCInput n ℓ) :=
  let blocks := BitString.toBlocks n w
  if h : blocks.length - 1 < ℓ ∧ 0 < blocks.length ∧ w.length = blocks.length * n then
    some ⟨⟨blocks.length - 1, h.1⟩, fun i => blocks[i.val]'(i.isLt.trans_le (by
      have := h.2.1
      dsimp only
      omega))⟩
  else
    none

private theorem cbcInputBlocks_mk {n ℓ : ℕ} (blocks : List (BitString n))
    (h1 : blocks.length - 1 < ℓ) (h2 : 0 < blocks.length) :
    cbcInputBlocks (⟨⟨blocks.length - 1, h1⟩,
      fun i => blocks[i.val]'(i.isLt.trans_le (Nat.sub_add_cancel h2).le)⟩ : CBCInput n ℓ) =
        blocks :=
  List.ext_getElem (by
      rw [length_cbcInputBlocks]
      exact Nat.sub_add_cancel h2)
    fun _ _ _ => by simp only [cbcInputBlocks, List.getElem_ofFn]

/-- Word-to-typed codec identifying `nonemptyBlockWordValid id (fun _ => ℓ) n` word queries
(`0 < n`) with `CBCInput n ℓ` and `n`-bit replies. -/
def cbcInputCodec (n ℓ : ℕ) (hn : 0 < n) : OracleCodec Unit (CBCInput n ℓ) (CBCOracleSpec n ℓ) where
  encodeQuery q := ((), encodeBlockList (cbcInputBlocks q))
  decodeQuery req := decodeCBCWord n ℓ req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ q
    constructor
    · intro hdec
      unfold decodeCBCWord at hdec
      dsimp only at hdec
      split_ifs at hdec with h
      obtain rfl := Option.some.inj hdec.symm
      refine Prod.ext rfl ?_
      rw [cbcInputBlocks_mk _ h.1 h.2.1, encodeBlockList,
        BitString.flatMap_ofFn_toBlocks ⟨_, h.2.2.trans (Nat.mul_comm _ _)⟩]
    · intro henc
      rcases Prod.mk.inj henc with ⟨-, rfl⟩
      rcases q with ⟨k, f⟩
      let bs := cbcInputBlocks ⟨k, f⟩
      have hpad : BitString.toBlocks n (encodeBlockList bs) = bs :=
        BitString.toBlocks_flatMap_ofFn hn bs
      have hcond :
          (BitString.toBlocks n (encodeBlockList bs)).length - 1 < ℓ ∧
          0 < (BitString.toBlocks n (encodeBlockList bs)).length ∧
          (encodeBlockList bs).length =
            (BitString.toBlocks n (encodeBlockList bs)).length * n := by
        rw [hpad, length_encodeBlockList, length_cbcInputBlocks]
        exact ⟨by omega, Nat.succ_pos k.val, rfl⟩
      change decodeCBCWord n ℓ (encodeBlockList bs) = some ⟨k, f⟩
      unfold decodeCBCWord
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond), Option.some.injEq]
      exact cbcInputBlocks_injective ((cbcInputBlocks_mk _ hcond.1 hcond.2.1).trans hpad)
  encodeReply _ := ⟨List.ofFn, List.ofFn_injective⟩

private theorem cbcBlockValid_eq_isSome_cbcInputCodec {ℓ : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (query : List Bool) :
    nonemptyBlockWordValid id ℓ n query =
      ((cbcInputCodec n (ℓ n) hn).decodeQuery ((), query)).isSome := by
  rw [Bool.eq_iff_iff]
  dsimp only [cbcInputCodec, decodeCBCWord]
  split_ifs with h
  · exact iff_of_true (by
      rw [nonemptyBlockWordValid_spec, id_eq, h.2.2]
      exact ⟨Nat.mul_pos h.2.1 hn, Nat.dvd_of_mod_eq_zero (Nat.mul_mod_left _ _),
        Nat.mul_le_mul_right n (by omega)⟩) rfl
  · refine iff_of_false (fun hv => h ?_) Bool.false_ne_true
    obtain ⟨hpos, halign, _⟩ := nonemptyBlockWordValid_spec.mp hv
    simp only [BitString.length_toBlocks]
    have hdivPos : 0 < query.length / n := Nat.div_pos (Nat.le_of_dvd hpos halign) hn
    have hdivLe := boundedBlockWordValid_blockCount_le (Bool.and_eq_true_iff.mp hv).2
    simp only [id_eq] at hdivLe
    exact ⟨by omega, hdivPos, (Nat.div_mul_cancel halign).symm⟩

private noncomputable def probCbcQueryRun {α : Type} {n ℓ : ℕ}
    (o : CBCInput n ℓ → BitString n) :
    ProbOracleComp (CBCOracleSpec n ℓ) α → PMF (α × List (CBCInput n ℓ))
  | .pure a => PMF.pure (a, [])
  | .liftBind (.inl k) cont =>
    (ProbComp.unifOracle k).bind fun c => probCbcQueryRun o (cont c)
  | .liftBind (.inr q) cont =>
    (probCbcQueryRun o (cont (o q))).map fun (a, qs) => (a, q :: qs)

private theorem cbcQueryRun_fixCoins_mem_support {α : Type} {n ℓ : ℕ}
    (o : CBCInput n ℓ → BitString n) :
    ∀ (P : ProbOracleComp (CBCOracleSpec n ℓ) α) (ω : ProbOracleComp.Coins P),
      ω ∈ (ProbOracleComp.coinLaw P).support →
      cbcQueryRun o (ProbOracleComp.fixCoins P ω) ∈ (probCbcQueryRun o P).support
  | .pure a, _, _ => by simp [ProbOracleComp.fixCoins, probCbcQueryRun]
  | .liftBind (.inl k) cont, ⟨c, ω'⟩, hω => by
    let p : Σ i : Fin (k + 1), ProbOracleComp.Coins (cont i) := ⟨c, ω'⟩
    have hmem : p ∈ ((ProbComp.unifOracle k).bind fun c =>
        (ProbOracleComp.coinLaw (cont c)).map fun ω => ⟨c, ω⟩).support := by
      rwa [← ProbOracleComp.coinLaw_liftBind_inl]
    supp_cases hmem with ⟨c', hc', ω₀, hω₀, heq⟩
    rcases Sigma.mk.inj_iff.mp heq.symm with ⟨rfl, heq'⟩
    cases eq_of_heq heq'.symm
    exact (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨c, hc', cbcQueryRun_fixCoins_mem_support o (cont c) ω' hω₀⟩
  | .liftBind (.inr q) cont, f, hω => by
    rw [PMF.mem_support_iff, ProbOracleComp.coinLaw_liftBind_inr] at hω
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, cbcQueryRun_fixCoins_mem_support o (cont (o q))
      (f (o q)) ((PMF.mem_support_pi_iff _ _).mp ((PMF.mem_support_iff _ _).mpr hω) (o q)), rfl⟩

private def cbcOracleWord {n ℓ : ℕ} (hn : 0 < n) (o : CBCInput n ℓ → BitString n)
    (w : List Bool) : List Bool :=
  match (cbcInputCodec n ℓ hn).decodeQuery ((), w) with
  | some q => List.ofFn (o q)
  | none => []

private theorem exists_wordQueryRunDist_of_probCbcQueryRun {α : Type} {n ℓ : ℕ}
    (hn : 0 < n) (o : CBCInput n ℓ → BitString n) :
    ∀ (program : FunctionOracleComp Unit α) {out : α × List (CBCInput n ℓ)},
      out ∈ (probCbcQueryRun o ((cbcInputCodec n ℓ hn).adapt program)).support →
      ∃ result ∈ (wordQueryRunDist (cbcOracleWord hn o) program).support,
        ∀ q ∈ out.2, ((cbcInputCodec n ℓ hn).encodeQuery q).2 ∈ result.2
  | .pure a, _, hout => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hout
    exact ⟨(a, []), by simp [wordQueryRunDist], fun _ hq => by cases hq⟩
  | .liftBind (.inl k) cont, _, hout => by
    obtain ⟨c, hc, hcont⟩ := (PMF.mem_support_bind_iff _ _ _).mp hout
    obtain ⟨res, hres, hsub⟩ :=
      exists_wordQueryRunDist_of_probCbcQueryRun hn o (cont c) hcont
    exact ⟨res, (PMF.mem_support_bind_iff _ _ _).mpr ⟨c, hc, hres⟩, hsub⟩
  | .liftBind (.inr ((), w)) cont, _, hout => by
    change _ ∈ (probCbcQueryRun o
      ((cbcInputCodec n ℓ hn).adapt (ProbOracleComp.query ((), w) >>= cont))).support at hout
    rw [OracleCodec.adapt_bind, OracleCodec.adapt_query] at hout
    cases hdec : (cbcInputCodec n ℓ hn).decodeQuery ((), w) with
    | none =>
      rw [OracleCodec.functionOracle_of_decodeQuery_eq_none _ _ hdec, pure_bind] at hout
      obtain ⟨⟨a, log⟩, hres, hsub⟩ :=
        exists_wordQueryRunDist_of_probCbcQueryRun hn o (cont []) hout
      exact ⟨(a, w :: log), by
        simp only [wordQueryRunDist, cbcOracleWord, hdec, PMF.mem_support_map_iff]
        exact ⟨(a, log), hres, rfl⟩, fun q hq => List.mem_cons_of_mem w (hsub q hq)⟩
    | some q₀ =>
      have henc : ((cbcInputCodec n ℓ hn).encodeQuery q₀).2 = w :=
        congrArg Prod.snd (((cbcInputCodec n ℓ hn).decodeQuery_eq_some_iff ((), w) q₀).mp hdec)
      rw [show ((cbcInputCodec n ℓ hn).functionOracle ProbOracleComp.query ((), w) >>= fun y =>
            (cbcInputCodec n ℓ hn).adapt (cont y)) =
          .liftBind (.inr q₀) (fun y => (cbcInputCodec n ℓ hn).adapt (cont (List.ofFn y))) by
        rw [OracleCodec.functionOracle, hdec]
        simp only [cbcInputCodec, ProbOracleComp.query, OracleComp.query, map_eq_bind_pure_comp,
          Function.comp_def, Function.Embedding.coeFn_mk, bind_assoc, pure_bind]
        rfl] at hout
      obtain ⟨⟨a', qs⟩, hcont, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
      obtain ⟨⟨a, log⟩, hres, hsub⟩ :=
        exists_wordQueryRunDist_of_probCbcQueryRun hn o (cont (List.ofFn (o q₀))) hcont
      refine ⟨(a, w :: log), ?_, fun q hq => (List.mem_cons.mp hq).elim
        (fun h => h ▸ henc ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem w (hsub q h))⟩
      simp only [wordQueryRunDist, cbcOracleWord, hdec, PMF.mem_support_map_iff]
      exact ⟨(a, log), hres, rfl⟩

private theorem cbcQueryRun_length_le_of_isQueryBounded {n ℓ q : ℕ}
    (o : CBCInput n ℓ → BitString n) {tree : OracleComp (CBCOracleSpec n ℓ) Bool}
    (hq : tree.IsQueryBounded q) :
    (cbcQueryRun o tree).2.length ≤ q := by
  unfold OracleComp.IsQueryBounded at hq
  induction hq with
  | pure a k => simp
  | liftBind x cont k _ ih =>
    rw [cbcQueryRun_query_bind, List.length_cons]
    have htail := ih (o x)
    omega

private theorem cbcAdmissible_fixCoins_adapt {ℓ : ℕ → ℕ} {n Q : ℕ} (hn : 0 < n)
    {program : FunctionOracleComp Unit Bool} (hQ : program.IsQueryBounded Q)
    (hpf : IsPrefixFreeOn (nonemptyBlockWordValid id ℓ n) n program)
    {ω : ProbOracleComp.Coins ((cbcInputCodec n (ℓ n) hn).adapt program)}
    (hω : ω ∈ (ProbOracleComp.coinLaw ((cbcInputCodec n (ℓ n) hn).adapt program)).support) :
    CBCAdmissible Q
      (ProbOracleComp.fixCoins ((cbcInputCodec n (ℓ n) hn).adapt program) ω) := fun o => by
  refine ⟨?_, cbcQueryRun_length_le_of_isQueryBounded o
    (ProbOracleComp.isQueryBounded_fixCoins (OracleCodec.isQueryBounded_adapt _ hQ) ω)⟩
  obtain ⟨res, hres, hsub⟩ := exists_wordQueryRunDist_of_probCbcQueryRun hn o program
    (cbcQueryRun_fixCoins_mem_support o _ ω hω)
  have horacle (w : List Bool) :
      (nonemptyBlockWordValid id ℓ n w = false → cbcOracleWord hn o w = []) ∧
      (nonemptyBlockWordValid id ℓ n w = true → (cbcOracleWord hn o w).length = n) := by
    rw [cbcBlockValid_eq_isSome_cbcInputCodec hn, cbcOracleWord]
    cases (cbcInputCodec n (ℓ n) hn).decodeQuery ((), w) <;> simp
  have hvalid (z : CBCInput n (ℓ n)) :
      nonemptyBlockWordValid id ℓ n ((cbcInputCodec n (ℓ n) hn).encodeQuery z).2 = true := by
    rw [cbcBlockValid_eq_isSome_cbcInputCodec hn]
    exact congrArg Option.isSome ((cbcInputCodec n (ℓ n) hn).decodeQuery_encodeQuery z)
  intro x hx y hy hxy hpre
  exact hpf (cbcOracleWord hn o) (fun w => (horacle w).1) (fun w => (horacle w).2) res hres
    _ (hsub x hx) (hvalid x) _ (hsub y hy) (hvalid y)
    (fun heq => hxy ((cbcInputCodec n (ℓ n) hn).encodeQuery_injective (Prod.ext rfl heq)))
    (hpre.flatMap List.ofFn)

/-! ### Section 4: Certified PRF Reductions and Concrete & Asymptotic PRF Security -/

/-- One CBC-MAC oracle query step: XOR the `n`-bit chaining block `state` with the next message
block, query the external block-function oracle, and truncate the reply to `n` bits. -/
def cbcMacStep (n : ℕ) :
    List (List Bool) × List Bool → FunctionOracleComp Unit (List (List Bool) × List Bool)
  | (blocks, state) =>
    (fun tag => (blocks.tail, tag)) <$>
      (List.take n <$>
        ProbOracleComp.query ((), List.zipWith xor state (blocks.headD [])))

/-- Compute `cbcMacWord` of `msg` from a function oracle using one `n`-truncated oracle query per
`n`-bit block of `msg`, starting from `List.replicate n false`, and failing closed to `pure []`
on unaligned inputs (`msg.length % n ≠ 0`). -/
def cbcMacQueries (n : ℕ) (msg : List Bool) : FunctionOracleComp Unit (List Bool) :=
  if msg.length % n == 0 then
    let blocks := BitString.listRows (msg.length / n) n msg
    Prod.snd <$>
      OracleComp.iterate blocks.length (cbcMacStep n) (blocks, List.replicate n false)
  else
    pure []

/-- Against any deterministic oracle `g`, `cbcMacQueries n msg` computes `cbcMacWord` for `g`. -/
theorem run_cbcMacQueries {n : ℕ} (g : List Bool → List Bool) (msg : List Bool) :
    (cbcMacQueries n msg).run (fun request => pure (g request.2)) =
      pure (cbcMacWord (fun _ x => g x) n [] msg) := by
  have hloop (xs : List (List Bool)) (state : List Bool) :
      ProbOracleComp.run (OracleComp.iterate xs.length (cbcMacStep n) (xs, state))
        (fun request => pure (g request.2)) =
      pure ([], xs.foldl (fun s b => (g (List.zipWith xor s b)).take n) state) := by
    induction xs generalizing state with
    | nil => rfl
    | cons m xs ih =>
      rw [List.length_cons, OracleComp.iterate_succ_bind, ProbOracleComp.run_bind]
      simp only [cbcMacStep, List.headD_cons, List.tail_cons, ProbOracleComp.run_map,
        ProbOracleComp.run_query, map_pure, pure_bind, List.foldl_cons]
      exact ih _
  unfold cbcMacQueries cbcMacWord
  split_ifs
  · rw [ProbOracleComp.run_map, hloop, map_pure]
  · rfl

private theorem isOraclePPTOn_cbcMacQueries :
    IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBits
      (fun (n, msg) => cbcMacQueries n msg) := by
  let EState := encProd (encList encBits) encBits
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
    (stateEncoding := EState)
    (initial := fun a : ℕ × List Bool =>
      (BitString.listRows (a.2.length / a.1) a.1 a.2, List.replicate a.1 false))
    (count := fun a => (BitString.listRows (a.2.length / a.1) a.1 a.2).length)
    (step := fun a state => cbcMacStep a.1 state)
    (by realize_ppt) (by realize_ppt) (by realize_ppt [cbcMacStep]) (growth := fun a => a.1)
    (ComputableInPolyTime.fst encUnary encBits).polyBounded
    (fun a (blocks, state) next hnext => by
      supp_cases hnext [cbcMacStep] with ⟨tag, ⟨raw, -, rfl⟩, rfl⟩
      have htailLen : (encList encBits blocks.tail).length ≤ (encList encBits blocks).length :=
        ((List.tail_sublist blocks).flatMap (delimit ∘ encBits)).length_le
      have htake := List.length_take_le a.1 raw
      simp only [EState, length_encProd, encBits_apply]
      omega)
  have hbody := IsOraclePPTOn.map hloop (f := Prod.snd) (by realize_ppt)
  realize_ppt [cbcMacQueries]

/-- Answer a word request to basic CBC-MAC on `nonemptyBlockWordValid id ℓ n`: valid nonempty
bounded
whole-block messages are evaluated block-by-block via `cbcMacQueries n`, and invalid requests
receive `[]` without querying. -/
@[expose]
def cbcMacQuery (ℓ : ℕ → ℕ) (n : ℕ) (request : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if nonemptyBlockWordValid id ℓ n request.2 then cbcMacQueries n request.2 else pure []

/-- Certified PRF reduction for basic CBC-MAC ([BonehShoup2023], Section 6.4.1, proof of Theorem
6.3, adversary `B`, printed pp. 227–228): run `adversary n aux`, answering each
`nonemptyBlockWordValid id ℓ n`
message with `cbcMacQueries n`. -/
@[expose]
def cbcMacToPrfDistinguisher (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher) :
    OracleDistinguisher := fun n aux =>
  ProbOracleComp.simulate (cbcMacQuery ℓ n) (adversary n aux)

/-- Answer a word request to length-prepended CBC-MAC on `boundedBlockWordValid id L n`: valid
whole-block
messages of at most `L n` blocks prepend `BitString.lowBits n (msg.length / n)` and run
`cbcMacQueries n`; invalid requests receive `[]` without querying. -/
@[expose]
def lengthPrependedQuery (L : ℕ → ℕ) (n : ℕ) (request : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if boundedBlockWordValid id L n request.2 then
    cbcMacQueries n (prependLengthWord n request.2)
  else
    pure []

/-- Certified PRF reduction for length-prepended CBC-MAC ([BonehShoup2023], Sections 6.4.1 and
6.6.1, Theorems 6.3 and 6.8, printed pp. 226–229 and 235–236): run `adversary n aux`, answering
each `boundedBlockWordValid id L n` message with `cbcMacQueries n (prependLengthWord n msg)`. -/
@[expose]
def lengthPrependedToPrfDistinguisher (L : ℕ → ℕ) (adversary : OracleDistinguisher) :
    OracleDistinguisher := fun n aux =>
  ProbOracleComp.simulate (lengthPrependedQuery L n) (adversary n aux)

/-- `cbcMacQueries n msg` issues at most `msg.length / n` external PRF queries. -/
theorem isQueryBounded_cbcMacQueries (n : ℕ) (msg : List Bool) :
    (cbcMacQueries n msg).IsQueryBounded (msg.length / n) := by
  unfold cbcMacQueries
  split_ifs
  · rw [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
    have hstep : ∀ s, (cbcMacStep n s).IsQueryBounded 1 := fun s => by
      simp only [cbcMacStep, ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
      exact ProbOracleComp.IsQueryBounded.query _
    simpa only [BitString.length_listRows, Nat.mul_one] using
      OracleComp.IsCostBounded.iterate hstep
        (msg.length / n) (BitString.listRows (msg.length / n) n msg, List.replicate n false)
  · exact OracleComp.IsCostBounded.pure [] (msg.length / n)

private theorem prepend_div_le_of_lpBlockValid {L : ℕ → ℕ} {n : ℕ} {msg : List Bool}
    (hv : boundedBlockWordValid id L n msg = true) :
    (prependLengthWord n msg).length / n ≤ L n + 1 := by
  rw [prependLengthWord, List.length_append, BitString.length_lowBits]
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n (L n), Nat.add_comm (L n * n) n]
  exact Nat.add_le_add_left (boundedBlockWordValid_spec.mp hv).2 n

private theorem isQueryBounded_simulate_cbcGuard {guard : List Bool → Bool}
    {prep : List Bool → List Bool} {n q bound : ℕ} {program : FunctionOracleComp Unit Bool}
    (hq : program.IsQueryBounded q)
    (hbound : ∀ msg, guard msg = true → (prep msg).length / n ≤ bound) :
    (ProbOracleComp.simulate
        (fun req : Unit × List Bool =>
          if guard req.2 then cbcMacQueries n (prep req.2) else pure [])
        program).IsQueryBounded (q * bound) := by
  refine ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => bound)
    (fun req => ?_) (hq.mul_of_le (c := bound) fun req => by cases req <;> simp)
  split_ifs with hv
  · exact (isQueryBounded_cbcMacQueries n _).mono (hbound req.2 hv)
  · exact OracleComp.IsCostBounded.pure [] bound

/-- `cbcMacToPrfDistinguisher ℓ adversary` multiplies query count by at most `ℓ n`. -/
theorem isQueryBounded_cbcMacToPrfDistinguisher (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher)
    {n q : ℕ} {aux : List Bool} (hq : (adversary n aux).IsQueryBounded q) :
    (cbcMacToPrfDistinguisher ℓ adversary n aux).IsQueryBounded (q * ℓ n) :=
  isQueryBounded_simulate_cbcGuard (prep := id) hq fun _ hv =>
    boundedBlockWordValid_blockCount_le (Bool.and_eq_true_iff.mp hv).2

/-- `lengthPrependedToPrfDistinguisher L adversary` multiplies query count by at most `L n + 1`. -/
theorem isQueryBounded_lengthPrependedToPrfDistinguisher (L : ℕ → ℕ)
    (adversary : OracleDistinguisher) {n q : ℕ} {aux : List Bool}
    (hq : (adversary n aux).IsQueryBounded q) :
    (lengthPrependedToPrfDistinguisher L adversary n aux).IsQueryBounded (q * (L n + 1)) :=
  isQueryBounded_simulate_cbcGuard hq fun _ hv => prepend_div_le_of_lpBlockValid hv

/-- `cbcMacToPrfDistinguisher ℓ adversary` is uniform strict oracle PPT whenever `ℓ` is unary
polynomial-time and `adversary` is uniform strict oracle PPT. -/
theorem isOraclePPT_cbcMacToPrfDistinguisher {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cbcMacToPrfDistinguisher ℓ adversary) := by
  unfold cbcMacToPrfDistinguisher
  simpa only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret] using
    hadversary.interpret_wordGuard (handler := cbcMacQuery ℓ)
      (computableInPolyTime_nonemptyBlockWordValid ComputableInPolyTime.id' hℓ)
      isOraclePPTOn_cbcMacQueries
      (fun _ _ => rfl)

private theorem isOraclePPTOn_cbcMacQueries_prependLengthWord :
    IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) encBits
      (fun a : ℕ × List Bool => cbcMacQueries a.1 (prependLengthWord a.1 a.2)) := by
  have := isOraclePPTOn_cbcMacQueries
  realize_ppt [prependLengthWord]

/-- `lengthPrependedToPrfDistinguisher L adversary` is uniform strict oracle PPT whenever `L` is
unary polynomial-time and `adversary` is uniform strict oracle PPT. -/
theorem isOraclePPT_lengthPrependedToPrfDistinguisher {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (lengthPrependedToPrfDistinguisher L adversary) := by
  unfold lengthPrependedToPrfDistinguisher
  simpa only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret] using
    hadversary.interpret_wordGuard (handler := lengthPrependedQuery L)
      (computableInPolyTime_boundedBlockWordValid ComputableInPolyTime.id' hL)
      isOraclePPTOn_cbcMacQueries_prependLengthWord
      (fun _ _ => rfl)

private theorem cbcMacWord_prfOracle_eq {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {n : ℕ} {key : List Bool} (hkey : key.length = n) (msg : List Bool) :
    cbcMacWord (fun _ x => prfOracle family n key x) n [] msg = cbcMacFamily family key msg := by
  suffices ∀ (ms : List (List Bool)) (state : List Bool),
      state.length = n → (∀ m ∈ ms, m.length = n) →
      ms.foldl (fun s b => (prfOracle family n key (List.zipWith xor s b)).take n) state =
        ms.foldl (fun s b => (family key (List.zipWith xor s b)).take n) state by
    rw [cbcMacFamily, hkey, cbcMacWord, cbcMacWord]
    split_ifs
    · exact this _ _ List.length_replicate fun _ hm => BitString.length_of_mem_listRows hm
    · rfl
  intro ms
  induction ms with
  | nil => exact fun _ _ _ => rfl
  | cons m ms ih =>
    intro state hstate hms
    have hxor : (List.zipWith xor state m).length = n := by
      simp [hstate, hms m List.mem_cons_self]
    have hfamLen : (family key (List.zipWith xor state m)).length = n :=
      hkey ▸ hlen key _ (hxor.trans hkey.symm)
    simp only [List.foldl_cons, prfOracle, hxor, ↓reduceIte]
    exact ih _ (by simp [hfamLen]) fun b hb => hms b (List.mem_cons_of_mem _ hb)

/-- Against `prfRealGame id family`, `cbcMacToPrfDistinguisher ℓ adversary` has the exact output law
of `prfRealGameOn (nonemptyBlockWordValid id ℓ) (cbcMacFamily family) adversary`. -/
theorem eval_prfRealGame_cbcMacToPrfDistinguisher
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGame id family (cbcMacToPrfDistinguisher ℓ adversary) n) =
      ProbComp.eval (prfRealGameOn (nonemptyBlockWordValid id ℓ) (cbcMacFamily family)
        adversary n) := by
  simp only [prfRealGame, prfRealGameOn, cbcMacToPrfDistinguisher, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_simulate]
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hkeyLen : key.length = n := BitString.length_of_mem_support_uniformList hkey
  refine congrArg (fun h => ProbComp.eval ((adversary n []).run h)) (funext fun request => ?_)
  unfold cbcMacQuery prfOracleOn
  by_cases hv : nonemptyBlockWordValid id ℓ n request.2 = true <;>
    simp [hv, run_cbcMacQueries, cbcMacWord_prfOracle_eq hlen hkeyLen]

private theorem interpret_pmf_pure_eq {Q α : Type} {spec : Q → Type} (f : (q : Q) → spec q) :
    ∀ tree : OracleComp spec α,
      OracleComp.interpret (fun q => PMF.pure (f q)) tree =
        PMF.pure (OracleComp.interpret (m := Id) f tree)
  | .pure _ => rfl
  | .liftBind q next => by
    change (OracleComp.interpret (fun q => PMF.pure (f q)) (OracleComp.query q >>= next)) = _
    rw [OracleComp.interpret_bind, OracleComp.interpret_query]
    simp only [PMF.monad_bind_eq_bind, PMF.pure_bind]
    exact interpret_pmf_pure_eq f (next (f q))

private theorem eval_table_run_eq_coinLaw_bind {Q : Type} {w : ℕ} {τ : Type*} (μ : PMF τ)
    (table : τ → Q → BitString w) (program : ProbOracleComp (fun _ : Q => BitString w) Bool) :
    (μ.bind fun t => ProbComp.eval (program.run fun q => pure (table t q))) =
      μ.bind fun t =>
        ((ProbOracleComp.coinLaw program).map (ProbOracleComp.fixCoins program)).bind fun tree =>
          PMF.pure (OracleComp.interpret (m := Id) (table t) tree) := by
  refine congrArg (μ.bind) (funext fun t => ?_)
  rw [ProbOracleComp.eval_run]
  simp only [ProbComp.eval_pure, PMF.bind_map, Function.comp_def,
    ← fun ω => interpret_pmf_pure_eq (table t) (ProbOracleComp.fixCoins program ω)]
  exact (ProbOracleComp.bind_interpret_fixCoins program (table t)).symm

private theorem advantage_le_of_abs_toReal_le (p q : Game) {δ : ℝ≥0}
    (h : |(p true).toReal - (q true).toReal| ≤ (δ : ℝ)) :
    Game.advantage p q ≤ δ := by
  rwa [← NNReal.coe_le_coe, Game.coe_advantage]

private def emptyWordCodec (w : ℕ) : OracleCodec Unit (Fin 0) (fun _ => BitString w) where
  encodeQuery := Fin.elim0
  decodeQuery _ := none
  decodeQuery_eq_some_iff _ q := q.elim0
  encodeReply := Fin.elim0

private theorem eval_prfIdealGameOn_false (outLen : ℕ → ℕ) (adversary : OracleDistinguisher)
    (n : ℕ) :
    ProbComp.eval (prfIdealGameOn (fun _ _ => false) outLen adversary n) =
      ProbComp.eval ((adversary n []).run fun _ => pure []) := by
  rw [prfIdealGameOn, eval_prfIdealGameOn_eq_eager_of_codec (valid := fun _ => false)
    (emptyWordCodec (outLen n)) (fun _ => rfl) (fun q => q.elim0)]
  refine (congrArg (PMF.bind _) (funext fun table => ?_)).trans (PMF.bind_const _ _)
  exact congrArg ProbComp.eval (OracleCodec.run_adapt _ _ _)

/-- **Concrete computational PRF bound for prefix-free CBC-MAC** ([BonehShoup2023], Section 6.4.1,
Theorem 6.3, printed pp. 226–229): for any length-preserving `family`, block-count bound `ℓ`, and
distinguisher `adversary` that at parameter `n` makes at most `Q` queries and is prefix-free on
`nonemptyBlockWordValid id ℓ n`, the domain-restricted PRF advantage of `cbcMacFamily family` is at
most the
length-preserving PRF advantage of `cbcMacToPrfDistinguisher ℓ adversary` plus
`Q ^ 2 * (ℓ n) ^ 2 / (2 * 2 ^ n)` (equation (6.7) with `|X| = 2 ^ n`). -/
theorem advantage_cbcMac_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (ℓ : ℕ → ℕ) (adversary : OracleDistinguisher) {n Q : ℕ}
    (hQ : (adversary n []).IsQueryBounded Q)
    (hpf : IsPrefixFreeOn (nonemptyBlockWordValid id ℓ n) n (adversary n [])) :
    Game.advantage
        (ProbComp.eval (prfRealGameOn (nonemptyBlockWordValid id ℓ) (cbcMacFamily family)
          adversary n))
        (ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid id ℓ) id adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cbcMacToPrfDistinguisher ℓ adversary) n))
        (ProbComp.eval (prfIdealGame id id (cbcMacToPrfDistinguisher ℓ adversary) n)) +
      (Q : ℝ≥0) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hfalse : nonemptyBlockWordValid id ℓ 0 = fun _ => false := funext fun msg => by
      cases msg <;> simp [nonemptyBlockWordValid, boundedBlockWordValid, id_eq]
    rw [show prfIdealGameOn (nonemptyBlockWordValid id ℓ) id adversary 0 =
        prfIdealGameOn (fun _ _ => false) id adversary 0 by simp only [prfIdealGameOn, hfalse],
      eval_prfIdealGameOn_false,
      show ProbComp.eval (prfRealGameOn (nonemptyBlockWordValid id ℓ) (cbcMacFamily family)
          adversary 0) = ProbComp.eval ((adversary 0 []).run fun _ => pure []) by
        simp [prfRealGameOn, prfOracleOn, hfalse, BitString.eval_sampleList],
      Game.advantage_self]
    exact zero_le
  · rw [← eval_prfRealGame_cbcMacToPrfDistinguisher hlen ℓ adversary n]
    refine (Game.advantage_triangle _ _ _).trans
      (add_le_add le_rfl (advantage_le_of_abs_toReal_le _ _ ?_))
    let codec := cbcInputCodec n (ℓ n) hn
    let P := codec.adapt (adversary n [])
    let D : PMF (OracleComp (CBCOracleSpec n (ℓ n)) Bool) :=
      (ProbOracleComp.coinLaw P).map (ProbOracleComp.fixCoins P)
    have hrunG (g : BitString n → BitString n) :
        ProbComp.eval ((cbcMacToPrfDistinguisher ℓ adversary n []).run
          fun req => pure (randomFunctionOracle n g req.2)) =
        ProbComp.eval (P.run fun q => pure (cbcMacFinite g q)) := by
      rw [cbcMacToPrfDistinguisher, ProbOracleComp.run_simulate, OracleCodec.run_adapt]
      refine congrArg (fun h => ProbComp.eval ((adversary n []).run h)) (funext fun ⟨⟨⟩, w⟩ => ?_)
      rw [cbcMacQuery, cbcBlockValid_eq_isSome_cbcInputCodec hn, OracleCodec.functionOracle]
      cases hdec : codec.decodeQuery ((), w) with
      | none => simp
      | some q =>
        have henc : w = encodeBlockList (cbcInputBlocks q) :=
          (congrArg Prod.snd ((codec.decodeQuery_eq_some_iff ((), w) q).mp hdec)).symm
        have hwAlign : n ∣ (List.flatMap List.ofFn (cbcInputBlocks q)).length := by
          rw [← encodeBlockList, length_encodeBlockList]
          exact dvd_mul_left n _
        simp [codec, cbcInputCodec, run_cbcMacQueries, henc, encodeBlockList,
          cbcMacWord_eq_ofFn_cbcMacBlocks (take_randomFunctionOracle_ofFn g) hwAlign,
          BitString.toBlocks_flatMap_ofFn hn, cbcMacFinite]
    have hurfEq : ProbComp.eval (prfIdealGame id id (cbcMacToPrfDistinguisher ℓ adversary) n) =
        (PMF.uniformOfFintype (BitString n → BitString n)).bind fun g =>
          D.bind fun tree => PMF.pure ((cbcQueryRun (cbcMacFinite g) tree).1) := by
      simp only [prfIdealGame, id_eq, ProbComp.eval_bind, ProbComp.eval_uniform, hrunG,
        eval_table_run_eq_coinLaw_bind, D, cbcQueryRun_fst]
    have hidealEq : ProbComp.eval (prfIdealGameOn (nonemptyBlockWordValid id ℓ) id adversary n) =
        (PMF.uniformOfFintype (CBCInput n (ℓ n) → BitString n)).bind fun f =>
          D.bind fun tree => PMF.pure ((cbcQueryRun f tree).1) := by
      rw [prfIdealGameOn, id_eq, eval_prfIdealGameOn_eq_eager_of_codec codec
        (cbcBlockValid_eq_isSome_cbcInputCodec hn) (fun _ => rfl), eval_table_run_eq_coinLaw_bind]
      simp only [P, D, cbcQueryRun_fst]
    rw [hurfEq, hidealEq]
    simpa only [cbcUniformFunctionSuccess, cbcIdealSuccess, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_ofNat] using abs_cbcUniformFunctionSuccess_sub_cbcIdealSuccess_le n Q (ℓ n) D
        fun tree htree => by
          obtain ⟨ω, hω, rfl⟩ :=
            (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr htree)
          exact cbcAdmissible_fixCoins_adapt hn hQ hpf hω

private theorem cbcMacToPrfDistinguisher_precompose_eq (L : ℕ → ℕ)
    (adversary : OracleDistinguisher) {n : ℕ} (hn : 0 < n) (aux : List Bool) :
    cbcMacToPrfDistinguisher (fun m => L m + 1)
      (fun m a => ProbOracleComp.simulate
        (precomposeFunctionOracleQuery (boundedBlockWordValid id L m) (prependLengthWord m) id)
        (adversary m a)) n aux =
    lengthPrependedToPrfDistinguisher L adversary n aux := by
  rw [cbcMacToPrfDistinguisher, lengthPrependedToPrfDistinguisher, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  by_cases hv : boundedBlockWordValid id L n req.2 = true
  · have henc : nonemptyBlockWordValid id (fun m => L m + 1) n
        (prependLengthWord n req.2) = true :=
      (nonemptyBlockWordValid_prependLengthWord_eq
        (width := id) (cap := L) (n := n) hn req.2).trans hv
    simp [precomposeFunctionOracleQuery, lengthPrependedQuery, cbcMacQuery, hv, henc]
  · simp [precomposeFunctionOracleQuery, lengthPrependedQuery, hv]

/-- **Concrete computational PRF bound for length-prepended CBC-MAC** ([BonehShoup2023], Section
6.4.1 Theorem 6.3 and Section 6.6.1 Method 1 via Section 6.6 Theorem 6.8, printed pp. 226–229 and
235–236): whenever `L n < 2 ^ n` and `adversary` makes at most `Q` queries at parameter
`n`, the variable-length PRF advantage of `lengthPrependedCbcMacFamily family` on
`boundedBlockWordValid id L`
is at most the length-preserving PRF advantage of `lengthPrependedToPrfDistinguisher L adversary`
plus `Q ^ 2 * (L n + 1) ^ 2 / (2 * 2 ^ n)`. -/
theorem advantage_lengthPrependedCbcMac_le {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) (adversary : OracleDistinguisher) {n Q : ℕ}
    (hL : L n < 2 ^ n) (hQ : (adversary n []).IsQueryBounded Q) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (boundedBlockWordValid id L) (lengthPrependedCbcMacFamily family)
            adversary n))
        (ProbComp.eval (prfIdealGameOn (boundedBlockWordValid id L) id adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (lengthPrependedToPrfDistinguisher L adversary) n))
        (ProbComp.eval (prfIdealGame id id (lengthPrependedToPrfDistinguisher L adversary) n)) +
      (Q : ℝ≥0) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : boundedBlockWordValid id L 0 = fun w => w.length == id 0 := funext fun w => by
      cases w <;> simp [boundedBlockWordValid, id_eq]
    have hreal0 :
        ProbComp.eval (prfRealGameOn (boundedBlockWordValid id L)
          (lengthPrependedCbcMacFamily family) adversary 0) =
        ProbComp.eval ((adversary 0 []).run fun _ => pure []) := by
      simp only [prfRealGameOn, ProbComp.eval_bind, BitString.eval_sampleList]
      refine (PMF.bind_congr_on_support _ _ _ fun key hkey =>
        congrArg (fun h => ProbComp.eval ((adversary 0 []).run h)) <| funext fun req => by
          have hk0 : key.length = 0 := BitString.length_of_mem_support_uniformList hkey
          simp [prfOracleOn, lengthPrependedCbcMacFamily, lengthPrependedCbcMacWord, hk0,
            cbcMacWord, BitString.listRows]).trans (PMF.bind_const _ _)
    have hideal0 : ProbComp.eval (prfIdealGameOn (boundedBlockWordValid id L) id adversary 0) =
        ProbComp.eval ((adversary 0 []).run fun _ => pure []) := by
      rw [show prfIdealGameOn (boundedBlockWordValid id L) id adversary 0 =
            prfIdealGameOn (fun m w => w.length == id m) id adversary 0 by
              simp only [prfIdealGameOn, h0], eval_prfIdealGameOn_length_eq]
      simp [prfIdealGame, randomFunctionOracle, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [hreal0, hideal0, Game.advantage_self]
    exact zero_le
  · let precomposed : OracleDistinguisher := fun m aux => ProbOracleComp.simulate
      (precomposeFunctionOracleQuery (boundedBlockWordValid id L m) (prependLengthWord m) id)
      (adversary m aux)
    have hpreQ : (precomposed n []).IsQueryBounded Q :=
      ProbOracleComp.IsQueryBounded.simulate (fun req => by
        dsimp only [precomposeFunctionOracleQuery, ProbOracleComp.IsQueryBounded]
        split_ifs
        · simpa only [OracleComp.isCostBounded_map_iff] using ProbOracleComp.isCostBounded_query _ _
        · exact OracleComp.IsCostBounded.pure [] 1) hQ
    have hprePf : IsPrefixFreeOn (nonemptyBlockWordValid id (fun m => L m + 1) n) n
        (precomposed n []) := fun oracle _ _ res hres x hx _ y hy _ hxy hpre => by
      have hQueries := ProbOracleComp.queriesSatisfy_simulate
        (fun req => queriesSatisfy_precomposeFunctionOracleQuery (read := id)
          (P := fun word => ∃ input, boundedBlockWordValid id L n input = true ∧
            prependLengthWord n input = word)
          (fun h => ⟨req.2, h, rfl⟩)) (adversary n [])
      obtain ⟨_, _, rfl⟩ := mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hres hx
      obtain ⟨_, hb, rfl⟩ := mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hres hy
      exact hxy (congrArg (prependLengthWord n) (eq_of_prependLengthWord_prefix hL hb hpre))
    have hvalid_eq (word : List Bool) (hv : boundedBlockWordValid id L n word = true) :
        nonemptyBlockWordValid id (fun m => L m + 1) n (prependLengthWord n word) = true :=
      (nonemptyBlockWordValid_prependLengthWord_eq (width := id) (cap := L) (n := n) hn word).trans
        hv
    have hreal : ProbComp.eval (prfRealGameOn (boundedBlockWordValid id L)
        (lengthPrependedCbcMacFamily family) adversary n) =
      ProbComp.eval (prfRealGameOn (nonemptyBlockWordValid id (fun m => L m + 1))
        (cbcMacFamily family) precomposed n) :=
      eval_prfRealGameOn_precomposition (family := cbcMacFamily family) (read := fun _ => id)
        (n := n) hvalid_eq (fun _ _ _ _ => rfl) adversary
    rw [hreal,
      eval_prfIdealGameOn_injective_precomposition (encode := prependLengthWord) (outLen := id)
        (read := fun _ => id) (n := n)
        (fun _ _ _ hy heq => eq_of_prependLengthWord_prefix hL hy (heq ▸ List.prefix_refl _))
        hvalid_eq (fun _ _ => rfl) adversary]
    simpa only [prfRealGame, prfIdealGame, precomposed,
      cbcMacToPrfDistinguisher_precompose_eq L adversary hn [], Nat.cast_add, Nat.cast_one] using
      advantage_cbcMac_le hlen (fun m => L m + 1) precomposed hpreQ hprePf

/-- **Prefix-free CBC-MAC is a prefix-free pseudorandom function** ([BonehShoup2023], Section
6.4.1, Theorem 6.3, printed pp. 226–229): for any `PseudorandomFunction family` and unary
polynomial-time block-count cap `ℓ : ℕ → ℕ`, basic CBC-MAC `cbcMacFamily family` is a
`PrefixFreePseudorandomFunctionOn (nonemptyBlockWordValid id ℓ) id`. -/
theorem PseudorandomFunction.prefixFreePRF_cbcMac {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunction family) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    PrefixFreePseudorandomFunctionOn (nonemptyBlockWordValid id ℓ) id (cbcMacFamily family) where
  polyTime := computableInPolyTime_cbcMacFamily hF.polyTime
  length_eq k q hv := length_cbcMacFamily hF.length_eq k q (nonemptyBlockWordValid_spec.mp hv).2.1
  secure adversary hadv := by
    obtain ⟨hadversary, hpf⟩ := hadv
    obtain ⟨Q, -, hQPoly, hbounds⟩ := hadversary.exists_computable_queryBound
    have hQ (n : ℕ) : (adversary n []).IsQueryBounded (Q n) := by
      simpa only [List.length_nil, Nat.add_zero] using (hbounds n []).1
    have hprf := hF.secure (cbcMacToPrfDistinguisher ℓ adversary)
      (isOraclePPT_cbcMacToPrfDistinguisher hℓ hadversary)
    negligible using fun n => advantage_cbcMac_le hF.length_eq ℓ adversary (hQ n) (hpf n)

/-- **Variable-length length-prepended CBC-MAC is a pseudorandom function** ([BonehShoup2023],
Section 6.4.1 Theorem 6.3, pp. 226–229, and Section 6.6.1 Method 1 via Section 6.6 Theorem 6.8,
pp. 235–236): for any `PseudorandomFunction family` and unary polynomial-time block-count cap
`L : ℕ → ℕ`, `lengthPrependedCbcMacFamily family` is a
`PseudorandomFunctionOn (boundedBlockWordValid id L) id`
over whole-block messages of `0` to `L n` blocks (empty message included). -/
theorem PseudorandomFunction.prfOn_lengthPrependedCbcMac
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family)
    {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary) :
    PseudorandomFunctionOn (boundedBlockWordValid id L) id (lengthPrependedCbcMacFamily family)
      where
  polyTime := computableInPolyTime_lengthPrependedCbcMacFamily hF.polyTime
  length_eq key query hv :=
    length_lengthPrependedCbcMacFamily hF.length_eq key query (boundedBlockWordValid_spec.mp hv).1
  secure adversary hadversary := by
    obtain ⟨Q, -, hQPoly, hbounds⟩ := hadversary.exists_computable_queryBound
    have hQ (n : ℕ) : (adversary n []).IsQueryBounded (Q n) := by
      simpa only [List.length_nil, Nat.add_zero] using (hbounds n []).1
    have hprf := hF.secure (lengthPrependedToPrfDistinguisher L adversary)
      (isOraclePPT_lengthPrependedToPrfDistinguisher hL hadversary)
    negligible eventually hL.polynomiallyBounded.eventually_lt_two_pow.mono fun n hLn =>
      advantage_lengthPrependedCbcMac_le hF.length_eq L adversary hLn (hQ n)

private abbrev restrictLengthQuery (inLen : ℕ → ℕ) (n : ℕ) :
    Unit × List Bool → FunctionOracleComp Unit (List Bool) :=
  guardFunctionOracleQuery (fun word => word.length == inLen n) (List.take n)

/-- Restricting queries to a single input length `inLen n` drops non-matching queries cleanly. -/
def restrictLengthDistinguisher (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) :
    OracleDistinguisher := fun n aux =>
  ProbOracleComp.simulate (restrictLengthQuery inLen n) (adversary n aux)

/-- Restricting a distinguisher to `inLen`-bit queries preserves strict oracle-PPT whenever
`inLen` is computable in polynomial time. -/
theorem isOraclePPT_restrictLengthDistinguisher {inLen : ℕ → ℕ}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (restrictLengthDistinguisher inLen adversary) :=
  isOraclePPT_simulate_guardFunctionOracleQuery hadversary
    (valid := fun n msg => msg.length == inLen n) (by realize_ppt) ComputableInPolyTime.id'

private theorem queriesSatisfy_restrictLengthQuery (inLen : ℕ → ℕ) (n : ℕ)
    (request : Unit × List Bool) :
    (restrictLengthQuery inLen n request).QueriesSatisfy (fun q => q.2.length = inLen n) := by
  simpa only [beq_iff_eq] using
    queriesSatisfy_guardFunctionOracleQuery (fun word => word.length == inLen n) (List.take n)
        request

/-- Restricting to one input length makes every distinguisher prefix-free on valid queries. -/
theorem isPrefixFreeOn_restrictLengthDistinguisher {valid : List Bool → Bool} {outLen : ℕ}
    (inLen : ℕ → ℕ) (adversary : OracleDistinguisher) (n : ℕ) :
    IsPrefixFreeOn valid outLen (restrictLengthDistinguisher inLen adversary n []) := by
  intro oracle _ _ res hres x hx _ y hy _ hxy hpre
  have hQueries := ProbOracleComp.queriesSatisfy_simulate
    (queriesSatisfy_restrictLengthQuery inLen n) (adversary n [])
  exact hxy (hpre.eq_of_length
    ((mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hres hx).trans
      (mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hres hy).symm))

/-- Evaluating `prfRealGameOn` through `restrictLengthDistinguisher inLen` agrees with
`prfRealGame inLen`. -/
theorem eval_prfRealGameOn_restrictLengthDistinguisher
    {valid : ℕ → List Bool → Bool} (inLen : ℕ → ℕ)
    {tagFamily : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, valid key.length query = true →
      (tagFamily key query).length = key.length)
    {n : ℕ} (hsub : ∀ w : List Bool, w.length = inLen n → valid n w = true)
    (adversary : OracleDistinguisher) :
    ProbComp.eval
      (prfRealGameOn valid tagFamily (restrictLengthDistinguisher inLen adversary) n) =
    ProbComp.eval (prfRealGame inLen tagFamily adversary n) := by
  rw [← eval_prfRealGameOn_length_eq]
  exact eval_prfRealGameOn_simulate_guard (valid := valid) (cap := id)
    (guard := fun m word => word.length == inLen m) (n := n)
    (fun word h => hsub word (beq_iff_eq.mp h))
    (fun key word hk h => (hk ▸ hlen key word (hk.symm ▸ hsub word (beq_iff_eq.mp h))).le)
    adversary

/-- Evaluating `prfIdealGameOn` through `restrictLengthDistinguisher inLen` agrees with
`prfIdealGame inLen`. -/
theorem eval_prfIdealGameOn_restrictLengthDistinguisher
    {valid : ℕ → List Bool → Bool} (inLen : ℕ → ℕ) {n : ℕ}
    (hsub : ∀ w : List Bool, w.length = inLen n → valid n w = true)
    (adversary : OracleDistinguisher) :
    ProbComp.eval (prfIdealGameOn valid id (restrictLengthDistinguisher inLen adversary) n) =
      ProbComp.eval (prfIdealGame inLen id adversary n) := by
  rw [← eval_prfIdealGameOn_length_eq]
  exact eval_prfIdealGameOn_simulate_guard (valid := valid) (outLen := id)
    (guard := fun m word => word.length == inLen m) (n := n)
    (fun word h => hsub word (beq_iff_eq.mp h)) adversary

private theorem prfOver_of_restrictLength {valid : ℕ → List Bool → Bool}
    {blocks : ℕ → ℕ} {tagFamily : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => tagFamily p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, key.length ∣ query.length → (tagFamily key query).length = key.length)
    (halign : ∀ n w, valid n w = true → n ∣ w.length)
    (hsub : ∀ᶠ n in Filter.atTop, ∀ w : List Bool, w.length = blocks n * n → valid n w = true)
    (hsec : ∀ adversary, IsOraclePPT encBool adversary →
      Negligible fun n => Game.advantage
        (ProbComp.eval (prfRealGameOn valid tagFamily
          (restrictLengthDistinguisher (fun m => blocks m * m) adversary) n))
        (ProbComp.eval (prfIdealGameOn valid id
          (restrictLengthDistinguisher (fun m => blocks m * m) adversary) n))) :
    PseudorandomFunctionOver (fun n => blocks n * n) id tagFamily where
  polyTime := hpoly
  length_eq key query hq := hlen key query (hq ▸ dvd_mul_left _ _)
  secure adversary hadversary := by
    refine negligible_of_eventually_le (hsec adversary hadversary) ?_
    filter_upwards [hsub] with n hsubn
    rw [eval_prfRealGameOn_restrictLengthDistinguisher (fun m => blocks m * m)
          (fun key query hv => hlen key query (halign key.length query hv)) hsubn adversary,
        eval_prfIdealGameOn_restrictLengthDistinguisher (fun m => blocks m * m) hsubn adversary]

/-- **Fixed-block-count CBC-MAC is a pseudorandom function** ([BonehShoup2023], Section 6.4.1,
Theorem 6.3, printed pp. 226–229, specialized to fixed positive block count `ℓ n`): for any
`PseudorandomFunction family` and unary polynomial-time `ℓ` with `∀ n, 0 < ℓ n`, `cbcMacFamily
family` satisfies `PseudorandomFunctionOver (fun n => ℓ n * n) id`. -/
theorem PseudorandomFunction.prfOver_cbcMac {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunction family) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hpos : ∀ n, 0 < ℓ n) :
    PseudorandomFunctionOver (fun n => ℓ n * n) id (cbcMacFamily family) :=
  prfOver_of_restrictLength (computableInPolyTime_cbcMacFamily hF.polyTime)
    (length_cbcMacFamily hF.length_eq)
    (fun _ _ hv => (nonemptyBlockWordValid_spec.mp hv).2.1)
    ((Filter.eventually_ge_atTop 1).mono fun n hn =>
      nonemptyBlockWordValid_of_length_eq (width := id)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (hpos n))
    fun adversary hadv => (hF.prefixFreePRF_cbcMac hℓ).secure _
      ⟨isOraclePPT_restrictLengthDistinguisher (by realize_ppt) hadv,
       fun n => isPrefixFreeOn_restrictLengthDistinguisher _ adversary n⟩

/-- **Fixed-block-count length-prepended CBC-MAC is a pseudorandom function**: for any
`PseudorandomFunction family` and unary polynomial-time block-count schedule `k : ℕ → ℕ` (including
`k n = 0` empty messages), `lengthPrependedCbcMacFamily family` satisfies
`PseudorandomFunctionOver (fun n => k n * n) id`. -/
theorem PseudorandomFunction.prfOver_lengthPrependedCbcMac
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary) :
    PseudorandomFunctionOver (fun n => k n * n) id (lengthPrependedCbcMacFamily family) :=
  prfOver_of_restrictLength (computableInPolyTime_lengthPrependedCbcMacFamily hF.polyTime)
    (length_lengthPrependedCbcMacFamily hF.length_eq)
    (fun _ _ hv => (boundedBlockWordValid_spec.mp hv).1)
    (Filter.Eventually.of_forall fun n w hw => by
      simp [boundedBlockWordValid, id_eq, hw, Nat.mul_mod_left])
    fun adversary hadv => (hF.prfOn_lengthPrependedCbcMac hk).secure _
      (isOraclePPT_restrictLengthDistinguisher (by realize_ppt) hadv)

/-! ### Section 5: Adaptive Chosen-Message MAC Security (`SUFCMA` and `EUFCMA`) -/

/-- Pair-logging tagging oracle for a deterministic keyed family `tagFamily` on message domain
`valid n` ([BonehShoup2023], Section 6.1, Attack Game 6.1, printed p. 218): valid messages return
`tagFamily sk msg` and record `(msg, tag)`; invalid requests receive `[]` without recording. -/
@[expose]
def macSigningPairOracleOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  let tag := tagFamily sk request.2
  macChannelSigningOracleOn valid (fun _ => tag) (fun req => (req.2, tag)) n request

/-- Strong (fresh-pair) adaptive chosen-message experiment on message domain `valid`
([BonehShoup2023], Section 6.1, Attack Game 6.1 and Definition 6.2, printed pp. 218–219): sample
`sk ← BitString.sampleList n`, run `adversary n []` with `macSigningPairOracleOn`, and accept a
valid `(msg, tag)` pair never returned by the tagging oracle such that `tagFamily sk msg == tag`. -/
@[expose]
noncomputable def macSufCmaGameOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← BitString.sampleList n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (macSigningPairOracleOn valid tagFamily n sk))
    (adversary n [])).run []
  let ((msg, tag), issued) := out
  return valid n msg && !issued.contains (msg, tag) && (tagFamily sk msg == tag)

/-- Strong existential unforgeability under adaptive chosen-message attack on message domain `valid`
([BonehShoup2023], Attack Game 6.1 and Definition 6.2, printed pp. 218–219). -/
@[expose]
def MACSUFCMAOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (macSufCmaGameOn valid tagFamily adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Ordinary (fresh-message) existential unforgeability under adaptive chosen-message attack on
message domain `valid` ([BonehShoup2023], Attack Game 6.1 and Definition 6.2, printed pp. 218–219,
fresh-message form). -/
@[expose]
def MACEUFCMAOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (macEufCmaGameOn valid tagFamily adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Because `tagFamily` is deterministic with a unique valid tag `tagFamily sk msg` per `(sk, msg)`,
`macSufCmaGameOn` and `macEufCmaGameOn` have identical output distributions. -/
theorem eval_macSufCmaGameOn_eq_macEufCmaGameOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (macSufCmaGameOn valid tagFamily adversary n) =
      ProbComp.eval (macEufCmaGameOn valid tagFamily adversary n) := by
  simp only [macSufCmaGameOn, macEufCmaGameOn, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun sk _ => ?_
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun req s => (macSigningOracleOn valid tagFamily n sk req s).eval)
    (oracle' := fun req s => (macSigningPairOracleOn valid tagFamily n sk req s).eval)
    (represent := List.map fun m => (m, tagFamily sk m))
    (step := fun req queried => by
      cases hv : valid n req.2 <;>
        simp [macSigningOracleOn, macSigningPairOracleOn, macChannelSigningOracleOn, hv])
    (adversary n []) []
  simp only [List.map_nil] at hsim
  rw [ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.eval_run_interpret_eq_runWith, ← hsim, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨(msg, tag), queried⟩ _ => ?_
  by_cases htag : tagFamily sk msg = tag <;> simp [Function.comp_apply, beq_eq_decide, htag]

/-- Because `tagFamily` is deterministic with a unique valid tag per `(sk, msg)`, strong and
ordinary adaptive chosen-message unforgeability on `valid` coincide. -/
theorem macSufCmaOn_iff_macEufCmaOn (valid : ℕ → List Bool → Bool)
    (tagFamily : List Bool → List Bool → List Bool) :
    MACSUFCMAOn valid tagFamily ↔ MACEUFCMAOn valid tagFamily := by
  constructor <;> intro hsec adversary hadversary <;>
    refine (hsec adversary hadversary).congr fun n => ?_ <;> dsimp only
  · rw [eval_macSufCmaGameOn_eq_macEufCmaGameOn]
  · rw [← eval_macSufCmaGameOn_eq_macEufCmaGameOn]

/-- Helper step after [BonehShoup2023], Section 6.3, proof of Theorem 6.2 (printed pp. 224-225;
statement p. 224), not the
standalone Theorem 6.2 endpoint (see `Cslib.Crypto.PseudorandomFunction.sufCma_prfMAC`): for every
adaptive MAC forger `adversary` on `valid`, the strong `SUFCMA` forgery probability against
`tagFamily` is at most the `prfRealGameOn`/`prfIdealGameOn` advantage of
`macToPrfOnDistinguisher valid id adversary` plus `1 / 2 ^ n`. -/
theorem succProbability_macSufCmaGameOn_le {valid : ℕ → List Bool → Bool}
    {tagFamily : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, valid key.length query = true →
      (tagFamily key query).length = key.length)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (macSufCmaGameOn valid tagFamily adversary n)) ≤
      Game.advantage
        (ProbComp.eval
          (prfRealGameOn valid tagFamily (macToPrfOnDistinguisher valid id adversary) n))
        (ProbComp.eval (prfIdealGameOn valid id (macToPrfOnDistinguisher valid id adversary) n)) +
      (1 : ℝ≥0) / 2 ^ n := by
  rw [eval_macSufCmaGameOn_eq_macEufCmaGameOn]
  exact succProbability_macEufCmaGameOn_le (outLen := id) hlen adversary n

/-- Helper step after [BonehShoup2023], Section 6.3, Theorem 6.2 (statement printed p. 224, proof
printed pp. 224-225), not the
standalone Theorem 6.2 endpoint (see `Cslib.Crypto.PseudorandomFunction.sufCma_prfMAC`): any
`PseudorandomFunctionOn valid id` with polynomial-time domain predicate `valid` satisfies
`MACSUFCMAOn valid`. -/
theorem PseudorandomFunctionOn.macSufCmaOn {valid : ℕ → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    {tagFamily : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunctionOn valid id tagFamily) :
    MACSUFCMAOn valid tagFamily := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hadv := hprf.secure (macToPrfOnDistinguisher valid id adversary)
    (isOraclePPT_macToPrfOnDistinguisher hvalid ComputableInPolyTime.id' hadversary)
  negligible using fun n => succProbability_macSufCmaGameOn_le hprf.length_eq adversary n

/-- Certified reduction from an adaptive variable-length MAC forger against length-prepended
CBC-MAC (`boundedBlockWordValid id L`) to a length-preserving PRF distinguisher ([BonehShoup2023],
Theorems
6.2, 6.3, and 6.8): compose `macToPrfOnDistinguisher (boundedBlockWordValid id L)` with
`lengthPrependedToPrfDistinguisher L`. -/
def lengthPrependedMacToPrfDistinguisher (L : ℕ → ℕ) (adversary : Forger) :
    OracleDistinguisher :=
  lengthPrependedToPrfDistinguisher L (macToPrfOnDistinguisher (boundedBlockWordValid id L)
    id adversary)

/-- `lengthPrependedMacToPrfDistinguisher L adversary` is uniform strict oracle PPT whenever `L` is
unary polynomial-time and `adversary` is uniform strict oracle PPT. -/
theorem isOraclePPT_lengthPrependedMacToPrfDistinguisher {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT encBool (lengthPrependedMacToPrfDistinguisher L adversary) :=
  isOraclePPT_lengthPrependedToPrfDistinguisher hL
    (isOraclePPT_macToPrfOnDistinguisher
      (computableInPolyTime_boundedBlockWordValid ComputableInPolyTime.id' hL)
      ComputableInPolyTime.id' hadversary)

/-- **Concrete adaptive `SUFCMA` forgery bound for variable-length length-prepended CBC-MAC**
([BonehShoup2023], Section 6.3 Theorem 6.2, Section 6.4.1 Theorem 6.3, and Section 6.6.1 Method 1
via Section 6.6 Theorem 6.8, printed pp. 224, 226–229, and 235–236): whenever `L n < 2 ^ n` and
`adversary` makes at most `Q` signing queries at parameter `n`, its strong forgery probability on
`boundedBlockWordValid id L` is at most the PRF advantage of
`lengthPrependedMacToPrfDistinguisher L adversary`
plus `(Q + 1) ^ 2 * (L n + 1) ^ 2 / (2 * 2 ^ n) + 1 / 2 ^ n`. -/
theorem succProbability_macSufCmaGameOn_lengthPrependedCbcMac_le
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (L : ℕ → ℕ) (adversary : Forger) {n Q : ℕ}
    (hL : L n < 2 ^ n) (hQ : (adversary n []).IsQueryBounded Q) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (boundedBlockWordValid id L) (lengthPrependedCbcMacFamily family)
            adversary n)) ≤
      Game.advantage
        (ProbComp.eval
          (prfRealGame id family (lengthPrependedMacToPrfDistinguisher L adversary) n))
        (ProbComp.eval
          (prfIdealGame id id (lengthPrependedMacToPrfDistinguisher L adversary) n)) +
      ((Q : ℝ≥0) + 1) ^ 2 * ((L n : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) +
      (1 : ℝ≥0) / 2 ^ n := by
  have hmac := succProbability_macSufCmaGameOn_le (valid := boundedBlockWordValid id L)
    (fun key query hv =>
      length_lengthPrependedCbcMacFamily hlen key query (boundedBlockWordValid_spec.mp hv).1)
    adversary n
  have hprf := advantage_lengthPrependedCbcMac_le hlen L
    (macToPrfOnDistinguisher (boundedBlockWordValid id L) id adversary) hL
    (isQueryBounded_macToPrfOnDistinguisher (boundedBlockWordValid id L) id adversary hQ)
  rw [Nat.cast_add, Nat.cast_one] at hprf
  exact hmac.trans (add_le_add hprf le_rfl)

/-- **Variable-length length-prepended CBC-MAC is strongly unforgeable (`MACSUFCMAOn`)**
([BonehShoup2023], Section 6.3 Theorem 6.2, Section 6.4.1 Theorem 6.3, and Section 6.6.1 Method 1
via Section 6.6 Theorem 6.8, printed pp. 224, 226–229, and 235–236): for any
`PseudorandomFunction family` and unary polynomial-time block-count cap `L : ℕ → ℕ`,
`lengthPrependedCbcMacFamily family` satisfies `MACSUFCMAOn (boundedBlockWordValid id L)` over
whole-block
messages of `0` to `L n` blocks (empty message included). -/
theorem PseudorandomFunction.macSufCmaOn_lengthPrependedCbcMac
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family)
    {L : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary) :
    MACSUFCMAOn (boundedBlockWordValid id L) (lengthPrependedCbcMacFamily family) :=
  (hF.prfOn_lengthPrependedCbcMac hL).macSufCmaOn
    (computableInPolyTime_boundedBlockWordValid ComputableInPolyTime.id' hL)

/-! ### Length-Extension Attack on Unmodified Zero-IV CBC-MAC -/

/-- Classic 1-query length-extension forger against unmodified zero-IV CBC-MAC ([BonehShoup2023],
Section 6.4.3, printed pp. 230–231): sign the 1-block zero message `0^n`, receive `t = F_k(0^n)`,
and output the fresh 2-block forgery `(0^n ++ t, t)`. -/
@[expose]
def cbcExtensionForger : Forger := fun n _ =>
  (fun tag => (List.replicate n false ++ tag, tag)) <$>
    (List.take n <$> ProbOracleComp.query ((), List.replicate n false))

/-- `cbcExtensionForger` is uniform strict oracle PPT. -/
theorem isOraclePPT_cbcExtensionForger :
    IsOraclePPT (encProd encBits encBits) cbcExtensionForger := by
  realize_ppt [cbcExtensionForger]

private theorem cbcMacFamily_replicate_false (family : List Bool → List Bool → List Bool)
    {n : ℕ} (hn : 0 < n) {sk : List Bool} (hsk : sk.length = n) :
    cbcMacFamily family sk (List.replicate n false) =
      (family sk (List.replicate n false)).take n := by
  have hrows1 : BitString.listRows (n / n) n (List.replicate n false) =
      [List.replicate n false] := by
    simpa [Nat.div_self hn] using BitString.listRows_flatten [List.replicate n false] (by simp)
  simp only [cbcMacFamily, hsk, cbcMacWord, List.length_replicate, Nat.mod_self, beq_self_eq_true,
    ↓reduceIte, hrows1, List.foldl_cons, List.foldl_nil, BitString.zipWith_xor_self]

private theorem length_cbcMacWord_le (family : List Bool → List Bool → List Bool) (n : ℕ)
    (key msg : List Bool) : (cbcMacWord family n key msg).length ≤ n := by
  suffices ∀ (bs : List (List Bool)) (s : List Bool), s.length ≤ n →
      (bs.foldl (fun state block =>
        (family key (List.zipWith xor state block)).take n) s).length ≤ n by
    unfold cbcMacWord
    split_ifs
    · exact this _ _ (by simp)
    · simp
  intro bs
  induction bs with
  | nil => exact fun _ hs => hs
  | cons _ _ ih => exact fun _ _ => ih _ (List.length_take_le _ _)

private theorem cbcMacFamily_zero_append_tag {family : List Bool → List Bool → List Bool}
    {n : ℕ} (hn : 0 < n) {sk : List Bool} (hsk : sk.length = n)
    (hge : n ≤ (family sk (List.replicate n false)).length) :
    let tag := cbcMacFamily family sk (List.replicate n false)
    cbcMacFamily family sk (List.replicate n false ++ tag) = tag := by
  have htag1 := cbcMacFamily_replicate_false family hn hsk
  have htagLen : (cbcMacFamily family sk (List.replicate n false)).length = n := by
    rw [htag1, List.length_take, Nat.min_eq_left hge]
  dsimp only
  rw [cbcMacFamily, hsk, cbcMacWord_append_block family hn sk (by simp) htagLen,
    show cbcMacWord family n sk (List.replicate n false) =
      cbcMacFamily family sk (List.replicate n false) by simp only [cbcMacFamily, hsk],
    BitString.zipWith_xor_self, htagLen, ← htag1]

private theorem eval_macSufCmaGameOn_oneQueryForger
    (family : List Bool → List Bool → List Bool) {n : ℕ} (qMsg : List Bool)
    (hval : nonemptyBlockWordValid id (fun _ => 2) n qMsg = true)
    (mkMsg : List Bool → List Bool) (adversary : Forger)
    (hadv : adversary n [] = (fun tag => (mkMsg tag, tag)) <$>
      (List.take n <$> ProbOracleComp.query ((), qMsg))) :
    ProbComp.eval
        (macSufCmaGameOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily family)
          adversary n) =
      (BitString.uniformList n).bind fun sk =>
        let tag := (cbcMacFamily family sk qMsg).take n
        let msg := mkMsg tag
        PMF.pure
          (nonemptyBlockWordValid id (fun _ => 2) n msg &&
            !(msg == qMsg) && (cbcMacFamily family sk msg == tag)) := by
  rw [eval_macSufCmaGameOn_eq_macEufCmaGameOn]
  simp only [macEufCmaGameOn, hadv, Functor.map_map, OracleComp.interpret_map, StateT.run_map,
    ProbOracleComp.interpret_query, BitString.eval_sampleList, pmf_norm]
  simp only [StateT.run, macSigningOracleOn, macChannelSigningOracleOn, hval, ↓reduceIte,
    pmf_norm, List.contains_cons, List.contains_nil, Bool.or_false]

private theorem cbcExtensionForger_wins_of_le {family : List Bool → List Bool → List Bool}
    {n : ℕ} (hn : 0 < n) {sk : List Bool} (hsk : sk.length = n)
    (hge : n ≤ (family sk (List.replicate n false)).length) :
    let tag := (cbcMacFamily family sk (List.replicate n false)).take n
    let msg := List.replicate n false ++ tag
    (nonemptyBlockWordValid id (fun _ => 2) n msg &&
      !(msg == List.replicate n false) &&
      (cbcMacFamily family sk msg == tag)) = true := by
  have htagLen : (cbcMacFamily family sk (List.replicate n false)).length = n := by
    rw [cbcMacFamily_replicate_false family hn hsk, List.length_take, Nat.min_eq_left hge]
  have hval2 := nonemptyBlockWordValid_of_length_eq (width := id) (ℓ := fun _ => 2) hn (by decide)
    (List.replicate n false ++ cbcMacFamily family sk (List.replicate n false))
    (by simp [htagLen, Nat.two_mul])
  have hne : cbcMacFamily family sk (List.replicate n false) ≠ [] :=
    List.ne_nil_of_length_pos (htagLen.symm ▸ hn)
  dsimp only
  rw [List.take_of_length_le htagLen.le]
  simp [hval2, hne, cbcMacFamily_zero_append_tag hn hsk hge]

/-- Helper step of [BonehShoup2023], Section 6.4.3 (printed pp. 230–231): at every `n ≥ 1`,
`cbcExtensionForger` wins
`macSufCmaGameOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily family)` with
probability `1` whenever `family sk 0^n` produces at least `n` bits for every `n`-bit key `sk`. -/
theorem eval_macSufCmaGameOn_cbcMacFamily_cbcExtensionForger
    {family : List Bool → List Bool → List Bool}
    {n : ℕ} (hn : 0 < n)
    (hlen : ∀ sk : List Bool, sk.length = n → n ≤ (family sk (List.replicate n false)).length) :
    ProbComp.eval
      (macSufCmaGameOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily family)
        cbcExtensionForger n) =
    PMF.pure true := by
  have hval1 : nonemptyBlockWordValid id (fun _ => 2) n (List.replicate n false) = true :=
    nonemptyBlockWordValid_spec.mpr ⟨by simp [hn], by simp, by simp [hn]⟩
  rw [eval_macSufCmaGameOn_oneQueryForger family _ hval1 _ cbcExtensionForger rfl]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk hsk => ?_).trans
    (PMF.bind_const _ _)
  have hskLen := BitString.length_of_mem_support_uniformList hsk
  simp [cbcExtensionForger_wins_of_le hn hskLen (hlen sk hskLen)]

/-- Companion 1-query forger handling short block outputs (`|(family sk 0^n)| < n`): query
`0^n ++ 0^n` and flip the final bit of the second block, which `List.zipWith xor` drops. -/
private def cbcShortTagForger : Forger := fun n _ =>
  (fun tag => (List.replicate n false ++ (List.replicate (n - 1) false ++ [true]), tag)) <$>
    (List.take n <$> ProbOracleComp.query ((), List.replicate (2 * n) false))

private theorem isOraclePPT_cbcShortTagForger :
    IsOraclePPT (encProd encBits encBits) cbcShortTagForger := by
  realize_ppt [cbcShortTagForger]

private theorem cbcShortTagForger_wins_of_lt {family : List Bool → List Bool → List Bool}
    {n : ℕ} (hn : 0 < n) {sk : List Bool} (hsk : sk.length = n)
    (hlt : (family sk (List.replicate n false)).length < n) :
    let tag := (cbcMacFamily family sk (List.replicate (2 * n) false)).take n
    let msg := List.replicate n false ++ (List.replicate (n - 1) false ++ [true])
    (nonemptyBlockWordValid id (fun _ => 2) n msg &&
      !(msg == List.replicate (2 * n) false) &&
      (cbcMacFamily family sk msg == tag)) = true := by
  set b0 : List Bool := List.replicate n false
  set b1 : List Bool := List.replicate (n - 1) false ++ [true]
  have hb1Len : b1.length = n := by
    simp [b1]
    omega
  have hval := nonemptyBlockWordValid_of_length_eq (width := id) (ℓ := fun _ => 2) hn (by decide)
    (b0 ++ b1) (by simp [b0, hb1Len, Nat.two_mul])
  have hne : b0 ++ b1 ≠ List.replicate (2 * n) false := fun heq => by
    simpa [b0, b1, List.getLast?_replicate, (by omega : 2 * n ≠ 0)] using
      congrArg List.getLast? heq
  have ht1Len : (cbcMacWord family n sk b0).length < n := by
    have h1 := cbcMacFamily_replicate_false family hn hsk
    rw [cbcMacFamily, hsk] at h1
    rw [show b0 = List.replicate n false from rfl, h1, List.length_take]
    exact (Nat.min_le_right _ _).trans_lt hlt
  have hzip : List.zipWith xor (cbcMacWord family n sk b0) b1 =
      List.zipWith xor (cbcMacWord family n sk b0) b0 :=
    List.ext_getElem (by simp [b0, hb1Len]) fun i hi _ => by
      rw [List.length_zipWith, hb1Len] at hi
      have hi' : i < (List.replicate (n - 1) false).length := by
        rw [List.length_replicate]
        exact (lt_min_iff.mp hi).1.trans_le (Nat.le_sub_one_of_lt ht1Len)
      simp [b0, b1, List.getElem_append_left hi']
  have htagEq : cbcMacFamily family sk (b0 ++ b1) =
      cbcMacFamily family sk (List.replicate (2 * n) false) := by
    rw [Nat.two_mul, List.replicate_add, cbcMacFamily, cbcMacFamily, hsk,
      cbcMacWord_append_block family hn sk (by simp [b0]) hb1Len,
      cbcMacWord_append_block family hn sk (by simp) (by simp), hzip]
  have htake : (cbcMacFamily family sk (List.replicate (2 * n) false)).take n =
      cbcMacFamily family sk (List.replicate (2 * n) false) :=
    List.take_of_length_le (hsk ▸ length_cbcMacWord_le family sk.length sk _)
  simp [hval, hne, htagEq, htake]

/-- CBC-MAC length-extension step for #5801 after [BonehShoup2023], Section 6.4.3 (printed
pp. 230–231). For any `family`, basic `cbcMacFamily family` fails
`MACSUFCMAOn (nonemptyBlockWordValid id (fun _ => 2))`. This also rules out `MACEUFCMAOn` by
`macSufCmaOn_iff_macEufCmaOn`. -/
theorem not_macSufCmaOn_cbcMacFamily (family : List Bool → List Bool → List Bool) :
    ¬ MACSUFCMAOn (nonemptyBlockWordValid id (fun _ => 2)) (cbcMacFamily family) := by
  intro hsec
  refine not_negligible_const one_ne_zero (negligible_of_eventually_le
    ((hsec cbcExtensionForger isOraclePPT_cbcExtensionForger).add_fun
      (hsec cbcShortTagForger isOraclePPT_cbcShortTagForger)) ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hval1 : nonemptyBlockWordValid id (fun _ => 2) n (List.replicate n false) = true :=
    nonemptyBlockWordValid_spec.mpr ⟨by simp [Nat.lt_of_lt_of_le Nat.zero_lt_one hn], by simp,
      by simp [Nat.le_mul_of_pos_left n (by decide : 0 < 2)]⟩
  have hval2 : nonemptyBlockWordValid id (fun _ => 2) n (List.replicate (2 * n) false) = true :=
    nonemptyBlockWordValid_of_length_eq (width := id) (ℓ := fun _ => 2) hn (by decide) _
      List.length_replicate
  rw [Game.advantage_pure_false, Game.advantage_pure_false, ← ENNReal.coe_le_coe,
    ENNReal.coe_one, ENNReal.coe_add, Game.succProbability, Game.succProbability,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_toNNReal (PMF.apply_ne_top _ _),
    eval_macSufCmaGameOn_oneQueryForger family _ hval1 _ cbcExtensionForger rfl,
    eval_macSufCmaGameOn_oneQueryForger family _ hval2 _ cbcShortTagForger rfl]
  simp only [PMF.bind_apply, PMF.pure_apply]
  rw [← tsum_add]
  calc (1 : ℝ≥0∞) = ∑' sk, (BitString.uniformList n) sk := (BitString.uniformList n).tsum_coe.symm
    _ ≤ ∑' sk, ((BitString.uniformList n) sk * _ + (BitString.uniformList n) sk * _) :=
      tsum_le_tsum fun sk => by
        by_cases hsupp : sk ∈ (BitString.uniformList n).support
        · have hskLen := BitString.length_of_mem_support_uniformList hsupp
          rw [← mul_add]
          refine le_mul_of_one_le_right zero_le ?_
          by_cases hge : n ≤ (family sk (List.replicate n false)).length
          · simp [cbcExtensionForger_wins_of_le hn hskLen hge]
          · simp [cbcShortTagForger_wins_of_lt hn hskLen (Nat.lt_of_not_le hge)]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hsupp]

/-- CBC-MAC length-extension step for #5801 after [BonehShoup2023], Section 6.4.3 (printed p. 231).
For every `family`, unmodified `cbcMacFamily family` fails
`PseudorandomFunctionOn (nonemptyBlockWordValid id (fun _ => 2)) id`. -/
theorem not_prfOn_cbcMacFamily (family : List Bool → List Bool → List Bool) :
    ¬ PseudorandomFunctionOn (nonemptyBlockWordValid id (fun _ => 2))
      id (cbcMacFamily family) := fun hprf =>
  not_macSufCmaOn_cbcMacFamily family
    (hprf.macSufCmaOn
      (computableInPolyTime_nonemptyBlockWordValid ComputableInPolyTime.id'
        (ComputableInPolyTime.const 2)))

/-! ### `MACScheme` Instances for Fixed-Block-Count Schedules -/

private noncomputable def detBlockMAC (blocks : ℕ → ℕ)
    (hblocks : ComputableInPolyTime blocks encUnary encUnary)
    (tagFamily : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => tagFamily p.1 p.2)
      (encProd encBits encBits) encBits) : MACScheme :=
  prfMACOver (fun n => blocks n * n) (by realize_ppt) tagFamily hpoly

private theorem eval_sufCmaGame_detBlockMAC (blocks : ℕ → ℕ)
    (hblocks : ComputableInPolyTime blocks encUnary encUnary)
    (tagFamily : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => tagFamily p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval ((detBlockMAC blocks hblocks tagFamily hpoly).sufCmaGame adversary n) =
      ProbComp.eval
        (macSufCmaGameOn (fun m q => q.length == blocks m * m) tagFamily adversary n) := by
  simp only [MACScheme.sufCmaGame, macSufCmaGameOn, ProbComp.eval_bind]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  have hskLen : sk.length = n := by
    simp only [detBlockMAC, prfMACOver, BitString.eval_sampleList] at hsk
    exact BitString.length_of_mem_support_uniformList hsk
  have horacle :
      (detBlockMAC blocks hblocks tagFamily hpoly).signingPairOracle n sk =
        macSigningPairOracleOn (fun m q => q.length == blocks m * m) tagFamily n sk := by
    funext ⟨⟨⟩, msg⟩ issued
    cases hm : msg.length == blocks n * n
    · simp [MACScheme.signingPairOracle, MACScheme.signingPairOracleOn, macSigningPairOracleOn,
        macChannelSigningOracleOn, detBlockMAC, prfMACOver, hm]
    · have hlen : msg.length = blocks n * n := beq_iff_eq.mp hm
      simp [MACScheme.signingPairOracle, MACScheme.signingPairOracleOn, macSigningPairOracleOn,
        macChannelSigningOracleOn, detBlockMAC, prfMACOver, prfOracle, hskLen, hlen]
  rw [horacle]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨(msg, tag), issued⟩ _ => ?_
  cases hm : msg.length == blocks n * n <;>
    simp [detBlockMAC, prfMACOver, hskLen, hm]

/-- Deterministic `MACScheme` authenticating `ℓ n * n`-bit (`ℓ n`-block) messages via basic zero-IV
CBC-MAC `cbcMacFamily family` ([BonehShoup2023], Section 6.3, pp. 223-225, construction p. 223, and
Section 6.4.1, Figure 6.3a, printed p. 226). Both `sign` and `verify` enforce exact fixed-block
message length `msg.length == ℓ sk.length * sk.length`. -/
noncomputable def cbcFixedBlockMAC (ℓ : ℕ → ℕ)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) : MACScheme :=
  detBlockMAC ℓ hℓ (cbcMacFamily family) (computableInPolyTime_cbcMacFamily hpoly)

/-- Message-length schedule of `cbcFixedBlockMAC ℓ`. -/
@[simp]
theorem cbcFixedBlockMAC_msgLen (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) (n : ℕ) :
    (cbcFixedBlockMAC ℓ hℓ family hpoly).msgLen n = ℓ n * n := by rfl

/-- Signing under `cbcFixedBlockMAC ℓ` evaluates `cbcMacFamily` on exact `ℓ sk.length`-block
messages and returns `[]` otherwise. -/
@[simp]
theorem cbcFixedBlockMAC_sign (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) (sk msg : List Bool) :
    (cbcFixedBlockMAC ℓ hℓ family hpoly).sign sk msg =
      pure (prfOracle (cbcMacFamily family) (ℓ sk.length * sk.length) sk msg) := by rfl

/-- Verification under `cbcFixedBlockMAC ℓ` checks both exact fixed-block message length
`msg.length == ℓ sk.length * sk.length` and tag equality with `cbcMacFamily`. -/
@[simp]
theorem cbcFixedBlockMAC_verify (ℓ : ℕ → ℕ) (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) (sk msg tag : List Bool) :
    (cbcFixedBlockMAC ℓ hℓ family hpoly).verify sk msg tag =
      ((msg.length == ℓ sk.length * sk.length) && (cbcMacFamily family sk msg == tag)) := by rfl

/-- Certified reduction from an adaptive forger against `cbcFixedBlockMAC ℓ` to a length-preserving
PRF distinguisher ([BonehShoup2023], Section 6.3 Theorem 6.2 and Section 6.4.1 Theorem 6.3). -/
def cbcFixedBlockMacToPrfDistinguisher (ℓ : ℕ → ℕ) (adversary : Forger) : OracleDistinguisher :=
  cbcMacToPrfDistinguisher ℓ
    (restrictLengthDistinguisher (fun n => ℓ n * n)
      (macToPrfOnDistinguisher (fun n msg => msg.length == ℓ n * n) id adversary))

/-- `cbcFixedBlockMacToPrfDistinguisher ℓ adversary` is uniform strict oracle PPT whenever `ℓ` is
unary polynomial-time and `adversary` is uniform strict oracle PPT. -/
theorem isOraclePPT_cbcFixedBlockMacToPrfDistinguisher {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT encBool (cbcFixedBlockMacToPrfDistinguisher ℓ adversary) :=
  isOraclePPT_cbcMacToPrfDistinguisher hℓ
    (isOraclePPT_restrictLengthDistinguisher (by realize_ppt)
      (isOraclePPT_macToPrfOnDistinguisher (by realize_ppt) ComputableInPolyTime.id' hadversary))

/-- `restrictLengthDistinguisher inLen adversary` preserves the query budget `Q`. -/
theorem isQueryBounded_restrictLengthDistinguisher (inLen : ℕ → ℕ)
    (adversary : OracleDistinguisher) {n Q : ℕ} {aux : List Bool}
    (hQ : (adversary n aux).IsQueryBounded Q) :
    (restrictLengthDistinguisher inLen adversary n aux).IsQueryBounded Q := by
  refine ProbOracleComp.IsQueryBounded.simulate (fun req => ?_) hQ
  unfold restrictLengthQuery guardFunctionOracleQuery ProbOracleComp.IsQueryBounded
  split_ifs
  · rw [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.isCostBounded_query _ _
  · exact OracleComp.IsCostBounded.pure [] 1

/-- `cbcFixedBlockMacToPrfDistinguisher ℓ adversary` issues at most `(Q + 1) * ℓ n` PRF queries
for a `Q`-query forger `adversary`. -/
theorem isQueryBounded_cbcFixedBlockMacToPrfDistinguisher (ℓ : ℕ → ℕ) (adversary : Forger)
    {n Q : ℕ} (hQ : (adversary n []).IsQueryBounded Q) :
    (cbcFixedBlockMacToPrfDistinguisher ℓ adversary n []).IsQueryBounded ((Q + 1) * ℓ n) :=
  isQueryBounded_cbcMacToPrfDistinguisher ℓ _
    (isQueryBounded_restrictLengthDistinguisher _ _
      (isQueryBounded_macToPrfOnDistinguisher _ id adversary hQ))

/-- **Concrete `SUFCMA` forgery bound for fixed-block-count basic CBC-MAC** ([BonehShoup2023],
Section 6.3 Theorem 6.2 and Section 6.4.1 Theorem 6.3, printed pp. 224 and 226–229): for `0 < ℓ n`,
`0 < n`, and a forger making at most `Q` signing queries, the `SUFCMA` forgery probability against
`cbcFixedBlockMAC ℓ hℓ family hpoly` is at most the PRF advantage of
`cbcFixedBlockMacToPrfDistinguisher ℓ adversary` plus
`(Q + 1) ^ 2 * (ℓ n) ^ 2 / (2 * 2 ^ n) + 1 / 2 ^ n`. -/
theorem succProbability_sufCmaGame_cbcFixedBlockMAC_le (ℓ : ℕ → ℕ)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    (adversary : Forger) {n Q : ℕ} (hn : 0 < n) (hpos : 0 < ℓ n)
    (hQ : (adversary n []).IsQueryBounded Q) :
    Game.succProbability
        (ProbComp.eval ((cbcFixedBlockMAC ℓ hℓ family hpoly).sufCmaGame adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family (cbcFixedBlockMacToPrfDistinguisher ℓ adversary) n))
        (ProbComp.eval (prfIdealGame id id (cbcFixedBlockMacToPrfDistinguisher ℓ adversary) n)) +
      ((Q : ℝ≥0) + 1) ^ 2 * (ℓ n : ℝ≥0) ^ 2 / (2 * 2 ^ n) +
      (1 : ℝ≥0) / 2 ^ n := by
  rw [cbcFixedBlockMAC, eval_sufCmaGame_detBlockMAC]
  have hmac := succProbability_macSufCmaGameOn_le
    (valid := fun m q => q.length == ℓ m * m)
    (fun key query hv => length_cbcMacFamily hlen key query (beq_iff_eq.mp hv ▸ dvd_mul_left _ _))
    adversary n
  have hsub := nonemptyBlockWordValid_of_length_eq (width := id) hn hpos
  let M := macToPrfOnDistinguisher (fun m msg => msg.length == ℓ m * m) id adversary
  rw [eval_prfRealGameOn_length_eq,
    ← eval_prfRealGameOn_restrictLengthDistinguisher (fun m => ℓ m * m)
      (fun key query hv =>
        length_cbcMacFamily hlen key query (nonemptyBlockWordValid_spec.mp hv).2.1) hsub M,
    eval_prfIdealGameOn_length_eq,
    ← eval_prfIdealGameOn_restrictLengthDistinguisher (fun m => ℓ m * m) hsub M] at hmac
  have hMRestQ : (restrictLengthDistinguisher (fun m => ℓ m * m) M n []).IsQueryBounded (Q + 1) :=
    isQueryBounded_restrictLengthDistinguisher _ M
      (isQueryBounded_macToPrfOnDistinguisher _ id adversary hQ)
  have hprf := advantage_cbcMac_le hlen ℓ
    (restrictLengthDistinguisher (fun m => ℓ m * m) M) hMRestQ
    (isPrefixFreeOn_restrictLengthDistinguisher _ M n)
  rw [Nat.cast_add, Nat.cast_one] at hprf
  exact hmac.trans (add_le_add hprf le_rfl)

/-- **Fixed-block-count basic CBC-MAC is `SUFCMA`-secure** ([BonehShoup2023], Section 6.3 Theorem
6.2 and Section 6.4.1 Theorem 6.3, printed pp. 224 and 226–229, specialized to fixed positive block
count `ℓ n`): for any `PseudorandomFunction family` and unary polynomial-time `ℓ` with
`∀ n, 0 < ℓ n`, `cbcFixedBlockMAC ℓ hℓ family hF.polyTime` satisfies `MACScheme.SUFCMA`. -/
theorem PseudorandomFunction.sufCma_cbcFixedBlockMAC
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hpos : ∀ n, 0 < ℓ n) :
    (cbcFixedBlockMAC ℓ hℓ family hF.polyTime).SUFCMA := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  obtain ⟨Q, -, hQPoly, hbounds⟩ := hadversary.exists_computable_queryBound
  have hQ (n : ℕ) : (adversary n []).IsQueryBounded (Q n) := by
    simpa only [List.length_nil, Nat.add_zero] using (hbounds n []).1
  have hprf := hF.secure (cbcFixedBlockMacToPrfDistinguisher ℓ adversary)
    (isOraclePPT_cbcFixedBlockMacToPrfDistinguisher hℓ hadversary)
  negligible eventually (Filter.eventually_ge_atTop 1).mono fun n hn =>
    succProbability_sufCmaGame_cbcFixedBlockMAC_le ℓ hℓ hF.polyTime hF.length_eq adversary
      hn (hpos n) (hQ n)

/-- Deterministic `MACScheme` authenticating `k n * n`-bit (`k n`-block, `k n = 0` permitted)
messages via length-prepended CBC-MAC `lengthPrependedCbcMacFamily family`. Both `sign` and
`verify` enforce exact fixed-block message length `msg.length == k sk.length * sk.length`. -/
noncomputable def lengthPrependedBlockMAC (k : ℕ → ℕ)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) : MACScheme :=
  detBlockMAC k hk (lengthPrependedCbcMacFamily family)
    (computableInPolyTime_lengthPrependedCbcMacFamily hpoly)

/-- Message-length schedule of `lengthPrependedBlockMAC k`. -/
@[simp]
theorem lengthPrependedBlockMAC_msgLen (k : ℕ → ℕ) (hk : ComputableInPolyTime k encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) (n : ℕ) :
    (lengthPrependedBlockMAC k hk family hpoly).msgLen n = k n * n := by rfl

/-- Signing under `lengthPrependedBlockMAC k` evaluates `lengthPrependedCbcMacFamily` on exact
`k sk.length`-block messages and returns `[]` otherwise. -/
@[simp]
theorem lengthPrependedBlockMAC_sign (k : ℕ → ℕ) (hk : ComputableInPolyTime k encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) (sk msg : List Bool) :
    (lengthPrependedBlockMAC k hk family hpoly).sign sk msg =
      pure (prfOracle (lengthPrependedCbcMacFamily family) (k sk.length * sk.length) sk msg) := by
  rfl

/-- Verification under `lengthPrependedBlockMAC k` checks both exact fixed-block message length
`msg.length == k sk.length * sk.length` and tag equality with `lengthPrependedCbcMacFamily`. -/
@[simp]
theorem lengthPrependedBlockMAC_verify (k : ℕ → ℕ) (hk : ComputableInPolyTime k encUnary encUnary)
    (family : List Bool → List Bool → List Bool)
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) (sk msg tag : List Bool) :
    (lengthPrependedBlockMAC k hk family hpoly).verify sk msg tag =
      ((msg.length == k sk.length * sk.length) &&
        (lengthPrependedCbcMacFamily family sk msg == tag)) := by rfl

/-- **`lengthPrependedBlockMAC` is `SUFCMA`-secure** at every unary polynomial-time block-count
schedule `k` (including `k n = 0` empty messages). -/
theorem PseudorandomFunction.sufCma_lengthPrependedBlockMAC
    {family : List Bool → List Bool → List Bool} (hF : PseudorandomFunction family)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary) :
    (lengthPrependedBlockMAC k hk family hF.polyTime).SUFCMA :=
  (hF.prfOver_lengthPrependedCbcMac hk).sufCma_prfMACOver (by realize_ppt) (by negligible)

end Cslib.Crypto
