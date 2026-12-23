/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Braverman.PolyHash

/-!
# Explicit polynomial-time `k`-wise independent polynomial-hash generator fooling `AC⁰`
-/

register_result "braverman-explicit-polytime-polyhash-ac0-prg" where
  title := "Explicit polynomial-time k-wise independent polynomial-hash generator fooling AC⁰"
  topic := "pseudorandomness and derandomization"
  sources := [
    { paper := Braverman2010,
      theorem := "Main Theorem and Corollary 2 (r(m, d, ε)-independence ε-fools depth-d size-m \
        AC⁰ circuits)",
      locator := "ECCC TR09-011 (2009, SHA-256 6f28e9e9), §1.2 p. 2 & §3 p. 9" },
    { paper := Vadhan2012,
      theorem := "Section 3.5.5, Construction 3.32 and Proposition 3.33 \
        (k-wise independent polynomial hash family)",
      locator := "Foundations and Trends in TCS 7(1–3), 2012 (author published PDF, \
        SHA-256 bf2ce542), Section 3.5.5, printed p. 72 / PDF p. 75" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.Braverman.polyHashPRG_fools,
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_polyHashPRG,
    Cslib.Circuits.Boolean.Braverman.length_polyHashPRG,
    Cslib.Circuits.Boolean.Braverman.seedLen_le,
    Cslib.Circuits.Boolean.Braverman.eventually_seedLen_lt
  ]
  corollaries := [
    Cslib.Circuits.Boolean.Braverman.isKWiseIndependentHash_polyHashPRG,
    Cslib.Circuits.Boolean.Braverman.one_div_two_pow_ac0ParamQ_le,
    Cslib.Circuits.Boolean.Braverman.ac0Independence_le,
    Cslib.Circuits.Boolean.Braverman.computableInPolyTime_seedLen
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent 6-point primary-source check at head \
    2af866a86f3d8bcd0e587eb0eeeec25ce6384153 (not human review): verified against Braverman \
    (Jan 30, 2009 ECCC TR09-011, SHA-256 prefix 6f28e9e9, §1.1 p. 1, §1.2 p. 2 Main Theorem & \
    Cor. 2, §3 p. 9; published JACM 2010 pagination remains outside the verified locator) and \
    Vadhan (2012 author-hosted published PDF, Dec 12, SHA-256 prefix bf2ce542, §3.5.5 Def. 3.31, \
    Constr. 3.32, Prop. 3.33, printed p. 72 / PDF p. 75); historical credit: WegmanCarter1981 \
    (paywalled JCSS 1981). Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21030#issuecomment-7975305751."
  scope := "Packages the closed bit-level polynomial-hash AC⁰ PRG polyHashPRG d Δ m seed (length m \
    via length_polyHashPRG) with explicit seed length seedLen d Δ m = ac0Independence d Δ m * \
    ac0FieldWidth m, evaluating degree-< k polynomials over BinaryField (ac0FieldWidth m) via \
    Horner's method (Vadhan2012 §3.5.5, Construction 3.32 / Proposition 3.33; historical credit: \
    WegmanCarter1981). Here isKWiseIndependentHash_polyHashPRG instantiates 1-bit outputs over \
    Fin m with width ac0FieldWidth m = max ⌈log₂(m + 1)⌉ 2 (rather than Vadhan Corollary 3.34's \
    general {0,1}^n → {0,1}^m family with k · max{n, m} bits). Certifies end-to-end native \
    MultiTapeTM polynomial-time computability computableInPolyTime_polyHashPRG (and \
    computableInPolyTime_seedLen) from unary output length encUnary m and seed bits encBits, \
    explicit polylogarithmic seed-length upper bound seedLen_le \
    (O((log₂(m + 1) + 1) ^ ((2 * Δ + 3) * (Δ + 7) + 2))), and eventual nontrivial stretch \
    eventually_seedLen_lt (∀ᶠ m, seedLen d Δ m < m). Proves polyHashPRG_fools without any explicit \
    FanInAtMost premise (via Unbounded.dedup for d ≥ 1 and direct 4-wise independence for size ≤ 1 \
    when d = 0): for every m-input unbounded-fan-in AC⁰ circuit of size ≤ (m + 1)^d and depth ≤ Δ \
    (depth counting negations and constants, matching Braverman.Fooling), uniform \
    seedLen d Δ m-bit seeds fool the circuit to additive error at most 1 / 2 ^ ac0ParamQ d m ≤ \
    min (1 / 16) (1 / (2 * (m + 1)^d)) (one_div_two_pow_ac0ParamQ_le). Deviations from \
    Braverman2010 Corollary 2: inverse-polynomial error 1 / 2 ^ ac0ParamQ d m (rather than a \
    separate free parameter ε), this library's own constants and quadratic depth exponent \
    (2 * Δ + 3) * (Δ + 7) + 1 (weaker than Braverman's), and fixed (d, Δ) parameters outside the \
    TM input with unary output length encUnary m."
