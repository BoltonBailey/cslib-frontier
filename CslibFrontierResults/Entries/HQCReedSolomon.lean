/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.HQC.ReedSolomonGenerator

/-!
# Collected results: the HQC shortened Reed–Solomon codes
-/

register_result "hqc-shortened-reed-solomon" where
  title := "The HQC shortened Reed–Solomon generators are the narrow-sense generators, with \
    minimum distance 2t₁ + 1 and decoding from t₁ symbol errors"
  topic := "coding theory"
  sources := [
    { paper := HQC2026,
      theorem := "Definition 3.5.2, Table 6 and the generator polynomials g₁, g₃, g₅ of the \
        shortened Reed–Solomon codes sRS[46, 16, 31], sRS[56, 24, 33] and sRS[90, 32, 59]",
      locator := "§3.5.2, pp. 23–25" }
  ]
  theorems := [
    Cslib.Crypto.HQC.HQCReedSolomonInstance.generator_eq_nodal,
    Cslib.Crypto.HQC.HQCReedSolomonInstance.minDist_range,
    Cslib.Crypto.HQC.HQCReedSolomonInstance.bmForneyDecode_encode
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by opus-reviewer-1 (Claude Opus 5.5, \
    separate review \
    context, not human review), 2026-12-18, at an earlier revision of this change; the \
    changes made since are listed at the end of this note. Sources read: HQC specification \
    v5.1, printed \
    p. 7 (byte-to-field mapping), pp. 8-9 (Tables 1-2: field polynomial X^8+X^4+X^3+X+1, \
    alpha = 0x03), pp. 23-25 (Definition 3.5.2, Table 6, generators g1, g3, g5, systematic \
    encoding and RS.Encode), p. 26 (syndromes S_i = r(alpha^i), i = 1..2t1); Roth 2006, Ch. \
    5, Proposition 5.1 (p. 148), §5.2 (pp. 151-152, (5.4) and the generator), §5.3 (pp. \
    152-154, remaindering encoder, Figure 5.2), and Theorem 4.1 (p. 94). Declarations \
    opened: HQCReedSolomonInstance with capacity, messageLength, generatorBytes and encode; \
    generator_eq_nodal, minDist_range, decode_encode; SystematicCyclic.step, parity, encode; \
    minDist_range_encode, bmForneyDecode_encode; bmForneyDecode and \
    bmForneyDecode_eq_of_mem_cyclicCodeOfGen; hqcAlpha, orderOf_hqcAlpha; GF256.field and \
    equivBinaryField; leastIrreducible_eight (= polyOfCode 283 = 0x11b); Lagrange.nodal; \
    Code.minDist. Correspondence: the published coefficient lists equal the PDF byte for \
    byte (checked by script), and ofCoeffList of the bytes followed by the leading 1 is \
    low-degree-first, so generator_eq_nodal states g = prod_{j < 2t1} (X - alpha^(1+j)), \
    which is the specification's (X+alpha)...(X+alpha^(2t1)) in characteristic 2; the \
    product was also recomputed independently in GF(2^8) mod 0x11b with alpha = 3 (order \
    255) and matches all three instances. The register step agrees with RS.Encode lines \
    3-10: the gate is the message byte from the top plus the top register cell, the shift \
    adds gate times g[j], and the message goes in positions 2t1..n1-1. minDist_range states \
    that the image of p.encode (length k1+2t1, parity low, message high) has minDist exactly \
    2t1+1 (31, 33, 59), matching d1 in Table 6. decode_encode states that the library \
    Berlekamp-Massey-Chien-Forney decoder with locators alpha^i and syndromes at \
    alpha^1..alpha^(2t1) returns p.encode m from every received word within Hamming distance \
    t1, errors in any positions, matching the correcting capacity t1; the decoder never \
    receives m. No adversary or randomness; the code whose distance is proved is the same \
    encoder the decoding theorem uses, built from the published bytes; quantifiers are over \
    all three instances, all messages and all such received words; no assumptions. Accepted \
    deviations: factors written X - alpha^i; code words are vectors over BinaryField 8 \
    rather than byte arrays; the decoder is the library's, not RS.Decode. Not checked: the \
    byte-level RS.Encode/RS.Decode algorithms and any theorem equating them with these \
    definitions; the reference implementation and KATs; the internals of bmForneyDecode \
    beyond its merged correctness theorem; the HQC scheme around the code. Addendum by \
    opus-reviewer-3 (Claude Opus 5.5, separate review context, not human review), \
    2026-12-18: read Roth, Ch. 8, §8.5, p. 253, Proposition 8.7 (a cyclic [n, k, d] code \
    over GF(q) with gcd(n, q) = 1, alpha of multiplicative order n in the splitting field of \
    x^n - 1, and roots alpha^b, ..., alpha^(b+D-2) for some b and D >= 2, has d >= D) and \
    its two-line proof; minDist_range_encode applies it as le_minDist_cyclicCodeOfGen \
    (registered as bch-bound-min-distance) with the identity embedding, b = c = 1 and delta \
    = 2t1 + 1 at length 255 = orderOf alpha, where GF(2^8) already contains alpha (so Roth's \
    splitting field is the field itself) and gcd(255, 256) = 1, giving d >= 2t1 + 1 for the \
    length-255 code of multiples of g, and carries the bound to length k1 + 2t1 by \
    shortening (le_minDist_shorten), a step Roth does not state on that page; not checked: \
    Roth's proof through the BCH code of §8.4 (p. 250) or the library's Hartmann-Tzeng proof \
    route. Further independent agent source check by fable-reviewer-32 (Claude Fable 5.2, \
    separate review context, not human review), 2026-12-18: read HQC specification v5.1 \
    printed pp. 6-9 (§2.1, Tables 1-2) and pp. 23-27 (§3.5.2: Definition 3.5.2, Table 6, g1, \
    g3, g5, RS.Encode, the decoding description) and Roth 2006 Theorem 4.1 (p. 94), \
    Proposition 5.1 (p. 148), §5.2-§5.3 (pp. 151-154, (5.4), the generator polynomial, the \
    remaindering encoder and Figure 5.2) and Proposition 8.7 (p. 253); opened \
    generatorBytes, capacity, messageLength, HQC encode, \
    SystematicCyclic.step/parity/encode, minDist_range_encode, bmForneyDecode_encode, \
    minDist_range_le_of_systematic, Code.minDist, cyclicCodeOfGen, \
    le_minDist_cyclicCodeOfGen, bmForneyDecode and bmForneyDecode_eq_of_mem_cyclicCodeOfGen \
    (statements), hqcAlpha, polyOfCode, leastIrreducible_eight and Mathlib ofCoeffList and \
    Lagrange.nodal; confirmed by script that the three Lean byte lists equal the PDF \
    coefficients and by an independent GF(2^8) computation modulo 0x11b that each equals the \
    product of X - 3^j for j = 1..2t1 with 3 of order 255, that the register step agrees \
    with RS.Encode lines 3-10, and that the three registered statements match Definition \
    3.5.2, Table 6 and correcting capacity t1 with the deviations already listed; not \
    checked: the proof internals of bmForneyDecode and of the BCH bound, the byte-level \
    RS.Encode/RS.Decode, the reference implementation and KATs, and the HQC scheme around \
    the code. Further independent agent source check by fable-reviewer-36 (Claude Fable \
    5.2, separate review context, not human review), 2026-12-19: read HQC specification \
    v5.1 printed pp. 6-9 and 23-26 and Roth 2006 p. 94, p. 148, pp. 151-154 and p. 253; \
    compared the three byte lists with pp. 24-25, checked step, parity and encode against \
    RS.Encode lines 3-10, and found the three registered statements faithful to Definition \
    3.5.2, Table 6 and the correcting capacity t1. Changes after these checks: the third \
    theorem, called decode_encode above, is now \
    HQCReedSolomonInstance.bmForneyDecode_encode with the same statement; and the register \
    feedback is now the incoming symbol minus the top cell (the circuit of Roth's Figure 5.2 \
    with the state negated and the same output), which over the byte field equals the sum \
    the checks above describe, so the encoder is the same function on the HQC instances. \
    fable-reviewer-37 (Claude Fable 5.2, separate review context, not human review), \
    2026-12-19, checked this account at the revision with both changes: it re-read HQC \
    v5.1 pp. 23-26 and Tables 1-2 and Roth pp. 94, 148, 151-154 and 253, compared the byte \
    lists with pp. 24-25 by script, recomputed the three products in GF(2^8) modulo 0x11b, \
    elaborated that step equals the XOR register over BinaryField 8, and compared the \
    register with RS.Encode lines 3-10 on random messages for all three instances. \
    fable-reviewer-38 (Claude Fable 5.2, separate review context, not human review), \
    2026-12-19, at the same registered statements: re-read HQC v5.1 pp. 6-9 and 23-26 and \
    Roth pp. 94, 148, 151-154 (Figure 5.2 rendered) and 253, repeated the byte-list and \
    product checks by script, and confirmed the account of Figure 5.2 above. Evidence: the \
    source-audit record of these checks, which also reports a later check of the same \
    pages by fable-reviewer-43 (Claude Fable 5.2, separate review context, not human \
    review), 2026-12-19, is \
    https://github.com/cslib-community/cslib-frontier/pull/18421#issuecomment-7864393492"
  scope := "For each of the three HQC instances, the published low coefficients of g₁, g₃, g₅ \
    (bytes in the polynomial basis of GF(2)[X]/(X^8 + X^4 + X^3 + X + 1)), completed by the \
    leading 1, equal the product of X - α^(1 + j) for j < 2t₁, with α the byte 0x03 of \
    multiplicative order 255. The specification writes the factors as X + α^i, which is the same \
    in characteristic two. The systematic register code of length k₁ + 2t₁, with the 2t₁ parity \
    symbols in the low coordinates and the k₁ message symbols above them as in the specification, \
    has minimum distance exactly 2t₁ + 1 (31, 33, 59), matching Table 6. The library decoder \
    bmForneyDecode, with locators α^i and syndromes at α^1, …, α^(2t₁), returns the transmitted \
    codeword from every received word within Hamming distance t₁, with errors in any positions. \
    Background, not part of the statement: conventional Reed–Solomon codes, their generator \
    polynomial and the MDS property are Roth 2006, §5.2, pp. 151–152, and Proposition 5.1, \
    p. 148. Proof route: the distance upper bound is the Singleton bound \
    (Roth 2006, Theorem 4.1, p. 94) and the lower bound the BCH bound (Roth 2006, \
    Proposition 8.7, p. 253). Not covered: the byte-level RS.Encode and RS.Decode \
    algorithms of the specification, their \
    error-locator and error-value steps, or any statement about the full HQC scheme."
