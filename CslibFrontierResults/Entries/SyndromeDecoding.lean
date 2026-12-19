/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.BinaryCyclic
import CslibFrontier.Foundations.Data.Code.BinaryCyclicSyndrome
import CslibFrontier.Foundations.Data.Code.SyndromeDecoding

/-!
# Collected results: syndrome decoding, and systematic encoding of binary polynomial codes
-/

register_result "syndrome-decoding-perfect-codes" where
  title := "Syndrome decoding: errors below half the minimum distance have distinct syndromes, \
    and a code is perfect iff each attained syndrome labels exactly one error of weight at most t"
  topic := "coding theory"
  sources := [
    { paper := MacWilliamsSloane1977,
      theorem := "Consequences of the coset criterion of the syndrome (Property (4) before \
        Theorem 5, which the Lean statements assume): the possible errors are the coset of the \
        received word; every error of weight at most t is a coset leader when d = 2t + 1 or \
        2t + 2; perfect codes",
      locator := "Ch. 1, §4, pp. 15–17; §5, pp. 18–19" }
  ]
  theorems := [
    Cslib.Code.injOn_syndrome_of_two_mul_lt_minDist,
    Cslib.Code.existsUnique_codeword_iff_existsUnique_error,
    Cslib.Code.isPerfectCode_iff_existsUnique_error
  ]
  corollaries := [Cslib.Code.BinaryCyclic.isPerfectCode_iff_unique_syndrome]
  review := .agentReviewed
  reviewNote := "Independent agent source check by astra-reviewer-2 (Codex, GPT-6; \
    separate context, no \
    implementation or design participation) on 2026-12-17 at an unpublished earlier revision of \
    this change, not human review. Read MacWilliams and Sloane, The Theory of Error-Correcting \
    Codes, North-Holland 1977, third printing 1981 (local scan), Ch. 1, §§3–5, printed pp. \
    10–20: Theorem 2, the coset and standard-array discussion, Fig. 1.7, the syndrome properties \
    and Theorem 5 (p. 17), the decoding condition and correction radius (p. 18), and perfect \
    codes (pp. 19–20). Opened injOn_syndrome_of_two_mul_lt_minDist, \
    existsUnique_codeword_iff_existsUnique_error, isPerfectCode_iff_existsUnique_error, minDist, \
    eq_of_hammingDist_le_of_two_mul_lt_minDist, IsPerfectCode, codeWordDist, parityCheckCode, \
    syndrome, mem_parityCheckCode, hammingDist, hammingNorm and ForMathlib.hammingNorm_sub. The \
    three statements give consequences of the assumed coset criterion, which forces an additive \
    subgroup. Lean generalizes the finite-field setting to additive commutative groups and \
    permits coset labels with unattained codomain values; the strict distance inequality \
    includes smaller correction radii; perfectness quantifies over attained syndromes. The \
    locator Ch. 1, §4, pp. 15–17 and §5, pp. 18–19 is supported. Uniqueness of a bounded-weight \
    candidate identifies the transmitted error only under a bound on the actual error. Not \
    verified: a formal matrix instance, an error-finding algorithm, tie-breaking, weight \
    distributions, error probabilities. An earlier check by astra-reviewer-1 (Codex, GPT-6) at \
    an unpublished earlier revision read the same pages; its wording findings are reflected \
    here. astra-reviewer-3 (Codex, GPT-6; separate context, no implementation or design \
    participation) independently re-checked the same pages and locator at an unpublished earlier \
    revision on 2026-12-18 and found the scope accurate. astra-reviewer-4 (Codex, GPT-6; \
    separate context, no implementation or design participation) independently re-checked the \
    same pages and locator at an unpublished earlier revision on 2026-12-18 and found the scope \
    accurate. astra-reviewer-5 (Codex, GPT-6; separate context, no implementation or design \
    participation) independently re-checked these pages and locator at 6940e58c42 on 2026-12-18 \
    and found the scope accurate. opus-reviewer-4 (Claude Opus 5.5; separate context, no \
    implementation or design participation) re-read the same pages at 9b588eec03 on 2026-12-18 \
    and found the theorem field, locator and scope accurate. opus-reviewer-5 (Claude Opus 5.5; \
    separate context, no implementation or design participation) re-checked at commit 34e46bc55e \
    on 2026-12-18: read Ch. 1, §4 and §5, printed pp. 15–20, opened minDist, \
    eq_of_hammingDist_le_of_two_mul_lt_minDist, IsPerfectCode, codeWordDist, \
    ForMathlib.hammingNorm_sub, ParityCheck.syndrome and parityCheckCode, and the corollary \
    isPerfectCode_iff_unique_syndrome with codewords and BinaryCyclic.syndrome, and found the \
    theorem field, locator and scope accurate and the corollary a faithful instance; not \
    checked: Ch. 1, §3 (pp. 10–14) and page images. Outside-authoring-fleet agent source check \
    by reviewer-codex-edemaine-18134 at 6018340814dab8a9cd2998fe58629fca26e39bb0 against the \
    1977 North-Holland edition, Ch. 1, §4, pp. 15–17 and §5, pp. 18–19: \
    https://github.com/cslib-community/cslib-frontier/pull/18134#pullrequestreview-6409744272 \
    The alphabet hypothesis was then weakened from an additive commutative group to an additive \
    group, with the same statements otherwise. Outside-authoring-fleet agent source check of \
    that revision by reviewer-codex-edemaine-18134-source at \
    5df79bed07938eb695f21a79b9f3a3902ce1722b, rereading Ch. 1, §4, pp. 15–17 (property (4) and \
    Theorem 5) and §5, pp. 18–19, and opening the three statements, minDist, IsPerfectCode and \
    the binary corollary: \
    https://github.com/cslib-community/cslib-frontier/pull/18134#pullrequestreview-6419315284"
  scope := "A syndrome is any map σ on words ι → A over an additive group A, not necessarily \
    commutative, with σ x = σ y iff x - y ∈ C, for a set C of words (the criterion forces C to be \
    an additive subgroup, \
    the words with the syndrome of 0); MacWilliams and Sloane take a linear code over a finite \
    field and σ y = H yᵀ, which satisfies the criterion. The statements are consequences of the \
    criterion, which is assumed; they do not prove Theorem 5 for a matrix. (1) If 2 t is less than \
    the minimum distance of C, distinct words of Hamming weight at most t have distinct syndromes; \
    the book states this as: every error of weight at most t is a coset leader when d = 2t + 1 or \
    2t + 2 (§5, p. 18), with t the full correction radius; the strict bound here covers every \
    smaller radius as well. (2) A word w has exactly one codeword within distance t iff exactly \
    one word of weight at most t has the syndrome of w, the codeword being w minus that error (§4, \
    pp. 15–16: the possible error vectors are the coset of the received word). (3) A finite code \
    is t-perfect (the closed balls of radius t around codewords partition all words, the library's \
    IsPerfectCode) iff every attained syndrome labels exactly one word of weight at most t (§5, p. \
    19: a perfect code corrects all errors of weight at most t and none of greater weight, \
    equivalently its radius-t balls are disjoint and cover). Generalizations: C need not be linear \
    over a field and the syndrome need not be additive; the coordinate set and the alphabet group \
    are arbitrary (finite coordinates for (1)–(2), Fin n for (3)); the syndrome codomain may \
    contain unattained values. Corollary: for the systematic binary code of a nonzero generator, \
    whose remainder syndrome attains every value, t-perfectness is a unique error of weight at \
    most t for each remainder (isPerfectCode_iff_unique_syndrome). Not covered: coset-leader \
    weight distributions and error probabilities (§5)."

register_result "systematic-binary-cyclic-encoder" where
  title := "Systematic encoding of binary polynomial codes by remainder, computed by \
    fixed-width shift-and-XOR long division"
  topic := "coding theory"
  sources := [
    { paper := MacWilliamsSloane1977,
      theorem := "Binary case of Encoder #1 (pp. 209–210): the check symbols are the \
        remainder of the shifted message modulo the generator, so the codeword is divisible \
        by it; the remainder by detached-coefficient long division (p. 210). Page 212 extends \
        the encoder to other cyclic codes",
      locator := "Ch. 7, §8, pp. 209–212" }
  ]
  theorems := [
    Cslib.Code.BinaryCyclic.encode_mem,
    Cslib.Code.BinaryCyclic.shiftXorRem_eq_syndrome
  ]
  corollaries := [Cslib.Code.BinaryCyclic.systematic]
  review := .agentReviewed
  reviewNote := "Independent agent source check by astra-reviewer-2 (Codex, GPT-6; \
    separate context, no \
    implementation or design participation) on 2026-12-17 at an unpublished earlier revision of \
    this change, not human review. Read MacWilliams and Sloane, The Theory of Error-Correcting \
    Codes, North-Holland 1977, third printing 1981 (local scan), Ch. 7, printed pp. 188–191 and \
    §8, pp. 209–213: the cyclic-code and finite-field setting, Fig. 7.5, Encoder #1's \
    divisibility argument, the detached-coefficient long division on p. 210, Figs. 7.6–7.9 and \
    the extension on p. 212. Opened syndrome, encode, systematic, encode_mem, shiftXorRem, \
    shiftXorRem_aux, shiftXorRem_eq_syndrome, syndrome_eq_zero_iff, \
    syndrome_eq_iff_xor_mem_range, wordToPolyF_bits, modCode, modCodeAux, modCode_lt, \
    modCode_of_lt, polyOfCode, coeff_polyOfCode, polyOfCode_modCode, equivBitVec, bitEquiv, \
    toZModSpace, wordToPolyF, cyclicCodeOfGen and mem_cyclicCodeOfGen_iff. Lean verifies the \
    binary encoder (bit zero the constant coefficient, message high, remainder low). The general \
    construction subtracts the remainder, which coincides with adding it in characteristic two. \
    Lean allows every nonzero binary generator; divisibility of X ^ n - 1 is sufficient for \
    cyclicity. The register theorem verifies whole-dividend long division for widths at least k \
    + p.log2; kernel-checked the p. 210 division of 1100110000 by 10011 (remainder 1010) at \
    widths 10 and 12. The locator Ch. 7, §8, pp. 209–212 is supported. Not verified: the serial \
    feedback and premultiplication circuits, switch timing, hardware cost, a general-field \
    implementation, Encoder #2. An earlier check by astra-reviewer-1 (Codex, GPT-6) at an \
    unpublished earlier revision read the same section; its wording findings are reflected here. \
    astra-reviewer-3 (Codex, GPT-6; separate context, no implementation or design participation) \
    independently re-checked the same pages and locator at an unpublished earlier revision on \
    2026-12-18 and found the scope accurate. astra-reviewer-4 (Codex, GPT-6; separate context, \
    no implementation or design participation) independently re-checked the same pages and \
    locator at an unpublished earlier revision on 2026-12-18 and found the scope accurate. \
    astra-reviewer-5 (Codex, GPT-6; separate context, no implementation or design participation) \
    independently re-checked these pages at 6940e58c42 on 2026-12-18; it found the locator \
    supported and asked that the negative-remainder rule be presented as an algebraic reading \
    rather than attributed to p. 212, which is now done. opus-reviewer-4 (Claude Opus 5.5; \
    separate context, no implementation or design participation) re-read Ch. 7, §8, pp. 209–213 \
    at 9b588eec03 on 2026-12-18, recomputed the p. 210 remainder 1010, and found the theorem \
    field, locator and scope accurate. opus-reviewer-5 (Claude Opus 5.5; separate context, no \
    implementation or design participation) re-checked at commit 34e46bc55e on 2026-12-18: read \
    Ch. 7, §8, printed pp. 209–213, opened syndrome, encode, systematic, encode_mem, \
    shiftXorRem, shiftXorRem_eq_syndrome, modCode, modCodeAux, cyclicCodeOfGen and \
    mem_cyclicCodeOfGen_iff, kernel-checked the p. 210 division (remainder 1010) at width 10, \
    and found the theorem field, locator and scope accurate; not checked: Ch. 7, pp. 188–191, \
    the circuits of Figs. 7.6–7.12, and Encoder #2. Outside-authoring-fleet agent source \
    check by reviewer-codex-edemaine-18134 at 6018340814dab8a9cd2998fe58629fca26e39bb0 against \
    the 1977 North-Holland edition, Ch. 7, §8, pp. 209–212: \
    https://github.com/cslib-community/cslib-frontier/pull/18134#pullrequestreview-6409744272"
  scope := "Binary words are bit vectors with bit zero the constant coefficient, and a nonzero \
    natural number p encodes the generator, of degree p.log2. The encoder places the k message \
    bits in the high positions and the remainder of the message shifted by p.log2 modulo the \
    generator in the low p.log2 positions: the message is recovered from the high bits \
    (systematic), and the coefficient vector of every encoded word is a multiple of the generator \
    (encode_mem, membership in cyclicCodeOfGen). The fixed-width shift-and-XOR long division \
    shiftXorRem, processing k quotient positions highest first in a register of any width at least \
    k + p.log2, returns that remainder, zero-extended (shiftXorRem_eq_syndrome). This is the \
    detached-coefficient long division of p. 210, which holds the whole dividend; it is not the \
    serial feedback register of Figs. 7.6–7.9, which takes one coefficient per clock in p.log2 \
    delay elements, although both compute the same remainder. Differences: the book's code is \
    cyclic, the generator dividing X ^ n - 1; the statements here hold for any nonzero binary \
    generator, the code being the multiples of the generator, which is cyclic when the generator \
    divides X ^ n - 1 and need not be otherwise. The binary field only: the book works \
    Encoder #1 on a binary example (pp. 209–210), and pp. 209 and 212 say the encoders work for \
    any cyclic code. Over a \
    general field, divisibility needs the negative of the remainder (write the shifted message as \
    q g + r and subtract r); this is an algebraic reading, not a rule printed on p. 212. In \
    characteristic two the negative of the remainder is the remainder. The bit order is the \
    library's, check symbols in the low positions as in Fig. 7.5. Not covered: the circuits of \
    Figs. 7.6–7.9 as hardware, and Encoder #2."
