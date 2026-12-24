/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.PRG.NonlinearGenerators

/-!
# Stream ciphers from LFSRs: the correlation and algebraic attacks
-/

register_result "majority-function-correlation" where
  title := "The majority function of three bits agrees with each input for 6 of the 8 inputs"
  topic := "cryptography"
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "The majority function's truth table and its correlation 3/4 with each input",
      locator := "4th edition, §4.8.1, pp. 123–124" }
  ]
  theorems := [Cslib.Crypto.PRG.NonlinearGenerators.card_majority_eq]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-23 UTC, against the 4th edition, §4.8, pp. \
    122–130, read as page images (agent review, not human review): PASS with notes, which were \
    applied."
  scope := "Over ℤ₂, with b the first input, majority b (x₀, x₁) = b x₀ + b x₁ + x₀ x₁ (the \
    majority of b, x₀, x₁) takes the value c for 3 of the 4 values of (x₀, x₁) when c = b and \
    for 1 when c ≠ b. So over all 8 inputs it agrees with the first input 6 times, and by symmetry \
    with each input; with uniform inputs that is the book's probability 3/4. Counting only; no \
    probability space."

register_result "correlation-attack-expected-agreement" where
  title := "Correlation attack on a combination generator: the expected agreement of a guess \
    with the keystream is largest exactly at the correct register"
  topic := "cryptography"
  original := true
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "The correlation attack on a combination generator (background)",
      locator := "4th edition, §4.8.1, pp. 123–127" }
  ]
  theorems := [
    Cslib.Crypto.PRG.NonlinearGenerators.card_mul_sum_card_agree,
    Cslib.Crypto.PRG.NonlinearGenerators.four_mul_sum_card_majority,
    Cslib.Crypto.PRG.NonlinearGenerators.four_mul_sum_card_majority_le,
    Cslib.Crypto.PRG.NonlinearGenerators.four_mul_sum_card_majority_eq_iff,
    Cslib.Crypto.PRG.NonlinearGenerators.correlation_attack]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-23 UTC, against the 4th edition, §4.8, pp. \
    122–130, read as page images (agent review, not human review): PASS with notes, which were \
    applied: the book assumes only equally likely input triples, and the bit count on p. 127 is a \
    bound it cites."
  scope := "A combining function f receives at each of N positions the attacked register's bit \
    and the other inputs, which are averaged over all values independently at each position. The \
    book assumes each input triple equally likely (p. 124); taking the other inputs independent \
    across positions is this formalization's model. Averaged so, the number of positions \
    where a guessed output g agrees with the keystream is the sum over positions of the fraction \
    of other inputs for which f gives g there, stated without division as card β times the sum \
    over all other inputs. For the majority function it is N/4 + A/2, A the positions where g \
    agrees with the register's true output; so it is at most 3N/4, with equality exactly when g \
    is the true output. For a register over ℤ₂ of order m ≤ N, guessing initial contents s', the \
    expected agreement is largest exactly when s' is the true s. Stinson-Paterson give the attack \
    (search each register alone, keeping the guess whose output agrees most often), its cost \
    2^L₁ + 2^L₂ + 2^L₃ and Example 4.5; they argue that a wrong guess agrees about half the time \
    and cite a suggested bound on how many bits suffice (p. 127). Those estimates and any \
    concentration bound are not formalized: this is about the expected agreement, not the \
    agreement on one keystream. No algorithm or running time is formalized."

register_result "filter-generator-linearization" where
  title := "Algebraic attack on a filter generator: each output is a polynomial of the filter's \
    degree in the initial contents, and independent linearized equations determine them"
  topic := "cryptography"
  original := true
  sources := [
    { paper := StinsonPaterson2019,
      theorem := "The algebraic attack on a filter generator by linearization (background)",
      locator := "4th edition, §4.8.2, pp. 127–130" }
  ]
  theorems := [
    Cslib.Crypto.PRG.NonlinearGenerators.comp_mem_degreeLE,
    Cslib.Crypto.PRG.NonlinearGenerators.mkSol_mem_degreeLE,
    Cslib.Crypto.PRG.NonlinearGenerators.filter_output_mem_degreeLE,
    Cslib.Crypto.PRG.NonlinearGenerators.exists_eq_add_sum,
    Cslib.Crypto.PRG.NonlinearGenerators.eq_of_linearization,
    Cslib.Crypto.PRG.NonlinearGenerators.card_monomials]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-23 UTC, against the 4th edition, §4.8, pp. \
    122–130, read as page images (agent review, not human review): PASS with notes, which were \
    applied: the book says O(m^d) values would be needed, not that they suffice."
  scope := "Over ℤ₂, for a linear recurrence of order m and a filter f of degree at most d \
    (a sum of products of at most d cells), the n-th output f(u n, …, u (n + m − 1)) is, as a \
    function of the initial contents, a sum of products of at most d of them (degreeLE m d). \
    Such a function is a constant plus a combination of the monomials in between one and d \
    cells, of which there are ∑_{i=1}^{d} (m choose i). If the outputs are such functions and the \
    matrix of their monomial coefficients is injective (d ≥ 1), two initial contents with the \
    same outputs are equal. Stinson-Paterson describe the attack (Table 4.7 and its matrix on \
    p. 128, linearization on p. 129, the count ∑_{i=1}^{d} (m choose i) on p. 130) and say that \
    O(m^d) keystream values would be needed; the number of outputs that make the equations \
    independent is not formalized, and no algorithm or running time is."
