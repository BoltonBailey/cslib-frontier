/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Basic
public import CslibFrontier.Crypto.Computational.Homomorphic.Leveled.Security
public import CslibFrontier.Crypto.Computational.Homomorphic.Evaluation
import CslibFrontier.Crypto.Computational.Homomorphic.Evaluation.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Layered.Padding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Correct, compact, efficient and secure acyclic leveled encryption

This module proves correctness, budget-independent widths, uniform native polynomial-time
efficiency, compact decryption circuits, and the complete bootstrapping endpoints for the
depth-budgeted leveled scheme `Leveled.scheme`.

The actual acyclic sampler and padded evaluator satisfy `Scheme.Correct` for every Boolean
circuit within the chosen depth budget, with fresh ciphertexts decrypting at the initial
endpoint and evaluated ciphertexts at the final endpoint (with multi-hop level-indexed
evaluation via `evaluateHop`). Secret keys have width `3 * secretWidth n + 1` and ciphertexts
have width `ciphertextWidth n + 1`, independent of the depth budget. All native certificates
are uniform in the unary security parameter and depth budget, charging complete key artifacts,
circuit codes, and ciphertext lists. Compactness provides both nonuniform (`P/poly`) and
uniformly generated polynomial-size circuits for the complete tagged decryption algorithm.

## Main definitions

* `Cslib.Crypto.Homomorphic.Leveled.encEvaluateInput`: framed evaluator input
  `(1ⁿ, pk, C, cts)`.

## Main results

* `Cslib.Crypto.Homomorphic.Leveled.evaluateHop_spec`,
  `Cslib.Crypto.Homomorphic.Leveled.evaluateHop_twoHop_spec`: single- and two-hop evaluation
  correctness along the key chain.
* `Cslib.Crypto.Homomorphic.Leveled.correct`: perfect correctness of `scheme D budget`.
* `Cslib.Crypto.Homomorphic.Leveled.fixedWidth`: budget-independent secret and ciphertext widths.
* `Cslib.Crypto.Homomorphic.Leveled.isPPTOn_keyGen`, `isPPTOn_encrypt`,
  `computableInPolyTime_decrypt`, `isPPTOn_evaluateHop`, `isPPTOn_evaluate`: uniform native
  polynomial-time certificates.
* `Cslib.Crypto.Homomorphic.Leveled.exists_decrypt_parameter_bound`,
  `Cslib.Crypto.Homomorphic.Leveled.exists_decrypt_circuits`,
  `Cslib.Crypto.Homomorphic.Leveled.exists_uniform_decrypt_circuits`: budget-independent compact
  decryption bounds and circuit families.
* `Cslib.Crypto.Homomorphic.Leveled.correct_fixedWidth_indCPA`: a correct, secure constructed
  scheme with exact polynomial secret and ciphertext widths independent of the depth budget.
* `Cslib.Crypto.Homomorphic.Leveled.exists_scheme_of_polynomiallyBounded`: every polynomially
  bounded depth family is covered by an actual efficient and secure scheme.
* `Cslib.Crypto.Homomorphic.Leveled.schemeFamily_spec`: the depth-indexed family
  `fun d => scheme D (fun _ => d)` satisfies Gentry's Definition 3 with one uniform polynomial
  clock in `(n, d)` jointly across all depths.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Sections 1.1 and 2,
  Theorems 3 and 4][Gentry2009]
* [C. Gentry, S. Halevi, and V. Vaikuntanathan, *$i$-Hop Homomorphic Encryption and
  Rerandomizable Yao Circuits*][GentryHaleviVaikuntanathan2010]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

public section

namespace Cslib.Crypto.Homomorphic.Leveled

open Circuits Circuits.Boolean Probability Turing.MultiTapeTM

/-- Input `(1ⁿ, pk, C, cts)` of a homomorphic circuit evaluator: the unary security parameter `n`,
public-key word `pk`, and 1-output Boolean circuit `C` are framed in right-nested order before the
input ciphertext list `cts`, with no tag bits. -/
abbrev encEvaluateInput :
    ℕ × List Bool × (Σ m, Circuit Boolean.signature m 1) × List (List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))

/-! ### Correctness and fixed widths -/

section Correctness

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)

/-- The serialized keys come from an actual supported acyclic chain. -/
theorem mem_support_keyGen_iff (n budget : ℕ) (output : List Bool × List Bool) :
    output ∈ (ProbComp.eval (keyGen E n budget)).support ↔
      ∃ keys links, (keys, links) ∈
        (ProbComp.eval (E.generateKeyChain n (2 * budget))).support ∧
        keyPair (2 * budget) keys links = output := by
  simp only [keyGen, ProbComp.eval_map, PMF.mem_support_map_iff, Prod.exists]

/-- A false tag selects the initial endpoint on valid payloads. -/
theorem decrypt_false (n : ℕ) (first last payload : List Bool)
    (hfirst : first.length = secretWidth n) (hpayload : payload.length = ciphertextWidth n) :
    decrypt D n (encSecretKey (first, last)) (false :: payload) =
      E.decrypt n first payload := by
  simpa only [decrypt, secretKeyDecoder_decode_enc, List.headD_cons, Bool.false_eq_true,
    ↓reduceIte, List.tail_cons] using D.correct n first payload hfirst hpayload

/-- A true tag selects the final endpoint on valid payloads. -/
theorem decrypt_true (n : ℕ) (first last payload : List Bool)
    (hlast : last.length = secretWidth n) (hpayload : payload.length = ciphertextWidth n) :
    decrypt D n (encSecretKey (first, last)) (true :: payload) =
      E.decrypt n last payload := by
  simpa only [decrypt, secretKeyDecoder_decode_enc, List.headD_cons, ↓reduceIte,
    List.tail_cons] using D.correct n last payload hlast hpayload

/-- Evaluating a circuit of depth at most `step` starting at depth offset `offset` (`2 * offset`
into a generated chain of depth `2 * total`) advances the wire invariant to key
`2 * (offset + step)` and preserves the ordered output vector. -/
theorem encryptedWires_evaluateCircuit_drop (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (n total offset step : ℕ) (keys : List (List Bool × List Bool))
    (links : List (List (List Bool)))
    {inputCount outputCount : ℕ} (c : Circuit signature inputCount outputCount)
    (hstep : c.depth ≤ step) (htotal : offset + step ≤ total)
    (hchain : (keys, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * total))).support)
    (x : Fin inputCount → Bool) (inputs : List (List Bool))
    (hinputs : E.EncryptedWires ciphertextWidth n (keys.getD (2 * offset) ([], [])).2
      (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evaluateCircuit D n step ((keys.map Prod.fst).tail.drop (2 * offset))
        (links.drop (2 * offset)) inputs inputCount c.code)).support) :
    E.EncryptedWires ciphertextWidth n (keys.getD (2 * (offset + step)) ([], [])).2
      (List.ofFn (c.eval interpretation x)) outputs := by
  have hlength :
      (Layered.padTo inputCount (2 * step) (Layered.compile inputCount c.code).1).length =
        2 * step :=
    Layered.length_padTo_of_le _ _ _ (Layered.length_compile c ▸ Nat.mul_le_mul_left 2 hstep)
  supp_cases houtputs [evaluateCircuit] with ⟨row, hrow, rfl⟩
  have h := Scheme.encryptedWires_evaluateLayers_drop D hE hwidth hD n (2 * total) (2 * offset) keys
    links (Layered.padTo inputCount (2 * step) (Layered.compile inputCount c.code).1)
    (by omega) hchain (List.ofFn x) inputs hinputs
    (by simpa only [List.length_ofFn] using (Layered.wellFormed_compile c).padTo (2 * step))
    row hrow
  rw [show Layered.eval (List.ofFn x)
      (Layered.padTo inputCount (2 * step) (Layered.compile inputCount c.code).1) =
        Layered.eval (List.ofFn x) (Layered.compile inputCount c.code).1 by
      simpa only [List.length_ofFn] using
        Layered.eval_padTo (List.ofFn x) (2 * step) (Layered.compile inputCount c.code).1,
    hlength, ← Nat.mul_add] at h
  simpa only [Layered.readPositions_eval_compile] using
    h.select (outputs := (Layered.compile inputCount c.code).2)
      (by simpa only [Layered.length_eval, List.length_ofFn] using Layered.outputs_valid_compile c)

/-- Padding reaches the budget's final key and preserves the original ordered output vector. -/
theorem encryptedWires_evaluateCircuit (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (n budget : ℕ) (keys : List (List Bool × List Bool)) (links : List (List (List Bool)))
    {inputCount outputCount : ℕ} (c : Circuit signature inputCount outputCount)
    (hbudget : c.depth ≤ budget)
    (hchain : (keys, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * budget))).support)
    (x : Fin inputCount → Bool) (inputs : List (List Bool))
    (hinputs : E.FreshInputs n (keys.getD 0 ([], [])).1 (List.ofFn x) inputs)
    (outputs : List (List Bool))
    (houtputs : outputs ∈ (ProbComp.eval
      (evaluateCircuit D n budget (keys.tail.map Prod.fst) links inputs
        inputCount c.code)).support) :
    E.EncryptedWires ciphertextWidth n (keys.getD (2 * budget) ([], [])).2
      (List.ofFn (c.eval interpretation x)) outputs := by
  have hfirst := E.key_mem_support_of_generatedChain hchain (Nat.zero_le _)
  simpa only [Nat.zero_add] using
    encryptedWires_evaluateCircuit_drop D hE hwidth hD n budget 0 budget keys links c hbudget
      (Nat.zero_add budget).le hchain x inputs (hinputs.encryptedWires hE hwidth hfirst) outputs
      (by simpa only [Nat.mul_zero, List.drop_zero, List.map_tail] using houtputs)

/-- Removing fresh tags gives fresh base ciphertexts under the initial public key. -/
theorem freshInputs_tail {budget : ℕ → ℕ} {n : ℕ} {pk bits : List Bool}
    {inputs : List (List Bool)} (h : (scheme D budget).FreshInputs n pk bits inputs) :
    E.FreshInputs n ((publicKeyDecoder.decode pk).1.getD 0 []) bits
      (inputs.map List.tail) := by
  rw [Scheme.FreshInputs, List.forall₂_map_right_iff]
  refine h.imp fun _ ciphertext hc => ?_
  change ciphertext ∈ (ProbComp.eval (encrypt E n pk _)).support at hc
  supp_cases hc [encrypt] with ⟨payload, hpayload, rfl⟩
  exact hpayload

private theorem encryptedWires_of_freshInputs (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) {budget : ℕ → ℕ} {n : ℕ}
    {chain : List (List Bool × List Bool)} {links : List (List (List Bool))}
    (hchain : (chain, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * budget n))).support)
    {bits : List Bool} {inputs : List (List Bool)}
    (hinputs : (scheme D budget).FreshInputs n (keyPair (2 * budget n) chain links).1 bits inputs) :
    E.EncryptedWires ciphertextWidth n (chain.getD 0 ([], [])).2 bits (inputs.map List.tail) := by
  have hin := freshInputs_tail D hinputs
  have hhead : (chain.map Prod.fst).getD 0 [] = (chain.getD 0 ([], [])).1 := by
    cases chain <;> rfl
  simp only [keyPair, publicKeyDecoder_decode_enc, hhead] at hin
  exact hin.encryptedWires hE hwidth (E.key_mem_support_of_generatedChain hchain (Nat.zero_le _))

/-- Evaluating one hop of depth at most `step` starting at offset `offset` produces a `true`-tagged
ciphertext of width `ciphertextWidth n + 1` whose payload decrypts under key `2 * (offset + step)`
to the evaluated circuit output. -/
theorem evaluateHop_spec (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (n total offset step : ℕ)
    (chain : List (List Bool × List Bool)) (links : List (List (List Bool)))
    (hchain : (chain, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * total))).support)
    (c : Σ m, Circuit signature m 1) (hstep : c.2.depth ≤ step) (htotal : offset + step ≤ total)
    (bits : List Bool) (inputs : List (List Bool)) (hbits : bits.length = c.1)
    (hinputs : E.EncryptedWires ciphertextWidth n (chain.getD (2 * offset) ([], [])).2
      bits (inputs.map List.tail))
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval
      (evaluateHop D n offset step (keyPair (2 * total) chain links).1 c inputs)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      ciphertext.headD false = true ∧
      E.decrypt n (chain.getD (2 * (offset + step)) ([], [])).2 ciphertext.tail =
        c.2.eval interpretation (BitString.ofList c.1 bits) 0 := by
  supp_cases hc [evaluateHop] with ⟨row, hrow, rfl⟩
  simp only [keyPair, publicKeyDecoder_decode_enc] at hrow
  have hout := (encryptedWires_evaluateCircuit_drop D hE hwidth hD n total offset step chain links
    c.2 hstep htotal hchain (BitString.ofList c.1 bits) (inputs.map List.tail)
    (by simpa only [BitString.ofFn_ofList hbits] using hinputs) row hrow).getD (i := 0) (by simp)
  refine ⟨by simpa only [List.length_cons, List.headD_eq_getD, Nat.add_right_cancel_iff]
    using hout.1, rfl, ?_⟩
  rw [List.tail_cons, List.headD_eq_getD]
  simpa using hout.2

/-- Pointwise hop evaluations at offset `offset` with step budget `step` advance `EncryptedWires`
on the stripped ciphertext payloads to `2 * (offset + step)`. -/
theorem encryptedWires_of_evaluateHop (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    {n total offset step : ℕ} {chain : List (List Bool × List Bool)}
    {links : List (List (List Bool))}
    (hchain : (chain, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * total))).support)
    (htotal : offset + step ≤ total) {midBits : List Bool} {mids : List (List Bool)}
    (hmids : List.Forall₂
      (fun bit mid =>
        ∃ (c : Σ m, Circuit signature m 1) (bits : List Bool) (inputs : List (List Bool)),
          c.2.depth ≤ step ∧
            bits.length = c.1 ∧
            E.EncryptedWires ciphertextWidth n (chain.getD (2 * offset) ([], [])).2
              bits (inputs.map List.tail) ∧
            mid ∈ (ProbComp.eval
              (evaluateHop D n offset step (keyPair (2 * total) chain links).1 c inputs)).support ∧
            c.2.eval interpretation (BitString.ofList c.1 bits) 0 = bit)
      midBits mids) :
    E.EncryptedWires ciphertextWidth n (chain.getD (2 * (offset + step)) ([], [])).2
      midBits (mids.map List.tail) := by
  rw [Scheme.EncryptedWires, List.forall₂_map_right_iff]
  exact hmids.imp fun _ mid ⟨c, bits, inputs, hstep, hbits, hinputs, hmid, heval⟩ => by
    have hspec := evaluateHop_spec D hE hwidth hD n total offset step chain links hchain c
      hstep htotal bits inputs hbits hinputs _ hmid
    refine ⟨?_, hspec.2.2.trans heval⟩
    rw [List.length_tail, hspec.1, Nat.add_sub_cancel]

/-- Final hop reaching the total budget `offset + step = budget n`: the output ciphertext has
width `ciphertextWidth n + 1` and decrypts under `(scheme D budget).decrypt` to the circuit
value. -/
theorem evaluateHop_final_spec (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (budget : ℕ → ℕ) (n offset step : ℕ)
    (chain : List (List Bool × List Bool)) (links : List (List (List Bool)))
    (hchain : (chain, links) ∈ (ProbComp.eval (E.generateKeyChain n (2 * budget n))).support)
    (hfinal : offset + step = budget n)
    (c : Σ m, Circuit signature m 1) (hstep : c.2.depth ≤ step)
    (bits : List Bool) (inputs : List (List Bool)) (hbits : bits.length = c.1)
    (hinputs : E.EncryptedWires ciphertextWidth n (chain.getD (2 * offset) ([], [])).2
      bits (inputs.map List.tail))
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval
      (evaluateHop D n offset step (keyPair (2 * budget n) chain links).1 c inputs)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      (scheme D budget).decrypt n (keyPair (2 * budget n) chain links).2 ciphertext =
        c.2.eval interpretation (BitString.ofList c.1 bits) 0 := by
  have hlast := E.key_mem_support_of_generatedChain hchain (Nat.le_refl _)
  have hspec := evaluateHop_spec D hE hwidth hD n (budget n) offset step chain links hchain c
    hstep (by omega) bits inputs hbits hinputs ciphertext hc
  rcases ciphertext with _ | ⟨tag, payload⟩
  · simp at hspec
  · obtain rfl : tag = true := by simpa using hspec.2.1
    refine ⟨hspec.1, ?_⟩
    change decrypt D n (encSecretKey _) (true :: payload) = _
    rw [decrypt_true D n _ _ _ (hwidth.secret_length n _ hlast) (by simpa using hspec.1)]
    simpa [hfinal] using hspec.2.2

/-- Two-hop leveled evaluation: first-hop circuits of depth at most `step₁` evaluated on fresh
inputs via `evaluateHop D n 0 step₁ keys.1`, followed by a second-hop circuit `outer` of depth at
most `step₂` evaluated on the intermediate ciphertexts via `evaluateHop D n step₁ step₂ keys.1`
with `step₁ + step₂ = budget n`, produces a ciphertext of width `ciphertextWidth n + 1` that
decrypts under `(scheme D budget).decrypt n keys.2` to the composed circuit value. -/
theorem evaluateHop_twoHop_spec (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth) (hD : Scheme.Bootstrappable D)
    (budget : ℕ → ℕ) (n step₁ step₂ : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((scheme D budget).keyGen n)).support)
    (hbudget : step₁ + step₂ = budget n)
    (outer : Σ m, Circuit signature m 1) (houter : outer.2.depth ≤ step₂)
    (midBits : List Bool) (mids : List (List Bool)) (hmidBits : midBits.length = outer.1)
    (hmids : List.Forall₂
      (fun bit mid =>
        ∃ (c : Σ m, Circuit signature m 1) (bits : List Bool) (inputs : List (List Bool)),
          c.2.depth ≤ step₁ ∧
            bits.length = c.1 ∧
            (scheme D budget).FreshInputs n keys.1 bits inputs ∧
            mid ∈ (ProbComp.eval (evaluateHop D n 0 step₁ keys.1 c inputs)).support ∧
            c.2.eval interpretation (BitString.ofList c.1 bits) 0 = bit)
      midBits mids)
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval (evaluateHop D n step₁ step₂ keys.1 outer mids)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      (scheme D budget).decrypt n keys.2 ciphertext =
        outer.2.eval interpretation (BitString.ofList outer.1 midBits) 0 := by
  obtain ⟨chain, links, hchain, rfl⟩ := (mem_support_keyGen_iff n (budget n) keys).1 hkeys
  refine evaluateHop_final_spec D hE hwidth hD budget n step₁ step₂ chain links hchain hbudget
    outer houter midBits mids hmidBits ?_ ciphertext hc
  simpa only [Nat.zero_add] using
    encryptedWires_of_evaluateHop D hE hwidth hD hchain (offset := 0) (step := step₁) (by omega)
      (hmids.imp fun _ _ ⟨c, bits, inputs, hstep, hbits, hinputs, hmid, heval⟩ =>
        ⟨c, bits, inputs, hstep, hbits,
          encryptedWires_of_freshInputs D hE hwidth hchain hinputs, hmid, heval⟩)

/-- Fresh ciphertexts have the tagged base width and decrypt under the initial endpoint. -/
theorem encrypt_spec (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (budget : ℕ → ℕ) (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((scheme D budget).keyGen n)).support)
    (bit : Bool) (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval ((scheme D budget).encrypt n keys.1 bit)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      (scheme D budget).decrypt n keys.2 ciphertext = bit := by
  obtain ⟨chain, links, hchain, rfl⟩ := (mem_support_keyGen_iff n (budget n) keys).1 hkeys
  have hfirst := E.key_mem_support_of_generatedChain hchain (Nat.zero_le _)
  change ciphertext ∈ (ProbComp.eval (encrypt E n _ bit)).support at hc
  supp_cases hc [encrypt] with ⟨payload, hpayload, rfl⟩
  have hhead : (chain.map Prod.fst).getD 0 [] = (chain.getD 0 ([], [])).1 := by
    cases chain <;> rfl
  simp only [keyPair, publicKeyDecoder_decode_enc, hhead] at hpayload
  have hlength := hwidth.encrypt_length n _ hfirst bit payload hpayload
  refine ⟨by simp [hlength], ?_⟩
  change decrypt D n (encSecretKey _) (false :: payload) = bit
  rw [decrypt_false D n _ _ _ (hwidth.secret_length n _ hfirst) hlength]
  exact hE.decrypt_encrypt n _ hfirst bit payload hpayload

/-- Every supported permitted evaluation has the tagged base width and decrypts at the common
final endpoint. This includes circuits whose actual depth is smaller than the chosen budget. -/
theorem evaluate_spec (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (budget : ℕ → ℕ) (n : ℕ)
    (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval ((scheme D budget).keyGen n)).support)
    (c : Σ m, Circuit signature m 1) (hbudget : (scheme D budget).permitted n c)
    (bits : List Bool) (inputs : List (List Bool)) (hbits : bits.length = c.1)
    (hinputs : (scheme D budget).FreshInputs n keys.1 bits inputs)
    (ciphertext : List Bool)
    (hc : ciphertext ∈ (ProbComp.eval ((scheme D budget).evaluate n keys.1 c inputs)).support) :
    ciphertext.length = ciphertextWidth n + 1 ∧
      (scheme D budget).decrypt n keys.2 ciphertext =
        c.2.eval interpretation (BitString.ofList c.1 bits) 0 := by
  obtain ⟨chain, links, hchain, rfl⟩ := (mem_support_keyGen_iff n (budget n) keys).1 hkeys
  dsimp only [scheme] at hc
  rw [← evaluateHop_zero] at hc
  exact evaluateHop_final_spec D hE hwidth hD budget n 0 (budget n) chain links hchain
    (Nat.zero_add _) c hbudget bits inputs hbits
    (encryptedWires_of_freshInputs D hE hwidth hchain hinputs) ciphertext hc

private theorem correct_and_fixedWidth (hE : E.Correct)
    (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (budget : ℕ → ℕ) :
    (scheme D budget).Correct ∧
      (scheme D budget).FixedWidth (fun n => 3 * secretWidth n + 1)
        (fun n => ciphertextWidth n + 1) := by
  have henc := encrypt_spec D hE hwidth budget
  have heval := evaluate_spec D hE hwidth hD budget
  refine ⟨⟨fun n keys hkeys bit ct hc => (henc n keys hkeys bit ct hc).2,
      fun n keys hkeys c hb bits ins hbits hins ct hc =>
        (heval n keys hkeys c hb bits ins hbits hins ct hc).2⟩,
    ⟨fun n keys hkeys => ?_,
      fun n keys hkeys bit ct hc => (henc n keys hkeys bit ct hc).1,
      fun n keys hkeys c hb bits ins hbits hins ct hc =>
        (heval n keys hkeys c hb bits ins hbits hins ct hc).1⟩⟩
  obtain ⟨chain, links, hchain, rfl⟩ := (mem_support_keyGen_iff n (budget n) keys).1 hkeys
  have hfirst := E.key_mem_support_of_generatedChain hchain (Nat.zero_le _)
  have hlast := E.key_mem_support_of_generatedChain hchain (Nat.le_refl _)
  simp only [keyPair, length_encSecretKey, hwidth.secret_length n _ hfirst,
    hwidth.secret_length n _ hlast]
  omega

/-- Bootstrappability constructs a correct scheme for every circuit within the depth budget.
No assumption of leveled correctness is used; the keys, padding, and evaluation are explicit. -/
theorem correct (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (budget : ℕ → ℕ) : (scheme D budget).Correct :=
  (correct_and_fixedWidth D hE hwidth hD budget).1

/-- Private key and ciphertext lengths are independent of both circuit size and depth budget.
Public key size and key-generation work may grow with the budget. -/
theorem fixedWidth (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hD : Scheme.Bootstrappable D) (budget : ℕ → ℕ) :
    (scheme D budget).FixedWidth (fun n => 3 * secretWidth n + 1)
      (fun n => ciphertextWidth n + 1) :=
  (correct_and_fixedWidth D hE hwidth hD budget).2

end Correctness

/-! ### Uniform native polynomial-time certificates -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

@[local fun_prop]
private theorem computableInPolyTime_publicKeyDecoder :
    ComputableInPolyTime publicKeyDecoder.decode encBits
      (encProd (encList encBits) (encList (encList encBits))) :=
  publicKeyDecoder.computableInPolyTime

/-- Serialize public projections and two secret endpoints, including the complete output words. -/
@[fun_prop]
theorem computableInPolyTime_keyPair {depth : α → ℕ}
    {keys : α → List (List Bool × List Bool)} {links : α → List (List (List Bool))}
    (hdepth : ComputableInPolyTime depth input encUnary)
    (hkeys : ComputableInPolyTime keys input (encList (encProd encBits encBits)))
    (hlinks : ComputableInPolyTime links input (encList (encList encBits))) :
    ComputableInPolyTime (fun a => keyPair (depth a) (keys a) (links a))
      input (encProd encBits encBits) := by
  realize_ppt [keyPair, encPublicKey, encSecretKey]

variable {E : Scheme}
  (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
  (hencrypt : IsPPTOn (encKeyedInput encBool) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {n budget : α → ℕ} {pk sk ciphertext : α → List Bool}

include hkeyGen hencrypt in
/-- The key sampler has one native clock uniform in both unary parameters. -/
@[fun_prop]
theorem isPPTOn_keyGen
    (hn : ComputableInPolyTime n input encUnary)
    (hbudget : ComputableInPolyTime budget input encUnary) :
    IsPPTOn input (encProd encBits encBits) (fun a => keyGen E (n a) (budget a)) := by
  realize_ppt [keyGen]

include hencrypt in
/-- Decode every public word, encrypt under its initial key, and add the fresh tag. -/
@[fun_prop]
theorem isPPTOn_encrypt {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBits (fun a => encrypt E (n a) (pk a) (bit a)) := by
  realize_ppt [encrypt]

variable {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)
  (hD : ComputableInPolyTime
    (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
    encUnary (Boolean.encCircuit 1))

include hD in
/-- Decryption is polynomial time on every encoded input and contains no budget parameter. -/
@[fun_prop]
theorem computableInPolyTime_decrypt
    (hn : ComputableInPolyTime n input encUnary)
    (hsk : ComputableInPolyTime sk input encBits)
    (hc : ComputableInPolyTime ciphertext input encBits) :
    ComputableInPolyTime (fun a => decrypt D (n a) (sk a) (ciphertext a))
      input encBool := by
  have _ := secretKeyDecoder.computableInPolyTime
  exact Boolean.computableInPolyTime_evalCircuit (hD.comp hn) (by realize_ppt [encSecretKey])

variable (hevaluate :
    IsPPTOn encEvaluateInput encBits (fun p => E.evaluate p.1 p.2.1 p.2.2.1 p.2.2.2))

include hencrypt hevaluate hD in
/-- Compile, pad, evaluate and select outputs uniformly in the full raw code and unary budget. -/
@[fun_prop]
theorem isPPTOn_evaluateCircuit {inputCount : α → ℕ}
    {publicKeys inputs : α → List (List Bool)} {links : α → List (List (List Bool))}
    {code : α → List (Boolean.Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hbudget : ComputableInPolyTime budget input encUnary)
    (hpks : ComputableInPolyTime publicKeys input (encList encBits))
    (hlinks : ComputableInPolyTime links input (encList (encList encBits)))
    (hinputs : ComputableInPolyTime inputs input (encList encBits))
    (hcount : ComputableInPolyTime inputCount input encUnary)
    (hcode : ComputableInPolyTime code input Boolean.encCode) :
    IsPPTOn input (encList encBits)
      (fun a => evaluateCircuit D (n a) (budget a) (publicKeys a) (links a) (inputs a)
        (inputCount a) (code a)) := by
  exact (Scheme.isPPTOn_evaluateLayers D hencrypt hevaluate hD hn hpks hlinks hinputs
    (by realize_ppt)).map_with (ComputableInPolyTime.mapWithInput (by realize_ppt)
      (ComputableInPolyTime.listGetD_binary [] (by realize_ppt) (by realize_ppt)))

include hencrypt hevaluate in
/-- Hop evaluation is strict PPT uniformly in the security parameter, depth offset, step budget,
public key, circuit, and input ciphertexts. -/
@[fun_prop]
theorem isPPTOn_evaluateHop
    (hcircuits : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1))
    {offset step : α → ℕ}
    {c : α → Σ m, Circuit Boolean.signature m 1}
    {inputs : α → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hoffset : ComputableInPolyTime offset input encUnary)
    (hstep : ComputableInPolyTime step input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hc : ComputableInPolyTime c input (Boolean.encCircuit 1))
    (hinputs : ComputableInPolyTime inputs input (encList encBits)) :
    IsPPTOn input encBits
      (fun a => evaluateHop D (n a) (offset a) (step a) (pk a) (c a) (inputs a)) := by
  have _ := (Boolean.computableInPolyTime_arity_code 1).fst'
  have _ := (Boolean.computableInPolyTime_arity_code 1).snd'
  realize_ppt [evaluateHop]

include hencrypt hevaluate hD in
/-- The actual scheme evaluator is strict PPT, including on malformed artifacts and on circuits
outside the chosen depth budget. The native certificate charges the complete circuit input. -/
@[fun_prop]
theorem isPPTOn_evaluate {c : α → Σ m, Circuit Boolean.signature m 1}
    {inputs : α → List (List Bool)}
    (hn : ComputableInPolyTime n input encUnary)
    (hbudget : ComputableInPolyTime budget input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hc : ComputableInPolyTime c input (Boolean.encCircuit 1))
    (hinputs : ComputableInPolyTime inputs input (encList encBits)) :
    IsPPTOn input encBits
      (fun a => evaluate D (n a) (budget a) (pk a) (c a) (inputs a)) := by
  have _ := (Boolean.computableInPolyTime_arity_code 1).fst'
  have _ := (Boolean.computableInPolyTime_arity_code 1).snd'
  realize_ppt [evaluate]

include hD in
/-- The circuit generator emits its input arity in unary. Its native runtime certificate
therefore bounds both base widths and the two derived widths polynomially in `n`, independently
of the depth budget. No separate polynomial-width assumption is needed. -/
theorem polynomiallyBounded_widths :
    PolynomiallyBounded (fun n => 3 * secretWidth n + 1) ∧
      PolynomiallyBounded (fun n => ciphertextWidth n + 1) := by
  have htotal : PolynomiallyBounded (fun n => secretWidth n + ciphertextWidth n) :=
    ((Boolean.computableInPolyTime_arity_code 1).fst'.comp hD).polynomiallyBounded
  have hsecret : PolynomiallyBounded secretWidth :=
    htotal.mono_of_le (fun n => Nat.le_add_right (secretWidth n) (ciphertextWidth n))
  have hciphertext : PolynomiallyBounded ciphertextWidth :=
    htotal.mono_of_le (fun n => Nat.le_add_left (ciphertextWidth n) (secretWidth n))
  constructor <;> fun_prop

include hkeyGen hencrypt in
/-- Substitute an efficiently computed unary depth budget into the constructed key generator. -/
@[fun_prop]
theorem isPPTOn_scheme_keyGen (budget : ℕ → ℕ)
    (hbudget : ComputableInPolyTime budget encUnary encUnary) :
    IsPPTOn encUnary (encProd encBits encBits) (scheme D budget).keyGen := by
  exact isPPTOn_keyGen hkeyGen hencrypt (by fun_prop) hbudget

include hencrypt in
/-- The constructed scheme's encryption certificate does not depend on computing its budget. -/
@[fun_prop]
theorem isPPTOn_scheme_encrypt (budget : ℕ → ℕ) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun (n, pk, bit) => (scheme D budget).encrypt n pk bit) := by
  apply isPPTOn_encrypt hencrypt <;> fun_prop

include hD in
/-- The constructed decryption algorithm and its polynomial clock are independent of the budget. -/
@[fun_prop]
theorem computableInPolyTime_scheme_decrypt (budget : ℕ → ℕ) :
    ComputableInPolyTime
      (fun ((n, sk, c) : ℕ × List Bool × List Bool) => (scheme D budget).decrypt n sk c)
      (encKeyedInput encBits) encBool := by
  apply computableInPolyTime_decrypt D hD <;> fun_prop

include hencrypt hevaluate hD in
/-- An efficient unary budget yields one uniform certificate for the constructed evaluator. -/
@[fun_prop]
theorem isPPTOn_scheme_evaluate (budget : ℕ → ℕ)
    (hbudget : ComputableInPolyTime budget encUnary encUnary) :
    IsPPTOn encEvaluateInput encBits
      (fun (n, pk, C, cts) => (scheme D budget).evaluate n pk C cts) := by
  apply isPPTOn_evaluate hencrypt D hD hevaluate <;> fun_prop

end PolyTime

/-! ### Compact decryption circuits -/

section Compactness

variable {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
  (D : DecryptionCircuits E secretWidth ciphertextWidth)
  (hD : ComputableInPolyTime
    (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
    encUnary (Boolean.encCircuit 1))

include hD in
/-- The native decryption computation has one time and space certificate for every depth budget.
On all words of the derived widths, both resources are bounded by a polynomial in the security
parameter alone. The native certificate itself covers arbitrary input words. -/
theorem exists_decrypt_parameter_bound :
    ∃ (time space : ℕ × List Bool × List Bool → ℕ) (bound : ℕ → ℕ),
      PolynomiallyBounded bound ∧
        (∀ budget : ℕ → ℕ, ComputableInTimeAndSpace
          (fun ((n, sk, c) : ℕ × List Bool × List Bool) => (scheme D budget).decrypt n sk c)
          (encKeyedInput encBits) encBool time space) ∧
        ∀ n (sk ciphertext : List Bool),
          sk.length = 3 * secretWidth n + 1 →
          ciphertext.length = ciphertextWidth n + 1 →
          time (n, sk, ciphertext) ≤ bound n ∧ space (n, sk, ciphertext) ≤ bound n := by
  obtain ⟨time, space, ht, hs, hdecrypt⟩ :=
    computableInPolyTime_scheme_decrypt D hD (fun _ => 0)
  obtain ⟨ct, dt, ht⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hs⟩ := polynomiallyBounded_iff_le.mp hs
  obtain ⟨hkey, hciphertext⟩ := polynomiallyBounded_widths D hD
  let N := fun n => 2 * n + 1 + (2 * (3 * secretWidth n + 1) + 1 + (ciphertextWidth n + 1))
  have hN : PolynomiallyBounded N := by
    unfold N
    fun_prop
  refine ⟨fun p => time ((encKeyedInput encBits) p).length,
    fun p => space ((encKeyedInput encBits) p).length,
    fun n => ct * (N n + 1) ^ dt + cs * (N n + 1) ^ ds, by fun_prop, fun _ => hdecrypt, ?_⟩
  intro n sk ciphertext hsk hc
  have hlength : (encKeyedInput encBits (n, sk, ciphertext)).length = N n := by simp [N, hsk, hc]
  exact ⟨(ht _).trans (hlength ▸ Nat.le_add_right _ _),
    (hs _).trans (hlength ▸ Nat.le_add_left _ _)⟩

include hD in
/-- The actual decoder, tag selection and base-circuit evaluation have polynomial-size circuits
on the derived key and ciphertext widths. One circuit family works for every depth budget, and
its specification includes every word of those widths, without a support or validity premise.
This is nonuniform circuit existence, not a circuit-generation certificate; see
`exists_uniform_decrypt_circuits` when `secretWidth` is computable in polynomial time in unary. -/
theorem exists_decrypt_circuits :
    ∃ circuits : ∀ n, Circuit Boolean.signature
        ((3 * secretWidth n + 1) + (ciphertextWidth n + 1)) 1,
      PolynomiallyBounded (fun n => (circuits n).size) ∧
        ∀ (budget : ℕ → ℕ) n (sk ciphertext : List Bool),
          sk.length = 3 * secretWidth n + 1 →
          ciphertext.length = ciphertextWidth n + 1 →
          (circuits n).eval Boolean.interpretation
              (BitString.ofList ((3 * secretWidth n + 1) + (ciphertextWidth n + 1))
                (sk ++ ciphertext)) 0 =
            (scheme D budget).decrypt n sk ciphertext := by
  obtain ⟨L, hL, hdecryptL⟩ :=
    Boolean.PPoly.exists_of_polyTime (computableInPolyTime_scheme_decrypt D hD (fun _ => 0))
  obtain ⟨c, p, hp, hc⟩ := Boolean.mem_PPoly_iff_exists_circuits.mp hL
  let K := fun n => 3 * secretWidth n + 1
  let C := fun n => ciphertextWidth n + 1
  let N := fun n => 2 * n + 1 + (2 * K n + 1 + C n)
  let parameter := fun n => BitString.ofList (2 * n + 1) (delimit (encUnary n))
  refine ⟨fun n =>
      ((c (N n)).comp (Boolean.substituteCircuit (Boolean.prependInputs (parameter n)))).comp
        (Boolean.substituteCircuit (Boolean.frameWiring (K n) (C n))), ?_, ?_⟩
  · obtain ⟨hK, hC⟩ := polynomiallyBounded_widths D hD
    have hN : PolynomiallyBounded N := by
      unfold N K C
      fun_prop
    exact (show PolynomiallyBounded (fun n => 2 + (2 + p (N n))) by fun_prop).mono_of_le fun n =>
      Nat.add_le_add_left (Nat.add_le_add_left (hc (N n)).1 2) 2
  · intro budget n sk ciphertext hsk hciphertext
    simp only [Circuit.eval_comp, Boolean.eval_substituteCircuit]
    rw [(hc (N n)).2]
    change L.slice (N n) _ = decrypt D n sk ciphertext
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, BitString.ofList_append hsk hciphertext,
      Boolean.substitute_prependInputs, List.ofFn_fin_append, Boolean.ofFn_substitute_frameWiring,
      BitString.ofFn_ofList hsk, BitString.ofFn_ofList hciphertext,
      BitString.ofFn_ofList (by simp : (delimit (encUnary n)).length = 2 * n + 1)]
    exact (hdecryptL (n, sk, ciphertext)).symm

include hD in
/-- When the base secret width is computable in polynomial time in unary, the actual decoder, tag
selection and base-circuit evaluation have a uniformly generated family of polynomial-size circuits
on the derived key and ciphertext widths. One circuit family and one native polynomial-time
generator work for every depth budget, and the specification covers all words of the prescribed
widths, without a support or validity premise. Since `hD` determines only the sum
`secretWidth n + ciphertextWidth n`, computing the wrapper arity
`(3 * secretWidth n + 1) + (ciphertextWidth n + 1)` and the split point between the secret key and
ciphertext uses `hsecret`. -/
theorem exists_uniform_decrypt_circuits
    (hsecret : ComputableInPolyTime secretWidth encUnary encUnary) :
    ∃ circuits : ∀ n, Circuit Boolean.signature
        ((3 * secretWidth n + 1) + (ciphertextWidth n + 1)) 1,
      ComputableInPolyTime
        (fun n => (⟨_, circuits n⟩ : Σ m, Circuit Boolean.signature m 1))
        encUnary (Boolean.encCircuit 1) ∧
      PolynomiallyBounded (fun n => (circuits n).size) ∧
      ∀ (budget : ℕ → ℕ) n (sk ciphertext : List Bool),
        sk.length = 3 * secretWidth n + 1 →
        ciphertext.length = ciphertextWidth n + 1 →
        (circuits n).eval Boolean.interpretation
            (BitString.ofList ((3 * secretWidth n + 1) + (ciphertextWidth n + 1))
              (sk ++ ciphertext)) 0 =
          (scheme D budget).decrypt n sk ciphertext := by
  have hciph : ComputableInPolyTime ciphertextWidth encUnary encUnary := by
    simpa only [Function.comp_apply, Nat.add_sub_cancel_left] using
      ((Boolean.computableInPolyTime_arity_code 1).fst'.comp hD).unary_sub' hsecret
  let K := fun n => 3 * secretWidth n + 1
  let W := fun n => K n + (ciphertextWidth n + 1)
  have hW : ComputableInPolyTime W encUnary encUnary := by realize_ppt [W, K]
  let F (p : ℕ × List Bool) : List Bool := [decrypt D p.1 (p.2.take (K p.1)) (p.2.drop (K p.1))]
  have hF : ComputableInPolyTime F (encProd encUnary encBits) encBits :=
    (show ComputableInPolyTime (fun p : ℕ × List Bool =>
        decrypt D p.1 (p.2.take (K p.1)) (p.2.drop (K p.1)))
      (encProd encUnary encBits) encBool by realize_ppt [K]).of_enc_eq fun _ => rfl
  obtain ⟨circuits, hcode, hcorrect⟩ :=
    Complexity.CircuitValue.exists_uniformCircuitFamily
      (n := W) (m := fun _ => 1) hW (by fun_prop) hF
  refine ⟨circuits, (hW.prod hcode).of_enc_eq fun _ => Boolean.encCircuit_apply ..,
    ((ComputableInPolyTime.length_list Boolean.encGate).comp hcode.fst').polynomiallyBounded
      |>.mono_of_le fun n => (Circuit.length_code_fst (circuits n)).ge,
    fun budget n sk ciphertext hsk hciphertext => ?_⟩
  have h := hcorrect n (BitString.ofList (W n) (sk ++ ciphertext)) 0
  simp only [F, K, BitString.ofFn_ofList (by simp [W, K, hsk, hciphertext] :
      (sk ++ ciphertext).length = W n), List.take_left' hsk, List.drop_left' hsk,
    Fin.val_zero, List.getD_cons_zero] at h
  exact h

end Compactness

/-! ### Assembled leveled bootstrapping endpoints -/

/-- Assemble the actual construction's correctness, exact compact widths and IND-CPA security.
The native decryption-circuit generator bounds both widths; no output property is an input
hypothesis. Evaluation runtime additionally uses the base evaluator certificate, as stated by
`isPPTOn_scheme_evaluate`. -/
theorem correct_fixedWidth_indCPA {E : Scheme} {secretWidth ciphertextWidth budget : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : Scheme.Bootstrappable D)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1))
    (hbudget : ComputableInPolyTime budget encUnary encUnary) :
    (scheme D budget).Correct ∧
      (scheme D budget).FixedWidth (fun n => 3 * secretWidth n + 1)
        (fun n => ciphertextWidth n + 1) ∧
      PolynomiallyBounded (fun n => 3 * secretWidth n + 1) ∧
      PolynomiallyBounded (fun n => ciphertextWidth n + 1) ∧
      Encryption.INDCPA (scheme D budget).keyGen (scheme D budget).encrypt := by
  have hcf := correct_and_fixedWidth D hE hwidth hboot budget
  exact ⟨hcf.1, hcf.2, (polynomiallyBounded_widths D hD).1, (polynomiallyBounded_widths D hD).2,
    indCPA_scheme hsecure hkeyGen hencrypt hwidth.secret_length hbudget D⟩

/-- Every polynomially bounded depth family is covered by one actual leveled scheme with
polynomial widths, native algorithms and IND-CPA security. The selected unary budget dominates
the requested depth at every parameter, including its finite prefix. The requested depth family
itself need not be computable: only the selected polynomial majorant is executed. -/
theorem exists_scheme_of_polynomiallyBounded {E : Scheme}
    {secretWidth ciphertextWidth depth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hE : E.Correct) (hwidth : E.FixedWidth secretWidth ciphertextWidth)
    (hboot : Scheme.Bootstrappable D)
    (hsecure : Encryption.INDCPA E.keyGen E.encrypt)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    (hevaluate : IsPPTOn encEvaluateInput encBits
      (fun (n, pk, C, cts) => E.evaluate n pk C cts))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1)) (hdepth : PolynomiallyBounded depth) :
    ∃ budget : ℕ → ℕ,
      ComputableInPolyTime budget encUnary encUnary ∧
      (∀ n, depth n ≤ budget n) ∧
      (scheme D budget).Correct ∧
      (∀ n c, c.2.depth ≤ depth n → (scheme D budget).permitted n c) ∧
      (scheme D budget).FixedWidth (fun n => 3 * secretWidth n + 1)
        (fun n => ciphertextWidth n + 1) ∧
      PolynomiallyBounded (fun n => 3 * secretWidth n + 1) ∧
      PolynomiallyBounded (fun n => ciphertextWidth n + 1) ∧
      IsPPTOn encUnary (encProd encBits encBits) (scheme D budget).keyGen ∧
      IsPPTOn (encKeyedInput encBool) encBits
        (fun (n, pk, bit) => (scheme D budget).encrypt n pk bit) ∧
      ComputableInPolyTime
        (fun ((n, sk, c) : ℕ × List Bool × List Bool) => (scheme D budget).decrypt n sk c)
        (encKeyedInput encBits) encBool ∧
      IsPPTOn encEvaluateInput encBits
        (fun (n, pk, C, cts) => (scheme D budget).evaluate n pk C cts) ∧
      Encryption.INDCPA (scheme D budget).keyGen (scheme D budget).encrypt := by
  obtain ⟨coefficient, degree, hmajorant⟩ := polynomiallyBounded_iff_le.mp hdepth
  let budget := fun n => coefficient * (n + 1) ^ degree
  have hbudget : ComputableInPolyTime budget encUnary encUnary := by
    dsimp only [budget]
    fun_prop
  refine ⟨budget, hbudget, hmajorant, correct D hE hwidth hboot budget,
    (fun n c hc => hc.trans (hmajorant n)), fixedWidth D hE hwidth hboot budget,
    (polynomiallyBounded_widths D hD).1, (polynomiallyBounded_widths D hD).2,
    isPPTOn_scheme_keyGen hkeyGen hencrypt D budget hbudget,
    isPPTOn_scheme_encrypt hencrypt D budget,
    computableInPolyTime_scheme_decrypt D hD budget,
    isPPTOn_scheme_evaluate hencrypt D hD hevaluate budget hbudget,
    indCPA_scheme hsecure hkeyGen hencrypt hwidth.secret_length hbudget D⟩

/-- The depth-indexed family `fun d => scheme D (fun _ => d)` (`{E^(d) : d ∈ ℕ}` in
[Gentry2009, Definition 3, p. 170]) shares one uniform strict PPT clock jointly in `(n, d)`
for key generation, encryption and evaluation, and one deterministic polynomial clock jointly in
`(n, d)` for decryption. Any budget-specific scheme `scheme D budget` is obtained by substituting
`d = budget n` at each parameter `n`. -/
theorem schemeFamily_spec {E : Scheme} {secretWidth ciphertextWidth : ℕ → ℕ}
    (D : DecryptionCircuits E secretWidth ciphertextWidth)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun (n, pk, bit) => E.encrypt n pk bit))
    (hevaluate : IsPPTOn encEvaluateInput encBits
      (fun (n, pk, C, cts) => E.evaluate n pk C cts))
    (hD : ComputableInPolyTime
      (fun n => (⟨_, D.circuit n⟩ : Σ m, Circuit Boolean.signature m 1))
      encUnary (Boolean.encCircuit 1)) :
    PolynomiallyBounded (fun n => 3 * secretWidth n + 1) ∧
      PolynomiallyBounded (fun n => ciphertextWidth n + 1) ∧
      IsPPTOn (encProd encUnary encUnary) (encProd encBits encBits)
        (fun p : ℕ × ℕ => (scheme D (fun _ => p.2)).keyGen p.1) ∧
      IsPPTOn
        (encProd encUnary (encProd encUnary (encProd encBits encBool)))
        encBits
        (fun (n, d, pk, bit) => (scheme D (fun _ => d)).encrypt n pk bit) ∧
      ComputableInPolyTime
        (fun ((n, d, sk, c) : ℕ × ℕ × List Bool × List Bool) =>
          (scheme D (fun _ => d)).decrypt n sk c)
        (encProd encUnary (encProd encUnary (encProd encBits encBits))) encBool ∧
      IsPPTOn
        (encProd encUnary (encProd encUnary
          (encProd encBits (encProd (Boolean.encCircuit 1) (encList encBits)))))
        encBits
        (fun (n, d, pk, C, cts) => (scheme D (fun _ => d)).evaluate n pk C cts) := by
  refine ⟨(polynomiallyBounded_widths D hD).1, (polynomiallyBounded_widths D hD).2,
    isPPTOn_keyGen hkeyGen hencrypt ComputableInPolyTime.id'.fst' ComputableInPolyTime.id'.snd',
    isPPTOn_encrypt hencrypt ComputableInPolyTime.id'.fst'
      ComputableInPolyTime.id'.snd'.snd'.fst' ComputableInPolyTime.id'.snd'.snd'.snd',
    computableInPolyTime_decrypt D hD ComputableInPolyTime.id'.fst'
      ComputableInPolyTime.id'.snd'.snd'.fst' ComputableInPolyTime.id'.snd'.snd'.snd',
    isPPTOn_evaluate hencrypt D hD hevaluate ComputableInPolyTime.id'.fst'
      ComputableInPolyTime.id'.snd'.fst' ComputableInPolyTime.id'.snd'.snd'.fst'
      ComputableInPolyTime.id'.snd'.snd'.snd'.fst'
      ComputableInPolyTime.id'.snd'.snd'.snd'.snd'⟩

end Cslib.Crypto.Homomorphic.Leveled
