/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PUniform
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Circuit.Boolean.Decoding
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.List.GetD

/-!
# Santhanam–Williams: `P` has no P-uniform circuits of fixed polynomial size

[Santhanam and Williams][SanthanamWilliams2013] show that for every `k`, some language in `P` has
no P-uniform circuits of size `O(n ^ k)`: no polynomial-time algorithm outputs, for each input
length `n`, a circuit with `O(n ^ k)` gates that decides the language. This improves Kannan's
theorem that `NP` is not contained in P-uniform `SIZE(n ^ k)`.

`exists_mem_P_notMem_PUniformSIZE` is their Theorem 1.1, with the circuits' size bound
`c * (n + 1) ^ k` for an arbitrary constant `c`. The family must be P-uniform (`PUniform`): its
circuits are generated in polynomial time at every length. Only the size bound and the correctness
are required at large lengths alone. This is the same asymptotic class as the paper's, presented
at all lengths. At the finitely many exceptional lengths, a polynomial-time generator can output
correct circuits written into it, and a larger `c` covers their sizes.

## The proof

The proof is arranged for this library and does not follow the paper's. The paper assumes that
`P` has P-uniform circuits of size `n ^ k`, simulates every language in `P` in a fixed
deterministic time bound with `o(n)` bits of advice, and contradicts a time hierarchy theorem
against sublinear advice. Here the time hierarchy is replaced by a diagonal language, built from
one fixed polynomial-time decoder; as in the paper, the assumption is used twice. Put `κ = k + 1`
and suppose that every language in `P` has P-uniform circuits of size `c (n + 1) ^ k`.

* `dec κ a x` is a fixed polynomial-time decoder. The advice `a` holds a number `p`, a length and
  a circuit `E` on `p` inputs. The decoder asks `E` for the first `length` bits of a word (capped
  at `(n + 1) ^ (2 * κ + 1)` on inputs of length `n`), reads the word as the gates and output wire
  of a circuit, and evaluates that circuit on `x`.
* `diag κ` is the diagonal language: `x` is in it when `dec` rejects `x` under the advice written
  in the framed prefix of `x`. It is in `P` (`diag_mem_P`), so by the assumption it has P-uniform
  circuits `C`.
* `bitLang κ C` asks for single bits of the words of the circuits `C ((p + 1) ^ (3 * κ))`, from an
  index written in `p` bits. Because `C` is P-uniform it is in `P` (`bitLang_mem_P`), so by the
  assumption it has circuits `E p` of size `d (p + 1) ^ k`.
* For large `p` and `n = (p + 1) ^ (3 * κ)`, the advice built from `E p` makes `dec` compute `C n`
  (`dec_eq_eval`), and is short enough to be written at the start of an input of length `n`
  (`length_frame_advice_le`). On that input `C n` disagrees with itself.

The two languages play different parts, and the proof does not say which of them is the hard one.

## Main results

* `Cslib.Circuits.Boolean.exists_mem_P_notMem_PUniformSIZE`: [Santhanam and
  Williams][SanthanamWilliams2013], Theorem 1.1.

## References

* [R. Santhanam, R. Williams, *On Medium-Uniformity and Circuit Lower Bounds*, CCC 2013, Theorem
  1.1, and its journal version *On Uniformity and Circuit Lower Bounds*][SanthanamWilliams2013]
-/

public section

namespace Cslib.Circuits.Boolean

namespace SanthanamWilliams

open Cslib.Complexity Turing.MultiTapeTM Filter

/-! ### Words of circuits -/

/-! ### The decoder -/

/-- Advice for the decoder: a circuit on `width` inputs, which is asked for the first `length` bits
of a word. -/
private structure Advice where
  /-- The number `p` of input bits of the advice circuit, so of the bits of a query index. -/
  width : ℕ
  /-- The number of bits of the word that the advice circuit describes. -/
  length : ℕ
  /-- The gates of the advice circuit. -/
  gates : List (Op × List ℕ)
  /-- The output wire of the advice circuit. -/
  output : ℕ

-- The encoding of advice: `width` in unary, then `length` in binary, then the gates and the
-- output wire, as a framed tuple.
private enc_structure encAdvice : Advice where
  width : encUnary, length : encNat, gates : (encList encGate), output : encNat

/-- A total polynomial-time decoder for advice. -/
private def decAdvice : Decoder encAdvice :=
  (Decoder.pair Decoder.unary (Decoder.pair Decoder.nat decGatesOutput)).map
    (fun (p, len, go) => ⟨p, len, go.1, go.2⟩)
    (fun a => (a.width, a.length, a.gates, a.output)) (fun _ => rfl)
    (fun a => by simp [encAdvice_apply, encAdviceFields])

/-- The advice circuit's answer to query number `i`, written in `a.width` bits. -/
private def ask (a : Advice) (i : ℕ) : Bool :=
  evalOutput (BitString.binaryWord a.width i) a.gates a.output

/-- The cap on word lengths at input length `n`. -/
private def cap (κ n : ℕ) : ℕ := (n + 1) ^ (2 * κ + 1)

/-- The word the advice describes at input length `n`: the answers to the first queries, as many
as the advice's length says, up to the cap. -/
private def expand (κ : ℕ) (a : Advice) (n : ℕ) : List Bool :=
  (List.range (min (cap κ n) a.length)).map (ask a)

/-- **The decoder**: read the expanded word as a circuit and evaluate it on `x`. -/
private def dec (κ : ℕ) (a : Advice) (x : List Bool) : Bool :=
  let go := decGatesOutput.decode (expand κ a x.length)
  evalOutput x go.1 go.2

/-- The advice written at the start of an input. -/
private def adviceOf (x : List Bool) : Advice := decAdvice.decode (undelimit x)

/-- **The diagonal language**: the inputs that the decoder rejects under their own advice. -/
private def diag (κ : ℕ) : Language Bool := {x | dec κ (adviceOf x) x = false}

/-! ### Polynomial time -/

private theorem polyTime_adviceOf : ComputableInPolyTime adviceOf encBits encAdvice :=
  decAdvice.computableInPolyTime.comp ComputableInPolyTime.undelimit

private theorem polyTime_cap (κ : ℕ) :
    ComputableInPolyTime (fun x : List Bool => cap κ x.length) encBits encUnary := by
  unfold cap
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length + 1) encBits encUnary := by
    fun_prop
  exact (ComputableInPolyTime.unary_pow (2 * κ + 1)).comp hlen

/-- The number of queries, in unary. -/
private theorem polyTime_count (κ : ℕ) :
    ComputableInPolyTime (fun x : List Bool => min (cap κ x.length) (adviceOf x).length)
      encBits encUnary := by
  have ha := polyTime_adviceOf
  have hlen : ComputableInPolyTime (fun x : List Bool => (adviceOf x).length) encBits encNat := by
    fun_prop
  exact ComputableInPolyTime.binary_min_unary' (polyTime_cap κ) hlen

private theorem polyTime_ask :
    ComputableInPolyTime (fun q : List Bool × ℕ => ask (adviceOf q.1) q.2)
      (encPair encBits encNat) encBool := by
  have ha : ComputableInPolyTime (fun q : List Bool × ℕ => adviceOf q.1)
      (encPair encBits encNat) encAdvice :=
    polyTime_adviceOf.comp (ComputableInPolyTime.fst encBits encNat)
  have hp : ComputableInPolyTime (fun q : List Bool × ℕ => (adviceOf q.1).width)
      (encPair encBits encNat) encUnary := by fun_prop
  have hi : ComputableInPolyTime (fun q : List Bool × ℕ => q.2)
      (encPair encBits encNat) encNat := ComputableInPolyTime.snd encBits encNat
  have hgates : ComputableInPolyTime (fun q : List Bool × ℕ => (adviceOf q.1).gates)
      (encPair encBits encNat) (encList encGate) := by fun_prop
  have hout : ComputableInPolyTime (fun q : List Bool × ℕ => (adviceOf q.1).output)
      (encPair encBits encNat) encNat := by fun_prop
  exact computableInPolyTime_evalOutput (binaryWord_polyTime hp hi) hgates hout

private theorem polyTime_expand (κ : ℕ) :
    ComputableInPolyTime (fun x : List Bool => expand κ (adviceOf x) x.length)
      encBits encBits :=
  ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.range_binary.comp (polyTime_count κ)) polyTime_ask

private theorem polyTime_dec (κ : ℕ) :
    ComputableInPolyTime (fun x : List Bool => dec κ (adviceOf x) x) encBits encBool := by
  have hgo : ComputableInPolyTime
      (fun x : List Bool => decGatesOutput.decode (expand κ (adviceOf x) x.length))
      encBits (encPair (encList encGate) encNat) :=
    decGatesOutput.computableInPolyTime.comp (polyTime_expand κ)
  have hgates : ComputableInPolyTime
      (fun x : List Bool => (decGatesOutput.decode (expand κ (adviceOf x) x.length)).1)
      encBits (encList encGate) := by fun_prop
  have hout : ComputableInPolyTime
      (fun x : List Bool => (decGatesOutput.decode (expand κ (adviceOf x) x.length)).2)
      encBits encNat := by fun_prop
  exact computableInPolyTime_evalOutput ComputableInPolyTime.id' hgates hout

/-- **The diagonal language is in `P`.** -/
private theorem diag_mem_P (κ : ℕ) : (diag κ : Set (List Bool)) ∈ P encBits := by
  refine ⟨fun x => !dec κ (adviceOf x) x, ?_, fun x => ?_⟩
  · have := polyTime_dec κ
    fun_prop
  · simp [diag]

/-! ### The bit language -/

/-- The input length whose circuit is described with indices of `p` bits. -/
private def bigN (κ p : ℕ) : ℕ := (p + 1) ^ (3 * κ)

/-- **The bit language** of a circuit family: the bit strings `b`, read as an index, at which the
word of `C (bigN κ |b|)` has a one. -/
private def bitLang (κ : ℕ) (C : (n : ℕ) → Circuit signature n 1) : Language Bool :=
  {b | (gatesOutputWord (C (bigN κ b.length))).getD
    (BitString.boundedBinaryValue (gatesOutputWord (C (bigN κ b.length))).length b) false = true}

/-- The word of a P-uniform family is computable in polynomial time. -/
private theorem polyTime_word {C : (n : ℕ) → Circuit signature n 1} (hC : PUniform C) :
    ComputableInPolyTime (fun n => gatesOutputWord (C n)) encUnary encBits := by
  have h := Circuit.ComputableCircuitCode.computableInPolyTime hC
  have hgates : ComputableInPolyTime (fun n => (C n).code.1) encUnary (encList encGate) :=
    (ComputableInPolyTime.fst (encList encGate) (encList encNat)).comp h
  have houts : ComputableInPolyTime (fun n => (C n).code.2) encUnary (encList encNat) :=
    (ComputableInPolyTime.snd (encList encGate) (encList encNat)).comp h
  have hout : ComputableInPolyTime (fun n => (C n).code.2.getD 0 0) encUnary encNat :=
    ComputableInPolyTime.listGetDWithInput houts (ComputableInPolyTime.const 0) 0
  refine (hgates.prod hout).of_enc_eq fun n => ?_
  simp [gatesOutputWord, Circuit.code]

/-- **The bit language of a P-uniform family is in `P`.** -/
private theorem bitLang_mem_P (κ : ℕ) {C : (n : ℕ) → Circuit signature n 1} (hC : PUniform C) :
    (bitLang κ C : Set (List Bool)) ∈ P encBits := by
  have hn : ComputableInPolyTime (fun b : List Bool => bigN κ b.length) encBits encUnary := by
    unfold bigN
    have hlen : ComputableInPolyTime (fun x : List Bool => x.length + 1) encBits encUnary := by
      fun_prop
    exact (ComputableInPolyTime.unary_pow (3 * κ)).comp hlen
  have hw : ComputableInPolyTime (fun b : List Bool => gatesOutputWord (C (bigN κ b.length)))
      encBits encBits := (polyTime_word hC).comp hn
  have hidx := ComputableInPolyTime.bitsBoundedBinaryValueWithInput
    (ComputableInPolyTime.length_bits_comp hw) ComputableInPolyTime.id'
  exact ⟨_, ComputableInPolyTime.bitsGetDWithInput hw hidx false, fun b => Iff.rfl⟩

/-! ### Reconstruction -/

/-- A list of the right length is the list of some bit string. -/
private theorem exists_ofFn_eq {n : ℕ} (l : List Bool) (h : l.length = n) :
    ∃ y : BitString n, List.ofFn y = l := by
  subst h
  exact ⟨fun j => l[j], List.ofFn_getElem⟩

/-- The advice built from a word length and a circuit on `p` inputs. -/
private def adviceFor {p : ℕ} (len : ℕ) (E : Circuit signature p 1) : Advice :=
  ⟨p, len, E.code.1, (E.outputs 0).toNat⟩

/-- **Correct answers rebuild the word.** If `E` decides the bit language of `C` on `p`-bit
indices, and the word of `C (bigN κ p)` is no longer than the cap and has fewer than `2 ^ p` bits,
then the advice built from `E` expands to that word. -/
private theorem expand_adviceFor {κ p : ℕ} {C : (n : ℕ) → Circuit signature n 1}
    (E : Circuit signature p 1)
    (hE : ∀ y : BitString p, E.eval interpretation y 0 = true ↔ List.ofFn y ∈ bitLang κ C)
    (hcap : (gatesOutputWord (C (bigN κ p))).length ≤ cap κ (bigN κ p))
    (hlt : (gatesOutputWord (C (bigN κ p))).length < 2 ^ p) :
    expand κ (adviceFor (gatesOutputWord (C (bigN κ p))).length E) (bigN κ p) =
      gatesOutputWord (C (bigN κ p)) := by
  refine List.ext_getElem (by simp [expand, adviceFor, hcap]) fun i h₁ h₂ => ?_
  have hi : i < 2 ^ p := h₂.trans hlt
  obtain ⟨y, hy⟩ := exists_ofFn_eq (BitString.binaryWord p i) (BitString.length_binaryWord hi)
  have hask : ask (adviceFor (gatesOutputWord (C (bigN κ p))).length E) i =
      E.eval interpretation y 0 := by
    rw [Circuit.eval_eq_evalOutput, hy]
    rfl
  simp only [expand, List.getElem_map, List.getElem_range, hask]
  rw [Bool.eq_iff_iff, hE y, hy]
  change (gatesOutputWord (C (bigN κ (BitString.binaryWord p i).length))).getD
    (BitString.boundedBinaryValue
      (gatesOutputWord (C (bigN κ (BitString.binaryWord p i).length))).length
      (BitString.binaryWord p i)) false = true ↔ _
  rw [BitString.length_binaryWord hi, BitString.boundedBinaryValue_eq,
    BitString.binaryValue_binaryWord, min_eq_right h₂.le, List.getD_eq_getElem _ _ h₂]

/-- **The decoder computes the circuit.** Under the hypotheses of `expand_adviceFor`, the decoder
with the advice built from `E` agrees with `C (bigN κ p)` on every input of that length. -/
private theorem dec_eq_eval {κ p : ℕ} {C : (n : ℕ) → Circuit signature n 1}
    (E : Circuit signature p 1)
    (hE : ∀ y : BitString p, E.eval interpretation y 0 = true ↔ List.ofFn y ∈ bitLang κ C)
    (hcap : (gatesOutputWord (C (bigN κ p))).length ≤ cap κ (bigN κ p))
    (hlt : (gatesOutputWord (C (bigN κ p))).length < 2 ^ p) (x : BitString (bigN κ p)) :
    dec κ (adviceFor (gatesOutputWord (C (bigN κ p))).length E) (List.ofFn x) =
      (C (bigN κ p)).eval interpretation x 0 := by
  rw [dec, List.length_ofFn, expand_adviceFor E hE hcap hlt, decode_gatesOutputWord,
    Circuit.eval_eq_evalOutput]

/-! ### Arithmetic -/

/-- The word of a circuit with `m` inputs and at most `R` gates. -/
private theorem length_word_le {m R : ℕ} (C : Circuit signature m 1) (hC : C.size ≤ R) :
    (gatesOutputWord C).length ≤ 124 * (R + 1) * (m + R + 2) :=
  (length_gatesOutputWord_le_of_le le_rfl C hC).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))

/-- A word of a circuit of size `c (n + 1) ^ k`, `k ≤ κ`, `1 ≤ κ`, has at most
`124 (c + 1) (c + 3) (n + 1) ^ (2 * κ)` bits. -/
private theorem length_word_le_pow {n c k κ : ℕ} (hk : k ≤ κ) (hκ : 1 ≤ κ)
    (C : Circuit signature n 1) (hC : C.size ≤ c * (n + 1) ^ k) :
    (gatesOutputWord C).length ≤ 124 * (c + 1) * (c + 3) * ((n + 1) ^ κ) ^ 2 := by
  have hA1 : n + 1 ≤ (n + 1) ^ κ := Nat.le_self_pow (by omega) _
  have hkA : (n + 1) ^ k ≤ (n + 1) ^ κ := Nat.pow_le_pow_right (by omega) hk
  have hR : C.size ≤ c * (n + 1) ^ κ := hC.trans (Nat.mul_le_mul_left _ hkA)
  refine (length_word_le C hR).trans ?_
  generalize (n + 1) ^ κ = A at hR hA1 ⊢
  have h1 : c * A + 1 ≤ (c + 1) * A := by nlinarith
  have h2 : n + c * A + 2 ≤ (c + 3) * A := by nlinarith
  calc 124 * (c * A + 1) * (n + c * A + 2)
      ≤ 124 * ((c + 1) * A) * ((c + 3) * A) := by gcongr
    _ = 124 * (c + 1) * (c + 3) * A ^ 2 := by ring

/-- For large `n` the word of `C n` is within the cap. -/
private theorem length_word_le_cap {n c k κ : ℕ} (hk : k ≤ κ) (hκ : 1 ≤ κ)
    (C : Circuit signature n 1) (hC : C.size ≤ c * (n + 1) ^ k)
    (hn : 124 * (c + 1) * (c + 3) ≤ n + 1) : (gatesOutputWord C).length ≤ cap κ n := by
  refine (length_word_le_pow hk hκ C hC).trans ?_
  calc 124 * (c + 1) * (c + 3) * ((n + 1) ^ κ) ^ 2
      ≤ (n + 1) * ((n + 1) ^ κ) ^ 2 := Nat.mul_le_mul_right _ hn
    _ = cap κ n := by
        unfold cap
        ring

/-- The cap at `bigN κ p` is eventually below `2 ^ p`. -/
private theorem eventually_cap_lt_two_pow (κ : ℕ) : ∀ᶠ p in atTop, cap κ (bigN κ p) < 2 ^ p := by
  refine PolynomiallyBounded.eventually_lt_two_pow
    ⟨(6 * κ + 1) * (2 * κ + 1), eventually_atTop.2 ⟨2, fun p hp => ?_⟩⟩
  have h1 : p + 1 ≤ p ^ 2 := by nlinarith
  have h2 : (p + 1) ^ (3 * κ) ≤ p ^ (6 * κ) :=
    (Nat.pow_le_pow_left h1 _).trans (by rw [← pow_mul]; exact le_of_eq (by ring_nf))
  have hpos : 1 ≤ p ^ (6 * κ) := Nat.one_le_pow _ _ (by omega)
  have h3 : (p + 1) ^ (3 * κ) + 1 ≤ p ^ (6 * κ + 1) := by
    rw [pow_succ]
    nlinarith
  change ((p + 1) ^ (3 * κ) + 1) ^ (2 * κ + 1) ≤ p ^ ((6 * κ + 1) * (2 * κ + 1))
  rw [pow_mul p (6 * κ + 1) (2 * κ + 1)]
  exact Nat.pow_le_pow_left h3 _

/-- **Room for the advice.** The framed advice built from a circuit `E` on `p` inputs of size
`d (p + 1) ^ k` and a length below `2 ^ p` fits in `bigN κ p` bits, for large `p`. -/
private theorem length_frame_advice_le {p d k κ len : ℕ} (hk : k ≤ κ) (hκ : 1 ≤ κ)
    (E : Circuit signature p 1) (hE : E.size ≤ d * (p + 1) ^ k) (hlen : len < 2 ^ p)
    (hp : 9 + 248 * (d + 1) * (d + 3) ≤ p + 1) :
    (frame (encAdvice (adviceFor len E))).length ≤ bigN κ p := by
  have hw := length_word_le_pow hk hκ E hE
  have hsize : (encNat len).length ≤ p := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.2 hlen
  have hlenA : (encAdvice (adviceFor len E)).length =
      2 * p + 1 + (2 * (encNat len).length + 1 + (gatesOutputWord E).length) := by
    simp [encAdvice_apply, encAdviceFields, adviceFor, gatesOutputWord, encUnary_apply]
  have hA1 : p + 1 ≤ (p + 1) ^ κ := Nat.le_self_pow (by omega) _
  have hpow : (p + 1) * ((p + 1) ^ κ) ^ 2 ≤ bigN κ p := by
    unfold bigN
    calc (p + 1) * ((p + 1) ^ κ) ^ 2 = (p + 1) ^ (2 * κ + 1) := by ring
      _ ≤ (p + 1) ^ (3 * κ) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [length_frame, hlenA]
  refine le_trans ?_ hpow
  generalize (p + 1) ^ κ = B at hw hA1 ⊢
  generalize (gatesOutputWord E).length = W at hw ⊢
  generalize (encNat len).length = z at hsize ⊢
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hK : 2 * W ≤ 248 * (d + 1) * (d + 3) * B ^ 2 := by nlinarith
  have h9 : 8 * p + 7 ≤ 9 * B ^ 2 := by nlinarith
  calc 2 * (2 * p + 1 + (2 * z + 1 + W)) + 1 ≤ 8 * p + 7 + 2 * W := by omega
    _ ≤ (9 + 248 * (d + 1) * (d + 3)) * B ^ 2 := by nlinarith
    _ ≤ (p + 1) * B ^ 2 := Nat.mul_le_mul_right _ hp

end SanthanamWilliams

open SanthanamWilliams Turing.MultiTapeTM Filter in
/-- **Santhanam–Williams** ([Santhanam and Williams, Theorem 1.1][SanthanamWilliams2013]): for every
`k`, some language `L` in `P` has no P-uniform circuits of size `O(n ^ k)`. For every constant `c`,
no P-uniform family of circuits, each with at most `c * (n + 1) ^ k` gates, decides `L` at all
large input lengths `n`. Here P-uniform means that the code of the circuit for length `n` is
computable in polynomial time from `n` in unary (`PUniform`), and the size counts gates.

The proof is arranged for this library, not the paper's: a fixed polynomial-time decoder reading
advice that describes a circuit, a diagonal language built from it, and the assumption used twice
(see the module documentation), rather than a time hierarchy theorem against sublinear advice. -/
theorem exists_mem_P_notMem_PUniformSIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ Cslib.Complexity.P encBits ∧
      ∀ c : ℕ, L ∉ PUniformSIZE fun n => c * (n + 1) ^ k := by
  by_contra hcon
  have hne : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Cslib.Complexity.P encBits →
      ∃ c : ℕ, L ∈ PUniformSIZE fun n => c * (n + 1) ^ k := by
    intro L hL
    by_contra h
    exact hcon ⟨L, hL, fun c hc => h ⟨c, hc⟩⟩
  have hk : k ≤ k + 1 := Nat.le_succ k
  have hκ : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  -- First use: the diagonal language has P-uniform circuits `C`.
  obtain ⟨c, C, hCu, hCev⟩ := hne (diag (k + 1)) (diag_mem_P (k + 1))
  -- Second use: the bit language of `C` has circuits `E`.
  obtain ⟨d, E, -, hEev⟩ := hne (bitLang (k + 1) C) (bitLang_mem_P (k + 1) hCu)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hCev
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 hEev
  obtain ⟨p, hcapp, hpbig⟩ := ((eventually_cap_lt_two_pow (k + 1)).and (eventually_ge_atTop
    (max (max p₀ n₀) (max (124 * (c + 1) * (c + 3)) (9 + 248 * (d + 1) * (d + 3)))))).exists
  have hp_p₀ : p₀ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpbig
  have hp_n₀ : n₀ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpbig
  have hp_c : 124 * (c + 1) * (c + 3) ≤ p :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpbig
  have hp_d : 9 + 248 * (d + 1) * (d + 3) ≤ p :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpbig
  have hpn : p + 1 ≤ bigN (k + 1) p := Nat.le_self_pow (by omega) _
  obtain ⟨hCsize, hCiff⟩ := hn₀ (bigN (k + 1) p) (by omega)
  obtain ⟨hEsize, hEiff⟩ := hp₀ p hp_p₀
  have hwcap : (gatesOutputWord (C (bigN (k + 1) p))).length ≤ cap (k + 1) (bigN (k + 1) p) :=
    length_word_le_cap hk hκ _ hCsize (by omega)
  have hwlt : (gatesOutputWord (C (bigN (k + 1) p))).length < 2 ^ p := lt_of_le_of_lt hwcap hcapp
  -- The input: the framed advice, padded to length `bigN (k + 1) p`.
  have hroom := length_frame_advice_le hk hκ (E p) hEsize hwlt (by omega)
  obtain ⟨x, hx⟩ := exists_ofFn_eq (n := bigN (k + 1) p)
    (frame (encAdvice (adviceFor (gatesOutputWord (C (bigN (k + 1) p))).length (E p))) ++
      List.replicate (bigN (k + 1) p -
        (frame (encAdvice (adviceFor (gatesOutputWord (C (bigN (k + 1) p))).length
          (E p)))).length) false)
    (by rw [List.length_append, List.length_replicate]; omega)
  have hadv : adviceOf (List.ofFn x) =
      adviceFor (gatesOutputWord (C (bigN (k + 1) p))).length (E p) := by
    rw [adviceOf, hx, undelimit_delimit_append, decAdvice.decode_enc]
  -- `C` decides the diagonal language at this length, and disagrees with itself.
  have hmem : List.ofFn x ∈ diag (k + 1) ↔
      (C (bigN (k + 1) p)).eval interpretation x 0 = false := by
    change dec (k + 1) (adviceOf (List.ofFn x)) (List.ofFn x) = false ↔ _
    rw [hadv, dec_eq_eval (E p) hEiff hwcap hwlt x]
  cases hv : (C (bigN (k + 1) p)).eval interpretation x 0
  · exact Bool.false_ne_true (hv.symm.trans ((hCiff x).2 (hmem.2 hv)))
  · exact Bool.false_ne_true ((hmem.1 ((hCiff x).1 hv)).symm.trans hv)

end Cslib.Circuits.Boolean
