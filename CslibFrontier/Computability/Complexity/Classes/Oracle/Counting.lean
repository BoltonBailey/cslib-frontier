/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Computability.Complexity.Classes.SharpP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.SharpP.Characterization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Bitwise

/-!
# Polynomial time with a `#P` oracle

The oracle classes of `Cslib.Complexity.PWithOracle` query languages. The values of a function
`f : β → ℕ` are queried bit by bit: the *code* `encProd encβ encNat (b, i)` asks for bit `i` of
`f b`, under an encoding `encβ` of the arguments of `f`. An oracle language *answers the bits*
of `f` (`Cslib.Complexity.AnswersBits`) when it contains every code exactly when the requested
bit is `1`; it may answer other words arbitrarily. The bit graph of `f`
(`Cslib.Complexity.bitGraph`), which contains the codes of the bits `1` and nothing else,
answers the bits of `f`.

`P^#P` relative to the encoding `enc` of instances (`Cslib.Complexity.PWithSharpPOracle`)
consists of the problems `L` decided by one deterministic oracle program, strict oracle PPT as
in `Cslib.Complexity.ComputableInPolyTimeWithOracle`, that is correct against every oracle
language answering the bits of some function `f ∈ #P`, for some encoded type of arguments of
`f`. As for `Cslib.Complexity.RPWithPromiseOracle`, the program is fixed before the oracle, and
the answers on words that are not codes are arbitrary, so the program only learns bits of `f`;
in particular the oracle does not reveal which words are codes, however hard that is to decide.
Extending an arbitrarily encoded `#P` function to a total word function (`SharpP.exists_extension`)
and guarding malformed pair queries via `Decoder.bits.pair Decoder.nat` shows that `P^#P` equals
the union of `P` relative to `bitGraph encBits g` over all `g ∈ SharpP encBits`
(`Cslib.Complexity.PWithSharpPOracle_eq_biUnion_PWithOracle_bitGraph`). The class
does not count queries; it contains `P` (`Cslib.Complexity.P_subset_PWithSharpPOracle`), and a
problem decided by one bit, at a polynomial position, of a function in `#P` on its own instances
is in it, by a program making one query
(`Cslib.Complexity.mem_PWithSharpPOracle_of_testBit`).

## Main definitions

* `Cslib.Complexity.AnswersBits`: an oracle language answering the bits of a function.
* `Cslib.Complexity.bitGraph`: the bits of a function, as an oracle language.
* `Cslib.Complexity.PWithSharpPOracle`: polynomial time with a `#P` oracle.

## Main results

* `Cslib.Complexity.answersBits_bitGraph`: the bit graph answers the bits.
* `Cslib.Complexity.bitGraph_mem_P`: the bit graph of a polynomial-time function is in `P`, when
  its instance encoding has a decoder.
* `Cslib.Complexity.PWithSharpPOracle_eq_biUnion_PWithOracle_bitGraph`: `P^#P` equals the union of
  `P` relative to word-domain `#P` bit graphs.
* `Cslib.Complexity.P_subset_PWithSharpPOracle`: `P ⊆ P^#P`.
* `Cslib.Complexity.compl_mem_PWithSharpPOracle`: closure under complement.
* `Cslib.Complexity.mem_PWithSharpPOracle_of_testBit`: one bit of a `#P` value is in `P^#P`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α β : Type}

/-- The oracle language `A` **answers the bits** of `f : β → ℕ` under the encoding `encβ`: the
code `encProd encβ encNat (b, i)` is in `A` exactly when bit `i` of `f b` is `1`. Words that are
not codes may be in `A` or not. -/
def AnswersBits (encβ : β ↪ List Bool) (f : β → ℕ) (A : Set (List Bool)) : Prop :=
  ∀ b i, encProd encβ encNat (b, i) ∈ A ↔ (f b).testBit i

/-- Reading the first `w` bit answers in order reconstructs exactly the low bits of the value. -/
theorem AnswersBits.ofFn_eq_lowBits {enc : β ↪ List Bool} {g : β → ℕ} {A : Set (List Bool)}
    [DecidablePred (· ∈ A)] (hA : AnswersBits enc g A) (b : β) (w : ℕ) :
    (List.ofFn fun i : Fin w => decide (encProd enc encNat (b, i.val) ∈ A)) =
      BitString.lowBits w (g b) := by
  rw [BitString.lowBits_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => Bool.eq_iff_iff.mpr ?_)
  exact decide_eq_true_iff.trans (hA b i)

/-- The bit graph of `f : β → ℕ`: the codes `encProd encβ encNat (b, i)` such that bit `i` of
`f b` is `1`, and no other word. -/
def bitGraph (encβ : β ↪ List Bool) (f : β → ℕ) : Set (List Bool) :=
  encProd encβ encNat '' {x | (f x.1).testBit x.2}

/-- The bit graph answers the bits. -/
theorem answersBits_bitGraph (encβ : β ↪ List Bool) (f : β → ℕ) :
    AnswersBits encβ f (bitGraph encβ f) := fun _ _ =>
  (encProd encβ encNat).injective.mem_set_image

/-- **The bit graph of a polynomial-time function is in `P`.** If `g` is computable in polynomial
time with binary output and `encβ` has a polynomial-time decoder, a word is decided by decoding it
as a pair `(b, i)`, checking that it re-encodes to itself, and reading bit `i` of `g b`. The
position `i` is binary, so it is first capped at the bit length of `g b`. -/
theorem bitGraph_mem_P {encβ : β ↪ List Bool} {g : β → ℕ} (D : Decoder encβ)
    (hg : ComputableInPolyTime g encβ encNat) : bitGraph encβ g ∈ P encBits := by
  classical
  let D' := D.pair Decoder.nat
  have hdec := D'.computableInPolyTime
  refine ⟨fun w => decide (encProd encβ encNat (D'.decode w) = w) &&
    (g (D'.decode w).1).testBit (min (g (D'.decode w).1).size (D'.decode w).2),
    (hdec.encoding_comp.decide_eq' .id').bool_and' (by polytime), fun w => ?_⟩
  have hmin (n i : ℕ) : n.testBit (min n.size i) = n.testBit i := by
    rcases le_total i n.size with h | h
    · rw [min_eq_right h]
    · rw [min_eq_left h, Nat.testBit_eq_false_of_lt (Nat.lt_size_self n),
        Nat.testBit_eq_false_of_lt ((Nat.lt_size_self n).trans_le
          (Nat.pow_le_pow_right two_pos h))]
  simp only [hmin, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [D'.decode_enc]
    exact ⟨rfl, hx⟩
  · rintro ⟨hw, hbit⟩
    exact ⟨D'.decode w, hbit, hw⟩

open Classical in
/-- **`P^#P`** [Arora and Barak, Chapter 17][AroraBarak09]: the problems `L` such that, for some
type `β` with encoding `encβ` and some `f ∈ SharpP encβ`, one deterministic oracle program, strict
oracle PPT on the encoding `enc` of instances, decides `L` against every oracle language answering
the bits of `f`. Answers on words that are not codes are arbitrary. -/
def PWithSharpPOracle (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (β : Type) (encβ : β ↪ List Bool) (f : β → ℕ), f ∈ SharpP encβ ∧
    PolyTimeOracleProgram enc encBool (AnswersBits encβ f) (fun g => ∀ a, a ∈ L ↔ g a = true)}

variable {enc : α ↪ List Bool} {L : Set α}

/-- **`P^#P = ⋃ g ∈ #P({0,1}*), P^(bitGraph encBits g)`**: a problem lies in `P^#P` if and only
if it is decided in polynomial time relative to the bit graph of some `#P` function on raw bit
strings.

Fixing the oracle encoding to `encBits` prevents the bit graph from leaking an unconstrained
encoding image: forward extends the `#P` oracle function to all words via `SharpP.exists_extension`,
and reverse guards every query with `Decoder.bits.pair Decoder.nat` so non-codes return `false`
without querying the external oracle. -/
theorem PWithSharpPOracle_eq_biUnion_PWithOracle_bitGraph :
    PWithSharpPOracle enc = ⋃ g ∈ SharpP encBits, PWithOracle (bitGraph encBits g) enc := by
  classical
  refine Set.Subset.antisymm ?_
    (Set.iUnion₂_subset fun g hg L ⟨f, ⟨program, hcert, hprog⟩, hfL⟩ => ?_)
  · rintro L ⟨β, encβ, f, hf, hL⟩
    obtain ⟨g, hg, hext⟩ := SharpP.exists_extension hf
    exact Set.mem_biUnion hg (hL.exists_computableInPolyTimeWithOracle fun b i =>
      hext b ▸ answersBits_bitGraph encBits g (encβ b) i)
  · let D' := Decoder.bits.pair Decoder.nat
    let isCode (w : List Bool) : Bool := decide (encProd encBits encNat (D'.decode w) = w)
    have hisCode : ComputableInPolyTime isCode encBits encBool :=
      D'.computableInPolyTime.encoding_comp.decide_eq' .id'
    let handler (q : Unit × List Bool) : WordQueryComp Unit (List Bool) :=
      if isCode q.2 then List.take 1 <$> OracleComp.query ((), q.2) else pure [false]
    have hcert' : IsOraclePolyTimeOn enc encBits
        (fun a => OracleComp.interpret handler (program a)) := by
      have hqWord : ComputableInPolyTime (fun p : α × (Unit × List Bool) => p.2.2)
          (encProd enc (encProd (encFinEnum Unit) encBits)) encBits :=
        (ComputableInPolyTime.snd (encFinEnum Unit) encBits).comp (ComputableInPolyTime.snd enc _)
      have h := hcert.isOraclePPTOn.interpret_preprocess_open'
        (operationEncoding := encFinEnum Unit)
        (handler := fun _ q => if isCode q.2 then
          List.take 1 <$> ProbOracleComp.query
            (spec := fun _ : Unit × List Bool => List Bool) ((), q.2) else pure [false])
        (prepare := id) (resources := fun _ _ => 1) .id'
        (Probability.IsOraclePPTOn.cond (hisCode.comp hqWord)
          (Probability.IsOraclePPTOn.query_take () hqWord (.const 1))
          (ComputableInPolyTime.const [false]).isOraclePPTOn)
        (.const 1) fun _ q _ hreply => by
          by_cases hc : isCode q.2 = true
          · simp only [hc, ↓reduceIte, OracleComp.mem_supportWith_map_iff] at hreply
            obtain ⟨r, -, rfl⟩ := hreply
            exact List.length_take_le 1 r
          · simp only [hc] at hreply
            exact (OracleComp.eq_of_mem_supportWith_pure hreply).symm ▸ le_rfl
      refine Probability.IsOraclePPTOn.isOraclePolyTimeOn ?_
      convert h using 2 with a
      simp only [id, OracleComp.interpret_interpret, handler]
      refine congrArg (fun k => OracleComp.interpret k (program a)) (funext fun q => ?_)
      by_cases hc : isCode q.2 = true <;> simp [hc, ProbOracleComp.interpret_query]
    refine ⟨List Bool, encBits, g, hg, fun a => OracleComp.interpret handler (program a), hcert',
      fun A hA => ⟨f, fun a => ?_, hfL⟩⟩
    rw [OracleComp.interpret_interpret]
    have hq : (fun q => OracleComp.interpret (m := Id) (languageOracle A) (handler q)) =
        languageOracle (bitGraph encBits g) := funext fun ⟨_, w⟩ => by
      by_cases hc : encProd encBits encNat (D'.decode w) = w
      · have hmem : w ∈ A ↔ w ∈ bitGraph encBits g :=
          hc ▸ (hA _ _).trans (answersBits_bitGraph encBits g _ _).symm
        simp only [handler, isCode, hc, decide_true, ↓reduceIte, OracleComp.interpret_map,
          OracleComp.interpret_query, languageOracle, hmem]
        rfl
      · have hnot : w ∉ bitGraph encBits g :=
          fun ⟨x, _, hx⟩ => hc (hx ▸ congrArg _ (D'.decode_enc x))
        simp only [handler, isCode, hc, decide_false, Bool.false_eq_true, ↓reduceIte,
          OracleComp.interpret_pure, languageOracle, hnot]
        rfl
    rw [hq, hprog a]

/-- **`P ⊆ P^#P`**: a polynomial-time decider makes no query. -/
theorem P_subset_PWithSharpPOracle : P enc ⊆ PWithSharpPOracle enc := by
  rintro L ⟨g, hg, hL⟩
  exact ⟨α, enc, 0, SharpP.zero_mem, .of_polyTime hg fun _ _ => hL⟩

/-- **One bit of a `#P` value is in `P^#P`**: a problem decided by the bit at a polynomial
position of a function in `#P` on its own instances is in `P^#P`. The program asks for that bit,
with one query. -/
theorem mem_PWithSharpPOracle_of_testBit {f : α → ℕ} (hf : f ∈ SharpP enc)
    {p : Polynomial ℕ} (h : ∀ a, a ∈ L ↔ (f a).testBit (p.eval (enc a).length)) :
    L ∈ PWithSharpPOracle enc := by
  classical
  have hq : ComputableInPolyTime (fun a => encProd enc encNat (a, p.eval (enc a).length))
      enc encBits :=
    ComputableInPolyTime.encoding_comp (f := fun a => (a, p.eval (enc a).length))
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.unary_to_binary.comp (by polytime)))
  exact ⟨α, enc, f, hf, .of_query hq fun A hA a =>
    (h a).trans ((hA a (p.eval (enc a).length)).symm.trans decide_eq_true_iff.symm)⟩

/-- **`P^#P` is closed under complement**: negate the deterministic oracle decider's output bit. -/
theorem compl_mem_PWithSharpPOracle {A : Set α} (hA : A ∈ PWithSharpPOracle enc) :
    Aᶜ ∈ PWithSharpPOracle enc := by
  obtain ⟨β, encβ, f, hf, hprog⟩ := hA
  exact ⟨β, encβ, f, hf, hprog.map .bool_not fun g hg a => by
    simp only [Set.mem_compl_iff, hg a, Bool.not_eq_true', Bool.eq_false_iff]⟩

end Cslib.Complexity
