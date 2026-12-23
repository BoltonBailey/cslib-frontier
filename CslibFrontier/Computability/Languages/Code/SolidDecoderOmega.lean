/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.OmegaSequence.Flatten
public import CslibFrontier.Computability.Languages.Code.SolidDecoder

/-!
# State-invariant decoders on infinite inputs

Theorem 11.3 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §11, pp. 588–590]
is stated for `ϑ`-transducers with `ϑ ≤ ω`: the transition and output functions of a
deterministic transducer are extended to infinite inputs `w = w₀ w₁ w₂ ⋯` by
`μ(q, w) = μ(q, w₀) μ(δ(q, w₀), w₁ w₂ ⋯)` (p. 588). The two conditions of Definition 11.1 only
concern the finite input words `f x` and their proper prefixes, so a state-invariant decoder
without look-ahead is the same object for `ϑ = ω` as for finite words, and the equivalence of
Theorem 11.3 for `ϑ = ω` is `isSolid_range_iff_exists_decoder`
(`CslibFrontier.Computability.Languages.Code.SolidDecoder`).

This module adds what the infinite inputs mean for such a decoder, as `ω`-decoders are described
before Definition 11.1 (p. 588): on the infinite message `f(x₀) f(x₁) ⋯`, started in any state,
the decoder outputs `x₀ x₁ ⋯` (`IsStateInvariantDecoder.omegaOutputs`). The extended output
function is described through the outputs on finite prefixes of the input
(`Cslib.Automata.SequentialTransducer.OmegaOutputs`). Combined with the finite-word theorem, this
gives `isSolid_range_iff_exists_omegaDecoder`.

## Main definitions

* `Cslib.Automata.SequentialTransducer.OmegaOutputs`: on an infinite input, a transducer outputs
  a given infinite word.

## Main results

* `Cslib.Language.IsStateInvariantDecoder.omegaOutputs`: a state-invariant decoder decodes every
  infinite message.
* `Cslib.Language.isSolid_range_iff_exists_omegaDecoder`: Theorem 11.3 for `ϑ = ω`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Automata.SequentialTransducer

variable {State InSymbol OutSymbol : Type*}

/-- On the infinite input `w`, started in state `q`, the transducer `A` outputs the infinite word
`v`: its output on every finite prefix of `w` is a prefix of `v`, and these outputs are
arbitrarily long. This is the extension of the output function to infinite inputs,
`μ(q, w₀ w₁ ⋯) = μ(q, w₀) μ(δ(q, w₀), w₁ ⋯)` [JurgensenKonstantinidis1997, p. 588], when that
output is infinite. -/
@[expose] def OmegaOutputs (A : SequentialTransducer State InSymbol OutSymbol) (q : State)
    (w : ωSequence InSymbol) (v : ωSequence OutSymbol) : Prop :=
  (∀ m, ∃ n, A.evalFrom q (w.take m) = v.take n) ∧
    ∀ n, ∃ m, n ≤ (A.evalFrom q (w.take m)).length

end Cslib.Automata.SequentialTransducer

namespace Cslib.Language

open Cslib.Automata Cslib.ωSequence

universe u v w

variable {X : Type v} {Y : Type u}

/-- A state-invariant decoder outputs `xs` on reading the concatenation of the codewords of
`xs`, from every state. -/
private theorem IsStateInvariantDecoder.evalFrom_flatten {Q : Type w}
    {A : SequentialTransducer Q Y X} {f : X → List Y} (hA : IsStateInvariantDecoder A f)
    (xs : List X) (q : Q) : A.evalFrom q (xs.map f).flatten = xs := by
  induction xs generalizing q with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.flatten_cons, SequentialTransducer.evalFrom_append, hA.1, ih]
    rfl

/-- **Jürgensen–Konstantinidis, §11, p. 588 (ω-decoding).** A state-invariant decoder without
look-ahead for `f` decodes every infinite message: started in any state, on the infinite input
`f(x₀) f(x₁) ⋯` it outputs `x₀ x₁ ⋯`. -/
theorem IsStateInvariantDecoder.omegaOutputs [Inhabited Y] {Q : Type w}
    {A : SequentialTransducer Q Y X} {f : X → List Y} (hA : IsStateInvariantDecoder A f)
    (q : Q) (xs : ωSequence X) : A.OmegaOutputs q (xs.map f).flatten xs := by
  set ls := xs.map f
  have hpos : ∀ k, 0 < (ls k).length := fun k => List.length_pos_iff.mpr fun h => by
    have := hA.1 (xs k) q
    rw [show f (xs k) = [] from h] at this
    simp at this
  have htake : ∀ n, ls.flatten.take (ls.cumLen n) = ((xs.take n).map f).flatten := fun n => by
    rw [← flatten_take hpos, ← map_take]
  have hout : ∀ n, A.evalFrom q (ls.flatten.take (ls.cumLen n)) = xs.take n := fun n => by
    rw [htake, hA.evalFrom_flatten]
  refine ⟨fun m => ?_, fun n => ⟨ls.cumLen n, by rw [hout, length_take]⟩⟩
  have hm := cumLen_strictMono hpos
  have h₁ := Nat.segment_lower_bound hm rfl m
  have h₂ := Nat.segment_upper_bound hm rfl m
  generalize Nat.segment ls.cumLen m = s at h₁ h₂
  rw [cumLen_succ] at h₂
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h₁
  -- The input read so far is `f(x₀) ⋯ f(xₛ₋₁)` followed by a proper prefix of `f(xₛ)`.
  have hsplit : ls.flatten.take (ls.cumLen s + r) =
      ls.flatten.take (ls.cumLen s) ++ (ls s).take r := by
    refine List.ext_getElem
      (by simp only [List.length_append, length_take, List.length_take]; omega) fun i h₁ h₂ => ?_
    rw [take_get]
    rcases lt_or_ge i (ls.cumLen s) with hi | hi
    · rw [List.getElem_append_left (by simpa using hi), take_get]
    · rw [List.getElem_append_right (by simpa using hi), List.getElem_take]
      simp only [length_take]
      rw [← flatten_get_add ls (by simp only [length_take] at h₁; omega) hpos]
      congr 1
      omega
  have hnil : A.evalFrom (A.mtr q (ls.flatten.take (ls.cumLen s))) ((ls s).take r) = [] :=
    hA.2 (xs s) _ _ (List.take_prefix _ _) fun h => by
      have := congrArg List.length h
      rw [List.length_take] at this
      change min r (ls s).length = (ls s).length at this
      omega
  exact ⟨s, by rw [hsplit, SequentialTransducer.evalFrom_append, hout, hnil, List.append_nil]⟩

/-- **Jürgensen–Konstantinidis, Theorem 11.3 (ϑ = ω).** For an injective encoding `f` of a
finite alphabet, `f(X)` is a solid code iff `f` has a state-invariant decoder without look-ahead
with finitely many states; such a decoder decodes every infinite message. -/
theorem isSolid_range_iff_exists_omegaDecoder [Finite X] [Inhabited Y] {f : X → List Y}
    (hf : Function.Injective f) :
    IsSolid (Set.range f) ↔
      ∃ (Q : Type u) (_ : Finite Q) (A : SequentialTransducer Q Y X),
        IsStateInvariantDecoder A f ∧ ∀ q xs, A.OmegaOutputs q (xs.map f).flatten xs := by
  rw [isSolid_range_iff_exists_decoder hf]
  exact ⟨fun ⟨Q, hQ, A, hA⟩ => ⟨Q, hQ, A, hA, fun q xs => hA.omegaOutputs q xs⟩,
    fun ⟨Q, hQ, A, hA, _⟩ => ⟨Q, hQ, A, hA⟩⟩

end Cslib.Language
