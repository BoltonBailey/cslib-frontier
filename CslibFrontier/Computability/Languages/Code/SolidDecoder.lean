/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.DA.Transducer
public import CslibFrontier.Computability.Languages.Code.Solid

/-!
# Solid codes and state-invariant decoders

Let `f : X → List Y` encode the letters of `X` by the words of a code `K = f(X)`. A
*state-invariant decoder without look-ahead* for `f` [JurgensenKonstantinidis1997,
Definition 11.1, p. 589] is a finite deterministic transducer that, started in any state, outputs
`x` after reading `f x` and outputs nothing while reading a proper prefix of `f x`. Such a decoder
recovers each codeword as soon as it has been read, whatever happened before.

Decoders are CSLib sequential transducers (`Cslib.Automata.SequentialTransducer`), whose output
from a state `q` on an input word is `evalFrom q`. Their start state plays no role in the
definition; it only makes the state type nonempty, as the chapter's transducers are.

This module proves **Theorem 11.3** of the chapter for finite words: for an injective `f` with a
finite source alphabet, `f(X)` is a solid code iff such a decoder exists
(`isSolid_range_iff_exists_decoder`). The decoder built for a solid code keeps, as its state,
the longest suffix of the input read so far that is a proper prefix of a codeword
(`solidDecoder`).

The chapter states the theorem also for infinite input words and assumes both alphabets have
at least two letters; neither is needed here.

## Main definitions

* `Cslib.Language.IsStateInvariantDecoder`: Definition 11.1.
* `Cslib.Language.DecoderState`: the states of `solidDecoder`.
* `Cslib.Language.solidDecoder`: the decoder for a solid code.

## Main results

* `Cslib.Language.isSolid_range_iff_exists_decoder`: Theorem 11.3 for finite words.
* `Cslib.Language.IsStateInvariantDecoder.isSolid`: a code with a state-invariant decoder is
  solid.
* `Cslib.Language.isStateInvariantDecoder_solidDecoder`: `solidDecoder` is a state-invariant
  decoder for an injective encoding onto a solid code.
* `Cslib.Language.finite_decoderState`: a finite source alphabet gives `solidDecoder` finitely
  many states.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open Cslib.Automata

universe u v w

variable {X : Type v} {Y : Type u}

/-- Definition 11.1: a *state-invariant decoder without look-ahead* for `f`: from every state it
outputs `x` on reading `f x`, and nothing on reading a proper prefix of `f x`. -/
@[expose] def IsStateInvariantDecoder {Q : Type w} (A : SequentialTransducer Q Y X)
    (f : X → List Y) : Prop :=
  (∀ x q, A.evalFrom q (f x) = [x]) ∧ ∀ x q u, u <+: f x → u ≠ f x → A.evalFrom q u = []

/-- If `f` has a state-invariant decoder, then `f(X)` is a solid code. -/
theorem IsStateInvariantDecoder.isSolid {Q : Type w} {A : SequentialTransducer Q Y X}
    {f : X → List Y} (hA : IsStateInvariantDecoder A f) : IsSolid (Set.range f) := by
  obtain ⟨h₁, h₂⟩ := hA
  have hne (a : X) : f a ≠ [] := fun ha => by simpa [ha] using h₁ a A.start
  refine ⟨fun ⟨x, hx⟩ => hne x hx, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨v₁, v₂, hv⟩
    have hb := h₁ b A.start
    rw [← hv, A.evalFrom_append, A.evalFrom_append] at hb
    by_cases hv₂ : v₂ = []
    · subst hv₂
      have hpre : A.evalFrom A.start v₁ = [] :=
        h₂ b A.start v₁ ⟨f a, by simpa using hv⟩ fun h => hne a (by simpa [h] using hv)
      obtain rfl : a = b := by simpa [hpre, h₁] using hb
      rfl
    · have hpre : A.evalFrom A.start (v₁ ++ f a) = [] :=
        h₂ b A.start _ ⟨v₂, hv⟩ fun h => hv₂ (by simpa [h] using hv)
      simp [A.evalFrom_append, h₁] at hpre
  · intro u₁ u₂ u₃ _ hu₂ hu₃ ⟨a, ha⟩ ⟨b, hb⟩
    have hA := h₁ a A.start
    rw [ha, A.evalFrom_append, h₂ a _ u₁ ⟨u₂, ha.symm⟩ (fun h => hu₂ (by simpa [h] using ha)),
      List.nil_append, h₂ b _ u₂ ⟨u₃, hb.symm⟩ (fun h => hu₃ (by simpa [h] using hb))] at hA
    simp at hA

section Construction

variable (f : X → List Y)

/-- The states of `solidDecoder f`: the empty word and the proper prefixes of codewords. -/
@[expose] def DecoderState : Set (List Y) :=
  {w | w = [] ∨ ∃ x, w <+: f x ∧ w ≠ f x}

/-- A word that is a codeword or a state. -/
private def IsDecoderWord (w : List Y) : Prop :=
  w ∈ Set.range f ∨ w ∈ DecoderState f

open Classical in
/-- The longest suffix of `w` that is a codeword or a state. -/
private noncomputable def longestSuffix (w : List Y) : List Y :=
  w.drop (Nat.find (⟨w.length, Or.inr (Or.inl (by simp))⟩ :
    ∃ k, IsDecoderWord f (w.drop k)))

private theorem longestSuffix_suffix (w : List Y) : longestSuffix f w <:+ w :=
  List.drop_suffix _ _

private theorem isDecoderWord_longestSuffix (w : List Y) :
    IsDecoderWord f (longestSuffix f w) := by
  classical
  exact Nat.find_spec (⟨w.length, Or.inr (Or.inl (by simp))⟩ :
    ∃ k, IsDecoderWord f (w.drop k))

private theorem length_le_longestSuffix {s w : List Y} (hs : s <:+ w) (hP : IsDecoderWord f s) :
    s.length ≤ (longestSuffix f w).length := by
  classical
  have hs' := List.suffix_iff_eq_drop.mp hs
  have := Nat.find_min' (⟨w.length, Or.inr (Or.inl (by simp))⟩ :
    ∃ k, IsDecoderWord f (w.drop k)) (m := w.length - s.length) (hs' ▸ hP)
  simp only [longestSuffix, List.length_drop]
  have := hs.length_le
  omega

/-- A finite source alphabet gives `solidDecoder f` finitely many states. -/
theorem finite_decoderState [Finite X] : (DecoderState f).Finite := by
  refine ((Set.finite_singleton []).union
    (Set.finite_iUnion fun x => (f x).inits.finite_toSet)).subset ?_
  rintro w (rfl | ⟨x, hx, -⟩)
  · exact Or.inl rfl
  · exact Or.inr (Set.mem_iUnion.mpr ⟨x, (List.mem_inits _ _).mpr hx⟩)

open Classical in
/-- The decoder of Theorem 11.3: its state is the longest suffix of the input read so far that is
a proper prefix of a codeword; when a codeword has been read, it outputs the decoded letter and
returns to the empty word, which is also its start state. -/
noncomputable def solidDecoder : SequentialTransducer (DecoderState f) Y X where
  tr q y :=
    if h : longestSuffix f (q.val ++ [y]) ∈ Set.range f then ⟨[], Or.inl rfl⟩
    else ⟨longestSuffix f (q.val ++ [y]), (isDecoderWord_longestSuffix f _).resolve_left h⟩
  start := ⟨[], Or.inl rfl⟩
  emit q y :=
    if h : longestSuffix f (q.val ++ [y]) ∈ Set.range f then [h.choose] else []

variable {f}

private theorem solidDecoder_emit_of_notMem (q : DecoderState f) (y : Y)
    (h : longestSuffix f (q.val ++ [y]) ∉ Set.range f) : (solidDecoder f).emit q y = [] := by
  simp [solidDecoder, h]

private theorem solidDecoder_tr_of_notMem (q : DecoderState f) (y : Y)
    (h : longestSuffix f (q.val ++ [y]) ∉ Set.range f) :
    ((solidDecoder f).tr q y).val = longestSuffix f (q.val ++ [y]) := by
  simp [solidDecoder, h]

private theorem solidDecoder_emit_of_mem (q : DecoderState f) (y : Y)
    (h : longestSuffix f (q.val ++ [y]) ∈ Set.range f) :
    (solidDecoder f).emit q y = [h.choose] := by
  simp [solidDecoder, h]

/-- While reading a proper prefix `u` of a codeword, the decoder of a solid code writes nothing
and its state ends with `u`. -/
private theorem solidDecoder_prefix (hK : IsSolid (Set.range f)) {x : X} :
    ∀ u r : List Y, u ++ r = f x → r ≠ [] → ∀ q,
      (solidDecoder f).evalFrom q u = [] ∧ u <:+ ((solidDecoder f).mtr q u).val := by
  intro u
  induction u using List.reverseRecOn with
  | nil => exact fun _ _ _ q => ⟨by simp, List.nil_suffix⟩
  | append_singleton u y ih =>
    intro r hr hr0 q
    obtain ⟨hout, hsuf⟩ := ih (y :: r) (by simpa using hr) (List.cons_ne_nil _ _) q
    set s := (solidDecoder f).mtr q u
    have hP : IsDecoderWord f (u ++ [y]) :=
      Or.inr (Or.inr ⟨x, ⟨r, hr⟩, fun h => hr0 (by simpa [h] using hr)⟩)
    have hsy : u ++ [y] <:+ s.val ++ [y] := by
      obtain ⟨t, ht⟩ := hsuf
      exact ⟨t, by rw [← ht, List.append_assoc]⟩
    have hlen := length_le_longestSuffix f hsy hP
    have hcomp : u ++ [y] <:+ longestSuffix f (s.val ++ [y]) :=
      List.suffix_of_suffix_length_le hsy (longestSuffix_suffix f _) hlen
    have hnot : longestSuffix f (s.val ++ [y]) ∉ Set.range f := by
      rintro ⟨b, hb⟩
      obtain ⟨p, hp⟩ := hcomp
      by_cases hp0 : p = []
      · subst hp0
        have h1 : f b = u ++ [y] := hb.trans (by simpa using hp.symm)
        have heq := hK.2.1 _ ⟨b, rfl⟩ _ ⟨x, rfl⟩ ⟨[], r, by rw [h1]; simpa using hr⟩
        have := congrArg List.length (h1.symm.trans (heq.trans hr.symm))
        simp only [List.length_append] at this
        exact hr0 (List.eq_nil_of_length_eq_zero (by omega))
      · exact hK.2.2 p (u ++ [y]) r hp0 (by simp) hr0 ⟨b, hb.trans hp.symm⟩ ⟨x, hr.symm⟩
    refine ⟨?_, ?_⟩
    · rw [SequentialTransducer.evalFrom_append, hout, SequentialTransducer.evalFrom_singleton,
        solidDecoder_emit_of_notMem s y hnot]
      rfl
    · rw [FLTS.mtr_concat_eq, solidDecoder_tr_of_notMem s y hnot]
      exact hcomp

/-- The decoder of a solid code outputs `x` on reading `f x`, from every state. -/
private theorem solidDecoder_output (hf : Function.Injective f) (hK : IsSolid (Set.range f)) (x : X)
    (q : DecoderState f) : (solidDecoder f).evalFrom q (f x) = [x] := by
  have hne : f x ≠ [] := fun h => hK.1 ⟨x, h⟩
  obtain ⟨u, y, hu⟩ := List.eq_nil_or_concat (f x) |>.resolve_left hne
  rw [List.concat_eq_append] at hu
  obtain ⟨hout, hsuf⟩ := solidDecoder_prefix hK u [y] hu.symm (List.cons_ne_nil _ _) q
  set s := (solidDecoder f).mtr q u
  have hsy : f x <:+ s.val ++ [y] := by
    obtain ⟨t, ht⟩ := hsuf
    exact ⟨t, by rw [hu, ← ht, List.append_assoc]⟩
  have hlen := length_le_longestSuffix f hsy (Or.inl ⟨x, rfl⟩)
  obtain ⟨p, hp⟩ := List.suffix_of_suffix_length_le hsy (longestSuffix_suffix f _) hlen
  have hp0 : p = [] := by
    by_contra hp0
    have hlt : (f x).length < (longestSuffix f (s.val ++ [y])).length := by
      rw [← hp, List.length_append]
      have := List.length_pos_of_ne_nil hp0
      omega
    rcases isDecoderWord_longestSuffix f (s.val ++ [y]) with ⟨b, hb⟩ | h | ⟨c, hc, -⟩
    · have := hK.2.1 _ ⟨x, rfl⟩ _ ⟨b, rfl⟩ ⟨p, [], by simp [hb, hp]⟩
      rw [this, hb] at hlt
      exact lt_irrefl _ hlt
    · rw [h] at hlt
      simp at hlt
    · have hinf : f x <:+: f c := (List.IsSuffix.isInfix ⟨p, hp⟩).trans hc.isInfix
      have := hK.2.1 _ ⟨x, rfl⟩ _ ⟨c, rfl⟩ hinf
      have := hc.length_le
      rw [← ‹f x = f c›] at this
      omega
  subst hp0
  rw [List.nil_append] at hp
  rw [hu, SequentialTransducer.evalFrom_append, hout, SequentialTransducer.evalFrom_singleton]
  have hmem : longestSuffix f (s.val ++ [y]) ∈ Set.range f := ⟨x, hp⟩
  rw [solidDecoder_emit_of_mem s y hmem, List.nil_append, List.singleton_inj]
  exact hf (hmem.choose_spec.trans hp.symm)

/-- For an injective encoding onto a solid code, `solidDecoder` is a state-invariant decoder
without look-ahead. -/
theorem isStateInvariantDecoder_solidDecoder (hf : Function.Injective f)
    (hK : IsSolid (Set.range f)) : IsStateInvariantDecoder (solidDecoder f) f := by
  refine ⟨fun x q => solidDecoder_output hf hK x q, fun x q u ⟨r, hr⟩ hne => ?_⟩
  exact (solidDecoder_prefix hK u r hr (fun h => hne (by simpa [h] using hr)) q).1

end Construction

/-- **Jürgensen–Konstantinidis, Theorem 11.3** (finite words): for an injective encoding `f` of a
finite alphabet, `f(X)` is a solid code iff `f` has a state-invariant decoder without look-ahead
with finitely many states. -/
theorem isSolid_range_iff_exists_decoder [Finite X] {f : X → List Y}
    (hf : Function.Injective f) :
    IsSolid (Set.range f) ↔
      ∃ (Q : Type u) (_ : Finite Q) (A : SequentialTransducer Q Y X),
        IsStateInvariantDecoder A f := by
  constructor
  · intro hK
    exact ⟨DecoderState f, (finite_decoderState f).to_subtype, solidDecoder f,
      isStateInvariantDecoder_solidDecoder hf hK⟩
  · rintro ⟨Q, _, A, hA⟩
    exact hA.isSolid

end Cslib.Language
