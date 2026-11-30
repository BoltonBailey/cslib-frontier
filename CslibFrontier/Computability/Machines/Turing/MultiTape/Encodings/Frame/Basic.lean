/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (reducible names for `Cslib.Encoding`, removed by #7738)

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Delimit

/-! # Framed words for the encoding machines

The encoding machines call `Cslib.Encoding.delimit` a *frame*, under a reducible name, so that
`simp` sees the upstream function and its lemmas; its readers `Cslib.Encoding.undelimit` and
`Cslib.Encoding.dropDelimited` are re-exported with their lemmas. Upstream's `simp` lemmas about
`delimit` and the other encodings get low priority here and in the modules of those encodings, so
that the restatements apply first. They keep the local names in `simp` normal forms, and they hold
by `rfl`, so they also rewrite in types, which upstream's `@[simps]` lemmas do not. #7738 tracks
replacing the names.
-/

attribute [simp low] Cslib.Encoding.delimit_nil Cslib.Encoding.delimit_cons
  Cslib.Encoding.length_delimit Cslib.Encoding.delimit_ne_nil

namespace Turing.MultiTapeTM

/-- Each symbol `b` of `w` as `[true, b]`, followed by `[false]`. -/
public abbrev frame : List Bool → List Bool := Cslib.Encoding.delimit

export Cslib.Encoding (undelimit dropDelimited undelimit_true_cons_cons
  dropDelimited_true_cons_cons undelimit_delimit undelimit_delimit_append
  dropDelimited_delimit_append)

public lemma frame_eq (w : List Bool) : frame w = w.flatMap (fun b => [true, b]) ++ [false] := rfl

@[simp, nolint simpNF]
public lemma frame_nil : frame [] = [false] := rfl

@[simp, nolint simpNF]
public lemma frame_cons (b : Bool) (w : List Bool) : frame (b :: w) = true :: b :: frame w := rfl

@[simp, nolint simpNF]
public lemma length_frame (w : List Bool) : (frame w).length = 2 * w.length + 1 :=
  Cslib.Encoding.length_delimit w

/-- Framing a unary block doubles its run of `true` bits before the delimiter. -/
public lemma frame_replicate_true (n : ℕ) :
    frame (List.replicate n true) = List.replicate (2 * n) true ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, Nat.mul_succ]

/-- A framed word followed by another word determines both. -/
public theorem frame_append_inj {w w' u u' : List Bool} (h : frame w ++ u = frame w' ++ u') :
    w = w' ∧ u = u' :=
  Cslib.Encoding.delimit_append_inj h

public theorem frame_injective : Function.Injective frame := Cslib.Encoding.delimit_injective

@[simp, nolint simpNF]
public lemma frame_ne_nil (w : List Bool) : frame w ≠ [] := Cslib.Encoding.delimit_ne_nil w

/-! Former names of the readers and their round-trip lemmas. Nothing here uses them; they are kept
for changes in preparation that use only these, and removed by the next part of #7738. -/

/-- The former name of `Cslib.Encoding.undelimit`. -/
public abbrev unframe : List Bool → List Bool := Cslib.Encoding.undelimit

/-- The former name of `Cslib.Encoding.dropDelimited`. -/
public abbrev dropFrame : List Bool → List Bool := Cslib.Encoding.dropDelimited

public lemma unframe_frame (w : List Bool) : unframe (frame w) = w :=
  Cslib.Encoding.undelimit_delimit w

public lemma unframe_frame_append (w u : List Bool) : unframe (frame w ++ u) = w :=
  Cslib.Encoding.undelimit_delimit_append w u

public lemma dropFrame_frame_append (w u : List Bool) : dropFrame (frame w ++ u) = u :=
  Cslib.Encoding.dropDelimited_delimit_append w u

end Turing.MultiTapeTM
