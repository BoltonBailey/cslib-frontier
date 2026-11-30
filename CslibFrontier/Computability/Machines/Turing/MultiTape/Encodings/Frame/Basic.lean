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

The encoding machines call `Cslib.Encoding.delimit` and its readers `Cslib.Encoding.undelimit` and
`Cslib.Encoding.dropDelimited` a *frame*. The names here are reducible, so `simp` and `rw` see the
upstream functions and their lemmas. Upstream's `simp` lemmas get low priority here and in the
modules of the other encodings, so that the restatements below apply first. They keep these names
in `simp` normal forms, and they hold by `rfl`, so they also rewrite in types, which upstream's
`@[simps]` lemmas do not. #7738 tracks replacing the names.
-/

attribute [simp low] Cslib.Encoding.delimit_nil Cslib.Encoding.delimit_cons
  Cslib.Encoding.length_delimit Cslib.Encoding.delimit_ne_nil Cslib.Encoding.undelimit_delimit
  Cslib.Encoding.undelimit_delimit_append Cslib.Encoding.dropDelimited_delimit_append
  Cslib.Encoding.undelimit_true_cons_cons Cslib.Encoding.dropDelimited_true_cons_cons

namespace Turing.MultiTapeTM

/-- Each symbol `b` of `w` as `[true, b]`, followed by `[false]`. -/
public abbrev frame : List Bool → List Bool := Cslib.Encoding.delimit

/-- The word framed at the start of a word, see `Turing.MultiTapeTM.frame`. -/
public abbrev unframe : List Bool → List Bool := Cslib.Encoding.undelimit

/-- What follows the frame at the start of a word, see `Turing.MultiTapeTM.frame`. -/
public abbrev dropFrame : List Bool → List Bool := Cslib.Encoding.dropDelimited

public lemma frame_eq (w : List Bool) : frame w = w.flatMap (fun b => [true, b]) ++ [false] := rfl

@[simp, nolint simpNF]
public lemma frame_nil : frame [] = [false] := rfl

@[simp, nolint simpNF]
public lemma frame_cons (b : Bool) (w : List Bool) : frame (b :: w) = true :: b :: frame w := rfl

@[simp, nolint simpNF]
public lemma length_frame (w : List Bool) : (frame w).length = 2 * w.length + 1 :=
  Cslib.Encoding.length_delimit w

@[simp, nolint simpNF]
public lemma unframe_true_cons_cons (b : Bool) (v : List Bool) :
    unframe (true :: b :: v) = b :: unframe v := rfl

@[simp, nolint simpNF]
public lemma dropFrame_true_cons_cons (b : Bool) (v : List Bool) :
    dropFrame (true :: b :: v) = dropFrame v := rfl

/-- Framing a unary block doubles its run of `true` bits before the delimiter. -/
public lemma frame_replicate_true (n : ℕ) :
    frame (List.replicate n true) = List.replicate (2 * n) true ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, Nat.mul_succ]

@[simp, nolint simpNF]
public lemma unframe_frame_append (w u : List Bool) : unframe (frame w ++ u) = w :=
  Cslib.Encoding.undelimit_delimit_append w u

@[simp, nolint simpNF]
public lemma unframe_frame (w : List Bool) : unframe (frame w) = w :=
  Cslib.Encoding.undelimit_delimit w

@[simp, nolint simpNF]
public lemma dropFrame_frame_append (w u : List Bool) : dropFrame (frame w ++ u) = u :=
  Cslib.Encoding.dropDelimited_delimit_append w u

/-- A framed word followed by another word determines both. -/
public theorem frame_append_inj {w w' u u' : List Bool} (h : frame w ++ u = frame w' ++ u') :
    w = w' ∧ u = u' :=
  Cslib.Encoding.delimit_append_inj h

public theorem frame_injective : Function.Injective frame := Cslib.Encoding.delimit_injective

@[simp, nolint simpNF]
public lemma frame_ne_nil (w : List Bool) : frame w ≠ [] := Cslib.Encoding.delimit_ne_nil w

end Turing.MultiTapeTM
