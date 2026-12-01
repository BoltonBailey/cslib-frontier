/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredLanguage

/-!
# Tests for anchored instances

Concrete checks for `Cslib.Complexity.QBFProtocol.AnchoredInstance` and its word:

* the record encoding `encRaw` writes the words of the pair encoding of its five fields in order;
* a checked valid anchor, the whole arithmetization of `¬⊤` at the origin, and its proper child,
  the block of `⊤` after the negation, with an in-range point and bit;
* the round trip of the padded fields of both instances, and the strictly shorter word of the
  child.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredInstance

open Cslib.Complexity Cslib.Complexity.QBFProtocol Cslib.Logic.PL Turing.MultiTapeTM

/-- The record encoding of the raw fields is the pair encoding of the five fields in order. -/
example (r : RawInstance) :
    encRaw r = encPair encQBF (encPair encBits (encPair encUnary
      (encPair (encList encBits) encBits))) (r.formula, r.start, r.len, r.point, r.bit) := by
  rw [encRaw_apply]

/-- The closed formula `¬⊤`. -/
abbrev notTop : QBF ℕ := .not .top

/-- The anchor: the whole arithmetization of `¬⊤`, at the origin, asking for bit `0`. -/
def anchor : AnchoredInstance := ⟨notTop, 0, 2, [0, 0], 0⟩

/-- The child: the block of `⊤` after the negation, at the point `(1, 0)`, asking for bit `1`. -/
def child : AnchoredInstance := ⟨notTop, 1, 1, [1, 0], 1⟩

/-- The modulus of `¬⊤` is above `primeBound = 12 * 2 ^ 2 * 3 = 144`. -/
theorem lt_modulus_notTop : 144 < modulus notTop := by
  have h := lt_modulus notTop
  rwa [show primeBound notTop = 144 by decide] at h

/-- The block of the anchor is that of the arithmetization `¬⊤` of the formula. -/
theorem anchor_isFor : anchor.IsFor (ArithQBF.not .top) := ⟨[], by decide, by decide⟩

/-- **The anchor is valid.** -/
theorem anchor_valid : anchor.Valid :=
  anchor_isFor.valid (by decide) (by decide) (fun v hv => by
    simp only [anchor, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact lt_trans (by norm_num) lt_modulus_notTop)
    (lt_trans (by decide) lt_modulus_notTop)

/-- The block of the child is that of `⊤`, the argument of the negation. -/
theorem child_isFor : child.IsFor ArithQBF.top := anchor_isFor.not [1, 0] 1

/-- **The child is valid and its word is strictly shorter** than the word of the anchor. -/
theorem child_valid_lt : child.Valid ∧ (encAnchored child).length < (encAnchored anchor).length :=
  AnchoredInstance.IsFor.length_lt anchor_valid anchor_isFor child_isFor (IsChild.not _) rfl
    (by decide) (fun v hv => by
      simp only [child, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact lt_trans (by norm_num) lt_modulus_notTop)
    (lt_trans (by decide) lt_modulus_notTop)

/-- Counting the `true`s of the padded fields of the word recovers both instances. -/
example : anchor.rawOf.toInstance = anchor ∧ child.rawOf.toInstance = child :=
  ⟨AnchoredInstance.rawOf_toInstance _, AnchoredInstance.rawOf_toInstance _⟩

/-- The padded start of the child is one `true` padded to the two tokens of `¬⊤`. -/
example : child.rawOf.start = [true, false] := by decide

end CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredInstance
