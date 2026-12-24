/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum

/-!
# The two kinds of table

In the tables of the positive inputs, one entry is true and the others are independent and uniform
decoys. In the tables of the
negative inputs, each entry is uniform in a set of one or two allowed values.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open Cslib.Probability

/-- A random table that has the true entry `y.2` at the position `y.1`. -/
def tableWith {J Λ : Type} [Fintype J] [DecidableEq J] [Fintype Λ] [Nonempty Λ] (y : J × Λ) :
    PMF (J → Λ) :=
  (PMF.uniformOfFintype (J → Λ)).map fun decoys => Function.update decoys y.1 y.2

/-- The values allowed for an entry: `{⊥}`, `{w}` or `{⊥, w}`. The value `⊥` is written `none`. -/
inductive Allowed (W : Type)
  | empty
  | only (w : W)
  | either (w : W)
  deriving Fintype

/-- A uniformly random allowed value. -/
def Allowed.sample {W : Type} : Allowed W → PMF (Option W)
  | .empty => .pure none
  | .only w => .pure (some w)
  | .either w => (PMF.uniformOfFintype Bool).map fun b => if b then some w else none

/-- The paper's `μ_W`. For a uniform `w`, it gives `{⊥}` and `{w}` with probability `1/4` each, and
`{⊥, w}` with probability
`1/2`. -/
def allowedLaw (W : Type) [Fintype W] [Nonempty W] : PMF (Allowed W) :=
  (PMF.uniformOfFintype W).bind fun w =>
    (PMF.uniformOfFintype (Fin 4)).map ![.empty, .only w, .either w, .either w]

/-- A random table whose entries are independent allowed values. -/
def tableIn {L W : Type} [Fintype L] [Finite W] (y : L → Allowed W) : PMF (L → Option W) :=
  PMF.pi fun l => (y l).sample

end MonotoneMatching

end Cslib.CryptoNotes
