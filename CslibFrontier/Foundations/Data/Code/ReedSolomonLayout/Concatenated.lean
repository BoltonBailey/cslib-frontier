/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.GeneralizedMinimumDistance
public import CslibFrontier.Foundations.Data.Code.ReedSolomonLayout.Vector
import Batteries.Data.Vector.Lemmas

/-!
# Executable threshold decoding of concatenated Reed–Solomon words

This specialization of the threshold search in [Roth2006], Figure 12.1, stores
the inner decisions once. Each trial computes one mixed candidate and verifies
its systematic re-encoding and its distance after inner encoding. The equivalence
below covers rejection as well as recovery inside the product radius. The exact
acceptance statement for this shortened and punctured layout is an original
application of the general decoding theorem.

Distinct nonzero locators suffice for the consecutive power checks. The special case of
`N`th roots of unity gives ordinary Reed–Solomon evaluation words.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §12.2, Figure 12.1, p. 370][Roth2006]
-/

public section

namespace Cslib.Code.ReedSolomonLayout

variable {N k n : ℕ} (p : ReedSolomonLayout N k n)
  {F B κ : Type*} [Field F] [DecidableEq F] [Fintype κ] [DecidableEq B]

/-- Decode the transmitted inner blocks, returning the systematic symbols.
A threshold trial accepts only after both membership and bit or symbol distance
have been checked against the original input. -/
def decodeConcatVectorAt (x : Fin N → F) (inner : F → κ → B) (dec : (κ → B) → F)
    (d : ℕ) (y : Fin n × κ → B) : Option (Fin k → F) :=
  let z := Vector.ofFn fun i => dec fun j => y (i, j)
  let data := fun x : Fin n → F => x ∘ Fin.castLE p.data_le
  ((List.range ((d + 1) / 2)).findSome? fun i =>
    let E := gmdErasures inner y z.get (i + 1)
    let c := p.candidateVectorAt x E z.get
    let check := p.encodeVectorAt x (data c.get)
    if check.get = c.get ∧ 2 * hammingDist (concat inner c.get) y < d * (n - k + 1) then
      some c.get
    else none).map data

/-- With a nearest inner decoder, the executable search returns exactly those
messages whose concatenated distance from the input is below half the product bound. -/
theorem decodeConcatVectorAt_eq_some_iff {x : Fin N → F}
    (hi : Function.Injective x) (hne : ∀ i, x i ≠ 0)
    {inner : F → κ → B} {dec : (κ → B) → F} {d : ℕ}
    (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : BitString.IsNearestDecoder inner dec) (m : Fin k → F) (y : Fin n × κ → B) :
    p.decodeConcatVectorAt x inner dec d y = some m ↔
      2 * hammingDist (concat inner (p.encodeVectorAt x m).get) y < d * (n - k + 1) := by
  let tx := fun a : Fin k → F => (p.encodeVectorAt x a).get
  let data := fun x : Fin n → F => x ∘ Fin.castLE p.data_le
  let C := {c | tx (data c) = c}
  let outer := fun E w => (p.candidateVectorAt x E w).get
  have read (a) : data (tx a) = a := p.encodeVectorAt_systematic x a
  have mem : tx m ∈ C := congrArg tx (read m)
  have correct : ∀ E w c, c ∈ C →
      2 * (disagreementsOutside E w c).card + E.card < n - k + 1 → outer E w = c := by
    intro E w c hc hb
    change tx (data c) = c at hc
    have he := p.candidateVectorAt_eq hi hne (data c) (w := w) (E := E) (by
      change 2 * (disagreementsOutside E w (tx (data c))).card + E.card ≤ n - k
      rw [hc]
      exact Nat.le_of_lt_succ hb)
    exact he.trans hc
  dsimp only [decodeConcatVectorAt]
  rw [funext (Vector.get_ofFn _)]
  change (gmdDecode inner dec C outer d (n - k + 1) y).map data = some m ↔ _
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hm, hy⟩ := gmdDecode_sound hc
    change tx (data c) = c at hm
    change 2 * hammingDist (concat inner (tx (data c))) y < _
    rwa [hm]
  · intro h
    rw [gmdDecode_eq hinner hd correct mem h, Option.map_some, read]

end Cslib.Code.ReedSolomonLayout
