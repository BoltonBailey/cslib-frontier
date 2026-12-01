/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.Information
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype

/-!
# Tetrahedral random oblivious transfer

A finite counting step toward [Beaver2027], Theorem 4.1 (PDF p. 3), using
Figures 2 and 3. A sample is one of the 24 equiprobable permutations of four
distinct cards. Alice sees the ordered first two cards; Bob sees the third.
The checked client identifies this input law with
`Cslib.Crypto.Protocols.OT.deal211`.

The public message is deterministic. The views record every local input, message and
output. Probability is count divided by 24. These counts establish the finite
correctness and privacy identities for a single forward table experiment.
The typed protocol realization of Theorem 4.1 is tracked in
the submission 1234 row in [#2527](https://github.com/cslib-community/cslib-frontier/issues/2527)
([extraction record #2529](https://github.com/cslib-community/cslib-frontier/pull/2529)).

## Main definitions

* `shuffle`, `aliceTable`, `bobTable`: the literal S4 protocol and lookup tables.
* `aliceView`, `bobView`: complete passive views including local hand, public message and output.

## Main results

* `correctness`, `uniform_output`: selected-bit correctness and the uniform ideal output triple.
* `alice_privacy`, `bob_privacy`: exact finite counting identities for both passive views.

## References

* [D. Beaver, *Correlated Group Interactions*][Beaver2027], Theorem 4.1 and Figures 2–3.
-/

public section

namespace Cslib.Crypto.Protocols.OT.Tetrahedral

/-- The 24 possible full shuffles, in lexicographic order (Figure 5). -/
@[expose] def shuffle (k : Fin 24) : Fin 4 → Fin 4 :=
  (![
    ![0, 1, 2, 3],
    ![0, 1, 3, 2],
    ![0, 2, 1, 3],
    ![0, 2, 3, 1],
    ![0, 3, 1, 2],
    ![0, 3, 2, 1],
    ![1, 0, 2, 3],
    ![1, 0, 3, 2],
    ![1, 2, 0, 3],
    ![1, 2, 3, 0],
    ![1, 3, 0, 2],
    ![1, 3, 2, 0],
    ![2, 0, 1, 3],
    ![2, 0, 3, 1],
    ![2, 1, 0, 3],
    ![2, 1, 3, 0],
    ![2, 3, 0, 1],
    ![2, 3, 1, 0],
    ![3, 0, 1, 2],
    ![3, 0, 2, 1],
    ![3, 1, 0, 2],
    ![3, 1, 2, 0],
    ![3, 2, 0, 1],
    ![3, 2, 1, 0]]) k

/-- Every indexed shuffle really is a permutation. -/
theorem shuffle_injective : ∀ k, Function.Injective (shuffle k) := by decide

/-- No shuffle is sampled twice. -/
theorem shuffle_index_injective : Function.Injective shuffle := by decide

-- The finite function enumerator has 256 entries; kernel reduction traverses this list.
set_option maxRecDepth 4096 in
/-- All permutations occur: the indexed experiment is exactly uniform on S4. -/
theorem shuffle_complete : ∀ f : Fin 4 → Fin 4,
    Function.Injective f → ∃ k, shuffle k = f := by decide

/-- Alice's message (X=0, Y=1, Z=2) and two output bits, Figure 2.
Diagonal entries are arbitrary and never reached by a permutation. -/
@[expose] def aliceTable (a b : Fin 4) : Fin 3 × (Bool × Bool) :=
  (![![(0, (false, false)), (2, (true, true)), (0, (true, true)), (1, (true, false))],
     ![(1, (true, true)), (0, (false, false)), (1, (false, true)), (0, (false, false))],
     ![(2, (true, false)), (0, (false, true)), (0, (false, false)), (2, (false, false))],
     ![(0, (true, false)), (2, (false, true)), (1, (false, false)),
       (0, (false, false))]]) a b

/-- Bob's selection bit and received bit, Figure 3. -/
@[expose] def bobTable (msg : Fin 3) (c : Fin 4) : Bool × Bool :=
  (![![(false, false), (false, true), (true, false), (true, true)],
     ![(false, false), (true, false), (false, true), (true, true)],
     ![(false, false), (true, false), (true, true), (false, true)]]) msg c

/-- Alice's public announcement. -/
@[expose] def message (k : Fin 24) : Fin 3 :=
  (aliceTable (shuffle k 0) (shuffle k 1)).1

/-- Alice's two random output bits. -/
@[expose] def senderOutput (k : Fin 24) : Bool × Bool :=
  (aliceTable (shuffle k 0) (shuffle k 1)).2

/-- Bob's selection and received bit. -/
@[expose] def receiverOutput (k : Fin 24) : Bool × Bool :=
  bobTable (message k) (shuffle k 2)

/-- Alice's complete view of a forward deal. -/
structure AliceView where
  /-- The two cards in their original order. -/
  hand : Fin 4 × Fin 4
  /-- Alice's public announcement. -/
  announcement : Fin 3
  /-- The two random output bits. -/
  outputs : Bool × Bool
  deriving DecidableEq, Fintype

/-- Bob's complete view of a forward deal. -/
structure BobView where
  /-- The card dealt to Bob. -/
  card : Fin 4
  /-- Alice's public announcement. -/
  announcement : Fin 3
  /-- The selected position of Alice's output. -/
  selection : Bool
  /-- The bit obtained at that position. -/
  received : Bool
  deriving DecidableEq, Fintype

/-- Alice's complete passive view. -/
@[expose] def aliceView (k : Fin 24) : AliceView where
  hand := (shuffle k 0, shuffle k 1)
  announcement := message k
  outputs := senderOutput k

/-- Bob's complete passive view. -/
@[expose] def bobView (k : Fin 24) : BobView where
  card := shuffle k 2
  announcement := message k
  selection := (receiverOutput k).1
  received := (receiverOutput k).2

open Cslib.Crypto.Protocols.OT (otSelect)

/-- Correctness in every possible shuffle, not merely with high probability. -/
theorem correctness : ∀ k,
    (receiverOutput k).2 = otSelect (senderOutput k) (receiverOutput k).1 := by decide

/-- Each ideal triple of two sender bits and selection occurs exactly three times.
Under a uniform shuffle it therefore has probability 3/24 = 1/8. -/
theorem uniform_output : ∀ (bits : Bool × Bool) (s : Bool),
    (Finset.univ.filter fun k => senderOutput k = bits ∧ (receiverOutput k).1 = s).card
      = 3 := by decide

-- The full view space has 192 elements, each checked against 24 shuffles.
set_option maxRecDepth 4096 in
/-- The selection is a fair bit conditional on Alice's *complete* view.
This gives perfect privacy against Alice even after recording her ordered hand. -/
theorem alice_privacy : ∀ (v : AliceView) (s : Bool),
    2 * (Finset.univ.filter fun k => aliceView k = v ∧ (receiverOutput k).1 = s).card
      = (Finset.univ.filter fun k => aliceView k = v).card := by decide

/-- The unselected sender bit is fair conditional on Bob's *complete* view. -/
theorem bob_privacy : ∀ (v : BobView) (b : Bool),
    2 * (Finset.univ.filter fun k => bobView k = v ∧
      otSelect (senderOutput k) (!(receiverOutput k).1) = b).card
      = (Finset.univ.filter fun k => bobView k = v).card := by decide

end Cslib.Crypto.Protocols.OT.Tetrahedral
