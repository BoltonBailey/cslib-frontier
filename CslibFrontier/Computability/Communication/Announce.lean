/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Operations

/-!
# Announcing a value from a finite type

A player can announce any value of their own input in a finite nonempty type `Z` with
`⌈log₂ |Z|⌉` bits: they send a fixed binary encoding of the value and both players decode it.
This is the short-output protocol used, for example, when a single input fixes a rectangle and
the other player names a valid answer, as in the heavy-atom case of
[ChukhinKulikovMihajlinSmal2026], proof of Lemma 5.2 (printed p. 10; PDF p. 11).

## Main results

* `Cslib.Communication.Protocol.exists_aliceSelect` chooses a continuation by a finite message.
* `Cslib.Communication.Protocol.exists_run_eq_left`: Alice announces a function of her input.
* `Cslib.Communication.Protocol.exists_run_eq_right`: Bob announces a function of his input.
-/

public section

namespace Cslib.Communication.Protocol

/-- Alice can choose the continuation from any nonempty finite alphabet by sending
an index, using at most the ceiling of its binary logarithm in extra bits. -/
theorem exists_aliceSelect {X Y Z I : Type*} [Fintype I] [Nonempty I]
    (i : X → I) (p : I → Protocol X Y Z) {d : ℕ} (hp : ∀ j, (p j).depth ≤ d) :
    ∃ q : Protocol X Y Z, q.depth ≤ Nat.clog 2 (Fintype.card I) + d ∧
      ∀ x y, q.run x y = (p (i x)).run x y := by
  obtain ⟨e⟩ : Nonempty (I ↪ BitString (Nat.clog 2 (Fintype.card I))) :=
    Function.Embedding.nonempty_of_card_le (BitString.card ▸ Nat.le_pow_clog one_lt_two _)
  refine ⟨Protocol.aliceSend _ (fun x => e (i x)) (fun z => p (Function.invFun e z)),
    Protocol.depth_aliceSend_le (fun _ => hp _), fun x y => ?_⟩
  rw [Protocol.run_aliceSend, Function.leftInverse_invFun e.injective (i x)]

variable {X Y Z : Type*} [Fintype Z] [Nonempty Z]

/-- Alice announces `f x` in `⌈log₂ |Z|⌉` bits. -/
theorem exists_run_eq_left (f : X → Z) :
    ∃ q : Protocol X Y Z, q.depth ≤ Nat.clog 2 (Fintype.card Z) ∧ ∀ x y, q.run x y = f x := by
  obtain ⟨q, hq, hr⟩ := exists_aliceSelect (Y := Y) f (fun z => output z)
    (d := 0) (fun _ => le_rfl)
  exact ⟨q, hq.trans_eq (add_zero _), hr⟩

/-- Bob announces `f y` in `⌈log₂ |Z|⌉` bits. -/
theorem exists_run_eq_right (f : Y → Z) :
    ∃ q : Protocol X Y Z, q.depth ≤ Nat.clog 2 (Fintype.card Z) ∧ ∀ x y, q.run x y = f y := by
  obtain ⟨q, hq, hrun⟩ := exists_run_eq_left (Y := X) f
  exact ⟨q.swap, by simpa using hq, fun x y => by simp [hrun]⟩

end Cslib.Communication.Protocol
