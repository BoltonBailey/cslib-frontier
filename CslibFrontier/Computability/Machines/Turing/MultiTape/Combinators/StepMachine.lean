/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @9cce4cc7 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.StreamFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork

/-!
# Step machines, on words

A machine that carries the state of a step machine on tape `V`, behind two cells that record the
symbol under the input head. Each round records that symbol with `peekInput`, emits with `E` and
computes the next state with `Nm` (`frozenRound`), writes the move of the input head to tape `M`
with `Mm` and moves the input head there, and writes to tape `C` with `Cm` whether another round
follows. The input head stays where the step machine has it between the rounds.

## Main definitions

* `Turing.MultiTapeTM.stepRound`: one round.

## Main results

* `Turing.MultiTapeTM.transformsTapesAt_stepRound`: the specification of a round.
-/

namespace Turing.MultiTapeTM

variable {K : ℕ} {SE SN SM SC : Type*}
  {E : MultiTapeTM K Bool SE} {Nm : MultiTapeTM K Bool SN} {Mm : MultiTapeTM K Bool SM}
  {Cm : MultiTapeTM K Bool SC} {V N F C M : Fin K}

/-- The two cells in front of the state on tape `V`, before the symbol under the input head is
recorded in them. -/
@[expose] public def slot : List Bool := [false, false]

/-- One round: clear the flag tape `C`, record the symbol under the input head on tape `V`, emit
with `E` and compute the next state with `Nm`, write the move to tape `M` with `Mm`, move the input
head, clear tape `M` and write the flag with `Cm`. -/
public noncomputable def stepRound (E : MultiTapeTM K Bool SE) (Nm : MultiTapeTM K Bool SN)
    (Mm : MultiTapeTM K Bool SM) (Cm : MultiTapeTM K Bool SC) (V N F C M : Fin K)
    (hVN : V ≠ N) (hVF : V ≠ F) (hNF : N ≠ F) :=
  ((clearWork Bool).extendTapes (tapeEmb C)).freezeInput.seq
    ((peekInput.extendTapes (tapeEmb V)).seq
      ((frozenRound E Nm V N F hVN hVF hNF).freezeInput.seq
        (Mm.freezeInput.seq
          ((moveInput.extendTapes (tapeEmb M)).seq
            (((clearWork Bool).extendTapes (tapeEmb M)).freezeInput.seq Cm.freezeInput)))))

/-- The tapes between two rounds: the state `w` on tape `V` behind the two cells of `slot`, and
the flag `c` on tape `C`. -/
@[expose] public def stepTapes (V C : Fin K) (w c : List Bool) : Fin K → List Bool :=
  Function.update (Function.update (fun _ => []) V (slot ++ w)) C c

/-- The time of a round, in the lengths of the old flag `lc`, of the word `lu` that the parts
read, of the new state `lv` and of the move `lm`, and the times of the parts. -/
@[expose] public def stepRoundTime (lc lu lv lm tE tN tM tC : ℕ) : ℕ :=
  3 * (lc + 1) + (2 + ((tE + (tN + (3 * (lu + 1) + ((3 * lv + 10) + 3 * (lv + 1))))) +
    (tM + (1 + (3 * (lm + 1) + tC)))))

/-- The space of a round, as `stepRoundTime`, on `K` tapes. -/
@[expose] public def stepRoundSpace (K lc lu lv lm sE sN sM sC : ℕ) : ℕ :=
  lc + 1 + K + ((2 + (K - 1)) + ((sE + (sN + ((lu + 1 + K) + ((4 * lv + K + 15) +
    (lv + 1 + K))))) + (sM + ((1 + (K - 1)) + ((lm + 1 + K) + sC)))))

lemma update_blank_nil {l V : Fin K} (hl : l ≠ V) (v : List Bool) :
    Function.update (Function.update (fun _ : Fin K => ([] : List Bool)) V v) l [] =
      Function.update (fun _ => []) V v := by
  funext j
  by_cases hj : j = l
  · subst hj
    simp [hl]
  · simp [hj]

/-- **A round.** If, from the state `w` behind the symbol `a` under the input head, `E` emits `e`
and `Nm` computes the next state `w'`, and from `w'` `Mm` writes the move `m` and `Cm` the flag
`c'`, then a round takes the state `w` and any flag to `w'` and the flag `c'`, emitting `e`, and
moves the input head by `m`. -/
public theorem transformsTapesAt_stepRound (hVN : V ≠ N) (hVF : V ≠ F) (hNF : N ≠ F)
    (hVC : V ≠ C) (hVM : V ≠ M) (x : List Bool) (p : Fin (x.length + 2))
    {w w' c c' e m : List Bool} {tE sE tN sN tM sM tC sC : ℕ}
    (hE : TransformsTapes E (fun _ ws => ws = Function.update (fun _ => []) V
        (peekWord (inputSymbolAt x p) ++ w))
      (fun _ ws ws' em => ws' = ws ∧ em = e) tE sE)
    (hN : TransformsTapes Nm (fun _ ws => ws = Function.update (fun _ => []) V
        (peekWord (inputSymbolAt x p) ++ w))
      (fun _ ws ws' em => ws' = Function.update ws N (slot ++ w') ∧ em = []) tN sN)
    (hM : TransformsTapes Mm (fun _ ws => ws = Function.update (fun _ => []) V (slot ++ w'))
      (fun _ ws ws' em => ws' = Function.update ws M m ∧ em = []) tM sM)
    (hC : TransformsTapes Cm (fun _ ws => ws = Function.update (fun _ => []) V (slot ++ w'))
      (fun _ ws ws' em => ws' = Function.update ws C c' ∧ em = []) tC sC) :
    TransformsTapesAt (stepRound E Nm Mm Cm V N F C M hVN hVF hNF)
      (fun input p₀ ws => input = x ∧ p₀.val = p.val ∧ ws = stepTapes V C w c)
      (fun input _ _ p' ws' em => input = x ∧ p'.val = (moveInputPos p (moveOfCell m.head?)).val ∧
        ws' = stepTapes V C w' c' ∧ em = e)
      (stepRoundTime c.length (peekWord (inputSymbolAt x p) ++ w).length (slot ++ w').length
        m.length tE tN tM tC)
      (stepRoundSpace K c.length (peekWord (inputSymbolAt x p) ++ w).length (slot ++ w').length
        m.length sE sN sM sC) := by
  set a := inputSymbolAt x p
  -- clear the flag
  have h₁ := TransformsWords.freezeInput ((transformsTapes_clearWork_tapeEmb C c).words
    (ws := stepTapes V C w c) (ws' := Function.update (fun _ => []) V (slot ++ w)) (e := [])
    (fun _ => by simp [stepTapes])
    fun _ _ _ ⟨h, he⟩ => ⟨by rw [h, stepTapes, Function.update_idem, update_blank_nil hVC.symm],
      he⟩) x p.val
  -- record the symbol under the input head
  have h₂ := (transformsTapesAt_peekInput.tapeEmb V).wordsAt (x := x) (p := p.val) (p' := p.val)
    (ws := Function.update (fun _ => []) V (slot ++ w))
    (ws' := Function.update (fun _ => []) V (peekWord a ++ w)) (e := [])
    (fun _ _ => by simp [slot]) fun q q' v e' hq ⟨v', ⟨hq', hv, he⟩, h⟩ => by
      obtain rfl : q = p := Fin.ext hq
      exact ⟨by rw [hq'], by rw [h, hv]; simp [slot, a], he⟩
  -- emit and compute the next state
  have h₃ := TransformsWords.freezeInput (transformsTapes_frozenRound hVN hVF hNF hE hN) x p.val
  -- write the move, move the input head and clear the move
  have h₄ := TransformsWords.freezeInput (hM.words
    (ws' := Function.update (Function.update (fun _ => []) V (slot ++ w')) M m) (e := [])
    (fun _ => rfl) fun _ _ _ h => h) x p.val
  have h₅ := (transformsTapesAt_moveInput.tapeEmb M).wordsAt (x := x) (p := p.val)
    (p' := (moveInputPos p (moveOfCell m.head?)).val)
    (ws := Function.update (Function.update (fun _ => []) V (slot ++ w')) M m)
    (ws' := Function.update (Function.update (fun _ => []) V (slot ++ w')) M m) (e := [])
    (fun _ _ => trivial) fun q q' v e' hq ⟨v', ⟨hq', hv, he⟩, h⟩ => by
      obtain rfl : q = p := Fin.ext hq
      exact ⟨by rw [hq']; simp, by rw [h, hv]; simp, he⟩
  have h₆ := TransformsWords.freezeInput ((transformsTapes_clearWork_tapeEmb M m).words
    (ws := Function.update (Function.update (fun _ => []) V (slot ++ w')) M m)
    (ws' := Function.update (fun _ => []) V (slot ++ w')) (e := []) (fun _ => by simp)
    fun _ _ _ ⟨h, he⟩ => ⟨by rw [h, Function.update_idem, update_blank_nil hVM.symm], he⟩)
    x (moveInputPos p (moveOfCell m.head?)).val
  -- write the flag
  have h₇ := TransformsWords.freezeInput (hC.words (ws' := stepTapes V C w' c') (e := [])
    (fun _ => rfl) fun _ _ _ h => h) x (moveInputPos p (moveOfCell m.head?)).val
  exact (h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq h₇)))))).congr rfl rfl rfl rfl (by simp)

end Turing.MultiTapeTM
