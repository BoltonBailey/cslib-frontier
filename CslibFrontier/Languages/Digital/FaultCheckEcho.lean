/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.FaultCheck

/-!
# A fault check whose caller answers requests (closed loop)

The fault check of `Cslib.Digital.Netlist.obsStep` runs every lane on input words `U t`
fixed in advance. Here one input of the netlist, `e.1`, is the caller's **answer** to one signal,
`e.2` (a request): in each lane, the input in cycle `t + 1` is the signal in cycle `t` and not the
input in cycle `t` (`Cslib.Digital.Netlist.Answers`), a one-cycle acknowledgement one cycle after
the request, with no acknowledgement in two consecutive cycles. The words `U t` still come from
outside (from a simulation of the closed loop), and the check verifies that they answer: a lane
that has not raised the alert and whose next input word does not answer its request fails
(`Cslib.Digital.Netlist.obsStepE`). In the last cycle, the lanes that have not raised the alert
must answer the constant inputs of the fixed point (`Cslib.Digital.Netlist.finalOKE`).

So the lanes are the runs of the closed loop up to their first alert, and after it they need not
be.

## Main definitions

* `Cslib.Digital.Netlist.Answers`, `Cslib.Digital.Netlist.echoWord`.
* `Cslib.Digital.Netlist.obsStepE`, `Cslib.Digital.Netlist.runAccE`,
  `Cslib.Digital.Netlist.finalOKE`, `Cslib.Digital.Netlist.AccInvE`.

## Main results

* `Cslib.Digital.Netlist.passes_of_lastE`: every lane passes, answers in every cycle up to which
  it has not raised the alert, and the reference never raises it.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

/-- The lanes in which input `e.1` of the next cycle (words `U'`) is not the answer to signal
`e.2` of this cycle (words `rd`, inputs `U`): `U'[e.1] ≠ rd e.2 ∧ ¬ U[e.1]`. -/
def echoWord (M : ℕ) (rd : ℕ → ℕ) (e : ℕ × ℕ) (U U' : List ℕ) : ℕ :=
  U'.getD e.1 0 ^^^ (rd e.2 &&& (M ^^^ U.getD e.1 0))

/-- **Lane `ℓ` answers in cycle `t`**: its input `e.1` in cycle `t + 1` is signal `e.2` of its run
`tr` in cycle `t` and not its input `e.1` in cycle `t`. -/
def Answers (e : ℕ × ℕ) (U : ℕ → List ℕ) (tr : ℕ → List Bool) (ℓ t : ℕ) : Prop :=
  ((U (t + 1)).getD e.1 0).testBit ℓ = ((tr t).getD e.2 false && !((U t).getD e.1 0).testBit ℓ)

variable (N : Netlist)

/-- **One cycle of a closed-loop fault check**: `Cslib.Digital.Netlist.obsStep`, and a lane that
has not raised the alert fails when the next cycle's inputs `U'` do not answer. -/
noncomputable def obsStepE (d L : ℕ) (W : Watch) (e : ℕ × ℕ) (U U' mi mg : List ℕ) (a : Acc) :
    Acc :=
  let T := N.cycleT d L U a.X mi mg
  let rd := rdT N.signalCount T
  let M := 2 ^ L - 1
  let rel := relWord M rd W.rel
  let A' := a.A ||| anyWord rd W.alert
  ⟨N.nextT T, A',
    a.D ||| devWord M rd W.bnd,
    a.Z ||| (rel &&& (M ^^^ A') &&& (a.D ||| devWord M rd W.bout ||| (M ^^^ bcast M rel))) |||
      ((M ^^^ A') &&& echoWord M rd e U U')⟩

/-- **`k` cycles of a closed-loop fault check** from cycle `t`. -/
noncomputable def runAccE (d L : ℕ) (W : Watch) (e : ℕ × ℕ) (U MI MG : ℕ → List ℕ) :
    ℕ → ℕ → Acc → Acc
  | _, 0, a => a
  | t, k + 1, a =>
    runAccE d L W e U MI MG (t + 1) k (obsStepE N d L W e (U t) (U (t + 1)) (MI t) (MG t) a)

/-- **The last cycle of a closed-loop fault check**: `Cslib.Digital.Netlist.finalOK`, and every
lane that has not raised the alert answers the constant inputs `U`. -/
noncomputable def finalOKE (d L : ℕ) (W : Watch) (e : ℕ × ℕ) (U mi mg : List ℕ) (a : Acc) :
    Bool :=
  N.finalOK d L W U mi mg a &&
    (let rd := rdT N.signalCount (N.cycleT d L U a.X mi mg)
     let M := 2 ^ L - 1
     ((M ^^^ (a.A ||| anyWord rd W.alert)) &&& echoWord M rd e U U) &&& M == 0)

/-- **The invariant of a closed-loop fault check** at the start of cycle `t`: that of the fault
check, and every lane not marked failed has answered in every earlier cycle up to which it had
not raised the alert. -/
def AccInvE (L : ℕ) (W : Watch) (e : ℕ × ℕ) (U MI MG : ℕ → List ℕ) (X₀ : List ℕ) (t : ℕ)
    (a : Acc) : Prop :=
  N.AccInv L W U MI MG X₀ t a ∧ ∀ ℓ < L, a.Z.testBit ℓ = false →
    ∀ t' < t, (∀ t'' ≤ t', alertB W (N.laneTrace U MI MG X₀ ℓ t'') = false) →
      Answers e U (N.laneTrace U MI MG X₀ ℓ) ℓ t'

section Sound

variable {N} {d L : ℕ} {W : Watch} {e : ℕ × ℕ} {U MI MG : ℕ → List ℕ} {X₀ : List ℕ}

/-- More failed lanes keep the invariant. -/
private theorem accInv_orZ {t : ℕ} {a : Acc} (h : N.AccInv L W U MI MG X₀ t a) (z : ℕ) :
    N.AccInv L W U MI MG X₀ t { a with Z := a.Z ||| z } := by
  obtain ⟨hlen, hinv⟩ := h
  refine ⟨hlen, fun ℓ hℓ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hinv ℓ hℓ
  refine ⟨h1, h2, fun hz => h3 ?_⟩
  simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hz
  exact hz.1

/-- The initial words: no lane has raised the alert, deviated or failed. -/
theorem accInvE_zero (hX₀ : X₀.length = N.regs) :
    N.AccInvE L W e U MI MG X₀ 0 ⟨X₀, 0, 0, 0⟩ :=
  ⟨accInv_zero hX₀, fun _ _ _ t' ht' => absurd ht' (by omega)⟩

/-- **One cycle keeps the invariant**, while the reference has not raised the alert. -/
theorem accInvE_obsStepE (hd : N.signalCount ≤ 2 ^ d) {t : ℕ} (hU : (U t).length = N.inputs)
    {a : Acc} (h : N.AccInvE L W e U MI MG X₀ t a) (h₀ : a.A.testBit 0 = false) :
    N.AccInvE L W e U MI MG X₀ (t + 1)
      (N.obsStepE d L W e (U t) (U (t + 1)) (MI t) (MG t) a) := by
  obtain ⟨hI, hE⟩ := h
  have hI' := accInv_obsStep hd hU hI h₀
  refine ⟨accInv_orZ hI' _, fun ℓ hℓ hz t' ht' hna => ?_⟩
  simp only [obsStepE, Nat.testBit_or, Bool.or_eq_false_iff] at hz
  obtain ⟨⟨hza, -⟩, hze⟩ := hz
  rcases Nat.lt_or_ge t' t with h1 | h1
  · exact hE ℓ hℓ hza t' h1 hna
  obtain rfl : t' = t := by omega
  obtain ⟨hlen, hinv⟩ := hI
  have hAℓ : a.A.testBit ℓ = false := by
    cases hA : a.A.testBit ℓ
    · rfl
    · obtain ⟨t'', ht'', hal⟩ := (hinv ℓ hℓ).1 hA
      rw [hna t'' (by omega)] at hal
      exact absurd hal (by simp)
  obtain ⟨-, hst, -⟩ := (hinv ℓ hℓ).2.1 hAℓ
  have hs := testBit_rd_of_state hℓ hd hU hlen hst
  have hA' : (a.A ||| anyWord (rdT N.signalCount (N.cycleT d L (U t') a.X (MI t') (MG t')))
      W.alert).testBit ℓ = false := by
    rw [Nat.testBit_or, hAℓ, Bool.false_or, alertB_eq _ _ hs]
    exact hna t' le_rfl
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hℓ, hA',
    Bool.true_xor, Bool.not_false, Bool.true_and, echoWord, hs] at hze
  unfold Answers
  revert hze
  cases ((U (t' + 1)).getD e.1 0).testBit ℓ <;>
    cases (N.laneTrace U MI MG X₀ ℓ t').getD e.2 false <;>
    cases ((U t').getD e.1 0).testBit ℓ <;> simp

/-- The alert words only grow. -/
private theorem testBit_A_obsStepE (a : Acc) (U' U'' mi mg : List ℕ) {ℓ : ℕ}
    (h : (N.obsStepE d L W e U' U'' mi mg a).A.testBit ℓ = false) : a.A.testBit ℓ = false := by
  simp only [obsStepE, Nat.testBit_or, Bool.or_eq_false_iff] at h
  exact h.1

/-- **A run of cycles keeps the invariant**, if the reference has not raised the alert by its
end. -/
theorem accInvE_runAccE (hd : N.signalCount ≤ 2 ^ d) (hU : ∀ t, (U t).length = N.inputs) :
    ∀ (k t : ℕ) (a : Acc), N.AccInvE L W e U MI MG X₀ t a →
      (N.runAccE d L W e U MI MG t k a).A.testBit 0 = false →
      N.AccInvE L W e U MI MG X₀ (t + k) (N.runAccE d L W e U MI MG t k a) := by
  intro k
  induction k with
  | zero => intro t a h _; exact h
  | succ k ih =>
    intro t a h h0
    have h1 := ih (t + 1) _ (accInvE_obsStepE hd (hU t) h ?_) h0
    · rw [show t + (k + 1) = t + 1 + k by omega]; exact h1
    have : ∀ (k t : ℕ) (a : Acc), (N.runAccE d L W e U MI MG t k a).A.testBit 0 = false →
        a.A.testBit 0 = false := by
      intro k
      induction k with
      | zero => intro t a h; exact h
      | succ k ih' => intro t a h; exact testBit_A_obsStepE a _ _ _ _ (ih' (t + 1) _ h)
    exact this (k + 1) t a h0

/-- **A segment and a checkpoint keep the invariant.** -/
theorem accInvE_segment (hd : N.signalCount ≤ 2 ^ d) (hU : ∀ t, (U t).length = N.inputs)
    {t k : ℕ} {a c : Acc} (h : N.AccInvE L W e U MI MG X₀ t a)
    (hc : accept L (N.runAccE d L W e U MI MG t k a) c = true) :
    N.AccInvE L W e U MI MG X₀ (t + k) c := by
  have h0 : (N.runAccE d L W e U MI MG t k a).A.testBit 0 = false := by
    simp only [accept, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact hc.1.1.1.2
  obtain ⟨hI, hE⟩ := accInvE_runAccE hd hU k t a h h0
  have hZ : (N.runAccE d L W e U MI MG t k a).Z &&& (2 ^ L - 1) = 0 := by
    simp only [accept, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1.1.1.1.1.2
  refine ⟨(accInv_accept hI hc).1, fun ℓ hℓ _ => hE ℓ hℓ ?_⟩
  have := congrArg (Nat.testBit · ℓ) hZ
  simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hℓ] using this

/-- **The soundness of a closed-loop fault check**, from the invariant at cycle `t` and the last
run of `k` cycles with the check of cycle `t + k`: every lane passes and answers in every cycle up
to which it has not raised the alert, and the reference never raises the alert. -/
theorem passes_of_lastE (hd : N.signalCount ≤ 2 ^ d) (hU : ∀ t, (U t).length = N.inputs)
    (hL : 0 < L) {t k : ℕ} {a : Acc} (h : N.AccInvE L W e U MI MG X₀ t a)
    (hf : N.finalOKE d L W e (U (t + k)) (MI (t + k)) (MG (t + k))
      (N.runAccE d L W e U MI MG t k a) = true)
    (hconst : ∀ t', t + k ≤ t' → U t' = U (t + k) ∧ MI t' = MI (t + k) ∧ MG t' = MG (t + k)) :
    (∀ ℓ < L, Passes W (N.laneTrace U MI MG X₀ ℓ) (N.laneTrace U MI MG X₀ 0) ∧
      ∀ t', (∀ t'' ≤ t', alertB W (N.laneTrace U MI MG X₀ ℓ t'') = false) →
        Answers e U (N.laneTrace U MI MG X₀ ℓ) ℓ t') ∧
    ∀ t', alertB W (N.laneTrace U MI MG X₀ 0 t') = false := by
  set T := t + k with hT
  set b := N.runAccE d L W e U MI MG t k a with hb
  have hf' : N.finalOK d L W (U T) (MI T) (MG T) b = true := by
    simp only [finalOKE, Bool.and_eq_true] at hf
    exact hf.1
  have hecho : ((2 ^ L - 1 ^^^ (b.A ||| anyWord (rdT N.signalCount
      (N.cycleT d L (U T) b.X (MI T) (MG T))) W.alert)) &&& echoWord (2 ^ L - 1)
        (rdT N.signalCount (N.cycleT d L (U T) b.X (MI T) (MG T))) e (U T) (U T)) &&&
          (2 ^ L - 1) = 0 := by
    simp only [finalOKE, Bool.and_eq_true, beq_iff_eq] at hf
    exact hf.2
  have h0 := testBit_A_of_finalOK hf'
  obtain ⟨hI, hE⟩ := accInvE_runAccE hd hU k t a h h0
  rw [← hb, ← hT] at hI hE
  have hpass := passes_of_finalOK hd (hU T) hI hf' hconst
  have hlane := lane_fixed_of_finalOK hd (hU T) hI hf' hconst
  set rd := rdT N.signalCount (N.cycleT d L (U T) b.X (MI T) (MG T)) with hrd
  set tr := N.laneTrace U MI MG X₀ with htr
  have hZ : b.Z &&& (2 ^ L - 1) = 0 := by
    simp only [finalOK, Bool.and_eq_true, beq_iff_eq] at hf'
    exact hf'.1.1.1
  have hzℓ : ∀ ℓ < L, b.Z.testBit ℓ = false := fun ℓ hℓ => by
    have := congrArg (Nat.testBit · ℓ) hZ
    simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hℓ] using this
  -- a lane not alerted up to a cycle `t' ≥ T` has not raised the alert by the last cycle
  have hA'of : ∀ ℓ < L, ∀ t', T ≤ t' → (∀ t'' ≤ t', alertB W (tr ℓ t'') = false) →
      (b.A ||| anyWord rd W.alert).testBit ℓ = false := by
    intro ℓ hℓ t' ht' hna
    obtain ⟨hlen, hinv⟩ := hI
    have hAℓ : b.A.testBit ℓ = false := by
      cases hA : b.A.testBit ℓ
      · rfl
      · obtain ⟨t'', ht'', hal⟩ := (hinv ℓ hℓ).1 hA
        rw [hna t'' (by omega)] at hal
        exact absurd hal (by simp)
    obtain ⟨-, hst, -⟩ := (hinv ℓ hℓ).2.1 hAℓ
    rw [Nat.testBit_or, hAℓ, Bool.false_or,
      alertB_eq _ _ (testBit_rd_of_state hℓ hd (hU T) hlen hst)]
    exact hna T ht'
  have hA0 : (b.A ||| anyWord rd W.alert).testBit 0 = false := by
    simp only [finalOK, Bool.and_eq_true, Bool.not_eq_true'] at hf'
    exact hf'.1.2
  refine ⟨fun ℓ hℓ => ⟨hpass ℓ hℓ, fun t' hna => ?_⟩, fun t' => ?_⟩
  · rcases Nat.lt_or_ge t' T with h1 | h1
    · exact hE ℓ hℓ (hzℓ ℓ hℓ) t' h1 hna
    have hA' := hA'of ℓ hℓ t' h1 hna
    obtain ⟨hs, hc⟩ := hlane ℓ hℓ hA'
    have hbit := congrArg (Nat.testBit · ℓ) hecho
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hℓ,
      hA', Bool.true_xor, Bool.not_false, Bool.true_and, echoWord, hs, Nat.zero_testBit] at hbit
    unfold Answers
    rw [(hconst (t' + 1) (by omega)).1, (hconst t' h1).1, hc t' h1]
    revert hbit
    cases ((U T).getD e.1 0).testBit ℓ <;> cases (tr ℓ T).getD e.2 false <;> simp
  · obtain ⟨hs₀, hc₀⟩ := hlane 0 hL hA0
    rcases Nat.lt_or_ge t' T with h1 | h1
    · obtain ⟨-, hinv⟩ := hI
      have hA0' : b.A.testBit 0 = false := by
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hA0
        exact hA0.1
      exact ((hinv 0 hL).2.1 hA0').1 t' h1
    · rw [hc₀ t' h1, ← alertB_eq rd _ hs₀]
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hA0
      exact hA0.2

end Sound

/-! ### A client -/

/-- One input, stored by two flip-flops; signal `3` is the `XOR` of their outputs. -/
private def dup : Netlist := ⟨1, [0, 0], [(.xor, [1, 2])]⟩

/-- Signal `3` is low in a lane with equal copies: the next input `1` does not answer it, the
next input `0` does. -/
private example :
    (dup.obsStepE 2 1 ⟨[], [], [], []⟩ (0, 3) [0] [1] [] [] ⟨[0, 0], 0, 0, 0⟩).Z = 1 ∧
      (dup.obsStepE 2 1 ⟨[], [], [], []⟩ (0, 3) [0] [0] [] [] ⟨[0, 0], 0, 0, 0⟩).Z = 0 := by
  decide +kernel

end Cslib.Digital.Netlist
