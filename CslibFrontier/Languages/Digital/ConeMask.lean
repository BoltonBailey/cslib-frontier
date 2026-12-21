/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
import CslibFrontier.Foundations.Data.List.GetD

/-!
# Signals whose combinational cone lies in a set of stable signals

For a set `C` of stable signals (inputs and flip-flop outputs) of a netlist, given as a bit mask,
`Cslib.Digital.Netlist.coneMask N C` is the bit mask of the signals whose combinational fan-in
(through gates, back to stable signals) lies in `C`: a stable signal is in it when it is in `C`, a
gate when all its operands are. One pass over the gates in order computes it, with one bit per
signal, so `decide +kernel` evaluates it on netlists of tens of thousands of gates. The closed
sets of `Cslib.Digital.Netlist.isClosed` are lists of signals, and a support certificate
(`Cslib.Digital.Netlist.supportCheck`) needs one bit per pair of signals. The pass can be cut
into pieces (`Cslib.Digital.Netlist.maskConeEval_append`), to check a long netlist in several
kernel reductions.

`Cslib.Digital.Netlist.reachMask N K` is the dual pass: the signals whose fan-in meets `K`.

**Soundness** (`Cslib.Digital.Netlist.getD_signals_eq_of_coneMask`): in one cycle, a signal of
`coneMask N C` has the same value for any two inputs and states that agree on `C`, so anything
that reads it in that cycle sees a function of the values of `C`; the next value of a flip-flop
whose input `D` is in `coneMask N C` is one too (`Cslib.Digital.Netlist.step` reads that signal).
Dually (`Cslib.Digital.Netlist.getD_signals_eq_of_reachMask`), a signal outside `reachMask N K`
has the same value for any two inputs and states that agree outside `K`: it does not depend on
the signals of `K`. Neither needs the netlist to be well formed: an operand that is not yet
evaluated reads `false` in both cycles. On a netlist that is not well formed the two masks need
not be complements, since the reach pass does not follow such forward reads.

## Main definitions

* `Cslib.Digital.Netlist.maskConeEval`, `Cslib.Digital.Netlist.maskReachEval`.
* `Cslib.Digital.Netlist.coneMask`, `Cslib.Digital.Netlist.reachMask`.

## Main results

* `Cslib.Digital.Netlist.getD_signals_eq_of_coneMask`,
  `Cslib.Digital.Netlist.getD_signals_eq_of_reachMask`.
* `Cslib.Digital.Netlist.maskConeEval_append`, `Cslib.Digital.Netlist.maskReachEval_append`.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

open Cslib.Circuits (evalCode)

/-- **The cone pass** over the gates `gs`, the first being signal `n`: a gate is added to the
mask `E` when all its operands are in it. Defined with the recursor of lists, for kernel
reduction; the tests on `n` and on the operands force them, so that the kernel evaluates as it
goes (as `Cslib.Digital.Netlist.evalLanes` with one lane). -/
def maskConeEval (gs : List (Op × List ℕ)) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ E => E)
    (fun g _ ih n E =>
      cond (Nat.blt n 0) E
        (cond (g.2.all fun a => E.testBit a) (ih (n + 1) (E ||| 2 ^ n)) (ih (n + 1) E))) gs

/-- **The reach pass**: a gate is added when one of its operands is in the mask. -/
def maskReachEval (gs : List (Op × List ℕ)) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ E => E)
    (fun g _ ih n E =>
      cond (Nat.blt n 0) E
        (cond (g.2.any fun a => E.testBit a) (ih (n + 1) (E ||| 2 ^ n)) (ih (n + 1) E))) gs

theorem maskConeEval_cons (g : Op × List ℕ) (gs : List (Op × List ℕ)) (n E : ℕ) :
    maskConeEval (g :: gs) n E =
      maskConeEval gs (n + 1) (cond (g.2.all fun a => E.testBit a) (E ||| 2 ^ n) E) := by
  change cond (Nat.blt n 0) E _ = _
  rw [show Nat.blt n 0 = false from rfl, Bool.cond_false]
  cases g.2.all fun a => E.testBit a <;> rfl

theorem maskReachEval_cons (g : Op × List ℕ) (gs : List (Op × List ℕ)) (n E : ℕ) :
    maskReachEval (g :: gs) n E =
      maskReachEval gs (n + 1) (cond (g.2.any fun a => E.testBit a) (E ||| 2 ^ n) E) := by
  change cond (Nat.blt n 0) E _ = _
  rw [show Nat.blt n 0 = false from rfl, Bool.cond_false]
  cases g.2.any fun a => E.testBit a <;> rfl

/-- The cone pass in pieces (for checkpoints). -/
theorem maskConeEval_append : ∀ (a b : List (Op × List ℕ)) (n E : ℕ),
    maskConeEval (a ++ b) n E = maskConeEval b (n + a.length) (maskConeEval a n E)
  | [], _, _, _ => rfl
  | g :: a, b, n, E => by
    rw [List.cons_append, maskConeEval_cons, maskConeEval_cons, maskConeEval_append a b,
      List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

/-- The reach pass in pieces (for checkpoints). -/
theorem maskReachEval_append : ∀ (a b : List (Op × List ℕ)) (n E : ℕ),
    maskReachEval (a ++ b) n E = maskReachEval b (n + a.length) (maskReachEval a n E)
  | [], _, _, _ => rfl
  | g :: a, b, n, E => by
    rw [List.cons_append, maskReachEval_cons, maskReachEval_cons, maskReachEval_append a b,
      List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

variable (N : Netlist)

/-- **The signals whose combinational cone lies in the stable signals `C`** (a bit mask). -/
def coneMask (C : ℕ) : ℕ := maskConeEval N.gates (N.inputs + N.regs) (C % 2 ^ (N.inputs + N.regs))

/-- **The signals whose combinational cone meets the stable signals `K`** (a bit mask). -/
def reachMask (K : ℕ) : ℕ := maskReachEval N.gates (N.inputs + N.regs) (K % 2 ^ (N.inputs + N.regs))

/-- A pass step adds bit `n` exactly when its test `b` holds. -/
private theorem testBit_cond_or (b : Bool) (m n i : ℕ) :
    (cond b (m ||| 2 ^ n) m).testBit i = (m.testBit i || (b && decide (i = n))) := by
  cases b <;> simp [Nat.testBit_or, Nat.testBit_two_pow, eq_comm]

/-- The gate value at signal `E.length` is the same for two value lists of the same length that
agree on its operands. -/
private theorem interpretation_congr {op : Op} {args : List ℕ} {E E' : List Bool}
    (hE : ∀ w ∈ args, E.getD w false = E'.getD w false) :
    interpretation op (fun a => args[a.val]?.elim false (E.getD · false)) =
      interpretation op (fun a => args[a.val]?.elim false (E'.getD · false)) := by
  congr 1
  funext a
  rcases ha : args[a.val]? with _ | w
  · rfl
  · exact hE w (List.mem_of_getElem? ha)

/-- The cone pass keeps agreement: if two value lists agree on the mask and the mask has no bit
at or beyond the list length, they still agree on the mask after the gates. -/
private theorem getD_evalCode_coneEval :
    ∀ (gs : List (Op × List ℕ)) (E E' : List Bool) (m : ℕ), E.length = E'.length →
      (∀ j, E.length ≤ j → m.testBit j = false) →
      (∀ j, m.testBit j = true → E.getD j false = E'.getD j false) →
      ∀ j, (maskConeEval gs E.length m).testBit j = true →
        (evalCode interpretation false E gs).getD j false =
          (evalCode interpretation false E' gs).getD j false
  | [], _, _, _, _, _, hE, j, hj => hE j hj
  | (op, args) :: gs, E, E', m, hlen, hlt, hE, j, hj => by
    rw [maskConeEval_cons] at hj
    refine getD_evalCode_coneEval gs (E ++ [_]) (E' ++ [_])
      (cond (args.all fun a => m.testBit a) (m ||| 2 ^ E.length) m) (by simp [hlen])
      (fun i hi => ?_) (fun i hi => ?_) j
      (by simpa only [List.length_append, List.length_singleton] using hj)
    · simp only [List.length_append, List.length_singleton] at hi
      rw [testBit_cond_or, hlt i (by omega)]
      simp only [Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    · rw [testBit_cond_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hi
      rw [List.getD_append_singleton, List.getD_append_singleton, ← hlen]
      split_ifs with h1 h2
      · exact hE i (hi.resolve_right fun h => by omega)
      · subst h2
        have hall := (hi.resolve_left (by rw [hlt _ le_rfl]; simp)).1
        exact interpretation_congr fun w hw => hE w (List.all_eq_true.1 hall w hw)
      · rfl

/-- The reach pass keeps agreement off the mask: if two value lists of the same length agree
outside the mask, they still agree outside the mask after the gates. An operand beyond the
signals evaluated so far reads `false` in both. -/
private theorem getD_evalCode_reachEval :
    ∀ (gs : List (Op × List ℕ)) (E E' : List Bool) (m : ℕ), E.length = E'.length →
      (∀ j, m.testBit j = false → E.getD j false = E'.getD j false) →
      ∀ j, (maskReachEval gs E.length m).testBit j = false →
        (evalCode interpretation false E gs).getD j false =
          (evalCode interpretation false E' gs).getD j false
  | [], _, _, _, _, hE, j, hj => hE j hj
  | (op, args) :: gs, E, E', m, hlen, hE, j, hj => by
    rw [maskReachEval_cons] at hj
    refine getD_evalCode_reachEval gs (E ++ [_]) (E' ++ [_])
      (cond (args.any fun a => m.testBit a) (m ||| 2 ^ E.length) m) (by simp [hlen])
      (fun i hi => ?_) j (by simpa only [List.length_append, List.length_singleton] using hj)
    rw [testBit_cond_or, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      at hi
    rw [List.getD_append_singleton, List.getD_append_singleton, ← hlen]
    split_ifs with h1 h2
    · exact hE i hi.1
    · have hany := hi.2.resolve_right (not_not.2 h2)
      exact interpretation_congr fun w hw =>
        hE w (by simpa using List.any_eq_false.1 hany w hw)
    · rfl

variable {N}

/-- **Soundness of the cone mask**: a signal of `coneMask N C` has the same value in two cycles
whose inputs and states agree on `C`. -/
theorem getD_signals_eq_of_coneMask {C j : ℕ} (hj : (N.coneMask C).testBit j = true)
    {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ i : Fin N.inputs, C.testBit i = true → u i = u' i)
    (hx : ∀ i : Fin N.regs, C.testBit (N.inputs + i) = true → x i = x' i) :
    (N.signals u x).getD j false = (N.signals u' x').getD j false := by
  refine getD_evalCode_coneEval N.gates _ _ _ (by simp) (fun i hi => ?_) (fun i hi => ?_) j
    (by simpa [coneMask] using hj)
  · rw [Nat.testBit_mod_two_pow]
    simp only [List.length_append, List.length_ofFn] at hi
    simp [show ¬ i < N.inputs + N.regs by omega]
  · rw [Nat.testBit_mod_two_pow] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simp only [List.getD_ofFn_append]
    split_ifs with h1 h2
    · exact hu ⟨i, h1⟩ hi.2
    · exact hx ⟨i - N.inputs, h2⟩ (by rw [Nat.add_sub_cancel' (not_lt.1 h1)]; exact hi.2)
    · omega

/-- **Soundness of the reach mask**: a signal outside `reachMask N K` has the same value in two
cycles whose inputs and states agree outside `K`. No well-formedness is needed. -/
theorem getD_signals_eq_of_reachMask {K j : ℕ} (hj : (N.reachMask K).testBit j = false)
    {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ i : Fin N.inputs, K.testBit i = false → u i = u' i)
    (hx : ∀ i : Fin N.regs, K.testBit (N.inputs + i) = false → x i = x' i) :
    (N.signals u x).getD j false = (N.signals u' x').getD j false := by
  refine getD_evalCode_reachEval N.gates _ _ _ (by simp) (fun i hi => ?_) j
    (by simpa [reachMask] using hj)
  rw [Nat.testBit_mod_two_pow] at hi
  simp only [List.getD_ofFn_append]
  split_ifs with h1 h2
  · exact hu ⟨i, h1⟩ (by simpa [show i < N.inputs + N.regs by omega] using hi)
  · refine hx ⟨i - N.inputs, h2⟩ ?_
    rw [Nat.add_sub_cancel' (not_lt.1 h1)]
    simpa [show i < N.inputs + N.regs by omega] using hi
  · rfl

/-! ### A client -/

/-- Two inputs, one flip-flop, `s₃ = s₀ ∧ s₁` and `s₄ = s₃ ⊕ s₂`; the flip-flop stores `s₄`. -/
private def demo : Netlist := ⟨2, [4], [(.and, [0, 1]), (.xor, [3, 2])]⟩

/-- The cone of the two inputs: they and the `AND` gate. -/
private example : demo.coneMask 0b011 = 0b01011 := by decide +kernel

/-- What the flip-flop output reaches: itself and the `XOR` gate. -/
private example : demo.reachMask 0b100 = 0b10100 := by decide +kernel

/-- The `AND` gate does not depend on the state. -/
private example (u : BitString 2) (x x' : BitString 1) :
    (demo.signals u x).getD 3 false = (demo.signals u x').getD 3 false :=
  getD_signals_eq_of_coneMask (C := 0b011) (by decide +kernel) (fun _ _ => rfl)
    (fun i h => by
      obtain ⟨k, hk⟩ := i
      obtain rfl : k = 0 := by change k < 1 at hk; omega
      exact absurd h (by change ¬ Nat.testBit 3 (2 + 0) = true; decide))

/-- Nor, by the reach mask, does it: it is outside what the flip-flop output reaches. -/
private example (u : BitString 2) (x x' : BitString 1) :
    (demo.signals u x).getD 3 false = (demo.signals u x').getD 3 false :=
  getD_signals_eq_of_reachMask (K := 0b100) (by decide +kernel) (fun _ _ => rfl)
    (fun i h => by
      obtain ⟨k, hk⟩ := i
      obtain rfl : k = 0 := by change k < 1 at hk; omega
      exact absurd h (by change ¬ Nat.testBit 4 (2 + 0) = false; decide))

end Cslib.Digital.Netlist
