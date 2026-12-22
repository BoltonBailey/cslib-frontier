/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Digital.TruthTable

/-!
# Boolean expressions over numbered variables, evaluated per lane

`Cslib.Digital.BoolExpr` is the expression language of a model of a circuit: variables (numbered
signals), constants, `xor`, `and` and `not` (disjunction, `Cslib.Digital.BoolExpr.or`, is written
with them). An expression is evaluated on Booleans
(`Cslib.Digital.BoolExpr.eval`) and, bit-parallel, on words of `L` lanes
(`Cslib.Digital.BoolExpr.evalWord`), where a variable's word holds its value in each lane. Lane `ℓ`
of the word evaluation is the Boolean evaluation on lane `ℓ` of the variables
(`Cslib.Digital.BoolExpr.testBit_evalWord`): comparing the words of an expression and of a
netlist signal over all `2 ^ n` assignments of `n` variables (truth tables,
`Cslib.Digital.Netlist.truthTable`) compares two Boolean functions.

## Main definitions

* `Cslib.Digital.BoolExpr`, `Cslib.Digital.BoolExpr.eval`, `Cslib.Digital.BoolExpr.evalWord`.
* `Cslib.Digital.BoolExpr.varsLt`: every variable of an expression is below a bound.

## Main results

* `Cslib.Digital.BoolExpr.testBit_evalWord`.
* `Cslib.Digital.BoolExpr.eval_congr_of_varsLt`: an expression with every variable below `n`
  reads only the variables below `n`.
* `Cslib.Digital.Netlist.getD_signals_eq_eval_of_truthTable_eq`: a signal whose truth table is an
  expression's word has the expression's value under every assignment of the variables.
-/

@[expose] public section

namespace Cslib.Digital

/-- **Boolean expressions** over variables numbered by `ℕ`. -/
inductive BoolExpr where
  /-- The variable `k`. -/
  | var (k : ℕ)
  /-- A constant. -/
  | const (b : Bool)
  /-- Exclusive or. -/
  | xor (a b : BoolExpr)
  /-- Conjunction. -/
  | and (a b : BoolExpr)
  /-- Negation. -/
  | not (a : BoolExpr)
  deriving DecidableEq, Repr

namespace BoolExpr

/-- The value of an expression for the values `v` of the variables. -/
def eval (v : ℕ → Bool) : BoolExpr → Bool
  | var k => v k
  | const b => b
  | xor a b => (a.eval v) ^^ (b.eval v)
  | and a b => a.eval v && b.eval v
  | not a => !(a.eval v)

/-- The word of an expression in `L` lanes, from the words `w` of the variables. -/
def evalWord (L : ℕ) (w : ℕ → ℕ) : BoolExpr → ℕ
  | var k => w k
  | const b => if b then 2 ^ L - 1 else 0
  | xor a b => a.evalWord L w ^^^ b.evalWord L w
  | and a b => a.evalWord L w &&& b.evalWord L w
  | not a => (2 ^ L - 1) ^^^ a.evalWord L w

/-- Disjunction, written with negation and conjunction: `!(!a & !b)`. -/
def or (a b : BoolExpr) : BoolExpr := .not (.and (.not a) (.not b))

/-- The value of a disjunction. -/
@[simp] theorem eval_or (v : ℕ → Bool) (a b : BoolExpr) :
    (or a b).eval v = (a.eval v || b.eval v) := by
  simp only [or, eval]
  cases a.eval v <;> cases b.eval v <;> rfl

/-- **Lane `ℓ` of the word is the value on lane `ℓ` of the variables**, for `ℓ < L`. -/
theorem testBit_evalWord {L ℓ : ℕ} (hℓ : ℓ < L) (w : ℕ → ℕ) (e : BoolExpr) :
    (e.evalWord L w).testBit ℓ = e.eval (fun k => (w k).testBit ℓ) := by
  have hm : (2 ^ L - 1).testBit ℓ = true := by simp [Nat.testBit_two_pow_sub_one, hℓ]
  induction e with
  | var k => rfl
  | const b => cases b <;> simp [evalWord, eval, hm]
  | xor a b iha ihb => simp [evalWord, eval, Nat.testBit_xor, iha, ihb]
  | and a b iha ihb => simp [evalWord, eval, Nat.testBit_and, iha, ihb]
  | not a iha => simp [evalWord, eval, Nat.testBit_xor, hm, iha]

/-- Every variable of the expression is below `n`. -/
def varsLt (n : ℕ) : BoolExpr → Bool
  | var k => decide (k < n)
  | const _ => true
  | xor a b => a.varsLt n && b.varsLt n
  | and a b => a.varsLt n && b.varsLt n
  | not a => a.varsLt n

/-- **An expression with every variable below `n` reads only the variables below `n`**: two
valuations that agree below `n` give it the same value. -/
theorem eval_congr_of_varsLt {n : ℕ} {e : BoolExpr} (he : e.varsLt n = true) {v v' : ℕ → Bool}
    (h : ∀ k < n, v k = v' k) : e.eval v = e.eval v' := by
  induction e with
  | var k => exact h k (by simpa [varsLt] using he)
  | const b => rfl
  | xor a b iha ihb =>
    simp only [varsLt, Bool.and_eq_true] at he
    simp only [eval, iha he.1, ihb he.2]
  | and a b iha ihb =>
    simp only [varsLt, Bool.and_eq_true] at he
    simp only [eval, iha he.1, ihb he.2]
  | not a iha => simp only [eval, iha (by simpa only [varsLt] using he)]

end BoolExpr

namespace Netlist

/-- **A signal equals a model expression** wherever their truth tables are equal: for a well-formed
netlist, a closed cone, and a signal of it (or a stable signal) whose table over the variables `S`
with the valuation `c` is the word of the expression `e`, the signal's value in the cycle given by
any assignment `a` (bit `p` of `a` being the value of `S[p]`) is `e` evaluated on that cycle's
stable signals. -/
theorem getD_signals_eq_eval_of_truthTable_eq {N : Netlist} (hN : N.WellFormed = true)
    {S : List ℕ} {c : ℕ → Bool} {cone : List ℕ} (hc : N.coneClosed [] cone = true) {j : ℕ}
    (hj : j < N.inputs + N.regs ∨ j ∈ cone) {e : BoolExpr}
    (h : N.truthTable S c cone j = e.evalWord (2 ^ S.length) (stableWord S.length S c)) (a : ℕ) :
    (N.signals (fun i : Fin N.inputs => stableAssign S c a i)
      (fun r : Fin N.regs => stableAssign S c a (N.inputs + r))).getD j false =
        e.eval (stableAssign S c a) := by
  have ha : a % 2 ^ S.length < 2 ^ S.length := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [← stableAssign_mod_two_pow S c a, ← testBit_truthTable hN S c hc hj ha, h,
    BoolExpr.testBit_evalWord ha]
  congr 1
  funext k
  exact testBit_stableWord S c k ha

/-! Client: an `XOR` gate on a cone of two variables. -/

/-- Two inputs (signals `0` and `1`), no flip-flops, and one gate `XOR` (signal `2`). -/
private def xorGate : Netlist := ⟨2, [], [(.xor, [0, 1])]⟩

/-- The `XOR` gate is the expression `x₀ ⊕ x₁` over the variables `S = [0, 1]`: the kernel compares
its truth table on the cone `[2]` with the expression's word, and every assignment `a` of the two
inputs follows. -/
private example (a : ℕ) :
    let σ := stableAssign [0, 1] (fun _ => false) a
    (xorGate.signals (fun i : Fin xorGate.inputs => σ i)
      (fun r : Fin xorGate.regs => σ (xorGate.inputs + r))).getD 2 false =
        (BoolExpr.xor (.var 0) (.var 1)).eval σ :=
  getD_signals_eq_eval_of_truthTable_eq (by decide) (cone := [2]) (by decide) (.inr (by decide))
    (by decide +kernel) a

end Netlist

end Cslib.Digital
