/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.PredecessorTour
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTriple
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsModules

/-!
# The restoring visit of a tour

A *visit* runs a tour (`Turing.CounterProgram.WithCalls.Tour`) forward from the state held in the
global registers to the first state at which a stop test holds, acts there, and runs the tour
back to the state it started from. It keeps nothing of the states in its local registers: before
each step it pushes the index of the state (`Turing.CounterProgram.WithCalls.Tour.idx`) onto a
stack held in one global register, and the way back takes the predecessor with the popped index,
which is the state before the step when the tour is sound. So the visit restores what the
global registers represent (`R` of `Turing.CounterProgram.WithCalls.Tour.VisitHyp`): the state
and the stack it started from, with the abstract data that the action leaves, even where the
forward step forgets information. Registers that `R` does not describe may change.

The stack is a number in base `b`: a visit pushes the digit `0` as its marker and the index plus
one at each step, and pops back to its marker, so visits that run inside the steps of a visit
share the register.

The visit is meant for catalytic tests at the end of a run: the vertex test with phases
(`Cslib.Catalytic.vertexEqLeafBody`) compares the endpoints of two descents of the
derandomization of logarithmic space (cslib-frontier issue #9624) by running a phase at each of
them, and must leave the descent where it was.

## Main definitions

* `Turing.CounterProgram.WithCalls.Tour.visitBody`: the visit, as a statement.
* `Turing.CounterProgram.WithCalls.Tour.VisitHyp`: its hypotheses on the procedures it calls.

## Main results

* `Turing.CounterProgram.WithCalls.Tour.visit_triple`: the visit acts at the first state of the
  run that the stop test accepts and restores the state, or restores the state and returns `0` if
  the run accepts none.
-/

@[expose] public section

namespace Turing.CounterProgram.WithCalls

attribute [-simp] List.getD_eq_getElem?_getD

namespace Tour

variable {σ κ Θ : Type*}

/-! ### The visit as a statement -/

section Body

variable (E St A vis b : ℕ)

/-- Push the value of `e` onto the stack in global register `vis`, through register `7`. -/
def visPush (e : Expr) : Stmt :=
  .seq (.load 7 vis) (.seq (.store vis (.add (.mul (.reg 7) (.const b)) e)) (.assign 7 (.const 0)))

/-- Pop the top digit of the stack in global register `vis`. -/
def visPop : Stmt :=
  .seq (.load 7 vis) (.seq (.store vis (.div (.reg 7) (.const b))) (.assign 7 (.const 0)))

/-- Read the top digit of the stack into register `4`. -/
def visTop : Stmt :=
  .seq (.load 7 vis) (.seq (.assign 4 (.mod (.reg 7) (.const b))) (.assign 7 (.const 0)))

/-- One step forward: the index into register `4`, the step into register `5`; after a step, push
the index plus one and test the new state into register `3`. -/
def visForward : Stmt :=
  .seq (.call 4 E [.const 3, .const 0]) <| .seq (.call 5 E [.const 0, .const 0]) <|
    .ite (.const 0) (.reg 5) (.seq (visPush vis b (.add (.reg 4) (.const 1)))
      (.call 3 St [.reg 0])) .skip

/-- One step back: pop the digit in register `4`, take the predecessor with that index, and read
the next digit. -/
def visBack : Stmt :=
  .seq (visPop vis b) <| .seq (.call 5 E [.const 1, .sub (.reg 4) (.const 1)]) (visTop vis b)

/-- The action: if the stop test holds, call `A` on `[a₁, a₂]` and keep its value plus one in
register `6`, else `0`. -/
def visAct : Stmt :=
  .ite (.const 0) (.reg 3)
    (.seq (.call 6 A [.reg 1, .reg 2]) (.assign 6 (.add (.reg 6) (.const 1))))
    (.assign 6 (.const 0))

/-- The way back: step back until the marker, pop it, and return register `6`. -/
def visReturn : Stmt :=
  .seq (visTop vis b) <| .seq (.loop (.const 0) (.reg 4) (visBack E vis b)) <|
    .seq (visPop vis b) (.assign 0 (.reg 6))

/-- **The visit**, on the arguments `[m, a₁, a₂]`: push the marker `0`; step forward while the stop
test `St` on `[m]` fails and the tour steps; if the test holds, call the action `A` on `[a₁, a₂]`
and keep its value plus one, else `0`; then step back until the marker and pop it. -/
def visitBody : Stmt :=
  .seq (.assign 7 (.const 0)) <| .seq (visPush vis b (.const 0)) <|
  .seq (.assign 5 (.const 1)) <| .seq (.call 3 St [.reg 0]) <|
  .seq (.loop (.reg 3) (.reg 5) (visForward E St vis b)) <|
  .seq (visAct A) (visReturn E vis b)

end Body

/-- **The hypotheses of the visit.** The global registers `g` hold the state `z`, with the stack
`s` in register `vis` and the data `θ` of the action, as `R s θ g z`; any stack may be written.
At legal states and stacks below `V`, the stop test `St` on `[m]` returns `stop z`; at a legal
state that it rejects, the edge procedure `E` makes the step (kind `0`) and the index (kind `3`)
of the tour, and its index plus one is a digit below the base `b`; after a step from such a
state, `E` takes the predecessor with the index of the source (kind `1`); and at a legal state
that the stop test accepts, the action `A` on `[a₁, a₂]` changes the data to `act θ z` and
returns `bit θ z`. All within the budget `n`.

The visit makes only these calls: it never steps out of an accepted state, so the legal states
need only be closed under the steps from rejected ones, and there the predecessor with the index
must undo the step. So they may be a region of the tour that ends at the stop states: what lies
past a stop, where the budget `n` may not suffice, need not be legal. At an accepted state only
the outgoing calls of `E`, the step and the index, are exempt; the call of `E` for the
predecessor along the incoming edge is still required there (`pre` with `y` accepted), since the
way back pops the digit of that edge and steps back from it. -/
structure VisitHyp (S : Spec) (P : WithCalls) (w : List Bool) (W G : ℕ) (t : Tour σ κ)
    (L : σ × κ → Prop) (R : ℕ → Θ → List ℕ → σ × κ → Prop) (E St A vis b V n m a₁ a₂ : ℕ)
    (stop : σ × κ → Bool) (act : Θ → σ × κ → Θ) (bit : Θ → σ × κ → ℕ) : Prop where
  step_legal {x y : σ × κ} : L x → stop x = false → t.step x = some y → L y
  pre_eq {x y : σ × κ} : L x → stop x = false → t.step x = some y →
    t.pre y (t.idx x.2) = some x
  base_pos : 0 < b
  idx_lt {z : σ × κ} : L z → stop z = false → t.idx z.2 + 1 < b
  vis_eq {s : ℕ} {θ : Θ} {g : List ℕ} {z : σ × κ} : R s θ g z → g.getD vis 0 = s
  write {s : ℕ} {θ : Θ} {g : List ℕ} {z : σ × κ} (s' : ℕ) : R s θ g z →
    R s' θ (write g vis s') z
  fits {s : ℕ} {θ : Θ} {g : List ℕ} {z : σ × κ} : R s θ g z → L z → s < V → width g ≤ G
  step {s : ℕ} {θ : Θ} {g : List ℕ} {z : σ × κ} : R s θ g z → L z → stop z = false → s < V →
    S.Call P w W G E g [0, 0] n fun g' v =>
      (t.step z).elim (g' = g ∧ v = 0) fun y => R s θ g' y ∧ v = 1
  pre {s : ℕ} {θ : Θ} {g : List ℕ} {x y : σ × κ} : R s θ g y → L x → stop x = false →
    t.step x = some y → s < V → S.Call P w W G E g [1, t.idx x.2] n fun g' v =>
      (t.pre y (t.idx x.2)).elim (g' = g ∧ v = 0) fun y' => R s θ g' y' ∧ v = 1
  idx {s : ℕ} {θ : Θ} {g : List ℕ} {z : σ × κ} : R s θ g z → L z → stop z = false → s < V →
    S.Call P w W G E g [3, 0] n fun g' v => g' = g ∧ v = t.idx z.2
  stop_call {s : ℕ} {θ : Θ} {g : List ℕ} {z : σ × κ} : R s θ g z → L z → s < V →
    S.Call P w W G St g [m] n fun g' v => g' = g ∧ v = (stop z).toNat
  act_call {s : ℕ} {θ : Θ} {g : List ℕ} {z : σ × κ} : R s θ g z → L z → s < V → stop z = true →
    S.Call P w W G A g [a₁, a₂] n fun g' v => R s (act θ z) g' z ∧ v = bit θ z

/-! ### Runs and stacks -/

variable {t : Tour σ κ}

/-- The digit pushed before step `j` of the run from `z`: the index of its state plus one. -/
private def digitN (t : Tour σ κ) (z : σ × κ) (j : ℕ) : ℕ :=
  ((t.stepN j z).map fun x => t.idx x.2 + 1).getD 0

/-- The stack after `k` steps of the run from `z`, from `s₀`. -/
private def stkN (t : Tour σ κ) (b s₀ : ℕ) (z : σ × κ) : ℕ → ℕ
  | 0 => s₀
  | k + 1 => stkN t b s₀ z k * b + digitN t z k

private theorem digitN_eq {z y : σ × κ} {j : ℕ} (h : t.stepN j z = some y) :
    digitN t z j = t.idx y.2 + 1 := by
  simp [digitN, h]

private theorem stkN_succ_mod {b s₀ : ℕ} {z : σ × κ} {k : ℕ} (hd : digitN t z k < b) :
    stkN t b s₀ z (k + 1) % b = digitN t z k ∧ stkN t b s₀ z (k + 1) / b = stkN t b s₀ z k := by
  have hb : 0 < b := by omega
  simp only [stkN]
  refine ⟨by rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hd], ?_⟩
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hd, Nat.zero_add]

/-- A run of `k` steps is at most `N` long if a run of `N` steps ends without a step. -/
private theorem le_of_stepN {z y ye : σ × κ} {k N : ℕ} (h : t.stepN k z = some y)
    (hN : t.stepN N z = some ye) (he : t.step ye = none) : k ≤ N := by
  by_contra hlt
  rw [show k = N + (k - N - 1 + 1) by omega, stepN_add, hN, Option.bind_some, stepN_succ', he]
    at h
  simp at h

private theorem stepN_succ_some {z y : σ × κ} {k : ℕ} (h : t.stepN (k + 1) z = some y) :
    ∃ x, t.stepN k z = some x ∧ t.step x = some y := by
  simpa only [Tour.stepN, Option.bind_eq_some_iff] using h

private theorem stkN_lt {b s₀ : ℕ} {z y : σ × κ} {k : ℕ}
    (hidx : ∀ i < k, ∀ x, t.stepN i z = some x → t.idx x.2 + 1 < b)
    (h : t.stepN k z = some y) : stkN t b s₀ z k < (s₀ + 1) * b ^ k := by
  induction k generalizing y with
  | zero => simp [stkN]
  | succ k ih =>
    obtain ⟨x, hx, -⟩ := stepN_succ_some h
    have h₁ := ih (fun i hi => hidx i (by omega)) hx
    have h₂ : digitN t z k < b := by rw [digitN_eq hx]; exact hidx k (by omega) x hx
    simp only [stkN, pow_succ, ← Nat.mul_assoc]
    nlinarith

/-- No state of the first `k` of the run from `z` is accepted by the stop test. -/
private def NoStop (t : Tour σ κ) (stop : σ × κ → Bool) (z : σ × κ) (k : ℕ) : Prop :=
  ∀ j < k, ∀ y, t.stepN j z = some y → stop y = false

private theorem NoStop.mono {stop : σ × κ → Bool} {z : σ × κ} {k k' : ℕ}
    (h : NoStop t stop z k) (hk : k' ≤ k) : NoStop t stop z k' :=
  fun j hj => h j (by omega)

/-- The stacks of the run from `z` before its first accepted state stay below `V`. -/
private def StkBelow (t : Tour σ κ) (stop : σ × κ → Bool) (b s : ℕ) (z : σ × κ) (V : ℕ) :
    Prop :=
  ∀ j y, t.stepN j z = some y → NoStop t stop z j → stkN t b s z j < V

/-! ### The stack operations -/

/-- The local registers of the visit: at most eight, below `2 ^ sL`, the arguments in `0`, `1`,
`2`, and `0` in the scratch register `7`. -/
private def Loc (sL m a₁ a₂ : ℕ) (r : List ℕ) : Prop :=
  Small 8 sL r ∧ 7 < r.length ∧ r.getD 0 0 = m ∧ r.getD 1 0 = a₁ ∧ r.getD 2 0 = a₂ ∧
    r.getD 7 0 = 0

private theorem Loc.write {sL m a₁ a₂ : ℕ} {r : List ℕ} (h : Loc sL m a₁ a₂ r) {i v : ℕ}
    (hi : 3 ≤ i) (hi7 : i < 7) (hv : v < 2 ^ sL) : Loc sL m a₁ a₂ (write r i v) := by
  obtain ⟨hs, hl, h0, h1, h2, h7⟩ := h
  refine ⟨hs.write (by omega) hv, by rw [length_write]; omega, ?_, ?_, ?_, ?_⟩ <;>
    rwa [getD_write_ne (by omega)]

section Stack

variable {P : WithCalls} {w : List Bool} {W G n sL sV vis b : ℕ} {g r : List ℕ}
  {m a₁ a₂ : ℕ}

private theorem write_seven {r : List ℕ} (h : 7 < r.length) (h7 : r.getD 7 0 = 0) (u : ℕ) :
    write (write r 7 u) 7 0 = r := by
  rw [write_write, ← h7, write_getD_self h]

/-- Push the value of `e`: the stack `u` becomes `u * b + e`. -/
private theorem visPush_triple (hW : 8 * (2 * sV + 1) ≤ W) (hsV : sL ≤ sV)
    (hr : Loc sL m a₁ a₂ r) (hg : width g ≤ G) {e : Expr}
    (he : e.eval (write r 7 (g.getD vis 0)) = e.eval r) (hu : g.getD vis 0 < 2 ^ sV)
    (hg' : width (write g vis (g.getD vis 0 * b + e.eval r)) ≤ G) :
    P.Triple w W G n (· = (g, r)) (visPush vis b e)
      (· = (write g vis (g.getD vis 0 * b + e.eval r), r)) := by
  have hr' : Small 8 sV r := hr.1.mono hsV
  have hr₁ : Small 8 sV (write r 7 (g.getD vis 0)) := hr'.write (by omega) hu
  refine Triple.load_seq (fits_of_small hW hg hr') (fits_of_small hW hg hr₁) rfl ?_
  refine Triple.store_seq (fits_of_small hW hg hr₁) (fits_of_small hW hg' hr₁)
    (by simp [getD_write_self, he]) ?_
  exact Triple.assign_end (fits_of_small hW hg' hr₁) (fits_of_small hW hg' hr')
    (by simp [write_seven hr.2.1 hr.2.2.2.2.2]) rfl

/-- Pop: the stack `u` becomes `u / b`. -/
private theorem visPop_triple (hW : 8 * (2 * sV + 1) ≤ W) (hsV : sL ≤ sV)
    (hr : Loc sL m a₁ a₂ r) (hg : width g ≤ G) (hu : g.getD vis 0 < 2 ^ sV)
    (hg' : width (write g vis (g.getD vis 0 / b)) ≤ G) :
    P.Triple w W G n (· = (g, r)) (visPop vis b) (· = (write g vis (g.getD vis 0 / b), r)) := by
  have hr' : Small 8 sV r := hr.1.mono hsV
  have hr₁ : Small 8 sV (write r 7 (g.getD vis 0)) := hr'.write (by omega) hu
  refine Triple.load_seq (fits_of_small hW hg hr') (fits_of_small hW hg hr₁) rfl ?_
  refine Triple.store_seq (fits_of_small hW hg hr₁) (fits_of_small hW hg' hr₁)
    (by simp [getD_write_self]) ?_
  exact Triple.assign_end (fits_of_small hW hg' hr₁) (fits_of_small hW hg' hr')
    (by simp [write_seven hr.2.1 hr.2.2.2.2.2]) rfl

/-- Read the top digit `u % b` into register `4`. -/
private theorem visTop_triple (hW : 8 * (2 * sV + 1) ≤ W) (hsV : sL ≤ sV)
    (hr : Loc sL m a₁ a₂ r) (hg : width g ≤ G) (hu : g.getD vis 0 < 2 ^ sV)
    (hb0 : 0 < b) (hb : b < 2 ^ sL) :
    P.Triple w W G n (· = (g, r)) (visTop vis b) (· = (g, write r 4 (g.getD vis 0 % b))) := by
  have hr' : Small 8 sV r := hr.1.mono hsV
  have hd : g.getD vis 0 % b < 2 ^ sL := (Nat.mod_lt _ hb0).trans hb
  have hr₁ : Small 8 sV (write r 7 (g.getD vis 0)) := hr'.write (by omega) hu
  have hr₂ : Small 8 sV (write (write r 7 (g.getD vis 0)) 4 (g.getD vis 0 % b)) :=
    hr₁.write (by omega) (hd.trans_le (Nat.pow_le_pow_right (by omega) hsV))
  have hr₃ : Small 8 sV (write r 4 (g.getD vis 0 % b)) :=
    hr'.write (by omega) (hd.trans_le (Nat.pow_le_pow_right (by omega) hsV))
  refine Triple.load_seq (fits_of_small hW hg hr') (fits_of_small hW hg hr₁) rfl ?_
  refine Triple.assign_seq (fits_of_small hW hg hr₁) (fits_of_small hW hg hr₂)
    (by simp [getD_write_self]) ?_
  refine Triple.assign_end (fits_of_small hW hg hr₂) (fits_of_small hW hg hr₃) ?_ rfl
  rw [Expr.eval_const, write_comm _ (by omega : 7 ≠ 4), write_write]
  have h7 : (write r 4 (g.getD vis 0 % b)).getD 7 0 = 0 := by
    rw [getD_write_ne (by omega)]
    exact hr.2.2.2.2.2
  have hlen : 7 < (write r 4 (g.getD vis 0 % b)).length := by
    have := hr.2.1
    rw [length_write]
    omega
  exact (congrArg (write _ 7) h7.symm).trans (write_getD_self hlen)

end Stack

/-! ### The forward run -/

section Visit

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ} {L : σ × κ → Prop}
  {R : ℕ → Θ → List ℕ → σ × κ → Prop} {E St A vis b V n m a₁ a₂ : ℕ} {stop : σ × κ → Bool}
  {act : Θ → σ × κ → Θ} {bit : Θ → σ × κ → ℕ} {sL sV nv : ℕ}

/-- A call that meets its specification, followed by `st`. -/
private theorem callL {i p : ℕ} {args : List Expr} {vals g r : List ℕ} {st : Stmt}
    {Q : List ℕ × List ℕ → Prop} {Qc : List ℕ → ℕ → Prop} (hW : 8 * (2 * sL + 1) ≤ W)
    (hn : 8 * (2 * sL + 1) + 1 + n ≤ nv) (hargs : args.map (·.eval r) = vals)
    (hc : S.Call P w W G p g vals n Qc)
    (hg : width g ≤ G) (hr : Small 8 sL r) (hi : i < 8)
    (k : ∀ g' v, Qc g' v → width g' ≤ G ∧ v < 2 ^ sL ∧
      (Small 8 sL (write r i v) → P.Triple w W G nv (· = (g', write r i v)) st Q)) :
    P.Triple w W G nv (· = (g, r)) (.seq (.call i p args) st) Q :=
  Triple.call_seq_of_small hW (hargs ▸ hc.1) (hargs ▸ hc.2.1) hg hr
    (by have := hc.2.2.1; rw [hargs]; omega) hi fun g' v hp => k g' v (hc.2.2.2 g' v (hargs ▸ hp))

/-- A call that meets its specification. -/
private theorem callEndL {i p : ℕ} {args : List Expr} {vals g r : List ℕ}
    {Q : List ℕ × List ℕ → Prop} {Qc : List ℕ → ℕ → Prop} (hW : 8 * (2 * sL + 1) ≤ W)
    (hn : 8 * (2 * sL + 1) + 1 + n ≤ nv) (hargs : args.map (·.eval r) = vals)
    (hc : S.Call P w W G p g vals n Qc)
    (hg : width g ≤ G) (hr : Small 8 sL r) (hi : i < 8)
    (k : ∀ g' v, Qc g' v → width g' ≤ G ∧ v < 2 ^ sL ∧
      (Small 8 sL (write r i v) → Q (g', write r i v))) :
    P.Triple w W G nv (· = (g, r)) (.call i p args) Q :=
  Triple.call_of_small hW (hargs ▸ hc.1) (hargs ▸ hc.2.1) hg hr
    (by have := hc.2.2.1; rw [hargs]; omega) hi fun g' v hp => k g' v (hc.2.2.2 g' v (hargs ▸ hp))

variable (t : Tour σ κ) (R stop) in
/-- The invariant of the forward loop: after `k` steps of the run from `z₀`, none of them at a
state that the stop test accepts, the global registers hold the state `y` with the stack of the
`k` digits; register `3` holds the stop test of `y`, and register `5` is `1`, or `0` at a state
without a step. -/
private def FwdInv (sL m a₁ a₂ b s : ℕ) (θ : Θ) (z₀ : σ × κ) (x : List ℕ × List ℕ) : Prop :=
  ∃ k y, t.stepN k z₀ = some y ∧ (∀ j < k, ∀ y', t.stepN j z₀ = some y' → stop y' = false) ∧
    R (stkN t b s z₀ k) θ x.1 y ∧ Loc sL m a₁ a₂ x.2 ∧ x.2.getD 3 0 = (stop y).toNat ∧
    (x.2.getD 5 0 = 1 ∨ x.2.getD 5 0 = 0 ∧ t.step y = none ∧ stop y = false)

variable (t : Tour σ κ) (R stop) in
/-- The invariant of the backward loop: the global registers hold the state after `k` steps of
the run from `z₀`, none of them accepted by the stop test, with the stack of the `k` digits and
the data `θ`, register `4` holds the top digit and register `6` the result `res`. -/
private def BackInv (sL m a₁ a₂ b s : ℕ) (θ : Θ) (z₀ : σ × κ) (res : ℕ) (x : List ℕ × List ℕ) :
    Prop :=
  ∃ k y, t.stepN k z₀ = some y ∧ NoStop t stop z₀ k ∧ R (stkN t b s z₀ k) θ x.1 y ∧
    Loc sL m a₁ a₂ x.2 ∧
    x.2.getD 4 0 = stkN t b s z₀ k % b ∧ x.2.getD 6 0 = res

variable {t : Tour σ κ} (h : VisitHyp S P w W G t L R E St A vis b V n m a₁ a₂ stop act bit)
  (hW : 8 * (2 * sV + 1) ≤ W) (hsV : sL ≤ sV) (hVs : V ≤ 2 ^ sV) (hb : b < 2 ^ sL)
  (hn : 8 * (2 * sL + 1) + 1 + n ≤ nv)
include h hW hsV hVs hb hn

omit hW hsV hVs hb hn in
/-- The states of the run before the first accepted one are legal. -/
private theorem legal_run {z₀ y : σ × κ} {k : ℕ} (hz₀ : L z₀) (hk : t.stepN k z₀ = some y)
    (hno : NoStop t stop z₀ k) : L y := by
  induction k generalizing y with
  | zero =>
    cases hk
    exact hz₀
  | succ k ih =>
    obtain ⟨x, hx, hst⟩ := stepN_succ_some hk
    exact h.step_legal (ih hx (hno.mono (by omega))) (hno k (by omega) x hx) hst

/-- After a step from `y` to `y'`: push the index of `y` plus one and test `y'`. -/
private theorem fwd_push {s : ℕ} {θ : Θ} {z₀ y y' : σ × κ} {k : ℕ} {g r : List ℕ}
    (hz₀ : L z₀) (hk : t.stepN k z₀ = some y) (hst : t.step y = some y')
    (hno : ∀ j < k, ∀ y', t.stepN j z₀ = some y' → stop y' = false) (hy : stop y = false)
    (hR : R (stkN t b s z₀ k) θ g y') (hr : Loc sL m a₁ a₂ r) (h4 : r.getD 4 0 = t.idx y.2)
    (h5 : r.getD 5 0 = 1) (hlt : StkBelow t stop b s z₀ V) :
    P.Triple w W G nv (· = (g, r))
      (.seq (visPush vis b (.add (.reg 4) (.const 1))) (.call 3 St [.reg 0])) fun x =>
      FwdInv (t := t) (R := R) (stop := stop) sL m a₁ a₂ b s θ z₀ x ∧
        2 * (V - x.1.getD vis 0) + x.2.getD 5 0 < 2 * (V - stkN t b s z₀ k) + 1 := by
  have hW8 : 8 * (2 * sL + 1) ≤ W := le_trans (by omega) hW
  have hyL : L y := legal_run h hz₀ hk hno
  have hy' : L y' := h.step_legal hyL hy hst
  have hk' : t.stepN (k + 1) z₀ = some y' := by simp [Tour.stepN, hk, hst]
  have hno' : NoStop t stop z₀ (k + 1) := fun j hj y'' hj' => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact hno j hj y'' hj'
    · rw [hk] at hj'
      cases hj'
      exact hy
  have hs' := hlt _ _ hk' hno'
  have hstk : stkN t b s z₀ (k + 1) = stkN t b s z₀ k * b + (t.idx y.2 + 1) := by
    simp [stkN, digitN_eq hk]
  have hR₃ := h.write (stkN t b s z₀ (k + 1)) hR
  have hval : g.getD vis 0 * b + (Expr.add (.reg 4) (.const 1)).eval r =
      stkN t b s z₀ (k + 1) := by
    rw [hstk, h.vis_eq hR]
    simp [h4]
  have hpush := visPush_triple (P := P) (w := w) (n := nv) (vis := vis) (b := b) hW hsV hr
    (h.fits hR hy' (hlt _ _ hk hno)) (e := .add (.reg 4) (.const 1)) (by simp [getD_write_ne])
    (by rw [h.vis_eq hR]; exact (hlt _ _ hk hno).trans_le hVs)
    (by rw [hval]; exact h.fits hR₃ hy' hs')
  rw [hval] at hpush
  refine Triple.seq hpush ?_
  refine callEndL hW8 hn (by simp [hr.2.2.1]) (h.stop_call hR₃ hy' hs') (h.fits hR₃ hy' hs')
    hr.1 (by omega) fun g₄ v₄ ⟨hg₄, hv₄⟩ => ?_
  subst hg₄ hv₄
  have hbit := (Bool.toNat_le (stop y')).trans_lt (show 1 < 2 ^ sL by
    have := h.base_pos; omega)
  refine ⟨h.fits hR₃ hy' hs', hbit, fun _ => ⟨⟨k + 1, y', hk', hno', hR₃,
    hr.write (i := 3) le_rfl (by omega) hbit, getD_write_self .., .inl ?_⟩, ?_⟩⟩
  · rw [getD_write_ne (by omega), h5]
  · dsimp only
    rw [getD_write_self, getD_write_ne (by omega), h5]
    have : stkN t b s z₀ k + 1 ≤ stkN t b s z₀ (k + 1) := by
      have := h.idx_lt hyL hy
      rw [hstk]; nlinarith
    omega

/-- One step of the forward loop, at a state `y` that the stop test rejects: the loop variant
`2 * (V - stack) + register 5` decreases. -/
private theorem fwd_iter {s : ℕ} {θ : Θ} {z₀ y : σ × κ} {k : ℕ} {g r : List ℕ}
    (hz₀ : L z₀) (hk : t.stepN k z₀ = some y)
    (hno : ∀ j < k, ∀ y', t.stepN j z₀ = some y' → stop y' = false)
    (hR : R (stkN t b s z₀ k) θ g y) (hr : Loc sL m a₁ a₂ r) (hr3 : r.getD 3 0 = 0)
    (hy : stop y = false) (hlt : StkBelow t stop b s z₀ V) :
    P.Triple w W G nv (· = (g, r)) (visForward E St vis b) fun x =>
      FwdInv (t := t) (R := R) (stop := stop) sL m a₁ a₂ b s θ z₀ x ∧
        2 * (V - x.1.getD vis 0) + x.2.getD 5 0 < 2 * (V - g.getD vis 0) + 1 := by
  have hW8 : 8 * (2 * sL + 1) ≤ W := le_trans (by omega) hW
  have hyL : L y := legal_run h hz₀ hk hno
  have hsk := hlt _ _ hk hno
  have hg := h.fits hR hyL hsk
  have hidx := h.idx_lt hyL hy
  refine callL hW8 hn rfl (h.idx hR hyL hy hsk) hg hr.1 (by omega) fun g₁ v₁ ⟨hg₁, hv₁⟩ => ?_
  subst hg₁ hv₁
  refine ⟨hg, by omega, fun hs₁ => ?_⟩
  have hr₁ := hr.write (i := 4) (by omega) (by omega) (show t.idx y.2 < 2 ^ sL by omega)
  refine callL hW8 hn rfl (h.step hR hyL hy hsk) hg hs₁ (by omega) fun g₂ v₂ hp => ?_
  rcases hst : t.step y with _ | y'
  · rw [hst] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨hg, Nat.two_pow_pos _, fun hs₂ => ?_⟩
    have hr₂ := hr₁.write (i := 5) (by omega) (by omega) (Nat.two_pow_pos sL)
    refine Triple.ite_of_ge (by simp [getD_write_self]) (Triple.skip fun x hx => ?_)
    subst hx
    refine ⟨fits_of_small hW8 hg hr₂.1, ⟨k, y, hk, hno, hR, hr₂, ?_, .inr ⟨?_, hst, hy⟩⟩, ?_⟩
    · rw [getD_write_ne (by omega), getD_write_ne (by omega), hr3, hy]
      rfl
    · exact getD_write_self ..
    · dsimp only; rw [getD_write_self]; omega
  · rw [hst] at hp
    obtain ⟨hR₂, rfl⟩ := hp
    refine ⟨h.fits hR₂ (h.step_legal hyL hy hst) hsk, by omega, fun hs₂ => ?_⟩
    refine Triple.ite_of_lt (by simp [getD_write_self]) ((fwd_push h hW hsV hVs hb hn hz₀ hk hst
      hno hy hR₂ (hr₁.write (i := 5) (by omega) (by omega) (show 1 < 2 ^ sL by omega))
      (by rw [getD_write_ne (by omega), getD_write_self]) (getD_write_self ..) hlt).conseq
      (fun _ h => h) fun x hx => ⟨hx.1, by rw [h.vis_eq hR]; exact hx.2⟩)

/-- The forward loop ends at a state that the stop test accepts or that has no step. -/
private theorem fwd_loop {s : ℕ} {θ : Θ} {z₀ : σ × κ} (hz₀ : L z₀)
    (hlt : StkBelow t stop b s z₀ V) :
    P.Triple w W G nv (FwdInv (t := t) (R := R) (stop := stop) sL m a₁ a₂ b s θ z₀)
      (.loop (.reg 3) (.reg 5) (visForward E St vis b)) fun x =>
        FwdInv (t := t) (R := R) (stop := stop) sL m a₁ a₂ b s θ z₀ x ∧
          x.2.getD 5 0 ≤ x.2.getD 3 0 := by
  have hW8 : 8 * (2 * sL + 1) ≤ W := le_trans (by omega) hW
  refine (Triple.loop (fun x => 2 * (V - x.1.getD vis 0) + x.2.getD 5 0) ?_ fun c => ?_).conseq
    (fun _ h => h) fun x hx => ⟨hx.1, by simpa using hx.2⟩
  · rintro ⟨g, r⟩ ⟨k, y, hk, hno, hR, hr, -⟩ -
    exact fits_of_small hW8 (h.fits hR (legal_run h hz₀ hk hno) (hlt _ _ hk hno)) hr.1
  rintro ⟨g, r⟩ ⟨⟨k, y, hk, hno, hR, hr, h3, h5⟩, hc, rfl⟩
  simp only [Expr.eval_reg] at hc h3 h5 ⊢
  have hy : stop y = false := by
    cases hs : stop y
    · rfl
    · rw [hs] at h3; rcases h5 with h5 | h5 <;> simp_all
  have hr3 : r.getD 3 0 = 0 := by rw [h3, hy]; rfl
  have h51 : r.getD 5 0 = 1 := by omega
  rw [h51]
  exact fwd_iter h hW hsV hVs hb hn hz₀ hk hno hR hr hr3 hy hlt _ rfl

/-- One step of the backward loop, after `k + 1` steps of the run: pop the digit, take the
predecessor with its index, and read the next digit; the stack decreases. -/
private theorem back_iter {s : ℕ} {θ : Θ} {z₀ y : σ × κ} {k res : ℕ} {g r : List ℕ}
    (hz₀ : L z₀) (hk : t.stepN (k + 1) z₀ = some y) (hno : NoStop t stop z₀ (k + 1))
    (hR : R (stkN t b s z₀ (k + 1)) θ g y)
    (hr : Loc sL m a₁ a₂ r) (h4 : r.getD 4 0 = stkN t b s z₀ (k + 1) % b)
    (h6 : r.getD 6 0 = res) (hlt : StkBelow t stop b s z₀ V) :
    P.Triple w W G nv (· = (g, r)) (visBack E vis b) fun x =>
      BackInv (t := t) (R := R) (stop := stop) sL m a₁ a₂ b s θ z₀ res x ∧
        x.1.getD vis 0 < g.getD vis 0 := by
  have hW8 : 8 * (2 * sL + 1) ≤ W := le_trans (by omega) hW
  obtain ⟨x, hx, hst⟩ := stepN_succ_some hk
  have hnok : NoStop t stop z₀ k := hno.mono (by omega)
  have hxs : stop x = false := hno k (by omega) x hx
  have hxL := legal_run h hz₀ hx hnok
  have hyL := h.step_legal hxL hxs hst
  have hdx := digitN_eq hx
  have hd : digitN t z₀ k < b := by rw [hdx]; exact h.idx_lt hxL hxs
  obtain ⟨hmod, hdiv⟩ := stkN_succ_mod (s₀ := s) hd
  have hvis := h.vis_eq hR
  have hsk := hlt _ _ hx hnok
  have hR₁ := h.write (stkN t b s z₀ k) hR
  have hpre := h.pre_eq hxL hxs hst
  have hpop := visPop_triple (P := P) (w := w) (n := nv) (vis := vis) (b := b) hW hsV hr
    (h.fits hR hyL (hlt _ _ hk hno)) (by rw [hvis]; exact (hlt _ _ hk hno).trans_le hVs)
    (by rw [hvis, hdiv]; exact h.fits hR₁ hyL hsk)
  rw [hvis, hdiv] at hpop
  refine Triple.seq hpop ?_
  refine callL (i := 5) (args := [.const 1, .sub (.reg 4) (.const 1)]) hW8 hn
    (by simp [h4, hmod, hdx]) (h.pre hR₁ hxL hxs hst hsk) (h.fits hR₁ hyL hsk) hr.1
    (by omega) fun g₂ v₂ hp => ?_
  rw [hpre] at hp
  obtain ⟨hR₂, rfl⟩ := hp
  have hg₂ := h.fits hR₂ hxL hsk
  refine ⟨hg₂, by omega, fun hs₂ => ?_⟩
  have hr₂ := hr.write (i := 5) (by omega) (by omega) (show 1 < 2 ^ sL by omega)
  refine (visTop_triple hW hsV hr₂ hg₂ (by rw [h.vis_eq hR₂]; exact hsk.trans_le hVs)
    (by omega) hb).conseq (fun _ h => h) ?_
  rintro _ rfl
  refine ⟨⟨k, x, hx, hnok, hR₂, hr₂.write (i := 4) (by omega) (by omega)
    ((Nat.mod_lt _ (by omega)).trans hb), ?_, ?_⟩, ?_⟩
  · rw [getD_write_self, h.vis_eq hR₂]
  · rw [getD_write_ne (by omega), getD_write_ne (by omega), h6]
  · dsimp only
    rw [h.vis_eq hR₂, hvis, ← hdiv]
    refine Nat.div_lt_self (Nat.pos_of_ne_zero fun h0 => ?_) (by omega)
    rw [h0, Nat.zero_mod] at hmod
    omega

/-- The backward loop pops the digits down to the marker and returns to `z₀`. -/
private theorem back_loop {s : ℕ} {θ : Θ} {z₀ : σ × κ} {res : ℕ} (hz₀ : L z₀) (hs : s % b = 0)
    (hlt : StkBelow t stop b s z₀ V) :
    P.Triple w W G nv (BackInv (t := t) (R := R) (stop := stop) sL m a₁ a₂ b s θ z₀ res)
      (.loop (.const 0) (.reg 4) (visBack E vis b)) fun x =>
        R s θ x.1 z₀ ∧ Loc sL m a₁ a₂ x.2 ∧ x.2.getD 6 0 = res := by
  have hW8 : 8 * (2 * sL + 1) ≤ W := le_trans (by omega) hW
  refine (Triple.loop (fun x => x.1.getD vis 0) ?_ fun c => ?_).conseq (fun _ h => h) ?_
  · rintro ⟨g, r⟩ ⟨k, y, hk, hno, hR, hr, -⟩ -
    exact fits_of_small hW8 (h.fits hR (legal_run h hz₀ hk hno) (hlt _ _ hk hno)) hr.1
  · rintro ⟨g, r⟩ ⟨⟨k, y, hk, hno, hR, hr, h4, h6⟩, hc, rfl⟩
    simp only [Expr.eval_reg, Expr.eval_const] at hc h4 h6 ⊢
    cases k with
    | zero => simp [stkN, hs] at h4; omega
    | succ k => exact back_iter h hW hsV hVs hb hn hz₀ hk hno hR hr h4 h6 hlt _ rfl
  · rintro ⟨g, r⟩ ⟨⟨k, y, hk, hno, hR, hr, h4, h6⟩, hc⟩
    simp only [Expr.eval_reg, Expr.eval_const, Nat.le_zero] at hc h4 h6 ⊢
    cases k with
    | zero =>
      cases hk
      exact ⟨hR, hr, h6⟩
    | succ k =>
      obtain ⟨x, hx, -⟩ := stepN_succ_some hk
      have hd : digitN t z₀ k < b := by
        rw [digitN_eq hx]
        exact h.idx_lt (legal_run h hz₀ hx (hno.mono (by omega))) (hno k (by omega) x hx)
      rw [(stkN_succ_mod (s₀ := s) hd).1, digitN_eq hx] at h4
      omega

/-- The end of the visit: read the top digit, step back to the marker, pop it, and return
register `6`. -/
private theorem back_tail {s : ℕ} {θ : Θ} {z₀ y : σ × κ} {k res : ℕ} {g r : List ℕ} (hz₀ : L z₀)
    (hlt : StkBelow t stop b (s * b) z₀ V)
    (hk : t.stepN k z₀ = some y) (hno : NoStop t stop z₀ k)
    (hR : R (stkN t b (s * b) z₀ k) θ g y) (hr : Loc sL m a₁ a₂ r) (h6 : r.getD 6 0 = res) :
    P.Triple w W G nv (· = (g, r)) (visReturn E vis b) fun x =>
      R s θ x.1 z₀ ∧ x.2.getD 0 0 = res := by
  have hW8 : 8 * (2 * sL + 1) ≤ W := le_trans (by omega) hW
  have hb0 : 0 < b := h.base_pos
  have hyL := legal_run h hz₀ hk hno
  have hg := h.fits hR hyL (hlt _ _ hk hno)
  refine Triple.seq (visTop_triple hW hsV hr hg
    (by rw [h.vis_eq hR]; exact (hlt _ _ hk hno).trans_le hVs) hb0 hb)
    (Triple.seq ((back_loop (θ := θ) (res := res) h hW hsV hVs hb hn hz₀ (by simp)
      hlt).conseq (fun x hx => ?_) fun _ h => h) ?_)
  · subst hx
    exact ⟨k, y, hk, hno, hR,
      hr.write (i := 4) (by omega) (by omega) ((Nat.mod_lt _ hb0).trans hb),
      by rw [getD_write_self, h.vis_eq hR], by rw [getD_write_ne (by omega), h6]⟩
  rintro ⟨g₁, r₁⟩ ⟨hR₁, hr₁, h6₁⟩
  have hs₀ : s * b < V := by simpa [stkN] using hlt 0 z₀ rfl fun _ h => absurd h (by omega)
  have hg₁ := h.fits hR₁ hz₀ hs₀
  have hsl : s < V := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb0) hs₀
  have hR₂ := h.write s hR₁
  have hpop := visPop_triple (P := P) (w := w) (n := nv) (vis := vis) (b := b) hW hsV hr₁ hg₁
    (by rw [h.vis_eq hR₁]; exact hs₀.trans_le hVs)
    (by rw [h.vis_eq hR₁, Nat.mul_div_cancel _ hb0]; exact h.fits hR₂ hz₀ hsl)
  rw [h.vis_eq hR₁, Nat.mul_div_cancel _ hb0] at hpop
  refine Triple.seq hpop ?_ _ rfl
  rintro _ rfl
  refine Triple.assign_end (fits_of_small hW8 (h.fits hR₂ hz₀ hsl) hr₁.1)
    (fits_of_small hW8 (h.fits hR₂ hz₀ hsl) (hr₁.1.write (by omega) ?_)) rfl
    ⟨hR₂, by simp [getD_write_self, h6₁]⟩ _ rfl
  simp only [Expr.eval_reg]
  rw [List.getD_eq_getElem?_getD]
  cases hi : r₁[6]? with
  | none => simp
  | some v => simpa using hr₁.1.2 v (List.mem_of_getElem? hi)

/-- The end of a run that the stop test never accepts: no action, and back to `z₀`. -/
private theorem act_dead {s : ℕ} {θ : Θ} {z₀ y : σ × κ} {k : ℕ} {g r : List ℕ} (hz₀ : L z₀)
    (hlt : StkBelow t stop b (s * b) z₀ V)
    (hk : t.stepN k z₀ = some y) (hno : ∀ j < k, ∀ y', t.stepN j z₀ = some y' → stop y' = false)
    (hR : R (stkN t b (s * b) z₀ k) θ g y) (hr : Loc sL m a₁ a₂ r) (h3 : r.getD 3 0 = 0)
    (hdead : t.step y = none) (hst : stop y = false) :
    P.Triple w W G nv (· = (g, r)) (.seq (visAct A) (visReturn E vis b)) fun x =>
      (∀ j y', t.stepN j z₀ = some y' → stop y' = false) ∧ R s θ x.1 z₀ ∧
        x.2.getD 0 0 = 0 := by
  have hW8 : 8 * (2 * sL + 1) ≤ W := le_trans (by omega) hW
  have hg := h.fits hR (legal_run h hz₀ hk hno) (hlt _ _ hk hno)
  refine Triple.seq (Triple.ite_of_ge (by simp [h3])
    (Triple.assign_of_small hW8 hg hr.1 (i := 6) (by omega) (by simp)
      (Q := (· = (g, write r 6 0))) fun _ => rfl)) ?_
  rintro _ rfl
  refine (back_tail h hW hsV hVs hb hn hz₀ hlt hk hno hR
    (hr.write (i := 6) (by omega) (by omega) (Nat.two_pow_pos sL)) (getD_write_self ..)).conseq
    (fun _ h => h) (fun x ⟨hR', h0⟩ => ⟨fun j y' hj => ?_, hR', h0⟩) _ rfl
  rcases Nat.lt_or_ge j k with hjk | hjk
  · exact hno j hjk y' hj
  · obtain rfl : j = k := by have := le_of_stepN hj hk hdead; omega
    rw [hk] at hj
    cases hj
    exact hst

/-- The end of a run at the first accepted state `y`: the action there, and back to `z₀`. -/
private theorem act_stop {s : ℕ} {θ : Θ} {z₀ y : σ × κ} {k : ℕ} {g r : List ℕ} (hz₀ : L z₀)
    (hlt : StkBelow t stop b (s * b) z₀ V)
    (hbit : ∀ y, L y → stop y = true → bit θ y + 1 < 2 ^ sL)
    (hk : t.stepN k z₀ = some y) (hno : ∀ j < k, ∀ y', t.stepN j z₀ = some y' → stop y' = false)
    (hR : R (stkN t b (s * b) z₀ k) θ g y) (hr : Loc sL m a₁ a₂ r) (h3 : r.getD 3 0 = 1)
    (hst : stop y = true) :
    P.Triple w W G nv (· = (g, r)) (.seq (visAct A) (visReturn E vis b)) fun x =>
      ∃ k y, t.stepN k z₀ = some y ∧ stop y = true ∧
        (∀ j < k, ∀ y', t.stepN j z₀ = some y' → stop y' = false) ∧
        R s (act θ y) x.1 z₀ ∧ x.2.getD 0 0 = bit θ y + 1 := by
  have hW8 : 8 * (2 * sL + 1) ≤ W := le_trans (by omega) hW
  have hyL := legal_run h hz₀ hk hno
  have hsk := hlt _ _ hk hno
  have hby := hbit y hyL hst
  refine Triple.seq (mid := fun x => R (stkN t b (s * b) z₀ k) (act θ y) x.1 y ∧
      Loc sL m a₁ a₂ x.2 ∧ x.2.getD 6 0 = bit θ y + 1)
    (Triple.ite_of_lt (by simp [h3]) (callL (i := 6) (args := [.reg 1, .reg 2]) hW8 hn
      (by simp [hr.2.2.2.1, hr.2.2.2.2.1]) (h.act_call hR hyL hsk hst) (h.fits hR hyL hsk)
      hr.1 (by omega) fun g₄ v₄ ⟨hR₄, hv₄⟩ => ?_)) ?_
  · subst hv₄
    have hg₄ := h.fits hR₄ hyL hsk
    refine ⟨hg₄, by omega, fun hs₄ => ?_⟩
    refine Triple.assign_of_small hW8 hg₄ hs₄ (i := 6) (by omega)
      (by simpa [getD_write_self] using hby) fun _ => ⟨hR₄, ?_, ?_⟩
    · simp only [Expr.eval_add, Expr.eval_reg, Expr.eval_const, getD_write_self, write_write]
      exact hr.write (i := 6) (by omega) (by omega) hby
    · simp [getD_write_self]
  · rintro ⟨g₅, r₅⟩ ⟨hR₅, hr₅, h6⟩
    exact (back_tail h hW hsV hVs hb hn hz₀ hlt hk hno hR₅ hr₅ h6).conseq (fun _ h => h)
      (fun x ⟨hR', h0⟩ => ⟨k, y, hk, hst, hno, hR', h0⟩) _ rfl

omit hW hsV hVs hb hn in
/-- The stacks of a run that reaches an accepted state or a dead end within `N` steps stay below
`V`, up to its first accepted state. -/
private theorem stk_lt_of {s : ℕ} {z₀ ye : σ × κ} {N : ℕ} (hz₀ : L z₀)
    (hN : t.stepN N z₀ = some ye) (he : stop ye = true ∨ t.step ye = none)
    (hV : (s + 1) * b ^ (N + 1) ≤ V) : StkBelow t stop b (s * b) z₀ V := by
  intro j y' hj hno
  have hb : 1 ≤ b := h.base_pos
  have hjN : j ≤ N := by
    by_contra hjN
    exact absurd (le_of_stepN hj hN (he.resolve_left (by simp [hno N (by omega) ye hN])))
      (by omega)
  have h₁ := stkN_lt (s₀ := s * b) (fun i hi x hx => h.idx_lt (legal_run h hz₀ hx
    (hno.mono (by omega))) (hno i (by omega) x hx)) hj
  have h₂ : (s * b + 1) * b ^ j ≤ (s + 1) * b ^ (N + 1) := by
    calc (s * b + 1) * b ^ j ≤ (s + 1) * b * b ^ j := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (s + 1) * b ^ (j + 1) := by ring
      _ ≤ (s + 1) * b ^ (N + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))
  omega

end Visit

/-- **The restoring visit.** Let the global registers hold the legal state `z₀` with the stack
`s` and the data `θ`, and let the run from `z₀` reach a state that the stop test accepts or that
has no step within `N` steps, with `(s + 1) * b ^ (N + 1)` at most `V`. If the run meets a state
that the stop test accepts, the first one `y` after `k` steps, the visit acts there and returns
`bit θ y + 1`; else it returns `0`. Either way it ends at `z₀` with the stack `s`, with the data
the action left.

Across its calls the visit holds eight local registers below `2 ^ sL` (so its frame is
`8 * (2 * sL + 1) + 1` on top of the budget `n` of a callee, `hn`): the arguments `m`, `a₁`, `a₂`,
the digits of the stack (below `b < 2 ^ sL`), and the value `bit θ y + 1` of the action. The
arguments and the value of the action may exceed `b`; they are bounded by `2 ^ sL` only (`hm`,
`ha₁`, `ha₂`, and `hbit` at the legal states that the stop test accepts). -/
theorem visit_triple {S : Spec} {P : WithCalls} {w : List Bool} {W G : ℕ} {t : Tour σ κ}
    {L : σ × κ → Prop} {R : ℕ → Θ → List ℕ → σ × κ → Prop} {E St A vis b V n m a₁ a₂ : ℕ}
    {stop : σ × κ → Bool} {act : Θ → σ × κ → Θ} {bit : Θ → σ × κ → ℕ} {sL sV nv : ℕ}
    (h : VisitHyp S P w W G t L R E St A vis b V n m a₁ a₂ stop act bit)
    (hW : 8 * (2 * sV + 1) ≤ W) (hsV : sL ≤ sV) (hVs : V ≤ 2 ^ sV) (hb : b < 2 ^ sL)
    (hn : 8 * (2 * sL + 1) + 1 + n ≤ nv) (hm : m < 2 ^ sL) (ha₁ : a₁ < 2 ^ sL)
    (ha₂ : a₂ < 2 ^ sL) {s : ℕ} {θ : Θ} (hbit : ∀ y, L y → stop y = true → bit θ y + 1 < 2 ^ sL)
    {g : List ℕ}
    {z₀ ye : σ × κ} {N : ℕ} (hR : R s θ g z₀) (hz₀ : L z₀) (hN : t.stepN N z₀ = some ye)
    (he : stop ye = true ∨ t.step ye = none) (hV : (s + 1) * b ^ (N + 1) ≤ V) :
    P.Triple w W G nv (· = (g, [m, a₁, a₂])) (visitBody E St A vis b) fun x =>
      (∃ k y, t.stepN k z₀ = some y ∧ stop y = true ∧
          (∀ j < k, ∀ y', t.stepN j z₀ = some y' → stop y' = false) ∧
          R s (act θ y) x.1 z₀ ∧ x.2.getD 0 0 = bit θ y + 1) ∨
        ((∀ j y', t.stepN j z₀ = some y' → stop y' = false) ∧ R s θ x.1 z₀ ∧ x.2.getD 0 0 = 0) := by
  have hW8 : 8 * (2 * sL + 1) ≤ W := le_trans (by omega) hW
  have hb0 : 0 < b := h.base_pos
  have hlt := stk_lt_of h hz₀ hN he hV
  have hs₀ : s * b < V := by simpa [stkN] using hlt 0 z₀ rfl fun _ h => absurd h (by omega)
  have hsl : s < V := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb0) hs₀
  have hg := h.fits hR hz₀ hsl
  have hr₀ : Small 8 sL [m, a₁, a₂] := ⟨by simp, by simp [hm, ha₁, ha₂]⟩
  refine Triple.assign_seq_of_small hW8 hg hr₀ (i := 7) (by omega) (Nat.two_pow_pos _)
    fun hs₁ => ?_
  have hr₁ : Loc sL m a₁ a₂ (write [m, a₁, a₂] 7 0) :=
    ⟨hs₁, by simp [length_write], by simp [write, List.getD_cons_zero],
      by simp [write, List.getD_cons_succ, List.getD_cons_zero],
      by simp [write, List.getD_cons_succ, List.getD_cons_zero], getD_write_self ..⟩
  have hR₁ := h.write (s * b) hR
  have hg₁ := h.fits hR₁ hz₀ hs₀
  have hpush := visPush_triple (P := P) (w := w) (n := nv) (vis := vis) (b := b) hW hsV hr₁ hg
    (e := .const 0) rfl (by rw [h.vis_eq hR]; exact hsl.trans_le hVs)
    (by rw [h.vis_eq hR]; exact hg₁)
  rw [h.vis_eq hR, Expr.eval_const, Nat.add_zero] at hpush
  refine Triple.seq hpush ?_
  have hr₂ := hr₁.write (i := 5) (by omega) (by omega) (show 1 < 2 ^ sL by omega)
  refine Triple.assign_seq_of_small hW8 hg₁ hr₁.1 (i := 5) (e := .const 1) (by omega)
    (by simp only [Expr.eval_const]; omega) fun _ => ?_
  refine Triple.seq (callEndL (i := 3) (args := [.reg 0]) hW8 hn
    (by simp [getD_write_ne, hr₁.2.2.1]) (h.stop_call hR₁ hz₀ hs₀) hg₁ hr₂.1 (by omega)
    (Q := FwdInv (t := t) (R := R) (stop := stop) sL m a₁ a₂ b (s * b) θ z₀)
    fun g₂ v₂ ⟨hg₂, hv₂⟩ => ?_) (Triple.seq (fwd_loop h hW hsV hVs hb hn hz₀ hlt) ?_)
  · subst hg₂ hv₂
    refine ⟨hg₁, (Bool.toNat_le _).trans_lt (by omega), fun _ => ⟨0, z₀, rfl, by simp, hR₁,
      hr₂.write (i := 3) le_rfl (by omega) ((Bool.toNat_le _).trans_lt (by omega)),
      getD_write_self .., .inl ?_⟩⟩
    rw [getD_write_ne (by omega), getD_write_self]
    rfl
  rintro x ⟨⟨k, y, hk, hno, hR₃, hr₃, h3, h5⟩, hle⟩
  cases hst : stop y
  · rw [hst] at h3
    obtain ⟨-, hdead, -⟩ := h5.resolve_left (by simp at h3; omega)
    exact (act_dead h hW hsV hVs hb hn hz₀ hlt hk hno hR₃ hr₃ (by simpa using h3) hdead
      hst).conseq (fun _ h => h) (fun _ h => .inr h) _ rfl
  · rw [hst] at h3
    exact (act_stop h hW hsV hVs hb hn hz₀ hlt hbit hk hno hR₃ hr₃ (by simpa using h3)
      hst).conseq (fun _ h => h) (fun _ h => .inl h) _ rfl

end Tour

end Turing.CounterProgram.WithCalls
