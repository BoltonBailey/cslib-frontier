/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.AlphabetReduction.Simulate
import Mathlib.Data.Fintype.BigOperators

/-!
# Alphabet reduction

A machine `tm` with `k` work tapes over an alphabet `Γ`, whose input is binary (embedded in `Γ` by
`ι : Bool ↪ Γ`), is simulated by `Turing.MultiTapeTM.alphabetReduce tm ι b`, a machine with `k`
work tapes over `Bool`. Each cell of a work tape of `tm` becomes a block of `w` cells, written with
the block code `b`, and each step of `tm` becomes a round of `3 * w` steps; a halting step stops
its round at the decision step. The simulator reads the same input unencoded, and emits `ι⁻¹` of
each output symbol of `tm` in the image of `ι`.

A block code is *two-valued* when its blocks use only the blank and `true`; the work tapes of the
simulator then hold only these two values.
`Turing.MultiTapeTM.AlphabetReduction.BlockCode.blankZero` is the two-valued code of
[Reischuk, proof of Theorem 1.4.10][Reischuk1999]: each cell of `Γ`, the blank included, is a
string of `w` bits, the blank cell being all zeros, and the bit `0` is written as the blank. The
blank-preserving block code is that of the Isabelle/HOL entry
[Multitape Alphabet Reduction][SalamonWehar2026].

## Main definitions

* `Turing.MultiTapeTM.AlphabetReduction.BlockCode.TwoValued`: a block code whose blocks use
  only the blank and `true`.
* `Turing.MultiTapeTM.AlphabetReduction.BlockCode.blankZero`: Reischuk's block code.

## Main results

* `Turing.MultiTapeTM.alphabetReduce_runFrom`: the simulator halts within `3 * w * t` steps when
  the original machine halts within `t` steps, with the corresponding output.
* `Turing.MultiTapeTM.alphabetReduce_workTapes_ne`: with a two-valued block code, the work tapes
  of the simulator hold only the blank and `true`.

## References

* [K. R. Reischuk, *Komplexitätstheorie (Band I: Grundlagen)*][Reischuk1999]
* [A. Z. Salamon, M. Wehar, *Multitape Alphabet Reduction*, Archive of Formal
  Proofs][SalamonWehar2026]
-/

@[expose] public section

namespace Turing

namespace MultiTapeTM.AlphabetReduction.BlockCode

variable {Γ : Type*} {w : ℕ}

/-- A block code is *two-valued* if its blocks use only the blank and `true`: no cell of a block
is `false`. -/
def TwoValued (b : BlockCode Γ w) : Prop :=
  ∀ a j, b.enc a j ≠ some false

variable [Fintype Γ]

/-- The block code of [Reischuk, proof of Theorem 1.4.10][Reischuk1999]: each cell of `Γ`, the
blank included, is a string of `w` bits, the blank cell being `w` zeros, and the bit `0` is
written as the blank. It needs `|Γ| + 1 ≤ 2 ^ w`. -/
noncomputable def blankZero (w : ℕ) (h : Fintype.card Γ + 1 ≤ 2 ^ w) : BlockCode Γ w :=
  let e₀ : Option Γ ↪ (Fin w → Bool) := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_option]; exact h))
  let e : Option Γ ↪ (Fin w → Bool) :=
    e₀.trans (Equiv.swap (e₀ none) fun _ => false).toEmbedding
  { enc := fun a j => if e a j then some true else none
    enc_none := by
      funext j
      simp [e]
    injective := by
      intro a a' h
      refine e.injective (funext fun j => ?_)
      have := congrFun h j
      by_cases h₁ : e a j <;> by_cases h₂ : e a' j <;> simp_all }

lemma blankZero_twoValued (w : ℕ) (h : Fintype.card Γ + 1 ≤ 2 ^ w) :
    (blankZero (Γ := Γ) w h).TwoValued := by
  intro a j
  simp only [blankZero]
  split_ifs <;> simp

end MultiTapeTM.AlphabetReduction.BlockCode

namespace MultiTapeTM

/-- A symbol that no action of `tm` writes never appears on a work tape of a run from the initial
configuration. -/
private lemma workTapes_runFrom_initCfg_ne {k : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {σ : Symbol}
    (hw : ∀ q a r i, ((tm.tr q a r).workTapes i).1 ≠ some (some σ)) (input : List Symbol)
    (t : ℕ) (i : Fin k) (z : ℤ) : (tm.runFrom (tm.initCfg input) t).workTapes i z ≠ some σ := by
  induction t generalizing z with
  | zero => simp [runFrom, Cfg.init]
  | succ t ih =>
    rw [runFrom_succ]
    cases hs : (tm.runFrom (tm.initCfg input) t).state with
    | none => rw [step_of_halt hs]; exact ih z
    | some q =>
      rw [step_workTapes_of_state hs]
      split
      · exact ih z
      · rename_i s hsw
        by_cases hz : z = (tm.runFrom (tm.initCfg input) t).workTapePos i
        · subst hz
          rw [Function.update_self]
          rintro rfl
          exact hw _ _ _ i hsw
        · rw [Function.update_of_ne hz]
          exact ih z

open AlphabetReduction

variable {k w : ℕ} [NeZero w] {Γ Q : Type*} {tm : MultiTapeTM k Γ Q} {ι : Bool ↪ Γ}
  {b : BlockCode Γ w} {x : List Bool}

/-- With a two-valued block code, the simulator writes no `false`. -/
lemma alphabetReduce_tr_ne (hb : b.TwoValued) (q : State k w Γ Q) (inp : Option Bool)
    (work : Fin k → Option Bool) (i : Fin k) :
    (((tm.alphabetReduce ι b).tr q inp work).workTapes i).1 ≠ some (some false) := by
  have hc : ∀ wr j, writeCell b wr j ≠ some (some false) := by
    rintro (_ | a) j
    · simp [writeCell]
    · simpa [writeCell] using hb a j
  rw [alphabetReduce, tr_ofTr]
  cases q with
  | read q j buf =>
    simp only [transition]
    split
    · simp
    · exact hc _ _
  | write q j wr d => exact hc _ _
  | move q c d => simp [transition]

/-- **Two-valued storage.** With a two-valued block code, the work tapes of the simulator hold
only the blank and `true`. -/
theorem alphabetReduce_workTapes_ne (hb : b.TwoValued) (x : List Bool) (t : ℕ) (i : Fin k)
    (z : ℤ) :
    ((tm.alphabetReduce ι b).runFrom ((tm.alphabetReduce ι b).initCfg x) t).workTapes i z ≠
      some false :=
  workTapes_runFrom_initCfg_ne (alphabetReduce_tr_ne hb) x t i z

/-- **Alphabet reduction, runs.** If `tm` has halted after `t` steps on `x.map ι`, the simulator
has halted after `3 * w * t` steps on `x`, with the output of `tm` mapped back by `ι`: an output
symbol of `tm` outside the image of `ι` is dropped. In the round of the halting step of `tm`, the
simulator halts at the decision step, the `w`-th step of the round after `w - 1` read steps, and
then stays halted. -/
theorem alphabetReduce_runFrom {t : ℕ} (hhalt : (tm.runFrom (tm.initCfg (x.map ι)) t).Halted) :
    ((tm.alphabetReduce ι b).runFrom ((tm.alphabetReduce ι b).initCfg x) (3 * w * t)).Halted ∧
      ((tm.alphabetReduce ι b).runFrom ((tm.alphabetReduce ι b).initCfg x) (3 * w * t)).output =
        (tm.runFrom (tm.initCfg (x.map ι)) t).output.filterMap (Function.partialInv ι) := by
  rcases sim_runFrom (Or.inl (represents_init (tm := tm) (b := b))) t with hR | ⟨-, hs', hout⟩
  · refine ⟨?_, hR.output⟩
    rw [Cfg.Halted, hR.state, hhalt]
    rfl
  · exact ⟨hs', hout⟩

/-! ### Width one

Width one is the boundary of the round. A continuing round has no write phase and moves in its
remaining two steps; a halting round stops at its first step. The machine `leftThenHalt` moves its
work head left, then halts emitting `true`. Under the identity block code of width one, the
simulator's work head crosses the origin to `-1` in the first round of `3` steps, and the simulator
halts at the next step, the first of the second round, with output `[true]`; like every decision
step, that step also moves the work head left, to `-2`. -/

/-- Moves its work head left, then halts emitting `true`. -/
private def leftThenHalt : MultiTapeTM 1 Bool Bool :=
  ofTr false fun q _ _ => if q then ⟨.zero, fun _ => (none, .zero), some true, none⟩
    else ⟨.zero, fun _ => (none, .neg), none, some true⟩

/-- The identity block code of width one. -/
private def idCode : BlockCode Bool 1 := ⟨fun a _ => a, rfl, fun _ _ h => congrFun h 0⟩

private example :
    let M := leftThenHalt.alphabetReduce (.refl Bool) idCode
    (M.runFrom (M.initCfg []) 3).state = some (.read true 0 emptyBuf) ∧
      (M.runFrom (M.initCfg []) 3).workTapePos 0 = -1 ∧
      (M.runFrom (M.initCfg []) 3).output = [] ∧
      (M.runFrom (M.initCfg []) 4).state = none ∧
      (M.runFrom (M.initCfg []) 4).workTapePos 0 = -2 ∧
      (M.runFrom (M.initCfg []) 4).output = [true] := by
  intro M
  have hι : Function.partialInv (Function.Embedding.refl Bool) true = some true :=
    Function.partialInv_left (Function.Embedding.refl Bool).injective true
  have h1 : M.runFrom (M.initCfg []) 1 =
      ⟨some (.move true 0 fun _ => .neg), 1, fun _ _ => none, fun _ => -1, []⟩ := by
    rw [runFrom_one, step_of_state rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => funext fun z => ?_) (funext fun i => ?_) ?_ <;>
      simp [M, alphabetReduce, transition, leftThenHalt, afterWrite, writeCell, Cfg.init]
  have h2 : M.runFrom (M.initCfg []) 2 =
      ⟨some (.move true 1 fun _ => .neg), 1, fun _ _ => none, fun _ => -1, []⟩ := by
    rw [runFrom_succ, h1, step_of_state rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => funext fun z => ?_) (funext fun i => ?_) ?_ <;>
      simp [M, alphabetReduce, transition, moveStep]
  have h3 : M.runFrom (M.initCfg []) 3 =
      ⟨some (.read true 0 emptyBuf), 1, fun _ _ => none, fun _ => -1, []⟩ := by
    rw [runFrom_succ, h2, step_of_state rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => funext fun z => ?_) (funext fun i => ?_) ?_ <;>
      simp [M, alphabetReduce, transition, moveStep]
  have h4 : M.runFrom (M.initCfg []) 4 =
      ⟨none, 1, fun _ _ => none, fun _ => -2, [true]⟩ := by
    rw [runFrom_succ, h3, step_of_state rfl]
    refine Cfg.ext ?_ ?_ (funext fun i => funext fun z => ?_) (funext fun i => ?_) ?_ <;>
      simp [M, alphabetReduce, transition, leftThenHalt, writeCell, hι]
  rw [h3, h4]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end MultiTapeTM

end Turing
