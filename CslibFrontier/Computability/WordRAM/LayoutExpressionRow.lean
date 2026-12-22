/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpression
public import CslibFrontier.Computability.WordRAM.RegisterRow
import CslibFrontier.Computability.WordRAM.LayoutSpecialization
import CslibFrontier.Computability.WordRAM.RegisterDispatch
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Write a complete row of computed public register values

Each column uses the same scratch bank. Only the scalar inputs, the destination address and
the unit increment are needed at entry. The running time depends on the fixed expression list.

## Main results

* `exec` verifies the row program given a bound on all intermediate results.
* `exists_output_writer` dispatches on the zero inputs and specializes each expression
  so that fitting just the output values and final destination suffices.
-/

public section

namespace Cslib.WordRAM.LayoutExpression.Row

open RegisterRow

variable {n m : ℕ}

/-- Maximum scratch register requirement over the row. -/
@[expose] def space (row : List (Expr n)) := (row.map Expr.cells).foldr max 0

/-- Expression costs plus two instructions per column and one final copy. -/
@[expose] def time : List (Expr n) → ℕ
  | [] => 1
  | e :: es => e.time + 2 + time es

/-- Largest intermediate result when evaluating the entire row. -/
@[expose] def peak (env : Fin n → ℕ) (row : List (Expr n)) := (row.map (Expr.peak env)).foldr max 0

private abbrev src (i : Fin n) : Fin ((n + m) + 2) := (i.castAdd m).castAdd 2

private abbrev tmp {k : ℕ} (h : k ≤ m) (i : Fin k) : Fin ((n + m) + 2) :=
  (Fin.natAdd n (i.castLE h)).castAdd 2

/-- Compute and immediately store each column, reusing the temporary bank. -/
def program : (row : List (Expr n)) → space row ≤ m → Code .exact ((n + m) + 2)
  | [], _ => .op (.copy dest dest)
  | e :: es, room =>
    let left := (Nat.le_max_left e.cells (space es)).trans room
    let rest := (Nat.le_max_right e.cells (space es)).trans room
    .seq (.seq (e.compile src (tmp left)) (RegisterRow.store (Fin.natAdd n
      (e.result.castLE left)))) (program es rest)

/-- Load the input bank, zero the workspace and set the destination and unit stride. -/
@[expose] def initial (env : Fin n → ℕ) (m dst : ℕ) (mem : ℕ → ℕ) : Data ((n + m) + 2) :=
  ⟨Fin.append (Fin.append env (fun _ : Fin m => 0)) ![dst, 1], mem⟩

private theorem run {w : ℕ} (env : Fin n → ℕ) (row : List (Expr n)) (enough : space row ≤ m)
    (dst : ℕ) (x : Data ((n + m) + 2)) (reads : ∀ i, x.regs (src i) = env i)
    (address : x.regs dest = dst) (unit : x.regs one = 1) (maxValue : Fits w (peak env row))
    (cap : Fits w (dst + row.length)) :
    ∃ y, ExecWithin w (program row enough) x y (time row) ∧
      y.mem = ScratchInput.installPrefix x.mem ((row.map (Expr.eval env)).getD · 0) dst
        row.length := by
  induction row generalizing x dst with
  | nil => exact ⟨x, ExecWithin.copy_self, (ScratchInput.installPrefix_zero ..).symm⟩
  | cons e es ih =>
    let le₁ := (Nat.le_max_left e.cells (space es)).trans enough
    let le₂ := (Nat.le_max_right e.cells (space es)).trans enough
    have inj : Function.Injective (@tmp n m e.cells le₁) :=
      (Fin.castAdd_injective _ 2).comp ((Fin.natAdd_injective _ n).comp (Fin.castLE_injective le₁))
    have disjoint (i : Fin n) (q : Fin e.cells) : tmp le₁ q ≠ @src n m i :=
      fun h => Fin.castAdd_ne_natAdd i (q.castLE le₁) ((Fin.castAdd_injective _ 2) h.symm)
    obtain ⟨y, compute, computed, mem, frame⟩ := e.compile_exec env src (tmp le₁) inj disjoint
      x reads (maxValue.of_le (Nat.le_max_left ..))
    have outside (i : Fin 2) : y.regs (Fin.natAdd (n + m) i) = x.regs (Fin.natAdd (n + m) i) :=
      frame _ fun q => Fin.castAdd_ne_natAdd (Fin.natAdd n (q.castLE le₁)) i
    have ptr : y.regs dest = dst := (outside 0).trans address
    have oneAt := (outside 1).trans unit
    obtain ⟨z, store, written, kept, next, zUnit⟩ :=
      RegisterRow.store_exec (Fin.natAdd n (e.result.castLE le₁)) y oneAt
        (cap.of_le (by simp [ptr]))
    change y.regs ((Fin.natAdd n (e.result.castLE le₁)).castAdd 2) = e.eval env at computed
    rw [ptr, computed, mem] at written
    rw [ptr] at next
    have zReads (i : Fin n) : z.regs (src i) = env i :=
      (kept _).trans ((frame _ (disjoint i)).trans (reads i))
    obtain ⟨u, rest, data⟩ := ih le₂ (dst + 1) z zReads next zUnit
      (maxValue.of_le (Nat.le_max_right ..)) (cap.of_le (by simp [Nat.add_assoc, Nat.add_comm 1]))
    refine ⟨u, (compute.seq store.within).seq rest, data.trans ?_⟩
    rw [written]
    simpa only [List.length_map, List.map_cons, List.length_cons] using
      ScratchInput.installPrefix_cons x.mem dst (e.eval env) (es.map (Expr.eval env))

/-- The output slice contains the row in order, with all other memory unchanged. -/
theorem exec {w : ℕ} (env : Fin n → ℕ) (row : List (Expr n)) (dst : ℕ) (mem : ℕ → ℕ)
    (values : Fits w (peak env row)) (room : Fits w (dst + row.length)) :
    ∃ y, ExecWithin w (program row le_rfl) (initial env (space row) dst mem) y (time row) ∧
      y.mem = ScratchInput.installPrefix mem ((row.map (Expr.eval env)).getD · 0) dst
        row.length := by
  apply run env row le_rfl dst (initial env (space row) dst mem) _ _ _ values room
  · intro i
    simp only [initial, src, Fin.append_left]
  · exact Fin.append_right ..
  · exact Fin.append_right ..

private theorem literals_space_le (xs : List ℕ) : Row.space (xs.map (Expr.lit (n := 0))) ≤ 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih => exact max_le le_rfl ih

/-- Write a fixed list of words using one temporary register, a pointer and unit stride. -/
def literals (xs : List ℕ) : Code .exact 3 :=
  program _ (literals_space_le xs)

/-- Store the words in order at a runtime address, leaving all other memory unchanged. -/
theorem literals_exec {w : ℕ} (xs : List ℕ) (base : ℕ) (mem : ℕ → ℕ)
    (room : Fits w (base + xs.length)) (values : ∀ a ∈ xs, Fits w a) :
    ∃ y, ExecWithin w (literals xs) (initial Fin.elim0 1 base mem) y (3 * xs.length + 1) ∧
      y.mem = ScratchInput.installPrefix mem (xs.getD · 0) base xs.length := by
  have peak : Fits w (Row.peak Fin.elim0 (xs.map Expr.lit)) := by
    clear room
    induction xs with
    | nil => exact Nat.two_pow_pos _
    | cons a xs ih =>
      exact max_lt (values a List.mem_cons_self)
        (ih fun b hb => values b (List.mem_cons_of_mem _ hb))
  have clock : Row.time (xs.map (Expr.lit (n := 0))) = 3 * xs.length + 1 := by
    clear room values peak
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons, Row.time, Expr.time, ih, List.length_cons]
      omega
  have go := run Fin.elim0 _ (literals_space_le xs) base (initial Fin.elim0 1 base mem)
    (fun i => Fin.elim0 i) rfl rfl peak
    (by simpa using room)
  have read : (xs.map Expr.lit).map (Expr.eval (n := 0) Fin.elim0) = xs := by
    rw [List.map_map]
    exact List.map_id _
  simpa only [clock, read, List.length_map, initial, literals] using go

/-- Generate an entire row from the public inputs with word-fit checks on its outputs alone. -/
theorem exists_output_writer (row : List (Expr n)) :
    ∃ (scratch ticks : ℕ) (p : Code .exact ((n + scratch) + 2)),
      ∀ (env : Fin n → ℕ) dst (mem : ℕ → ℕ) w, (∀ e ∈ row, Fits w (e.eval env)) →
        Fits w (dst + row.length) →
        ∃ y, ExecWithin w p (initial env scratch dst mem) y ticks ∧
          y.mem = ScratchInput.installPrefix mem ((row.map (Expr.eval env)).getD · 0) dst
            row.length := by
  classical
  let rows (mask : Fin n → Bool) := row.map (Expr.specialize mask)
  let m := Finset.univ.sup (fun b => space (rows b)) + 1
  have enough (b) : space (rows b) ≤ m :=
    (Finset.le_sup (f := fun c => space (rows c)) (Finset.mem_univ b)).trans (Nat.le_succ _)
  let t := Finset.univ.sup (fun b => time (rows b))
  let zero : Fin ((n + m) + 2) := (Fin.natAdd n (⟨0, Nat.zero_lt_succ _⟩ : Fin m)).castAdd 2
  let kernel (b) := program (rows b) (enough b)
  refine ⟨m, t + 2 * n, dispatch zero src kernel, ?_⟩
  intro env dst mem w fits cap
  let x := initial env m dst mem
  let mask (i) := decide (env i = 0)
  have matchesInput (i) : mask i = true ↔ env i = 0 := decide_eq_true_iff
  have reads (i) : x.regs (src i) = env i := by simp [x, initial, src, Fin.append_left]
  have vals : (rows mask).map (Expr.eval env) = row.map (Expr.eval env) := by
    simp only [rows, List.map_map]
    exact List.map_congr_left (fun e _ => (Expr.specialize_spec matchesInput e).1)
  have peakFit (es : List (Expr n)) (enoughWords : ∀ e ∈ es, Fits w (e.eval env)) :
      Fits w (peak env (es.map (Expr.specialize mask))) := by
    induction es with
    | nil => exact Nat.two_pow_pos _
    | cons e es ih =>
      change max ((e.specialize mask).peak env) _ < _
      rw [(Expr.specialize_spec matchesInput e).2]
      exact max_lt (enoughWords e (by simp))
        (ih (fun a ha => enoughWords a (List.mem_cons_of_mem _ ha)))
  have len : (rows mask).length = row.length := List.length_map _
  obtain ⟨y, go, data⟩ := run env (rows mask) (enough mask) dst x reads
    (Fin.append_right ..) (Fin.append_right ..) (peakFit row fits) (len.symm ▸ cap)
  have selected := dispatch_exec zero src kernel mask (x := x)
    (show x.regs zero = 0 by simp [x, initial, zero, Fin.append_left, Fin.append_right])
    (fun i => by simpa only [reads] using matchesInput i)
    (go.mono (Finset.le_sup (f := fun b => time (rows b)) (Finset.mem_univ mask)))
  exact ⟨y, selected, by simpa only [vals, len, x, initial] using data⟩

end Cslib.WordRAM.LayoutExpression.Row
