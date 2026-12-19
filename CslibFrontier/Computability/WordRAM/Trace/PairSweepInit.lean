/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweep
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# The native graph pair sweep initializes its own indexed table

The startup loop writes the original output incidence of each wire. The ordered
consumer sweep then replaces each table cell with the newest junction's onward
incidence and writes the pair endpoints. Both phases form one fixed native program.

* `Initialize.memory`: the startup writes the exact table and preserves all other memory.
* `initializedCode_pairs_terminal`: the complete pair generator takes
  `6 * wireCount + 21 * count + 4` ticks and produces the final wire table and indexed pairs.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.Initialize

private abbrev ptr : Fin 6 := 0
private abbrev slot : Fin 6 := 1
private abbrev left : Fin 6 := 2
private abbrev three : Fin 6 := 3
private abbrev one : Fin 6 := 4
private abbrev zero : Fin 6 := 5

private def body : Code .exact 6 :=
  .seq (.op (.store ptr slot)) <|
    .seq (.op (.exactBin .add ptr ptr one)) <|
      .seq (.op (.exactBin .add slot slot three)) (.op (.exactBin .sub left left one))

/-- The fixed native loop installs the initial output incidence of each original wire. -/
def code : Code .exact 6 := .loop (.lt zero left) body

/-- Set the pointer and count, with the first output incidence at raw position two. -/
def initial (base count : ℕ) (m : ℕ → ℕ) : Data 6 := ⟨![base, 2, count, 3, 1, 0], m⟩

private def step (x : Data 6) : Data 6 :=
  (((x.write (x.regs ptr) (x.regs slot)).set ptr (x.regs ptr + 1)).set
    slot (x.regs slot + 3)).set left (x.regs left - 1)

private theorem body_exec (w : ℕ) (x : Data 6) (h₁ : x.regs one = 1) (h₃ : x.regs three = 3)
    (hp : Fits w (x.regs ptr + 1)) (hs : Fits w (x.regs slot + 3))
    (hc : Fits w (x.regs left)) (hl : 0 < x.regs left) : Exec w body x (step x) 4 := by
  wram_exec [body, h₁, h₃, hp, hs, hl]
  rfl

/-- Native state after installing the stated prefix of output incidences. -/
def afterCells : ℕ → Data 6 → Data 6
  | 0, x => x
  | k + 1, x => step (afterCells k x)

private theorem step_regs (x : Data 6) :
    (step x).regs ptr = x.regs ptr + 1 ∧
    (step x).regs slot = x.regs slot + 3 ∧
    (step x).regs left = x.regs left - 1 ∧
    (step x).regs three = x.regs three ∧
    (step x).regs one = x.regs one ∧
    (step x).regs zero = x.regs zero := by
  wram_simp [step]

private theorem regs_after (base count : ℕ) (m : ℕ → ℕ) (k : ℕ) :
    (afterCells k (initial base count m)).regs ptr = base + k ∧
    (afterCells k (initial base count m)).regs slot = 3 * k + 2 ∧
    (afterCells k (initial base count m)).regs left = count - k ∧
    (afterCells k (initial base count m)).regs three = 3 ∧
    (afterCells k (initial base count m)).regs one = 1 ∧
    (afterCells k (initial base count m)).regs zero = 0 := by
  induction k with
  | zero => simp [afterCells, initial, ptr, slot, left, three, one, zero]
  | succ k ih =>
    have hs := step_regs (afterCells k (initial base count m))
    simp only [afterCells]
    grind

/-- The startup table takes exactly six ticks per initialized wire and two ticks to finish. -/
theorem code_exec (w base count : ℕ) (m : ℕ → ℕ)
    (hbase : Fits w (base + count)) (hslots : Fits w (3 * count + 2)) :
    Exec w code (initial base count m) (afterCells count (initial base count m))
      (6 * count + 2) := by
  rw [Nat.mul_comm 6 count]
  refine Exec.loop (fun k => afterCells k (initial base count m)) count 4 ?_ ?_ ?_
  · intro i hi
    have h := regs_after base count m i
    simp [Cond.Holds, h, hi]
  · have h := regs_after base count m count
    simp [Cond.Holds, h]
  · intro i hi
    obtain ⟨hp, hs, hc, h₃, h₁, _⟩ := regs_after base count m i
    exact body_exec w _ h₁ h₃ (by fits) (by fits) (by fits) (by omega)

private theorem memory_after (base count : ℕ) (m : ℕ → ℕ) (k a : ℕ) :
    (afterCells k (initial base count m)).mem a =
      if base ≤ a ∧ a < base + k then 3 * (a - base) + 2 else m a := by
  induction k with
  | zero => simp [afterCells, initial]
  | succ k ih =>
    obtain ⟨hp, hs, _, _, _, _⟩ := regs_after base count m k
    simp only [afterCells, step, Data.set_mem, Data.write_mem, hp, hs]
    by_cases h : a = base + k
    · simp_all
    · rw [Function.update_of_ne h, ih]
      grind

/-- The native initializer installs every indexed output slot and preserves all other memory. -/
@[scoped grind =]
theorem memory (base count : ℕ) (m : ℕ → ℕ) (a : ℕ) :
    (afterCells count (initial base count m)).mem a =
      if base ≤ a ∧ a < base + count then 3 * (a - base) + 2 else m a :=
  memory_after base count m count a

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.Initialize

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open scoped Initialize

/-- The first six registers are used to initialize the wire table. -/
abbrev initBank : Fin 6 ↪ Fin 16 := Fin.castAddEmb 10

/-- The other ten registers retain the ordered consumer sweep state. -/
abbrev sweepBank : Fin 10 ↪ Fin 16 := Fin.natAddEmb 6

/-- Initialize the upstream table and emit all raw pairs in one fixed native program. -/
def initializedCode : Code .exact 16 :=
  .seq (Initialize.code.rename initBank) (code.rename sweepBank)

/-- Place all saved arguments in their separate native register banks. -/
def initializedData (L : Layout) (m : ℕ → ℕ) : Data 16 :=
  ⟨Fin.append (Initialize.initial L.tableBase L.wireCount m).regs (initial L m).regs, m⟩

/-- Loading the sweep registers leaves the supplied memory unchanged. -/
@[simp]
theorem initializedData_mem (L : Layout) (m : ℕ → ℕ) : (initializedData L m).mem = m := by rfl

private theorem initializedData_init (L : Layout) (m : ℕ → ℕ) :
    (initializedData L m).comap initBank = Initialize.initial L.tableBase L.wireCount m := by
  ext i : 2
  · simp [initializedData, initBank, Fin.castAddEmb]
  · rfl

private theorem initializedData_sweep (L : Layout) (m : ℕ → ℕ) :
    (initializedData L m).comap sweepBank = initial L m := by
  ext i : 2
  · exact Fin.append_right _ _ i
  · rfl

private theorem upstream_congr (L : Layout) (m m' : ℕ → ℕ) (hsep : L.Separated)
    (hs : ∀ a < L.tableBase, m' a = m a) (wire k : ℕ) (hk : k ≤ L.count) :
    upstream L m' wire k = upstream L m wire k := by
  induction k with
  | zero => rfl
  | succ k ih => grind

private theorem pairWords_congr (L : Layout) (m m' : ℕ → ℕ) (hsep : L.Separated)
    (hs : ∀ a < L.tableBase, m' a = m a) (k : ℕ) (hk : k < L.count) (j : Fin 4) :
    pairWords L m' k j = pairWords L m k j := by
  simp only [pairWords, hs (L.useBase + 2 * k) (by grind), hs (L.useBase + 2 * k + 1) (by grind),
    upstream_congr L m m' hsep hs _ k hk.le]

/-- The final upstream table records one raw endpoint for each original wire. -/
@[expose] def TerminalTable (L : Layout) (source mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin L.wireCount, mem (L.tableBase + i.val) = upstream L source i.val L.count

/-- The native graph-pair phase initializes and writes the final upstream table in
the same linear pass that emits the original pairs. -/
theorem initializedCode_pairs_terminal (w : ℕ) (L : Layout) (m : ℕ → ℕ) (hsep : L.Separated)
    (hfit : Fits w (L.endBound + 2))
    (hwires : ∀ k < L.count, m (L.useBase + 2 * k) < L.wireCount) :
    ∃ result : Data 16, Exec w initializedCode (initializedData L m) result
      (6 * L.wireCount + 21 * L.count + 4) ∧
      (∀ a < L.tableBase, result.mem a = m a) ∧
      TerminalTable L m result.mem ∧
      ∀ (i : Fin L.count) (j : Fin 4),
        result.mem (L.pairBase + 4 * i.val + j.val) = pairWords L m i.val j := by
  let x := initializedData L m
  let a := Initialize.afterCells L.wireCount (Initialize.initial L.tableBase L.wireCount m)
  let y := a.extend initBank x
  let b := afterUses L.count (initial L y.mem)
  have ha : Exec w Initialize.code (x.comap initBank) a (6 * L.wireCount + 2) := by
    rw [initializedData_init]
    exact Initialize.code_exec w L.tableBase L.wireCount m
      (hfit.of_le (by grind)) (hfit.of_le (by grind))
  have hy : y.comap sweepBank = initial L y.mem := by
    ext j : 2
    · rw [Data.comap_regs]
      change Function.extend initBank a.regs x.regs (sweepBank j) = _
      rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => Fin.castAdd_ne_natAdd i j hi]
      exact congrArg (fun q : Data 10 => q.regs j) (initializedData_sweep L m)
    · rfl
  have hs (p : ℕ) (hp : p < L.tableBase) : y.mem p = m p := by
    change a.mem p = m p
    grind
  have htab (j : ℕ) (hj : j < L.wireCount) : y.mem (L.tableBase + j) = 3 * j + 2 := by
    change a.mem (L.tableBase + j) = _
    grind
  have hwires' (k : ℕ) (hk : k < L.count) : y.mem (L.useBase + 2 * k) < L.wireCount := by
    rw [hs _ (by grind)]
    exact hwires k hk
  have hb : Exec w code (y.comap sweepBank) b (21 * L.count + 2) :=
    hy.symm ▸ code_exec w L y.mem hsep (by fits) hwires'
  refine ⟨b.extend sweepBank y, ?_, fun p hp => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [show 6 * L.wireCount + 21 * L.count + 4 =
      (6 * L.wireCount + 2) + (21 * L.count + 2) by omega]
    exact (ha.rename initBank.injective).seq (hb.rename sweepBank.injective)
  · exact (prefix_source L y.mem hsep L.count p hp).trans (hs p hp)
  · exact (prefix_upstream L y.mem hsep htab i.val i.isLt L.count le_rfl).trans
      (upstream_congr L m y.mem hsep hs i.val L.count le_rfl)
  · exact (final_pairs L y.mem hsep hwires' htab i j).trans
      (pairWords_congr L m y.mem hsep hs _ i.isLt _)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
