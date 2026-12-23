/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowSignals
public import CslibFrontier.Computability.WordRAM.PackedFieldScan
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Exact native successor-column comparison

A fixed private word-RAM bank checks one status, value, or register position
against the chronological datapath. It covers running steps, control and memory
instructions and canonical terminal rows. Comparison uses the same truncated
input words as the public Boolean circuit on every guessed row.

## Main results

* `exec_column` relates the native test to the Boolean circuit on truncated inputs.
* `FromRow.exec` reads the claimed word from memory before testing it.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Successor

open RowAdjacency Circuits Circuits.Boolean

private abbrev mode : Fin 22 := 0
private abbrev first : Fin 22 := 1
private abbrev second : Fin 22 := 2
private abbrev third : Fin 22 := 3
private abbrev lane : Fin 22 := 4
private abbrev pc : Fin 22 := 5
private abbrev old : Fin 22 := 6
private abbrev alu : Fin 22 := 7
private abbrev fault : Fin 22 := 8
private abbrev guess : Fin 22 := 9
private abbrev arity : Fin 22 := 10
private abbrev zero : Fin 22 := 11
private abbrev one : Fin 22 := 12
private abbrev two : Fin 22 := 13
private abbrev three : Fin 22 := 14
private abbrev four : Fin 22 := 15
private abbrev five : Fin 22 := 16
private abbrev six : Fin 22 := 17
private abbrev seven : Fin 22 := 18
private abbrev thirteen : Fin 22 := 19

/-- One when the selected successor column agrees. -/
abbrev verdict : Fin 22 := 20

private abbrev tmp : Fin 22 := 21

private def select (status : ℕ) (p r : Fin 22) : Code .exact 22 :=
  .branch (.eq lane zero) (.op (.const verdict status))
    (.branch (.eq lane one) (.op (.copy verdict p)) (.op (.copy verdict r)))

private def advance (r : Fin 22) : Code .exact 22 :=
  .seq (.op (.exactBin .add tmp pc one)) (select 0 tmp r)

private def setReg (r : Fin 22) : Code .exact 22 :=
  .branch (.lt first arity)
    (.seq (.op (.exactBin .add tmp first two)) (.branch (.eq lane tmp) (advance r) (advance old)))
    (select 3 zero zero)

private def low : Code .exact 22 :=
  .branch (.eq mode one) (.branch (.eq fault one) (select 2 zero zero) (advance alu)) <|
  .branch (.eq mode two) (select 2 zero zero) <|
  .branch (.eq mode three) (advance old) <|
  .branch (.eq mode four) (select 1 first zero) <|
  .branch (.eq mode five) (select 0 first old) (select 3 zero zero)

private def high : Code .exact 22 :=
  .branch (.eq mode six) (setReg third) <|
  .branch (.eq mode seven) (setReg second) <|
  .branch (.lt mode thirteen) (advance old) (select 3 zero zero)

private def propose : Code .exact 22 := .branch (.lt mode six) low high

private def compare : Code .exact 22 :=
  .branch (.eq verdict guess) (.op (.const verdict 1)) (.op (.const verdict 0))

/-- The program computes the expected word and replaces it by the comparison bit. -/
def code : Code .exact 22 := .seq propose compare

/-- The canonical ten comparison inputs plus immutable control constants. -/
@[expose] def initial (r : ℕ) (v : Fin 10 → ℕ) (mem : ℕ → ℕ) : Data 22 :=
  ⟨fun j => Fin.addCases v ![r, 0, 1, 2, 3, 4, 5, 6, 7, 13, 0, 0] j, mem⟩

/-- All comparison work registers may be dirty; only the inputs and constants are live. -/
@[expose] def Ready (r : ℕ) (v : Fin 10 → ℕ) (x : Data 22) : Prop :=
  ∀ j : Fin 22, j.val < 20 → x.regs j = (initial r v x.mem).regs j

/-- The scalar successor word on the input buses of the comparator. -/
@[expose] def expected (r : ℕ) (v : Fin 10 → ℕ) : ℕ :=
  cell r (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)

private theorem Ready.regs {r : ℕ} {v : Fin 10 → ℕ} {x : Data 22} (h : Ready r v x)
    (j : Fin 22) (hj : j.val < 20) :
    x.regs j = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9,
      r, 0, 1, 2, 3, 4, 5, 6, 7, 13, 0, 0] j := by
  rw [h j hj]
  fin_cases j <;> rfl

private theorem low_exec {m r : ℕ} (v : Fin 10 → ℕ) (x : Data 22)
    (H : Ready r v x) (hlt : v 0 < 6) (hp : Fits m (v 5 + 1)) (wide : Fits m 3) :
    ∃ y, ExecWithin m low x y 17 ∧ y.mem = x.mem ∧ y.regs verdict = expected r v := by
  have hf (n : ℕ) (h : n ≤ 3) : Fits m n := wide.of_le h
  have beyond (n : ℕ) (h : 6 ≤ n) : v 0 ≠ n := by omega
  have lowRange : ¬ (8 ≤ v 0 ∧ v 0 ≤ 12) := by omega
  wram_exec (disch := first | decide | fits | omega) [low, advance, select, H.regs,
    Matrix.cons_val, hp, hf, mode, first, lane, pc, old, alu, fault, zero, one, two, three,
    four, five]
  all_goals
    wram_simp
    clear H hf
    simp_all [expected, RowAdjacency.cell]

private theorem high_exec {m r : ℕ} (v : Fin 10 → ℕ) (x : Data 22)
    (H : Ready r v x) (hle : 6 ≤ v 0) (hp : Fits m (v 5 + 1))
    (hAdd : v 1 < r → Fits m (v 1 + 2)) (wide : Fits m 3) :
    ∃ y, ExecWithin m high x y 19 ∧ y.mem = x.mem ∧ y.regs verdict = expected r v := by
  have hf (n : ℕ) (h : n ≤ 3) : Fits m n := wide.of_le h
  have below (n : ℕ) (h : n < 6) : v 0 ≠ n := by omega
  wram_exec (disch := first | decide | fits | omega) [high, setReg, advance, select, H.regs,
    Matrix.cons_val, hp, hf, hAdd, mode, first, second, third, lane, pc, old, arity,
    zero, one, two, six, seven, thirteen]
  all_goals
    wram_simp
    clear H hf hAdd
    simp_all [expected, RowAdjacency.cell]
  all_goals omega

/-- The native verdict is exactly the scalar successor comparison. -/
theorem exec_from {m r : ℕ} (v : Fin 10 → ℕ) (x : Data 22) (H : Ready r v x)
    (hp : Fits m (v 5 + 1)) (hAdd : v 1 < r → Fits m (v 1 + 2)) (wide : Fits m 3) :
    ∃ y, ExecWithin m code x y 24 ∧ y.mem = x.mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ expected r v = v 9) := by
  have hm : x.regs mode = v 0 := H mode (by decide)
  have h6 : x.regs six = 6 := H six (by decide)
  obtain ⟨a, ha, ham, hav⟩ : ∃ y, ExecWithin m propose x y 21 ∧ y.mem = x.mem ∧
      y.regs verdict = expected r v := by
    by_cases h : v 0 < 6
    · obtain ⟨y, hy, hmem, hw⟩ := low_exec v x H h hp wide
      exact ⟨y, (ExecWithin.branch_pos (by simpa only [Cond.Holds, hm, h6] using h) hy).mono
        (by decide), hmem, hw⟩
    · obtain ⟨y, hy, hmem, hw⟩ := high_exec v x H (Nat.le_of_not_gt h) hp hAdd wide
      exact ⟨y, ExecWithin.branch_neg (by simpa only [Cond.Holds, hm, h6] using h) hy, hmem, hw⟩
  have hg : a.regs guess = v 9 := (ha.regs_eq (by decide)).trans (H guess (by decide))
  refine WP.exists_execWithin (WP.seq (WP.of_execWithin ha ?_))
  wram_exec [compare, hav, hg, wide.of_le (by decide : 1 ≤ 3), fits_zero m] <;> simp_all

/-- On the same truncated ten words as the Boolean comparator, the native
verdict equals the comparator output on any guessed column. -/
theorem exec_column {m r k : ℕ} (f : RowAdjacency.Family) (z : Signals r)
    (c : Column r) (claimed : Fin (2 ^ k)) (mem : ℕ → ℕ)
    (hk : Fits m (2 ^ k)) (wide : Fits m 3) :
    let row := input z.action z.current z.arithmetic z.fault c claimed.val
    let v := fun i => row i % 2 ^ k
    ∃ y, ExecWithin m code (initial r v mem) y 24 ∧ y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔
        (f.circuitry r k).eval interpretation (encode k row) 0 = true) := by
  intro row v
  have fit (i : Fin 10) : Fits k (v i) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hAdd : Fits m (v 1 + 2) := by
    have h := fit 1
    have hpow := Nat.pow_le_pow_right Nat.zero_lt_two
      (show k + 1 ≤ m from (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hk)
    rw [pow_succ] at hpow
    unfold Fits at *
    omega
  have same : encode k row = encode k v := by
    simp only [encode, word, v, Fin.ofNat, Nat.mod_mod]
  obtain ⟨y, hy, hyMem, hyBit, hyVal⟩ :=
    exec_from v (initial r v mem) (fun _ _ => rfl) (hk.of_le (fit 5)) (fun _ => hAdd) wide
  refine ⟨y, hy, hyMem, hyBit, hyVal.trans ?_⟩
  rw [same, f.check_iff r k v fit]
  rfl

namespace FromRow

private abbrev reader : Fin 8 → Fin 30 := Fin.castAdd 22
private abbrev validate : Fin 22 → Fin 30 := Fin.natAdd 8

private def move : Code .exact 30 :=
  .op (.copy (validate guess) (reader PackedFieldScan.value))

/-- Read the actual claimed word and check it against the successor datapath. -/
def code : Code .exact 30 := .seq (PackedFieldScan.code.rename reader) <|
  .seq move (Successor.code.rename validate)

/-- The input buses except the comparison word are available before the read. -/
@[expose] def initial (r k atWord : ℕ) (v : Fin 10 → ℕ) (mem : ℕ → ℕ) : Data 30 :=
  (PackedFieldScan.initial atWord k mem).banks (Successor.initial r v mem).regs

/-- The verdict register in the successor bank. -/
abbrev verdict : Fin 30 := Fin.natAdd 8 Successor.verdict

private theorem update_guess (r : ℕ) (v : Fin 10 → ℕ) (value : ℕ) (mem : ℕ → ℕ) :
    (Successor.initial r v mem).set guess value =
      Successor.initial r (Function.update v 9 value) mem := by
  refine Data.ext (funext fun j => ?_) rfl
  refine Fin.addCases (m := 10) (n := 12) (fun i => ?_) (fun i => ?_) j
  · by_cases hi : i = 9
    · subst i; rfl
    · have hne : Fin.castAdd 12 i ≠ guess := (Fin.castAdd_injective 10 12).ne hi
      simp only [Data.set_regs, Function.update_of_ne hne, Successor.initial,
        Fin.addCases_left, Function.update_of_ne hi]
  · have hne : Fin.natAdd 10 i ≠ guess := (Fin.castAdd_ne_natAdd (9 : Fin 10) i).symm
    simp only [Data.set_regs, Function.update_of_ne hne, Successor.initial, Fin.addCases_right]

private theorem update_input {r k : ℕ} (z : Signals r) (column : Column r) (n : ℕ) :
    Function.update (fun i => input z.action z.current z.arithmetic z.fault column 0 i % 2 ^ k)
      9 (n % 2 ^ k) =
        (fun i => input z.action z.current z.arithmetic z.fault column n i % 2 ^ k) := by
  funext j
  fin_cases j <;> simp [input]

/-- The native word read supplies exactly the last input bus of the column comparator. -/
theorem exec {m r k : ℕ} (f : RowAdjacency.Family) (z : Signals r) (column : Column r)
    (atWord : ℕ) (mem : ℕ → ℕ) (hk : Fits m (2 ^ k))
    (wide : Fits m 3) (address : Fits m (atWord + k)) :
    let v := fun i => input z.action z.current z.arithmetic z.fault column 0 i % 2 ^ k
    let claim := BitString.equivFin k (PackedFieldScan.bits mem atWord k)
    ∃ y, ExecWithin m code (initial r k atWord v mem) y (11 * k + 27) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        (f.circuitry r k).eval interpretation
          (encode k (input z.action z.current z.arithmetic z.fault column claim.val)) 0 =
            true) := by
  intro v claim
  have width : k ≤ m := ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hk).le
  obtain ⟨a, ha, ham, hVal, _⟩ := PackedFieldScan.exec atWord k mem address width
  let b := a.banks (Successor.initial r v mem).regs
  have runB := ha.banks_left (Successor.initial r v mem).regs
  let c := b.set (validate guess) (b.regs (reader PackedFieldScan.value))
  have runC : ExecWithin m move b c 1 := ExecWithin.copy
  have hBank : b.comap validate = Successor.initial r v mem :=
    Data.ext (funext fun j => by
      simp only [b, Data.banks, Data.comap_regs, Fin.addCases_right]) ham
  have hRead : c.comap validate = Successor.initial r
      (fun i => input z.action z.current z.arithmetic z.fault column claim.val i % 2 ^ k) mem := by
    dsimp only [c]
    rw [Data.comap_set (Fin.natAdd_injective 22 8), hBank,
      show b.regs (reader PackedFieldScan.value) = claim.val from by
        simpa only [b, Data.banks, Fin.addCases_left] using hVal, update_guess]
    simpa only [v, Nat.mod_eq_of_lt claim.isLt] using
      congrArg (Successor.initial r · mem) (update_input (k := k) z column claim.val)
  have hcol := exec_column f z column claim mem hk wide
  dsimp only at hcol
  obtain ⟨y, runY, ⟨hdm, hdb, hdv⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 22 8)
    (hRead.symm ▸ hcol)
  exact ⟨y, (runB.seq (runC.seq runY)).mono (by omega), hdm, hdb, hdv⟩

end FromRow

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Successor
