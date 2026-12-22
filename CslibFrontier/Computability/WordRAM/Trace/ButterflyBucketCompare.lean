/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBatcher
public import CslibFrontier.Computability.WordRAM.RegisterBanks
public import Mathlib.Order.PiLex
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Native lexicographic comparison of physical Batcher keys

A fixed reverse scan compares two address/time keys on word-addressed bit
buffers. A more significant differing bit replaces the partial verdict, so
the comparison uses linear time and constant scratch regardless of key size.

## Main results

* `exec` compares two contiguous bit strings, even if their addresses overlap.
* `Update.exec` selects the payload address from the comparison and two control bits.
* `Update.choose_eq` identifies this selection rule with a Batcher step.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare

private abbrev lhs : Fin 8 := 0
private abbrev rhs : Fin 8 := 1
private abbrev remaining : Fin 8 := 2
private abbrev one : Fin 8 := 3
private abbrev zero : Fin 8 := 4
/-- One exactly when the left key is lexicographically smaller. -/
abbrev verdict : Fin 8 := 5
private abbrev lword : Fin 8 := 6
private abbrev rword : Fin 8 := 7

private def loadCode : Code .exact 8 :=
  ram_exact[remaining ← remaining - one; lword ← lhs + remaining; rword ← rhs + remaining;
    lword ← *lword; rword ← *rword]

private def compareCode : Code .exact 8 :=
  .branch (.eq lword rword) (.op (.copy verdict verdict))
    (.branch (.lt lword rword) (.op (.copy verdict one)) (.op (.copy verdict zero)))

private def body : Code .exact 8 := .seq loadCode compareCode

/-- The exact same code handles keys of all lengths, including zero. -/
def code : Code .exact 8 := .loop (.lt zero remaining) body

/-- The empty suffix has no strict lexicographic ordering. -/
@[expose] def initial (left right length : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![left, right, length, 1, 0, 0, 0, 0], mem⟩

private def LessFrom (mem : ℕ → ℕ) (left right first length : ℕ) : Prop :=
  ∃ j, first ≤ j ∧ j < length ∧
    (∀ i, first ≤ i → i < j → mem (left + i) = mem (right + i)) ∧
    mem (left + j) < mem (right + j)

private theorem less_step (mem : ℕ → ℕ) (left right i length : ℕ) (hi : i < length) :
    LessFrom mem left right i length ↔
      mem (left + i) < mem (right + i) ∨
        mem (left + i) = mem (right + i) ∧ LessFrom mem left right (i + 1) length := by
  constructor
  · rintro ⟨j, hij, hj, same, lt⟩
    rcases Nat.eq_or_lt_of_le hij with rfl | hij'
    · exact Or.inl lt
    · exact Or.inr ⟨same i le_rfl hij', j, hij', hj,
        fun k hk hkj => same k (by omega) hkj, lt⟩
  · rintro (lt | ⟨eq, j, hij, hj, same, lt⟩)
    · exact ⟨i, le_rfl, hi, fun j h₁ h₂ => (Nat.not_lt_of_ge h₁ h₂).elim, lt⟩
    · refine ⟨j, by omega, hj, fun k hik hkj => ?_, lt⟩
      rcases Nat.eq_or_lt_of_le hik with rfl | hik'
      · exact eq
      · exact same k hik' hkj

private theorem mem_exec {w left right length : ℕ} (mem : ℕ → ℕ)
    (ha : ∀ i < length, Fits w (left + i)) (hb : ∀ i < length, Fits w (right + i)) :
    ∃ y, ExecWithin w code (initial left right length mem) y (14 * length + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ LessFrom mem left right 0 length) := by
  let x0 := initial left right length mem
  have hx0 : x0.regs lhs = left ∧ x0.regs rhs = right ∧ x0.regs remaining = length ∧
      x0.regs one = 1 ∧ x0.regs zero = 0 ∧ x0.regs verdict = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  let I (z : Data 8) := z.regs remaining ≤ length ∧ z.mem = mem ∧ z.regs verdict ≤ 1 ∧
    (z.regs verdict = 1 ↔ LessFrom mem left right (z.regs remaining) length)
  change ∃ y, ExecWithin w (.loop (.lt zero remaining) body) x0 y (14 * length + 2) ∧ _
  wram_loop_invariant I measure (fun z => z.regs remaining) cost 12 [hx0]
  · exact ⟨le_rfl, rfl, False.elim, fun ⟨_, h₁, h₂, _⟩ => by omega⟩
  · rintro v m ⟨hn, hm, hv, hless⟩ hpos
    subst hm
    let i := v remaining - 1
    have hi : i < length := by omega
    have hsub : 1 ≤ v remaining := by omega
    have fi : Fits w i := (ha i hi).of_le (Nat.le_add_left ..)
    have fla : Fits w (left + i) := ha i hi
    have frb : Fits w (right + i) := hb i hi
    by_cases he : m (left + i) = m (right + i)
    · wram_exec [body, loadCode, compareCode, hx0, he, hsub, fi, fla, frb]
      wram_simp [i, he, less_step _ _ _ _ _ hi, show i + 1 = v remaining by omega, hless]
      exact ⟨⟨by omega, hv, by simp⟩, by omega⟩
    · by_cases ht : m (left + i) < m (right + i) <;>
        (wram_exec [body, loadCode, compareCode, hx0, he, ht, hsub, fi, fla, frb]
         wram_simp [i, he, ht, less_step _ _ _ _ _ hi, show i + 1 = v remaining by omega]
         exact ⟨⟨by omega, by simp⟩, by omega⟩)
  · rintro v m ⟨_, hm, hv, hless⟩ hstop
    exact ⟨by omega, hm, hv, (show v remaining = 0 by omega) ▸ hless⟩

/-- Read-only comparison of two physically addressed bit strings. The exact Lean
order is the address/time order used by the Batcher update. -/
theorem exec {w left right length : ℕ} (mem : ℕ → ℕ) (u v : BitString length)
    (ha : ∀ i < length, Fits w (left + i)) (hb : ∀ i < length, Fits w (right + i))
    (hu : ∀ i : Fin length, mem (left + i.val) = (u i).toNat)
    (hv : ∀ i : Fin length, mem (right + i.val) = (v i).toNat) :
    ∃ y, ExecWithin w code (initial left right length mem) y (14 * length + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ toLex u < toLex v) := by
  obtain ⟨y, run, frame, bit, h⟩ := mem_exec mem ha hb
  refine ⟨y, run, frame, bit, h.trans ?_⟩
  have lt (a b : Bool) : a.toNat < b.toNat ↔ a < b := by cases a <;> cases b <;> decide
  exact ⟨fun ⟨i, _, hi, same, smaller⟩ =>
      ⟨⟨i, hi⟩, fun k hk => Bool.toNat_inj.mp
          ((hu k).symm.trans ((same k.val (Nat.zero_le _) hk).trans (hv k))),
        (lt _ _).mp (hu ⟨i, hi⟩ ▸ hv ⟨i, hi⟩ ▸ smaller)⟩,
    fun ⟨j, same, smaller⟩ =>
      ⟨j.val, Nat.zero_le _, j.isLt, fun i _ hi => by
        rw [hu ⟨i, hi.trans j.isLt⟩, hv ⟨i, hi.trans j.isLt⟩]
        exact congrArg Bool.toNat (same ⟨i, hi.trans j.isLt⟩ hi),
      (hu j).symm ▸ (hv j).symm ▸ (lt _ _).mpr smaller⟩⟩

namespace Update

open BitonicSort

private abbrev bank : Fin 8 → Fin 13 := Fin.castAdd 5
private abbrev active : Fin 13 := 8
private abbrev ascent : Fin 13 := 9
private abbrev ownReg : Fin 13 := 10
private abbrev peer : Fin 13 := 11
/-- Physical source address of the complete sorted suffix. -/
abbrev source : Fin 13 := 12

private def chooseCode : Code .exact 13 :=
  .branch (.eq active (bank zero)) (.op (.copy source ownReg))
    (.branch (.eq ascent (bank verdict)) (.op (.copy source peer)) (.op (.copy source ownReg)))

/-- A fixed comparator chooses the suffix address after comparing the two physical keys. -/
def code : Code .exact 13 := .seq (BucketCompare.code.rename bank) chooseCode

/-- The preinitialized local row addresses and direction for one scheduled comparison. -/
@[expose] def initial (left right keyWidth own other : ℕ) (run up : Bool) (mem : ℕ → ℕ) : Data 13 :=
  (BucketCompare.initial left right keyWidth mem).banks ![run.toNat, up.toNat, own, other, 0]

private theorem verdict_eq {p : Prop} [Decidable p] {n : ℕ} (bit : n ≤ 1)
    (correct : n = 1 ↔ p) : n = (decide p).toNat := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bit with rfl | rfl <;> simp [← correct]

private theorem exec_from {m left right keyWidth own other : ℕ} (mem : ℕ → ℕ)
    (run up inv : Bool) (a : Data 8)
    (ha : ExecWithin m BucketCompare.code (BucketCompare.initial left right keyWidth mem) a
      (14 * keyWidth + 2))
    (ham : a.mem = mem) (haVerdict : a.regs verdict = inv.toNat) :
    ∃ y, ExecWithin m code (initial left right keyWidth own other run up mem) y
        (14 * keyWidth + 8) ∧ y.mem = mem ∧
      y.regs source = if run && (up == inv) then other else own := by
  let args := ![run.toNat, up.toNat, own, other, 0]
  let b := a.banks args
  have hx : b.regs active = run.toNat ∧ b.regs ascent = up.toNat ∧
      b.regs ownReg = own ∧ b.regs peer = other ∧ b.regs (bank zero) = 0 ∧
      b.regs (bank verdict) = inv.toNat :=
    ⟨rfl, rfl, rfl, rfl, ha.regs_eq (i := zero) (by decide), haVerdict⟩
  have choose : ∃ y, ExecWithin m chooseCode b y 6 ∧ y.mem = b.mem ∧
      y.regs source = if run && (up == inv) then other else own := by
    cases run <;> cases up <;> cases inv <;>
      (wram_exec [chooseCode, hx]
       wram_simp [hx]
       rfl)
  obtain ⟨y, hy, hm, hs⟩ := choose
  exact ⟨y, (ha.banks_left args).seq hy, hm.trans ham, hs⟩

open Classical in
/-- Select the payload address in at most six further ticks. An idle comparison
retains its own address. For a tie the strict comparison bit is zero. -/
theorem exec {m left right n own other : ℕ} (mem : ℕ → ℕ) (run up : Bool)
    (u v : BitString n) (ha : ∀ i < n, Fits m (left + i)) (hb : ∀ i < n, Fits m (right + i))
    (hu : ∀ i : Fin n, mem (left + i.val) = (u i).toNat)
    (hv : ∀ i : Fin n, mem (right + i.val) = (v i).toNat) :
    ∃ y, ExecWithin m code (initial left right n own other run up mem) y (14 * n + 8) ∧
      y.mem = mem ∧
      y.regs source = if run && (up == decide (toLex u < toLex v)) then other else own := by
  obtain ⟨a, h, hm, bit, correct⟩ := BucketCompare.exec mem u v ha hb hu hv
  exact exec_from mem run up _ a h hm (verdict_eq bit correct)

/-- The paper's comparison routine selects the same word as its single addressed
source computation. Idle layers keep the current suffix. -/
theorem choose_eq {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (depth stage row : ℕ) (own other : α) :
    let s := stage / depth
    let sub := stage % depth
    let high := row.testBit (s - sub)
    let upper := if high then own else other
    let lower := if high then other else own
    let up := dirFn depth true (s + 1) (BitonicSort.low (s - sub) row)
    let run := decide (sub ≤ s ∧ s < depth)
    (if run && (up == decide (key upper < key lower)) then other else own) =
      if sub ≤ s ∧ s < depth then Batcher.compareAt key depth s sub row own other else own := by
  intro s sub high upper lower up run
  by_cases h : sub ≤ s ∧ s < depth
  · rw [ite_eq_left h, show run = true from decide_eq_true h, Bool.true_and]
    change _ = if (if up then decide (key upper < key lower)
      else !decide (key upper < key lower)) then other else own
    cases up <;> cases decide (key upper < key lower) <;> rfl
  · rw [ite_eq_right h, show run = false from decide_eq_false h]; rfl

end Update

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare
