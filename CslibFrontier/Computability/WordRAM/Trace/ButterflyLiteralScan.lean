/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketLiterals
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.RecordScan
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Scan the inactive chronological prefix of a bucket

## Main definitions

* `Geometry` specifies which part of the strided source to check.
* `Ready` supplies address bounds and the per-row literal contract.
* `code` asks the literal accessor for the expected bit at every visited position.
* `initial` installs the geometry alongside the accessor inputs.

## Main results

* `exec` characterizes acceptance by pointwise equality on the rectangle.
  Empty rectangles are accepted without evaluating a division or remainder.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals.Scan

/-- A rectangle of inactive chronological bits at the front of the source port. -/
structure Geometry where
  /-- Number of inactive rows in this bucket. -/
  rows : ℕ
  /-- Width of the chronological field. -/
  chron : ℕ
  /-- Stride of the physical layer-zero word. -/
  stride : ℕ
  /-- Base address of the occupied outgoing port. -/
  source : ℕ
  /-- Absolute physical row of the first offset. -/
  time : ℕ

private abbrev accessBank : Fin 13 → Fin 22 := Fin.castAdd 9
private abbrev index : Fin 22 := 13
private abbrev limit : Fin 22 := 14
private abbrev chron : Fin 22 := 15
private abbrev stride : Fin 22 := 16
private abbrev source : Fin 22 := 17
private abbrev baseTime : Fin 22 := 18
private abbrev one : Fin 22 := 19
/-- Running Boolean accumulator for all inspected bits. -/
abbrev verdict : Fin 22 := 20
private abbrev read : Fin 22 := 21

private def readCode : Code .exact 22 :=
  .seq (.op (.exactBin .mod (accessBank 0) index chron)) <|
  .seq (.op (.exactBin .div read index chron)) <|
  .seq (.op (.exactBin .add (accessBank 1) baseTime read)) <|
  .seq (.op (.exactBin .mul read read stride)) <|
  .seq (.op (.exactBin .add read source read)) <|
  .seq (.op (.exactBin .add read read (accessBank 0))) (.op (.load read read))

private def compareCode : Code .exact 22 :=
  .seq (.branch (.eq read (accessBank result)) (.op (.copy verdict verdict))
      (.op (.const verdict 0)))
    (.op (.exactBin .add index index one))

private def body : Code .exact 22 :=
  .seq readCode (.seq (BucketLiterals.code.rename accessBank) compareCode)

/-- One program scans the actual inactive layer-zero rectangle. -/
def code : Code .exact 22 := .loop (.lt index limit) body

/-- Shared accessor registers and the independent rectangle cursor. -/
@[expose] def initial (G : Geometry) (L : Layout) (mem : ℕ → ℕ) : Data 22 :=
  (BucketLiterals.initial L 0 0 mem).banks
    ![0, G.rows * G.chron, G.chron, G.stride, G.source, G.time, 1, 1, 0]

/-- Address bounds and the packed literal contract for the visited rows. -/
structure Ready (G : Geometry) (L : Layout) (w : ℕ) : Prop where
  /-- Physical rectangle stride includes the chronological field. -/
  chron : G.chron ≤ G.stride
  /-- The source fits in memory. -/
  sourceEnd : Fits w (G.source + G.rows * G.stride)
  /-- Every observed bit is handled by the compact accessor. -/
  rows : ∀ i < G.rows, BucketLiterals.Ready L (G.time + i) w

private def fixed (j : Fin 22) : Prop :=
  (2 ≤ j.val ∧ j.val ≤ 10) ∨ (14 ≤ j.val ∧ j.val ≤ 19)

private instance (j : Fin 22) : Decidable (fixed j) := inferInstanceAs (Decidable (_ ∨ _))

private def Fixed (G : Geometry) (L : Layout) (x : Data 22) : Prop :=
  ∀ j, fixed j → x.regs j = (initial G L x.mem).regs j

private theorem fixed_reg {G : Geometry} {L : Layout} {x : Data 22} (H : Fixed G L x) (j : Fin 22)
    (hj : fixed j := by decide) : x.regs j = (initial G L x.mem).regs j := H j hj

private theorem read_exec {w : ℕ} (G : Geometry) (L : Layout) (ready : Ready G L w) (x : Data 22)
    (F : Fixed G L x) (hi : x.regs index < G.rows * G.chron) :
    let i := x.regs index / G.chron
    let j := x.regs index % G.chron
    ∃ y, ExecWithin w readCode x y 7 ∧ y.mem = x.mem ∧
      y.regs (accessBank 0) = j ∧ y.regs (accessBank 1) = G.time + i ∧
      y.regs read = x.mem (G.source + i * G.stride + j) := by
  intro i j
  have hpos : 0 < G.chron := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hil : i < G.rows := (Nat.div_lt_iff_lt_mul hpos).mpr hi
  have hjl : j < G.chron := Nat.mod_lt _ hpos
  have ⟨hChron, hSrc, hRows⟩ := ready
  have hmul : i * G.stride + G.stride ≤ G.rows * G.stride :=
    (Nat.succ_mul i G.stride).symm ▸ Nat.mul_le_mul_right _ hil
  have _ : G.rows * G.chron ≤ G.rows * G.stride := Nat.mul_le_mul_left G.rows hChron
  have _ := Nat.div_le_self (x.regs index) G.chron
  have _ := Nat.mod_le (x.regs index) G.chron
  have ⟨a0, a1, a2, a3⟩ : x.regs chron = G.chron ∧ x.regs stride = G.stride ∧
      x.regs source = G.source ∧ x.regs baseTime = G.time :=
    ⟨fixed_reg F chron, fixed_reg F stride, fixed_reg F source, fixed_reg F baseTime⟩
  wram_exec [readCode, a0, a1, a2, a3, (hRows i hil).time, hpos, i, j]
  wram_simp [i, j]

private theorem read_preserves_args : ∀ (k : Fin 13), 2 ≤ k.val →
    readCode.Preserves (accessBank k) := by decide

private theorem body_preserves_fixed : ∀ j : Fin 22, fixed j → body.Preserves j := by
  intro j hj
  have frame : ∀ j, fixed j → readCode.Preserves j ∧ compareCode.Preserves j := by decide
  refine ⟨(frame j hj).1, Code.preserves_rename_of_forall ?_, (frame j hj).2⟩
  exact fun k hk => preserves_inputs k
    ((by decide : ∀ i, fixed (accessBank i) → i.val ≤ 10) k (hk.symm ▸ hj))

private theorem initial_fixed (L : Layout) (i b i' b' : ℕ) (m m' : ℕ → ℕ)
    (j : Fin 13) (h : 2 ≤ j.val) :
    (BucketLiterals.initial L i b m).regs j = (BucketLiterals.initial L i' b' m').regs j := by
  fin_cases j <;> first | (dsimp at h; omega) | rfl

private theorem step {w : ℕ} (G : Geometry) (L : Layout) (ready : Ready G L w) (x : Data 22)
    (F : Fixed G L x) (hi : x.regs index < G.rows * G.chron) :
    let i := x.regs index / G.chron
    let j := x.regs index % G.chron
    ∃ y, ExecWithin w body x y 28 ∧ y.mem = x.mem ∧ y.regs index = x.regs index + 1 ∧
      y.regs verdict =
        if x.mem (G.source + i * G.stride + j) = expected L x.mem (G.time + i) j
        then x.regs verdict else 0 := by
  intro i j
  have hpos : 0 < G.chron := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  have hrow : i < G.rows := (Nat.div_lt_iff_lt_mul hpos).mpr hi
  have hf := ready.sourceEnd.of_le
    (hi.trans_le ((Nat.mul_le_mul_left G.rows ready.chron).trans (Nat.le_add_left ..)))
  apply WP.exists_execWithin
  unfold body
  wram_call (read_exec G L ready x F hi) with y ⟨hm, hyb, hyt, hyr⟩
  have aArgs : Arguments L (G.time + i) j (y.comap accessBank) := fun
    | ⟨0, _⟩, _ => hyb
    | ⟨1, _⟩, _ => hyt
    | ⟨k' + 2, hk'⟩, hk => by
      have hlo : 2 ≤ k' + 2 := by omega
      exact (show y.regs (accessBank ⟨k' + 2, hk'⟩) = (BucketLiterals.initial L 0 0 x.mem).regs _ by
        simpa only [initial, Data.banks, Fin.addCases_left] using
          (ExecWithin.regs_eq ‹ExecWithin w readCode x y 7›
            (read_preserves_args ⟨k' + 2, hk'⟩ hlo)).trans (fixed_reg F _ (Or.inl ⟨hlo, hk⟩))).trans
        (initial_fixed L _ _ _ _ _ _ ⟨k' + 2, hk'⟩ hlo)
  wram_call (exec_from L (ready.rows i hrow) (y.comap accessBank) aArgs) renamed
    (Fin.castAdd_injective _ _) with z ⟨⟨hzm, hzv⟩, frame⟩
  have hr : z.regs read = x.mem (G.source + i * G.stride + j) := by regs_frame
  have hIdx : z.regs index = x.regs index := by regs_frame
  have hOne : z.regs one = 1 := (by regs_frame : z.regs one = x.regs one).trans (fixed_reg F one)
  have hv : z.regs verdict = x.regs verdict := by regs_frame
  wram_exec [compareCode, hr, hzv, hIdx, hOne, hv, hf, fits_zero w] <;>
    (wram_simp [hzm, hm]; simp_all)

/-- All inactive chronological bits are compared in physical row order. -/
theorem exec {w : ℕ} (G : Geometry) (L : Layout) (ready : Ready G L w) (mem : ℕ → ℕ) :
    ∃ y, ExecWithin w code (initial G L mem) y (30 * (G.rows * G.chron) + 2) ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ i < G.rows, ∀ b < G.chron,
        mem (G.source + i * G.stride + b) = expected L mem (G.time + i) b) := by
  let ok (i b : ℕ) := mem (G.source + i * G.stride + b) = expected L mem (G.time + i) b
  let check (k : Fin (G.rows * G.chron)) := ok (k.val / G.chron) (k.val % G.chron)
  refine (ExecWithin.loop_checkRows (w := w) (ticks := 28) (width := 0) body index limit verdict
    (initial G L mem) 0 (fun _ => Fin.elim0) check (Fixed G L)
    (fun _ _ => rfl) rfl rfl (fun _ h => fixed_reg h limit) ?_).imp ?_
  · intro k z hk fixed hv frame
    have hm : z.mem = mem := funext fun j => frame j (by simp)
    obtain ⟨y, run, hy, hc, hb⟩ := step G L ready z fixed (hk.symm ▸ k.isLt)
    refine ⟨y, run, fun j hj => (run.regs_eq (body_preserves_fixed j hj)).trans (fixed j hj),
      by rw [hc, hk], ?_, ?_, fun j => j.elim0, fun j _ => congrFun hy j⟩
    · rw [hb]
      split
      · exact hv
      · exact Or.inl rfl
    · rw [hb, hk, hm]
      unfold check ok
      split <;> simp [*]
  · rintro y ⟨run, _, _, hv, result, _, hm⟩
    refine ⟨run, funext fun j => hm j (by simp), by omega, result.trans ?_⟩
    constructor
    · intro all i hi b hb
      simpa [check, ok, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb,
        Nat.mod_eq_of_lt hb] using all (finProdFinEquiv (⟨i, hi⟩, ⟨b, hb⟩))
    · exact fun all k => all _ (finProdFinEquiv.symm k).1.isLt _ (finProdFinEquiv.symm k).2.isLt

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals.Scan
