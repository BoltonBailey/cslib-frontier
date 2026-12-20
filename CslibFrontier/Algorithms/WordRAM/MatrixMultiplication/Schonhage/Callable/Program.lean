/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.Exec
public import CslibFrontier.Computability.WordRAM.ArrayNormalize
public import CslibFrontier.Computability.WordRAM.MemoryWindow
public import CslibFrontier.Computability.WordRAM.NatClog
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Product.ThinWidth
import CslibFrontier.Computability.WordRAM.MemoryWindow.Dynamic
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.FinIndex

/-!
# Callable queried-product code, setup, normalization and core execution

Compiles `QueriedProduct.program` above a runtime caller base using `MemoryWindow`, computes the
virtual modulus via `NatClog` and `Power`, normalizes only the restored input and answer spans,
and proves caller-safe native execution.

## Main definitions

* `CallableProduct.setup`, `CallableProduct.restoreInput`, `CallableProduct.returnOutput`,
  `CallableProduct.core`, `CallableProduct.program`: callable native code stages.
* `CallableProduct.sourceWidth`, `CallableProduct.windowSize`: derived virtual width and window.
* `CallableProduct.coreTime`, `CallableProduct.timeBound`: charged callable instruction budgets.

## Main results

* `CallableProduct.exec_restoreInput`, `CallableProduct.exec_returnOutput`,
  `CallableProduct.exec_finalize`: exact physical input and answer span normalization.
* `CallableProduct.setup_fits`, `CallableProduct.exec_setup`: computed modulus and register
  normalization.
* `CallableProduct.exec_core`, `CallableProduct.exec`: caller-safe callable product execution.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableProduct

open Cslib.WordRAM
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Callable queried-product code -/

namespace Reg

/-- Absolute result pointer returned to the caller. Also a setup argument register. -/
abbrev result : Fin 163 := 0
/-- Setup argument register. -/
abbrev second : Fin 163 := 1
/-- Setup constant or normalization modulus. -/
abbrev third : Fin 163 := 2
/-- Power exponent during setup. -/
abbrev fourth : Fin 163 := 3
/-- Runtime source-memory base supplied by the caller. -/
abbrev base : Fin 163 := 160
/-- Computed source-word modulus, preserved across the translated product. -/
abbrev modulus : Fin 163 := 161
/-- Temporary absolute address. -/
abbrev address : Fin 163 := 162
/-- Source register retaining the original input span length. -/
abbrev inputSize : Fin 163 := QueriedProduct.Reg.inputSize.castAdd 3
/-- Source register retaining the relative answer pointer. -/
abbrev output : Fin 163 := QueriedProduct.Reg.output.castAdd 3
/-- Source register retaining the query occurrence count. -/
abbrev queryCount : Fin 163 := QueriedProduct.Reg.queryCount.castAdd 3

end Reg

/-- The logarithm routine uses four low scratch registers. -/
@[expose] def clogBank (i : Fin 4) : Fin 163 := i.castAdd 159
/-- The power routine uses five low scratch registers. -/
@[expose] def powerBank (i : Fin 5) : Fin 163 := i.castAdd 158
/-- Array normalization uses seven low scratch registers. -/
@[expose] def normalizeBank (i : Fin 7) : Fin 163 := i.castAdd 156

/-- Read the actual row and occurrence-count headers, and form `N+Q+3`. -/
@[expose] def readSize : Code .standard 163 := ram[
  Reg.result ← #3; Reg.address ← Reg.base + Reg.result; Reg.result ← *Reg.address;
  Reg.second ← #4; Reg.address ← Reg.base + Reg.second; Reg.second ← *Reg.address;
  Reg.result ← Reg.result + Reg.second; Reg.second ← #3;
  Reg.result ← Reg.result + Reg.second ]

/-- Compute `2^(128*clog₂(N+Q+3))` with the existing logarithm and power programs. -/
@[expose] def setup : Code .standard 163 :=
  .seq readSize <| .seq (NatClog.program.rename clogBank) <|
    .seq (ram[ Reg.third ← #128; Reg.fourth ← Reg.second * Reg.third; Reg.third ← #2 ]) <|
      .seq (Power.program.rename powerBank) <|
        .seq (.op (.copy Reg.modulus Reg.result)) (MemoryWindow.normalizeRegisters 160)

/-- Normalize the restored local input, so its actual physical words equal their source words. -/
@[expose] def restoreInput : Code .standard 163 :=
  .seq (ram[ Reg.result ← Reg.base; Reg.second ← Reg.inputSize;
    Reg.third ← Reg.modulus ]) (ArrayNormalize.program.rename normalizeBank)

/-- Normalize the exact output span and return its absolute address. -/
@[expose] def returnOutput : Code .standard 163 :=
  .seq (ram[ Reg.result ← Reg.base + Reg.output;
    Reg.second ← Reg.queryCount; Reg.third ← Reg.modulus ])
      (ArrayNormalize.program.rename normalizeBank)

/-- One fixed native raw-input product callable above an arbitrary caller-supplied base.
Every memory translation, source instruction and normalization is part of this code. -/
@[expose] def program : Code .standard 163 :=
  .seq (.seq setup (MemoryWindow.compile (QueriedProduct.program true)))
    (.seq restoreInput returnOutput)

/-- Internal execution prefix through setup and the actual translated product. -/
@[expose] def core : Code .standard 163 :=
  .seq setup (MemoryWindow.compile (QueriedProduct.program true))

/-- The derived source width is independent of the physical machine width. -/
@[expose] def sourceWidth (N Q : ℕ) : ℕ := 128 * Nat.clog 2 (N + Q + 3)

/-- Polynomially bounded virtual address-space reservation; no bulk initialization is implied. -/
@[expose] def windowSize (N Q : ℕ) : ℕ := 2 ^ sourceWidth N Q

/-! ### Exact physical input and answer normalization -/

private theorem frame_high_regs {x y : Data 163} {a b c : ℕ}
    (yf : ∀ i : Fin 163, (∀ j : Fin 7, normalizeBank j ≠ i) →
      y.regs i = (((x.set Reg.result a).set Reg.second b).set Reg.third c).regs i) :
    ∀ i : Fin 163, 7 ≤ i.val → y.regs i = x.regs i := fun i hi => by
  rw [yf i (fun j hj => by have h := congrArg Fin.val hj; change j.val = i.val at h; omega)]
  repeat rw [Data.set_regs_of_ne (by intro h; subst h; exact absurd hi (by decide))]

/-- Normalize precisely the local original input; high product/caller registers survive. -/
theorem exec_restoreInput {W b n M : ℕ} (x : Data 163) (hb : x.regs Reg.base = b)
    (hn : x.regs Reg.inputSize = n) (hm : x.regs Reg.modulus = M) (hM : 0 < M)
    (hfit : Fits W (b + n + M + 2)) :
    ∃ y, ExecWithin W restoreInput x y (7 * n + 7) ∧
      y.mem = ArrayNormalize.normalizePrefix x.mem b M n ∧
      ∀ i : Fin 163, 7 ≤ i.val → y.regs i = x.regs i := by
  wram_exec [restoreInput, hb, hn, hm]
  wram_call ArrayNormalize.exec renamed with y ⟨⟨ym, _, _, _⟩, yf⟩
  exact ⟨by omega, ym, frame_high_regs yf⟩

/-- Normalize the answer span, preserving all high registers, and return its absolute pointer. -/
theorem exec_returnOutput {W b o n M : ℕ} (x : Data 163) (hb : x.regs Reg.base = b)
    (ho : x.regs Reg.output = o) (hn : x.regs Reg.queryCount = n)
    (hm : x.regs Reg.modulus = M) (hM : 0 < M) (hfit : Fits W (b + o + n + M + 2)) :
    ∃ y, ExecWithin W returnOutput x y (7 * n + 7) ∧
      y.mem = ArrayNormalize.normalizePrefix x.mem (b + o) M n ∧
      y.regs Reg.result = b + o ∧
      ∀ i : Fin 163, 7 ≤ i.val → y.regs i = x.regs i := by
  have hfit' : Fits W ((b + o) + n + M + 2) := by simpa only [Nat.add_assoc] using hfit
  wram_exec [returnOutput, hb, ho, hn, hm]
  wram_call ArrayNormalize.exec renamed [hfit'] with y ⟨⟨ym, yr, _, _⟩, yf⟩
  exact ⟨by omega, ym, yr, frame_high_regs yf⟩

/-- Normalize the restored input span and the answer span in sequence, returning the absolute
answer pointer while preserving caller memory outside the window. -/
theorem exec_finalize {W b M nI o nQ : ℕ} {xmem : ℕ → ℕ} {ans : Fin nQ → ℕ} (c : Data 163)
    (hM : 0 < M) (hsep : nI ≤ o) (hbound : nI + o + nQ + 2 < M)
    (cb : c.regs Reg.base = b) (cM : c.regs Reg.modulus = M)
    (cI : c.regs Reg.inputSize = nI) (cQ : c.regs Reg.queryCount = nQ)
    (cO : c.regs Reg.output = o) (hfit : Fits W (b + 4 * M + 1024))
    (cv : ∀ i : Fin nQ, c.mem (b + (o + i.val)) % M = ans i)
    (ci : ∀ a < nI, c.mem (b + a) % M = xmem (b + a))
    (cf : ∀ a, a < b ∨ b + M ≤ a → c.mem a = xmem a) :
    ∃ y, ExecWithin W (.seq restoreInput returnOutput) c y (7 * nI + 7 * nQ + 14) ∧
      y.regs Reg.result = b + o ∧ y.regs Reg.base = b ∧ y.regs Reg.modulus = M ∧
      (∀ i : Fin nQ, y.mem (b + (o + i.val)) = ans i) ∧
      (∀ a < nI, y.mem (b + a) = xmem (b + a)) ∧
      (∀ a, a < b ∨ b + M ≤ a → y.mem a = xmem a) := by
  refine WP.exists_execWithin ?_
  wram_call (exec_restoreInput c ..) with s ⟨sm, sr⟩
  wram_call (exec_returnOutput s ..) with y ⟨ym, yr, yf⟩
  refine ⟨by omega, yr, by regs_frame, by regs_frame, fun i => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [ym, ← Nat.add_assoc, ArrayNormalize.normalizePrefix_read _ _ _ _ _ i.isLt, sm,
      ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega)]
    simpa only [Nat.add_assoc] using cv i
  · rw [ym, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega), sm,
      ArrayNormalize.normalizePrefix_read _ _ _ _ _ ha]
    exact ci a ha
  · rw [ym, ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega), sm,
      ArrayNormalize.normalizePrefix_outside _ _ _ _ _ (by omega)]
    exact cf a ha

/-! ### Computed virtual width and register normalization -/

/-- The explicit physical numerical margin covers setup and the smaller native source width. -/
theorem setup_fits {W b N Q : ℕ} (hfit : Fits W (b + 4 * windowSize N Q + 1024)) :
    sourceWidth N Q ≤ W ∧ N + Q + 3 ≤ windowSize N Q ∧
      sourceWidth N Q < windowSize N Q := by
  obtain ⟨-, hw, -, hS, hwidth, -⟩ :=
    MemoryWindow.dynamicWidth_fits (W := W) (b := b) (widthCoeff := 128) (S := N + Q + 3)
      (by decide) (by omega) (show Fits W (b + 4 * windowSize N Q) by fits)
  exact ⟨hw, hS, hwidth⟩

/-- Actual setup computes the modulus, normalizes the fixed source register bank and preserves
every caller memory word. Its charge is logarithmic in original dimensions and query count. -/
theorem exec_setup {W b N Q : ℕ} (x : Data 163) (hb : x.regs Reg.base = b)
    (hN : x.mem (b + 3) = N) (hQ : x.mem (b + 4) = Q)
    (hfit : Fits W (b + 4 * windowSize N Q + 1024)) :
    ∃ y, ExecWithin W setup x y (517 * Nat.clog 2 (N + Q + 3) + 184) ∧
      y.mem = x.mem ∧
      MemoryWindow.Matches (sourceWidth N Q) b
        (MemoryWindow.view (sourceWidth N Q) b y) y ∧
      (MemoryWindow.view (sourceWidth N Q) b y).Bounded (sourceWidth N Q) := by
  obtain ⟨-, hS, -⟩ := setup_fits hfit
  obtain ⟨s, hs, ss, sm, sb⟩ :
      ∃ s, ExecWithin W readSize x s 9 ∧ s.regs (powerBank 0) = N + Q + 3 ∧
        s.mem = x.mem ∧ s.regs MemoryWindow.Reg.base = b := by
    wram_exec * [readSize, hb, hN, hQ]
    exact ⟨rfl, rfl, by wram_simp [show x.regs MemoryWindow.Reg.base = b from hb]⟩
  have hbase_ne (k : Fin 5) : powerBank k ≠ MemoryWindow.Reg.base := by
    fin_index [powerBank, MemoryWindow.Reg.base]
  obtain ⟨y, hy, ym, ymatch, ybound⟩ :=
    MemoryWindow.exec_dynamicSetup (W := W) (r := 160) (Fin.castAdd_injective 5 158) hbase_ne
      (by decide : 1 ≤ 128) (by omega : 2 ≤ N + Q + 3) s sb ss
      (show Fits W (b + 4 * windowSize N Q) by fits)
  exact ⟨y, (hs.seq hy).mono (by omega), ym.trans sm, ymatch, ybound⟩

/-! ### Translated queried-product core execution -/

/-- Internal stage charge, before the two final span normalizations. -/
@[expose] def coreTime {m N : ℕ} (qs : List (Fin N × Fin N)) : ℕ :=
  517 * Nat.clog 2 (N + qs.length + 3) + 184 +
    3 * QueriedProduct.timeBound (show m ≤ 19 * m by omega) qs

/-- Source admission follows from the original thin geometry and zero/one entry bound. -/
theorem source_admission {m N Q : ℕ} (hN : D m ^ 18 ≤ N) :
    0 < sourceWidth N Q - 2 ∧
      QueriedProduct.magnitudeBound (19 * m) 1 < 2 ^ ((sourceWidth N Q - 2) - 1) ∧
      Fits (sourceWidth N Q) (QueriedProduct.wordBudget (19 * m) m N Q) :=
  QueriedProduct.admission_bounds (QueriedProduct.thin_admissionWidth_le m N Q 1 hN)

/-- Original words initialize an actual callable native product prefix, even with arbitrary
dirty target memory in the reserved window. Answers here are clipped physical words; the
subsequent real normalization makes them exact. Original duplicate requests retain their order. -/
theorem exec_core {W b m N : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 163) (hb : x.regs Reg.base = b)
    (hinput : ∀ a, a < QueriedProduct.inputEnd m N qs.length →
      x.mem (b + a) =
        (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hN : D m ^ 18 ≤ N) (hfit : Fits W (b + 4 * windowSize N qs.length + 1024)) :
    ∃ y, ExecWithin W core x y (coreTime (m := m) qs) ∧
      y.regs Reg.base = b ∧ y.regs Reg.modulus = windowSize N qs.length ∧
      y.regs Reg.inputSize = QueriedProduct.inputEnd m N qs.length ∧
      y.regs Reg.queryCount = qs.length ∧
      y.regs Reg.output = QueriedProduct.outputBase (19 * m) m N qs.length ∧
      (∀ i : Fin qs.length,
        y.mem (b + (QueriedProduct.outputBase (19 * m) m N qs.length + i.val)) %
            windowSize N qs.length = Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length →
        y.mem (b + a) % windowSize N qs.length = x.mem (b + a)) ∧
      (∀ a, a < b ∨ b + windowSize N qs.length ≤ a → y.mem a = x.mem a) := by
  have hXabs (i k) : |X i k| ≤ (1 : ℤ) := by rw [abs_of_nonneg (hX i k).1]; exact (hX i k).2
  have hYabs (k j) : |Y k j| ≤ (1 : ℤ) := by rw [abs_of_nonneg (hY k j).1]; exact (hY k j).2
  have hbits : true = true → (∀ i k, 0 ≤ X i k) ∧ (∀ k j, 0 ≤ Y k j) :=
    fun _ => ⟨fun i k => (hX i k).1, fun k j => (hY k j).1⟩
  obtain ⟨hw, hmag, hbudget⟩ := source_admission (Q := qs.length) hN
  have htwo : sourceWidth N qs.length - 2 + 2 = sourceWidth N qs.length := by omega
  have hbudget' := htwo.symm ▸ hbudget
  have hi : InputFits (sourceWidth N qs.length) (QueriedProduct.input true (19 * m) X Y qs) :=
    htwo ▸ QueriedProduct.input_fits hw (by omega) true X Y qs hXabs hYabs hmag hbudget'
  have hrow : x.mem (b + 3) = N := by
    rw [hinput 3 (by unfold QueriedProduct.inputEnd; omega)]
    simp [State.init, Data.init, QueriedProduct.input]
  have hcount : x.mem (b + 4) = qs.length := by
    rw [hinput 4 (by unfold QueriedProduct.inputEnd; omega)]
    simp [State.init, Data.init, QueriedProduct.input]
  obtain ⟨s, hs, smem, smatch, sbound⟩ := exec_setup x hb hrow hcount hfit
  have vinput := MemoryWindow.view_mem_init_of_inputFits (r₀ := 160) hi s
    fun a ha => (congrFun smem (b + a)).trans (hinput a ha)
  obtain ⟨p, hp, pp, pv, pf⟩ := QueriedProduct.exec hw (show m ≤ 19 * m by omega)
    true X Y qs _ (fun a _ ha => vinput a ha) hXabs hYabs hbits hmag hbudget'
  obtain ⟨-, hw_le, hwindow, -, -, -⟩ :=
    MemoryWindow.dynamicWidth_fits (b := b) (widthCoeff := 128) (S := N + qs.length + 3)
      (by decide) (by omega) (hfit.of_le (Nat.le_add_right _ 1024))
  obtain ⟨y, hy, ymatch, yframe⟩ := MemoryWindow.execWithin (htwo ▸ hp)
    (QueriedProduct.not_readsWidth true) sbound smatch hw_le hwindow
  refine ⟨y, hs.seq hy, ymatch.base_eq, ymatch.modulus_eq,
    (ymatch.regs _).trans pp.inputSize, (ymatch.regs _).trans pp.queryCount,
    (ymatch.regs _).trans pp.output, fun i => (ymatch.mem _).trans (pv i),
    fun a ha => (ymatch.mem a).trans ((pf a (by omega)).trans
      ((vinput a ha).trans (hinput a ha).symm)),
    fun a ha => (yframe a ha).trans (congrFun smem a)⟩

/-! ### Complete callable queried-product execution -/

/-- The complete charge includes two linear span normalizations and the computed setup. -/
@[expose] def timeBound {m N : ℕ} (qs : List (Fin N × Fin N)) : ℕ :=
  coreTime (m := m) qs + 7 * QueriedProduct.inputEnd m N qs.length + 7 * qs.length + 14

private theorem spans_le_budget (L m N Q : ℕ) :
    QueriedProduct.inputEnd m N Q ≤ QueriedProduct.outputBase L m N Q ∧
      QueriedProduct.inputEnd m N Q + QueriedProduct.outputBase L m N Q + Q + 2 ≤
        QueriedProduct.wordBudget L m N Q := by
  have := Nat.zero_le (2 * (L + 1) * 10 ^ L); have := Nat.zero_le (10 ^ L)
  unfold QueriedProduct.wordBudget QueriedProduct.memoryEnd QueriedProduct.stampBase
    QueriedProduct.scratchBase QueriedProduct.outputBase QueriedProduct.groupedBase
    QueriedProduct.originalBase QueriedProduct.codeBase QueriedProduct.offsetBase
    QueriedProduct.snapshotBase
  omega

/-- Caller-safe actual native product execution, for zero/one matrices with `D m ^ 18 ≤ N`, at
depth `19 * m`. The only local memory premise is the original input block; all remaining target
memory may be dirty. Every original occurrence is answered exactly, original input words are
restored exactly, and the caller memory outside the window is preserved. The numerical width
hypothesis is derived from original dimensions and base. -/
theorem exec {W b m N : ℕ}
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (qs : List (Fin N × Fin N)) (x : Data 163) (hb : x.regs Reg.base = b)
    (hinput : ∀ a, a < QueriedProduct.inputEnd m N qs.length →
      x.mem (b + a) =
        (State.init (QueriedProduct.input true (19 * m) X Y qs) : State 160).data.mem a)
    (hX : ∀ i k, 0 ≤ X i k ∧ X i k ≤ 1) (hY : ∀ k j, 0 ≤ Y k j ∧ Y k j ≤ 1)
    (hN : D m ^ 18 ≤ N) (hfit : Fits W (b + 4 * windowSize N qs.length + 1024)) :
    ∃ y, ExecWithin W program x y (timeBound (m := m) qs) ∧
      y.regs Reg.result = b + QueriedProduct.outputBase (19 * m) m N qs.length ∧
      y.regs Reg.base = b ∧ y.regs Reg.modulus = windowSize N qs.length ∧
      (∀ i : Fin qs.length,
        y.mem (b + (QueriedProduct.outputBase (19 * m) m N qs.length + i.val)) =
          Signed.encode ((X * Y) (qs.get i).1 (qs.get i).2)) ∧
      (∀ a, a < QueriedProduct.inputEnd m N qs.length → y.mem (b + a) = x.mem (b + a)) ∧
      (∀ a, a < b ∨ b + windowSize N qs.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨hsep, hspan⟩ := spans_le_budget (19 * m) m N qs.length
  have hbound := hspan.trans_lt (source_admission (Q := qs.length) hN).2.2
  refine WP.exists_execWithin ?_
  unfold program
  wram_call (exec_core X Y qs x hb hinput hX hY hN hfit) with c ⟨cb, cM, cI, cQ, cO, cv, ci, cf⟩
  wram_call (exec_finalize c (Nat.two_pow_pos _) hsep hbound cb cM cI cQ cO hfit cv ci cf)
    with y ⟨yr, yb, yM, yv, yi, yf⟩
  exact ⟨by dsimp only [timeBound]; omega, yr, yb, yM, yv, yi, yf⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.CallableProduct
