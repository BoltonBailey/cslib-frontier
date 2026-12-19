/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCode
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import Mathlib.Data.List.GetD

/-!
# Word-RAM code for the state operations of the packed `4n - 9d` refuter

Standard-basis Word-RAM routines for the state operations of `PackedOps` on the memory image of a
packed state (`Stored` of `InputLayout`), each with an execution theorem in the library's Word-RAM
cost model (`Cslib.WordRAM.ExecWithin`: every instruction is charged). The execution theorems are
stated for the image at a layout `L`, with the addresses of `Layout`; each routine reads the sizes
it needs from `Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`. This file continues
`PackedCode` (issue `#4322`, Milestone 4); it claims no running time for a step or for the
refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.Reg.numIn`, `Reg.eqnIdx`, `Reg.argQ`, `Reg.pairFst`,
  `Reg.pairSnd`: the registers of the number of parameter rows, an equation name, the auxiliary
  variable of a swap and a pair record; `Reg.tmp₁`, `Reg.tmp₂`: temporaries.
* `Cslib.Algorithms.WordRAM.Refuter4n.dropTrivialEqnCode`, `dropEqnCode`, `deleteGateCode`,
  `deleteEqnCode`, `addPairCode`, `swapCode`, `moveAffineCode`, `restrictCode`: the state
  operations `dropTrivialEqn`, `dropEqn`, `deleteGate`, `deleteEqn`, `addPair`, `swap`,
  `moveAffine` and `restrictAvoid` of `PackedOps` on the memory image, fixed `Code .standard 32`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_dropTrivialEqnCode`, `exec_dropEqnCode`,
  `exec_deleteGateCode`, `exec_deleteEqnCode`, `exec_addPairCode`, `exec_swapCode`,
  `exec_moveAffineCode`, `exec_restrictCode`: each state operation turns the image of `P` at `L`
  into the image of the operated state, with its instruction count, register frame and memory
  frame, under the table lengths that its writes need.

Supporting lemmas, not results: `exec_copyReg` (one register copy) and
`exec_deleteGateCode_of_codeOK` (`exec_deleteGateCode` with the bounds of the packed state from
`CodeOK`).
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.XORSATDense

namespace Reg

/-- The number `n` of parameter rows. -/
abbrev numIn : Fin 32 := 18
/-- An equation name. -/
abbrev eqnIdx : Fin 32 := 19
/-- The auxiliary variable of a swap. -/
abbrev argQ : Fin 32 := 20
/-- The first word of a pair record. -/
abbrev pairFst : Fin 32 := 21
/-- The second word of a pair record. -/
abbrev pairSnd : Fin 32 := 22
/-- A temporary register of the state operations. -/
abbrev tmp₁ : Fin 32 := 30
/-- A temporary register of the state operations. -/
abbrev tmp₂ : Fin 32 := 31

end Reg

open Reg (wT wQ wS)

/-! ### Updates of the stored state

How `Stored` changes when a mask, an equation word, the parameter rows or the pair records change,
at any layout `L`. `Stored` is over the full tables of the state, so a lemma that writes a table
cell takes the lengths of the tables stored before that cell. The lemmas read the old state with
`Stored.gateRow`, `Stored.eqnRow`, `Stored.phiRow` and `Stored.pair`, and build the new one with
`Stored.of_words`. -/

section Update

attribute [local wram_arith] Layout.rowAddr Layout.eqnAddr Layout.phiAddr Layout.pairAddr Layout.top

variable {L : Layout} {P : PackedState} {mem mem' : ℕ → ℕ}

/-- The masks and the output code of a stored state, in a memory that agrees with `mem` on these
four cells. -/
private theorem Stored.low_of_eq (h : Stored L P mem)
    (hfr : ∀ k < 4, mem' (L.base + k) = mem (L.base + k)) :
    mem' L.base = P.params ∧ mem' (L.base + 1) = P.aux ∧ mem' (L.base + 2) = P.gates ∧
      mem' (L.base + 3) = P.out :=
  ⟨(hfr 0 (by omega)).trans h.params, (hfr 1 (by omega)).trans h.aux,
    (hfr 2 (by omega)).trans h.gates, (hfr 3 (by omega)).trans h.out⟩

/-- The gate rows of a stored state with at most `L.N` gate rows, in a memory that agrees with
`mem` on the gate table. -/
private theorem Stored.gateRows_of_eq (h : Stored L P mem) (hgl : P.gateRows.length ≤ L.N)
    (hfr : ∀ c, L.rowAddr 0 0 ≤ c → c < L.eqnAddr 0 → mem' c = mem c) {J : ℕ}
    (hJ : J < P.gateRows.length) :
    mem' (L.rowAddr J 0) = (P.gateRows.getD J ⟨0, 0, 0⟩).tt ∧
      mem' (L.rowAddr J 1) = (P.gateRows.getD J ⟨0, 0, 0⟩).left ∧
      mem' (L.rowAddr J 2) = (P.gateRows.getD J ⟨0, 0, 0⟩).right := by
  obtain ⟨g₁, g₂, g₃⟩ := h.gateRow hJ
  have key (c : ℕ) (hc : c < 3) : mem' (L.rowAddr J c) = mem (L.rowAddr 0 0 + 3 * J + c) :=
    (hfr _ (by wram_omega) (by wram_omega)).trans (congrArg mem (by wram_omega))
  exact ⟨(key 0 (by omega)).trans g₁, (key 1 (by omega)).trans g₂, (key 2 (by omega)).trans g₃⟩

/-- New masks, output code and count for the tables of `P`, in a memory that agrees with `mem`
from the first gate row on. -/
private theorem Stored.of_low {P' : PackedState} (h : Stored L P mem)
    (hp : mem' L.base = P'.params) (ha : mem' (L.base + 1) = P'.aux)
    (hg : mem' (L.base + 2) = P'.gates) (ho : mem' (L.base + 3) = P'.out)
    (hk : mem' (L.base + 4) = P'.pairs.length) (hrest : ∀ c, L.rowAddr 0 0 ≤ c → mem' c = mem c)
    (hgr : P'.gateRows = P.gateRows) (her : P'.eqnRows = P.eqnRows)
    (hpr : P'.phiRows = P.phiRows) (hpa : P'.pairs = P.pairs) :
    Stored L P' mem' := by
  refine ⟨hp, ha, hg, ho, hk, ?_, ?_, ?_, ?_⟩
  · rw [hgr]; exact h.gateRows.congr fun c hc _ => hrest c hc
  · rw [her]
    exact h.eqnRows.congr fun c hc _ => hrest c (by wram_omega)
  · rw [hpr]
    exact h.phiRows.congr fun c hc _ => hrest c (by wram_omega)
  · rw [hpa]
    exact h.pairs.congr fun c hc _ => hrest c (by wram_omega)

/-- A new parameter mask. -/
private theorem Stored.withParams (h : Stored L P mem) (a : ℕ) :
    Stored L { P with params := a } (Function.update mem L.base a) := by
  refine h.of_low (by update_simp) ?_ ?_ ?_ ?_ (fun _ hc => by update_simp) rfl rfl rfl rfl
  all_goals update_simp
  exacts [h.aux, h.gates, h.out, h.pairCount]

/-- A new auxiliary mask. -/
private theorem Stored.withAux (h : Stored L P mem) (a : ℕ) :
    Stored L { P with aux := a } (Function.update mem (L.base + 1) a) := by
  refine h.of_low ?_ (by update_simp) ?_ ?_ ?_ (fun _ hc => by update_simp) rfl rfl rfl rfl
  all_goals update_simp
  exacts [h.params, h.gates, h.out, h.pairCount]

/-- A new gate mask. -/
private theorem Stored.withGates (h : Stored L P mem) (a : ℕ) :
    Stored L { P with gates := a } (Function.update mem (L.base + 2) a) := by
  refine h.of_low ?_ ?_ (by update_simp) ?_ ?_ (fun _ hc => by update_simp) rfl rfl rfl rfl
  all_goals update_simp
  exacts [h.params, h.aux, h.out, h.pairCount]

/-- New equation words `er` and parameter rows `pr` for the masks, gate rows and pair records of
`P`, a state with at most `L.N` gate rows, in a memory that agrees with `mem` outside the equation
table and the parameter rows. -/
private theorem Stored.setRows (h : Stored L P mem) (hgl : P.gateRows.length ≤ L.N)
    (er pr : List ℕ) (he : ∀ e < er.length, mem' (L.eqnAddr e) = er.getD e 0)
    (hp : ∀ i < pr.length, mem' (L.phiAddr i) = pr.getD i 0)
    (hfr : ∀ c, (c < L.eqnAddr 0 ∨ L.phiAddr L.n ≤ c) → mem' c = mem c) :
    Stored L { P with eqnRows := er, phiRows := pr } mem' := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.low_of_eq fun k hk => hfr (L.base + k) (.inl (by wram_omega))
  refine Stored.of_words h₀ h₁ h₂ h₃
    ((hfr (L.base + 4) (.inl (by wram_omega))).trans h.pairCount)
    (fun _ hJ => h.gateRows_of_eq hgl (fun c _ hc => hfr c (.inl hc)) hJ) he hp (fun k hk => ?_)
  obtain ⟨p₁, p₂⟩ := h.pair hk
  exact ⟨(hfr (L.pairAddr k 0) (.inr (by wram_omega))).trans p₁,
    (hfr (L.pairAddr k 1) (.inr (by wram_omega))).trans p₂⟩

/-- A new equation word at the name `e < L.E`, for a state with at most `L.N` gate rows. If `P`
has no equation word `e`, the state is the same and the cell written is one that `Stored` does not
read. -/
private theorem Stored.setEqn {e : ℕ} (h : Stored L P mem) (hgl : P.gateRows.length ≤ L.N)
    (he : e < L.E) (u : ℕ) :
    Stored L { P with eqnRows := P.eqnRows.set e u } (Function.update mem (L.eqnAddr e) u) := by
  refine h.setRows hgl (P.eqnRows.set e u) P.phiRows (fun e' he' => ?_) (fun i hi => ?_)
    (fun c hc => by update_simp)
  · rw [List.length_set] at he'
    by_cases hee : e' = e
    · subst hee
      rw [Function.update_self, getD_set_self he']
    · update_simp
      rw [getD_set_ne (Ne.symm hee)]
      exact h.eqnRow he'
  · update_simp using h.phiRow hi

/-- Substitution in the parameter rows, keeping every other cell, gives the image of the state
with substituted parameter rows, for a state with `L.N` gate rows and `L.E` equation words. -/
private theorem Stored.substPhi {x u : ℕ} (h : Stored L P mem) (hgl : P.gateRows.length = L.N)
    (hel : P.eqnRows.length = L.E)
    (hphi : ∀ i < P.phiRows.length, mem' (L.phiAddr i) = substWord x u (P.phiRows.getD i 0))
    (hfr : ∀ c, (c < L.phiAddr 0 ∨ L.phiAddr L.n ≤ c) → mem' c = mem c) :
    Stored L { P with phiRows := P.phiRows.map (substWord x u) } mem' := by
  refine h.setRows hgl.le P.eqnRows (P.phiRows.map (substWord x u))
    (fun e (he : e < P.eqnRows.length) =>
      (hfr (L.eqnAddr e) (.inl (by wram_omega))).trans (h.eqnRow he))
    (fun i hi => ?_)
    (fun c hc => hfr c (hc.imp_left fun hc' => by wram_omega))
  rw [List.length_map] at hi
  rw [List.getD_map_of_lt (substWord x u) P.phiRows 0 0 hi]; exact hphi i hi

/-- New pair records `l'` with their count, keeping every cell below the records except the count,
give the image of the state with the pair records `l'`, for a state with `L.N` gate rows, `L.E`
equation words and `L.n` parameter rows. -/
private theorem Stored.setPairs (h : Stored L P mem) (hgl : P.gateRows.length = L.N)
    (hel : P.eqnRows.length = L.E) (hpl : P.phiRows.length = L.n) (l' : List (ℕ × ℕ))
    (hcount : mem' (L.base + 4) = l'.length)
    (hrec : ∀ i < l'.length, mem' (L.pairAddr i 0) = (l'.getD i (0, 0)).1 ∧
      mem' (L.pairAddr i 1) = (l'.getD i (0, 0)).2)
    (hfr : ∀ c, c ≠ L.base + 4 → c < L.pairAddr 0 0 → mem' c = mem c) :
    Stored L { P with pairs := l' } mem' := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.low_of_eq fun k hk => hfr (L.base + k) (by omega) (by wram_omega)
  exact Stored.of_words h₀ h₁ h₂ h₃ hcount
    (fun _ hJ => h.gateRows_of_eq hgl.le
      (fun c hc₁ hc₂ => hfr c (by wram_omega) (by wram_omega)) hJ)
    (fun e (he : e < P.eqnRows.length) =>
      (hfr (L.eqnAddr e) (by wram_omega) (by wram_omega)).trans (h.eqnRow he))
    (fun i (hi : i < P.phiRows.length) =>
      (hfr (L.phiAddr i) (by wram_omega) (by wram_omega)).trans (h.phiRow hi))
    hrec

/-- A new pair record `c`, appended after the records, with the new count, for a state with `L.N`
gate rows, `L.E` equation words and `L.n` parameter rows. -/
private theorem Stored.addPair (h : Stored L P mem) (hgl : P.gateRows.length = L.N)
    (hel : P.eqnRows.length = L.E) (hpl : P.phiRows.length = L.n) (c : ℕ × ℕ) :
    Stored L (P.addPair c)
      (Function.update (Function.update (Function.update mem
        (L.pairAddr P.pairs.length 0) c.1) (L.pairAddr P.pairs.length 1) c.2) (L.base + 4)
        (P.pairs.length + 1)) := by
  refine h.setPairs hgl hel hpl (P.pairs ++ [c]) ?_ (fun i hi => ?_) (fun a h₁ h₂ => by update_simp)
  · rw [Function.update_self, List.length_append, List.length_singleton]
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i P.pairs.length with hik | hik
    · rw [List.getD_append _ _ _ _ hik]
      obtain ⟨p₁, p₂⟩ := h.pair hik
      refine ⟨?_, ?_⟩
      all_goals update_simp
      exacts [p₁, p₂]
    · obtain rfl : i = P.pairs.length := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.sub_self, List.getD_cons_zero]
      exact ⟨by update_simp, by update_simp⟩

end Update

/-! ### Mask and equation-word routines -/

/-- Scratch register of the state routines. -/
private abbrev sA : Fin 32 := 0
/-- Scratch register of the state routines. -/
private abbrev sB : Fin 32 := 1

open Reg in
/-- Clear bit `Reg.argB` of the mask cell `Reg.base + k` (`exec_clearMaskAt`). -/
private def clearMaskAt (k : ℕ) : Code .standard 32 :=
  .seq (ram[ wT ← #k; wQ ← base + wT; argA ← *wQ ]) (.seq clearBitCode
    (ram[ wT ← #k; wQ ← base + wT; *wQ ← result ]))

open Reg in
/-- Set bit `Reg.argB` of the mask cell `Reg.base + k` (`exec_setMaskAt`). -/
private def setMaskAt (k : ℕ) : Code .standard 32 :=
  .seq (ram[ wT ← #k; wQ ← base + wT; argA ← *wQ ]) (.seq setBitCode
    (ram[ wT ← #k; wQ ← base + wT; *wQ ← result ]))

/-- Load the cell `Reg.base + k` into `Reg.argA`, run a word primitive `op` that leaves `f` of the
cell and of `Reg.argB` in `Reg.result`, and store the result in the cell. -/
private theorem exec_maskAt {w b k i t : ℕ} {op : Code .standard 32} {f : ℕ → ℕ → ℕ}
    (x : Data 32) (hb : x.regs Reg.base = b) (hi : x.regs Reg.argB = i) (hf : Fits w (b + k))
    (hop : ∀ y : Data 32, y.regs Reg.argA = x.mem (b + k) → y.regs Reg.argB = i →
      ∃ z, ExecWithin w op y z t ∧ z.mem = y.mem ∧
        (∀ j : Fin 32, 14 ≤ j.val → z.regs j = y.regs j) ∧
        z.regs Reg.result = f (x.mem (b + k)) i) :
    ∃ y, ExecWithin w (.seq (ram[ wT ← #k; wQ ← Reg.base + wT; Reg.argA ← *wQ ]) (.seq op
        (ram[ wT ← #k; wQ ← Reg.base + wT; *wQ ← Reg.result ])) : Code .standard 32) x y (t + 6) ∧
      y.mem = Function.update x.mem (b + k) (f (x.mem (b + k)) i) ∧
      ∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.argA → y.regs j = x.regs j := by
  wram_exec *
  wram_call (hop _) with z ⟨hm, hr, hres⟩
  wram_exec *
  refine ⟨by wram_simp [hm], fun j hj h₁ => ?_⟩
  have := not_mem_lowRegs hj
  regs_frame

/-- `clearMaskAt k` clears bit `i` of the word at `b + k` within `10` instructions, changing no
other cell and no register from `14` on except `Reg.argA`. -/
private theorem exec_clearMaskAt {w b k i : ℕ} (x : Data 32) (hb : x.regs Reg.base = b)
    (hi : x.regs Reg.argB = i) (hf : Fits w (b + k)) (hm : Fits w (x.mem (b + k)))
    (hfi : Fits w (2 ^ i)) :
    ∃ y, ExecWithin w (clearMaskAt k) x y 10 ∧
      y.mem = Function.update x.mem (b + k) (clearBit (x.mem (b + k)) i) ∧
      ∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.argA → y.regs j = x.regs j :=
  exec_maskAt (op := clearBitCode) (f := clearBit) (t := 4) x hb hi hf
    fun y ha hi' => exec_clearBitCode y ha hi' hm hfi

/-- `setMaskAt k` sets bit `i` of the word at `b + k` within `9` instructions, changing no other
cell and no register from `14` on except `Reg.argA`. -/
private theorem exec_setMaskAt {w b k i : ℕ} (x : Data 32) (hb : x.regs Reg.base = b)
    (hi : x.regs Reg.argB = i) (hf : Fits w (b + k)) (hm : Fits w (x.mem (b + k)))
    (hfi : Fits w (2 ^ i)) :
    ∃ y, ExecWithin w (setMaskAt k) x y 9 ∧
      y.mem = Function.update x.mem (b + k) (setBit (x.mem (b + k)) i) ∧
      ∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.argA → y.regs j = x.regs j :=
  exec_maskAt (op := setBitCode) (f := setBit) (t := 3) x hb hi hf
    fun y ha hi' => exec_setBitCode y ha hi' hm hfi

open Reg in
/-- Store `Reg.passWord` as the equation word `Reg.eqnIdx` (`exec_setEqnCode`). -/
private def setEqnCode : Code .standard 32 := ram[
  wT ← argN + argN; wT ← wT + argN; wT ← base + wT; wQ ← #5; wT ← wT + wQ; wT ← wT + eqnIdx;
  *wT ← passWord ]

/-- `setEqnCode` writes `u` at the address `L.eqnAddr e` of the equation word `e` within `7`
instructions, changing no other cell and no register from `14` on. -/
private theorem exec_setEqnCode {w e u : ℕ} {L : Layout} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (he : x.regs Reg.eqnIdx = e)
    (hu : x.regs Reg.passWord = u) (hf : Fits w (L.eqnAddr e)) :
    ∃ y, ExecWithin w setEqnCode x y 7 ∧ y.mem = Function.update x.mem (L.eqnAddr e) u ∧
      ∀ j : Fin 32, 14 ≤ j.val → y.regs j = x.regs j := by
  unfold Layout.eqnAddr at hf ⊢
  wram_exec * [setEqnCode]
  refine ⟨?_, fun j hj => ?_⟩
  · wram_simp
    exact congrArg (fun a => Function.update x.mem a u) (by omega)
  · have := not_mem_lowRegs hj
    wram_simp

/-! ### Dropping and deleting equations, deleting gates, adding pairs -/

/-- One register copy `d ← s` of a register holding `v`. -/
theorem exec_copyReg {w v : ℕ} (d s : Fin 32) (x : Data 32) (hs : x.regs s = v) :
    ∃ y, ExecWithin w (.op (.copy d s) : Code .standard 32) x y 1 ∧ y.mem = x.mem ∧
      y.regs d = v ∧ ∀ j : Fin 32, j ≠ d → y.regs j = x.regs j :=
  ⟨_, ExecWithin.copy, Data.set_mem .., by simp [hs],
    fun j hj => by rw [Data.set_regs, Function.update_of_ne hj]⟩

open Reg in
/-- `PackedState.dropTrivialEqn` on the image: the equation word `Reg.eqnIdx` becomes `0`
(`exec_dropTrivialEqnCode`). -/
def dropTrivialEqnCode : Code .standard 32 := .seq (ram[ passWord ← #0 ]) setEqnCode

/-- **`dropTrivialEqn` on the memory image.** With the equation name `e < L.E` in `Reg.eqnIdx`,
`dropTrivialEqnCode` turns the image of `P` at the layout `L`, a state with at most `L.N` gate
rows, into the image of `P.dropTrivialEqn e` within `8` instructions, at every width at which
`L.phiAddr 0` fits, changing no register from `14` on except `Reg.passWord` and no cell outside the
equation table. -/
theorem exec_dropTrivialEqnCode {w e : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (he : x.regs Reg.eqnIdx = e)
    (heE : e < L.E) (hgl : P.gateRows.length ≤ L.N) (haddr : Fits w (L.phiAddr 0))
    (hI : Stored L P x.mem) :
    ∃ y, ExecWithin w dropTrivialEqnCode x y 8 ∧ Stored L (P.dropTrivialEqn e) y.mem ∧
      (∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.passWord → y.regs j = x.regs j) ∧
      ∀ c, (c < L.eqnAddr 0 ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Nat.add_zero] at *
  unfold dropTrivialEqnCode
  wram_exec *
  wram_call (exec_setEqnCode (L := ⟨b, N, E, n⟩) (e := e) (u := 0)) [Layout.eqnAddr]
    with y ⟨hm, hr⟩
  dsimp only [Layout.eqnAddr] at hm
  exact ⟨by omega, hm ▸ hI.setEqn hgl heE 0, by regs_frame, by mem_frame⟩

/-- `PackedState.dropEqn` on the image: clear the auxiliary bit `Reg.argB`, then drop the
equation word `Reg.eqnIdx` (`exec_dropEqnCode`). -/
def dropEqnCode : Code .standard 32 := .seq (clearMaskAt 1) dropTrivialEqnCode

/-- **`dropEqn` on the memory image.** With the auxiliary name `v` in `Reg.argB` and the
equation name `e < L.E` in `Reg.eqnIdx`, `dropEqnCode` turns the image of `P` at the layout `L`,
a state with at most `L.N` gate rows and a word-sized auxiliary mask, into the image of
`P.dropEqn e v` within `18` instructions, at every width at which `L.phiAddr 0` and `2 ^ v` fit,
changing no register from `14` on except `Reg.argA` and `Reg.passWord`, and no cell below
`L.base` or from `L.phiAddr 0` on. -/
theorem exec_dropEqnCode {w e v : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (he : x.regs Reg.eqnIdx = e)
    (hv : x.regs Reg.argB = v) (heE : e < L.E) (hgl : P.gateRows.length ≤ L.N)
    (haddr : Fits w (L.phiAddr 0)) (hfv : Fits w (2 ^ v))
    (haux : Fits w P.aux) (hI : Stored L P x.mem) :
    ∃ y, ExecWithin w dropEqnCode x y 18 ∧ Stored L (P.dropEqn e v) y.mem ∧
      (∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.argA → j ≠ Reg.passWord → y.regs j = x.regs j) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.phiAddr, Nat.add_zero] at *
  refine WP.exists_execWithin ?_
  unfold dropEqnCode
  wram_call (exec_clearMaskAt (k := 1) (b := b) (i := v)) [hI.aux, haux, hfv]
    with y₁ ⟨hm₁, hr₁⟩
  have hI₁ : Stored ⟨b, N, E, n⟩ { P with aux := clearBit P.aux v } y₁.mem := by
    rw [hm₁, hI.aux]
    exact hI.withAux _
  wram_call (exec_dropTrivialEqnCode (L := ⟨b, N, E, n⟩)
      (P := { P with aux := clearBit P.aux v }) (e := e)) [heE, hgl, haddr, hI₁]
    with y₂ ⟨hI₂, hr₂, hf₂⟩
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Nat.add_zero] at hf₂
  exact ⟨by omega, hI₂, by regs_frame, by mem_frame⟩

open Reg in
/-- `PackedState.deleteGate` on the image: the substitution step with the gate name in
`Reg.passVar`, then clear its bit in the gate mask (`exec_deleteGateCode`). -/
def deleteGateCode : Code .standard 32 :=
  .seq substStateCode (.seq (.op (.copy argB passVar)) (clearMaskAt 2))

/-- **`deleteGate` on the memory image.** Under the hypotheses of `exec_substStateCode` with the
gate name `J` as the rerouted name, and a word-sized gate mask, `deleteGateCode` turns the image of
`P` at the layout `L` into the image of `P.deleteGate L.N J la ln` within `37 L.N + 14 L.E + 60`
instructions, changing no register from `14` on except `Reg.passBase`, `Reg.passLen`,
`Reg.passWord`, `Reg.argA`, `Reg.argB` and `Reg.argD`, and no cell below `L.base` or from
`L.phiAddr 0` on. -/
theorem exec_deleteGateCode {w J la ln : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hv : x.regs Reg.passVar = J) (hla : x.regs Reg.argB = la) (hln : x.regs Reg.argC = ln)
    (hJN : J < L.N) (haN : la < L.N + 2) (hln1 : ln ≤ 1) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (htt : ∀ r ∈ P.gateRows, Fits w r.tt) (heq : ∀ e ∈ P.eqnRows, e < 2 ^ (L.N + 2))
    (hout : Fits w P.out) (hgates : Fits w P.gates) :
    ∃ y, ExecWithin w deleteGateCode x y (37 * L.N + 14 * L.E + 60) ∧
      Stored L (P.deleteGate L.N J la ln) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argD → y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.phiAddr, Nat.add_zero] at *
  have hfJ : Fits w (2 ^ J) := Nat.pow_lt_pow_right (by decide) (by omega)
  refine WP.exists_execWithin ?_
  unfold deleteGateCode
  wram_call (exec_substStateCode (L := ⟨b, N, E, n⟩) (P := P) (v := J) (la := la) (ln := ln))
      [hJN, haN, hln1, h4, hw, haddr, hI, hgl, hel, htt, heq, hout]
    with y₁ ⟨hI₁, -, hr₁, hf₁⟩
  dsimp only [Layout.rowAddr, Layout.phiAddr, Nat.mul_zero, Nat.add_zero] at hf₁
  wram_exec *
  wram_call (exec_clearMaskAt (k := 2) (b := b) (i := J)) [hI₁.gates, hgates, hfJ]
    with y₃ ⟨hm₃, hr₃⟩
  refine ⟨by omega, ?_, by regs_frame, by mem_frame⟩
  rw [hm₃, Data.set_mem, hI₁.gates]
  exact hI₁.withGates _

/-- `exec_deleteGateCode` with the bounds of the packed state from `CodeOK L.N L.E L.n P`. -/
theorem exec_deleteGateCode_of_codeOK {w J la ln : ℕ} {L : Layout} {P : PackedState}
    (x : Data 32) (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N)
    (hE : x.regs Reg.numE = L.E) (hv : x.regs Reg.passVar = J) (hla : x.regs Reg.argB = la)
    (hln : x.regs Reg.argC = ln) (hJN : J < L.N) (haN : la < L.N + 2) (hln1 : ln ≤ 1)
    (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w) (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem)
    (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w deleteGateCode x y (37 * L.N + 14 * L.E + 60) ∧
      Stored L (P.deleteGate L.N J la ln) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argD → y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c :=
  exec_deleteGateCode x hb hN hE hv hla hln hJN haN hln1 h4 hw haddr hI hP.gateRows_length
    hP.eqnRows_length (hP.fits_tt h4) hP.eqnRow_lt (hP.fits_out hw)
    (Fits.mono hP.gates_lt (by omega))

open Reg in
/-- `PackedState.deleteEqn` on the image: the substitution step with the auxiliary name in
`Reg.passVar`, then `dropEqnCode` (`exec_deleteEqnCode`). -/
def deleteEqnCode : Code .standard 32 :=
  .seq substStateCode (.seq (.op (.copy argB passVar)) dropEqnCode)

/-- **`deleteEqn` on the memory image.** Under the hypotheses of `exec_substStateCode` with the
auxiliary name `v` as the rerouted name, the equation name `e < L.E` in `Reg.eqnIdx` and a
word-sized auxiliary mask, `deleteEqnCode` turns the image of `P` at the layout `L` into the image
of `P.deleteEqn L.N e v la ln` within `37 L.N + 14 L.E + 68` instructions, changing no register
from `14` on except `Reg.passBase`, `Reg.passLen`, `Reg.passWord`, `Reg.argA`, `Reg.argB` and
`Reg.argD`, and no cell below `L.base` or from `L.phiAddr 0` on. -/
theorem exec_deleteEqnCode {w e v la ln : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hv : x.regs Reg.passVar = v) (hla : x.regs Reg.argB = la) (hln : x.regs Reg.argC = ln)
    (he : x.regs Reg.eqnIdx = e) (hvN : v < L.N) (heE : e < L.E) (haN : la < L.N + 2)
    (hln1 : ln ≤ 1) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (htt : ∀ r ∈ P.gateRows, Fits w r.tt) (heq : ∀ e ∈ P.eqnRows, e < 2 ^ (L.N + 2))
    (hout : Fits w P.out) (haux : Fits w P.aux) :
    ∃ y, ExecWithin w deleteEqnCode x y (37 * L.N + 14 * L.E + 68) ∧
      Stored L (P.deleteEqn L.N e v la ln) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argD → y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.phiAddr, Nat.add_zero] at *
  have hfv : Fits w (2 ^ v) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hgl' : (P.subst N v la ln).gateRows.length ≤ N := by simp [PackedState.subst, hgl]
  refine WP.exists_execWithin ?_
  unfold deleteEqnCode
  wram_call (exec_substStateCode (L := ⟨b, N, E, n⟩) (P := P) (v := v) (la := la) (ln := ln))
      [hvN, haN, hln1, h4, hw, haddr, hI, hgl, hel, htt, heq, hout]
    with y₁ ⟨hI₁, -, hr₁, hf₁⟩
  dsimp only [Layout.rowAddr, Layout.phiAddr, Nat.mul_zero, Nat.add_zero] at hf₁
  wram_exec *
  wram_call (exec_dropEqnCode (L := ⟨b, N, E, n⟩) (P := P.subst N v la ln) (e := e) (v := v))
      [heE, hgl', haddr, hfv, haux, hI₁]
    with y₃ ⟨hI₃, hr₃, hf₃⟩
  dsimp only [Layout.phiAddr, Nat.add_zero] at hf₃
  exact ⟨by omega, hI₃, by regs_frame, by mem_frame⟩

open Reg in
/-- The start of `addPairCode` and of the pair filter: the address `L.base + 4` of the pair count
in `wT`, the count in `wQ` and the address `L.pairAddr 0 0` of the first record in `wS`
(`exec_pairBase`). -/
private def pairBase : Code .standard 32 := ram[
  wT ← #4; wT ← base + wT; wQ ← *wT;
  wS ← argN + argN; wS ← wS + argN; wS ← base + wS;
  sA ← #5; wS ← wS + sA; wS ← wS + numE; wS ← wS + numIn ]

/-- `pairBase` leaves `L.base + 4`, the pair count `m` at that cell and `L.pairAddr 0 0` in `wT`,
`wQ` and `wS` within `10` instructions, at every width at which `L.pairAddr 0 0` fits, changing
no memory and no register from `14` on. -/
private theorem exec_pairBase {w m : ℕ} {L : Layout} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (hcnt : x.mem (L.base + 4) = m)
    (haddr : Fits w (L.pairAddr 0 0)) :
    ∃ y, ExecWithin w pairBase x y 10 ∧ y.mem = x.mem ∧ y.regs wT = L.base + 4 ∧
      y.regs wQ = m ∧ y.regs wS = L.pairAddr 0 0 ∧
      ∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.pairAddr, Nat.mul_zero, Nat.add_zero] at *
  wram_exec * [pairBase]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp; omega, fun i hi => ?_⟩
  have := not_mem_lowRegs hi
  wram_simp

open Reg in
/-- `PackedState.addPair` on the image: after `pairBase`, write the record
`(Reg.pairFst, Reg.pairSnd)` after the `k` records and store the count `k + 1`
(`exec_addPairCode`). -/
def addPairCode : Code .standard 32 := .seq pairBase (ram[
  sA ← wQ + wQ; wS ← wS + sA;
  *wS ← pairFst; sB ← #1; wS ← wS + sB; *wS ← pairSnd;
  wQ ← wQ + sB; *wT ← wQ ])

/-- **`addPair` on the memory image.** With the record `c` in `Reg.pairFst`, `Reg.pairSnd`,
`addPairCode` turns the image of `P` at the layout `L`, a state with `L.N` gate rows, `L.E`
equation words and `L.n` parameter rows, into the image of `P.addPair c` within `18`
instructions, changing no register from `14` on and no cell other than the count and the two new
words, at every width at which the address `L.pairAddr k 1` of the last new word fits, where `k`
is the number of records. -/
theorem exec_addPairCode {w : ℕ} {L : Layout} {P : PackedState} {c : ℕ × ℕ} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (h₁ : x.regs Reg.pairFst = c.1) (h₂ : x.regs Reg.pairSnd = c.2)
    (haddr : Fits w (L.pairAddr P.pairs.length 1))
    (hI : Stored L P x.mem) (hgl : P.gateRows.length = L.N)
    (hel : P.eqnRows.length = L.E) (hpl : P.phiRows.length = L.n) :
    ∃ y, ExecWithin w addPairCode x y 18 ∧ Stored L (P.addPair c) y.mem ∧
      (∀ j : Fin 32, 14 ≤ j.val → y.regs j = x.regs j) ∧
      ∀ a, a ≠ L.base + 4 → (a < L.pairAddr P.pairs.length 0 ∨
        L.pairAddr P.pairs.length 1 < a) → y.mem a = x.mem a := by
  have hpres : ∀ j : Fin 32, 14 ≤ j.val → addPairCode.Preserves j := by decide
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.pairAddr, Nat.mul_zero, Nat.add_zero] at *
  have hcnt : x.mem (b + 4) = P.pairs.length := hI.pairCount
  obtain ⟨y, hy, hIy, hfy⟩ : ∃ y, ExecWithin w addPairCode x y 18 ∧
      Stored ⟨b, N, E, n⟩ (P.addPair c) y.mem ∧
      ∀ a, a ≠ b + 4 → (a < b + 5 + 3 * N + E + n + 2 * P.pairs.length ∨
        b + 5 + 3 * N + E + n + 2 * P.pairs.length + 1 < a) → y.mem a = x.mem a := by
    refine WP.exists_execWithin ?_
    unfold addPairCode
    wram_call (exec_pairBase (L := ⟨b, N, E, n⟩) (m := P.pairs.length) x ..) framed
        [hcnt, Layout.pairAddr]
      with v₁ m₁ ⟨hm₁, ht₁, hq₁, hs₁, -⟩
    wram_exec * [ht₁, hq₁, hs₁]
    refine ⟨?_, fun a ha₁ ha₂ => by wram_simp [hm₁]⟩
    wram_simp [hm₁, show P.pairs.length + P.pairs.length = 2 * P.pairs.length by omega]
    exact hI.addPair hgl hel hpl c
  exact ⟨y, hy, hIy, fun j hj => hy.regs_eq (hpres j hj), hfy⟩

/-! ### Swapping a parameter and an auxiliary variable -/

open Reg in
/-- The parameter rows: base `L.phiAddr 0`, `L.n` rows. -/
private def swPhi : Code .standard 32 := ram[
  wT ← argN + argN; wT ← wT + argN; wT ← base + wT; wQ ← #5; wT ← wT + wQ;
  passBase ← wT + numE; passLen ← numIn ]

private theorem exec_swPhi {w : ℕ} {L : Layout} (y : Data 32) (hb : y.regs Reg.base = L.base)
    (hN : y.regs Reg.argN = L.N) (hE : y.regs Reg.numE = L.E) (hn : y.regs Reg.numIn = L.n)
    (hf : Fits w (L.phiAddr 0)) :
    ∃ z, ExecWithin w swPhi y z 7 ∧ z.mem = y.mem ∧
      z.regs Reg.passBase = L.phiAddr 0 ∧ z.regs Reg.passLen = L.n ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → z.regs i = y.regs i := by
  simp only [Layout.phiAddr, Nat.add_zero] at hf ⊢
  wram_exec * [swPhi]
  refine ⟨rfl, by wram_simp; omega, by wram_simp, fun i hi h₁ h₂ => ?_⟩
  have := not_mem_lowRegs hi
  wram_simp

/-- `PackedState.swap` on the image: the parameter `Reg.passVar` and the auxiliary variable
`Reg.argQ` exchange their mask bits, and the row `Reg.passWord` is substituted for the parameter
in every parameter row (`exec_swapCode`). -/
def swapCode : Code .standard 32 :=
  .seq (.op (.copy Reg.argB Reg.passVar)) (.seq (clearMaskAt 0)
    (.seq (.op (.copy Reg.argB Reg.argQ)) (.seq (setMaskAt 0) (.seq (clearMaskAt 1)
      (.seq (.op (.copy Reg.argB Reg.passVar)) (.seq (setMaskAt 1) (.seq swPhi substPass)))))))

/-- **`swap` on the memory image.** With the parameter `x < L.N` in `Reg.passVar`, the auxiliary
variable `Q < L.N` in `Reg.argQ` and a row `u < 2 ^ (L.N + 1)` in `Reg.passWord`, `swapCode` turns
the image of `P` at the layout `L` into the image of `P.swap x Q u` within `14 L.n + 57`
instructions, at every width `w ≥ L.N + 2` at which the end `L.phiAddr L.n` of the parameter rows
fits, for a word-sized parameter mask and auxiliary mask, `L.N` gate rows, `L.E` equation words
and `L.n` parameter rows below `2 ^ (L.N + 1)`. It changes no register from `14` on except
`Reg.passBase`, `Reg.passLen`, `Reg.argA` and `Reg.argB`, and no cell other than the two masks
and the parameter rows. -/
theorem exec_swapCode {w x Q u : ℕ} {L : Layout} {P : PackedState} (y₀ : Data 32)
    (hb : y₀.regs Reg.base = L.base) (hN : y₀.regs Reg.argN = L.N) (hE : y₀.regs Reg.numE = L.E)
    (hn : y₀.regs Reg.numIn = L.n) (hx : y₀.regs Reg.passVar = x) (hQ : y₀.regs Reg.argQ = Q)
    (hu : y₀.regs Reg.passWord = u) (hxN : x < L.N) (hQN : Q < L.N) (huN : u < 2 ^ (L.N + 1))
    (hw : L.N + 2 ≤ w) (haddr : Fits w (L.phiAddr L.n)) (hI : Stored L P y₀.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (hpl : P.phiRows.length = L.n) (hpar : Fits w P.params) (haux : Fits w P.aux)
    (hphi : ∀ r ∈ P.phiRows, r < 2 ^ (L.N + 1)) :
    ∃ y, ExecWithin w swapCode y₀ y (14 * L.n + 57) ∧ Stored L (P.swap x Q u) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.argA →
        i ≠ Reg.argB → y.regs i = y₀.regs i) ∧
      ∀ c, c ≠ L.base → c ≠ L.base + 1 → (c < L.phiAddr 0 ∨ L.phiAddr L.n ≤ c) →
        y.mem c = y₀.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.phiAddr, Nat.add_zero] at *
  have hfx : Fits w (2 ^ x) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hfQ : Fits w (2 ^ Q) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hn1 : Fits w (2 ^ (N + 1) - 1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  unfold swapCode
  -- the two masks
  wram_exec *
  wram_call (exec_clearMaskAt (k := 0) (b := b) (i := x)) [hI.params, hpar, hfx]
    with y₂ ⟨m₂, r₂⟩
  have hI₂ : Stored ⟨b, N, E, n⟩ { P with params := clearBit P.params x } y₂.mem := by
    rw [m₂, Data.set_mem, Nat.add_zero, hI.params]
    exact hI.withParams _
  wram_exec *
  wram_call (exec_setMaskAt (k := 0) (b := b) (i := Q)) [hI₂.params, clearBit_lt hpar, hfQ]
    with y₄ ⟨m₄, r₄⟩
  have hI₄ : Stored ⟨b, N, E, n⟩ { P with params := setBit (clearBit P.params x) Q } y₄.mem := by
    rw [m₄, Data.set_mem, Nat.add_zero, hI₂.params]
    exact hI₂.withParams _
  wram_call (exec_clearMaskAt (k := 1) (b := b) (i := Q)) [hI₄.aux, haux, hfQ]
    with y₅ ⟨m₅, r₅⟩
  have hI₅ : Stored ⟨b, N, E, n⟩
      { P with params := setBit (clearBit P.params x) Q, aux := clearBit P.aux Q } y₅.mem := by
    rw [m₅, hI₄.aux]
    exact hI₄.withAux _
  wram_exec *
  wram_call (exec_setMaskAt (k := 1) (b := b) (i := x)) [hI₅.aux, clearBit_lt haux, hfx]
    with y₇ ⟨m₇, r₇⟩
  have hI₇ : Stored ⟨b, N, E, n⟩
      { P with params := setBit (clearBit P.params x) Q, aux := setBit (clearBit P.aux Q) x }
      y₇.mem := by
    rw [m₇, Data.set_mem, hI₅.aux]
    exact hI₅.withAux _
  -- the parameter rows
  wram_call (exec_swPhi (L := ⟨b, N, E, n⟩)) [Layout.phiAddr] with y₈ ⟨m₈, p₈, l₈, r₈⟩
  dsimp only [Layout.phiAddr, Nat.add_zero] at p₈ l₈
  wram_call (exec_substPass (n := N) P.phiRows (a := b + 5 + 3 * N + E) (v := x) (u := u))
      [l₈.trans hpl.symm, hxN.le, huN, hn1, hpl ▸ haddr, fun j hj => m₈.symm ▸ hI₇.phiRow hj, hphi]
    with y₉ ⟨r₉, h₉, f₉⟩
  rw [hpl] at f₉
  exact ⟨by rw [hpl], Stored.substPhi hI₇ hgl hel h₉ (fun c hc => (f₉ c hc).trans (congrFun m₈ c)),
    by regs_frame, by mem_frame⟩

/-! ### Moving an affine gate into the system -/

/-- Scratch register of the affine word. -/
private abbrev sC : Fin 32 := 2

open Reg in
/-- Read the row of the gate `Reg.argB`: truth table into `Reg.argD`, left code into `Reg.argA`,
right code into `Reg.tmp₂`. -/
private def maRead : Code .standard 32 := ram[
  wT ← #5; wT ← base + wT; sA ← argB + argB; sA ← sA + argB; wT ← wT + sA;
  argD ← *wT; wQ ← #1; wT ← wT + wQ; argA ← *wT; wT ← wT + wQ; tmp₂ ← *wT ]

open Reg in
/-- Keep the row of the left code, and move the right code into `Reg.argA`. -/
private def maMid : Code .standard 32 := ram[ tmp₁ ← result; argA ← tmp₂ ]

open Reg in
/-- The affine word from the truth table, the rows of both codes and the gate name. -/
private def maWord : Code .standard 32 := ram[
  sA ← #1; sB ← argD &&& sA; wS ← #2; wQ ← argD >>> wS; wQ ← wQ &&& sA; wS ← argD >>> sA;
  wS ← wS &&& sA;
  wT ← sA <<< argB; sC ← sB <<< argN; wT ← wT ^^^ sC;
  sC ← wQ ^^^ sB; if sC = sA then [ wT ← wT ^^^ tmp₁ ] else [ sC ← sC ];
  sC ← wS ^^^ sB; if sC = sA then [ wT ← wT ^^^ result ] else [ sC ← sC ];
  sC ← argN + sA; sC ← sA <<< sC; wT ← wT ||| sC; passWord ← wT ]

/-- `PackedState.moveAffine` on the image: the equation word `affWord` of the gate `Reg.argB`
becomes the equation `Reg.eqnIdx`, the gate bit is cleared and the auxiliary bit set
(`exec_moveAffineCode`). -/
def moveAffineCode : Code .standard 32 :=
  .seq maRead (.seq argWordCode (.seq maMid (.seq argWordCode (.seq maWord
    (.seq setEqnCode (.seq (clearMaskAt 2) (setMaskAt 1)))))))

private theorem exec_maWord {w N J : ℕ} (r : GateRow) (y : Data 32)
    (ht : y.regs Reg.argD = r.tt) (hl : y.regs Reg.tmp₁ = argWord N r.left)
    (hr : y.regs Reg.result = argWord N r.right) (hJ : y.regs Reg.argB = J)
    (hN : y.regs Reg.argN = N) (hJN : J < N) (h4 : 4 ≤ w) (hw : N + 2 ≤ w)
    (hrow : RowLt N r) :
    ∃ z, ExecWithin w maWord y z 22 ∧ z.mem = y.mem ∧ z.regs Reg.passWord = affWord N r J ∧
      ∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.passWord → z.regs j = y.regs j := by
  obtain ⟨ht16, hlN, hrN⟩ := hrow
  have hpw : 2 ^ (N + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hA := argWord_lt hlN
  have hB := argWord_lt hrN
  have hJ1 : 2 ^ J < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hN1 : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hN2 : 2 ^ (N + 1) < 2 ^ (N + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h16 : 16 ≤ 2 ^ w := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h4
  have hc0 : r.tt &&& 1 = (r.tt.testBit 0).toNat := by
    simpa using Nat.shiftRight_and_one r.tt 0
  have hfw : Fits w (2 ^ (N + 2) - 1) := by change _ < 2 ^ w; omega
  unfold maWord
  cases h0 : r.tt.testBit 0 <;> cases h1 : r.tt.testBit 1 <;> cases h2 : r.tt.testBit 2 <;>
    wram_exec * [ht, hl, hr, hJ, hN, hc0, h0, h1, h2, Nat.shiftRight_and_one, Nat.shiftLeft_eq,
      one_mul, zero_mul, Nat.xor_zero, Nat.zero_xor, Nat.xor_self, Bool.toNat_false,
      Bool.toNat_true] <;>
    exact ⟨rfl, by wram_simp; simp [affWord, h0, h1, h2], fun j hj h₁ => by
      have := not_mem_lowRegs hj; wram_simp⟩

/-- **`moveAffine` on the memory image.** With the gate name `J < L.N` in `Reg.argB` and the
equation name `e < L.E` in `Reg.eqnIdx`, for a gate row of `J` within range, a word-sized gate
mask and auxiliary mask and `L.N` gate rows, `moveAffineCode` turns the image of `P` at the
layout `L` into the image of `P.moveAffine L.N J e` within `73` instructions, at every width
`w ≥ max 4 (L.N + 2)` at which `L.phiAddr 0` fits. It changes no register from `14` on except
`Reg.argA`, `Reg.argD`, `Reg.passWord`, `Reg.tmp₁` and `Reg.tmp₂`, and no cell below `L.base` or
from `L.phiAddr 0` on. -/
theorem exec_moveAffineCode {w J e : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hJ : x.regs Reg.argB = J)
    (he : x.regs Reg.eqnIdx = e) (hJN : J < L.N) (heE : e < L.E) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem)
    (hgl : P.gateRows.length = L.N) (hrow : RowLt L.N (P.gateRows.getD J ⟨0, 0, 0⟩))
    (hgates : Fits w P.gates) (haux : Fits w P.aux) :
    ∃ y, ExecWithin w moveAffineCode x y 73 ∧ Stored L (P.moveAffine L.N J e) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argD → i ≠ Reg.passWord →
        i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ → y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.phiAddr, Nat.add_zero] at *
  set r := P.gateRows.getD J ⟨0, 0, 0⟩ with hrdef
  obtain ⟨a₁, a₂, a₃⟩ := (hI.gateRow (by omega : J < P.gateRows.length)).words
  dsimp only [Layout.rowAddr, Nat.mul_zero, Nat.add_zero] at a₁ a₂ a₃
  have hn1 : Fits w (2 ^ (N + 1) - 1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hfJ : Fits w (2 ^ J) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold moveAffineCode
  wram_exec * [maRead, a₁, a₂, a₃]
  wram_call (exec_argWordCode (N := N) (a := r.left)) [hrow.2.1, h4, hn1] with y₂ ⟨m₂, f₂, w₂⟩
  wram_exec * [maMid]
  wram_call (exec_argWordCode (N := N) (a := r.right)) [hrow.2.2, h4, hn1] with y₄ ⟨m₄, f₄, w₄⟩
  wram_call (exec_maWord r (N := N) (J := J)) [hJN, h4, hw, hrow] with y₅ ⟨m₅, p₅, f₅⟩
  have hm₅ : y₅.mem = x.mem := by mem_frame
  wram_call (exec_setEqnCode (L := ⟨b, N, E, n⟩) (e := e) (u := affWord N r J)) [Layout.eqnAddr]
    with y₆ ⟨m₆, f₆⟩
  dsimp only [Layout.eqnAddr] at m₆
  have hI₆ : Stored ⟨b, N, E, n⟩ { P with eqnRows := P.eqnRows.set e (affWord N r J) } y₆.mem := by
    rw [m₆, hm₅]
    exact hI.setEqn hgl.le heE _
  wram_call (exec_clearMaskAt (k := 2) (b := b) (i := J)) [hI₆.gates, hgates, hfJ]
    with y₇ ⟨m₇, f₇⟩
  have hI₇ : Stored ⟨b, N, E, n⟩
      { P with eqnRows := P.eqnRows.set e (affWord N r J), gates := clearBit P.gates J }
      y₇.mem := by
    rw [m₇, hI₆.gates]
    exact hI₆.withGates _
  wram_call (exec_setMaskAt (k := 1) (b := b) (i := J)) [hI₇.aux, haux, hfJ] with y₈ ⟨m₈, f₈⟩
  refine ⟨by omega, ?_, fun i hi h₁ h₂ h₃ h₄ h₅ => ?_, by mem_frame⟩
  · rw [m₈, hI₇.aux]
    exact hI₇.withAux _
  · have := not_mem_lowRegs hi
    regs_frame

/-! ### Restriction: filtering the pair records -/

/-- Read index. -/
private abbrev fJ : Fin 32 := 0
/-- Write index. -/
private abbrev fK : Fin 32 := 1
/-- Constant one. -/
private abbrev fOne : Fin 32 := 3
/-- Constant two. -/
private abbrev fTwo : Fin 32 := 4
/-- Address of the record read. -/
private abbrev fA : Fin 32 := 5
/-- First word of the record read. -/
private abbrev fC₁ : Fin 32 := 6
/-- Address of its second word. -/
private abbrev fA₁ : Fin 32 := 7
/-- Second word of the record read. -/
private abbrev fC₂ : Fin 32 := 8
/-- A name of the record read. -/
private abbrev fQ : Fin 32 := 9
/-- Address of the record written. -/
private abbrev fD : Fin 32 := 13

/-- Start of the filter: `pairBase` (the count address in `wT`, the count in `wQ`, the record base
in `wS`), then both indices `0` and the constants. -/
private def pfStart : Code .standard 32 :=
  .seq pairBase (ram[ fJ ← #0; fK ← #0; fOne ← #1; fTwo ← #2 ])

open Reg in
/-- One record: copy it to the write index if neither of its names is `Reg.passVar`. -/
private def pfBody : Code .standard 32 := ram[
  fA ← fJ + fJ; fA ← wS + fA; fC₁ ← *fA; fA₁ ← fA + fOne; fC₂ ← *fA₁;
  fQ ← fC₁ / fTwo;
  if fQ = passVar then [ sC ← sC ] else [ fQ ← fC₂ / fTwo;
    if fQ = passVar then [ sC ← sC ] else [ fD ← fK + fK; fD ← wS + fD; *fD ← fC₁;
      fD ← fD + fOne; *fD ← fC₂; fK ← fK + fOne ] ];
  fJ ← fJ + fOne ]

/-- Keep the pair records avoiding `Reg.passVar`, in order, and store their count
(`exec_pairFilterCode`). -/
private def pairFilterCode : Code .standard 32 :=
  .seq pfStart (.seq (.loop (.lt fJ wQ) pfBody) (ram[ *wT ← fK ]))

/-- **Filtering the pair records on the memory image.** Let the caller's state hold the base
address `L.base`, the name bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter
rows and a name `x` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.passVar`, and let
the memory hold the image of `P` at the layout `L`, with `L.N` gate rows, `L.E` equation words,
`L.n` parameter rows and `m = P.pairs.length` word-sized pair records. At every width at which the
end `L.pairAddr m 0` of the records fits, `pairFilterCode` leaves the image of the state with the
pair records `P.pairs.filter (pairAvoids x)` within `20 m + 17` instructions. It changes no
register from `14` on, and no cell other than the count and the `2 m` record words. -/
private theorem exec_pairFilterCode {w x : ℕ} {L : Layout} {P : PackedState} (y₀ : Data 32)
    (hb : y₀.regs Reg.base = L.base) (hN : y₀.regs Reg.argN = L.N) (hE : y₀.regs Reg.numE = L.E)
    (hn : y₀.regs Reg.numIn = L.n) (hx : y₀.regs Reg.passVar = x)
    (haddr : Fits w (L.pairAddr P.pairs.length 0))
    (hpf : ∀ c ∈ P.pairs, Fits w c.1 ∧ Fits w c.2) (hI : Stored L P y₀.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (hpl : P.phiRows.length = L.n) :
    ∃ y, ExecWithin w pairFilterCode y₀ y (20 * P.pairs.length + 17) ∧
      Stored L { P with pairs := P.pairs.filter (pairAvoids x) } y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = y₀.regs i) ∧
      ∀ c, c ≠ L.base + 4 → (c < L.pairAddr 0 0 ∨ L.pairAddr P.pairs.length 0 ≤ c) →
        y.mem c = y₀.mem c := by
  have hpres : ∀ i : Fin 32, 14 ≤ i.val → pairFilterCode.Preserves i := by decide
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.pairAddr, Nat.mul_zero, Nat.add_zero] at *
  set m := P.pairs.length
  set R := b + 5 + 3 * N + E + n
  set F : ℕ → List (ℕ × ℕ) := fun j => (P.pairs.take j).filter (pairAvoids x)
  have hcnt : y₀.mem (b + 4) = m := hI.pairCount
  obtain ⟨y, hy, hIy, hfy⟩ : ∃ y, ExecWithin w pairFilterCode y₀ y (20 * m + 17) ∧
      Stored ⟨b, N, E, n⟩ { P with pairs := P.pairs.filter (pairAvoids x) } y.mem ∧
      ∀ c, c ≠ b + 4 → (c < R ∨ R + 2 * m ≤ c) → y.mem c = y₀.mem c := by
    refine WP.exists_execWithin ?_
    unfold pairFilterCode pfStart
    wram_call (exec_pairBase (L := ⟨b, N, E, n⟩) (m := m) y₀ ..) framed [hcnt, Layout.pairAddr]
      with v₁ m₁ ⟨hm₁, ht₁, hq₁, hs₁, -⟩
    have hs₁' : v₁ wS = R := hs₁
    wram_exec *
    wram_loop_count
      (fun j z => z.regs fK = (F j).length ∧
        (∀ i < (F j).length, z.mem (R + 2 * i) = ((F j).getD i (0, 0)).1 ∧
          z.mem (R + 2 * i + 1) = ((F j).getD i (0, 0)).2) ∧
        ∀ c, (c < R ∨ R + 2 * j ≤ c) → z.mem c = y₀.mem c) limit m cost 18 [hq₁, hm₁]
    · simp [F]
    · intro j hj v mem hidx ⟨hK, hrec, hfr⟩
      set p := P.pairs[j]
      have hpD : P.pairs.getD j (0, 0) = p := List.getD_eq_getElem _ _ hj
      obtain ⟨o₁, o₂⟩ : y₀.mem (R + 2 * j) = p.1 ∧ y₀.mem (R + 2 * j + 1) = p.2 :=
        hpD ▸ hI.pair hj
      have hc₁ : mem (R + (j + j)) = p.1 := by
        rw [hfr _ (.inr (by omega)), show R + (j + j) = R + 2 * j by omega, o₁]
      have hc₂ : mem (R + (j + j) + 1) = p.2 := by
        rw [hfr _ (.inr (by omega)), show R + (j + j) + 1 = R + 2 * j + 1 by omega, o₂]
      obtain ⟨hf₁, hf₂⟩ := hpf p (List.getElem_mem hj)
      have hkj : (F j).length ≤ j := (List.length_filter_le _ _).trans (List.length_take_le _ _)
      have hFs : F (j + 1) = F j ++ if pairAvoids x p then [p] else [] := by
        simp only [F, List.take_succ_eq_append_getElem hj, List.filter_append]
        change F j ++ [p].filter (pairAvoids x) = _
        cases h : pairAvoids x p <;> simp [F, h]
      by_cases h₁ : p.1 / 2 = x
      · have hF' : F (j + 1) = F j := by simp [hFs, pairAvoids, h₁]
        wram_exec * [pfBody, hidx, hK, hs₁', hc₁, hc₂, h₁]
        exact ⟨by wram_simp, by wram_simp [hK, hF'],
          by simpa only [hF', Data.set_mem_apply, Data.havoc_mem] using hrec,
          fun c hc => by wram_simp [hfr c (by omega)]⟩
      · by_cases h₂ : p.2 / 2 = x
        · have hF' : F (j + 1) = F j := by simp [hFs, pairAvoids, h₂]
          wram_exec * [pfBody, hidx, hK, hs₁', hc₁, hc₂, h₁, h₂]
          exact ⟨by wram_simp, by wram_simp [hK, hF'],
            by simpa only [hF', Data.set_mem_apply, Data.havoc_mem] using hrec,
            fun c hc => by wram_simp [hfr c (by omega)]⟩
        · have hF' : F (j + 1) = F j ++ [p] := by simp [hFs, pairAvoids, h₁, h₂]
          wram_exec * [pfBody, hidx, hK, hs₁', hc₁, hc₂, h₁, h₂]
          refine ⟨by wram_simp, by wram_simp [hF', List.length_append, List.length_singleton],
            fun i hi => ?_, fun c hc => by wram_simp [hfr c (by omega)]⟩
          simp only [hF', List.length_append, List.length_singleton] at hi ⊢
          rcases Nat.lt_or_ge i (F j).length with hik | hik
          · rw [List.getD_append _ _ _ _ hik]
            exact ⟨by wram_simp [(hrec i hik).1], by wram_simp [(hrec i hik).2]⟩
          · obtain rfl : i = (F j).length := by omega
            rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
            exact ⟨by wram_simp, by wram_simp⟩
    · rintro v mem hidx ⟨hK, hrec, hfr⟩
      wram_exec * [ht₁, hK]
      have hFm : F m = P.pairs.filter (pairAvoids x) := by simp [F, m]
      refine ⟨Stored.setPairs hI hgl hel hpl _ (by wram_simp [hFm]) (fun i hi => ?_)
        (fun c h₄ hc => ?_), fun c h₄ hc => by wram_simp [hfr c (by omega)]⟩
      · rw [← hFm] at hi ⊢
        refine ⟨?_, ?_⟩
        · wram_simp [Layout.pairAddr]
          exact (hrec i hi).1
        · wram_simp [Layout.pairAddr]
          exact (hrec i hi).2
      · dsimp only [Layout.pairAddr, Nat.mul_zero, Nat.add_zero] at hc
        wram_simp [hfr c (.inl hc)]
  exact ⟨y, hy, hIy, fun i hi => hy.regs_eq (hpres i hi), hfy⟩

/-- `PackedState.restrictAvoid` on the image: the substitution step for the parameter
`Reg.passVar`, the substitution pass on the parameter rows with the row of the literal that the
substitution step leaves in `Reg.passWord`, the parameter bit, and the pair records avoiding the
parameter (`exec_restrictCode`). -/
def restrictCode : Code .standard 32 :=
  .seq substStateCode (.seq swPhi (.seq substPass
    (.seq (.op (.copy Reg.argB Reg.passVar)) (.seq (clearMaskAt 0) pairFilterCode))))

/-- Register exceptions in the frame for `exec_restrictCode`. -/
abbrev restrictChanged : List (Fin 32) :=
  [Reg.passBase, Reg.passLen, Reg.passWord, Reg.argA, Reg.argB, Reg.argD]

/-- **`restrictAvoid` on the memory image.** Let the caller's state hold the base address
`L.base`, the name bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter rows,
a parameter `x < L.N`, an argument code `la < L.N + 2` and a negation bit `ln ≤ 1` in `Reg.base`,
`Reg.argN`, `Reg.numE`, `Reg.numIn`, `Reg.passVar`, `Reg.argB` and `Reg.argC`, and let the memory
hold the image of `P` at the layout `L`, with `L.N` gate rows, `L.E` equation words below
`2 ^ (L.N + 2)`, `L.n` parameter rows below `2 ^ (L.N + 1)`, word-sized truth tables, output code,
parameter mask and pair records. At every width `w ≥ max 4 (L.N + 2)` at which the end
`L.pairAddr m 0` of the pair records fits, where `m` is the number of pair records, `restrictCode`
leaves the image of `P.restrictAvoid L.N x la ln` within `37 L.N + 14 L.E + 14 L.n + 20 m + 93`
instructions. It changes no register from `14` on except `Reg.passBase`, `Reg.passLen`,
`Reg.passWord`, `Reg.argA`, `Reg.argB` and `Reg.argD`, and no cell below `L.base` or from
`L.pairAddr m 0` on. -/
theorem exec_restrictCode {w x la ln : ℕ} {L : Layout} {P : PackedState} (y₀ : Data 32)
    (hb : y₀.regs Reg.base = L.base) (hN : y₀.regs Reg.argN = L.N) (hE : y₀.regs Reg.numE = L.E)
    (hn : y₀.regs Reg.numIn = L.n) (hx : y₀.regs Reg.passVar = x) (hla : y₀.regs Reg.argB = la)
    (hln : y₀.regs Reg.argC = ln) (hxN : x < L.N) (haN : la < L.N + 2) (hln1 : ln ≤ 1)
    (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w) (haddr : Fits w (L.pairAddr P.pairs.length 0))
    (hI : Stored L P y₀.mem) (hgl : P.gateRows.length = L.N)
    (hel : P.eqnRows.length = L.E) (hpl : P.phiRows.length = L.n)
    (htt : ∀ r ∈ P.gateRows, Fits w r.tt) (heq : ∀ e ∈ P.eqnRows, e < 2 ^ (L.N + 2))
    (hout : Fits w P.out) (hpar : Fits w P.params) (hphi : ∀ r ∈ P.phiRows, r < 2 ^ (L.N + 1))
    (hpf : ∀ c ∈ P.pairs, Fits w c.1 ∧ Fits w c.2) :
    ∃ y, ExecWithin w restrictCode y₀ y
        (37 * L.N + 14 * L.E + 14 * L.n + 20 * P.pairs.length + 93) ∧
      Stored L (P.restrictAvoid L.N x la ln) y.mem ∧
      Set.EqOn y.regs y₀.regs (keptRegs restrictChanged) ∧
      ∀ c, (c < L.base ∨ L.pairAddr P.pairs.length 0 ≤ c) → y.mem c = y₀.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.pairAddr, Nat.add_zero] at *
  have hn1 : Fits w (2 ^ (N + 1) - 1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hfx : Fits w (2 ^ x) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hphi₀ : Fits w (Layout.phiAddr ⟨b, N, E, n⟩ 0) := by dsimp only [Layout.phiAddr]; fits
  have hphiN : Fits w (b + 5 + 3 * N + E + P.phiRows.length) := by fits
  have hgl₁ : (P.subst N x la ln).gateRows.length = N := by simp [PackedState.subst, hgl]
  have hel₁ : (P.subst N x la ln).eqnRows.length = E := by simp [PackedState.subst, hel]
  let P₆ : PackedState :=
    { P.subst N x la ln with
      phiRows := P.phiRows.map (substWord x (litWordOf N la ln)),
      params := clearBit P.params x }
  have hpl₁ : P₆.phiRows.length = n := by simp [P₆, hpl]
  refine WP.exists_execWithin ?_
  unfold restrictCode
  -- the substitution step
  wram_call (exec_substStateCode (L := ⟨b, N, E, n⟩) (P := P) (v := x) (la := la) (ln := ln))
      [hxN, haN, hln1, h4, hw, hphi₀, hI, hgl, hel, htt, heq, hout]
    with y₁ ⟨I₁, u₁, r₁, f₁⟩
  -- the parameter rows
  wram_call (exec_swPhi (L := ⟨b, N, E, n⟩)) [hphi₀] with y₃ ⟨m₃, p₃, l₃, r₃⟩
  dsimp only [Layout.phiAddr, Nat.add_zero] at p₃ l₃
  have I₃ : Stored ⟨b, N, E, n⟩ (P.subst N x la ln) y₃.mem := m₃ ▸ I₁
  wram_call (exec_substPass (n := N) P.phiRows (a := b + 5 + 3 * N + E) (v := x)
        (u := litWordOf N la ln))
      [l₃.trans hpl.symm, hxN.le, litWordOf_lt haN hln1, hn1, hphiN,
        fun j hj => I₃.phiRow hj, hphi]
    with y₄ ⟨r₄, h₄, f₄⟩
  have I₄ : Stored ⟨b, N, E, n⟩ { P.subst N x la ln with
      phiRows := P.phiRows.map (substWord x (litWordOf N la ln)) } y₄.mem :=
    Stored.substPhi I₃ hgl₁ hel₁ h₄ (fun c hc => f₄ c (by rw [hpl]; exact hc))
  -- the parameter bit
  wram_exec *
  wram_call (exec_clearMaskAt (k := 0) (b := b) (i := x)) [I₄.params, hpar, hfx]
    with y₆ ⟨m₆, r₆⟩
  have I₆ : Stored ⟨b, N, E, n⟩ P₆ y₆.mem := by
    rw [m₆, Data.set_mem, Nat.add_zero, I₄.params]
    exact I₄.withParams _
  -- the pair records
  wram_call (exec_pairFilterCode (L := ⟨b, N, E, n⟩) (x := x) (P := P₆))
      [haddr, hpf, I₆, hgl₁, hel₁, hpl₁]
    with y₇ ⟨I₇, r₇, f₇⟩
  dsimp only [P₆, PackedState.subst, Layout.pairAddr, Layout.rowAddr, Layout.phiAddr, Nat.mul_zero,
    Nat.add_zero] at f₁ f₇ ⊢
  rw [hpl] at f₄
  refine ⟨by rw [hpl]; omega, I₇, fun {i} hm => ?_, by mem_frame⟩
  rcases hm with ⟨hi, hmem⟩
  simp only [restrictChanged, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hmem
  rcases hmem with ⟨h₁, h₂, h₃, h₄', h₅, h₆⟩
  regs_frame

end Cslib.Algorithms.WordRAM.Refuter4n
