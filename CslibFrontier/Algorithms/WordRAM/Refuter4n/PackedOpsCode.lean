/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCode
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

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
-/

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
    (hfr _ (by unfold Layout.rowAddr; omega)
      (by unfold Layout.rowAddr Layout.eqnAddr; omega)).trans
      (congrArg mem (by unfold Layout.rowAddr; omega))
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
    exact h.eqnRows.congr fun c hc _ =>
      hrest c (by unfold Layout.eqnAddr at hc; unfold Layout.rowAddr; omega)
  · rw [hpr]
    exact h.phiRows.congr fun c hc _ =>
      hrest c (by unfold Layout.phiAddr at hc; unfold Layout.rowAddr; omega)
  · rw [hpa]
    exact h.pairs.congr fun c hc _ =>
      hrest c (by unfold Layout.pairAddr at hc; unfold Layout.rowAddr; omega)

/-- A new parameter mask. -/
private theorem Stored.withParams (h : Stored L P mem) (a : ℕ) :
    Stored L { P with params := a } (Function.update mem L.base a) :=
  h.of_low (Function.update_self ..)
    ((Function.update_of_ne (by omega) ..).trans h.aux)
    ((Function.update_of_ne (by omega) ..).trans h.gates)
    ((Function.update_of_ne (by omega) ..).trans h.out)
    ((Function.update_of_ne (by omega) ..).trans h.pairCount)
    (fun _ hc => Function.update_of_ne (by unfold Layout.rowAddr at hc; omega) ..) rfl rfl rfl rfl

/-- A new auxiliary mask. -/
private theorem Stored.withAux (h : Stored L P mem) (a : ℕ) :
    Stored L { P with aux := a } (Function.update mem (L.base + 1) a) :=
  h.of_low ((Function.update_of_ne (by omega) ..).trans h.params)
    (Function.update_self ..)
    ((Function.update_of_ne (by omega) ..).trans h.gates)
    ((Function.update_of_ne (by omega) ..).trans h.out)
    ((Function.update_of_ne (by omega) ..).trans h.pairCount)
    (fun _ hc => Function.update_of_ne (by unfold Layout.rowAddr at hc; omega) ..) rfl rfl rfl rfl

/-- A new gate mask. -/
private theorem Stored.withGates (h : Stored L P mem) (a : ℕ) :
    Stored L { P with gates := a } (Function.update mem (L.base + 2) a) :=
  h.of_low ((Function.update_of_ne (by omega) ..).trans h.params)
    ((Function.update_of_ne (by omega) ..).trans h.aux)
    (Function.update_self ..)
    ((Function.update_of_ne (by omega) ..).trans h.out)
    ((Function.update_of_ne (by omega) ..).trans h.pairCount)
    (fun _ hc => Function.update_of_ne (by unfold Layout.rowAddr at hc; omega) ..) rfl rfl rfl rfl

/-- New equation words `er` and parameter rows `pr` for the masks, gate rows and pair records of
`P`, a state with at most `L.N` gate rows, in a memory that agrees with `mem` outside the equation
table and the parameter rows. -/
private theorem Stored.setRows (h : Stored L P mem) (hgl : P.gateRows.length ≤ L.N)
    (er pr : List ℕ) (he : ∀ e < er.length, mem' (L.eqnAddr e) = er.getD e 0)
    (hp : ∀ i < pr.length, mem' (L.phiAddr i) = pr.getD i 0)
    (hfr : ∀ c, (c < L.eqnAddr 0 ∨ L.phiAddr L.n ≤ c) → mem' c = mem c) :
    Stored L { P with eqnRows := er, phiRows := pr } mem' := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.low_of_eq fun k hk =>
    hfr (L.base + k) (.inl (by unfold Layout.eqnAddr; omega))
  refine Stored.of_words h₀ h₁ h₂ h₃
    ((hfr (L.base + 4) (.inl (by unfold Layout.eqnAddr; omega))).trans h.pairCount)
    (fun _ hJ => h.gateRows_of_eq hgl (fun c _ hc => hfr c (.inl hc)) hJ) he hp (fun k hk => ?_)
  obtain ⟨p₁, p₂⟩ := h.pair hk
  exact ⟨(hfr (L.pairAddr k 0) (.inr (by unfold Layout.phiAddr Layout.pairAddr; omega))).trans p₁,
    (hfr (L.pairAddr k 1) (.inr (by unfold Layout.phiAddr Layout.pairAddr; omega))).trans p₂⟩

/-- A new equation word at the name `e < L.E`, for a state with at most `L.N` gate rows. If `P`
has no equation word `e`, the state is the same and the cell written is one that `Stored` does not
read. -/
private theorem Stored.setEqn {e : ℕ} (h : Stored L P mem) (hgl : P.gateRows.length ≤ L.N)
    (he : e < L.E) (u : ℕ) :
    Stored L { P with eqnRows := P.eqnRows.set e u } (Function.update mem (L.eqnAddr e) u) := by
  refine h.setRows hgl (P.eqnRows.set e u) P.phiRows (fun e' he' => ?_) (fun i hi => ?_)
    (fun c hc => Function.update_of_ne
      (by unfold Layout.eqnAddr Layout.phiAddr at hc; unfold Layout.eqnAddr; omega) ..)
  · rw [List.length_set] at he'
    by_cases hee : e' = e
    · subst hee; rw [Function.update_self, List.getD_set_self he']
    · rw [Function.update_of_ne (by unfold Layout.eqnAddr; omega), List.getD_set_ne (Ne.symm hee)]
      exact h.eqnRow he'
  · rw [Function.update_of_ne (by unfold Layout.phiAddr Layout.eqnAddr; omega)]
    exact h.phiRow hi

/-- Substitution in the parameter rows, keeping every other cell, gives the image of the state
with substituted parameter rows, for a state with `L.N` gate rows and `L.E` equation words. -/
private theorem Stored.substPhi {x u : ℕ} (h : Stored L P mem) (hgl : P.gateRows.length = L.N)
    (hel : P.eqnRows.length = L.E)
    (hphi : ∀ i < P.phiRows.length, mem' (L.phiAddr i) = substWord x u (P.phiRows.getD i 0))
    (hfr : ∀ c, (c < L.phiAddr 0 ∨ L.phiAddr L.n ≤ c) → mem' c = mem c) :
    Stored L { P with phiRows := P.phiRows.map (substWord x u) } mem' := by
  refine h.setRows hgl.le P.eqnRows (P.phiRows.map (substWord x u))
    (fun e (he : e < P.eqnRows.length) =>
      (hfr (L.eqnAddr e) (.inl (by unfold Layout.eqnAddr Layout.phiAddr; omega))).trans
        (h.eqnRow he))
    (fun i hi => ?_)
    (fun c hc => hfr c (hc.imp_left fun hc' => by
      unfold Layout.eqnAddr at hc'; unfold Layout.phiAddr; omega))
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
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.low_of_eq fun k hk =>
    hfr (L.base + k) (by omega) (by unfold Layout.pairAddr; omega)
  exact Stored.of_words h₀ h₁ h₂ h₃ hcount
    (fun _ hJ => h.gateRows_of_eq hgl.le
      (fun c hc₁ hc₂ => hfr c (by unfold Layout.rowAddr at hc₁; omega)
        (by unfold Layout.eqnAddr at hc₂; unfold Layout.pairAddr; omega)) hJ)
    (fun e (he : e < P.eqnRows.length) =>
      (hfr (L.eqnAddr e) (by unfold Layout.eqnAddr; omega)
        (by unfold Layout.eqnAddr Layout.pairAddr; omega)).trans (h.eqnRow he))
    (fun i (hi : i < P.phiRows.length) =>
      (hfr (L.phiAddr i) (by unfold Layout.phiAddr; omega)
        (by unfold Layout.phiAddr Layout.pairAddr; omega)).trans (h.phiRow hi))
    hrec

/-- A new pair record `c`, appended after the records, with the new count, for a state with `L.N`
gate rows, `L.E` equation words and `L.n` parameter rows. -/
private theorem Stored.addPair (h : Stored L P mem) (hgl : P.gateRows.length = L.N)
    (hel : P.eqnRows.length = L.E) (hpl : P.phiRows.length = L.n) (c : ℕ × ℕ) :
    Stored L (P.addPair c)
      (Function.update (Function.update (Function.update mem
        (L.pairAddr P.pairs.length 0) c.1) (L.pairAddr P.pairs.length 1) c.2) (L.base + 4)
        (P.pairs.length + 1)) := by
  have hne : ∀ a, a ≠ L.base + 4 → a ≠ L.pairAddr P.pairs.length 1 →
      a ≠ L.pairAddr P.pairs.length 0 →
      Function.update (Function.update (Function.update mem (L.pairAddr P.pairs.length 0) c.1)
        (L.pairAddr P.pairs.length 1) c.2) (L.base + 4) (P.pairs.length + 1) a = mem a :=
    fun a h₁ h₂ h₃ => by
      rw [Function.update_of_ne h₁, Function.update_of_ne h₂, Function.update_of_ne h₃]
  refine h.setPairs hgl hel hpl (P.pairs ++ [c]) ?_ (fun i hi => ?_) (fun a h₁ h₂ => ?_)
  · rw [Function.update_self, List.length_append, List.length_singleton]
  · rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i P.pairs.length with hik | hik
    · rw [List.getD_append _ _ _ _ hik]
      obtain ⟨p₁, p₂⟩ := h.pair hik
      exact ⟨(hne (L.pairAddr i 0) (by unfold Layout.pairAddr; omega)
          (by unfold Layout.pairAddr; omega) (by unfold Layout.pairAddr; omega)).trans p₁,
        (hne (L.pairAddr i 1) (by unfold Layout.pairAddr; omega)
          (by unfold Layout.pairAddr; omega) (by unfold Layout.pairAddr; omega)).trans p₂⟩
    · obtain rfl : i = P.pairs.length := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.sub_self, List.getD_cons_zero]
      exact ⟨by rw [Function.update_of_ne (by unfold Layout.pairAddr; omega),
          Function.update_of_ne (by unfold Layout.pairAddr; omega), Function.update_self],
        by rw [Function.update_of_ne (by unfold Layout.pairAddr; omega), Function.update_self]⟩
  · exact hne a h₁ (by unfold Layout.pairAddr at h₂ ⊢; omega)
      (by unfold Layout.pairAddr at h₂ ⊢; omega)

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

private theorem exec_loadMask {w b k : ℕ} (x : Data 32) (hb : x.regs Reg.base = b)
    (hf : Fits w (b + k)) :
    ∃ y, ExecWithin w
      (ram[ wT ← #k; wQ ← Reg.base + wT; Reg.argA ← *wQ ] : Code .standard 32) x y 3 ∧
      y.mem = x.mem ∧ y.regs Reg.argA = x.mem (b + k) ∧
      ∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.argA → y.regs j = x.regs j := by
  have hk : Fits w k := hf.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hb, hf, hk]
  exact ⟨rfl, by wram_simp, fun j hj h₁ => by
    fin_cases j <;> first | exact absurd hj (by decide) | exact absurd rfl h₁ | wram_simp⟩

private theorem exec_storeMask {w b k v : ℕ} (x : Data 32) (hb : x.regs Reg.base = b)
    (hv : x.regs Reg.result = v) (hf : Fits w (b + k)) :
    ∃ y, ExecWithin w
      (ram[ wT ← #k; wQ ← Reg.base + wT; *wQ ← Reg.result ] : Code .standard 32) x y 3 ∧
      y.mem = Function.update x.mem (b + k) v ∧
      ∀ j : Fin 32, 14 ≤ j.val → y.regs j = x.regs j := by
  have hk : Fits w k := hf.of_le (by omega)
  refine WP.exists_execWithin ?_
  wram_exec [hb, hv, hf, hk]
  exact ⟨by wram_simp, fun j hj => by
    fin_cases j <;> first | exact absurd hj (by decide) | wram_simp⟩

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
  obtain ⟨y₁, he₁, hm₁, ha₁, hr₁⟩ := exec_loadMask x hb hf
  obtain ⟨y₂, he₂, hm₂, hr₂, hres₂⟩ := hop y₁ ha₁ ((hr₁ _ (by decide) (by decide)).trans hi)
  obtain ⟨y₃, he₃, hm₃, hr₃⟩ := exec_storeMask y₂
    ((hr₂ _ (by decide)).trans ((hr₁ _ (by decide) (by decide)).trans hb)) hres₂ hf
  refine ⟨y₃, (he₁.seq (he₂.seq he₃)).mono (by omega), by rw [hm₃, hm₂, hm₁],
    fun j hj h₁ => ?_⟩
  rw [hr₃ j hj, hr₂ j hj, hr₁ j hj h₁]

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
  refine WP.exists_execWithin ?_
  wram_exec [setEqnCode, hb, hN, he, hu, hf]
  refine ⟨?_, fun j hj => by fin_cases j <;> first | exact absurd hj (by decide) | wram_simp⟩
  wram_simp
  exact congrArg (fun a => Function.update x.mem a u) (by omega)

/-! ### Dropping and deleting equations, deleting gates, adding pairs -/

/-- Copy a register into `Reg.argB`. -/
private theorem exec_copyArgB {w : ℕ} (src : Fin 32) (x : Data 32) :
    ∃ y, ExecWithin w (.op (.copy Reg.argB src) : Code .standard 32) x y 1 ∧ y.mem = x.mem ∧
      y.regs Reg.argB = x.regs src ∧
      ∀ j : Fin 32, j ≠ Reg.argB → y.regs j = x.regs j := by
  refine ⟨x.set Reg.argB (x.regs src), ⟨1, le_rfl, .op rfl⟩, rfl, ?_, fun j hj => ?_⟩
  · simp [Data.set]
  · simp [Data.set, Function.update_of_ne hj]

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
  obtain ⟨y₁, he₁, hm₁, hu₁, hr₁⟩ : ∃ y,
      ExecWithin w (ram[ Reg.passWord ← #0 ] : Code .standard 32) x y 1 ∧
      y.mem = x.mem ∧ y.regs Reg.passWord = 0 ∧
      ∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.passWord → y.regs j = x.regs j := by
    have h0 : Fits w 0 := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [h0]
    exact ⟨rfl, by wram_simp, fun j hj h₁ => by
      fin_cases j <;> first | exact absurd hj (by decide) | exact absurd rfl h₁ | wram_simp⟩
  obtain ⟨y₂, he₂, hm₂, hr₂⟩ := exec_setEqnCode y₁ ((hr₁ _ (by decide) (by decide)).trans hb)
    ((hr₁ _ (by decide) (by decide)).trans hN) ((hr₁ _ (by decide) (by decide)).trans he) hu₁
    (haddr.of_le (by unfold Layout.eqnAddr Layout.phiAddr; omega))
  refine ⟨y₂, (he₁.seq he₂).mono (by omega), ?_, fun j hj h₁ => ?_, fun c hc => ?_⟩
  · rw [hm₂, hm₁]; exact hI.setEqn hgl heE 0
  · rw [hr₂ j hj, hr₁ j hj h₁]
  · rw [hm₂, Function.update_of_ne
      (by unfold Layout.eqnAddr Layout.phiAddr at hc; unfold Layout.eqnAddr; omega), hm₁]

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
  obtain ⟨y₁, he₁, hm₁, hr₁⟩ := exec_clearMaskAt (k := 1) x hb hv
    (haddr.of_le (by unfold Layout.phiAddr; omega)) (by rw [hI.aux]; exact haux) hfv
  have hI₁ : Stored L { P with aux := clearBit P.aux v } y₁.mem := by
    rw [hm₁, hI.aux]; exact hI.withAux _
  obtain ⟨y₂, he₂, hI₂, hr₂, hf₂⟩ :=
    exec_dropTrivialEqnCode (P := { P with aux := clearBit P.aux v })
    y₁ ((hr₁ _ (by decide) (by decide)).trans hb) ((hr₁ _ (by decide) (by decide)).trans hN)
    ((hr₁ _ (by decide) (by decide)).trans he) heE hgl haddr hI₁
  refine ⟨y₂, (he₁.seq he₂).mono (by omega), hI₂, fun j hj h₁ h₂ => ?_, fun c hc => ?_⟩
  · rw [hr₂ j hj h₂, hr₁ j hj h₁]
  · rw [hf₂ c (by unfold Layout.eqnAddr; omega), hm₁,
      Function.update_of_ne (by unfold Layout.phiAddr at hc; omega)]

/-- The common start of `deleteGateCode` and `deleteEqnCode`: the substitution step
(`exec_substStateCode`), then the rerouted name `v` copied into `Reg.argB`. -/
private theorem exec_substStateCode_copy {w v la ln : ℕ} {L : Layout} {P : PackedState}
    (x : Data 32) (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N)
    (hE : x.regs Reg.numE = L.E) (hv : x.regs Reg.passVar = v) (hla : x.regs Reg.argB = la)
    (hln : x.regs Reg.argC = ln) (hvN : v < L.N) (haN : la < L.N + 2) (hln1 : ln ≤ 1)
    (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w) (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (htt : ∀ r ∈ P.gateRows, Fits w r.tt) (heq : ∀ e ∈ P.eqnRows, e < 2 ^ (L.N + 2))
    (hout : Fits w P.out) :
    ∃ y₁ y₂, ExecWithin w substStateCode x y₁ (37 * L.N + 14 * L.E + 49) ∧
      ExecWithin w (.op (.copy Reg.argB Reg.passVar) : Code .standard 32) y₁ y₂ 1 ∧
      Stored L (P.subst L.N v la ln) y₂.mem ∧ y₂.regs Reg.argB = v ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argD → y₂.regs i = x.regs i) ∧
      ∀ c, c ≠ L.base + 3 → (c < L.rowAddr 0 0 ∨ L.phiAddr 0 ≤ c) → y₂.mem c = x.mem c := by
  obtain ⟨y₁, he₁, hI₁, -, hr₁, hf₁⟩ := exec_substStateCode x hb hN hE hv hla
    hln hvN haN hln1 h4 hw haddr hI hgl hel htt heq hout
  obtain ⟨y₂, he₂, hm₂, hB₂, hr₂⟩ := exec_copyArgB (w := w) Reg.passVar y₁
  refine ⟨y₁, y₂, he₁, he₂, by rw [hm₂]; exact hI₁, ?_, fun i hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_,
    fun c h₃ hc => ?_⟩
  · exact hB₂.trans
      ((hr₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hv)
  · rw [hr₂ i h₅, hr₁ i hi h₁ h₂ h₃ h₄ h₆]
  · rw [hm₂]; exact hf₁ c h₃ hc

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
  obtain ⟨y₁, y₂, he₁, he₂, hI₂, hB₂, hr₂, hf₂⟩ := exec_substStateCode_copy x hb hN hE hv hla hln
    hJN haN hln1 h4 hw haddr hI hgl hel htt heq hout
  have hfJ : Fits w (2 ^ J) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hg₂ : y₂.mem (L.base + 2) = P.gates := hI₂.gates
  obtain ⟨y₃, he₃, hm₃, hr₃⟩ := exec_clearMaskAt (k := 2) y₂
    ((hr₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hb) hB₂ (haddr.of_le (by unfold Layout.phiAddr; omega))
    (by rw [hg₂]; exact hgates) hfJ
  refine ⟨y₃, (he₁.seq (he₂.seq he₃)).mono (by omega), ?_, fun i hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_,
    fun c hc => ?_⟩
  · rw [hm₃, hg₂]; exact hI₂.withGates _
  · rw [hr₃ i hi h₄, hr₂ i hi h₁ h₂ h₃ h₄ h₅ h₆]
  · rw [hm₃, Function.update_of_ne (by unfold Layout.phiAddr at hc; omega),
      hf₂ c (by unfold Layout.phiAddr at hc; omega) (by unfold Layout.rowAddr; omega)]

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
  obtain ⟨y₁, y₂, he₁, he₂, hI₂, hB₂, hr₂, hf₂⟩ := exec_substStateCode_copy x hb hN hE hv hla hln
    hvN haN hln1 h4 hw haddr hI hgl hel htt heq hout
  have hfv : Fits w (2 ^ v) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨y₃, he₃, hI₃, hr₃, hf₃⟩ := exec_dropEqnCode (P := P.subst L.N v la ln) y₂
    ((hr₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hb)
    ((hr₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hN)
    ((hr₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans he)
    hB₂ heE (le_of_eq (by simp [PackedState.subst, hgl])) haddr hfv haux hI₂
  refine ⟨y₃, (he₁.seq (he₂.seq he₃)).mono (by omega), hI₃, fun i hi h₁ h₂ h₃ h₄ h₅ h₆ => ?_,
    fun c hc => ?_⟩
  · rw [hr₃ i hi h₄ h₃, hr₂ i hi h₁ h₂ h₃ h₄ h₅ h₆]
  · rw [hf₃ c hc, hf₂ c (by unfold Layout.phiAddr at hc; omega) (by unfold Layout.rowAddr; omega)]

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
  refine WP.exists_execWithin ?_
  wram_exec [pairBase, hb, hN, hE, hn, hcnt, haddr]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp; omega, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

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
  obtain ⟨y₁, e₁, m₁, t₁, q₁, s₁, r₁⟩ := exec_pairBase x hb hN hE hn hI.pairCount
    (haddr.of_le (by unfold Layout.pairAddr; omega))
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.pairAddr, Nat.mul_zero, Nat.add_zero] at *
  set k := P.pairs.length with hk
  have f₁ : y₁.regs Reg.pairFst = c.1 := (r₁ _ (by decide)).trans h₁
  have f₂ : y₁.regs Reg.pairSnd = c.2 := (r₁ _ (by decide)).trans h₂
  have hmem : ∃ y, ExecWithin w (ram[
      sA ← wQ + wQ; wS ← wS + sA;
      *wS ← Reg.pairFst; sB ← #1; wS ← wS + sB; *wS ← Reg.pairSnd;
      wQ ← wQ + sB; *wT ← wQ ] : Code .standard 32) y₁ y 8 ∧
      y.mem = Function.update (Function.update (Function.update y₁.mem
        (b + 5 + 3 * N + E + n + 2 * k) c.1) (b + 5 + 3 * N + E + n + 2 * k + 1) c.2)
        (b + 4) (k + 1) ∧
      ∀ j : Fin 32, 14 ≤ j.val → y.regs j = y₁.regs j := by
    refine WP.exists_execWithin ?_
    wram_exec [t₁, q₁, s₁, f₁, f₂, haddr]
    refine ⟨?_, fun j hj => by fin_cases j <;> first | exact absurd hj (by decide) | wram_simp⟩
    wram_simp
    funext a
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega
  obtain ⟨y, e₂, hm, hr₂⟩ := hmem
  have hy : ExecWithin w addPairCode x y 18 := (e₁.seq e₂).mono (by omega)
  have hr : ∀ j : Fin 32, 14 ≤ j.val → y.regs j = x.regs j := fun j hj =>
    (hr₂ j hj).trans (r₁ j hj)
  refine ⟨y, hy, ?_, hr, fun a ha₁ ha₂ => ?_⟩
  · rw [hm, m₁]; exact hI.addPair hgl hel hpl c
  · rw [hm, Function.update_of_ne ha₁, Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), m₁]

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
  refine WP.exists_execWithin ?_
  wram_exec [swPhi, hb, hN, hE, hn, hf]
  exact ⟨rfl, by wram_simp; omega, by wram_simp, fun i hi h₁ h₂ => by
    fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
      exact absurd rfl h₂ | wram_simp⟩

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
  have hf0 : Fits w (b + 0) := haddr.of_le (by omega)
  have hf1 : Fits w (b + 1) := haddr.of_le (by omega)
  -- the two masks
  obtain ⟨y₁, e₁, m₁, B₁, r₁⟩ := exec_copyArgB (w := w) Reg.passVar y₀
  obtain ⟨y₂, e₂, m₂, r₂⟩ := exec_clearMaskAt (k := 0) y₁ ((r₁ _ (by decide)).trans hb)
    (B₁.trans hx) hf0 (by rw [m₁, Nat.add_zero, hI.params]; exact hpar) hfx
  have hI₂ : Stored ⟨b, N, E, n⟩ { P with params := clearBit P.params x } y₂.mem := by
    rw [m₂, m₁, Nat.add_zero, hI.params]; exact hI.withParams _
  obtain ⟨y₃, e₃, m₃, B₃, r₃⟩ := exec_copyArgB (w := w) Reg.argQ y₂
  have hk₃ (i : Fin 32) (hi : 14 ≤ i.val) (h₁ : i ≠ Reg.argA) (h₂ : i ≠ Reg.argB) :
      y₃.regs i = y₀.regs i := by
    rw [r₃ i h₂, r₂ i hi h₁, r₁ i h₂]
  obtain ⟨y₄, e₄, m₄, r₄⟩ := exec_setMaskAt (k := 0) y₃
    ((hk₃ _ (by decide) (by decide) (by decide)).trans hb)
    (B₃.trans ((r₂ _ (by decide) (by decide)).trans ((r₁ _ (by decide)).trans hQ))) hf0
    (by
      rw [m₃, Nat.add_zero, hI₂.params]
      exact Nat.xor_lt_two_pow hpar (Nat.lt_of_le_of_lt Nat.and_le_left hpar)) hfQ
  have hI₄ : Stored ⟨b, N, E, n⟩ { P with params := setBit (clearBit P.params x) Q } y₄.mem := by
    rw [m₄, m₃, Nat.add_zero, hI₂.params]; exact hI₂.withParams _
  obtain ⟨y₅, e₅, m₅, r₅⟩ := exec_clearMaskAt (k := 1) y₄
    ((r₄ _ (by decide) (by decide)).trans ((hk₃ _ (by decide) (by decide) (by decide)).trans hb))
    ((r₄ _ (by decide) (by decide)).trans
      (B₃.trans ((r₂ _ (by decide) (by decide)).trans ((r₁ _ (by decide)).trans hQ))))
    hf1 (by rw [hI₄.aux]; exact haux) hfQ
  have hI₅ : Stored ⟨b, N, E, n⟩
      { P with params := setBit (clearBit P.params x) Q, aux := clearBit P.aux Q } y₅.mem := by
    rw [m₅, hI₄.aux]; exact hI₄.withAux _
  obtain ⟨y₆, e₆, m₆, B₆, r₆⟩ := exec_copyArgB (w := w) Reg.passVar y₅
  have hk₆ (i : Fin 32) (hi : 14 ≤ i.val) (h₁ : i ≠ Reg.argA) (h₂ : i ≠ Reg.argB) :
      y₆.regs i = y₀.regs i := by
    rw [r₆ i h₂, r₅ i hi h₁, r₄ i hi h₁, hk₃ i hi h₁ h₂]
  obtain ⟨y₇, e₇, m₇, r₇⟩ := exec_setMaskAt (k := 1) y₆
    ((hk₆ _ (by decide) (by decide) (by decide)).trans hb)
    (B₆.trans ((r₆ _ (by decide)).symm.trans
      ((hk₆ _ (by decide) (by decide) (by decide)).trans hx))) hf1
    (by
      rw [m₆, hI₅.aux]
      exact Nat.xor_lt_two_pow haux (Nat.lt_of_le_of_lt Nat.and_le_left haux)) hfx
  have hI₇ : Stored ⟨b, N, E, n⟩
      { P with params := setBit (clearBit P.params x) Q, aux := setBit (clearBit P.aux Q) x }
      y₇.mem := by
    rw [m₇, m₆, hI₅.aux]; exact hI₅.withAux _
  have hk₇ (i : Fin 32) (hi : 14 ≤ i.val) (h₁ : i ≠ Reg.argA) (h₂ : i ≠ Reg.argB) :
      y₇.regs i = y₀.regs i := by
    rw [r₇ i hi h₁, hk₆ i hi h₁ h₂]
  -- the parameter rows
  obtain ⟨y₈, e₈, m₈, p₈, l₈, r₈⟩ := exec_swPhi (L := ⟨b, N, E, n⟩) y₇
    ((hk₇ _ (by decide) (by decide) (by decide)).trans hb)
    ((hk₇ _ (by decide) (by decide) (by decide)).trans hN)
    ((hk₇ _ (by decide) (by decide) (by decide)).trans hE)
    ((hk₇ _ (by decide) (by decide) (by decide)).trans hn)
    (haddr.of_le (by dsimp only [Layout.phiAddr]; omega))
  dsimp only [Layout.phiAddr, Nat.add_zero] at p₈ l₈
  have hn1 : Fits w (2 ^ (N + 1) - 1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hmem₈ : ∀ c, (c < b + 5 + 3 * N + E ∨ b + 5 + 3 * N + E + n ≤ c) → c ≠ b → c ≠ b + 1 →
      y₈.mem c = y₀.mem c := fun c _ h₀ h₁ => by
    rw [m₈, m₇, Function.update_of_ne h₁, m₆, m₅, Function.update_of_ne h₁, m₄,
      Function.update_of_ne (by omega), m₃, m₂, Function.update_of_ne (by omega), m₁]
  obtain ⟨y₉, e₉, r₉, h₉, f₉⟩ := exec_substPass (n := N) P.phiRows y₈ p₈ (l₈.trans hpl.symm)
    ((r₈ _ (by decide) (by decide) (by decide)).trans
      ((hk₇ _ (by decide) (by decide) (by decide)).trans hx))
    ((r₈ _ (by decide) (by decide) (by decide)).trans
      ((hk₇ _ (by decide) (by decide) (by decide)).trans hu))
    hxN.le huN hn1 (by rw [hpl]; exact haddr)
    (fun j hj => by
      rw [m₈]; exact hI₇.phiRow hj) hphi
  refine ⟨y₉, ?_, ?_, fun i hi h₁ h₂ h₃ h₄ => ?_, fun c h₀ h₁ hc => ?_⟩
  · refine (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq (e₈.seq
      e₉)))))))).mono ?_
    rw [hpl]; omega
  · refine Stored.substPhi hI₇ hgl hel (fun i hi => h₉ i hi) (fun c hc => ?_)
    rw [f₉ c (by rw [hpl]; exact hc), m₈]
  · rw [r₉ i hi, r₈ i hi h₁ h₂, hk₇ i hi h₃ h₄]
  · rw [f₉ c (by rw [hpl]; exact hc), hmem₈ c hc h₀ h₁]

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
  refine WP.exists_execWithin ?_
  unfold maWord
  cases h0 : r.tt.testBit 0 <;> cases h1 : r.tt.testBit 1 <;> cases h2 : r.tt.testBit 2 <;>
    wram_exec [ht, hl, hr, hJ, hN, hc0, h0, h1, h2, Nat.shiftRight_and_one, Nat.shiftLeft_eq,
      one_mul, zero_mul, Nat.xor_zero, Nat.zero_xor, Nat.xor_self, Bool.toNat_false,
      Bool.toNat_true] <;>
    exact ⟨rfl, by wram_simp; simp [affWord, h0, h1, h2], fun j hj h₁ => by
      fin_cases j <;> first | exact absurd hj (by decide) | exact absurd rfl h₁ | wram_simp⟩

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
  obtain ⟨g₁, g₂, g₃⟩ : GateRowAt (b + 5) J r x.mem := hI.gateRow (by omega)
  have hn1 : Fits w (2 ^ (N + 1) - 1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  -- read the row
  obtain ⟨y₁, e₁, m₁, t₁, l₁, r₁, f₁⟩ : ∃ y, ExecWithin w maRead x y 11 ∧ y.mem = x.mem ∧
      y.regs Reg.argD = r.tt ∧ y.regs Reg.argA = r.left ∧ y.regs Reg.tmp₂ = r.right ∧
      ∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.argA → j ≠ Reg.argD → j ≠ Reg.tmp₂ →
        y.regs j = x.regs j := by
    have a₁ : x.mem (b + 5 + (J + J + J)) = r.tt := by
      rw [show b + 5 + (J + J + J) = b + 5 + 3 * J by omega]; exact g₁
    have a₂ : x.mem (b + 5 + (J + J + J) + 1) = r.left := by
      rw [show b + 5 + (J + J + J) + 1 = b + 5 + 3 * J + 1 by omega]; exact g₂
    have a₃ : x.mem (b + 5 + (J + J + J) + 1 + 1) = r.right := by
      rw [show b + 5 + (J + J + J) + 1 + 1 = b + 5 + 3 * J + 2 by omega]; exact g₃
    have hf : Fits w (b + 5 + (J + J + J) + 1 + 1) := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [maRead, hb, hJ, a₁, a₂, a₃, hf]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun j hj h₁ h₂ h₃ => by
      fin_cases j <;> first | exact absurd hj (by decide) | exact absurd rfl h₁ |
        exact absurd rfl h₂ | exact absurd rfl h₃ | wram_simp⟩
  obtain ⟨ht16, hlN, hrN⟩ := hrow
  have hN₁ : y₁.regs Reg.argN = N := (f₁ _ (by decide) (by decide) (by decide) (by decide)).trans hN
  obtain ⟨y₂, e₂, m₂, f₂, w₂⟩ := exec_argWordCode y₁ l₁ hN₁ hlN h4 hn1
  obtain ⟨y₃, e₃, m₃, a₃, b₃, f₃⟩ : ∃ y, ExecWithin w maMid y₂ y 2 ∧ y.mem = y₂.mem ∧
      y.regs Reg.tmp₁ = argWord N r.left ∧ y.regs Reg.argA = r.right ∧
      ∀ j : Fin 32, 14 ≤ j.val → j ≠ Reg.tmp₁ → j ≠ Reg.argA → y.regs j = y₂.regs j := by
    have hr₂ : y₂.regs Reg.tmp₂ = r.right := (f₂ _ (by decide)).trans r₁
    refine WP.exists_execWithin ?_
    wram_exec [maMid, w₂, hr₂]
    exact ⟨rfl, by wram_simp, by wram_simp, fun j hj h₁ h₂ => by
      fin_cases j <;> first | exact absurd hj (by decide) | exact absurd rfl h₁ |
        exact absurd rfl h₂ | wram_simp⟩
  obtain ⟨y₄, e₄, m₄, f₄, w₄⟩ := exec_argWordCode y₃ b₃
    ((f₃ _ (by decide) (by decide) (by decide)).trans ((f₂ _ (by decide)).trans hN₁)) hrN h4 hn1
  have hk₄ (j : Fin 32) (hj : 14 ≤ j.val) (h₁ : j ≠ Reg.argA) (h₂ : j ≠ Reg.argD)
      (h₃ : j ≠ Reg.tmp₂) (h₄ : j ≠ Reg.tmp₁) : y₄.regs j = x.regs j := by
    rw [f₄ j hj, f₃ j hj h₄ h₁, f₂ j hj, f₁ j hj h₁ h₂ h₃]
  obtain ⟨y₅, e₅, m₅, p₅, f₅⟩ := exec_maWord r y₄
    ((f₄ _ (by decide)).trans ((f₃ _ (by decide) (by decide) (by decide)).trans
      ((f₂ _ (by decide)).trans t₁)))
    ((f₄ _ (by decide)).trans a₃) w₄
    ((hk₄ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJ)
    ((hk₄ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN) hJN h4 hw
    ⟨ht16, hlN, hrN⟩
  have hk₅ (j : Fin 32) (hj : 14 ≤ j.val) (h₁ : j ≠ Reg.argA) (h₂ : j ≠ Reg.argD)
      (h₃ : j ≠ Reg.tmp₂) (h₄ : j ≠ Reg.tmp₁) (h₅ : j ≠ Reg.passWord) :
      y₅.regs j = x.regs j := by
    rw [f₅ j hj h₅, hk₄ j hj h₁ h₂ h₃ h₄]
  have hm₅ : y₅.mem = x.mem := by rw [m₅, m₄, m₃, m₂, m₁]
  -- store the word, then the masks
  obtain ⟨y₆, e₆, m₆, f₆⟩ := exec_setEqnCode (L := ⟨b, N, E, n⟩) y₅
    ((hk₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb)
    ((hk₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN)
    ((hk₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans he)
    p₅ (haddr.of_le (by dsimp only [Layout.eqnAddr]; omega))
  have hI₆ : Stored ⟨b, N, E, n⟩ { P with eqnRows := P.eqnRows.set e (affWord N r J) } y₆.mem := by
    rw [m₆, hm₅]; exact hI.setEqn hgl.le heE _
  have hfJ : Fits w (2 ^ J) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hB₆ : y₆.regs Reg.argB = J :=
    (f₆ _ (by decide)).trans
      ((hk₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hJ)
  have hb₆ : y₆.regs Reg.base = b :=
    (f₆ _ (by decide)).trans
      ((hk₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb)
  obtain ⟨y₇, e₇, m₇, f₇⟩ := exec_clearMaskAt (k := 2) y₆ hb₆ hB₆ (haddr.of_le (by omega))
    (by rw [hI₆.gates]; exact hgates) hfJ
  have hI₇ : Stored ⟨b, N, E, n⟩
      { P with eqnRows := P.eqnRows.set e (affWord N r J), gates := clearBit P.gates J }
      y₇.mem := by
    rw [m₇, hI₆.gates]; exact hI₆.withGates _
  obtain ⟨y₈, e₈, m₈, f₈⟩ := exec_setMaskAt (k := 1) y₇
    ((f₇ _ (by decide) (by decide)).trans hb₆) ((f₇ _ (by decide) (by decide)).trans hB₆)
    (haddr.of_le (by omega)) (by rw [hI₇.aux]; exact haux) hfJ
  refine ⟨y₈, (e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈))))))).mono
    (by omega), ?_, fun i hi h₁ h₂ h₃ h₄ h₅ => ?_, fun c hc => ?_⟩
  · rw [m₈, hI₇.aux]; exact hI₇.withAux _
  · rw [f₈ i hi h₁, f₇ i hi h₁, f₆ i hi, hk₅ i hi h₁ h₂ h₅ h₄ h₃]
  · rw [m₈, Function.update_of_ne (by omega), m₇, Function.update_of_ne (by omega), m₆,
      Function.update_of_ne (by dsimp only [Layout.eqnAddr]; omega), hm₅]

/-! ### Restriction: filtering the pair records -/

private theorem filter_take_succ {l : List (ℕ × ℕ)} (p : ℕ × ℕ → Bool) {j : ℕ}
    (hj : j < l.length) :
    (l.take (j + 1)).filter p = (l.take j).filter p ++ (if p l[j] then [l[j]] else []) := by
  rw [List.take_succ_eq_append_getElem hj, List.filter_append]
  cases h : p l[j] <;> simp [h]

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

private theorem exec_pfBody {w R x k j c₁ c₂ : ℕ} (z : Data 32) (hR : z.regs wS = R)
    (hJ : z.regs fJ = j) (hK : z.regs fK = k) (hone : z.regs fOne = 1) (htwo : z.regs fTwo = 2)
    (hx : z.regs Reg.passVar = x) (hc₁ : z.mem (R + (j + j)) = c₁)
    (hc₂ : z.mem (R + (j + j) + 1) = c₂) (hkj : k ≤ j) (hf : Fits w (R + 2 * j + 2))
    (hf₁ : Fits w c₁) (hf₂ : Fits w c₂) :
    ∃ z', ExecWithin w pfBody z z' 18 ∧ z'.regs fJ = j + 1 ∧
      z'.regs fK = (if pairAvoids x (c₁, c₂) then k + 1 else k) ∧
      z'.mem = (if pairAvoids x (c₁, c₂) then
        Function.update (Function.update z.mem (R + 2 * k) c₁) (R + 2 * k + 1) c₂ else z.mem) ∧
      ∀ i : Fin 32, (i = wS ∨ i = wQ ∨ i = wT ∨ i = fOne ∨ i = fTwo ∨ 14 ≤ i.val) →
        z'.regs i = z.regs i := by
  have h2 : Fits w 2 := hf.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold pfBody
  by_cases h₁ : c₁ / 2 = x
  · have hp : pairAvoids x (c₁, c₂) = false := by simp [pairAvoids, h₁]
    wram_exec [hR, hJ, hK, hone, htwo, hx, hc₁, hc₂, hf, hf₁, hf₂, h₁, h2]
    refine ⟨by wram_simp, by wram_simp; simp [hp, hK], by wram_simp; simp [hp], fun i hi => ?_⟩
    rcases hi with rfl | rfl | rfl | rfl | rfl | hi
    all_goals first | wram_simp | (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp)
  · by_cases h₂ : c₂ / 2 = x
    · have hp : pairAvoids x (c₁, c₂) = false := by simp [pairAvoids, h₂]
      wram_exec [hR, hJ, hK, hone, htwo, hx, hc₁, hc₂, hf, hf₁, hf₂, h₁, h₂, h2]
      refine ⟨by wram_simp, by wram_simp; simp [hp, hK], by wram_simp; simp [hp], fun i hi => ?_⟩
      rcases hi with rfl | rfl | rfl | rfl | rfl | hi
      all_goals first | wram_simp |
        (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp)
    · have hp : pairAvoids x (c₁, c₂) = true := by simp [pairAvoids, h₁, h₂]
      have hfk : Fits w (R + 2 * k + 1) := hf.of_le (by omega)
      wram_exec [hR, hJ, hK, hone, htwo, hx, hc₁, hc₂, hf, hf₁, hf₂, h₁, h₂, h2, hfk]
      refine ⟨by wram_simp, by wram_simp; simp [hp], ?_, fun i hi => ?_⟩
      · wram_simp
        simp only [hp, ite_true]
        funext a
        simp only [Function.update_apply]
        split_ifs <;> first | rfl | omega
      · rcases hi with rfl | rfl | rfl | rfl | rfl | hi
        all_goals first | wram_simp |
          (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp)

/-- **Filtering the pair records on the memory image.** Let the caller's state hold the base
address `L.base`, the name bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter
rows and a name `x` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.passVar`, and let
the memory hold the image of `P` at the layout `L`, with `L.N` gate rows, `L.E` equation words,
`L.n` parameter rows and `m = P.pairs.length` word-sized pair records. At every width at which the
end `L.pairAddr m 0` of the records fits, `pairFilterCode` leaves the image of the state with the
pair records `P.pairs.filter (pairAvoids x)` within `20 m + 17` instructions. It changes no
register from `14` on, and no cell other than the count and the `2 m` record words. -/
private theorem exec_pairFilterCode {w x m : ℕ} {L : Layout} {P : PackedState} (y₀ : Data 32)
    (hb : y₀.regs Reg.base = L.base) (hN : y₀.regs Reg.argN = L.N) (hE : y₀.regs Reg.numE = L.E)
    (hn : y₀.regs Reg.numIn = L.n) (hx : y₀.regs Reg.passVar = x) (hm : P.pairs.length = m)
    (haddr : Fits w (L.pairAddr m 0))
    (hpf : ∀ c ∈ P.pairs, Fits w c.1 ∧ Fits w c.2) (hI : Stored L P y₀.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (hpl : P.phiRows.length = L.n) :
    ∃ y, ExecWithin w pairFilterCode y₀ y (20 * m + 17) ∧
      Stored L { P with pairs := P.pairs.filter (pairAvoids x) } y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = y₀.regs i) ∧
      ∀ c, c ≠ L.base + 4 → (c < L.pairAddr 0 0 ∨ L.pairAddr m 0 ≤ c) → y.mem c = y₀.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.pairAddr, Nat.mul_zero, Nat.add_zero] at *
  subst hm
  set m := P.pairs.length with hm
  set R := b + 5 + 3 * N + E + n with hRdef
  set F : ℕ → List (ℕ × ℕ) := fun j => (P.pairs.take j).filter (pairAvoids x) with hF
  have hcnt : y₀.mem (b + 4) = m := hI.pairCount
  -- start
  obtain ⟨y₁, e₁, m₁, t₁, q₁, s₁, j₁, k₁, o₁, w₁, r₁⟩ : ∃ y, ExecWithin w pfStart y₀ y 14 ∧
      y.mem = y₀.mem ∧ y.regs wT = b + 4 ∧ y.regs wQ = m ∧ y.regs wS = R ∧ y.regs fJ = 0 ∧
      y.regs fK = 0 ∧ y.regs fOne = 1 ∧ y.regs fTwo = 2 ∧
      ∀ i : Fin 32, 14 ≤ i.val → y.regs i = y₀.regs i := by
    obtain ⟨z, ez, mz, tz, qz, sz, rz⟩ := exec_pairBase (L := ⟨b, N, E, n⟩) y₀ hb hN hE hn hcnt
      (haddr.of_le (by dsimp only [Layout.pairAddr]; omega))
    dsimp only [Layout.pairAddr, Nat.mul_zero, Nat.add_zero] at sz
    have h2 : Fits w 2 := haddr.of_le (by omega)
    obtain ⟨y, ey, my, jy, ky, oy, wy, ry⟩ : ∃ y, ExecWithin w
        (ram[ fJ ← #0; fK ← #0; fOne ← #1; fTwo ← #2 ] : Code .standard 32) z y 4 ∧
        y.mem = z.mem ∧ y.regs fJ = 0 ∧ y.regs fK = 0 ∧ y.regs fOne = 1 ∧ y.regs fTwo = 2 ∧
        ∀ i : Fin 32, 5 ≤ i.val → y.regs i = z.regs i := by
      have h0 : Fits w 0 := h2.of_le (by omega)
      have h1 : Fits w 1 := h2.of_le (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [h0, h1, h2]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun i hi => by
        fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
    exact ⟨y, (ez.seq ey).mono (by omega), my.trans mz, (ry _ (by decide)).trans tz,
      (ry _ (by decide)).trans qz, (ry _ (by decide)).trans sz, jy, ky, oy, wy,
      fun i hi => (ry i (by omega)).trans (rz i hi)⟩
  -- the loop
  let Inv (j : ℕ) (z : Data 32) : Prop :=
    z.regs fK = (F j).length ∧ z.regs wS = R ∧ z.regs wQ = m ∧ z.regs wT = b + 4 ∧
      z.regs fOne = 1 ∧ z.regs fTwo = 2 ∧ (∀ i : Fin 32, 14 ≤ i.val → z.regs i = y₀.regs i) ∧
      (∀ i < (F j).length, z.mem (R + 2 * i) = ((F j).getD i (0, 0)).1 ∧
        z.mem (R + 2 * i + 1) = ((F j).getD i (0, 0)).2) ∧
      ∀ c, (c < R ∨ R + 2 * j ≤ c) → z.mem c = y₀.mem c
  have hFle : ∀ j, (F j).length ≤ j := fun j =>
    (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have hbody (z : Data 32) (hz : Inv (z.regs fJ) z) (hlt : z.regs fJ < m) :
      ∃ z', ExecWithin w pfBody z z' 18 ∧ Inv (z.regs fJ + 1) z' ∧
        z'.regs fJ = z.regs fJ + 1 := by
    obtain ⟨hK, hR, hQ, hT, hO, hW, hr, hrec, hfr⟩ := hz
    set j := z.regs fJ with hj
    have hjl : j < P.pairs.length := hlt
    set p := P.pairs[j] with hp
    have hpD : P.pairs.getD j (0, 0) = p := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    obtain ⟨o₁, o₂⟩ : y₀.mem (R + 2 * j) = (P.pairs.getD j (0, 0)).1 ∧
        y₀.mem (R + 2 * j + 1) = (P.pairs.getD j (0, 0)).2 := hI.pair hjl
    have hc₁ : z.mem (R + (j + j)) = p.1 := by
      rw [hfr _ (.inr (by omega)), show R + (j + j) = R + 2 * j by omega, ← hpD]; exact o₁
    have hc₂ : z.mem (R + (j + j) + 1) = p.2 := by
      rw [hfr _ (.inr (by omega)), show R + (j + j) + 1 = R + 2 * j + 1 by omega, ← hpD]
      exact o₂
    obtain ⟨hf₁, hf₂⟩ := hpf p (List.getElem_mem hjl)
    have hkj := hFle j
    obtain ⟨z', he, hJ', hK', hm', hr'⟩ := exec_pfBody z hR rfl hK hO hW
      ((hr _ (by decide)).trans hx) hc₁ hc₂ hkj
      (haddr.of_le (by omega)) hf₁ hf₂
    have hFs : F (j + 1) = F j ++ (if pairAvoids x p then [p] else []) := by
      simp only [hF]; exact filter_take_succ _ hjl
    refine ⟨z', he, ⟨?_, (hr' _ (by decide)).trans hR, (hr' _ (by decide)).trans hQ,
      (hr' _ (by decide)).trans hT, (hr' _ (by decide)).trans hO, (hr' _ (by decide)).trans hW,
      fun i hi => (hr' i (by omega)).trans (hr i hi), fun i hi => ?_, fun c hc => ?_⟩, hJ'⟩
    · rw [hK', hFs, List.length_append]
      have : (p.1, p.2) = p := rfl
      rw [this]
      split_ifs <;> simp
    · have hpp : (p.1, p.2) = p := rfl
      rw [hpp] at hm'
      rw [hFs] at hi ⊢
      by_cases hav : pairAvoids x p
      · simp only [hav, ite_true, List.length_append, List.length_singleton] at hi hm' ⊢
        rw [hm']
        rcases Nat.lt_or_ge i (F j).length with hik | hik
        · rw [List.getD_append _ _ _ _ hik]
          obtain ⟨a₁, a₂⟩ := hrec i hik
          refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact a₁
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact a₂
        · have hi' : i = (F j).length := by omega
          subst hi'
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
            by rw [Function.update_self]⟩
      · simp only [hav, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hi hm' ⊢
        rw [hm']
        exact hrec i hi
    · have hpp : (p.1, p.2) = p := rfl
      rw [hpp] at hm'
      have hc' : c < R ∨ R + 2 * j ≤ c := by omega
      by_cases hav : pairAvoids x p
      · simp only [hav, ite_true] at hm'
        rw [hm', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hfr c hc'
      · simp only [hav, Bool.false_eq_true, ↓reduceIte] at hm'
        rw [hm']; exact hfr c hc'
  obtain ⟨y₂, e₂, ⟨K₂, -, -, T₂, -, -, r₂, rec₂, fr₂⟩, -⟩ :=
    ExecWithin.loop_count (body := pfBody) (index := fJ) (limit := wQ) Inv
      (fun z hz => hz.2.2.1) hbody (by rw [j₁]; omega)
      ⟨by rw [k₁, j₁]; rfl, s₁, q₁, t₁, o₁, w₁, r₁, fun i hi => by rw [j₁] at hi; simp [hF] at hi,
        fun c _ => by rw [m₁]⟩
  have hFm : F m = P.pairs.filter (pairAvoids x) := by simp [hF, hm]
  -- store the count
  obtain ⟨y₃, e₃, m₃, r₃⟩ : ∃ y, ExecWithin w (ram[ *wT ← fK ] : Code .standard 32) y₂ y 1 ∧
      y.mem = Function.update y₂.mem (b + 4) (F m).length ∧
      ∀ i : Fin 32, y.regs i = y₂.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [T₂, K₂]
    exact ⟨by wram_simp, fun i => by wram_simp⟩
  refine ⟨y₃, (e₁.seq (e₂.seq e₃)).mono (by rw [j₁]; omega), ?_, fun i hi => ?_,
    fun c h₄ hc => ?_⟩
  · refine Stored.setPairs hI hgl hel hpl _ (by rw [m₃, Function.update_self, hFm])
      (fun i hi => ?_) (fun c h₄ hc => ?_)
    · rw [← hFm] at hi ⊢
      obtain ⟨a₁, a₂⟩ := rec₂ i hi
      exact ⟨(congrFun m₃ (R + 2 * i)).trans ((Function.update_of_ne (by omega) ..).trans a₁),
        (congrFun m₃ (R + 2 * i + 1)).trans ((Function.update_of_ne (by omega) ..).trans a₂)⟩
    · rw [m₃, Function.update_of_ne h₄]; exact fr₂ c (.inl hc)
  · rw [r₃ i, r₂ i hi]
  · rw [m₃, Function.update_of_ne h₄]
    exact fr₂ c (by omega)

/-- `PackedState.restrictAvoid` on the image: the substitution step for the parameter
`Reg.passVar`, the substitution pass on the parameter rows with the row of the literal that the
substitution step leaves in `Reg.passWord`, the parameter bit, and the pair records avoiding the
parameter (`exec_restrictCode`). -/
def restrictCode : Code .standard 32 :=
  .seq substStateCode (.seq swPhi (.seq substPass
    (.seq (.op (.copy Reg.argB Reg.passVar)) (.seq (clearMaskAt 0) pairFilterCode))))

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
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argD → y.regs i = y₀.regs i) ∧
      ∀ c, (c < L.base ∨ L.pairAddr P.pairs.length 0 ≤ c) → y.mem c = y₀.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.pairAddr, Nat.add_zero] at *
  have hn1 : Fits w (2 ^ (N + 1) - 1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  -- the substitution step
  obtain ⟨y₁, e₁, I₁, u₁, r₁, f₁⟩ := exec_substStateCode (L := ⟨b, N, E, n⟩) y₀ hb hN hE hx hla hln
    hxN haN hln1 h4 hw (haddr.of_le (by omega) : Fits w (b + 5 + 3 * N + E)) hI hgl hel htt heq hout
  replace e₁ : ExecWithin w substStateCode y₀ y₁ (37 * N + 14 * E + 49) := e₁
  replace f₁ : ∀ c, c ≠ b + 3 → (c < b + 5 ∨ b + 5 + 3 * N + E ≤ c) → y₁.mem c = y₀.mem c := f₁
  have hgl₁ : (P.subst N x la ln).gateRows.length = N := by simp [PackedState.subst, hgl]
  have hel₁ : (P.subst N x la ln).eqnRows.length = E := by simp [PackedState.subst, hel]
  have k₁ (i : Fin 32) (hi : 14 ≤ i.val) (h₁ : i ≠ Reg.passBase) (h₂ : i ≠ Reg.passLen)
      (h₃ : i ≠ Reg.passWord) (h₄ : i ≠ Reg.argA) (h₅ : i ≠ Reg.argD) : y₁.regs i = y₀.regs i :=
    r₁ i hi h₁ h₂ h₃ h₄ h₅
  -- the parameter rows
  obtain ⟨y₃, e₃, m₃, p₃, l₃, r₃⟩ := exec_swPhi (L := ⟨b, N, E, n⟩) y₁
    ((k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb)
    ((k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN)
    ((k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE)
    ((k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn)
    (haddr.of_le (by dsimp only [Layout.phiAddr]; omega))
  dsimp only [Layout.phiAddr, Nat.add_zero] at p₃ l₃
  have I₃ : Stored ⟨b, N, E, n⟩ (P.subst N x la ln) y₃.mem := by rw [m₃]; exact I₁
  obtain ⟨y₄, e₄, r₄, h₄, f₄⟩ := exec_substPass (n := N) P.phiRows y₃ p₃ (l₃.trans hpl.symm)
    ((r₃ _ (by decide) (by decide) (by decide)).trans
      ((k₁ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx))
    ((r₃ _ (by decide) (by decide) (by decide)).trans u₁) hxN.le (litWordOf_lt haN hln1) hn1
    (by rw [hpl]; exact haddr.of_le (by omega))
    (fun j hj => I₃.phiRow hj) hphi
  have I₄ : Stored ⟨b, N, E, n⟩ { P.subst N x la ln with
      phiRows := P.phiRows.map (substWord x (litWordOf N la ln)) } y₄.mem :=
    Stored.substPhi I₃ hgl₁ hel₁ (fun i hi => h₄ i hi)
      (fun c hc => f₄ c (by rw [hpl]; exact hc))
  have k₄ (i : Fin 32) (hi : 14 ≤ i.val) (h₁ : i ≠ Reg.passBase) (h₂ : i ≠ Reg.passLen)
      (h₃ : i ≠ Reg.passWord) (h₄' : i ≠ Reg.argA) (h₅ : i ≠ Reg.argD) :
      y₄.regs i = y₀.regs i := by
    rw [r₄ i hi, r₃ i hi h₁ h₂, k₁ i hi h₁ h₂ h₃ h₄' h₅]
  -- the parameter bit
  obtain ⟨y₅, e₅, m₅, B₅, r₅⟩ := exec_copyArgB (w := w) Reg.passVar y₄
  have hx₄ := (k₄ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans hx
  rw [hx₄] at B₅
  obtain ⟨y₆, e₆, m₆, r₆⟩ := exec_clearMaskAt (k := 0) y₅
    ((r₅ _ (by decide)).trans
      ((k₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb))
    B₅ (haddr.of_le (by omega)) (by rw [m₅, Nat.add_zero, I₄.params]; exact hpar)
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have I₆ : Stored ⟨b, N, E, n⟩ { P.subst N x la ln with
      phiRows := P.phiRows.map (substWord x (litWordOf N la ln)),
      params := clearBit P.params x } y₆.mem := by
    rw [m₆, m₅, Nat.add_zero, I₄.params]; exact I₄.withParams _
  have k₆ (i : Fin 32) (hi : 14 ≤ i.val) (h₁ : i ≠ Reg.passBase) (h₂ : i ≠ Reg.passLen)
      (h₃ : i ≠ Reg.passWord) (h₄' : i ≠ Reg.argA) (h₅ : i ≠ Reg.argD) (h₆ : i ≠ Reg.argB) :
      y₆.regs i = y₀.regs i := by
    rw [r₆ i hi h₄', r₅ i h₆, k₄ i hi h₁ h₂ h₃ h₄' h₅]
  -- the pair records
  obtain ⟨y₇, e₇, I₇, r₇, f₇⟩ := exec_pairFilterCode (L := ⟨b, N, E, n⟩) (m := P.pairs.length)
    (P := { P.subst N x la ln with
      phiRows := P.phiRows.map (substWord x (litWordOf N la ln)),
      params := clearBit P.params x }) y₆
    ((k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hb)
    ((k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hN)
    ((k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hE)
    ((k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hn)
    ((k₆ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hx) rfl
    haddr hpf I₆ hgl₁ hel₁ (by simp [hpl])
  dsimp only [Layout.pairAddr, Nat.mul_zero, Nat.add_zero] at f₇
  refine ⟨y₇, ?_, I₇, fun i hi h₁ h₂ h₃ h₄' h₅ h₆ => ?_, fun c hc => ?_⟩
  · refine (e₁.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq e₇))))).mono ?_
    rw [hpl]; omega
  · rw [r₇ i hi, k₆ i hi h₁ h₂ h₃ h₄' h₆ h₅]
  · rw [f₇ c (by omega) (by omega), m₆, Function.update_of_ne (by omega), m₅,
      f₄ c (by rw [hpl]; omega), m₃, f₁ c (by omega) (by omega)]

end Cslib.Algorithms.WordRAM.Refuter4n
