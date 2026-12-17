/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.CostedIR.WordRAM.PersistentMap.Realize
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import Mathlib.Tactic.FinCases

/-!
# Tests for `CostedIR` Uniform Realization Contracts and `Memory.Prog` Bridge

Verifies:
1. Lifting an arena-allocating `Memory.Prog` certified automatically by `by realize` (`.exact`)
   into `CostedIR.UniformOpsRealization` via `UniformOpsRealization.ofRealizesExact` and executing
   the resulting width-uniform deterministic `Code .standard` routine on concrete bounded `Data r`
   with distinct initialized input registers at a word width justified by `R.spaceFactor`.
2. `ValMapValid` on empty maps (`ValMapValid.mEmpty`), map-free values (`ValMapValid.of_mapFree`),
   a concrete singleton AVL map preserved across a frontier write (`ValMapValid.frame`), and
   rejection of a nonempty map at the null root `0`.
3. `TotalBaseRepr` and `SortInterp.heapWords` on a 2-word heap-allocated base sort at fixed
   `w = 64` (evaluating `Ty.heapWords` to `10` and `8` and materializing both `.list (.base ())`
   and `.map 4 .nat (.base ())` via `TotalBaseRepr.exists_valRep`), and the cardinality obstruction
   ruling out `0`-heap-word packing of `Fin 5` into `w = 2` bits
   (`TotalBaseRepr.card_le_of_heapWords_zero`).
-/

open Cslib Cslib.Computability.CostedIR Cslib.DataStructure Cslib.WordRAM
  Cslib.WordRAM.Realization

/-! ## 1. `by realize` → `UniformOpsRealization.ofRealizesExact` → Concrete Bounded Execution -/

/-- An arena-allocating `Memory.Prog` certified by `by realize` lifts through
`UniformOpsRealization.ofRealizesExact` to a deterministic, width-blind `UniformOpsRealization`
that executes on actual bounded `Data r` with distinct initialized registers (`argReg = 5`,
`hpReg = 2`, `oneReg = 1`) at a width justified by `R.spaceFactor` and returns `6`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O_inc : OpSig Empty :=
      { Op := Unit, dom := fun _ => .nat, cod := fun _ => .nat, cost := fun _ => 1 }
    let OI_inc : OpsInterp S₀ O_inc := { eval := fun _ n => n + 1 }
    let BRep : ∀ w, BaseRepr S₀ w := fun _ =>
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    ∃ (r : ℕ), Nonempty { R : UniformOpsRealization OI_inc BRep r //
      (R.code ()).IsRandFree ∧ ¬(R.code ()).ReadsWidth ∧
      let w := max 8 (RAM.bitLength (2 + R.spaceFactor * 2))
      let x : Data r := {
        regs := fun j =>
          if j = R.argReg then 5 else if j = R.hpReg then 2 else if j = R.oneReg then 1 else 0
        mem := fun _ => 0 }
      x.Bounded w ∧ x.regs R.argReg = 5 ∧ x.regs R.hpReg = 2 ∧ x.regs R.oneReg = 1 ∧
      ∃ y, ExecWithin w (R.code ()) x y (R.timeFactor * 2) ∧
        PrefixFrame 2 2 (y.regs R.hpReg) x.mem y.mem ∧
        y.regs R.hpReg ≤ 2 + R.spaceFactor * 2 ∧
        y.regs R.resReg = 6 } := by
  intro S₀ O_inc OI_inc BRep
  let prog : Unit → ℕ → Memory.Prog ℕ := fun _ d => do
    let p ← Memory.allocDirty 1
    Memory.write p (d + 1)
    Memory.read p
  let safe : Unit → ℕ → ℕ → Memory.State → Prop := fun _ w d s =>
    Fits w (d + 1) ∧ Fits w (s.frontier + 1)
  have hreal : ∀ o : O_inc.Op, Realizes .exact (prog o)
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (safe o) (fun _ _ => 0) := fun _ => by
    realize
    · exact h.2.of_le (by omega)
    · exact h.1
  have hU : ∃ r, Nonempty (UniformOpsRealization OI_inc BRep r) := by
    refine UniformOpsRealization.ofRealizesExact OI_inc BRep prog safe (fun _ _ _ => 0) 4 1 hreal ?_
    intro w _ s ptr a W _ _ haFits hW ⟨hptr, _⟩ hSp
    subst hptr
    have hbit : RAM.bitLength (ptr + 1) ≤ W + 1 :=
      (RAM.bitLength_add_le_max ptr 1).trans (by
        have hle : RAM.bitLength ptr ≤ W := haFits
        have hge : 1 ≤ RAM.bitLength ptr := RAM.one_le_bitLength ptr
        have h1 : RAM.bitLength 1 = 1 := rfl
        omega)
    have hfitA1 : Fits w (ptr + 1) := fits_of_bitLength_le (hbit.trans hW)
    have hfitF1 : Fits w (s.frontier + 1) := hSp.of_le (by omega)
    simp only [prog, memoryCost, Memory.spec, Memory.allocDirty, Memory.write, Memory.read,
      StateTransitionSpec.totalCost, StateTransitionSpec.clientHistory,
      StateTransitionSpec.clientState, StateTransitionSpec.clientResult,
      StateTransitionSpec.runClient, StateTransitionSpec.ofFn, StateTransitionSpec.ValidHistory,
      Memory.charge, Memory.step, Memory.valid, PFunctor.FreeM.lift, Bind.bind,
      PFunctor.FreeM.bind, Pure.pure, O_inc, OI_inc, Function.update_self]
    exact ⟨⟨hfitA1, hfitF1⟩, ⟨hfitF1, ⟨Nat.lt_succ_self _, hfitA1⟩, Nat.lt_succ_self _, trivial⟩,
      by omega, ⟨le_rfl, Nat.le_succ _, fun _ ha => Function.update_of_ne (by omega) _ _⟩,
      by omega, ⟨rfl, hfitA1⟩⟩
  obtain ⟨r, ⟨R⟩⟩ := hU
  let w := max 8 (RAM.bitLength (2 + R.spaceFactor * 2))
  let x : Data r := {
    regs := fun j =>
      if j = R.argReg then 5 else if j = R.hpReg then 2 else if j = R.oneReg then 1 else 0
    mem := fun _ => 0 }
  have hnd := R.inputRegs_nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have harg : x.regs R.argReg = 5 := by simp [x]
  have hhp : x.regs R.hpReg = 2 := by simp [x, Ne.symm hnd.1.1]
  have hone : x.regs R.oneReg = 1 := by simp [x, Ne.symm hnd.1.2, Ne.symm hnd.2.1]
  have hSp : Fits w (x.regs R.hpReg + R.spaceFactor * 2) := by
    rw [hhp]; exact fits_of_bitLength_le (le_max_right _ _)
  have hw8 : 8 ≤ w := le_max_left _ _
  have hfit5 : Fits w 5 := (by decide : Fits 8 5).mono hw8
  have hbdd : x.Bounded w := by
    refine ⟨fun j => ?_, fun _ => fits_zero w⟩
    simp only [x]
    split_ifs
    · exact hfit5
    · exact hfit5.of_le (by omega)
    · exact hfit5.of_le (by omega)
    · exact fits_zero w
  have hval5 : (O_inc.dom ()).Fits S₀ 3 (5 : ℕ) := by change RAM.bitLength 5 ≤ 3; decide
  obtain ⟨y, hy, hext, hsp, hres⟩ :=
    R.exec w () x 5 3 hbdd (by omega) hone hval5 (by simp only [O_inc]; omega) ⟨harg, hfit5⟩ hSp
  exact ⟨r, ⟨⟨R, R.isRandFree (), R.not_readsWidth (), hbdd, harg, hhp, hone, y, hy,
    by simpa only [hhp] using hext, by simpa only [hhp, O_inc] using hsp, hres.1⟩⟩⟩

/-! ## 2. `ValMapValid`: Empty Maps, Map-Free Values, Frontier Framing, and Null Rejection -/

/-- Exercises `ValMapValid` on both sides:
- `ValMapValid.mEmpty` on the empty map `[]` at `0` and `ValMapValid.of_mapFree` on a map-free list,
- a concrete singleton map `[(7, 42)]` stored at address `1` preserved by `ValMapValid.frame`
  across a write at the frontier `hp = 7`, and
- rejection of the nonempty singleton map at the null root `0`. -/
example :
    let S₀ : SortInterp Empty := { den := Empty.elim, words := fun b => b.elim }
    let O₀ : OpSig Empty :=
      { Op := Empty, dom := Empty.elim, cod := Empty.elim, cost := Empty.elim }
    let OI₀ : OpsInterp S₀ O₀ := { eval := fun o => o.elim }
    let BRep : BaseRepr S₀ 8 :=
      { Rep := fun b => b.elim, fits := fun {b} => b.elim, frame := fun {b} => b.elim,
        unique := fun {b} => b.elim }
    let keyOrd := natKeyOrd O₀
    let mem := writeWords (fun _ => 0) 1 ![7, 42, 0, 0, 1, 1]
    let mem' := Function.update mem 7 99
    ValMapValid OI₀ keyOrd BRep 1 (fun _ => 0) (.map 4 .nat .nat) [] 0 ∧
      ValMapValid OI₀ keyOrd BRep 1 (fun _ => 0) (.list (.prod .nat .bool)) [(1, true)] 0 ∧
      ValMapValid OI₀ keyOrd BRep 7 mem (.map 4 .nat .nat) [(7, 42)] 1 ∧
      ValMapValid OI₀ keyOrd BRep 8 mem' (.map 4 .nat .nat) [(7, 42)] 1 ∧
      ¬ValMapValid OI₀ keyOrd BRep 7 mem (.map 4 .nat .nat) [(7, 42)] 0 := by
  intro S₀ O₀ OI₀ BRep keyOrd mem mem'
  let t : MapAVL ℕ ℕ := .node (7, 42) 1 .nil .nil
  have hvalid : MapAVL.Valid (v := .nat) OI₀ (MapKeyOrd.nat O₀).ltE t :=
    ⟨⟨trivial, trivial, by simp, by simp⟩,
      ⟨rfl, trivial, trivial⟩, ⟨by decide, by decide, trivial, trivial⟩⟩
  have hrepT : MapAVL.Rep 8 7 mem (ValRep BRep 7 mem .nat) (ValRep BRep 7 mem .nat) t 1 :=
    .node (by omega) (by omega) (by decide) (by decide) (by decide) rfl
      (Block.realizes_writeWords (fun _ => 0) 1 ![7, 42, 0, 0, 1, 1])
      ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ .nil .nil
  have hval1 : ValMapValid OI₀ keyOrd BRep 7 mem (.map 4 .nat .nat) [(7, 42)] 1 :=
    ⟨MapKeyOrd.nat O₀, rfl, t, hvalid, by decide, hrepT, rfl⟩
  have hrep1 : ValRep BRep 7 mem (.map 4 .nat .nat) [(7, 42)] 1 :=
    ⟨by decide, List.pairwise_singleton _ _, 1, t, hrepT, rfl, rfl⟩
  have hext : PrefixFrame 7 7 8 mem mem' :=
    ⟨le_rfl, by omega, fun a ha => Function.update_of_ne (by omega) _ _⟩
  refine ⟨ValMapValid.mEmpty (ko := MapKeyOrd.nat O₀) rfl,
    ValMapValid.of_mapFree (t := .list (.prod .nat .bool)) rfl [(1, true)] 0,
    hval1, ValMapValid.frame hext hrep1 hval1, ?_⟩
  rintro ⟨_, _, t₀, _, _, htRep, hlist⟩
  cases htRep with
  | nil => cases hlist
  | node hpos => omega

/-! ## 3. Multi-Word `TotalBaseRepr` and Packing Obstruction -/

/-- A 2-word (`128`-bit) pointer-represented base sort (`heapWords = 2`, `words = 64`) implements
`TotalBaseRepr S 64` at fixed word width `w = 64` and materializes both a 2-element list
(`Ty.heapWords = 10`, `hp' ≤ 11`) and a singleton map (`Ty.heapWords = 8`, `hp' ≤ 9`) via
`TotalBaseRepr.exists_valRep`. -/
example :
    let S : SortInterp Unit :=
      { den := fun _ => Fin (2 ^ 64) × Fin (2 ^ 64)
        words := fun _ _ => 64
        heapWords := fun _ _ => 2 }
    let x₀ : S.den () := (⟨17, by decide⟩, ⟨42, by decide⟩)
    let x₁ : S.den () := (⟨99, by decide⟩, ⟨1000, by decide⟩)
    (Ty.list (.base ())).heapWords S [x₀, x₁] = 10 ∧
      (Ty.map 4 .nat (.base ())).heapWords S [(7, x₀)] = 8 ∧
      ∃ BRep : TotalBaseRepr S 64,
        (∃ hp' mem' ptr,
          PrefixFrame 1 1 hp' (fun _ => 0) mem' ∧ hp' ≤ 11 ∧
          ValRep BRep.toBaseRepr hp' mem' (.list (.base ())) [x₀, x₁] ptr) ∧
        (∃ hp' mem' ptr,
          PrefixFrame 1 1 hp' (fun _ => 0) mem' ∧ hp' ≤ 9 ∧
          ValRep BRep.toBaseRepr hp' mem' (.map 4 .nat (.base ())) [(7, x₀)] ptr) := by
  intro S x₀ x₁
  let BRep : TotalBaseRepr S 64 := {
    Rep := fun _ hp mem p ptr =>
      1 ≤ ptr ∧ ptr + 2 ≤ hp ∧ Fits 64 ptr ∧ (Block.mk ptr 2).Realizes mem ![p.1.val, p.2.val]
    fits := fun h => h.2.2.1
    frame := fun hext ⟨hpos, hb, hfit, hcell⟩ =>
      ⟨hpos, hb.trans hext.le, hfit, hext.realizes_block hb hcell⟩
    unique := fun ⟨_, _, _, hc₁⟩ ⟨_, _, _, hc₂⟩ =>
      Prod.ext (Fin.ext ((hc₁ 0).symm.trans (hc₂ 0))) (Fin.ext ((hc₁ 1).symm.trans (hc₂ 1)))
    words_pos := fun _ _ => show 1 ≤ 64 by omega
    exists_rep := fun _ p _ {hp mem} hmem hpos hsp => by
      let words : Fin 2 → ℕ := ![p.1.val, p.2.val]
      refine ⟨hp + 2, writeWords mem hp words, hp, prefixFrame_writeWords hp mem words, le_rfl,
        fits_writeWords hmem (fun i => by
          fin_cases i
          · exact p.1.isLt
          · exact p.2.isLt),
        hpos, le_rfl, hsp.of_le (by omega), Block.realizes_writeWords mem hp words⟩ }
  have hlist := BRep.exists_valRep (t := .list (.base ())) [x₀, x₁]
    (ValKeysDistinct.of_mapFree (t := .list (.base ())) rfl [x₀, x₁])
    ⟨by decide, fun _ _ => le_rfl⟩ (hp := 1)
    (mem := fun _ => 0) (fun _ => fits_zero 64) le_rfl (by decide)
  have hmap := BRep.exists_valRep (t := .map 4 .nat (.base ())) [(7, x₀)]
    ⟨by decide, List.pairwise_singleton _ _, fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp; exact ⟨trivial, trivial⟩⟩
    ⟨by decide, fun p hp => by
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨show RAM.bitLength 7 ≤ 64 by decide, le_rfl⟩⟩
    (hp := 1) (mem := fun _ => 0) (fun _ => fits_zero 64) le_rfl (by decide)
  obtain ⟨hp₁, mem₁, ptr₁, hext₁, hle₁, _, hrep₁⟩ := hlist
  obtain ⟨hp₂, mem₂, ptr₂, hext₂, hle₂, _, hrep₂⟩ := hmap
  exact ⟨rfl, rfl, BRep, ⟨hp₁, mem₁, ptr₁, hext₁, hle₁, hrep₁⟩,
    ⟨hp₂, mem₂, ptr₂, hext₂, hle₂, hrep₂⟩⟩

/-- Information-theoretic packing obstruction: no `TotalBaseRepr` can represent `Fin 5` in `0`
heap words at word width `w = 2` (`5 > 2 ^ 2`). -/
example :
    let S : SortInterp Unit :=
      { den := fun _ => Fin 5, words := fun _ _ => 2, heapWords := fun _ _ => 0 }
    IsEmpty (TotalBaseRepr S 2) := by
  intro S
  refine ⟨fun BRep => ?_⟩
  have hcard := BRep.card_le_of_heapWords_zero () Finset.univ fun _ _ => ⟨le_rfl, rfl⟩
  dsimp only [S] at hcard
  simp at hcard
