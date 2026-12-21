/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.PPSZ.Clauses
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import Mathlib.Data.Nat.Bitwise

/-!
# w-implication on the word RAM

`Cslib.Algorithms.WordRAM.PPSZ.impliedCode` computes the value w-implied on a variable
(`Cslib.Complexity.PPSZ.implied`), the oracle of PPSZ. The formula is stored as in
`Cslib.Algorithms.WordRAM.Schoening.encodeClauses`, the partial assignment as in
`Cslib.Algorithms.WordRAM.PPZ.PartialAt`, and the bound `s` on the number of clauses is stored in
the word after a scratch base address. The program runs the search
`Cslib.Algorithms.WordRAM.PPSZ.addrTest` for the polarity `true`, then, if needed, for `false`:

* an odometer `D` steps through every choice of `s` clause addresses
  (`Cslib.Algorithms.WordRAM.PPSZ.outerSearch`), and for each, an odometer `E` steps through every
  choice of one literal address in each chosen clause
  (`Cslib.Algorithms.WordRAM.PPSZ.innerSearch`);
* a choice of literals is tested for compatibility (`Cslib.Algorithms.WordRAM.PPSZ.goodTest`): no
  chosen literal is falsified by the partial assignment with `x` set to `!b`, and no two are
  complementary;
* `x = b` is implied when the assignment already sets `x` to `b`, or some choice of clauses has no
  compatible choice of literals.

Both odometers step with `Cslib.Algorithms.WordRAM.PPSZ.nextSection`, so they visit every section
(`Cslib.Algorithms.WordRAM.PPSZ.nextSection_sections`). The arrays `D` and `E` take `2 s` words of
scratch memory, which the program sets back to zero at the end. On scratch memory that starts out
zero, `Cslib.Algorithms.WordRAM.PPSZ.impliedCode_spec` therefore leaves memory unchanged and
stores the word of `implied φ s τ x`.

## Main definitions

* `Cslib.Algorithms.WordRAM.PPSZ.ImpFrame`: the registers and memory the search relies on.
* `Cslib.Algorithms.WordRAM.PPSZ.initD`, `Cslib.Algorithms.WordRAM.PPSZ.incD`,
  `Cslib.Algorithms.WordRAM.PPSZ.initE`, `Cslib.Algorithms.WordRAM.PPSZ.incE`: the odometers.
* `Cslib.Algorithms.WordRAM.PPSZ.goodTest`: the compatibility test.
* `Cslib.Algorithms.WordRAM.PPSZ.innerSearch`, `Cslib.Algorithms.WordRAM.PPSZ.outerSearch`,
  `Cslib.Algorithms.WordRAM.PPSZ.impScan`: the nested search.
* `Cslib.Algorithms.WordRAM.PPSZ.impliedCode`: the implied value.
* `Cslib.Algorithms.WordRAM.PPSZ.impliedTime`: its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.PPSZ.impScan_spec`: the search decides w-implication.
* `Cslib.Algorithms.WordRAM.PPSZ.impliedCode_spec`: the implied value, within
  `impliedTime s E` instructions, where `E` is the length of the encoding of the clauses.
* `Cslib.Algorithms.WordRAM.PPSZ.impliedTime_le`: `impliedTime s E ≤ 140 (s + 1)² (E + 1)^(2 s)`.

## References

* [R. Paturi, P. Pudlák, M. Saks, F. Zane, *An improved exponential-time algorithm for
  k-SAT*][PaturiPudlakSaksZane2005]
* [T. Hertli, *3-SAT faster and simpler*][Hertli2011]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.PPSZ

open Cslib.WordRAM Cslib.WordRAM.Block Cslib.Logic.PL Cslib.Complexity.PPSZ
open Cslib.Algorithms.WordRAM.Schoening (litCode encodeClause encodeClause_eq encodeClauses
  litCode_lt litCode_shiftRight litCode_and_one encodeClauses_cons length_encodeClause)
open Cslib.Algorithms.WordRAM.PPZ (optCode PartialAt)
open Cslib.Algorithms.WordRAM.PPZ.Reg

variable {n : ℕ}

/-! ### Registers -/

namespace Reg

/-- The bound `s` on the number of clauses. -/
abbrev sReg : Fin 32 := 6
/-- Address of the array `D` of chosen clause addresses. -/
abbrev dBase : Fin 32 := 7
/-- Address of the array `E` of chosen literal addresses, `dBase + s`. -/
abbrev eBase : Fin 32 := 8
/-- Index into `D` and `E`. -/
abbrev jR : Fin 32 := 9
/-- Second index into `E`. -/
abbrev kR : Fin 32 := 10
/-- Scratch address. -/
abbrev adr : Fin 32 := 11
/-- A clause address. -/
abbrev dv : Fin 32 := 12
/-- A literal address. -/
abbrev ev : Fin 32 := 13
/-- A clause length, or a word of the partial assignment. -/
abbrev lenR : Fin 32 := 14
/-- An end address, or a comparison value. -/
abbrev stop : Fin 32 := 15
/-- A literal code. -/
abbrev litR : Fin 32 := 16
/-- A variable, or the code of the complementary literal. -/
abbrev auxR : Fin 32 := 17
/-- The result of a test or search. -/
abbrev sat : Fin 32 := 18
/-- Whether the clause odometer continues. -/
abbrev contO : Fin 32 := 26
/-- Whether the literal odometer continues. -/
abbrev contI : Fin 32 := 27
/-- A sign. -/
abbrev sgnR : Fin 32 := 28

end Reg

open Reg

/-! ### The frame of the search -/

/-- The registers and memory the search relies on: the constants, the variable `x`, the polarity
`b`, the clauses of `φ` stored from `C`, the partial assignment `τ` stored from `Tb`, the bound `s`,
and the arrays `D` at `Db` and `E` at `Db + s`, above the clauses, the partial assignment and the
literal codes. -/
structure ImpFrame (w : ℕ) (φ : CNF (Fin n)) (τ : Fin n → Option Bool) (x : Fin n) (b : Bool)
    (C Tb s Db : ℕ) (y : Data 32) : Prop where
  zero_eq : y.regs zero = 0
  one_eq : y.regs one = 1
  x_eq : y.regs xReg = x
  b_eq : y.regs bReg = b.toNat
  cBeg_eq : y.regs cBeg = C
  cEnd_eq : y.regs cEnd = C + (encodeClauses φ).length
  tBase_eq : y.regs tBase = Tb
  s_eq : y.regs sReg = s
  dBase_eq : y.regs dBase = Db
  eBase_eq : y.regs eBase = Db + s
  clauses : HoldsList C (encodeClauses φ) y.mem
  stored : PartialAt y.mem Tb τ
  clauses_le : C + (encodeClauses φ).length ≤ Db
  stored_le : Tb + n ≤ Db
  codes_le : 2 * n ≤ Db
  fits : Fits w (Db + 2 * s + 1)

section Frame

variable {w : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {x : Fin n} {b : Bool}
  {C Tb s Db : ℕ}

/-- The frame survives a change that keeps its registers and the memory below `Db`. -/
theorem ImpFrame.congr {y z : Data 32} (h : ImpFrame w φ τ x b C Tb s Db y)
    (hr : ∀ i ∈ ({zero, one, xReg, bReg, cBeg, cEnd, tBase, sReg, dBase, eBase} :
      Finset (Fin 32)), z.regs i = y.regs i)
    (hm : ∀ a < Db, z.mem a = y.mem a) : ImpFrame w φ τ x b C Tb s Db z := by
  struct_frame h

/-- The frame after setting a register outside it. -/
theorem ImpFrame.set {y : Data 32} (h : ImpFrame w φ τ x b C Tb s Db y) {i : Fin 32}
    (hi : i ∉ ({zero, one, xReg, bReg, cBeg, cEnd, tBase, sReg, dBase, eBase} :
      Finset (Fin 32))) (v : ℕ) : ImpFrame w φ τ x b C Tb s Db (y.set i v) := by
  struct_frame h

/-- Values up to the end of the arrays fit a word. -/
private theorem ImpFrame.fits_le {y : Data 32} (h : ImpFrame w φ τ x b C Tb s Db y) {v : ℕ}
    (hv : v ≤ Db + 2 * s + 1) : Fits w v := by
  fits [h.fits]

/-- Shared specification for an odometer carry loop and its `cont` wrapper: steps `jR` from `0`
through `S.map toList` on the section `u` stored at `base`, writing the successor section when
`nextSection` succeeds (`cont = 1`) and leaving `cont = 0` at exhaustion. -/
private theorem odometer_spec {α : Type*} {base hi c : ℕ} {body : Code .standard 32}
    {cont : Fin 32}
    (hcont : cont ∉ ({zero, one, xReg, bReg, cBeg, cEnd, tBase, sReg, dBase, eBase} :
      Finset (Fin 32)))
    (hhi : base + s ≤ hi)
    (toList : α → List ℕ) (Inv : List α → Data 32 → Prop)
    (hbody : ∀ (a : α) (S : List α) (e : ℕ) (eu : List ℕ) (y : Data 32),
      ImpFrame w φ τ x b C Tb s Db y → y.regs jR + (a :: S).length = s →
      e ∈ toList a → eu ∈ (S.map toList).sections →
      HoldsList (base + y.regs jR) (e :: eu) y.mem → Inv (a :: S) y →
      (succIn (toList a) e = none →
        ∃ z, ExecWithin w body y z c ∧ ImpFrame w φ τ x b C Tb s Db z ∧
          z.regs jR = y.regs jR + 1 ∧ Inv S z ∧
          (∀ addr, addr ≠ base + y.regs jR → z.mem addr = y.mem addr) ∧
          z.mem (base + y.regs jR) = (toList a).headD 0) ∧
      (∀ e', succIn (toList a) e = some e' →
        ∃ z, ExecWithin w body y z c ∧ ImpFrame w φ τ x b C Tb s Db z ∧
          z.regs jR = s + 1 ∧
          (∀ addr, addr ≠ base + y.regs jR → z.mem addr = y.mem addr) ∧
          z.mem (base + y.regs jR) = e'))
    {S : List α} {u : List ℕ} {y : Data 32}
    (hf : ImpFrame w φ τ x b C Tb s Db y) (hlen : S.length = s)
    (hu : u ∈ (S.map toList).sections) (hl : HoldsList base u y.mem)
    (hInv : Inv S (y.set jR 0)) :
    ∃ z, ExecWithin w ram[ jR ← zero; ⟪.loop (.lt jR sReg) body⟫; cont ← jR - sReg ]
        y z ((c + 2) * s + 4) ∧
      ImpFrame w φ τ x b C Tb s Db z ∧
      (∀ a, a < base ∨ hi ≤ a → z.mem a = y.mem a) ∧
      (∀ u', nextSection (S.map toList) u = some u' → z.regs cont = 1 ∧ HoldsList base u' z.mem) ∧
      (nextSection (S.map toList) u = none → z.regs cont = 0) := by
  have hloop : ∀ (S : List α) (u : List ℕ) (y : Data 32), ImpFrame w φ τ x b C Tb s Db y →
      y.regs jR + S.length = s → u ∈ (S.map toList).sections →
      HoldsList (base + y.regs jR) u y.mem → Inv S y →
      ∃ z, ExecWithin w (.loop (.lt jR sReg) body) y z ((c + 2) * S.length + 2) ∧
        ImpFrame w φ τ x b C Tb s Db z ∧ (∀ a, a < base + y.regs jR ∨ hi ≤ a → z.mem a = y.mem a) ∧
        (∀ u', nextSection (S.map toList) u = some u' →
          z.regs jR = s + 1 ∧ HoldsList (base + y.regs jR) u' z.mem) ∧
        (nextSection (S.map toList) u = none → z.regs jR = s) := by
    intro S
    induction S with
    | nil =>
      rintro u y hf hd hu _ _
      obtain rfl := List.mem_singleton.mp (by simpa only [List.map_nil, List.sections] using hu)
      exact ⟨y, (ExecWithin.loop_exit (by
        simp only [Cond.holds_lt, hf.s_eq, List.length_nil, Nat.add_zero] at hd ⊢; omega)).mono
        (by omega), hf, fun _ _ => rfl, fun _ h => by simp [nextSection] at h,
        fun _ => by simpa using hd⟩
    | cons a S ih =>
      intro u y hf hd hu hl hInv
      set j := y.regs jR
      simp only [List.length_cons] at hd
      obtain ⟨eu, heu, e, hea, rfl⟩ := by
        simpa only [List.map_cons, List.sections, List.mem_flatMap, List.mem_map] using hu
      have hl2 := (holdsList_cons_iff.mp hl).2
      refine WP.exists_execWithin (WP.loop_iter (by simp only [Cond.holds_lt, hf.s_eq]; omega) ?_)
      have ⟨hcarry, hstop⟩ := hbody a S e eu y hf (List.length_cons.symm ▸ hd) hea heu hl hInv
      cases hns : succIn (toList a) e with
      | none =>
        wram_call (hcarry hns) with z₁ ⟨hz₁f, hz₁j, hz₁Inv, hz₁m, hz₁e⟩
        have hlu' : HoldsList (base + (j + 1)) eu z₁.mem := fun i =>
          (hz₁m (base + (j + 1) + i.val) (by omega)).trans
            (by simpa only [Block.read, Nat.add_assoc] using hl2 i)
        wram_call (ih eu z₁ hz₁f (by omega) heu (hz₁j ▸ hlu') hz₁Inv) with z ⟨hzf, hzm, hzs, hzn⟩
        rw [hz₁j] at hzm hzs
        simp only [List.map_cons, nextSection, hns, Option.map_eq_some_iff, Option.map_eq_none_iff]
        refine ⟨by simp only [List.length_cons, Nat.mul_succ]; omega, hzf,
          fun addr haddr => by rw [hzm addr (by omega), hz₁m addr (by omega)], ?_, hzn⟩
        rintro _ ⟨u'', hu'', rfl⟩
        exact ⟨(hzs u'' hu'').1, holdsList_cons_iff.mpr ⟨by rw [hzm _ (by omega), hz₁e],
          by simpa only [Nat.add_assoc] using (hzs u'' hu'').2⟩⟩
      | some e' =>
        wram_call (hstop e' hns) with z ⟨hzf, hzj, hzm, hze⟩
        refine WP.loop_exit (by simp only [Cond.holds_lt, hzf.s_eq, hzj]; omega) ?_
        simp only [List.map_cons, nextSection, hns, Option.some.injEq, reduceCtorEq]
        refine ⟨by simp only [List.length_cons, Nat.mul_succ]; omega, hzf,
          fun addr haddr => hzm addr (by omega), ?_, False.elim⟩
        rintro _ rfl
        exact ⟨hzj, holdsList_cons_iff.mpr
          ⟨hze, fun i => (hzm (base + j + 1 + i.val) (by omega)).trans (hl2.get i.val i.isLt)⟩⟩
  wram_exec * [hf.zero_eq]
  wram_call (hloop S u (y.set jR 0) (hf.set (by decide) 0) (by wram_simp [hlen]) hu
    (by wram_simp [hl]) hInv) with z ⟨hzf, hzm, hzs, hzn⟩
  simp only [Data.set_regs, Function.update_self, Nat.add_zero, Data.set_mem] at hzm hzs hzn
  have hjz : z.regs jR ≤ s + 1 := by
    rcases hns : nextSection (S.map toList) u with _ | u'
    exacts [(hzn hns).le.trans (Nat.le_succ s), (hzs u' hns).1.le]
  wram_exec * [hzf.fits_le, hzf.s_eq]
  exact ⟨by simp only [hlen]; omega, hzf.set hcont _, hzm,
    fun u' h => ⟨by wram_simp [(hzs u' h).1], (hzs u' h).2⟩, fun h => by wram_simp [hzn h]⟩

end Frame

/-! ### The clause odometer -/

/-- Set `D[j]` to the first clause address. -/
def initDBody : Code .standard 32 := ram[ adr ← dBase + jR; *adr ← cBeg; jR ← jR + one ]

/-- Set `D[j], …, D[s - 1]` to the first clause address. -/
def initDLoop : Code .standard 32 := .loop (.lt jR sReg) initDBody

/-- **Start the clause odometer**: every entry of `D` is the first clause address. -/
def initD : Code .standard 32 := ram[ jR ← zero; ⟪initDLoop⟫ ]

/-- Advance `D[j]` to the next clause address, or, after the last clause, return it to the first
one and carry into `D[j + 1]`. Without a carry, `jR` becomes `s + 1` and the loop stops. -/
def incDBody : Code .standard 32 := ram[
  adr ← dBase + jR; dv ← *adr; lenR ← *dv; dv ← dv + one; dv ← dv + lenR;
  if dv = cEnd then [ *adr ← cBeg; jR ← jR + one ] else [ *adr ← dv; jR ← sReg + one ] ]

/-- The carries of the clause odometer from `D[j]` on. -/
def incDLoop : Code .standard 32 := .loop (.lt jR sReg) incDBody

/-- **Step the clause odometer**: `contO` becomes `0` after the last choice of clauses, and `1`
otherwise. -/
def incD : Code .standard 32 := ram[ jR ← zero; ⟪incDLoop⟫; contO ← jR - sReg ]

section ClauseOdometer

variable {w : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {x : Fin n} {b : Bool}
  {C Tb s Db : ℕ}

/-- Shared specification for filling `d` consecutive words starting at `dBase + jR` with the
register value `valR` up to limit register `limR`, used by both `initD_spec` and
`zeroScratch_spec`. -/
private theorem fillDLoop_spec {limR valR : Fin 32} (hlim_ne : limR ≠ jR ∧ limR ≠ adr)
    (hval_ne : valR ≠ jR ∧ valR ≠ adr) {lim val : ℕ}
    (hle_lim : lim ≤ 2 * s) (hfit_val : Fits w val) :
    ∀ (d : ℕ) (y : Data 32), ImpFrame w φ τ x b C Tb s Db y →
      y.regs limR = lim → y.regs valR = val → y.regs jR + d = lim →
      ∃ z, ExecWithin w
          (.loop (.lt jR limR) ram[ adr ← dBase + jR; *adr ← valR; jR ← jR + one ])
          y z (5 * d + 2) ∧
        ImpFrame w φ τ x b C Tb s Db z ∧
        HoldsList (Db + y.regs jR) (List.replicate d val) z.mem ∧
        ∀ a, a < Db + y.regs jR ∨ Db + lim ≤ a → z.mem a = y.mem a
  | 0, y, hf, hlim, _, hd => by
    have hc : ¬(Cond.lt jR limR).Holds y := by simp [Cond.holds_lt, hlim]; omega
    exact ⟨y, (ExecWithin.loop_exit hc).mono (by omega), hf, by simp [holdsList_nil],
      fun _ _ => rfl⟩
  | d + 1, y, hf, hlim, hval, hd => by
    obtain ⟨j, hj⟩ : ∃ j, y.regs jR = j := ⟨_, rfl⟩
    rw [hj] at hd ⊢
    have hc : (Cond.lt jR limR).Holds y := by simp [Cond.holds_lt, hlim, hj]; omega
    refine WP.exists_execWithin (WP.loop_iter hc ?_)
    wram_exec * [hf.fits_le, hf.dBase_eq, hf.one_eq]
    wram_call (fillDLoop_spec hlim_ne hval_ne hle_lim hfit_val d _ (by struct_frame hf) ..) framed
      [hlim_ne.1, hlim_ne.2, hlim, hval_ne.1, hval_ne.2, hval] with v m ⟨hzf, hzl, hzm⟩
    refine ⟨by omega, hzf, ?_, fun a ha => by mem_frame⟩
    rw [List.replicate_succ, holdsList_cons_iff]
    exact ⟨by mem_frame, by simpa [Nat.add_assoc] using hzl⟩

/-- **Start the clause odometer**: `D` holds `s` copies of the first clause address, and the
memory outside `D` is unchanged, within `5 s + 3` instructions. -/
theorem initD_spec (y : Data 32) (hf : ImpFrame w φ τ x b C Tb s Db y) :
    ∃ z, ExecWithin w initD y z (5 * s + 3) ∧ ImpFrame w φ τ x b C Tb s Db z ∧
      HoldsList Db (List.replicate s C) z.mem ∧
      ∀ a, a < Db ∨ Db + s ≤ a → z.mem a = y.mem a := by
  wram_exec * [initD, initDLoop, initDBody, hf.zero_eq]
  wram_call (fillDLoop_spec (s := s) (lim := s) (val := C) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ (by omega) (by have := hf.clauses_le; fits [hf.fits]) s _
    (by struct_frame hf) ..) framed [hf.s_eq, hf.cBeg_eq] with v m ⟨hzf, hzl, hzm⟩
  exact ⟨by omega, hzf, hzl, hzm⟩

/-- **Step the clause odometer** on a choice `t` of `s` clause addresses in `D`: if the odometer
step on `t` has a result, `D` holds it and `contO = 1`; if not, `contO = 0`. The memory outside
`D` is unchanged, within `12 s + 4` instructions. -/
theorem incD_spec (t : List ℕ) (y : Data 32) (hf : ImpFrame w φ τ x b C Tb s Db y)
    (ht : t ∈ (List.replicate s (clauseAddrs C φ)).sections) (hl : HoldsList Db t y.mem) :
    ∃ z, ExecWithin w incD y z (12 * s + 4) ∧ ImpFrame w φ τ x b C Tb s Db z ∧
      (∀ a, a < Db ∨ Db + s ≤ a → z.mem a = y.mem a) ∧
      (∀ t', nextSection (List.replicate s (clauseAddrs C φ)) t = some t' →
        z.regs contO = 1 ∧ HoldsList Db t' z.mem) ∧
      (nextSection (List.replicate s (clauseAddrs C φ)) t = none → z.regs contO = 0) := by
  rw [← List.map_replicate (a := ()) (f := fun _ : Unit => clauseAddrs C φ)] at ht ⊢
  refine odometer_spec (c := 10) (by decide) le_rfl (fun _ : Unit => clauseAddrs C φ)
    (fun _ _ => True) (fun _ S a eu y hf hd haA _ hl _ => ?_) hf List.length_replicate ht hl trivial
  obtain ⟨j, hj⟩ : ∃ j, y.regs jR = j := ⟨_, rfl⟩
  rw [hj] at hd hl ⊢
  have hb_hi := (bounds_of_mem_clauseAddrs haA).2
  have hla := (holdsList_cons_iff.mp hl).1
  have hlen := mem_clauseAddr hf.clauses haA
  have hcl_le := hf.clauses_le
  have hsucc := succIn_clauseAddrs haA
  simp only [List.length_cons] at hd
  by_cases hend : a + 1 + (clauseOf C φ a).length = C + (encodeClauses φ).length
  · simp only [hsucc, hend, ↓reduceIte, reduceCtorEq]
    refine ⟨fun _ => ?_, fun _ => False.elim⟩
    wram_exec * [incDBody, hf.fits_le, hf.dBase_eq, hf.one_eq, hf.cEnd_eq, hf.cBeg_eq, hend]
    have hhead := headD_clauseAddrs (a := C)
      (fun h : φ = [] => nomatch (h ▸ haA : a ∈ clauseAddrs C [])) 0
    exact ⟨by struct_frame hf, by wram_simp, trivial, fun _ h => by wram_simp [h],
      by wram_simp [hhead]⟩
  · simp only [hsucc, hend, ↓reduceIte, reduceCtorEq, Option.some.injEq]
    refine ⟨False.elim, fun a' h => ?_⟩
    wram_exec * [incDBody, hf.fits_le, hf.dBase_eq, hf.one_eq, hf.cEnd_eq, hf.s_eq, hend]
    exact ⟨by struct_frame hf, by wram_simp, fun _ h' => by wram_simp [h'], by wram_simp [← h]⟩

end ClauseOdometer

/-! ### The literal odometer -/

/-- The addresses of the literal codes of the clause stored at address `p`. -/
def litAddrs (C : ℕ) (φ : CNF (Fin n)) (p : ℕ) : List ℕ :=
  List.range' (p + 1) (clauseOf C φ p).length

/-- Set `E[j]` to the first literal address of the clause `D[j]`, and clear `sat` if that clause
is empty. -/
def initEBody : Code .standard 32 := ram[
  adr ← dBase + jR; dv ← *adr; lenR ← *dv;
  if lenR = zero then [ sat ← zero ] else [ sat ← sat ];
  dv ← dv + one; adr ← eBase + jR; *adr ← dv; jR ← jR + one ]

/-- Start `E[j], …, E[s - 1]`. -/
def initELoop : Code .standard 32 := .loop (.lt jR sReg) initEBody

/-- **Start the literal odometer**: every entry of `E` is the first literal address of its clause,
and `sat = 1` exactly when no chosen clause is empty. -/
def initE : Code .standard 32 := ram[ sat ← one; jR ← zero; ⟪initELoop⟫ ]

/-- Advance `E[j]` to the next literal address of the clause `D[j]`, or, after its last literal,
return it to the first one and carry into `E[j + 1]`. Without a carry, `jR` becomes `s + 1` and
the loop stops. -/
def incEBody : Code .standard 32 := ram[
  adr ← eBase + jR; ev ← *adr; ev ← ev + one; dv ← dBase + jR; dv ← *dv; lenR ← *dv;
  stop ← dv + one; stop ← stop + lenR;
  if ev = stop then [ ev ← dv + one; *adr ← ev; jR ← jR + one ]
  else [ *adr ← ev; jR ← sReg + one ] ]

/-- The carries of the literal odometer from `E[j]` on. -/
def incELoop : Code .standard 32 := .loop (.lt jR sReg) incEBody

/-- **Step the literal odometer**: `contI` becomes `0` after the last choice of literals, and `1`
otherwise. -/
def incE : Code .standard 32 := ram[ jR ← zero; ⟪incELoop⟫; contI ← jR - sReg ]

section LiteralOdometer

variable {w : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {x : Fin n} {b : Bool}
  {C Tb s Db : ℕ}

/-- **Start the literal odometer** on a choice `t` of `s` clause addresses in `D`: `E` holds their
first literal addresses, `sat = 1` exactly when none of the clauses is empty, `D` is kept, and the
memory outside `E` is unchanged, within `12 s + 4` instructions. -/
theorem initE_spec (t : List ℕ) (y : Data 32) (hf : ImpFrame w φ τ x b C Tb s Db y)
    (ht : t ∈ (List.replicate s (clauseAddrs C φ)).sections) (hl : HoldsList Db t y.mem) :
    ∃ z, ExecWithin w initE y z (12 * s + 4) ∧ ImpFrame w φ τ x b C Tb s Db z ∧
      (∀ a, a < Db + s ∨ Db + 2 * s ≤ a → z.mem a = y.mem a) ∧
      HoldsList (Db + s) (t.map (· + 1)) z.mem ∧
      z.regs sat = (t.all fun a => (clauseOf C φ a).length != 0).toNat := by
  obtain ⟨hlen, hA⟩ := Cslib.ForMathlib.List.mem_sections_replicate.mp ht
  have hcl_le := hf.clauses_le
  wram_exec * [initE, initELoop, hf.one_eq, hf.zero_eq]
  wram_loop_count (fun j z =>
      (∀ (i : ℕ) (hi : i < t.length), i < j → z.mem (Db + s + i) = t[i] + 1) ∧
      (∀ a, a < Db + s ∨ Db + s + j ≤ a → z.mem a = y.mem a) ∧
      z.regs sat = ((t.take j).all fun a => (clauseOf C φ a).length != 0).toNat)
    limit s cost 10 [hf.s_eq]
  · rfl
  · intro j hj v m hjr ⟨hE, hkeep, hsat⟩
    set a := t[j]'(by omega)
    have haA : a ∈ clauseAddrs C φ := hA a (List.getElem_mem _)
    have hb_hi := (bounds_of_mem_clauseAddrs haA).2
    have hla : m (Db + j) = a := by rw [hkeep _ (Or.inl (by omega))]; exact hl.get j (by omega)
    have hlen_a : m a = (clauseOf C φ a).length := by
      rw [hkeep _ (Or.inl (by omega))]; exact mem_clauseAddr hf.clauses haA
    wram_exec * [initEBody, hjr, hsat, hf.fits_le, hf.dBase_eq, hla, hlen_a, hf.zero_eq,
      hf.one_eq, hf.eBase_eq]
    all_goals
      refine ⟨by wram_simp, fun i hi hij => ?_, fun addr haddr => by mem_frame, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
        · exact (by mem_frame : _ = m (Db + s + i)).trans (hE i hi hlt)
        · wram_simp [a]
      · wram_simp [List.take_succ_eq_append_getElem (by omega : j < t.length),
          List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        dsimp only [a] at hc
        first | simp only [hc, bne_self_eq_false, Bool.and_false, Bool.toNat_false]
              | simp only [bne_iff_ne.mpr hc, Bool.and_true]
  · intro v m _ ⟨hE, hkeep, hsat⟩
    have hm : ∀ a < Db, m a = y.mem a := fun a ha => hkeep a (Or.inl (by omega))
    refine ⟨by omega, by struct_frame hf, fun a ha => hkeep a (ha.imp id fun h => by omega),
      fun i => by
        simpa only [Block.read, Fin.getElem_fin, List.getElem_map] using
          hE i.val (by simpa only [List.length_map] using i.isLt)
            (by simpa only [List.length_map, hlen] using i.isLt),
      by rw [hsat, List.take_of_length_le hlen.le]⟩

/-- **Step the literal odometer** on clause addresses `t` in `D` and a choice `e` of one literal
address of each in `E`: if the odometer step on `e` has a result, `E` holds it and `contI = 1`; if
not, `contI = 0`. The memory outside `E` is unchanged, within `14 s + 4` instructions. -/
theorem incE_spec (t e : List ℕ) (y : Data 32) (hf : ImpFrame w φ τ x b C Tb s Db y)
    (ht : t ∈ (List.replicate s (clauseAddrs C φ)).sections) (hl : HoldsList Db t y.mem)
    (hle : HoldsList (Db + s) e y.mem) (he : e ∈ (t.map (litAddrs C φ)).sections) :
    ∃ z, ExecWithin w incE y z (14 * s + 4) ∧ ImpFrame w φ τ x b C Tb s Db z ∧
      (∀ a, a < Db + s ∨ Db + 2 * s ≤ a → z.mem a = y.mem a) ∧
      (∀ e', nextSection (t.map (litAddrs C φ)) e = some e' →
        z.regs contI = 1 ∧ HoldsList (Db + s) e' z.mem) ∧
      (nextSection (t.map (litAddrs C φ)) e = none → z.regs contI = 0) := by
  obtain ⟨hlen, hA⟩ := Cslib.ForMathlib.List.mem_sections_replicate.mp ht
  refine odometer_spec (c := 12) (by decide) (by omega) (litAddrs C φ)
    (fun du z => (∀ a ∈ du, a ∈ clauseAddrs C φ) ∧ HoldsList (Db + z.regs jR) du z.mem)
    (fun a du e₀ eu y hf hd hea _ hle ⟨hAu, hld⟩ => ?_) hf hlen he hle ⟨hA, by wram_simp [hl]⟩
  obtain ⟨j, hj⟩ : ∃ j, y.regs jR = j := ⟨_, rfl⟩
  rw [hj] at hd hle hld ⊢
  have haA : a ∈ clauseAddrs C φ := hAu a (by simp)
  have hb_hi := (bounds_of_mem_clauseAddrs haA).2
  obtain ⟨hla, hlu⟩ := holdsList_cons_iff.mp hld
  have hle₀ := (holdsList_cons_iff.mp hle).1
  have hlen_a := mem_clauseAddr hf.clauses haA
  have hcl_le := hf.clauses_le
  have hea' : a + 1 ≤ e₀ ∧ e₀ < a + 1 + (clauseOf C φ a).length := by
    simpa only [litAddrs, List.mem_range'_1] using hea
  have hsucc := succIn_range' hea
  simp only [List.length_cons] at hd
  by_cases hend : e₀ + 1 = a + 1 + (clauseOf C φ a).length
  · simp only [litAddrs, hsucc, hend, ↓reduceIte, reduceCtorEq]
    refine ⟨fun _ => ?_, fun _ => False.elim⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (clauseOf C φ a).length ≠ 0 by omega)
    wram_exec * [incEBody, hf.fits_le, hf.eBase_eq, hf.dBase_eq, hf.one_eq, hend]
    refine ⟨by struct_frame hf, by wram_simp,
      ⟨fun a' h => hAu a' (List.mem_cons_of_mem _ h), ?_⟩, fun _ h => by wram_simp [h],
      by wram_simp [hk, List.range'_succ, List.headD_cons]⟩
    wram_simp
    ram_keep hlu
  · simp only [litAddrs, hsucc, hend, ↓reduceIte, reduceCtorEq, Option.some.injEq]
    refine ⟨False.elim, fun e' h => ?_⟩
    wram_exec * [incEBody, hf.fits_le, hf.eBase_eq, hf.dBase_eq, hf.one_eq, hf.s_eq, hend]
    exact ⟨by struct_frame hf, by wram_simp, fun _ h' => by wram_simp [h'], by wram_simp [← h]⟩

end LiteralOdometer

/-! ### The compatibility test -/

/-- Compare the literal code at `E[k]` with `auxR`, the code of the complementary literal, and
clear `sat` if they are equal. -/
def pairBody : Code .standard 32 := ram[
  adr ← eBase + kR; ev ← *adr; ev ← *ev; if ev = auxR then [ sat ← zero ] else [ sat ← sat ];
  kR ← kR + one ]

/-- Compare the literal codes at `E[k], …, E[s - 1]` with `auxR`. -/
def pairLoop : Code .standard 32 := .loop (.lt kR sReg) pairBody

/-- Read the literal code at `E[j]` and clear `sat` if the literal is falsified: on `x` when its
sign is `b`, and elsewhere when the partial assignment sets its variable to the other sign. -/
def litHead : Code .standard 32 := ram[
  adr ← eBase + jR; dv ← *adr; litR ← *dv; auxR ← litR >>> one; sgnR ← litR &&& one;
  if auxR = xReg then [ if sgnR = bReg then [ sat ← zero ] else [ sat ← sat ] ]
  else [ adr ← tBase + auxR; lenR ← *adr; stop ← one - sgnR;
    if lenR = stop then [ sat ← zero ] else [ sat ← sat ] ] ]

/-- Test the literal at `E[j]`: it is not falsified, and no literal of `E` is its complement. -/
def litTest : Code .standard 32 := ram[
  ⟪litHead⟫; auxR ← litR ^^^ one; kR ← zero; ⟪pairLoop⟫; jR ← jR + one ]

/-- Test the literals at `E[j], …, E[s - 1]`. -/
def goodLoop : Code .standard 32 := .loop (.lt jR sReg) litTest

/-- **The compatibility test**: `sat = 1` exactly when the literals at the addresses in `E` are
compatible with the partial assignment with `x` set to `!b`. -/
def goodTest : Code .standard 32 := ram[ sat ← one; jR ← zero; ⟪goodLoop⟫ ]

/-- The code of the complementary literal stays below `2 n`. -/
theorem xor_one_lt {c m : ℕ} (h : c < 2 * m) : c ^^^ 1 < 2 * m := by
  rcases Nat.even_or_odd c with he | ho
  · rw [Nat.xor_one_of_even he]
    obtain ⟨k, rfl⟩ := he
    omega
  · rw [Nat.xor_one_of_odd ho]
    omega

section Compat

variable {w : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {x : Fin n} {b : Bool}
  {C Tb s Db : ℕ}

/-- **The test of one literal** at `E[j]`, with code `c`: `sat` is cleared if the literal is
falsified or the code of its complement occurs in `E`. The memory is unchanged. -/
private theorem litTest_spec (El : List ℕ) (f : Bool) (y : Data 32)
    (hf : ImpFrame w φ τ x b C Tb s Db y) (hj : y.regs jR < s)
    (hEl : HoldsList (Db + s) El y.mem) (hlen : El.length = s)
    (hcodes : ∀ p ∈ El, y.mem p < 2 * n) (hs : y.regs sat = f.toNat) :
    ∃ z, ExecWithin w litTest y z (9 * s + 20) ∧ z.mem = y.mem ∧ z.regs jR = y.regs jR + 1 ∧
      z.regs sat = (f && (litFine (fun v => y.mem (Tb + v)) x b.toNat
        (y.mem (El[y.regs jR]'(by omega))) &&
        (El.map y.mem).all (· != y.mem (El[y.regs jR]'(by omega)) ^^^ 1))).toNat := by
  obtain ⟨j, hjj⟩ : ∃ j, y.regs jR = j := ⟨_, rfl⟩
  simp only [hjj] at hj ⊢
  set c := y.mem (El[j]'(by omega)) with hc_def
  have hcl : c < 2 * n := hcodes _ (List.getElem_mem _)
  have ⟨hpE, hvar, hsgn, hst_le, hcd_le, hxor_lt⟩ : y.mem (Db + s + j) = El[j]'(by omega) ∧
      c >>> 1 < n ∧ c &&& 1 ≤ 1 ∧ Tb + n ≤ Db ∧ 2 * n ≤ Db ∧ c ^^^ 1 < 2 * n :=
    ⟨hEl.get j (by omega), by rw [Nat.shiftRight_eq_div_pow]; omega, Nat.and_le_right,
      hf.stored_le, hf.codes_le, xor_one_lt hcl⟩
  set g := f && litFine (fun v => y.mem (Tb + v)) x b.toNat c
  have hhead : ∃ y₁, ExecWithin w litHead y y₁ 13 ∧ y₁.mem = y.mem ∧ y₁.regs sat = g.toNat ∧
      y₁.regs litR = c := by
    wram_exec * [litHead, hf.fits_le, hf.eBase_eq, ← hc_def, hf.one_eq, hf.x_eq, hf.b_eq,
      hf.tBase_eq, hf.zero_eq]
    all_goals
      rename_i hvar_eq
      refine ⟨rfl, ?_, by wram_simp⟩
      wram_simp [hs, g, litFine, hvar_eq]
      first | simp only [hc, bne_self_eq_false, Bool.and_false, Bool.toNat_false]
            | simp only [bne_iff_ne.mpr hc, Bool.and_true]
  unfold litTest pairLoop
  refine WP.exists_execWithin ?_
  wram_call hhead framed with v₁ m₁ ⟨rfl, hs₁, hl₁⟩
  wram_exec * [hf.fits_le, hl₁, hf.one_eq, hf.zero_eq]
  wram_loop_count (fun k z => z.mem = y.mem ∧ z.regs sat =
      (g && ((El.take k).map y.mem).all (· != c ^^^ 1)).toNat) limit s cost 7
    [hf.s_eq, hs₁, List.take_zero, List.map_nil, List.all_nil, Bool.and_true]
  · rintro k hk v m hkr ⟨rfl, hsat⟩
    wram_exec * [pairBody, hf.fits_le, hf.eBase_eq, hkr, hEl.get k (by omega), hf.zero_eq,
      hf.one_eq, hsat]
    all_goals
      refine ⟨by wram_simp, by wram_simp, ?_⟩
      wram_simp [List.take_succ_eq_append_getElem (by omega : k < El.length),
        List.map_append, List.all_append, List.map_singleton, List.all_cons, List.all_nil,
        Bool.and_true]
      first | simp only [hc, bne_self_eq_false, Bool.and_false, Bool.toNat_false]
            | simp only [bne_iff_ne.mpr hc, Bool.and_true]
  · rintro v m _ ⟨rfl, hsat⟩
    wram_exec * [hf.fits_le, hf.one_eq, hjj]
    exact ⟨by wram_simp, by wram_simp,
      by wram_simp [hsat, List.take_of_length_le hlen.le, g, Bool.and_assoc]⟩

end Compat

section Good

variable {w : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {x : Fin n} {b : Bool}
  {C Tb s Db : ℕ}

/-- The time of the compatibility test on `s` literals. -/
def goodTime (s : ℕ) : ℕ := s * (9 * s + 22) + 4

/-- **The compatibility test**: `sat = 1` exactly when the literal codes at the addresses `El` in
`E` are compatible (`compatCodes`), within `goodTime s` instructions. The memory is unchanged. -/
theorem goodTest_spec (El : List ℕ) (hlen : El.length = s) (y : Data 32)
    (hf : ImpFrame w φ τ x b C Tb s Db y) (hEl : HoldsList (Db + s) El y.mem)
    (hcodes : ∀ p ∈ El, y.mem p < 2 * n) :
    ∃ z, ExecWithin w goodTest y z (goodTime s) ∧ z.mem = y.mem ∧
      z.regs sat = (compatCodes (fun v => y.mem (Tb + v)) x b.toNat (El.map y.mem)).toNat := by
  let P (p : ℕ) := litFine (fun v => y.mem (Tb + v)) x b.toNat (y.mem p) &&
    (El.map y.mem).all (· != y.mem p ^^^ 1)
  wram_exec * [goodTest, goodLoop, hf.one_eq, hf.zero_eq]
  wram_loop_count (fun j z => z.mem = y.mem ∧ z.regs sat = ((El.take j).all P).toNat)
    limit s cost (9 * s + 20) [hf.s_eq, List.take_zero, List.all_nil, Bool.toNat_true]
  · intro j hj v m hjr ⟨hm, hsat⟩
    subst hm
    wram_call (litTest_spec El ((El.take j).all P) _ (by struct_frame hf) ..) framed [hjr, hsat]
      with v' m' ⟨hm', hj', hs'⟩
    subst hm'
    refine ⟨le_rfl, hj', rfl, ?_⟩
    wram_simp [hs', List.take_succ_eq_append_getElem (by omega : j < El.length),
      List.all_append, List.all_cons, List.all_nil, Bool.and_true, P]
  · intro v m _ ⟨hm, hsat⟩
    subst hm
    refine ⟨by simp only [goodTime]; nlinarith, rfl, ?_⟩
    simpa only [compatCodes, List.all_map, Function.comp_def, P,
      List.take_of_length_le hlen.le] using hsat

end Good

/-! ### Sections: shape and size -/

/-- With an empty list among `L`, there is no section. -/
theorem sections_eq_nil_of_nil_mem {α : Type*} : ∀ {L : List (List α)}, [] ∈ L → L.sections = []
  | [], h => by simp at h
  | l :: L, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simp [sections_eq_nil_of_nil_mem h]

/-- Without an empty list among `L`, the first section picks the first entry of every list. -/
theorem sections_eq_cons_headD {α : Type*} (d : α) : ∀ {L : List (List α)},
    (∀ l ∈ L, l ≠ []) → ∃ xs, L.sections = L.map (·.headD d) :: xs
  | [], _ => ⟨[], rfl⟩
  | l :: L, h => by
    obtain ⟨xs, hxs⟩ := sections_eq_cons_headD d (L := L) fun l' hl' =>
      h l' (List.mem_cons_of_mem _ hl')
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil (h l (by simp))
    refine ⟨l'.map (· :: L.map (·.headD d)) ++ xs.flatMap (fun t => (a :: l').map (· :: t)), ?_⟩
    simp only [List.sections, hxs, List.flatMap_cons, List.map_cons, List.cons_append,
      List.headD_cons]

/-- The number of sections of lists of length at most `m`. -/
theorem length_sections_le {α : Type*} {m : ℕ} : ∀ {L : List (List α)},
    (∀ l ∈ L, l.length ≤ m) → L.sections.length ≤ m ^ L.length
  | [], _ => by simp
  | l :: L, h => by
    have ih := length_sections_le (L := L) fun l' hl' => h l' (by simp [hl'])
    simp only [List.sections, List.length_cons, pow_succ]
    rw [List.length_flatMap_of_forall_length_eq (fun _ _ => List.length_map _)]
    have := h l (by simp)
    calc L.sections.length * l.length ≤ m ^ L.length * m := Nat.mul_le_mul ih this

/-- `List.all` depends only on the values of the test on the list. -/
theorem all_congr_of_mem {α : Type*} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]

/-- Compatibility through codes reads only the codes and the words of their variables. -/
private theorem compatCodes_congr {m₁ m₂ : ℕ → ℕ} {Tb x b : ℕ} {El : List ℕ}
    (hE : ∀ p ∈ El, m₁ p = m₂ p) (hc : ∀ p ∈ El, m₁ p < 2 * n)
    (hτ : ∀ v < n, m₁ (Tb + v) = m₂ (Tb + v)) :
    compatCodes (fun v => m₁ (Tb + v)) x b (El.map m₁) =
      compatCodes (fun v => m₂ (Tb + v)) x b (El.map m₂) := by
  rw [← List.map_congr_left hE]
  unfold compatCodes
  refine all_congr_of_mem fun c hc' => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc'
  have hv : m₁ p >>> 1 < n := by rw [Nat.shiftRight_eq_div_pow]; have := hc p hp; omega
  simp only [litFine, hτ _ hv]

/-- The literal addresses of a clause address hold literal codes, below `2 n`. -/
private theorem mem_litAddr_lt {mem : ℕ → ℕ} {C : ℕ} {φ : CNF (Fin n)}
    (hφ : HoldsList C (encodeClauses φ) mem) {a : ℕ} (ha : a ∈ clauseAddrs C φ) {p : ℕ}
    (hp : p ∈ litAddrs C φ a) : mem p < 2 * n := by
  simp only [litAddrs, List.mem_range'_1] at hp
  obtain ⟨i, rfl⟩ : ∃ i, p = a + 1 + i := ⟨p - (a + 1), by omega⟩
  have hget := (holdsList_clauseOf hφ ha).get (i + 1) (by simp [encodeClause_eq]; omega)
  rw [show a + (i + 1) = a + 1 + i by omega] at hget
  simpa only [hget, encodeClause_eq, List.getElem_cons_succ, List.getElem_map] using litCode_lt _

/-- The literal addresses of a clause address lie in the encoding of the clauses. -/
theorem lt_of_mem_litAddrs {C : ℕ} {φ : CNF (Fin n)} {a : ℕ} (ha : a ∈ clauseAddrs C φ) {p : ℕ}
    (hp : p ∈ litAddrs C φ a) : p < C + (encodeClauses φ).length := by
  have := bounds_of_mem_clauseAddrs ha
  simp only [litAddrs, List.mem_range'_1] at hp
  omega

/-- A clause has at most as many literals as the encoding has words. -/
theorem length_litAddrs_le {C : ℕ} {φ : CNF (Fin n)} {a : ℕ} (ha : a ∈ clauseAddrs C φ) :
    (litAddrs C φ a).length ≤ (encodeClauses φ).length := by
  have := bounds_of_mem_clauseAddrs ha
  simp only [litAddrs, List.length_range']
  omega

/-- There are at most as many clauses as the encoding has words. -/
theorem length_clauseAddrs_le : ∀ (a : ℕ) (φ : CNF (Fin n)),
    (clauseAddrs a φ).length ≤ (encodeClauses φ).length
  | _, [] => by simp [clauseAddrs]
  | a, c :: φ => by
    have := length_clauseAddrs_le (a + 1 + c.length) φ
    simp only [clauseAddrs, List.length_cons, encodeClauses_cons, List.length_append,
      length_encodeClause]
    omega

/-! ### The search over choices of literals -/

/-- One step of the literal search: test the current choice, and stop if it is compatible;
otherwise step the odometer. -/
def innerBody : Code .standard 32 := ram[
  ⟪goodTest⟫; if sat = one then [ contI ← zero ] else [ ⟪incE⟫ ] ]

/-- The literal search from the current choice on. -/
def innerLoop : Code .standard 32 := .loop (.lt zero contI) innerBody

/-- **The literal search**: `sat = 1` exactly when some choice of one literal address from each
clause in `D` is compatible. -/
def innerSearch : Code .standard 32 := ram[
  ⟪initE⟫; if sat = one then [ contI ← one; ⟪innerLoop⟫ ] else [ sat ← sat ] ]

/-- The time of one step of the literal search. -/
def innerIter (s : ℕ) : ℕ := goodTime s + 14 * s + 9

/-- The time of the literal search, with at most `E ^ s` choices of literals. -/
def innerTime (s E : ℕ) : ℕ := 12 * s + 8 + E ^ s * innerIter s

section Inner

variable {w : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {x : Fin n} {b : Bool}
  {C Tb s Db : ℕ}

/-- The test of the literal search, on the memory `m`. -/
def litOk (m : ℕ → ℕ) (Tb : ℕ) (x : Fin n) (b : Bool) (e : List ℕ) : Bool :=
  compatCodes (fun v => m (Tb + v)) x b.toNat (e.map m)

private theorem mem_litAddrs_of_mem_sections {C : ℕ} {φ : CNF (Fin n)} {t e : List ℕ}
    (he : e ∈ (t.map (litAddrs C φ)).sections) {p : ℕ} (hp : p ∈ e) :
    ∃ a ∈ t, p ∈ litAddrs C φ a := by
  have h2 := List.mem_sections.mp he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have := (List.forall₂_iff_get.mp h2).2 i hi (by simpa [← h2.length_eq] using hi)
  simp only [List.get_eq_getElem, List.getElem_map] at this
  exact ⟨_, List.getElem_mem _, this⟩

/-- The test of the literal search reads only memory below `Db`. -/
theorem litOk_congr {t : List ℕ} (ht : t ∈ (List.replicate s (clauseAddrs C φ)).sections)
    {m₁ m₂ : ℕ → ℕ} (hcl : HoldsList C (encodeClauses φ) m₁)
    (hle : C + (encodeClauses φ).length ≤ Db) (hTb : Tb + n ≤ Db) (hm : ∀ a < Db, m₂ a = m₁ a)
    {e : List ℕ} (he : e ∈ (t.map (litAddrs C φ)).sections) :
    litOk m₂ Tb x b e = litOk m₁ Tb x b e := by
  obtain ⟨-, htA⟩ := Cslib.ForMathlib.List.mem_sections_replicate.mp ht
  refine compatCodes_congr (n := n) (fun p hp => ?_) (fun p hp => ?_) (fun v hv => hm _ (by omega))
  · obtain ⟨a, ha, hpa⟩ := mem_litAddrs_of_mem_sections he hp
    exact hm p (by have := lt_of_mem_litAddrs (htA a ha) hpa; omega)
  · obtain ⟨a, ha, hpa⟩ := mem_litAddrs_of_mem_sections he hp
    rw [hm p (by have := lt_of_mem_litAddrs (htA a ha) hpa; omega)]
    exact mem_litAddr_lt hcl (htA a ha) hpa

/-- Shared search loop driver for `innerLoop` (`stopVal = true`, `List.any`) and `outerLoop`
(`stopVal = false`, `List.all`): tests each enumerated section, stops early on `stopVal`, and
otherwise steps the odometer. -/
private theorem searchLoop_spec {stopVal : Bool} {stopReg contR : Fin 32}
    {testCode incCode : Code .standard 32} {tTest tInc base : ℕ}
    (hcont_ne : contR ∉ ({zero, one, xReg, bReg, cBeg, cEnd, tBase, sReg, dBase, eBase} :
      Finset (Fin 32)))
    (hcont_sat : contR ≠ sat) (hpres_sat : incCode.Preserves sat)
    (hstop : ∀ y, ImpFrame w φ τ x b C Tb s Db y → y.regs stopReg = stopVal.toNat)
    (hlo : Db ≤ base)
    (L : List (List ℕ)) (test : (ℕ → ℕ) → List ℕ → Bool) (Keep : Data 32 → Prop)
    (htest : ∀ e y, ImpFrame w φ τ x b C Tb s Db y → Keep y → e ∈ L.sections →
      HoldsList base e y.mem →
      ∃ z, ExecWithin w testCode y z tTest ∧ ImpFrame w φ τ x b C Tb s Db z ∧ Keep z ∧
        (∀ a, a < base ∨ Db + 2 * s ≤ a → z.mem a = y.mem a) ∧
        HoldsList base e z.mem ∧ z.regs sat = (test y.mem e).toNat)
    (hinc : ∀ e y, ImpFrame w φ τ x b C Tb s Db y → Keep y → e ∈ L.sections →
      HoldsList base e y.mem →
      ∃ z, ExecWithin w incCode y z tInc ∧ ImpFrame w φ τ x b C Tb s Db z ∧ Keep z ∧
        (∀ a, a < base ∨ Db + 2 * s ≤ a → z.mem a = y.mem a) ∧
        (∀ e', nextSection L e = some e' → z.regs contR = 1 ∧ HoldsList base e' z.mem) ∧
        (nextSection L e = none → z.regs contR = 0))
    (hcongr : ∀ {y₁ : Data 32} {m₂ : ℕ → ℕ} {e}, ImpFrame w φ τ x b C Tb s Db y₁ →
      e ∈ L.sections → (∀ a < Db, m₂ a = y₁.mem a) → test m₂ e = test y₁.mem e)
    (xs : List (List ℕ)) (e : List ℕ) (y : Data 32)
    (hf : ImpFrame w φ τ x b C Tb s Db y) (hk : Keep y) (he : HoldsList base e y.mem)
    (hc : y.regs contR = 1) (hen : Enumerates L (e :: xs))
    (hmem : ∀ e' ∈ e :: xs, e' ∈ L.sections) :
    ∃ z, ExecWithin w (.loop (.lt zero contR)
          ram[ ⟪testCode⟫; if sat = stopReg then [ contR ← zero ] else [ ⟪incCode⟫ ] ])
        y z ((xs.length + 1) * (tTest + tInc + 4) + 2) ∧
      ImpFrame w φ τ x b C Tb s Db z ∧
      (∀ a, a < base ∨ Db + 2 * s ≤ a → z.mem a = y.mem a) ∧
      z.regs sat = (if stopVal then (e :: xs).any (test y.mem)
        else (e :: xs).all (test y.mem)).toNat := by
  have he' := hmem e (by simp)
  have hcond : (Cond.lt zero contR).Holds y := by simp only [Cond.holds_lt, hf.zero_eq, hc]; omega
  refine WP.exists_execWithin (WP.loop_iter hcond ?_)
  wram_call (htest e y hf hk he' he) with z₁ ⟨hz₁f, hz₁k, hz₁m, hz₁e, hz₁s⟩
  by_cases hok : test y.mem e = stopVal
  · wram_exec * [hz₁s, hok, hstop z₁ hz₁f, hz₁f.zero_eq]
    refine WP.loop_exit (by wram_simp [Cond.holds_lt, hz₁f.zero_eq]) ?_
    have hiter : tTest + tInc + 4 ≤ (xs.length + 1) * (tTest + tInc + 4) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    refine ⟨by omega, hz₁f.set hcont_ne _, hz₁m, ?_⟩
    wram_simp [hcont_sat.symm, hz₁s]
    cases stopVal <;> simp [hok]
  · have hte : test y.mem e = !stopVal := by cases h1 : test y.mem e <;> cases stopVal <;> simp_all
    have hne : (test y.mem e).toNat ≠ stopVal.toNat := by cases stopVal <;> simp [hte]
    wram_exec * [hz₁s, hstop z₁ hz₁f, hne]
    wram_call (hinc e z₁ hz₁f hz₁k he' hz₁e) with z₂ ⟨hz₂f, hz₂k, hz₂m, hz₂s, hz₂n⟩
    have hz₂sat : z₂.regs sat = (test y.mem e).toNat := by
      rw [ExecWithin.regs_eq ‹ExecWithin w incCode z₁ z₂ tInc› hpres_sat, hz₁s]
    match hxs : xs with
    | [] =>
      have hn : nextSection L e = none := by simpa using hen.head
      refine WP.loop_exit (by simp only [Cond.holds_lt, hz₂f.zero_eq, hz₂n hn]; omega) ?_
      refine ⟨by simp only [List.length_nil]; omega, hz₂f,
        fun a ha => (hz₂m a ha).trans (hz₁m a ha), ?_⟩
      rw [hz₂sat]
      cases stopVal <;> simp_all
    | e' :: xs' =>
      have hn : nextSection L e = some e' := by simpa using hen.head
      obtain ⟨hc₂, he₂⟩ := hz₂s e' hn
      wram_call (searchLoop_spec hcont_ne hcont_sat hpres_sat hstop hlo L test Keep
        htest hinc hcongr xs' e' z₂ hz₂f hz₂k he₂ hc₂ hen.tail
        fun e'' h => hmem e'' (List.mem_cons_of_mem _ h)) with z₃ ⟨hz₃f, hz₃m, hz₃s⟩
      refine ⟨by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, hz₃f,
        fun a ha => (hz₃m a ha).trans ((hz₂m a ha).trans (hz₁m a ha)), ?_⟩
      have hcongr' : ∀ e'' ∈ e' :: xs', test z₂.mem e'' = test y.mem e'' := fun e'' h =>
        hcongr hf (hmem e'' (List.mem_cons_of_mem _ h)) fun a ha =>
          (hz₂m a (Or.inl (by omega))).trans (hz₁m a (Or.inl (by omega)))
      rw [hz₃s]
      cases stopVal <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hte ⊢
      · rw [List.all_cons (a := e), hte, Bool.true_and, all_congr_of_mem hcongr']
      · rw [List.any_cons (a := e), hte, Bool.false_or, any_congr_of_mem hcongr']
termination_by xs.length
decreasing_by simp

/-- **The literal search** on a choice `t` of `s` clause addresses in `D`: `sat = 1` exactly when
some choice of one literal address from each clause is compatible, within `innerTime s E`
instructions, where `E` is the length of the encoding of the clauses. The memory outside `E` is
unchanged. -/
theorem innerSearch_spec (t : List ℕ) (ht : t ∈ (List.replicate s (clauseAddrs C φ)).sections)
    (y : Data 32) (hf : ImpFrame w φ τ x b C Tb s Db y) (hl : HoldsList Db t y.mem) :
    ∃ z, ExecWithin w innerSearch y z (innerTime s (encodeClauses φ).length) ∧
      ImpFrame w φ τ x b C Tb s Db z ∧
      (∀ a, a < Db + s ∨ Db + 2 * s ≤ a → z.mem a = y.mem a) ∧
      z.regs sat = ((t.map (litAddrs C φ)).sections.any (litOk y.mem Tb x b)).toNat := by
  obtain ⟨htlen, htA⟩ := Cslib.ForMathlib.List.mem_sections_replicate.mp ht
  unfold innerSearch
  refine WP.exists_execWithin ?_
  wram_call (initE_spec t y hf ht hl) framed with v₁ m₁ ⟨hz₁f, hz₁m, hz₁e, hz₁s⟩
  rcases hall : t.all fun a => (clauseOf C φ a).length != 0
  · obtain ⟨a, ha, ha0⟩ : ∃ a ∈ t, (clauseOf C φ a).length = 0 := by simpa using hall
    have hnil : [] ∈ t.map (litAddrs C φ) := List.mem_map.mpr ⟨a, ha, by simp [litAddrs, ha0]⟩
    wram_exec * [hz₁s, hall, hf.one_eq]
    exact ⟨by simp only [innerTime]; omega, by struct_frame hz₁f, fun a ha => by mem_frame,
      by wram_simp [sections_eq_nil_of_nil_mem hnil, List.any_nil]⟩
  · obtain ⟨xs, hxs⟩ := sections_eq_cons_headD 0 (L := t.map (litAddrs C φ)) fun _ h => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      simp [litAddrs, bne_iff_ne.mp (List.all_eq_true.mp hall a ha)]
    rw [show (t.map (litAddrs C φ)).map (·.headD 0) = t.map (· + 1) from List.map_map.trans <|
      List.map_congr_left fun a ha => by
        obtain ⟨k, hk⟩ :=
          Nat.exists_eq_succ_of_ne_zero (bne_iff_ne.mp (List.all_eq_true.mp hall a ha))
        simp only [Function.comp_apply, litAddrs, hk, List.range'_succ, List.headD_cons]] at hxs
    wram_exec * [hz₁s, hall, hf.one_eq]
    wram_call (searchLoop_spec (τ := τ) (x := x) (b := b) (stopVal := true) (stopReg := one)
      (contR := contI) (testCode := goodTest) (incCode := incE) (tTest := goodTime s)
      (tInc := 14 * s + 4) (base := Db + s) (by decide) (by decide) (by decide)
      (fun _ h => h.one_eq) (Nat.le_add_right Db s) (t.map (litAddrs C φ)) (fun m => litOk m Tb x b)
      (fun z => HoldsList Db t z.mem)
      (fun e z hzf hkt he' hle => by
        obtain ⟨z', hz', hm, hs⟩ := goodTest_spec e
          (by rw [List.mem_sections_length he', List.length_map, htlen]) z hzf hle
          (fun p hp => by
            obtain ⟨a, ha, hpa⟩ := mem_litAddrs_of_mem_sections he' hp
            exact mem_litAddr_lt hzf.clauses (htA a ha) hpa)
        exact ⟨z', hz', hzf.congr (fun i hi => ExecWithin.regs_eq hz' (by fin_cases hi <;> decide))
          (fun a _ => by rw [hm]), hm ▸ hkt, fun _ _ => hm ▸ rfl, hm ▸ hle, hs⟩)
      (fun e z hzf hkt he' hle => by
        obtain ⟨z', hz', hzf', hm', hs', hn'⟩ := incE_spec t e z hzf ht hkt hle he'
        exact ⟨z', hz', hzf', by ram_keep hkt using hm', hm', hs', hn'⟩)
      (fun hzf he' hm => litOk_congr ht hzf.clauses hzf.clauses_le hzf.stored_le hm he')
      xs (t.map (· + 1)) _ (by struct_frame hz₁f)
      (by rw [Data.set_mem, Data.havoc_mem]; ram_keep hl using hz₁m)
      (by wram_simp [hz₁e]) (by wram_simp)
      (hxs ▸ nextSection_sections fun l hl' => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hl'
        exact List.nodup_range')
      (hxs ▸ fun _ h => h)) with z ⟨hzf, hzm, hzs⟩
    have hlen' : xs.length + 1 ≤ (encodeClauses φ).length ^ s := by
      simpa [htlen, hxs] using length_sections_le (m := (encodeClauses φ).length)
        (L := t.map (litAddrs C φ)) fun l hl' => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl'
          exact length_litAddrs_le (htA a ha)
    have := Nat.mul_le_mul hlen' (show goodTime s + (14 * s + 4) + 4 ≤ innerIter s by
      simp only [innerIter]; omega)
    refine ⟨by simp only [innerTime]; omega, hzf, fun a ha => (hzm a ha).trans (by
      simpa only [Data.set_mem, Data.havoc_mem] using hz₁m a ha), ?_⟩
    simp only [hzs, ↓reduceIte, ← hxs, Data.set_mem, Data.havoc_mem]
    exact congrArg Bool.toNat (any_congr_of_mem fun e he =>
      litOk_congr ht hf.clauses hf.clauses_le hf.stored_le
        (fun a ha => hz₁m a (Or.inl (by omega))) he)

end Inner

/-! ### The search over choices of clauses -/

/-- One step of the clause search: search the choices of literals, and stop if none is
compatible; otherwise step the odometer. -/
def outerBody : Code .standard 32 := ram[
  ⟪innerSearch⟫; if sat = zero then [ contO ← zero ] else [ ⟪incD⟫ ] ]

/-- The clause search from the current choice on. -/
def outerLoop : Code .standard 32 := .loop (.lt zero contO) outerBody

/-- **The clause search**: `sat = 0` exactly when some choice of `s` clause addresses has no
compatible choice of literals. -/
def outerSearch : Code .standard 32 := ram[ ⟪initD⟫; contO ← one; ⟪outerLoop⟫ ]

/-- The time of one step of the clause search. -/
def outerIter (s E : ℕ) : ℕ := innerTime s E + 12 * s + 8

/-- The time of the clause search, with at most `E ^ s` choices of clauses. -/
def outerTime (s E : ℕ) : ℕ := 5 * s + 6 + E ^ s * outerIter s E

section Outer

variable {w : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {x : Fin n} {b : Bool}
  {C Tb s Db : ℕ}

/-- The test of the clause search: the clauses at the addresses `t` have a compatible choice of
literals, on the memory `m`. -/
def clauseOk (m : ℕ → ℕ) (C Tb : ℕ) (φ : CNF (Fin n)) (x : Fin n) (b : Bool) (t : List ℕ) :
    Bool :=
  (t.map (litAddrs C φ)).sections.any (litOk m Tb x b)

/-- **The clause search**, on a nonempty formula: `sat = 1` exactly when every choice of `s`
clause addresses has a compatible choice of literals, within `outerTime s E` instructions. The
memory outside `D` and `E` is unchanged. -/
theorem outerSearch_spec (hφ : φ ≠ []) (y : Data 32) (hf : ImpFrame w φ τ x b C Tb s Db y) :
    ∃ z, ExecWithin w outerSearch y z (outerTime s (encodeClauses φ).length) ∧
      ImpFrame w φ τ x b C Tb s Db z ∧
      (∀ a, a < Db ∨ Db + 2 * s ≤ a → z.mem a = y.mem a) ∧
      z.regs sat = ((List.replicate s (clauseAddrs C φ)).sections.all
        (clauseOk y.mem C Tb φ x b)).toNat := by
  obtain ⟨xs, hxs⟩ := sections_eq_cons_headD 0 (L := List.replicate s (clauseAddrs C φ))
    fun l hl => List.eq_of_mem_replicate hl ▸
      (by rcases φ with _ | ⟨c, φ⟩ <;> simp_all [clauseAddrs])
  rw [List.map_replicate, headD_clauseAddrs hφ] at hxs
  unfold outerSearch
  refine WP.exists_execWithin ?_
  wram_call (initD_spec y hf) framed with v₁ m₁ ⟨hz₁f, hz₁l, hz₁m⟩
  wram_exec * [hf.one_eq]
  wram_call (searchLoop_spec (stopVal := false) (stopReg := zero) (contR := contO)
    (testCode := innerSearch) (incCode := incD) (tTest := innerTime s (encodeClauses φ).length)
    (tInc := 12 * s + 4) (base := Db) (by decide) (by decide) (by decide) (fun _ h => h.zero_eq)
    le_rfl (List.replicate s (clauseAddrs C φ)) (fun m => clauseOk m C Tb φ x b) (fun _ => True)
    (fun t z hzf _ ht hl => by
      obtain ⟨z', hz', hzf', hm', hs'⟩ := innerSearch_spec t ht z hzf hl
      have htlen := (Cslib.ForMathlib.List.mem_sections_replicate.mp ht).1
      exact ⟨z', hz', hzf', trivial, fun a ha => hm' a (ha.imp (by omega) id),
        by ram_keep hl using hm', hs'⟩)
    (fun t z hzf _ ht hl => by
      obtain ⟨z', hz', hzf', hm', hs', hn'⟩ := incD_spec t z hzf ht hl
      exact ⟨z', hz', hzf', trivial, fun a ha => hm' a (ha.imp id (by omega)), hs', hn'⟩)
    (fun hzf ht hm => any_congr_of_mem fun e he =>
      litOk_congr ht hzf.clauses hzf.clauses_le hzf.stored_le hm he)
    xs (List.replicate s C) _ (by struct_frame hz₁f) trivial (by wram_simp [hz₁l]) (by wram_simp)
    (hxs ▸ nextSection_sections fun l hl => List.eq_of_mem_replicate hl ▸ clauseAddrs_nodup C φ)
    (hxs ▸ fun _ h => h)) with z ⟨hzf, hzm, hzs⟩
  have hcount : xs.length + 1 ≤ (encodeClauses φ).length ^ s := by
    simpa [hxs] using length_sections_le (m := (encodeClauses φ).length)
      (L := List.replicate s (clauseAddrs C φ))
      (fun l hl => List.eq_of_mem_replicate hl ▸ length_clauseAddrs_le C φ)
  have := Nat.mul_le_mul hcount (show innerTime s (encodeClauses φ).length + (12 * s + 4) + 4 ≤
    outerIter s (encodeClauses φ).length by simp only [outerIter]; omega)
  refine ⟨by simp only [outerTime]; omega, hzf,
    fun a ha => (hzm a ha).trans (by
      simpa only [Data.set_mem, Data.havoc_mem] using hz₁m a (ha.imp id (by omega))), ?_⟩
  simp only [hzs, Bool.false_eq_true, ↓reduceIte, ← hxs, Data.set_mem, Data.havoc_mem]
  exact congrArg Bool.toNat (all_congr_of_mem fun t ht => any_congr_of_mem fun e he =>
    litOk_congr ht hf.clauses hf.clauses_le hf.stored_le (fun a ha => hz₁m a (Or.inl ha)) he)

end Outer

/-! ### Deciding w-implication -/

/-- Load the word of `x` in the partial assignment. -/
def impLoad : Code .standard 32 := ram[ adr ← tBase + xReg; lenR ← *adr ]

/-- **The w-implication search** for `x = b`: `sat = 0` exactly when the partial assignment sets
`x` to `b`, or some choice of `s` clauses has no compatible choice of literals with `x` set to
`!b`. -/
def impScan : Code .standard 32 := ram[
  ⟪impLoad⟫;
  if lenR = bReg then [ sat ← zero ]
  else [ if cBeg < cEnd then [ ⟪outerSearch⟫ ] else [ sat ← one ] ] ]

/-- The time of the w-implication search. -/
def impScanTime (s E : ℕ) : ℕ := outerTime s E + 6

section Scan

variable {w : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {x : Fin n} {b : Bool}
  {C Tb s Db : ℕ}

/-- **The w-implication search decides w-implication**: `sat = 0` exactly when `x = b` is
`s`-implied under `τ` (through `Cslib.Complexity.PPSZ.impliedTest`), within `impScanTime s E`
instructions. The memory outside `D` and `E` is unchanged. -/
theorem impScan_spec (y : Data 32) (hf : ImpFrame w φ τ x b C Tb s Db y) :
    ∃ z, ExecWithin w impScan y z (impScanTime s (encodeClauses φ).length) ∧
      ImpFrame w φ τ x b C Tb s Db z ∧
      (∀ a, a < Db ∨ Db + 2 * s ≤ a → z.mem a = y.mem a) ∧
      z.regs sat = (!impliedTest φ s τ x b).toNat := by
  have hTx : y.mem (Tb + x) = optCode (τ x) := hf.stored x
  have hst_le := hf.stored_le
  rw [← addrTest_eq (s := s) (x := x) (b := b) hf.clauses hf.stored]
  wram_exec * -split [impScan, impLoad, hf.fits_le, hf.tBase_eq, hf.x_eq]
  by_cases hτx : optCode (τ x) = b.toNat
  · wram_exec * [hf.b_eq, hf.zero_eq, hτx]
    exact ⟨by simp only [impScanTime, outerTime]; omega, by struct_frame hf,
      fun _ _ => rfl, by wram_simp; simp [addrTest, hTx, hτx]⟩
  · have hfirst : (y.mem (Tb + x) == b.toNat) = false := by simp [hTx, hτx]
    rcases φ with _ | ⟨c₀, φ'⟩
    · have hc0 : (encodeClauses ([] : CNF (Fin n))).length = 0 := rfl
      wram_exec * [hf.b_eq, hf.cBeg_eq, hf.cEnd_eq, hc0, hf.one_eq, hτx]
      refine ⟨by simp only [impScanTime, outerTime]; omega, by struct_frame hf,
        fun _ _ => rfl, ?_⟩
      wram_simp [addrTest, hfirst]
      rcases s with _ | s
      · simp [compatCodes]
      · simp [clauseAddrs,
          sections_eq_nil_of_nil_mem (List.mem_replicate.mpr ⟨Nat.succ_ne_zero s, rfl⟩)]
    · have hlt : C < C + (encodeClauses (c₀ :: φ')).length := by
        simp only [encodeClauses_cons, List.length_append, length_encodeClause]; omega
      wram_exec * [hf.b_eq, hf.cBeg_eq, hf.cEnd_eq, hτx, hlt]
      wram_call (outerSearch_spec (List.cons_ne_nil c₀ φ') _ (by struct_frame hf))
        with z ⟨hzf, hzm, hzs⟩
      refine ⟨by simp only [impScanTime, outerTime]; omega, hzf, hzm, ?_⟩
      wram_simp [hzs, addrTest, hfirst, Bool.false_or]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false, clauseOk, List.any_eq_true]
      refine forall₂_congr fun D hD => ?_
      rw [List.map_congr_left (f := fun p => List.range' (p + 1) (y.mem p))
        (g := litAddrs C (c₀ :: φ')) fun p hp => by
          rw [litAddrs, mem_clauseAddr hf.clauses
            ((Cslib.ForMathlib.List.mem_sections_replicate.mp hD).2 p hp)]]
      simp [litOk]

end Scan

/-! ### The implied value -/

/-- Set `D` and `E` back to zero. -/
def zeroBody : Code .standard 32 := ram[ adr ← dBase + jR; *adr ← zero; jR ← jR + one ]

/-- Set the words `jR, …, 2 s - 1` after `dBase` to zero. -/
def zeroLoop : Code .standard 32 := .loop (.lt jR stop) zeroBody

/-- **Clear the scratch memory** of `D` and `E`. -/
def zeroScratch : Code .standard 32 := ram[ jR ← zero; stop ← sReg + sReg; ⟪zeroLoop⟫ ]

/-- Read the bound `s` from the word at `tBase + 2 n`, set the addresses of `D` and `E` just after
it, and start with the polarity `true`. -/
def impSetup : Code .standard 32 := ram[
  dBase ← tBase + nReg; dBase ← dBase + nReg; sReg ← *dBase; dBase ← dBase + one;
  eBase ← dBase + sReg; bReg ← one ]

/-- **The value w-implied on `xReg`**, stored in `res` as `optCode (implied φ s τ x)`. The bound
`s` is read from the word at `tBase + 2 n`, and the arrays `D` and `E` take the `2 s` words after
it, which are cleared at the end. -/
def impliedCode : Code .standard 32 := ram[
  ⟪impSetup⟫; ⟪impScan⟫;
  if sat = zero then [ res ← one ]
  else [ bReg ← zero; ⟪impScan⟫; if sat = zero then [ res ← zero ] else [ res ← two ] ];
  ⟪zeroScratch⟫ ]

/-- **The instruction bound of `impliedCode`** for the bound `s` and a clause encoding of length
`E`: two searches over at most `E ^ s` choices of clauses, each with at most `E ^ s` choices of
literals. -/
def impliedTime (s E : ℕ) : ℕ := 2 * impScanTime s E + 10 * s + 16

/-- **The instruction bound in closed form**: `impliedTime s E ≤ 140 (s + 1)² (E + 1)^(2 s)`. -/
theorem impliedTime_le (s E : ℕ) :
    impliedTime s E ≤ 140 * (s + 1) ^ 2 * (E + 1) ^ (2 * s) := by
  have hP : E ^ s ≤ (E + 1) ^ s := Nat.pow_le_pow_left (Nat.le_succ E) s
  have hF : 1 ≤ (E + 1) ^ s := Nat.one_le_pow _ _ (Nat.succ_pos E)
  rw [show 2 * s = s * 2 by ring, pow_mul]
  simp only [impliedTime, impScanTime, outerTime, outerIter, innerTime, innerIter, goodTime]
  generalize E ^ s = P at *
  generalize (E + 1) ^ s = F at *
  have hP2 : P * P ≤ F * F := Nat.mul_le_mul hP hP
  have hPF : P ≤ F * F := hP.trans (Nat.le_mul_self F)
  have h1F : 1 ≤ F * F := Nat.mul_le_mul hF hF
  have hA : P * (48 * s + 32) ≤ F * F * (48 * s + 32) := Nat.mul_le_mul_right _ hPF
  have hB : P * P * (18 * s ^ 2 + 72 * s + 26) ≤ F * F * (18 * s ^ 2 + 72 * s + 26) :=
    Nat.mul_le_mul_right _ hP2
  have hC : 20 * s + 40 ≤ F * F * (20 * s + 40) := Nat.le_mul_of_pos_left _ h1F
  have hD : F * F * (18 * s ^ 2 + 140 * s + 98) ≤ F * F * (140 * s ^ 2 + 280 * s + 140) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith only [hA, hB, hC, hD]

section ImpliedCode

variable {w : ℕ} {φ : CNF (Fin n)} {τ : Fin n → Option Bool} {x : Fin n} {b : Bool}
  {C Tb s Db : ℕ}

/-- The frame with another polarity. -/
theorem ImpFrame.setB {y : Data 32} (h : ImpFrame w φ τ x b C Tb s Db y) (b' : Bool) :
    ImpFrame w φ τ x b' C Tb s Db (y.set bReg b'.toNat) := by
  struct_frame h

/-- **Clear the scratch memory**: the `2 s` words of `D` and `E` become zero, and the other memory
is unchanged, within `10 s + 4` instructions. -/
private theorem zeroScratch_spec (y : Data 32) (hf : ImpFrame w φ τ x b C Tb s Db y) :
    ∃ z, ExecWithin w zeroScratch y z (10 * s + 4) ∧ ImpFrame w φ τ x b C Tb s Db z ∧
      (∀ i < 2 * s, z.mem (Db + i) = 0) ∧ ∀ a, a < Db ∨ Db + 2 * s ≤ a → z.mem a = y.mem a := by
  wram_exec * [zeroScratch, zeroLoop, zeroBody, hf.fits_le, hf.zero_eq, hf.s_eq]
  wram_call (fillDLoop_spec (s := s) (lim := 2 * s) (val := 0) ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ le_rfl (fits_zero w) (2 * s) _ (by struct_frame hf) ..) framed
    [hf.zero_eq] with v m ⟨hzf, hzl, hzm⟩
  refine ⟨by omega, hzf, fun i hi => ?_, hzm⟩
  exact (hzl.get i (by simp; omega)).trans (List.getElem_replicate ..)

/-- **The value w-implied on `x`.** From the clauses of `φ` stored in `[cBeg, cEnd)` below the
partial assignment `τ` stored at `tBase = Tb`, the bound `s` stored at `Tb + 2 n` and `2 s` zero
words after it, `impliedCode` stores `optCode (implied φ s τ x)` in `res` within
`impliedTime s E` instructions, where `E` is the length of the encoding of the clauses, and leaves
memory unchanged. -/
theorem impliedCode_spec (φ : CNF (Fin n)) (τ : Fin n → Option Bool) (x : Fin n) (s : ℕ)
    {C Tb : ℕ} (y : Data 32) (hz : y.regs zero = 0) (ho : y.regs one = 1)
    (htwo : y.regs two = 2) (hx : y.regs xReg = x) (hC : y.regs cBeg = C)
    (hCe : y.regs cEnd = C + (encodeClauses φ).length) (hTb : y.regs tBase = Tb)
    (hn : y.regs nReg = n) (hcl : HoldsList C (encodeClauses φ) y.mem)
    (hτ : PartialAt y.mem Tb τ) (hle : C + (encodeClauses φ).length ≤ Tb)
    (hs : y.mem (Tb + 2 * n) = s) (hzero : ∀ i < 2 * s, y.mem (Tb + 2 * n + 1 + i) = 0)
    (hw : Fits w (Tb + 2 * n + 2 * s + 2)) :
    ∃ z, ExecWithin w impliedCode y z (impliedTime s (encodeClauses φ).length) ∧
      z.mem = y.mem ∧ z.regs res = optCode (implied φ s τ x) := by
  set Db := Tb + 2 * n + 1 with hDb
  have hs' : y.mem (Tb + n + n) = s := by rw [← hs]; congr 1; omega
  have finish {b₀ : Bool} {u : Data 32} {Q : Data 32 → ℕ → Prop}
      (huf : ImpFrame w φ τ x b₀ C Tb s Db u)
      (hum : ∀ a, a < Db ∨ Db + 2 * s ≤ a → u.mem a = y.mem a)
      (hQ : ∀ v, Q (u.havoc zeroScratch v y.mem) (10 * s + 4)) : WP w zeroScratch u Q := by
    wram_call (zeroScratch_spec u huf) framed with v m ⟨-, hm0, hm⟩
    obtain rfl : m = y.mem := funext fun a => by
      by_cases ha : a < Db ∨ Db + 2 * s ≤ a
      · mem_frame
      · rw [show a = Db + (a - Db) by omega, hm0 _ (by omega), hzero _ (by omega)]
    exact hQ v
  rw [implied_eq_test]
  wram_exec * [impliedCode, impSetup, hs']
  wram_call (impScan_spec (φ := φ) (τ := τ) (x := x) (b := true) (C := C) (Tb := Tb) (s := s)
    (Db := Db) _ ..) framed with v₁ m₁ ⟨hz₁f, hz₁m, hz₁s⟩
  · rcases ht : impliedTest φ s τ x true
    · wram_exec * [hz₁s, ht]
      wram_call (impScan_spec _ (hz₁f.setB false)) framed with v₂ m₂ ⟨hz₂f, hz₂m, hz₂s⟩
      rcases hf' : impliedTest φ s τ x false <;>
      · wram_exec * [hz₂s, hf']
        exact finish (by struct_frame hz₂f) (fun a ha => by mem_frame) fun v =>
          ⟨by simp only [impliedTime]; omega, by wram_simp, by wram_simp [optCode]; rfl⟩
    · wram_exec * [hz₁s, ht]
      exact finish (by struct_frame hz₁f) (fun a ha => by mem_frame) fun v =>
        ⟨by simp only [impliedTime]; omega, by wram_simp, by wram_simp [optCode]; rfl⟩
  · -- the frame after the setup
    exact ⟨by regs_frame, by regs_frame, by regs_frame, by wram_simp; rfl, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame, by wram_simp [hDb]; omega,
      by wram_simp [hDb]; omega, hcl, hτ, by omega, by omega, by omega, by fits⟩

end ImpliedCode

end Cslib.Algorithms.WordRAM.PPSZ
