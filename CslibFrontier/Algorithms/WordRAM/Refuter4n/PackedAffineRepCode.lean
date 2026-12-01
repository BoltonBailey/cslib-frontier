/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedSearchCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedAffineRep
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# Word-RAM code for the children search and the affine representation of the `4n - 9d` refuter

Standard-basis Word-RAM routines for the children search `pGetChildren`, the evaluation oracle
`pEvaluateAux` and the affine representation `pFindAffineRep` of the packed step `pApplyStep` on the
memory image `Stored` of a packed state, each with an execution theorem in the library's
Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every instruction is charged). This file continues
`PackedSearchCode` (issue `#4322`, Milestone 4); it claims no running time for a step or for the
refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.childCode`, `childTest`: a child of a name as a number below
  `N + E`, and the test of such a number.
* `Cslib.Algorithms.WordRAM.Refuter4n.childOfCode`: the child of a code.
* `Cslib.Algorithms.WordRAM.Refuter4n.evalAuxTime`: the instruction bound of the evaluation oracle
  of the affine representation.
* `Cslib.Algorithms.WordRAM.Refuter4n.evalAuxCode`: the evaluation oracle `pEvaluateAux` for a unit
  assignment on the image (scratch copy of its rows, then `XORSATDense.elimCode`), a fixed
  `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.childrenCode`: the first two children of a name
  (`pGetChildren`) on the image, a fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.findAffineRepCode`, `findAffineRepTime`: the affine
  representation `pFindAffineRep` on the image (`N + 1` calls of `evalAuxCode`), a fixed
  `Code .standard 32`, and its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_childrenCode`: `childrenCode` leaves the codes of the
  first and the second child (or `N + E`) within `61 (N + E) + 21` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_evalAuxCode`: `evalAuxCode` leaves
  `pEvaluateAux N E a P (· == y)` within `evalAuxTime N E` instructions, writing only its scratch
  window.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_findAffineRepCode`: `findAffineRepCode` leaves the
  constant and the mask of `pFindAffineRep N E a P` within `findAffineRepTime N E` instructions,
  writing only the scratch window of the oracle.

Supporting lemmas, not results: `map_childCode_pGetChildren` (the coded children are the hits of
`childTest` below `N + E`), `childCode_lt` and `childOfCode_childCode` (child codes are below
`N + E` and decode back to the child; the later step programs use them) and `pEvaluateAux_eq_N`
(the constant assignment as the unit assignment of `N`), and `childrenCode_frame` (the frame of
`exec_childrenCode` against a list of changed registers that contains the ones the search
changes). The
scratch window of the oracle starts at `top`, the first address past the image (`Layout.top`), so
`Stored.of_eq_below` of `PackedCode` keeps the image while it is written.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Algorithms.WordRAM.XORSATDense

/-! ### The children search

The children of `p` (`pGetChildren`) are coded as numbers below `N + E`: the gate `J` as `J` and
the equation `e` as `N + e` (`childCode`). In this coding they are the hits of one scan over
`K < N + E` with the test `childTest` (`map_childCode_pGetChildren`), so the first child is the
first hit, and the second child is the first hit other than the first child. -/

/-- The code of a child: the gate `J` is `J`, the equation `e` is `N + e`. -/
@[expose] def childCode (N : ℕ) : ℕ ⊕ ℕ → ℕ
  | .inl J => J
  | .inr e => N + e

/-- Whether the code `K` is a child of `p`: a gate reading `p` (`rowReads`), or an alive equation
with the term `p`, the two tests of `pGetChildren`. -/
@[expose] def childTest (N p : ℕ) (P : PackedState) (K : ℕ) : Bool :=
  if K < N then P.gates.testBit K && rowReads (P.gateRows.getD K ⟨0, 0, 0⟩) p
  else (P.eqnRows.getD (K - N) 0).testBit (N + 1) && (P.eqnRows.getD (K - N) 0).testBit p

/-- **The children as one scan**: their codes are the hits of `childTest` below `N + E`, in
order. -/
theorem map_childCode_pGetChildren (N E p : ℕ) (P : PackedState) :
    (pGetChildren N E p P).map (childCode N) = (List.range (N + E)).filter (childTest N p P) := by
  have hg : ∀ l : List ℕ, (∀ K ∈ l, K < N) →
      (l.filterMap (fun J => if P.gates.testBit J && rowReads (P.gateRows.getD J ⟨0, 0, 0⟩) p
        then some (Sum.inl J) else none)).map (childCode N) = l.filter (childTest N p P) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha : a < N := hl a List.mem_cons_self
      have ht : childTest N p P a =
          (P.gates.testBit a && rowReads (P.gateRows.getD a ⟨0, 0, 0⟩) p) := by
        simp only [childTest, ha, ↓reduceIte]
      have ih' := ih fun K hK => hl K (List.mem_cons_of_mem a hK)
      rw [List.filterMap_cons, List.filter_cons, ht]
      by_cases hc : (P.gates.testBit a && rowReads (P.gateRows.getD a ⟨0, 0, 0⟩) p) = true
      · simp only [hc, ↓reduceIte, List.map_cons, childCode, ih']
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, ih']
  have he : ∀ l : List ℕ,
      (l.filterMap (fun e => if (P.eqnRows.getD e 0).testBit (N + 1) &&
        (P.eqnRows.getD e 0).testBit p then some (Sum.inr e) else none)).map (childCode N) =
        (l.map (N + ·)).filter (childTest N p P) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ht : childTest N p P (N + a) = ((P.eqnRows.getD a 0).testBit (N + 1) &&
          (P.eqnRows.getD a 0).testBit p) := by
        simp only [childTest, show ¬ N + a < N by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [List.filterMap_cons, List.map_cons, List.filter_cons, ht]
      by_cases hc : ((P.eqnRows.getD a 0).testBit (N + 1) &&
          (P.eqnRows.getD a 0).testBit p) = true
      · simp only [hc, ↓reduceIte, List.map_cons, childCode, ih]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, ih]
  unfold pGetChildren
  rw [List.map_append, List.range_add (n := N) (m := E), List.filter_append,
    hg _ fun K hK => List.mem_range.1 hK, he]

/-- The code of a child is below `N + E`. -/
theorem childCode_lt {N E p : ℕ} {P : PackedState} {c : ℕ ⊕ ℕ} (hc : c ∈ pGetChildren N E p P) :
    childCode N c < N + E := by
  have h : childCode N c ∈ (pGetChildren N E p P).map (childCode N) := List.mem_map_of_mem hc
  rw [map_childCode_pGetChildren] at h
  exact List.mem_range.1 (List.mem_of_mem_filter h)

/-- Decoding a child code: below `N` a gate, otherwise the equation `K - N`. -/
@[expose] def childOfCode (N K : ℕ) : ℕ ⊕ ℕ := if K < N then .inl K else .inr (K - N)

/-- Decoding recovers every child of `p`. -/
theorem childOfCode_childCode {N E p : ℕ} {P : PackedState} {c : ℕ ⊕ ℕ}
    (hc : c ∈ pGetChildren N E p P) : childOfCode N (childCode N c) = c := by
  cases c with
  | inl J =>
    have hJ : J < N := by
      unfold pGetChildren at hc
      rcases List.mem_append.1 hc with h | h
      · obtain ⟨K, hK, hKJ⟩ := List.mem_filterMap.1 h
        split_ifs at hKJ
        cases hKJ
        exact List.mem_range.1 hK
      · obtain ⟨K, -, hKJ⟩ := List.mem_filterMap.1 h
        split_ifs at hKJ
        cases hKJ
    simp [childOfCode, childCode, hJ]
  | inr e => simp [childOfCode, childCode]

/-- On `List.range M`, the first hit other than the first hit is the second hit. -/
private theorem head?_filter_ne_head (t : ℕ → Bool) (M : ℕ) :
    ((List.range M).filter fun K => (K != ((List.range M).find? t).getD M) && t K).head? =
      ((List.range M).filter t).tail.head? := by
  have hnd : ((List.range M).filter t).Nodup := List.nodup_range.filter t
  rw [← List.filter_filter (p := fun K => K != ((List.range M).find? t).getD M) (q := t),
    ← List.head?_filter]
  revert hnd
  generalize (List.range M).filter t = L
  intro hnd
  cases L with
  | nil => rfl
  | cons a rest =>
    have ha : a ∉ rest := (List.nodup_cons.1 hnd).1
    have hr : rest.filter (fun K => K != a) = rest :=
      List.filter_eq_self.2 fun x hx => by
        simp only [bne_iff_ne, ne_eq]
        rintro rfl
        exact ha hx
    simp [hr]

/-- Scratch registers of the equation branch of the child test and of the setup of the children
search. -/
private abbrev cA : Fin 32 := 1
private abbrev cV : Fin 32 := 2
private abbrev cS : Fin 32 := 3

open Reg in
/-- The equation branch of `childTest` for the code `Reg.scanIdx`: the alive flag and the term
`Reg.argB` of the equation word at `Reg.argD + Reg.scanIdx`. -/
private def eqnChildTest : Code .standard 32 := ram[
  cV ← argD + scanIdx; cV ← *cV; cS ← argN + wS; cS ← cV >>> cS; cS ← cS &&& wS;
  cA ← cV >>> argB; cA ← cA &&& wS; result ← cS &&& cA ]

/-- `childTest` of the code `Reg.scanIdx` for the name `Reg.argB`: the live-gate reader test
`gateReadsCode` below `Reg.argN`, the equation test of the table at `Reg.argD + Reg.argN` above. -/
private def childTestCode : Code .standard 32 :=
  .branch (.lt Reg.scanIdx Reg.argN) gateReadsCode eqnChildTest

open Reg in
/-- `childTest` of `Reg.scanIdx`, and `Reg.scanIdx` not the code in `Reg.argC`. -/
private def childTest₂ : Code .standard 32 :=
  .seq childTestCode (ram[ if scanIdx = argC then [ result ← #0 ] else [ result ← result ] ])

open Reg in
/-- The children search on the image, for the name `Reg.argB`: the gate mask, the two table bases
and the bound `N + E`; the scan of `childTest`, its first hit into `Reg.argC`; the scan of the
hits other than it (`exec_childrenCode`). -/
def childrenCode : Code .standard 32 :=
  .seq (ram[ cA ← #2; cA ← base + cA; argA ← *cA; cA ← #5; passBase ← base + cA;
    cA ← argN + argN; argD ← passBase + cA; passLen ← argN + numE ])
    (.seq (scanCode childTestCode) (.seq (ram[ argC ← wT ]) (scanCode childTest₂)))

private theorem exec_childTestCode {w b N E n p : ℕ} {P : PackedState} (x z : Data 32)
    (hm : z.mem = x.mem) (hlt : z.regs Reg.scanIdx < N + E) (ho : z.regs Reg.wS = 1)
    (hA : z.regs Reg.argA = P.gates) (hG : z.regs Reg.passBase = b + 5)
    (hD : z.regs Reg.argD = b + 5 + 2 * N) (hN : z.regs Reg.argN = N) (hp : z.regs Reg.argB = p)
    (hpN : p < N) (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hgl : P.gateRows.length = N)
    (hel : P.eqnRows.length = E) (hgates : Fits w P.gates)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ z', ExecWithin w childTestCode z z' 21 ∧ z'.mem = z.mem ∧
      z'.regs Reg.result = (childTest N p P (z.regs Reg.scanIdx)).toNat ∧
      ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨
        i = Reg.wT ∨ 14 ≤ i.val) → z'.regs i = z.regs i := by
  obtain ⟨K, hK⟩ : ∃ K, z.regs Reg.scanIdx = K := ⟨_, rfl⟩
  rw [hK] at hlt ⊢
  have hNw : Fits w (N + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : Fits w 1 := hNw.of_le (by omega)
  have hb : ∀ c : Bool, Fits w c.toNat := fun c => h1.of_le (Bool.toNat_le c)
  by_cases hKN : K < N
  · have hc : (Cond.lt Reg.scanIdx Reg.argN).Holds z := by
      simp only [Cond.holds_lt, hK, hN]; exact hKN
    have hrow : GateRowAt (b + 5) K (P.gateRows.getD K ⟨0, 0, 0⟩) z.mem := by
      rw [hm]; exact hI.gateRow (by omega)
    obtain ⟨z', e, m, t, k⟩ := exec_gateReadsCode z hK ho hA hG hp hrow
      (haddr.of_le (by omega)) (hNw.of_le (by omega)) hgates
    refine ⟨z', (ExecWithin.branch_pos hc e).mono (by omega), m, ?_, k⟩
    rw [t]
    simp only [childTest, hKN, ↓reduceIte]
  · have hc : ¬ (Cond.lt Reg.scanIdx Reg.argN).Holds z := by
      simp only [Cond.holds_lt, hK, hN]; exact hKN
    have he : K - N < E := by omega
    have hv : z.mem (b + 5 + 2 * N + K) = P.eqnRows.getD (K - N) 0 := by
      rw [hm, show b + 5 + 2 * N + K = b + 5 + 3 * N + (K - N) by omega]
      exact hI.eqnRow (e := K - N) (by omega)
    have hfv := heq _ he
    have hf : Fits w (b + 5 + 2 * N + K) := haddr.of_le (by omega)
    have ht : childTest N p P K = ((P.eqnRows.getD (K - N) 0).testBit (N + 1) &&
        (P.eqnRows.getD (K - N) 0).testBit p) := by
      simp only [childTest, hKN, ↓reduceIte]
    obtain ⟨z', e, m, t, k⟩ : ∃ z', ExecWithin w eqnChildTest z z' 8 ∧ z'.mem = z.mem ∧
        z'.regs Reg.result = (childTest N p P K).toNat ∧
        ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨
          i = Reg.wT ∨ 14 ≤ i.val) → z'.regs i = z.regs i := by
      rw [ht]
      refine WP.exists_execWithin ?_
      unfold eqnChildTest
      wram_exec [hK, hD, hN, hp, ho, hv, hfv, hf, hNw, hb, Nat.shiftRight_and_one,
        Bool.toNat_and_toNat]
      refine ⟨rfl, by wram_simp, fun i hi => ?_⟩
      rcases hi with rfl | rfl | rfl | rfl | hi
      all_goals first | wram_simp |
        (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp)
    exact ⟨z', (ExecWithin.branch_neg hc e).mono (by omega), m, t, k⟩

/-- **The children search on the memory image.** With the base address `b`, the name bound `N`, the
number `E` of equation words and a name `p < N` in `Reg.base`, `Reg.argN`, `Reg.numE` and
`Reg.argB`, for the image of `P` at `b` with `N` gate rows, a word-sized gate mask and `E`
word-sized equation words, `childrenCode` leaves the code (`childCode`) of the first child of `p` in
`Reg.argC` and that of the second child in `Reg.wT`, each `N + E` if there is no such child,
within `61 (N + E) + 21` instructions, at every width `w ≥ N + 2` at which `b + 5 + 3 N + E + 1`
fits. It keeps the memory and every register from `14` on except `Reg.argA`, `Reg.argC`, `Reg.argD`,
`Reg.passBase` and `Reg.passLen`. -/
theorem exec_childrenCode {w b N E n p : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hp : x.regs Reg.argB = p) (hpN : p < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + 1)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hgl : P.gateRows.length = N) (hel : P.eqnRows.length = E) (hgates : Fits w P.gates)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ y, ExecWithin w childrenCode x y ((N + E) * 61 + 21) ∧ y.mem = x.mem ∧
      y.regs Reg.argC = (((pGetChildren N E p P).map (childCode N)).head?).getD (N + E) ∧
      y.regs Reg.wT =
        (((pGetChildren N E p P).map (childCode N)).tail.head?).getD (N + E) ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argC → i ≠ Reg.argD →
        i ≠ Reg.passBase → i ≠ Reg.passLen → y.regs i = x.regs i := by
  have hg : x.mem (b + 2) = P.gates := hI.gates
  obtain ⟨y₀, e₀, m₀, a₀, p₀, d₀, l₀, r₀⟩ : ∃ y, ExecWithin w (ram[ cA ← #2;
      cA ← Reg.base + cA; Reg.argA ← *cA; cA ← #5; Reg.passBase ← Reg.base + cA;
      cA ← Reg.argN + Reg.argN; Reg.argD ← Reg.passBase + cA; Reg.passLen ← Reg.argN + Reg.numE ] :
      Code .standard 32) x y 8 ∧ y.mem = x.mem ∧ y.regs Reg.argA = P.gates ∧
      y.regs Reg.passBase = b + 5 ∧ y.regs Reg.argD = b + 5 + 2 * N ∧
      y.regs Reg.passLen = N + E ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argD → i ≠ Reg.passBase →
        i ≠ Reg.passLen → y.regs i = x.regs i := by
    have f₁ : Fits w (b + 5 + (N + N)) := haddr.of_le (by omega)
    have f₂ : Fits w (N + N) := haddr.of_le (by omega)
    have f₃ : Fits w (b + 5) := haddr.of_le (by omega)
    have f₄ : Fits w (b + 2) := haddr.of_le (by omega)
    have f₅ : Fits w (N + E) := haddr.of_le (by omega)
    have f₆ : Fits w 5 := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hb, hN, hE, hg, hgates, f₁, f₂, f₃, f₄, f₅, f₆]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp,
      fun i hi h₁ h₂ h₃ h₄ => by
        fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
          exact absurd rfl h₂ | exact absurd rfl h₃ | exact absurd rfl h₄ | wram_simp⟩
  have hN₀ : y₀.regs Reg.argN = N :=
    (r₀ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN
  have hp₀ : y₀.regs Reg.argB = p :=
    (r₀ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp
  have hfit : Fits w (N + E + 1) := haddr.of_le (by omega)
  obtain ⟨y₁, e₁, m₁, r₁, F₁, -⟩ := exec_scanCode (T := 21) childTestCode (childTest N p P) y₀ l₀
    hfit fun z hm hr hlt ho =>
      exec_childTestCode (n := n) (p := p) x z (hm.trans m₀) hlt ho ((hr _ (by decide)).trans a₀)
        ((hr _ (by decide)).trans p₀) ((hr _ (by decide)).trans d₀)
        ((hr _ (by decide)).trans hN₀) ((hr _ (by decide)).trans hp₀) hpN hw haddr hI hgl hel
        hgates heq
  set F := ((List.range (N + E)).find? (childTest N p P)).getD (N + E) with hF
  obtain ⟨y₂, e₂, m₂, c₂, r₂⟩ : ∃ y, ExecWithin w (.op (.copy Reg.argC Reg.wT) :
      Code .standard 32) y₁ y 1 ∧ y.mem = y₁.mem ∧ y.regs Reg.argC = F ∧
      ∀ i : Fin 32, i ≠ Reg.argC → y.regs i = y₁.regs i :=
    ⟨y₁.set Reg.argC (y₁.regs Reg.wT), ⟨1, le_rfl, .op rfl⟩, rfl,
      by simp [Data.set, F₁], fun i hi => by simp [Data.set, Function.update_of_ne hi]⟩
  have hA₂ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → y₂.regs i = y₀.regs i :=
    fun i hi h => (r₂ i h).trans (r₁ i hi)
  have hNE : y₂.regs Reg.passLen = N + E := (hA₂ _ (by decide) (by decide)).trans l₀
  obtain ⟨y₃, e₃, m₃, r₃, F₃, -⟩ := exec_scanCode (T := 24) childTest₂
    (fun K => (K != F) && childTest N p P K) y₂ hNE hfit (fun z hm hr hlt ho => by
      have hm' : z.mem = y₀.mem := by rw [hm, m₂, m₁]
      have hr' : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → z.regs i = y₀.regs i :=
        fun i hi h => (hr i hi).trans (hA₂ i hi h)
      obtain ⟨z₁, t₁, tm₁, ts₁, tr₁⟩ := exec_childTestCode (n := n) (p := p) x z (hm'.trans m₀)
        hlt ho ((hr' _ (by decide) (by decide)).trans a₀)
        ((hr' _ (by decide) (by decide)).trans p₀) ((hr' _ (by decide) (by decide)).trans d₀)
        ((hr' _ (by decide) (by decide)).trans hN₀) ((hr' _ (by decide) (by decide)).trans hp₀)
        hpN hw haddr hI hgl hel hgates heq
      have hK₁ : z₁.regs Reg.scanIdx = z.regs Reg.scanIdx := tr₁ _ (.inl rfl)
      have hC₁ : z₁.regs Reg.argC = F :=
        (tr₁ _ (.inr (.inr (.inr (.inr (by decide)))))).trans ((hr _ (by decide)).trans c₂)
      obtain ⟨z₂, t₂, tm₂, ts₂, tr₂⟩ : ∃ z', ExecWithin w
          (ram[ if Reg.scanIdx = Reg.argC then [ Reg.result ← #0 ]
            else [ Reg.result ← Reg.result ] ] : Code .standard 32) z₁ z' 3 ∧
          z'.mem = z₁.mem ∧
          z'.regs Reg.result = ((z.regs Reg.scanIdx != F) &&
            childTest N p P (z.regs Reg.scanIdx)).toNat ∧
          ∀ i : Fin 32, i ≠ Reg.result → z'.regs i = z₁.regs i := by
        have h0 : Fits w 0 := hfit.of_le (by omega)
        refine WP.exists_execWithin ?_
        by_cases hKF : z.regs Reg.scanIdx = F
        · have hv : ((z.regs Reg.scanIdx != F) && childTest N p P (z.regs Reg.scanIdx)).toNat =
              0 := by simp [hKF]
          wram_exec [hK₁, hC₁, hKF, h0]
          exact ⟨rfl, by wram_simp; exact hv.symm,
            fun i hi => by fin_cases i <;> first | exact absurd rfl hi | wram_simp⟩
        · have hv : ((z.regs Reg.scanIdx != F) && childTest N p P (z.regs Reg.scanIdx)).toNat =
              (childTest N p P (z.regs Reg.scanIdx)).toNat := by
            rw [bne_iff_ne.mpr hKF, Bool.true_and]
          wram_exec [hK₁, hC₁, hKF, ts₁]
          exact ⟨rfl, by wram_simp; exact hv.symm,
            fun i hi => by fin_cases i <;> first | exact absurd rfl hi | wram_simp⟩
      refine ⟨z₂, (t₁.seq t₂).mono (by omega), by rw [tm₂, tm₁], ts₂, fun i hi => ?_⟩
      have hi' : i ≠ Reg.result := by
        rcases hi with rfl | rfl | rfl | rfl | hi
        all_goals first | decide | (intro h; subst h; exact absurd hi (by decide))
      rw [tr₂ i hi', tr₁ i hi])
  have hfirst : F = (((pGetChildren N E p P).map (childCode N)).head?).getD (N + E) := by
    rw [map_childCode_pGetChildren, List.head?_filter]
  refine ⟨y₃, (e₀.seq (e₁.seq (e₂.seq e₃))).mono (by omega), by rw [m₃, m₂, m₁, m₀], ?_, ?_,
    fun i hi h₁ h₂ h₃ h₄ h₅ => ?_⟩
  · rw [r₃ _ (by decide), c₂, hfirst]
  · rw [F₃, ← List.head?_filter, hF, head?_filter_ne_head, map_childCode_pGetChildren]
  · rw [r₃ i hi, r₂ i h₂, r₁ i hi, r₀ i hi h₁ h₃ h₄ h₅]

/-- The register frame of `exec_childrenCode` against a list `C` of changed registers that
contains the five registers the search may change: every register from `14` on outside `C` is
kept. -/
theorem childrenCode_frame {x y : Data 32} {C : List (Fin 32)}
    (hC : ∀ j ∈ [Reg.argA, Reg.argC, Reg.argD, Reg.passBase, Reg.passLen], j ∈ C)
    (h : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argC → i ≠ Reg.argD →
      i ≠ Reg.passBase → i ≠ Reg.passLen → y.regs i = x.regs i) :
    ∀ i : Fin 32, 14 ≤ i.val → i ∉ C → y.regs i = x.regs i := by
  intro i hi hL
  apply h i hi <;> rintro rfl <;> exact hL (hC _ (by decide))

/-! ### The evaluation oracle of the affine representation

`pEvaluateAux N E a P val` runs the packed elimination `XORSATDense.cols` on the rows `auxWords`.
For the unit assignments `val = (· == y)` (`y = N`: no parameter is set), these rows are one filter
over the codes `K < E + N` (`auxRow`: the alive equation words below their alive flag, then the rows
of the parameters) followed by the row of `a`. The code copies them into a scratch window at
`Z = top` (`Layout.top`, `b + 5 + 3 N + E + n + 2 N`), after the pair records when there are at most
`N` of them (as under `Rep`), and calls the elimination routine `XORSATDense.elimCode` on that
window. -/

/-- Row `K` of the oracle for the unit assignment of `y`: the alive equation word `K` below its
alive flag for `K < E`, and the row of the parameter `K - E` otherwise. -/
private def auxRow (N E y : ℕ) (P : PackedState) (K : ℕ) : Option ℕ :=
  if K < E then eqnAuxRow N P K else paramAuxRow N P (fun j => j == y) (K - E)

/-- **The rows of the oracle as one filter**, for the unit assignment of `y`. -/
private theorem auxWords_eq_filterMap (N E a y : ℕ) (P : PackedState) :
    auxWords N E a P (fun j => j == y) =
      (List.range (E + N)).filterMap (auxRow N E y P) ++ [unitWord N a false] := by
  unfold auxWords
  rw [List.range_add (n := E) (m := N), List.filterMap_append, List.filterMap_map]
  congr 2
  · exact List.filterMap_congr rfl fun K hK => by
      simp only [auxRow, List.mem_range.1 hK, ↓reduceIte]
  · congr 1
    funext p
    simp only [Function.comp_apply, auxRow, show ¬ E + p < E by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]

/-- The constant of the oracle does not see the unit assignment of `N`. -/
theorem pEvaluateAux_eq_N (N E a : ℕ) (P : PackedState) :
    pEvaluateAux N E a P (fun j => j == N) = pEvaluateAux N E a P (fun _ => false) := by
  have h : auxWords N E a P (fun j => j == N) = auxWords N E a P (fun _ => false) := by
    unfold auxWords
    have hc : (List.range N).filterMap (paramAuxRow N P (fun j => j == N)) =
        (List.range N).filterMap (paramAuxRow N P (fun _ => false)) :=
      List.filterMap_congr rfl fun p hp => by
        simp only [paramAuxRow,
          show (p == N) = false from beq_eq_false_iff_ne.2 (List.mem_range.1 hp).ne]
    rw [hc]
  rw [pEvaluateAux, pEvaluateAux, h]

/-- Loop index. -/
private abbrev eK : Fin 32 := 0
/-- Number of rows written. -/
private abbrev eW : Fin 32 := 1
/-- A word. -/
private abbrev eV : Fin 32 := 2
/-- A bit. -/
private abbrev eB : Fin 32 := 3
/-- An address. -/
private abbrev eA : Fin 32 := 4
/-- A parameter. -/
private abbrev eP : Fin 32 := 5
/-- Constant one. -/
private abbrev eOne : Fin 32 := 6
/-- The mask `2 ^ (N + 1) - 1`. -/
private abbrev eMask : Fin 32 := 7
/-- The word `2 ^ N`. -/
private abbrev eTwoN : Fin 32 := 8
/-- The alive bit `N + 1`. -/
private abbrev eN1 : Fin 32 := 9
/-- Base of the equation table. -/
private abbrev eQ : Fin 32 := 10
/-- Base of the scratch window. -/
private abbrev eZ : Fin 32 := 11
/-- Loop bound `E + N`; the answer of the elimination. -/
private abbrev eLim : Fin 32 := 12
/-- The parameter mask. -/
private abbrev ePar : Fin 32 := 13

open Reg in
/-- Row `eK` of the oracle (`auxRow`) for the unit assignment of `Reg.argC`, appended to the
window at `eZ` when present. -/
private def auxBody : Code .standard 32 := ram[
  if eK < numE then [
    eA ← eQ + eK; eV ← *eA; eB ← eV >>> eN1; eB ← eB &&& eOne;
    if eB = eOne then [ eV ← eV &&& eMask; eA ← eZ + eW; *eA ← eV; eW ← eW + eOne ]
    else [ eW ← eW ] ]
  else [
    eP ← eK - numE; eB ← ePar >>> eP; eB ← eB &&& eOne;
    if eB = eOne then [ eV ← eOne <<< eP;
      if eP = argC then [ eV ← eV ||| eTwoN ] else [ eV ← eV ];
      eA ← eZ + eW; *eA ← eV; eW ← eW + eOne ]
    else [ eW ← eW ] ];
  eK ← eK + eOne ]

open Reg in
/-- The constants, the table and window bases, the parameter mask and the bound. -/
private def auxStart : Code .standard 32 := ram[
  eQ ← argN + argN; eQ ← eQ + argN; eQ ← base + eQ; eA ← #5; eQ ← eQ + eA;
  eZ ← eQ + numE; eZ ← eZ + numIn; eZ ← eZ + argN; eZ ← eZ + argN;
  eOne ← #1; eN1 ← argN + eOne; eTwoN ← eOne <<< argN; eMask ← eOne <<< eN1;
  eMask ← eMask - eOne; ePar ← *base; eLim ← numE + argN; eK ← #0; eW ← #0 ]

open Reg in
/-- The row of `Reg.argQ`, then the arguments of the elimination: `N`, the number of rows, the
window. -/
private def auxLast : Code .standard 32 := ram[
  eV ← eOne <<< argQ; eA ← eZ + eW; *eA ← eV; eW ← eW + eOne; eK ← argN; eV ← eZ ]

open Reg in
/-- `pEvaluateAux` for the auxiliary variable `Reg.argQ` and the unit assignment of `Reg.argC`
(none when it is `N`), into `Reg.result` (`exec_evalAuxCode`). -/
def evalAuxCode : Code .standard 32 :=
  .seq auxStart (.seq (.loop (.lt eK eLim) auxBody) (.seq auxLast
    (.seq (elimCode.rename calleeBank) (ram[ eV ← #1; result ← eV - eLim ]))))

private theorem filterMap_range_succ (f : ℕ → Option ℕ) (j : ℕ) :
    (List.range (j + 1)).filterMap f = (List.range j).filterMap f ++ (f j).toList := by
  rw [List.range_succ (n := j), List.filterMap_append]
  cases h : f j <;> simp [h]

private theorem exec_auxBody {w N E y Q Z K k : ℕ} {P : PackedState} (z : Data 32)
    (hK : z.regs eK = K) (hk : z.regs eW = k) (hQ : z.regs eQ = Q) (hZ : z.regs eZ = Z)
    (hone : z.regs eOne = 1) (hmask : z.regs eMask = 2 ^ (N + 1) - 1)
    (htwo : z.regs eTwoN = 2 ^ N) (hN1 : z.regs eN1 = N + 1) (hpar : z.regs ePar = P.params)
    (hE : z.regs Reg.numE = E) (hy : z.regs Reg.argC = y) (hKN : K < E + N)
    (hv : K < E → z.mem (Q + K) = P.eqnRows.getD K 0)
    (hfv : K < E → Fits w (P.eqnRows.getD K 0)) (hfpar : Fits w P.params)
    (hw : N + 2 ≤ w) (hfQ : Fits w (Q + E)) (hfZ : Fits w (Z + k + 1)) (hfK : Fits w (K + 1)) :
    ∃ z', ExecWithin w auxBody z z' 16 ∧ z'.regs eK = K + 1 ∧
      z'.regs eW = k + (auxRow N E y P K).toList.length ∧
      (∀ i : Fin 32, (i ≠ eK ∧ i ≠ eW ∧ i ≠ eV ∧ i ≠ eB ∧ i ≠ eA ∧ i ≠ eP) →
        z'.regs i = z.regs i) ∧
      z'.mem = (match auxRow N E y P K with
        | some v => Function.update z.mem (Z + k) v
        | none => z.mem) := by
  have hNw : Fits w (2 ^ (N + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hNw' : Fits w (2 ^ N) := hNw.of_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : Fits w 1 := hNw'.of_le Nat.one_le_two_pow
  have hb : ∀ c : Bool, Fits w c.toNat := fun c => h1.of_le (Bool.toNat_le c)
  have hfk : Fits w (k + 1) := hfZ.of_le (by omega)
  have hfZk : Fits w (Z + k) := hfZ.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold auxBody
  by_cases hKE : K < E
  case' pos =>
    have hv' := hv hKE
    have hfv' := hfv hKE
    have hfa : Fits w (Q + K) := hfQ.of_le (by omega)
    have hbit : (P.eqnRows.getD K 0 >>> (N + 1)) &&& 1 =
        ((P.eqnRows.getD K 0).testBit (N + 1)).toNat := Nat.shiftRight_and_one _ _
    have hmod : P.eqnRows.getD K 0 &&& 2 ^ (N + 1) - 1 = P.eqnRows.getD K 0 % 2 ^ (N + 1) :=
      Nat.and_two_pow_sub_one_eq_mod _ _
    have hfm : Fits w (P.eqnRows.getD K 0 % 2 ^ (N + 1)) := hNw.of_le (Nat.mod_lt _ (by simp)).le
    cases ha : (P.eqnRows.getD K 0).testBit (N + 1)
    case' false =>
      have hr : auxRow N E y P K = none := by
        simp only [auxRow, eqnAuxRow, hKE, ha, ↓reduceIte, Bool.false_eq_true]
      wram_exec [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hv', hfv', hfa, hbit,
        ha, hb, hfK, Bool.toNat_false]
    case' true =>
      have hr : auxRow N E y P K = some (P.eqnRows.getD K 0 % 2 ^ (N + 1)) := by
        simp only [auxRow, eqnAuxRow, hKE, ha, ↓reduceIte]
      wram_exec [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hv', hfv', hfa, hbit,
        ha, hb, hfK, hmod, hfm, hfk, hfZk, Bool.toNat_true]
  case' neg =>
    have hpN : K - E < N := by omega
    have hfp : Fits w (K - E) := hfK.of_le (by omega)
    have hbit : (P.params >>> (K - E)) &&& 1 = (P.params.testBit (K - E)).toNat :=
      Nat.shiftRight_and_one _ _
    have hsh : 1 <<< (K - E) = 2 ^ (K - E) := Nat.one_shiftLeft _
    have hp2 : 2 ^ (K - E) < 2 ^ N := Nat.pow_lt_pow_right (by decide) hpN
    have hfp2 : Fits w (2 ^ (K - E)) := hNw'.of_le hp2.le
    have hor : 2 ^ (K - E) ||| 2 ^ N < 2 ^ (N + 1) :=
      Nat.or_lt_two_pow (hp2.trans (Nat.pow_lt_pow_right (by decide) (by omega)))
        (Nat.pow_lt_pow_right (by decide) (by omega))
    have hfor : Fits w (2 ^ (K - E) ||| 2 ^ N) := hNw.of_le hor.le
    cases ha : P.params.testBit (K - E)
    case' false =>
      have hr : auxRow N E y P K = none := by
        simp only [auxRow, paramAuxRow, hKE, ha, ↓reduceIte, Bool.false_eq_true]
      wram_exec [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hfp, hbit, ha, hb, hfK,
        hfpar, Bool.toNat_false]
    case' true =>
      by_cases hyp : K - E = y
      case' pos =>
        subst hyp
        have hr : auxRow N E (K - E) P K = some (2 ^ (K - E) ||| 2 ^ N) := by
          simp only [auxRow, paramAuxRow, hKE, ha, ↓reduceIte, unitWord,
            beq_self_eq_true]
        wram_exec [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hfp, hbit, ha, hb,
          hfK, hfpar, hsh, hfp2, hfor, hfk, hfZk, Bool.toNat_true]
      case' neg =>
        have hr : auxRow N E y P K = some (2 ^ (K - E)) := by
          simp only [auxRow, paramAuxRow, hKE, ha, ↓reduceIte, unitWord,
            beq_eq_false_iff_ne.2 hyp, Bool.false_eq_true, Nat.or_zero]
        wram_exec [hK, hk, hQ, hZ, hone, hmask, htwo, hN1, hpar, hE, hy, hKE, hfp, hbit, ha, hb,
          hfK, hfpar, hsh, hfp2, hfk, hfZk, hyp, Bool.toNat_true]
  -- the register frame, the same in all five branches
  all_goals
    refine ⟨by wram_simp, by wram_simp; simp [hr], fun i hi => ?_, by wram_simp; rw [hr]⟩
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hi
    fin_cases i <;> first | exact absurd rfl n₁ | exact absurd rfl n₂ | exact absurd rfl n₃ |
      exact absurd rfl n₄ | exact absurd rfl n₅ | exact absurd rfl n₆ | wram_simp

/-- The time bound of `evalAuxCode` in the library's Word-RAM cost model. -/
@[expose] def evalAuxTime (N E : ℕ) : ℕ := 18 * (E + N) + 30 * (E + N + 2) * (N + 1) + 34

/-- **The evaluation oracle on the memory image.** With the base address `b`, the name bound `N`,
the numbers `E` and `n` of equation words and parameter rows, a name `y` and an auxiliary name
`a < N` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn`, `Reg.argC` and `Reg.argQ`, for the image
of `P` at `b` with a word-sized parameter mask and `E` word-sized equation words, `evalAuxCode`
leaves `(pEvaluateAux N E a P (· == y)).toNat` in `Reg.result` within `evalAuxTime N E`
instructions, at every width `w ≥ N + 2` at which the end `Z + E + N + 1` of the scratch window at
`Z = top` (`Layout.top`, the first address past the image) fits. It keeps every register from `14`
on and every memory cell outside `[Z, Z + E + N + 1)`. -/
theorem exec_evalAuxCode {w b N E n y a : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hy : x.regs Reg.argC = y) (ha : x.regs Reg.argQ = a)
    (haN : a < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hel : P.eqnRows.length = E) (hpar : Fits w P.params)
    (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ z, ExecWithin w evalAuxCode x z (evalAuxTime N E) ∧
      z.regs Reg.result = (pEvaluateAux N E a P (fun j => j == y)).toNat ∧
      (∀ i : Fin 32, 14 ≤ i.val → z.regs i = x.regs i) ∧
      ∀ c, (c < Layout.top ⟨b, N, E, n⟩ ∨ Layout.top ⟨b, N, E, n⟩ + E + N + 1 ≤ c) →
        z.mem c = x.mem c := by
  have htop : Layout.top ⟨b, N, E, n⟩ = b + 5 + 3 * N + E + n + 2 * N := by
    dsimp only [Layout.top]; omega
  rw [htop] at haddr ⊢
  set Q := b + 5 + 3 * N with hQdef
  set Z := b + 5 + 3 * N + E + n + 2 * N with hZdef
  set L : ℕ → List ℕ := fun j => (List.range j).filterMap (auxRow N E y P) with hL
  have hNw : Fits w (2 ^ (N + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hNw' : Fits w (2 ^ N) := hNw.of_le (Nat.pow_le_pow_right (by decide) (by omega))
  have h1 : Fits w 1 := hNw'.of_le Nat.one_le_two_pow
  have hpm : x.mem b = P.params := hI.params
  -- start
  obtain ⟨y₀, e₀, m₀, q₀, z₀, o₀, n₀, t₀, k₀, p₀, l₀, i₀, w₀, r₀⟩ :
      ∃ y, ExecWithin w auxStart x y 18 ∧
      y.mem = x.mem ∧ y.regs eQ = Q ∧ y.regs eZ = Z ∧ y.regs eOne = 1 ∧ y.regs eN1 = N + 1 ∧
      y.regs eTwoN = 2 ^ N ∧ y.regs eMask = 2 ^ (N + 1) - 1 ∧ y.regs ePar = P.params ∧
      y.regs eLim = E + N ∧ y.regs eK = 0 ∧ y.regs eW = 0 ∧
      ∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i := by
    have f₁ : Fits w (b + (N + N + N) + 5 + E + n + N + N) := haddr.of_le (by omega)
    have f₂ : Fits w (b + (N + N + N) + 5 + E + n + N) := haddr.of_le (by omega)
    have f₃ : Fits w (b + (N + N + N) + 5 + E + n) := haddr.of_le (by omega)
    have f₄ : Fits w (b + (N + N + N) + 5 + E) := haddr.of_le (by omega)
    have f₅ : Fits w (b + (N + N + N) + 5) := haddr.of_le (by omega)
    have f₆ : Fits w (b + (N + N + N)) := haddr.of_le (by omega)
    have f₇ : Fits w (N + N + N) := haddr.of_le (by omega)
    have f₈ : Fits w (N + N) := haddr.of_le (by omega)
    have f₉ : Fits w (N + 1) := haddr.of_le (by omega)
    have f₁₀ : Fits w (E + N) := haddr.of_le (by omega)
    have f₁₁ : Fits w 5 := haddr.of_le (by omega)
    have f₁₂ : Fits w (2 ^ (N + 1) - 1) := hNw.of_le (Nat.sub_le _ _)
    have hs₁ : 1 <<< N = 2 ^ N := Nat.one_shiftLeft _
    have hs₂ : 1 <<< (N + 1) = 2 ^ (N + 1) := Nat.one_shiftLeft _
    have hle : 1 ≤ 2 ^ (N + 1) := Nat.one_le_two_pow
    refine WP.exists_execWithin ?_
    wram_exec [auxStart, hb, hN, hE, hn, hpm, hpar, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀, f₁₁,
      f₁₂, h1, hs₁, hs₂, hNw, hNw', hle]
    exact ⟨rfl, by wram_simp; omega, by wram_simp; omega, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  -- the copy loop
  have hLle : ∀ j, (L j).length ≤ j := fun j =>
    (List.length_filterMap_le _ _).trans (List.length_range).le
  let Inv (j : ℕ) (z : Data 32) : Prop :=
    z.regs eW = (L j).length ∧
      (∀ i : Fin 32, (i ≠ eK ∧ i ≠ eW ∧ i ≠ eV ∧ i ≠ eB ∧ i ≠ eA ∧ i ≠ eP) →
        z.regs i = y₀.regs i) ∧
      (∀ i < (L j).length, z.mem (Z + i) = (L j).getD i 0) ∧
      ∀ c, (c < Z ∨ Z + j ≤ c) → z.mem c = x.mem c
  have hbody (z : Data 32) (hz : Inv (z.regs eK) z) (hlt : z.regs eK < E + N) :
      ∃ z', ExecWithin w auxBody z z' 16 ∧ Inv (z.regs eK + 1) z' ∧
        z'.regs eK = z.regs eK + 1 := by
    obtain ⟨hk, hr, hrec, hfr⟩ := hz
    obtain ⟨K, hK⟩ : ∃ K, z.regs eK = K := ⟨_, rfl⟩
    rw [hK] at hk hrec hfr hlt ⊢
    have keep : ∀ i : Fin 32, (i ≠ eK ∧ i ≠ eW ∧ i ≠ eV ∧ i ≠ eB ∧ i ≠ eA ∧ i ≠ eP) →
        z.regs i = y₀.regs i := hr
    have hkK := hLle K
    obtain ⟨z', he, hK', hk', hr', hm'⟩ := exec_auxBody (N := N) (E := E) (y := y) (Q := Q)
      (Z := Z) (P := P) z hK hk ((keep _ (by decide)).trans q₀) ((keep _ (by decide)).trans z₀)
      ((keep _ (by decide)).trans o₀) ((keep _ (by decide)).trans k₀)
      ((keep _ (by decide)).trans t₀) ((keep _ (by decide)).trans n₀)
      ((keep _ (by decide)).trans p₀) ((keep _ (by decide)).trans ((r₀ _ (by decide)).trans hE))
      ((keep _ (by decide)).trans ((r₀ _ (by decide)).trans hy)) hlt
      (fun hKE => by rw [hfr _ (.inl (by omega))]; exact hI.eqnRow (e := K) (by omega))
      (fun hKE => heq K hKE) hpar hw (haddr.of_le (by omega)) (haddr.of_le (by omega))
      (haddr.of_le (by omega))
    have hLs : L (K + 1) = L K ++ (auxRow N E y P K).toList := filterMap_range_succ _ K
    refine ⟨z', he, ⟨?_, fun i hi => (hr' i hi).trans (hr i hi), fun i hi => ?_,
      fun c hc => ?_⟩, hK'⟩
    · rw [hk', hLs, List.length_append]
    · rw [hLs] at hi ⊢
      cases hrow : auxRow N E y P K with
      | none =>
        rw [hrow] at hm' hi
        dsimp only at hm'
        simp only [Option.toList_none, List.append_nil] at hi ⊢
        rw [hm']; exact hrec i hi
      | some v =>
        rw [hrow] at hm' hi
        dsimp only at hm'
        simp only [Option.toList_some, List.length_append, List.length_singleton] at hi ⊢
        rw [hm']
        rcases Nat.lt_or_ge i (L K).length with hik | hik
        · rw [Function.update_of_ne (by omega), List.getD_append _ _ _ _ hik]; exact hrec i hik
        · have hi' : i = (L K).length := by omega
          subst hi'
          rw [Function.update_self, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
            List.getD_cons_zero]
    · cases hrow : auxRow N E y P K with
      | none => rw [hrow] at hm'; dsimp only at hm'; rw [hm']; exact hfr c (by omega)
      | some v =>
        rw [hrow] at hm'
        dsimp only at hm'
        rw [hm', Function.update_of_ne (by omega)]; exact hfr c (by omega)
  obtain ⟨y₁, e₁, ⟨k₁, r₁, rec₁, fr₁⟩, K₁⟩ := ExecWithin.loop_count (body := auxBody) (index := eK)
    (limit := eLim) Inv (fun z hz => (hz.2.1 _ (by decide)).trans l₀) hbody (by rw [i₀]; omega)
    ⟨by rw [w₀, i₀]; rfl, fun _ _ => rfl, fun i hi => by rw [i₀] at hi; simp [hL] at hi,
      fun c _ => by rw [m₀]⟩
  -- the row of `a` and the arguments of the elimination
  set W := L (E + N) ++ [unitWord N a false] with hW
  have hWlen : W.length = (L (E + N)).length + 1 := by simp [hW]
  have hkle := hLle (E + N)
  have keep₁ : ∀ i : Fin 32, (i ≠ eK ∧ i ≠ eW ∧ i ≠ eV ∧ i ≠ eB ∧ i ≠ eA ∧ i ≠ eP) →
      y₁.regs i = y₀.regs i := r₁
  obtain ⟨y₂, e₂, m₂, a₂, b₂, c₂, r₂⟩ : ∃ y, ExecWithin w auxLast y₁ y 6 ∧
      y.mem = Function.update y₁.mem (Z + (L (E + N)).length) (unitWord N a false) ∧
      y.regs eK = N ∧ y.regs eW = W.length ∧ y.regs eV = Z ∧
      ∀ i : Fin 32, 14 ≤ i.val → y.regs i = y₁.regs i := by
    have hO : y₁.regs eOne = 1 := (keep₁ _ (by decide)).trans o₀
    have hZ₁ : y₁.regs eZ = Z := (keep₁ _ (by decide)).trans z₀
    have hA : y₁.regs Reg.argQ = a := (keep₁ _ (by decide)).trans ((r₀ _ (by decide)).trans ha)
    have hN₁ : y₁.regs Reg.argN = N := (keep₁ _ (by decide)).trans ((r₀ _ (by decide)).trans hN)
    have hu : 1 <<< a = unitWord N a false := by simp [unitWord, Nat.one_shiftLeft]
    have hfu : Fits w (unitWord N a false) := hNw'.of_le (by
      simp only [unitWord, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
      exact (Nat.pow_lt_pow_right (by decide) haN).le)
    have hfa : Fits w (Z + (L (E + N)).length) := haddr.of_le (by omega)
    have hfa₁ : Fits w ((L (E + N)).length + 1) := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [auxLast, hO, hZ₁, hA, hN₁, k₁, hu, hfu, hfa, hfa₁]
    exact ⟨by wram_simp, by wram_simp, by wram_simp; exact hWlen.symm, by wram_simp,
      fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  have hrows₂ : ∀ j < W.length, y₂.mem (Z + j) = W.getD j 0 := fun j hj => by
    rw [m₂]
    rcases Nat.lt_or_ge j (L (E + N)).length with hj' | hj'
    · rw [Function.update_of_ne (by omega), rec₁ j hj', hW, List.getD_append _ _ _ _ hj']
    · have : j = (L (E + N)).length := by omega
      subst this
      rw [Function.update_self, hW, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
        List.getD_cons_zero]
  have hWlt : ∀ v ∈ W, v < 2 ^ (N + 1) := by
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨K, hK, hKv⟩ := List.mem_filterMap.1 hv
      have hK' := List.mem_range.1 hK
      unfold auxRow eqnAuxRow paramAuxRow at hKv
      split_ifs at hKv with h₁ h₂ h₃ <;> cases hKv
      · exact Nat.mod_lt _ (by simp)
      · rw [unitWord_eq (by omega : K - E < N)]; exact rowWord_toDenseRow_lt _ _ _
    · rw [List.mem_singleton.1 hv, unitWord_eq haN]
      exact rowWord_toDenseRow_lt _ _ _
  -- the elimination
  have hcb : ∀ j : Fin 14, calleeBank j = ⟨j.val, by omega⟩ := fun j => Fin.ext (calleeBank_val j)
  obtain ⟨u, hu, hu12, -, hum⟩ := exec_elimCode_words (n := N) (b := Z) W (y₂.comap calleeBank)
    (by rw [Data.comap_regs, hcb]; exact a₂) (by rw [Data.comap_regs, hcb]; exact b₂)
    (by rw [Data.comap_regs, hcb]; exact c₂)
    (fun j hj => by rw [Data.comap_mem]; exact hrows₂ j hj) hWlt (by omega)
    (haddr.of_le (by rw [hWlen]; omega))
  obtain ⟨y₃, e₃, ⟨h12, hm₃⟩, r₃⟩ := ExecWithin.rename_post calleeBank_injective
    (Q := fun z => z.regs 12 = ((cols W N).all fun v => !v.testBit N).toNat ∧
      ∀ c, (c < Z ∨ Z + W.length ≤ c) → z.mem c = y₂.mem c)
    ⟨u, hu, hu12, fun c hc => hum c hc⟩
  have hL₃ : y₃.regs eLim = ((cols W N).all fun v => !v.testBit N).toNat := by
    rw [Data.comap_regs, hcb] at h12; exact h12
  have hm₃' : ∀ c, (c < Z ∨ Z + W.length ≤ c) → y₃.mem c = y₂.mem c := hm₃
  have hWdef : auxWords N E a P (fun j => j == y) = W := by rw [auxWords_eq_filterMap]
  obtain ⟨y₄, e₄, m₄, s₄, r₄⟩ : ∃ d, ExecWithin w
      (ram[ eV ← #1; Reg.result ← eV - eLim ] : Code .standard 32) y₃ d 2 ∧ d.mem = y₃.mem ∧
      d.regs Reg.result = (pEvaluateAux N E a P (fun j => j == y)).toNat ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.result → d.regs i = y₃.regs i := by
    have hval : 1 - ((cols W N).all fun v => !v.testBit N).toNat =
        (pEvaluateAux N E a P (fun j => j == y)).toNat := by
      rw [pEvaluateAux, hWdef]
      cases ((cols W N).all fun v => !v.testBit N) <;> rfl
    have hle := Bool.toNat_le ((cols W N).all fun v => !v.testBit N)
    have hfv : Fits w (1 - ((cols W N).all fun v => !v.testBit N).toNat) := h1.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hL₃, h1, hle, hfv]
    exact ⟨rfl, by wram_simp; exact hval, fun i hi _ => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  refine ⟨y₄, (e₀.seq (e₁.seq (e₂.seq (e₃.seq e₄)))).mono ?_, s₄, fun i hi => ?_,
    fun c hc => ?_⟩
  · have hm : W.length ≤ E + N + 1 := by omega
    have : 30 * (W.length + 1) * (N + 1) ≤ 30 * (E + N + 2) * (N + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    rw [i₀, Nat.sub_zero]
    unfold evalAuxTime
    omega
  · have ne : ∀ j : Fin 32, j.val < 14 → i ≠ j := fun j hj h => by subst h; omega
    rw [r₄ i hi (ne _ (by decide)), r₃ i (calleeBank_ne hi), r₂ i hi,
      keep₁ i ⟨ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide),
        ne _ (by decide), ne _ (by decide)⟩, r₀ i hi]
  · rw [m₄, hm₃' c (by rw [hWlen]; omega), m₂, Function.update_of_ne (by omega)]
    exact fr₁ c (by omega)

/-! ### The affine representation

`pFindAffineRep N E a P` is the constant `c = pEvaluateAux N E a P (fun _ => false)` and the sum
of `2 ^ y` over the parameters `y < N` whose unit assignment changes the value. The code queries
the oracle once for `y = N` (the constant, by `pEvaluateAux_eq_N`) and once for every `y < N`, with
the loop index in `Reg.argC` (where the oracle reads its assignment), the constant in `Reg.tmp₁`
and the partial sum in `Reg.tmp₂`. -/

private theorem sum_filter_range_succ (q : ℕ → Bool) (j : ℕ) :
    (((List.range (j + 1)).filter q).map (2 ^ ·)).sum =
      (((List.range j).filter q).map (2 ^ ·)).sum + if q j then 2 ^ j else 0 := by
  rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
  cases h : q j <;> simp [h]

open Reg in
/-- The constant query: the unit assignment of `N`. -/
private def farStart : Code .standard 32 := ram[ argC ← argN ]

open Reg in
/-- The constant into `Reg.tmp₁`, the empty sum into `Reg.tmp₂`, the first parameter. -/
private def farInit : Code .standard 32 := ram[ tmp₁ ← result; tmp₂ ← #0; argC ← #0 ]

/-- The parameter bit. -/
private abbrev aP : Fin 32 := 1
/-- The added word. -/
private abbrev aD : Fin 32 := 2
/-- Constant one. -/
private abbrev aOne : Fin 32 := 3

open Reg in
/-- Add `2 ^ y` to `Reg.tmp₂` when the parameter bit `y = Reg.argC` is set and the value of the
oracle in `Reg.result` differs from the constant in `Reg.tmp₁`; then the next parameter. -/
private def farTail : Code .standard 32 := ram[
  aOne ← #1; aP ← *base; aP ← aP >>> argC; aP ← aP &&& aOne; aD ← result ^^^ tmp₁;
  aD ← aP &&& aD; aD ← aD <<< argC; tmp₂ ← tmp₂ + aD; argC ← argC + aOne ]

open Reg in
/-- `pFindAffineRep` for the auxiliary variable `Reg.argQ`: the constant into `Reg.tmp₁`, the mask
into `Reg.tmp₂` (`exec_findAffineRepCode`). -/
def findAffineRepCode : Code .standard 32 :=
  .seq farStart (.seq evalAuxCode (.seq farInit
    (.loop (.lt argC argN) (.seq evalAuxCode farTail))))

private theorem exec_farTail {w b N y S pm : ℕ} {pb ev cb : Bool} (z : Data 32)
    (hy : z.regs Reg.argC = y) (hres : z.regs Reg.result = ev.toNat)
    (hc : z.regs Reg.tmp₁ = cb.toNat) (hS : z.regs Reg.tmp₂ = S) (hb : z.regs Reg.base = b)
    (hpm : z.mem b = pm) (hpb : pm.testBit y = pb) (hpar : Fits w pm) (hw : N + 2 ≤ w)
    (hfit : Fits w (S + 2 ^ y)) (hfy : Fits w (y + 1)) :
    ∃ z', ExecWithin w farTail z z' 9 ∧ z'.mem = z.mem ∧ z'.regs Reg.argC = y + 1 ∧
      z'.regs Reg.tmp₂ = S + (if (pb && (ev != cb)) then 2 ^ y else 0) ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₂ → z'.regs i = z.regs i := by
  have hNw : Fits w (2 ^ N) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h1 : Fits w 1 := hNw.of_le Nat.one_le_two_pow
  have hy2 : Fits w (2 ^ y) := hfit.of_le (by omega)
  have hS' : Fits w S := hfit.of_le (Nat.le_add_right _ _)
  have h0 : Fits w 0 := h1.of_le (by omega)
  have hsr : Fits w (pm >>> y) :=
    hpar.of_le (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  have hbit : pm >>> y &&& 1 = pb.toNat := by rw [Nat.shiftRight_and_one, hpb]
  have hsh : 1 <<< y = 2 ^ y := Nat.one_shiftLeft _
  have l₀ : 0 <<< y = 0 := by simp
  have l₁ : (1 : ℕ) ^^^ 1 = 0 := by decide
  have l₂ : (1 : ℕ) ^^^ 0 = 1 := by decide
  have l₃ : (0 : ℕ) ^^^ 1 = 1 := by decide
  have l₄ : (0 : ℕ) ^^^ 0 = 0 := by decide
  have l₅ : (1 : ℕ) &&& 1 = 1 := by decide
  have l₆ : (1 : ℕ) &&& 0 = 0 := by decide
  have l₇ : (0 : ℕ) &&& 1 = 0 := by decide
  have l₈ : (0 : ℕ) &&& 0 = 0 := by decide
  refine WP.exists_execWithin ?_
  unfold farTail
  cases pb <;> cases ev <;> cases cb
  all_goals
    wram_exec [hy, hres, hc, hS, hb, hpm, hpar, hsr, hbit, h1, hy2, hfy, hS', hfit, hsh, h0,
      l₀, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, Nat.add_zero, Bool.toNat_true, Bool.toNat_false]
    refine ⟨rfl, by wram_simp, by first | (wram_simp; done) | (wram_simp; simp),
      fun i hi h₁ h₂ => ?_⟩
    fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
      exact absurd rfl h₂ | wram_simp

/-- The time bound of `findAffineRepCode` in the library's Word-RAM cost model: `N + 1` oracle
queries and `11 N + 6` further instructions. -/
@[expose] def findAffineRepTime (N E : ℕ) : ℕ := (N + 1) * evalAuxTime N E + 11 * N + 6

/-- **The affine representation on the memory image.** With the base address `b`, the name bound
`N`, the numbers `E` and `n` of equation words and parameter rows and an auxiliary name `a < N` in
`Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.argQ`, for the image of `P` at `b` with at
most `N` gate rows, at most `n` parameter rows, at most `N` pair records, a word-sized parameter
mask and `E` word-sized equation words, `findAffineRepCode` leaves the constant
`(pFindAffineRep N E a P).1` (as `0` or `1`) in `Reg.tmp₁` and the mask `(pFindAffineRep N E a P).2`
in `Reg.tmp₂` within `findAffineRepTime N E` instructions, at every width `w ≥ N + 2` at which the
end `Z + E + N + 1` of the scratch window at `Z = top` (`Layout.top`, the first address past the
image) fits. It leaves `N` in `Reg.argC`, keeps every other register from `14` on and every memory
cell outside `[Z, Z + E + N + 1)`, so the image of `P` too. -/
theorem exec_findAffineRepCode {w b N E n a : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (ha : x.regs Reg.argQ = a) (haN : a < N) (hw : N + 2 ≤ w)
    (haddr : Fits w (Layout.top ⟨b, N, E, n⟩ + E + N + 1))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hgl : P.gateRows.length ≤ N)
    (hel : P.eqnRows.length = E) (hpl : P.phiRows.length ≤ n) (hk : P.pairs.length ≤ N)
    (hpar : Fits w P.params) (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ z, ExecWithin w findAffineRepCode x z (findAffineRepTime N E) ∧
      z.regs Reg.tmp₁ = (pFindAffineRep N E a P).1.toNat ∧
      z.regs Reg.tmp₂ = (pFindAffineRep N E a P).2 ∧ z.regs Reg.argC = N ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
        z.regs i = x.regs i) ∧
      Stored ⟨b, N, E, n⟩ P z.mem ∧
      ∀ c, (c < Layout.top ⟨b, N, E, n⟩ ∨ Layout.top ⟨b, N, E, n⟩ + E + N + 1 ≤ c) →
        z.mem c = x.mem c := by
  have htop : Layout.top ⟨b, N, E, n⟩ = b + 5 + 3 * N + E + n + 2 * N := by
    dsimp only [Layout.top]; omega
  rw [htop] at haddr ⊢
  set cst := pEvaluateAux N E a P (fun _ => false)
  set q : ℕ → Bool := fun y =>
    P.params.testBit y && (pEvaluateAux N E a P (fun j => j == y) != cst)
  set M : ℕ → ℕ := fun j => (((List.range j).filter q).map (2 ^ ·)).sum
  have hNw : Fits w (2 ^ N) := Nat.pow_lt_pow_right (by decide) (by omega)
  -- the constant query
  obtain ⟨x₁, e₁, m₁, c₁, r₁⟩ : ∃ y, ExecWithin w farStart x y 1 ∧ y.mem = x.mem ∧
      y.regs Reg.argC = N ∧ ∀ i : Fin 32, i ≠ Reg.argC → y.regs i = x.regs i := by
    have hfN : Fits w N := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [farStart, hN, hfN]
    exact ⟨rfl, by wram_simp, fun i hi => by
      fin_cases i <;> first | exact absurd rfl hi | wram_simp⟩
  obtain ⟨x₂, e₂, s₂, r₂, m₂⟩ := exec_evalAuxCode x₁ ((r₁ _ (by decide)).trans hb)
    ((r₁ _ (by decide)).trans hN) ((r₁ _ (by decide)).trans hE) ((r₁ _ (by decide)).trans hn)
    c₁ ((r₁ _ (by decide)).trans ha) haN hw (htop ▸ haddr) (by rw [m₁]; exact hI)
    hel hpar heq
  rw [htop] at m₂
  obtain ⟨x₃, e₃, m₃, t₃, u₃, c₃, r₃⟩ : ∃ y, ExecWithin w farInit x₂ y 3 ∧ y.mem = x₂.mem ∧
      y.regs Reg.tmp₁ = cst.toNat ∧ y.regs Reg.tmp₂ = 0 ∧ y.regs Reg.argC = 0 ∧
      ∀ i : Fin 32, i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ → i ≠ Reg.argC → y.regs i = x₂.regs i := by
    have hs : x₂.regs Reg.result = cst.toNat := by rw [s₂, pEvaluateAux_eq_N]
    have hf : Fits w cst.toNat := hNw.of_le ((Bool.toNat_le _).trans Nat.one_le_two_pow)
    refine WP.exists_execWithin ?_
    wram_exec [farInit, hs, hf]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun i h₁ h₂ h₃ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ |
        wram_simp⟩
  have hx₃ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
      x₃.regs i = x.regs i := fun i hi h₁ h₂ h₃ => by rw [r₃ i h₂ h₃ h₁, r₂ i hi, r₁ i h₁]
  have hm₃ : ∀ c, (c < b + 5 + 3 * N + E + n + 2 * N ∨
      b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → x₃.mem c = x.mem c := fun c hc => by
    rw [m₃, m₂ c hc, m₁]
  -- the loop over the parameters
  let Inv (j : ℕ) (z : Data 32) : Prop :=
    z.regs Reg.tmp₂ = M j ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₂ → z.regs i = x₃.regs i) ∧
      ∀ c, (c < b + 5 + 3 * N + E + n + 2 * N ∨
        b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → z.mem c = x.mem c
  have hbody (z : Data 32) (hz : Inv (z.regs Reg.argC) z) (hlt : z.regs Reg.argC < N) :
      ∃ z', ExecWithin w (.seq evalAuxCode farTail) z z' (evalAuxTime N E + 9) ∧
        Inv (z.regs Reg.argC + 1) z' ∧ z'.regs Reg.argC = z.regs Reg.argC + 1 := by
    obtain ⟨hS, hr, hm⟩ := hz
    obtain ⟨j, hj⟩ : ∃ j, z.regs Reg.argC = j := ⟨_, rfl⟩
    rw [hj] at hS hlt ⊢
    have kx : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argC → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
        z.regs i = x.regs i := fun i hi h₁ h₂ h₃ => (hr i hi h₁ h₃).trans (hx₃ i hi h₁ h₂ h₃)
    have hIz : Stored ⟨b, N, E, n⟩ P z.mem :=
      hI.of_eq_below hgl hel.le hpl hk
        fun c hc => hm c (.inl (by dsimp only [Layout.top] at hc; omega))
    have hbz : z.regs Reg.base = b :=
      (kx _ (by decide) (by decide) (by decide) (by decide)).trans hb
    obtain ⟨z₁, f₁, s₁, k₁, n₁⟩ := exec_evalAuxCode z hbz
      ((kx _ (by decide) (by decide) (by decide) (by decide)).trans hN)
      ((kx _ (by decide) (by decide) (by decide) (by decide)).trans hE)
      ((kx _ (by decide) (by decide) (by decide) (by decide)).trans hn) hj
      ((kx _ (by decide) (by decide) (by decide) (by decide)).trans ha) haN hw
      (htop ▸ haddr) hIz hel hpar heq
    rw [htop] at n₁
    have hc₁ : z₁.regs Reg.tmp₁ = cst.toNat := by
      rw [k₁ _ (by decide), hr _ (by decide) (by decide) (by decide), t₃]
    have hMj : M j < 2 ^ j := sum_map_two_pow_filter_range_lt j q
    have h2 : 2 ^ (j + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hlt
    have hfit : Fits w (M j + 2 ^ j) := hNw.of_le (by rw [Nat.pow_succ] at h2; omega)
    obtain ⟨z₂, f₂, m₂', c₂, S₂, k₂⟩ := exec_farTail (y := j) (S := M j)
      (pb := P.params.testBit j) z₁ (by rw [k₁ _ (by decide), hj]) s₁ hc₁
      (by rw [k₁ _ (by decide), hS]) (by rw [k₁ _ (by decide), hbz])
      (by rw [n₁ b (.inl (by omega)), hm b (.inl (by omega))]; exact hI.params) rfl hpar hw
      hfit (haddr.of_le (by omega))
    refine ⟨z₂, f₁.seq f₂, ⟨?_, fun i hi h₁ h₂ => ?_, fun c hc => ?_⟩, c₂⟩
    · rw [S₂]
      exact (sum_filter_range_succ q j).symm
    · rw [k₂ i hi h₁ h₂, k₁ i hi, hr i hi h₁ h₂]
    · rw [m₂', n₁ c hc, hm c hc]
  obtain ⟨x₄, e₄, ⟨S₄, r₄, m₄⟩, c₄⟩ := ExecWithin.loop_count (index := Reg.argC)
    (limit := Reg.argN) (body := .seq evalAuxCode farTail) Inv
    (fun z hz => (hz.2.1 _ (by decide) (by decide) (by decide)).trans
      ((hx₃ _ (by decide) (by decide) (by decide) (by decide)).trans hN)) hbody
    (by rw [c₃]; omega) ⟨by rw [c₃, u₃]; rfl, fun _ _ _ _ => rfl, hm₃⟩
  refine ⟨x₄, (e₁.seq (e₂.seq (e₃.seq e₄))).mono ?_, ?_, by rw [S₄]; rfl, c₄,
    fun i hi h₁ h₂ h₃ => ?_, hI.of_eq_below hgl hel.le hpl hk
      fun c hc => m₄ c (.inl (by dsimp only [Layout.top] at hc; omega)), m₄⟩
  · have h : N * (evalAuxTime N E + 9 + 2) = N * evalAuxTime N E + 11 * N := by ring
    have h' : (N + 1) * evalAuxTime N E = N * evalAuxTime N E + evalAuxTime N E := by ring
    rw [c₃, Nat.sub_zero]
    unfold findAffineRepTime
    omega
  · rw [r₄ _ (by decide) (by decide) (by decide), t₃]; rfl
  · rw [r₄ i hi h₁ h₃, hx₃ i hi h₁ h₂ h₃]

end Cslib.Algorithms.WordRAM.Refuter4n
