/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.StreamingFixedPrime.Program
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PreparationSpec
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Detection
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.First
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.StrideOmega

/-!
# One-slot streaming loop traversal, charge bound and dirty-source execution

Composes the single-slot streaming iteration (`exec_step`), the aggregate streaming charge
domination (`streamingCharge_le_timeBound`), the complete early-stop catalogue traversal
(`exec_traverse`), and the end-to-end execution from original input words and arbitrary dirty
remaining memory (`exec_source`).

## Main results

* `StreamingFixedPrime.exec_step`: one streaming iteration (construct, select, record call, reset,
  and early-stop return).
* `StreamingFixedPrime.streamingCharge_le_timeBound`: total streaming prefix, loop, controller and
  halt charge fits `FixedPrime.timeBound`.
* `StreamingFixedPrime.exec_traverse`: full catalogue traversal stopping at the first original
  witness.
* `StreamingFixedPrime.exec_source`: complete execution from original input words and dirty memory.
-/

public section

open Cslib.ForMathlib.Nat (mem_sqrtPrimeWindow_iff_sq sqrtPrimeWindow)

namespace Cslib.Algorithms.WordRAM.ExactTriangle.StreamingFixedPrime

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage

section

open FixedPrime

attribute [local wram_arith] RecordWitness.admissionWidth RecordProduct.admissionWidth

/-- One actual construction, physical-slot call, reclamation and native return. The charge
includes every bridge instruction; the loop's two instructions appear on the left. -/
theorem exec_step {w m n g p A i : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hW : FixedPrime.admissionWidth n (D m) g p A ≤ w + 2)
    (a : Data 64) (x : Data 416)
    (hout : Instances.Output n (D m) g p (fun q => values.getD q 0)
      (.init (PreparationInput.input n (D m) g p values)) a)
    (cursor : Cursor n (D m) g p (fun q => values.getD q 0) (x.comap producerBank))
    (hproduced : x.regs (producerBank Instances.produced) = i)
    (hslotHeap : x.regs (producerBank Instances.heap) = x.regs (producerBank Instances.output))
    (hmem : Set.EqOn x.mem a.mem (Set.Iio (a.regs Instances.output)))
    (hheap : a.regs Instances.heap ≤ PreparationInput.wordBound n (D m) g p A)
    (hi : x.regs Reg.index = i) (hiM : i < a.regs Instances.produced)
    (hl : x.regs Reg.limit = a.regs Instances.produced) (h1 : x.regs Reg.one = 1)
    (hscans : x.regs Reg.scans ≤ i * (n * n + 1))
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices
      (fun u v : Fin n => values.getD (pairIndex (u, v)) 0) (D m) g p)
    (hord : RecordProduct.recordOrdinal n (D m) g p (fun q => values.getD q 0) idx = i) :
    let V := fun q => values.getD q 0
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    let Q := RecordProduct.recordQueryCount n (D m) p V idx
    ∃ y S T, ExecWithin (w + 2) step x y T ∧
      T + 2 ≤ FixedPrime.recordBase (m := m) hn V a.mem idx +
        (40 * (n * D m) + 67) +
        (42 * pieceSize (D m) g + 28) * S ∧
      y.regs Reg.index = i + 1 ∧
      y.regs Reg.limit = (if y.regs Reg.found = 1 then i + 1 else a.regs Instances.produced) ∧
      y.regs Reg.one = 1 ∧
      y.regs Reg.scans = x.regs Reg.scans + S ∧
      (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
      S ≤ FixedPrime.recordFailures (m := m) (g := g) hn V a.mem idx + y.regs Reg.found ∧
      S ≤ n * n + 1 ∧
      (y.regs Reg.found = 1 ↔ FixedPrime.recordHit (m := m) (n := n) (g := g) V idx) ∧
      (y.regs Reg.found = 1 →
        y.regs (recordBank RecordWitness.Reg.witnessA) < n ∧
        y.regs (recordBank RecordWitness.Reg.witnessB) < n ∧
        y.regs (recordBank RecordWitness.Reg.witnessC) < n ∧
        V (y.regs (recordBank RecordWitness.Reg.witnessA) * n +
            y.regs (recordBank RecordWitness.Reg.witnessB)) +
          V (n * n + (y.regs (recordBank RecordWitness.Reg.witnessB) * n +
            y.regs (recordBank RecordWitness.Reg.witnessC))) +
          V (2 * (n * n) + (y.regs (recordBank RecordWitness.Reg.witnessA) * n +
            y.regs (recordBank RecordWitness.Reg.witnessC))) = 0) ∧
      (∀ u, u < a.regs Instances.output ∨
        a.regs Instances.output + (6 + 2 * (n * D m)) +
          CallableProduct.windowSize n Q ≤ u → y.mem u = x.mem u) ∧
      Cursor n (D m) g p V (y.comap producerBank) ∧
      y.regs (producerBank Instances.produced) = i + 1 ∧
      y.regs (producerBank Instances.heap) = y.regs (producerBank Instances.output) := by
  let V := fun q => values.getD q 0
  have hDn : D m ≤ n := (Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN
  have hp0 := (mem_sqrtPrimeWindow_iff_sq.mp hp).1.ne_zero
  have haout := hout.2.2.2.1
  have haprod := hout.2.2.2.2.1
  have hout' : x.regs (producerBank Instances.output) = a.regs Instances.output := by
    rw [← Data.comap_regs, cursor.output, cursor.chunks, haout]
  have htotal : x.regs (producerBank Instances.total) = a.regs Instances.produced := by
    rw [← Data.comap_regs, cursor.total, cursor.chunks, cursor.pieces, haprod]
  have hr := FixedPrime.record_admitted hW
  have budget : Fits (w + 2) _ :=
    (PreparationInput.fits_at_width n (D m) g p A).2.mono (by stride_omega)
  have hf : Function.Injective producerBank := Fin.castLE_injective (by decide)
  obtain ⟨residues, descriptor⟩ := catalogue_readback V
    (.init (PreparationInput.input n (D m) g p values)) a (x.comap producerBank)
    hout hp0 cursor hmem idx hidx
  have toWP {P : Data 416 → ℕ → ℕ → Prop} (h : WP (w + 2) step x fun y T => ∃ S, P y S T) :
      ∃ y S T, ExecWithin (w + 2) step x y T ∧ P y S T :=
    let ⟨y, T, he, S, hP⟩ := h; ⟨y, S, T, he, hP⟩
  refine toWP ?_
  unfold step construct
  wram_call (exec_construct V (x.comap producerBank) hD hg hp0 cursor hslotHeap idx hidx
    (hproduced.trans hord.symm) residues descriptor
    (budget.of_le (cursor.visit_budget_le hD hDn hg hslotHeap
      (by simpa only [Data.comap_regs, hproduced, htotal] using hiM))))
    canonical hf with c ⟨ccursor, ci, ch, cd, cL, cR, cm⟩
  have hcout : c.regs Instances.output = a.regs Instances.output := by
    simpa only [ccursor.chunks, haout] using ccursor.output
  have hcheap : c.regs Instances.heap = a.regs Instances.output + (6 + 2 * (n * D m)) :=
    hout' ▸ ch
  wram_exec [select]
  have zmem : Set.EqOn c.mem a.mem (Set.Iio (a.regs Instances.output)) := fun u hu =>
    (cm u (Or.inl (by simpa only [hout', Set.mem_Iio] using hu))).trans (hmem hu)
  have slot_le : a.regs Instances.output + (6 + 2 * (n * D m)) ≤ a.regs Instances.heap := by
    rw [hout.2.2.2.2.2.1, ← haout, ← haprod]; stride_omega
  let z := (c.extend producerBank x).set
    (recordBank (RecordWitness.productBank RecordProduct.Reg.ordinal)) 0
  obtain ⟨r, S, hr, rs, rf, hS, hcoarse, hit, wit, frame, bank, ctrl⟩ :=
    exec_record values hlen hD hg hp hN hv hW a z hout zmem hheap idx hidx
      (by wram_simp [z]) (by wram_simp [z, hcout]) (by wram_simp [z, hcheap])
      (by wram_simp [z, hcheap]; exact slot_le)
      (by simpa only [Block.Realizes, Block.read, hout', Data.comap_mem, Data.set_mem,
            Data.extend_mem, z, V] using And.intro cd (And.intro cL cR))
  wram_call hr
  wram_exec [reset]
  have rfits := FixedPrime.return_fits hW
    (FixedPrime.produced_le V hout hD hDn hg) hiM hscans hcoarse
  wram_call (FixedPrime.exec_receive (limit := a.regs Instances.produced) _ ..)
    [ctrl Reg.index (by decide), ctrl Reg.limit (by decide), ctrl Reg.scans (by decide),
      ctrl Reg.one (by decide), z, hi, hl, rs, h1, rfits.1, rfits.2]
    with y ⟨ym, yi, yl, ys, yf, ypres⟩
  have yreg (j : Fin 416) (hj : j.val < 400) : y.regs j =
      (r.set (producerBank Instances.heap) (r.regs (producerBank Instances.output))).regs j :=
    ypres j (Or.inl hj)
  have ycursor : Cursor n (D m) g p V (y.comap producerBank) :=
    ccursor.transfer fun j _ _ _ hheap => by
      rw [Data.comap_regs, yreg _ (by change j.val < 400; omega),
        Data.set_regs_of_ne (fun he => hheap (hf he)), bank j]
      dsimp only [z]
      rw [Data.set_regs_of_ne (fun he => absurd (congrArg Fin.val he)
        (by change j.val ≠ 64; omega))]
      exact hf.extend_apply _ _ j
  have yw (j : Fin 416) (hj : j.val < 400) (hne : j ≠ producerBank Instances.heap) :
      y.regs j = r.regs j := (yreg j hj).trans (Data.set_regs_of_ne hne _)
  refine ⟨S, by dsimp only [FixedPrime.recordBase, V]; omega, yi, yf ▸ yl,
    by rw [ypres _ (Or.inr (by decide)), Data.set_regs_of_ne (by decide), ctrl _ (by decide)]
       wram_simp [z, h1],
    ys, yf ▸ rf, yf ▸ hS, hcoarse, by simpa only [yf, FixedPrime.recordHit, weightSum] using hit,
    fun hh => by
      simpa only [yw (recordBank RecordWitness.Reg.witnessA) (by decide) (by decide),
        yw (recordBank RecordWitness.Reg.witnessB) (by decide) (by decide),
        yw (recordBank RecordWitness.Reg.witnessC) (by decide) (by decide)] using wit (yf ▸ hh),
    fun u hu => (congrFun ym u).trans
      ((frame u (by wram_simp [z, hcheap]; omega)).trans (cm u (by rw [hout']; omega))),
    ycursor, by rw [yw _ (by decide) (by decide), bank]; wram_simp [z, ci, hproduced],
    by rw [yreg _ (by decide), yw _ (by decide) (by decide)]; wram_simp⟩

end

section

open FixedPrime

/-- Charge the catalogue/setup prefix, all streaming iterations, controller overhead and final
halt within `FixedPrime.timeBound`. No extra successful scan is reserved per instance. -/
theorem streamingCharge_le_timeBound {m n g p : ℕ} (hn : 0 < n) (values : List ℤ)
    (initial a : Data 64) (hp : p ≠ 0)
    (hout : Instances.Output n (D m) g p (fun q => values.getD q 0) initial a) :
    let V := fun q => values.getD q 0
    let wAB := fun u v : Fin n => V (pairIndex (u, v))
    let wBC := fun u c : Fin n => V (n * n + pairIndex (u, c))
    let wAC := fun u c : Fin n => V (2 * (n * n) + pairIndex (u, c))
    Catalogue.cost n (D m) p + 26 +
      ((∑ idx ∈ instanceIndices wAB (D m) g p,
        (recordBase (m := m) hn V a.mem idx + (40 * (n * D m) + 67))) +
        (42 * pieceSize (D m) g + 28) * (falsePositiveCount wAB wBC wAC p + 1) + 7) + 1 ≤
      FixedPrime.timeBound (m := m) hn g p values a.mem := by
  let V := fun q => values.getD q 0
  let I := instanceIndices (fun u v : Fin n => V (pairIndex (u, v))) (D m) g p
  let C := fun rho => Nat.count (fun q => (V q % (p : ℤ)).toNat = rho) (n * n)
  let M := ChunkCatalogue.before C (queryCap n (D m)) p * numPieces n (D m) g
  have hc : M = I.card := by
    have hcount := PreparationSpec.count_eq_card V
      (fun u v : Fin n => V (pairIndex (u, v))) hp (by intro u v; rfl) hout
    rw [hout.2.2.2.2.1] at hcount
    exact hcount
  have sum_charge : (∑ idx ∈ I, (recordBase (m := m) hn V a.mem idx + (40 * (n * D m) + 67))) =
      (∑ idx ∈ I, recordBase (m := m) hn V a.mem idx) + I.card * (40 * (n * D m) + 67) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.mul_add]
    norm_num
  dsimp only
  change Catalogue.cost n (D m) p + 26 +
    ((∑ idx ∈ I, (recordBase (m := m) hn V a.mem idx + (40 * (n * D m) + 67))) + _ + 7) + 1 ≤ _
  rw [sum_charge, ← hc]
  unfold FixedPrime.timeBound RecordProduct.preparationTime Instances.timeBound
  change Catalogue.cost n (D m) p + 26 +
    ((∑ idx ∈ I, recordBase (m := m) hn V a.mem idx) + M * (40 * (n * D m) + 67) + _ + 7) + 1 ≤
      Catalogue.cost n (D m) p + M * (40 * (n * D m) + 68) + 29 +
        (∑ idx ∈ I, recordBase (m := m) hn V a.mem idx) + _ + 7
  nlinarith only [Nat.zero_le M]

end

section

open FixedPrime

attribute [local instance] Classical.propDecidable

private structure Invariant {m n g p : ℕ} (V : ℕ → ℤ) (a : Data 64)
    (start : Data 416) (order : ℕ → InstanceIndex p) (hn : 0 < n) (x : Data 416) : Prop where
  cursor : Cursor n (D m) g p V (x.comap producerBank)
  progress : x.regs (producerBank Instances.produced) = x.regs Reg.index
  heap : x.regs (producerBank Instances.heap) = x.regs (producerBank Instances.output)
  protected_mem : Set.EqOn x.mem a.mem (Set.Iio (a.regs Instances.output))
  frame : ∀ u, u < a.regs Instances.output ∨
    a.regs Instances.output + (6 + 2 * (n * D m)) +
      CallableProduct.windowSize n (n * n) ≤ u → x.mem u = start.mem u
  index_le : x.regs Reg.index ≤ a.regs Instances.produced
  one : x.regs Reg.one = 1
  flag : x.regs Reg.found = 0 ∨ x.regs Reg.found = 1
  limit : x.regs Reg.limit =
    (if x.regs Reg.found = 1 then x.regs Reg.index else a.regs Instances.produced)
  scans_failed : x.regs Reg.scans ≤
    (∑ j ∈ Finset.range (x.regs Reg.index),
      recordFailures (m := m) (g := g) hn V a.mem (order j)) + x.regs Reg.found
  scans_coarse : x.regs Reg.scans ≤ x.regs Reg.index * (n * n + 1)
  searched : Nat.count (fun j => recordHit (m := m) (n := n) (g := g) V (order j))
    (x.regs Reg.index) = x.regs Reg.found
  witness : x.regs Reg.found = 1 →
    x.regs (recordBank RecordWitness.Reg.witnessA) < n ∧
    x.regs (recordBank RecordWitness.Reg.witnessB) < n ∧
    x.regs (recordBank RecordWitness.Reg.witnessC) < n ∧
    V (x.regs (recordBank RecordWitness.Reg.witnessA) * n +
        x.regs (recordBank RecordWitness.Reg.witnessB)) +
      V (n * n + (x.regs (recordBank RecordWitness.Reg.witnessB) * n +
        x.regs (recordBank RecordWitness.Reg.witnessC))) +
      V (2 * (n * n) + (x.regs (recordBank RecordWitness.Reg.witnessA) * n +
        x.regs (recordBank RecordWitness.Reg.witnessC))) = 0

private theorem exec_body {w m n g p A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hW : admissionWidth n (D m) g p A ≤ w + 2)
    (a : Data 64) (x : Data 416)
    (hout : Instances.Output n (D m) g p (fun q => values.getD q 0)
      (.init (PreparationInput.input n (D m) g p values)) a)
    (hheap : a.regs Instances.heap ≤ PreparationInput.wordBound n (D m) g p A)
    (hn : 0 < n) (order : ℕ → InstanceIndex p)
    (order_mem : ∀ i < a.regs Instances.produced, order i ∈ instanceIndices
      (fun u v : Fin n => values.getD (pairIndex (u, v)) 0) (D m) g p)
    (order_ord : ∀ i < a.regs Instances.produced,
      RecordProduct.recordOrdinal n (D m) g p (fun q => values.getD q 0) (order i) = i) :
    let V := fun q => values.getD q 0
    let charge := fun idx : InstanceIndex p => recordBase (m := m) hn V a.mem idx +
      (40 * (n * D m) + 67)
    let B := fun i => charge (order i)
    let F := fun i => recordFailures (m := m) (g := g) hn V a.mem (order i)
    let C := 42 * pieceSize (D m) g + 28
    let Inv := Invariant (m := m) (g := g) V a x order hn
    let Φ := fun z : Data 416 => remainingCharge B F C (a.regs Instances.produced)
      (z.regs Reg.index) (z.regs Reg.found)
    ∀ z, Inv z → (Cond.lt Reg.index Reg.limit).Holds z →
      ∃ y T, ExecWithin (w + 2) step z y T ∧ Inv y ∧ T + 2 + Φ y ≤ Φ z := by
  intro V charge B F C Inv Φ z hz hc
  let M := a.regs Instances.produced
  have before : z.regs Reg.found = 0 := hz.flag.resolve_right fun h => by
    simpa [h, ne_of_gt hc] using hz.limit
  have lim : z.regs Reg.limit = M := by
    simpa only [before, zero_ne_one, ite_false] using hz.limit
  have hi : z.regs Reg.index < M := lim ▸ hc
  obtain ⟨y, S, T, he, hT, yi, yl, yo, ys, yf, hS, hcoarse, yhit, yw, ym,
      ycursor, yproduced, yheap⟩ :=
    exec_step values hlen hD hg hp hN hv hW a z hout hz.cursor hz.progress hz.heap
      hz.protected_mem hheap rfl hi lim
      hz.one hz.scans_coarse (order (z.regs Reg.index)) (order_mem _ hi) (order_ord _ hi)
  have newflag : y.regs Reg.found ≤ 1 := by rcases yf with h | h <;> omega
  have yInv : Inv y := by
    refine ⟨ycursor, yproduced.trans yi.symm, yheap,
      fun u hu => (ym u (Or.inl hu)).trans (hz.protected_mem hu), ?_,
      yi ▸ Nat.succ_le_of_lt hi, yo, yf, by simpa only [yi] using yl, ?_,
      by rw [ys, yi, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hz.scans_coarse hcoarse,
      ?_, yw⟩
    · intro u hu
      refine (ym u (hu.imp id fun h => le_trans (Nat.add_le_add_left
        (CallableProduct.windowSize_mono_right n (recordQueryCount_le n (D m) p V _)) _) h)).trans
        (hz.frame u hu)
    · have hs := hz.scans_failed
      rw [before, Nat.add_zero] at hs
      rw [ys, yi, Finset.sum_range_succ]
      dsimp only [V] at *
      omega
    · rw [yi, Nat.count_succ, hz.searched, before, Nat.zero_add]
      rcases yf with h | h
      · rw [ite_eq_right (mt yhit.mpr (by omega)), h]
      · rw [ite_eq_left (yhit.mp h), h]
  refine ⟨y, T, he, yInv, ?_⟩
  change T + 2 ≤ B (z.regs Reg.index) + C * S at hT
  simpa only [Φ, yi, before] using
    remainingCharge_step (base := B) (failures := F) (C := C) hi hT hS newflag

/-- Construct and immediately consume each logical record, stopping at the first original
witness. The reference readback indexes immutable catalogue data and mathematical charges;
the actual cursor starts with no records and resets its physical heap after each visit. -/
theorem exec_traverse {w m n g p A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hW : admissionWidth n (D m) g p A ≤ w + 2)
    (a : Data 64) (x : Data 416)
    (hout : Instances.Output n (D m) g p (fun q => values.getD q 0)
      (.init (PreparationInput.input n (D m) g p values)) a)
    (cursor : Cursor n (D m) g p (fun q => values.getD q 0) (x.comap producerBank))
    (hproduced : x.regs (producerBank Instances.produced) = 0)
    (hslotHeap : x.regs (producerBank Instances.heap) = x.regs (producerBank Instances.output))
    (hmem : Set.EqOn x.mem a.mem (Set.Iio (a.regs Instances.output)))
    (hheap : a.regs Instances.heap ≤ PreparationInput.wordBound n (D m) g p A) :
    let V := fun q => values.getD q 0
    let wAB := fun u v : Fin n => V (pairIndex (u, v))
    let wBC := fun b c : Fin n => V (n * n + pairIndex (b, c))
    let wAC := fun u c : Fin n => V (2 * (n * n) + pairIndex (u, c))
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    ∃ y, ExecWithin (w + 2) traverse x y
        ((∑ idx ∈ instanceIndices wAB (D m) g p,
          (recordBase (m := m) hn V a.mem idx + (40 * (n * D m) + 67))) +
          (42 * pieceSize (D m) g + 28) * (falsePositiveCount wAB wBC wAC p + 1) + 7) ∧
      (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
      y.regs Reg.scans ≤ falsePositiveCount wAB wBC wAC p + y.regs Reg.found ∧
      (y.regs Reg.found = 1 ↔ HasZeroTriangle wAB wBC wAC) ∧
      (y.regs Reg.found = 1 →
        y.regs (recordBank RecordWitness.Reg.witnessA) < n ∧
        y.regs (recordBank RecordWitness.Reg.witnessB) < n ∧
        y.regs (recordBank RecordWitness.Reg.witnessC) < n ∧
        V (y.regs (recordBank RecordWitness.Reg.witnessA) * n +
            y.regs (recordBank RecordWitness.Reg.witnessB)) +
          V (n * n + (y.regs (recordBank RecordWitness.Reg.witnessB) * n +
            y.regs (recordBank RecordWitness.Reg.witnessC))) +
          V (2 * (n * n) + (y.regs (recordBank RecordWitness.Reg.witnessA) * n +
            y.regs (recordBank RecordWitness.Reg.witnessC))) = 0) ∧
      (∀ u, u < a.regs Instances.output ∨
        a.regs Instances.output + (6 + 2 * (n * D m)) +
          CallableProduct.windowSize n (n * n) ≤ u → y.mem u = x.mem u) ∧
      Cursor n (D m) g p V (y.comap producerBank) ∧
      y.regs (producerBank Instances.produced) = y.regs Reg.index ∧
      y.regs (producerBank Instances.heap) = y.regs (producerBank Instances.output) := by
  classical
  intro V wAB wBC wAC hn
  have hDn : D m ≤ n := (Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN
  have hp0 := (mem_sqrtPrimeWindow_iff_sq.mp hp).1.ne_zero
  let M := a.regs Instances.produced
  let I := instanceIndices wAB (D m) g p
  obtain ⟨f, finj, hf, fsurj⟩ := exists_occupied_order V hout hD hDn hg hp0
  let order : ℕ → InstanceIndex p := fun i =>
    if hi : i < M then f ⟨i, hi⟩ else ⟨⟨0, Nat.pos_of_ne_zero hp0⟩, 0, 0⟩
  have order_at (i : ℕ) (hi : i < M) : order i = f ⟨i, hi⟩ := dite_eq_left hi
  have order_mem (i : ℕ) (hi : i < M) : order i ∈ I := order_at i hi ▸ (hf _).1
  have order_ord (i : ℕ) (hi : i < M) :
      RecordProduct.recordOrdinal n (D m) g p V (order i) = i := order_at i hi ▸ (hf _).2
  have sum_eq (charge : InstanceIndex p → ℕ) :
      (∑ j ∈ Finset.range M, charge (order j)) = ∑ idx ∈ I, charge idx :=
    Finset.sum_bij (fun i hi => f ⟨i, Finset.mem_range.mp hi⟩) (fun _ _ => (hf _).1)
      (fun _ _ _ _ heq => congrArg Fin.val (finj heq))
      (fun idx hidx => let ⟨i, hi⟩ := fsurj idx hidx; ⟨i.val, Finset.mem_range.mpr i.isLt, hi⟩)
      (fun i hi => by rw [order_at i (Finset.mem_range.mp hi)])
  let charge := fun (idx : InstanceIndex p) =>
    recordBase (m := m) hn V a.mem idx + (40 * (n * D m) + 67)
  let B := fun i => charge (order i)
  let F := fun i => recordFailures (m := m) (g := g) hn V a.mem (order i)
  let C := 42 * pieceSize (D m) g + 28
  have hF : (∑ j ∈ Finset.range M, F j) ≤ falsePositiveCount wAB wBC wAC p :=
    (sum_eq (recordFailures (m := m) (g := g) hn V a.mem)).trans_le
      (sum_recordFailures_le hn V hout hD hDn hg hp I (fun _ hi => hi))
  let Inv := Invariant (m := m) (g := g) V a x order hn
  let Φ := fun z : Data 416 => remainingCharge B F C M (z.regs Reg.index) (z.regs Reg.found)
  have body := exec_body values hlen hD hg hp hN hv hW a x hout hheap hn order order_mem order_ord
  have h1 : Fits (w + 2) 1 := (counter_fits hW).of_le (by unfold counterEnvelope; omega)
  obtain ⟨s, hs, sm, si, sl, sf, ss, so, sbank⟩ := exec_setup x h1
  have sInv : Inv s := by
    refine ⟨cursor.transfer (fun j _ _ _ _ => sbank _ (by change j.val < 400; omega)),
      ((sbank _ (by decide)).trans hproduced).trans si.symm,
      ((sbank _ (by decide)).trans hslotHeap).trans (sbank _ (by decide)).symm,
      fun u hu => (congrFun sm u).trans (hmem hu), fun u _ => congrFun sm u,
      si ▸ Nat.zero_le _, so, Or.inl sf, ?_,
      by simp only [si, ss, sf, Finset.range_zero, Finset.sum_empty, Nat.zero_add, le_refl],
      by simp only [ss, si, Nat.zero_mul, le_refl],
      by simp only [si, sf, Nat.count_zero], fun h => by omega⟩
    rw [sf, ite_eq_right (by decide : ¬(0 : ℕ) = 1), sl]
    have hc := cursor.total
    rw [cursor.chunks, cursor.pieces] at hc
    exact hc.trans hout.2.2.2.2.1.symm
  obtain ⟨y, hy, hIy, hcy⟩ := ExecWithin.loop_potential Inv Φ body sInv
  have hbudget : 5 + (Φ s + 2) ≤
      (∑ idx ∈ I, charge idx) + C * (falsePositiveCount wAB wBC wAC p + 1) + 7 := by
    simp only [Φ, remainingCharge, si, sf, Finset.range_zero, Finset.sum_empty, Nat.sub_zero]
    rw [sum_eq charge]
    stride_omega
  refine ⟨y, (hs.seq hy).mono hbudget, hIy.flag,
    hIy.scans_failed.trans (Nat.add_le_add_right ((sum_prefix_le F hIy.index_le).trans hF) _),
    ⟨fun hf => let ⟨ha, hb, hc, hw⟩ := hIy.witness hf; ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc⟩, hw⟩, ?_⟩,
    hIy.witness, hIy.frame, hIy.cursor, hIy.progress, hIy.heap⟩
  intro ⟨u, v, c, hw⟩
  by_contra hnot
  have hf : y.regs Reg.found = 0 := hIy.flag.resolve_right hnot
  have hi : y.regs Reg.index = M := by
    have hlim : y.regs Reg.limit = M := by simpa [hf] using hIy.limit
    exact le_antisymm hIy.index_le (not_lt.mp (hlim ▸ hcy))
  obtain ⟨idx, hacc, hc⟩ := exists_mem_acceptedPairs hD hDn hg hp0
    (RecordProduct.product_answers_correct V wAB wBC wAC hD hg hp (fun _ _ => rfl) (fun _ _ => rfl))
    hw
  obtain ⟨j, hj⟩ := fsurj idx (mem_acceptedPairs.mp hacc).1
  have hh : recordHit (m := m) (n := n) (g := g) V (order j.val) := by
    rw [order_at j.val j.isLt, hj]
    exact ⟨(u, v), (mem_acceptedPairs.mp hacc).2.1, c, hc, hw⟩
  have h0 : Nat.count (fun k => recordHit (m := m) (n := n) (g := g) V (order k)) M = 0 :=
    hi ▸ hIy.searched.trans hf
  exact Nat.not_lt_zero _ (h0 ▸ Nat.count_strict_mono hh j.isLt)

end

private theorem prefix_not_readsWidth :
    ¬(Code.seq Instances.catalogue Instances.setup).ReadsWidth :=
  fun hh => Instances.program_fixed.2 (hh.elim Or.inl (Or.inr ∘ Or.inl))

/-- Execute the actual stream from original input words and arbitrary dirty remaining data.
The standalone output is only a derived mathematical reference for existing finite charges;
the native execution runs the catalogue/setup prefix and then the single-slot loop. The
allowance excludes one instruction reserved for the final halt. -/
theorem exec_source {w m n g p A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hW : FixedPrime.admissionWidth n (D m) g p A ≤ w + 2)
    (initial : Data 416)
    (hinput : ∀ q < 5 + 3 * (n * n), initial.mem q =
      (Data.init (PreparationInput.input n (D m) g p values) : Data 64).mem q) :
    let V := fun q => values.getD q 0
    let wAB := fun u v : Fin n => V (pairIndex (u, v))
    let wBC := fun b c : Fin n => V (n * n + pairIndex (b, c))
    let wAC := fun u c : Fin n => V (2 * (n * n) + pairIndex (u, c))
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    ∃ a : Data 64,
      Instances.Output n (D m) g p V
        (.init (PreparationInput.input n (D m) g p values)) a ∧
      ∃ y, ExecWithin (w + 2) program initial y
          (FixedPrime.timeBound (m := m) hn g p values a.mem - 1) ∧
        (y.regs FixedPrime.Reg.found = 0 ∨ y.regs FixedPrime.Reg.found = 1) ∧
        y.regs FixedPrime.Reg.scans ≤ falsePositiveCount wAB wBC wAC p +
          y.regs FixedPrime.Reg.found ∧
        (y.regs FixedPrime.Reg.found = 1 ↔ HasZeroTriangle wAB wBC wAC) ∧
        (y.regs FixedPrime.Reg.found = 1 →
          y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessA) < n ∧
          y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessB) < n ∧
          y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessC) < n ∧
          V (y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessA) * n +
              y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessB)) +
            V (n * n + (y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessB) * n +
              y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessC))) +
            V (2 * (n * n) + (y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessA) * n +
              y.regs (FixedPrime.recordBank RecordWitness.Reg.witnessC))) = 0) ∧
        ∀ q, q < 5 + 3 * (n * n) ∨
          a.regs Instances.heap + CallableProduct.windowSize n (n * n) ≤ q →
          y.mem q = initial.mem q := by
  let V := fun q => values.getD q 0
  let canonical : Data 64 := .init (PreparationInput.input n (D m) g p values)
  let a₀ := initial.comap producerBank
  have hDn : D m ≤ n := (Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN
  have hp0 := (mem_sqrtPrimeWindow_iff_sq.mp hp).1.pos
  have hw : PreparationInput.width n (D m) g p A ≤ w + 2 := by
    have hr := FixedPrime.record_admitted hW
    unfold RecordWitness.admissionWidth RecordProduct.admissionWidth at hr
    omega
  obtain ⟨hmag, hbudget⟩ := PreparationInput.fits_at_width n (D m) g p A
  have hmod := hmag.of_natAbs_le (show (p : ℤ).natAbs ≤ A + p + 1 by
    simp only [Int.natAbs_natCast]; omega)
  have hvalues (q : ℕ) (hq : q < 3 * (n * n)) : GenericRAM.Signed.Fits
      (Nat.clog 2 (PreparationInput.envelope n (D m) g p A) + 1) (V q) :=
    hmag.of_natAbs_le ((hv (values.getD q 0) (List.getD_mem 0 (by omega))).trans
      (by omega : A ≤ A + p + 1))
  obtain ⟨a, _, hout, b, hb, bn, bD, bp, bB, bH, bK, bd, bo, bz, bt, bh, bs, b1, b3,
      bL, bR, bmem, bframe⟩ := Instances.exec_at_with_prefix n (D m) g p V a₀
    (by simpa [a₀, canonical, PreparationInput.input, Data.init] using hinput 1 (by omega))
    (by simpa [a₀, canonical, PreparationInput.input, Data.init] using hinput 2 (by omega))
    (by simpa [a₀, canonical, PreparationInput.input, Data.init] using hinput 3 (by omega))
    (by simpa [a₀, canonical, PreparationInput.input, Data.init] using hinput 4 (by omega))
    (fun q hq => (hinput (5 + q) (by omega)).trans
      (PreparationInput.input_word n (D m) g p values q))
    (by omega) hDn hg hp0 hmod hvalues hbudget
  have hb' : ExecWithin (w + 2) (Code.seq Instances.catalogue Instances.setup) a₀ b
      (Catalogue.cost n (D m) p + 26) :=
    ExecWithin.mono_width prefix_not_readsWidth hb
      (by simpa only [PreparationInput.width, Nat.add_assoc] using hw)
  let reference : Data 64 := ⟨a.regs,
    fun q => if q < a.regs Instances.heap then a.mem q else canonical.mem q⟩
  have reference_out : Instances.Output n (D m) g p V canonical reference :=
    hout.transfer V rfl (fun _ hq => ite_eq_left hq) fun q hq => by
      dsimp only [reference]
      split_ifs with hh
      · have hin : q < 5 + 3 * (n * n) := hq.resolve_right (not_le.mpr hh)
        exact (hout.2.2.2.2.2.2.2.2.2.2.2 q
          (by simpa only [hout.2.2.2.2.2.1] using Or.inl hin)).trans (hinput q hin)
      · rfl
  have heap : reference.regs Instances.heap ≤ PreparationInput.wordBound n (D m) g p A := by
    have := hout.heap_le_budget V (by omega) hDn hg
    change a.regs Instances.heap ≤ _
    unfold PreparationInput.wordBound PreparationInput.envelope; omega
  have slot_end : a.regs Instances.output + (6 + 2 * (n * D m)) ≤ a.regs Instances.heap := by
    obtain ⟨idx, hidx, _⟩ := RecordProduct.first_index V hD hDn hg (Nat.ne_of_gt hp0)
    have hcard := PreparationSpec.count_eq_card V
      (fun u v : Fin n => V (pairIndex (u, v))) (Nat.ne_of_gt hp0) (fun _ _ => rfl) hout
    have hs := Nat.mul_le_mul_right (6 + 2 * (n * D m))
      (hcard ▸ Finset.card_pos.mpr ⟨idx, hidx⟩ : 1 ≤ a.regs Instances.produced)
    rw [hout.2.2.2.2.2.1, ← hout.2.2.2.1, ← hout.2.2.2.2.1]; omega
  let x := b.extend producerBank initial
  have hf : Function.Injective producerBank := Fin.castLE_injective (by decide)
  have hx : ExecWithin (w + 2) prepare initial x (Catalogue.cost n (D m) p + 26) := hb'.rename hf
  have xr (j : Fin 64) : x.regs (producerBank j) = b.regs j := hf.extend_apply _ _ j
  have cursor : Cursor n (D m) g p V (x.comap producerBank) := by
    simpa only [x, Data.comap_extend hf] using
      (⟨bn, bD, bp, bB, bH, bK, bd, bo.trans (by rw [hout.2.2.2.1, ← bK]),
        bt.trans (by rw [hout.2.2.2.2.1, ← bK, ← bH]), bs, b1, b3, bL, bR⟩ :
        Cursor n (D m) g p V b)
  have hmem : Set.EqOn x.mem reference.mem (Set.Iio (reference.regs Instances.output)) :=
    fun q (hq : q < a.regs Instances.output) =>
      (bmem (by simpa only [bo, Set.mem_Iio] using hq)).trans
        (ite_eq_left (by omega : q < a.regs Instances.heap)).symm
  obtain ⟨y, hy, yf, ys, yiff, yw, frame, _⟩ := exec_traverse values hlen hD hg hp hN hv hW
    reference x reference_out cursor ((xr _).trans bz) (by rw [xr, xr]; exact bh) hmem heap
  have domination := streamingCharge_le_timeBound
    (lt_of_lt_of_le (by omega : 0 < D m) hDn) values canonical reference
    (Nat.ne_of_gt hp0) reference_out
  refine ⟨reference, reference_out, y, (hx.seq hy).mono (by dsimp only [V] at domination ⊢; omega),
    yf, ys, yiff, yw, fun q hq => ?_⟩
  have houtside : q < reference.regs Instances.output ∨
      reference.regs Instances.output + (6 + 2 * (n * D m)) +
        CallableProduct.windowSize n (n * n) ≤ q := by
    change q < a.regs Instances.output ∨ a.regs Instances.output + _ + _ ≤ q
    rcases hq with hh | hh
    · have := hout.2.2.2.1
      exact Or.inl (by omega)
    · change a.regs Instances.heap + _ ≤ q at hh
      exact Or.inr (by omega)
  exact (frame q houtside).trans (bframe q (by
    rw [bo]
    rcases hq with hh | hh
    · exact Or.inl hh
    · change a.regs Instances.heap + _ ≤ q at hh
      exact Or.inr (by omega)))

end Cslib.Algorithms.WordRAM.ExactTriangle.StreamingFixedPrime
