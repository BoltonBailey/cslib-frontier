/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshRegionMaximum
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactLog
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Scan the old numbered wires for refresh region maxima

A physical row of the old graph supplies a width and a numbered route.
The scan folds the width into both incident maxima with two fixed-cost visits.
The theorem `exec` proves that `code` computes each maximum from a zeroed output array.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeRegionScan

open WordRAM ShrinkVertexStep NativeIndexedPayload

/-- Physical bases of the two incoming numbered tapes and the fresh maximum tape. -/
structure Arrays where
  /-- Base of the old width array. -/
  width : ℕ
  /-- Base of the old routing array. -/
  route : ℕ
  /-- Base of the output array, initially zero. -/
  maxima : ℕ

/-- The immutable graph tapes lie below the maximum tape. -/
structure Layout (T : Arrays) (arcs : ℕ) : Prop where
  /-- The width array precedes the output. -/
  width : T.width + arcs ≤ T.maxima
  /-- The routing array precedes the output. -/
  route : T.route + arcs ≤ T.maxima

private abbrev cursor : Fin 15 := 0
private abbrev stop : Fin 15 := 1
private abbrev widths : Fin 15 := 2
private abbrev routes : Fin 15 := 3
private abbrev output : Fin 15 := 4
private abbrev ports : Fin 15 := 5
private abbrev suffixes : Fin 15 := 6
private abbrev one : Fin 15 := 7
private abbrev ptr : Fin 15 := 8
private abbrev widthWord : Fin 15 := 9
private abbrev arrivalWord : Fin 15 := 10
private abbrev scaled : Fin 15 := 11
private abbrev suffixWord : Fin 15 := 12
private abbrev region : Fin 15 := 13
private abbrev previous : Fin 15 := 14

private def readRow : Code .exact 15 := ram_exact[
  ptr ← widths + cursor; widthWord ← *ptr; ptr ← routes + cursor; arrivalWord ← *ptr]

private def readCounter (word : Fin 15) : Code .exact 15 := ram_exact[
  scaled ← word / ports; suffixWord ← scaled % suffixes;
  region ← scaled / suffixes; region ← region / ports;
  region ← region * suffixes; region ← region + suffixWord;
  ptr ← output + region; previous ← *ptr]

private def bump (word : Fin 15) : Code .exact 15 :=
  .seq (readCounter word) (.seq (ExactLog.maxCode previous previous widthWord)
    (.op (.store ptr previous)))

private def visit : Code .exact 15 :=
  .seq readRow (.seq (bump cursor) (.seq (bump arrivalWord)
    (.op (.exactBin .add cursor cursor one))))

/-- The same bounded register bank scans both endpoint orientations. -/
def code : Code .exact 15 := .loop (.lt cursor stop) visit

/-- The scan starts at row zero on the old numbered tapes. -/
@[expose] def initial (T : Arrays) (n p r : ℕ) (mem : ℕ → ℕ) : Data 15 :=
  ⟨![0, n * 2 ^ p * 2 ^ (p + r), T.width, T.route, T.maxima, 2 ^ p, 2 ^ r, 1,
    0, 0, 0, 0, 0, 0, 0], mem⟩

/-- Update one region accumulator with the current width. -/
private def changeMax (mem : ℕ → ℕ) (address width : ℕ) : ℕ → ℕ :=
  Function.update mem address (max (mem address) width)

private theorem changeMax_at (mem : ℕ → ℕ) (a b width : ℕ) :
    changeMax mem a width b = max (mem b) (if a = b then width else 0) := by
  by_cases h : a = b <;> simp [changeMax, h, eq_comm]

private theorem bump_preserves :
    ∀ (word k : Fin 15),
      (k.val ≤ 7 ∨ k = widthWord ∨ k = arrivalWord) → (bump word).Preserves k :=
  fun word => Code.preserves_of_preservesAllPred
    (P := fun k => k.val ≤ 7 ∨ k = widthWord ∨ k = arrivalWord) (by
      revert word
      decide)

private theorem bump_exec {w n p r : ℕ} {word : Fin 15} (x : Data 15)
    (base : ℕ) (hword : x.regs word < n * 2 ^ p * 2 ^ (p + r))
    (atBase : x.regs output = base) (atP : x.regs ports = 2 ^ p)
    (atR : x.regs suffixes = 2 ^ r) (room : Fits w (base + n * 2 ^ r))
    (wordRoom : Fits w (x.regs word)) :
    ∃ y, ExecWithin w (bump word) x y 12 ∧
      y.mem = changeMax x.mem (base + regionWord p r (x.regs word)) (x.regs widthWord) ∧
      ∀ k : Fin 15, (k.val ≤ 7 ∨ k = widthWord ∨ k = arrivalWord) → y.regs k = x.regs k := by
  have addrFit : Fits w (base + regionWord p r (x.regs word)) :=
    room.of_le (Nat.add_le_add_left (regionWord_lt hword).le _)
  have offFit : Fits w (regionWord p r (x.regs word)) := addrFit.of_le (Nat.le_add_left ..)
  have mulFit : Fits w (x.regs word / 2 ^ p / 2 ^ r / 2 ^ p * 2 ^ r) :=
    offFit.of_le (Nat.le_add_right ..)
  suffices ∃ y, ExecWithin w (bump word) x y 12 ∧
      y.mem = changeMax x.mem (base + regionWord p r (x.regs word)) (x.regs widthWord) from
    let ⟨y, run, memEq⟩ := this
    ⟨y, run, memEq, fun k hk => run.regs_eq (bump_preserves word k hk)⟩
  wram_exec [bump, readCounter, atBase, atP, atR, (Nat.two_pow_pos p).ne',
    (Nat.two_pow_pos r).ne', wordRoom, regionWord, mulFit, offFit, addrFit]
  · refine WP.of_execWithin (ExactLog.maxCode_exec _ _ _ _).within ?_
    wram_exec
    rfl
  · exact offFit
  · exact addrFit

private def contribution (T : Arrays) (p r : ℕ) (mem : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if regionWord p r i = k ∨ regionWord p r (mem (T.route + i)) = k then mem (T.width + i) else 0

private def prefixMax (T : Arrays) (p r : ℕ) (mem : ℕ → ℕ) (i k : ℕ) : ℕ :=
  (Finset.range i).sup (fun j => contribution T p r mem j k)

private theorem prefixMax_succ (T : Arrays) (p r : ℕ) (mem : ℕ → ℕ) (i k : ℕ) :
    prefixMax T p r mem (i + 1) k = max (prefixMax T p r mem i k) (contribution T p r mem i k) := by
  rw [prefixMax, Finset.range_add_one, Finset.sup_insert]
  exact max_comm ..

variable {n p r : ℕ} {K : Type} {L : Level n (2 ^ p) (p + r)} {N : L.Network K}

private theorem prefixMax_exact (T : Arrays) (mem : ℕ → ℕ)
    (widths : ∀ e, mem (T.width + (arcNumber _ _ _ e).val) = N.width e)
    (routes : ∀ e, mem (T.route + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (L.route e)).val)
    (x : Fin n × BitString r) :
    prefixMax T p r mem (n * 2 ^ p * 2 ^ (p + r)) (regionNumber x.1 x.2).val =
      Finset.univ.sup ((plan L N).blockWidth x) := by
  classical
  let ord := arcNumber n (2 ^ p) (p + r)
  have image : Finset.univ.image (fun e => (ord e).val) =
      Finset.range (n * 2 ^ p * 2 ^ (p + r)) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨e, h⟩ => h ▸ (ord e).isLt,
      fun h => ⟨ord.symm ⟨j, h⟩, congrArg Fin.val (ord.apply_symm_apply _)⟩⟩
  rw [← incidentWidth_sup L N, prefixMax, ← image, Finset.sup_image]
  refine Finset.sup_congr rfl fun e _ => ?_
  dsimp only [ord]
  simp only [Function.comp_apply, contribution, incidentWidth, routes e, widths e, regionWord_arc,
    Fin.val_inj, show ∀ a b : Fin n × BitString r, regionNumber a.1 a.2 =
      regionNumber b.1 b.2 ↔ a = b from fun _ _ => (regionNumber_bijective n r).1.eq_iff]

private theorem visit_exec {w : ℕ} (T : Arrays) (z : Data 15)
    (layout : Layout T (n * 2 ^ p * 2 ^ (p + r))) (room : Fits w (T.maxima + n * 2 ^ r))
    (mem : ℕ → ℕ) (stable : ∀ k : Fin 15, 1 ≤ k.val ∧ k.val ≤ 7 →
      z.regs k = (initial T n p r mem).regs k)
    (frame : ∀ a, a < T.maxima ∨ T.maxima + n * 2 ^ r ≤ a → z.mem a = mem a)
    (go : z.regs cursor < n * 2 ^ p * 2 ^ (p + r))
    (targetLt : mem (T.route + z.regs cursor) < n * 2 ^ p * 2 ^ (p + r)) :
    let i := z.regs cursor
    let width := mem (T.width + i)
    let target := mem (T.route + i)
    ∃ y, ExecWithin w visit z y 29 ∧ y.regs cursor = i + 1 ∧
      y.mem = changeMax (changeMax z.mem (T.maxima + regionWord p r i) width)
        (T.maxima + regionWord p r target) width := by
  intro i width target
  have arg (k : Fin 15) (hk : 1 ≤ k.val ∧ k.val ≤ 7 := by decide) := stable k hk
  have arcs_le := (Nat.le_add_left ..).trans layout.route
  have fit (k : ℕ) (hk : k ≤ T.maxima + n * 2 ^ r) := room.of_le hk
  have widthEnd := layout.width
  have routeEnd := layout.route
  have readW : z.mem (T.width + i) = width := frame _ (.inl (by omega))
  have readR : z.mem (T.route + i) = target := frame _ (.inl (by omega))
  obtain ⟨a, raw, aMem, aWidth, aTarget⟩ : ∃ a, ExecWithin w readRow z a 4 ∧
      a.mem = z.mem ∧ a.regs widthWord = width ∧ a.regs arrivalWord = target := by
    wram_exec [readRow, show z.regs cursor = i from rfl,
      show z.regs widths = T.width from arg widths, show z.regs routes = T.route from arg routes,
      readW, readR, fit (T.width + i) (by omega),
      fit (T.route + i) (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  have aSt (k : Fin 15) (hk : k.val ≤ 7 := by decide) : a.regs k = z.regs k :=
    raw.regs_eq (Code.preserves_of_preservesAllPred (P := fun k => k.val ≤ 7) (by decide) k hk)
  obtain ⟨b, outRun, bMem, bSt⟩ := bump_exec (word := cursor) a T.maxima
    ((aSt cursor).symm ▸ go) ((aSt output).trans (arg output)) ((aSt ports).trans (arg ports))
    ((aSt suffixes).trans (arg suffixes)) room ((aSt cursor).symm ▸ fit i (by omega))
  have bTarget := (bSt arrivalWord (by decide)).trans aTarget
  obtain ⟨c, inRun, cMem, cSt⟩ := bump_exec (word := arrivalWord) b T.maxima
    (bTarget.symm ▸ targetLt) ((bSt output (by decide)).trans ((aSt output).trans (arg output)))
    ((bSt ports (by decide)).trans ((aSt ports).trans (arg ports)))
    ((bSt suffixes (by decide)).trans ((aSt suffixes).trans (arg suffixes)))
    room (bTarget.symm ▸ fit target (targetLt.le.trans (arcs_le.trans (Nat.le_add_right ..))))
  obtain ⟨y, next, yRow, yMem⟩ :
      ∃ y, ExecWithin w (.op (.exactBin .add cursor cursor one)) c y 1 ∧
        y.regs cursor = i + 1 ∧ y.mem = c.mem := by
    have cCur : c.regs cursor = i :=
      (cSt cursor (by decide)).trans ((bSt cursor (by decide)).trans (aSt cursor))
    have cOne : c.regs one = 1 :=
      (cSt one (by decide)).trans ((bSt one (by decide)).trans ((aSt one).trans (arg one)))
    wram_exec [cCur, cOne, fit (i + 1) (by omega)]
    exact ⟨rfl, rfl⟩
  have run : ExecWithin w visit z y 29 := raw.seq (outRun.seq (inRun.seq next))
  have saved : y.mem = changeMax (changeMax z.mem (T.maxima + regionWord p r i) width)
      (T.maxima + regionWord p r target) width := by
    rw [yMem, cMem, bMem, aMem, aSt cursor, aWidth, bTarget, bSt widthWord (by decide), aWidth]
  exact ⟨y, run, yRow, saved⟩

/-- Read the actual numbered graph once, accumulating its exact refresh region maxima. -/
theorem exec {w : ℕ} (T : Arrays) (mem : ℕ → ℕ)
    (oldWidths : ∀ e, mem (T.width + (arcNumber _ _ _ e).val) = N.width e)
    (oldRoutes : ∀ e, mem (T.route + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (L.route e)).val)
    (layout : Layout T (n * 2 ^ p * 2 ^ (p + r))) (room : Fits w (T.maxima + n * 2 ^ r))
    (zero : ∀ k < n * 2 ^ r, mem (T.maxima + k) = 0) :
    ∃ y, ExecWithin w code (initial T n p r mem) y (31 * (n * 2 ^ p * 2 ^ (p + r)) + 2) ∧
      (∀ v g, y.mem (T.maxima + regionNumber v g) =
        Finset.univ.sup ((plan L N).blockWidth (v, g))) ∧
      ∀ a, a < T.maxima ∨ T.maxima + n * 2 ^ r ≤ a → y.mem a = mem a := by
  let arcs := n * 2 ^ p * 2 ^ (p + r)
  let blocks := n * 2 ^ r
  let x := initial T n p r mem
  let I (j : ℕ) (z : Data 15) := (∀ k : Fin 15, 1 ≤ k.val ∧ k.val ≤ 7 → z.regs k = x.regs k) ∧
    (∀ k < blocks, z.mem (T.maxima + k) = prefixMax T p r mem j k) ∧
    ∀ a, a < T.maxima ∨ T.maxima + blocks ≤ a → z.mem a = mem a
  have visitRun (z : Data 15) (valid : I (z.regs cursor) z) (go : z.regs cursor < arcs) :
      ∃ y, ExecWithin w visit z y 29 ∧ I (z.regs cursor + 1) y ∧
        y.regs cursor = z.regs cursor + 1 := by
    obtain ⟨stable, entries, frame⟩ := valid
    let i : Fin arcs := ⟨z.regs cursor, go⟩
    let ord := arcNumber n (2 ^ p) (p + r)
    let target := mem (T.route + i)
    let width := mem (T.width + i)
    have targetLt : target < arcs := by
      have read := oldRoutes (ord.symm i)
      rw [ord.apply_symm_apply] at read
      change mem (T.route + i.val) < arcs
      rw [read]
      exact (ord (L.route (ord.symm i))).isLt
    obtain ⟨y, run, yRow, saved⟩ := visit_exec T z layout room mem stable frame go targetLt
    change y.mem = changeMax (changeMax z.mem (T.maxima + regionWord p r i.val) width)
      (T.maxima + regionWord p r target) width at saved
    refine ⟨y, run, ⟨fun k hk => (run.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 1 ≤ k.val ∧ k.val ≤ 7) (by decide) k hk)).trans (stable k hk),
      fun k hk => ?_, fun a out => ?_⟩, yRow⟩
    · rw [prefixMax_succ, saved, changeMax_at, changeMax_at, entries k hk]
      by_cases hs : regionWord p r i.val = k <;> by_cases ht : regionWord p r target = k <;>
        simp [contribution, target, width, hs, ht, i]
    · have sLt : regionWord p r i.val < blocks := regionWord_lt i.isLt
      have tLt : regionWord p r target < blocks := regionWord_lt targetLt
      rw [saved, changeMax, changeMax, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact frame a out
  obtain ⟨y, run, ⟨_, entries, frame⟩, _⟩ :=
    ExecWithin.loop_count (N := arcs) (index := cursor) (limit := stop) (x := x) I
      (fun _ hz => hz.1 stop (by decide)) visitRun (Nat.zero_le _)
      ⟨fun _ _ => rfl, fun k hk => by simpa [x, initial, prefixMax] using zero k hk, fun _ _ => rfl⟩
  refine ⟨y, ?_, fun v g => ?_, frame⟩
  · change ExecWithin w (.loop (.lt cursor stop) visit) x y _
    simpa only [show x.regs cursor = 0 from rfl, Nat.sub_zero, Nat.mul_comm arcs] using run
  · rw [entries _ (regionNumber v g).isLt]
    exact prefixMax_exact T mem oldWidths oldRoutes (v, g)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeRegionScan
