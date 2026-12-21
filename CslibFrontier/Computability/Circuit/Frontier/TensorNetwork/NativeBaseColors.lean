/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTagScan
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeFreeLabel
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Computing shrinking base colors from incident neighbors

The input holds one row of neighbor indices per base in the given incidence
order. Each visit gathers the already assigned colors of earlier neighbors,
using zero for the current or a later neighbor. The same scratch row is reused at every
vertex. The least free color is then written in base order.

## Main results

* `exec` computes `greedyColor` on an exact WordRAM and preserves memory outside
  the output table and the scratch row. It handles loops and parallel edges.
  Proper coloring also requires looplessness, as in `greedyColor_proper`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativeBaseColors

open WordRAM

/-- Base addresses of the incidence rows, output colors and reusable scratch row. -/
structure Arrays where
  /-- First cell of the row-major neighbor table. -/
  arcs : ℕ
  /-- First cell of the output color table. -/
  colors : ℕ
  /-- Start of the temporary row. -/
  scratch : ℕ

/-- Bounds and separation for the three arrays. -/
structure Space (A : Arrays) (n d w : ℕ) : Prop where
  /-- All neighbor entries precede the output. -/
  incidenceEnd : A.arcs + n * d ≤ A.colors
  /-- All color entries precede scratch memory. -/
  colorEnd : A.colors + n ≤ A.scratch
  /-- The end of the scratch row fits in a word. -/
  room : Fits w (A.scratch + d)

-- A tightly packed allocation with the first row at address zero.
private example (n d w : ℕ) (room : Fits w (n * d + n + d)) :
    Space ⟨0, n * d, n * d + n⟩ n d w := ⟨by simp, le_rfl, room⟩

private abbrev freeBase : Fin 17 := 0
private abbrev arcs : Fin 17 := 7
private abbrev labels : Fin 17 := 8
private abbrev scratch : Fin 17 := 9
private abbrev cursor : Fin 17 := 10
private abbrev count : Fin 17 := 11
private abbrev degree : Fin 17 := 12
private abbrev one : Fin 17 := 13
private abbrev row : Fin 17 := 14
private abbrev addr : Fin 17 := 15
private abbrev word : Fin 17 := 16

private def prepare : Code .exact 17 :=
  ram_exact[row ← cursor * degree; row ← arcs + row; freeBase ← scratch]

private def gatherOne (i : ℕ) : Code .exact 17 :=
  ram_exact[⟪.op (.const addr i)⟫; word ← row + addr; word ← *word;
    if word < cursor then [word ← labels + word; word ← *word] else [word ← #0];
    addr ← scratch + addr; *addr ← word]

private def gather : ℕ → Code .exact 17
  | 0 => .op (.copy addr addr)
  | k + 1 => .seq (gather k) (gatherOne k)

private abbrev bank : Fin 10 → Fin 17 := ![0, 1, 2, 3, 4, 5, 6, cursor, labels, one]

private def visit (d : ℕ) : Code .exact 17 :=
  .seq prepare (.seq (gather d) ((NativeFreeLabel.store (d + 1) d).rename bank))

/-- The fixed-degree base-order loop, independent of the number of vertices. -/
def code (d : ℕ) : Code .exact 17 := .loop (.lt cursor count) (visit d)

/-- Initial caller registers. Only the graph addresses and dimensions are supplied. -/
@[expose] def initial (A : Arrays) (n d : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  ⟨![0, 0, 0, 0, 0, 0, 0, A.arcs, A.colors, A.scratch, 0, n, d, 1, 0, 0, 0], mem⟩

private structure Config (A : Arrays) (n d : ℕ) (x : Data 17) : Prop where
  arcs : x.regs NativeBaseColors.arcs = A.arcs
  labels : x.regs NativeBaseColors.labels = A.colors
  scratch : x.regs NativeBaseColors.scratch = A.scratch
  count : x.regs NativeBaseColors.count = n
  degree : x.regs NativeBaseColors.degree = d
  one : x.regs NativeBaseColors.one = 1

/-- The row-gathering temporaries are disjoint from the fixed configuration. -/
private theorem transport_config {A : Arrays} {n d : ℕ} {x y : Data 17} (cfg : Config A n d x)
    (keep : ∀ i : Fin 17, i ≠ addr → i ≠ word →
      y.regs i = x.regs i) : Config A n d y :=
  ⟨(keep arcs (by decide) (by decide)).trans cfg.arcs,
    (keep labels (by decide) (by decide)).trans cfg.labels,
    (keep scratch (by decide) (by decide)).trans cfg.scratch,
    (keep count (by decide) (by decide)).trans cfg.count,
    (keep degree (by decide) (by decide)).trans cfg.degree,
    (keep one (by decide) (by decide)).trans cfg.one⟩

private theorem nextAddress {A : Arrays} {n d w : ℕ} (space : Space A n d w)
    (v : Fin n) {i : ℕ} (hi : i < d) : A.arcs + v.val * d + i < A.colors := by
  have bound : v.val * d + i < n * d :=
    Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt v.isLt hi
  have := space.incidenceEnd
  omega

private def prior (mem : ℕ → ℕ) (A : Arrays) (v neighbor : ℕ) : ℕ :=
  if neighbor < v then mem (A.colors + neighbor) else 0

private theorem one_exec {A : Arrays} {n d w : ℕ} (space : Space A n d w) (v : Fin n)
    (x : Data 17) (cfg : Config A n d x) (idx : x.regs cursor = v.val)
    (hrow : x.regs row = A.arcs + v.val * d) {i : ℕ} (hi : i < d) :
    ∃ y, ExecWithin w (gatherOne i) x y 8 ∧
      (∀ r : Fin 17, r ≠ addr → r ≠ word → y.regs r = x.regs r) ∧
      y.mem = Function.update x.mem (A.scratch + i)
        (prior x.mem A v.val (x.mem (A.arcs + v.val * d + i))) := by
  let neighbor := x.mem (A.arcs + v.val * d + i)
  have far := nextAddress space v hi
  have labelsEnd := space.colorEnd
  have room := space.room
  apply WP.exists_execWithin
  by_cases earlier : neighbor < v.val
  all_goals
    wram_exec [gatherOne, idx, cfg.labels, cfg.scratch, hrow, earlier, fits_zero w]
    refine ⟨fun r ha hw => ?_, ?_⟩
    · wram_simp [ha, hw]
    · unfold neighbor at earlier
      simp [prior, earlier]

private theorem gather_exec {A : Arrays} {n d w : ℕ} (space : Space A n d w) (v : Fin n)
    (x : Data 17) (cfg : Config A n d x) (idx : x.regs cursor = v.val)
    (hrow : x.regs row = A.arcs + v.val * d) (k : ℕ) (hk : k ≤ d) :
    ∃ y, ExecWithin w (gather k) x y (8 * k + 1) ∧
      (∀ r : Fin 17, r ≠ addr → r ≠ word → y.regs r = x.regs r) ∧
      (∀ i < k, y.mem (A.scratch + i) =
        prior x.mem A v.val (x.mem (A.arcs + v.val * d + i))) ∧
      ∀ z, ¬(A.scratch ≤ z ∧ z < A.scratch + k) → y.mem z = x.mem z := by
  induction k with
  | zero =>
    exact ⟨x, ExecWithin.copy_self, fun _ _ _ => rfl, fun _ h => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨a, run, frame, old, outside⟩ := ih (by omega)
    have atReg (r : Fin 17) (h : r ≠ addr := by decide) (h' : r ≠ word := by decide) :=
      frame r h h'
    have ca : Config A n d a :=
      transport_config cfg frame
    obtain ⟨y, test, keep, mem⟩ := one_exec space v a ca ((atReg cursor).trans idx)
      ((atReg row).trans hrow) (i := k) hk
    have same : prior a.mem A v.val (a.mem (A.arcs + v.val * d + k)) =
        prior x.mem A v.val (x.mem (A.arcs + v.val * d + k)) := by
      have far := nextAddress space v hk
      have co := space.colorEnd
      rw [outside _ (by omega)]
      unfold prior
      split
      · exact outside _ (by omega)
      · rfl
    rw [same] at mem
    exact ⟨y, (run.seq test).mono (by omega),
      fun r ha hw => (keep r ha hw).trans (frame r ha hw),
      prefix_write_step old outside mem⟩

section

variable {D : Type*} [Fintype D] {n : ℕ} (G : RotationMap (Fin n) D)
    (slots : Fin (Fintype.card D) ≃ D)

/-- Neighbor indices in base-major order, with the fixed numbering of incident slots. -/
@[expose] def Holds (A : Arrays) (mem : ℕ → ℕ) : Prop :=
  ∀ v i, mem (A.arcs + v.val * Fintype.card D + i.val) = (G.neighbor v (slots i)).val

private theorem visit_exec {A : Arrays} {w : ℕ} (space : Space A n (Fintype.card D) w)
    (x : Data 17) (cfg : Config A n (Fintype.card D) x) (v : Fin n)
    (idx : x.regs cursor = v.val) (table : Holds G slots A x.mem)
    (earlier : ∀ u < v, x.mem (A.colors + u.val) = (greedyColor G u).val) :
    let d := Fintype.card D
    ∃ y, ExecWithin w (visit d) x y (8 * d + (6 * d + 4) * (d + 1) + 10) ∧
      Config A n d y ∧ y.regs cursor = v.val + 1 ∧
      y.mem (A.colors + v.val) = (greedyColor G v).val ∧
      ∀ z, z ≠ A.colors + v.val → z < A.scratch ∨ A.scratch + d ≤ z → y.mem z = x.mem z := by
  intro d
  let a := ((x.set row (v.val * d)).set row (A.arcs + v.val * d)).set freeBase A.scratch
  have ⟨ae, ce, room⟩ := space
  change A.arcs + n * d ≤ A.colors at ae
  have product := Nat.mul_le_mul_right d v.isLt.le
  have prep : ExecWithin w prepare x a 3 := by
    apply WP.execWithin
    wram_exec [prepare, cfg.arcs, cfg.degree, cfg.scratch, idx]
    rfl
  have cfgA : Config A n d a := ⟨cfg.arcs, cfg.labels, cfg.scratch, cfg.count, cfg.degree, cfg.one⟩
  obtain ⟨b, rb, keep, stored, outside⟩ :=
    gather_exec space v a cfgA idx (by wram_simp [a, d]) d le_rfl
  have address : (b.comap bank).regs 0 = A.scratch :=
    (keep freeBase (by decide) (by decide)).trans (by wram_simp [a])
  let before (u : Fin n) := if u < v then greedyColor G u else 0
  have gathered (i : Fin d) :
      b.mem (A.scratch + i.val) = (before (G.neighbor v (slots i))).val := by
    rw [stored i.val i.isLt]
    change prior x.mem A v.val (x.mem (A.arcs + v.val * d + i.val)) = _
    rw [table v i]
    by_cases h : G.neighbor v (slots i) < v
    · simpa [prior, before, h, ← Fin.lt_def] using earlier _ h
    · simp [prior, before, h]
  have source (t : Fin (d + 1)) : t ∈ colorForbidden G v before ↔
      ∃ i < d, b.mem (A.scratch + i) = t.val := by
    simp only [colorForbidden, Finset.mem_image, Finset.mem_univ, true_and]
    rw [← slots.exists_congr_right]
    simpa [Fin.exists_iff] using
      (show _ ↔ ∃ i : Fin d, b.mem (A.scratch + i.val) = t.val from
        exists_congr fun i => (Fin.val_inj.symm.trans (by rw [gathered])))
  have cfgB := transport_config cfgA keep
  have atVertex : b.regs cursor = v.val := (keep cursor (by decide) (by decide)).trans idx
  have inj : Function.Injective bank := by decide
  obtain ⟨y, run, ⟨inc, off, unit, hm⟩, frame⟩ := ExecWithin.rename_post inj
    (NativeFreeLabel.store_exec (OrderIso.refl (Fin (d + 1))) (fun _ => 0)
      (colorForbidden G) (colorForbidden_card G) v (b.comap bank) address atVertex
      cfgB.labels cfgB.one room (by fits) (room.of_le (by omega)) (room.of_le (by omega)) source)
  change y.mem = Function.update b.mem (A.colors + v.val) (greedyColor G v).val at hm
  refine ⟨y, (prep.seq (rb.seq run)).mono ?_,
    ⟨(frame arcs (by decide)).trans cfgB.arcs, off,
      (frame scratch (by decide)).trans cfgB.scratch,
      (frame count (by decide)).trans cfgB.count, (frame degree (by decide)).trans cfgB.degree,
      unit⟩, inc, ?_, fun z h hz => ?_⟩
  · dsimp only [d]
    omega
  · rw [hm, Function.update_self]
  · rw [hm, Function.update_of_ne h]
    exact outside z (by omega)

/-- A complete native base-order sweep constructs the greedy base colors from
the physical neighbor rows. Only the output colors and one degree-sized temporary
row may change. Its time per vertex depends only on the fixed incidence degree. -/
theorem exec {A : Arrays} {w : ℕ} (space : Space A n (Fintype.card D) w) (mem : ℕ → ℕ)
    (table : Holds G slots A mem) :
    let d := Fintype.card D
    ∃ y, ExecWithin w (code d) (initial A n d mem) y
        (n * (8 * d + (6 * d + 4) * (d + 1) + 12) + 2) ∧
      (∀ v, y.mem (A.colors + v.val) = (greedyColor G v).val) ∧
      ∀ z, (z < A.colors ∨ A.colors + n ≤ z) → (z < A.scratch ∨ A.scratch + d ≤ z) →
        y.mem z = mem z := by
  intro d
  let inv (j : ℕ) (x : Data 17) := Config A n d x ∧ Holds G slots A x.mem ∧
    (∀ v : Fin n, v.val < j → x.mem (A.colors + v.val) = (greedyColor G v).val) ∧
    ∀ z, (z < A.colors ∨ A.colors + n ≤ z) → (z < A.scratch ∨ A.scratch + d ≤ z) →
      x.mem z = mem z
  have start : inv 0 (initial A n d mem) := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    table, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ => rfl⟩
  have body (x : Data 17) (valid : inv (x.regs cursor) x) (go : x.regs cursor < n) :
      ∃ y, ExecWithin w (visit d) x y (8 * d + (6 * d + 4) * (d + 1) + 10) ∧
        inv (x.regs cursor + 1) y ∧ y.regs cursor = x.regs cursor + 1 := by
    obtain ⟨cfg, incident, previous, frame⟩ := valid
    let v : Fin n := ⟨x.regs cursor, go⟩
    obtain ⟨y, run, cy, idx, saved, unchanged⟩ := visit_exec G slots space x cfg v rfl incident
      (fun u hu => previous u hu)
    have ce := space.colorEnd
    refine ⟨y, run, ⟨cy, fun u i => ?_, fun u hu => ?_, fun z hz hs => ?_⟩, idx⟩
    · have far := nextAddress space u i.isLt
      rw [unchanged _ (by omega) (.inl (by omega))]
      exact incident u i
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with lt | he
      · change u.val < v.val at lt
        rw [unchanged _ (by omega) (.inl (by omega))]
        exact previous u lt
      · exact (show u = v from Fin.ext he).symm ▸ saved
    · exact (unchanged z (by omega) hs).trans (frame z hz hs)
  obtain ⟨y, run, ⟨_, _, colors, frame⟩, _⟩ := ExecWithin.loop_count (index := cursor)
    (limit := count) inv (fun _ h => h.1.count) body (x := initial A n d mem) (Nat.zero_le n) start
  exact ⟨y, run, fun v => colors v v.isLt, frame⟩

end

end Cslib.Circuits.Frontier.ShrinkPacking.NativeBaseColors
