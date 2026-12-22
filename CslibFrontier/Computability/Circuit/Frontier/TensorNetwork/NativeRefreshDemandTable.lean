/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshDemandOrder
import CslibFrontier.Computability.WordRAM.RecordScan
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Tactic.Fits

/-!
# Write the old-width rows for native refresh admission

The first pass places each old width in its source region. The second reads the same width and
uses its routed dart to place it in the destination region. Both passes use the original forward
route table. Each region then has a contiguous demand row for the guarded score scan.
The theorem `exec` specifies `code` from `initial` and bounds its running time.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeDemandTable

open WordRAM ShrinkVertexStep PlacementTable PortRefresh

private abbrev idx : Fin 19 := 0
private abbrev stop : Fin 19 := 1
private abbrev arcs : Fin 19 := 2
private abbrev ports : Fin 19 := 3
private abbrev lanes : Fin 19 := 4
private abbrev widths : Fin 19 := 5
private abbrev routes : Fin 19 := 6
private abbrev dest : Fin 19 := 7
private abbrev one : Fin 19 := 8
private abbrev two : Fin 19 := 9
private abbrev dart : Fin 19 := 10
private abbrev side : Fin 19 := 11
private abbrev word : Fin 19 := 12
private abbrev val : Fin 19 := 13
private abbrev pos : Fin 19 := 14
private abbrev slot : Fin 19 := 15
private abbrev port : Fin 19 := 16
private abbrev ptr : Fin 19 := 17
private abbrev suffix : Fin 19 := 18

private def readSource : Code .exact 19 := ram_exact[
  dart ← idx % arcs; side ← idx / arcs; ptr ← widths + dart; val ← *ptr;
  if side < one then [word ← dart] else [ptr ← routes + dart; word ← *ptr]]

private def writeTie : Code .exact 19 := ram_exact[
  pos ← word / ports; port ← word % ports; suffix ← pos % lanes; pos ← pos / lanes;
  slot ← pos % ports; pos ← pos / ports; pos ← pos * lanes; pos ← pos + suffix;
  pos ← pos * two; pos ← pos + side; pos ← pos * ports; pos ← pos + port;
  pos ← pos * ports; pos ← pos + slot; ptr ← dest + pos; *ptr ← val; idx ← idx + one]

private def visit : Code .exact 19 := .seq readSource writeTie

/-- Visit the source and target of each numbered dart in two successive passes. -/
def code : Code .exact 19 := .loop (.lt idx stop) visit

/-- Register values for the two passes over the graph. -/
@[expose] def initial (n p r widthBase routeBase target : ℕ) (mem : ℕ → ℕ) : Data 19 :=
  let A := n * 2 ^ p * 2 ^ (p + r)
  ⟨![0, 2 * A, A, 2 ^ p, 2 ^ r, widthBase, routeBase, target, 1, 2,
    0, 0, 0, 0, 0, 0, 0, 0, 0], mem⟩

private theorem emit {w p r target j q d bit width : ℕ} (x : Data 19)
    (hp : x.regs ports = 2 ^ p) (hs : x.regs lanes = 2 ^ r) (hd : x.regs dest = target)
    (h₂ : x.regs two = 2) (h₁ : x.regs one = 1) (hv : x.regs val = width)
    (hw : x.regs word = d) (hb : x.regs side = bit) (hj : x.regs idx = j)
    (eq : demandCell p r bit d = q) (room : Fits w (target + q)) (wordFit : Fits w d)
    (inc : Fits w (j + 1)) :
    ∃ y, ExecWithin w writeTie x y 17 ∧ y.regs idx = j + 1 ∧
      y.mem = Function.update x.mem (target + q) width := by
  let P := 2 ^ p
  let S := 2 ^ r
  let v := d / P / S / P
  let g := d / P % S
  let l := d / P / S % P
  let b := d % P
  let reg := v * S + g
  let row := reg * 2 + bit
  let col := row * P + b
  have endEq : col * P + l = q := eq
  have colP : col * P ≤ q := (Nat.le_add_right ..).trans_eq endEq
  have colLe : col ≤ q := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans colP
  have rowP : row * P ≤ q := (Nat.le_add_right ..).trans colLe
  have rowLe : row ≤ q := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans rowP
  have reg2 : reg * 2 ≤ q := (Nat.le_add_right ..).trans rowLe
  have regLe : reg ≤ q := (Nat.le_mul_of_pos_right _ Nat.two_pos).trans reg2
  have dpLe := Nat.div_le_self d P
  have dsLe := Nat.div_le_self (d / P) S
  have dvLe := Nat.div_le_self (d / P / S) P
  wram_exec [writeTie, hp, hs, hd, h₂, h₁, hv, hw, hb, hj, endEq, v, S, P, g, l, b, reg, row, col]
  exact ⟨rfl, rfl⟩

variable {n p r : ℕ} {K : Type}

/-- Construct all two-sided demand rows from the same width and route tapes as the refresh. -/
theorem exec (L : Level n (2 ^ p) (p + r)) (N : L.Network K) (widthBase routeBase target : ℕ)
    (mem : ℕ → ℕ) {w : ℕ}
    (widthAt : ∀ e, mem (widthBase + (arcNumber _ _ _ e).val) = N.width e)
    (routeAt : ∀ e, mem (routeBase + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (L.route e)).val)
    (widthEnd : widthBase + n * 2 ^ p * 2 ^ (p + r) ≤ target)
    (routeEnd : routeBase + n * 2 ^ p * 2 ^ (p + r) ≤ target)
    (room : Fits w (target + 2 * (n * 2 ^ p * 2 ^ (p + r)))) :
    ∃ y, ExecWithin w code (initial n p r widthBase routeBase target mem) y
      (27 * (2 * (n * 2 ^ p * 2 ^ (p + r))) + 2) ∧
      (∀ region tie, y.mem (target + (demandTargets n p r (region, tie)).val) =
        (plan L N).blockWidth region tie) ∧
      ∀ z, z < target ∨ target + 2 * (n * 2 ^ p * 2 ^ (p + r)) ≤ z → y.mem z = mem z := by
  let A := n * 2 ^ p * 2 ^ (p + r)
  let ord := arcNumber n (2 ^ p) (p + r)
  let src := demandSources n p r
  let perm := demandPermutation L
  let start := initial n p r widthBase routeBase target mem
  let cfg (x : Data 19) := ∀ k : Fin 19, 0 < k.val ∧ k.val < 10 → x.regs k = start.regs k
  let value (i : Fin (2 * A)) := N.width (src.symm i).2
  obtain ⟨y, run, _, _, written, frame⟩ := ExecWithin.loop_scatterWords (ticks := 25)
    visit idx stop start target perm value cfg (fun _ _ => rfl) rfl
    (fun _ h => h stop (by decide)) (by
      intro i x cur layout before
      have low (a : ℕ) (ha : a < target) := before a (.inl ha)
      let t := (src.symm i).1
      let e := (src.symm i).2
      let a := (ord e).val
      have num : a = i.val % A := congrArg Fin.val (ord.apply_symm_apply _)
      have bit : t.val = i.val / A := rfl
      let selected := if t.val = 0 then a else mem (routeBase + a)
      have cell : demandCell p r t.val selected = (perm i).val := by
        simpa only [selected, num, bit] using
          (demandPermutation_read L i (fun d => mem (routeBase + d)) routeAt).symm
      have arg (k : Fin 19) (hk : 0 < k.val ∧ k.val < 10 := by decide) := layout k hk
      have q := (ord e).isLt
      have wlow : widthBase + a < target := by change a < A at q; omega
      have rlow : routeBase + a < target := by change a < A at q; omega
      have selectedFit : Fits w selected := by
        dsimp only [selected]
        split
        · fits
        · have := (ord (L.route e)).isLt
          rw [show mem (routeBase + a) = (ord (L.route e)).val from routeAt e]
          fits
      obtain ⟨z, read, s, b, wordAt, old⟩ : ∃ z, ExecWithin w readSource x z 8 ∧
          z.mem = x.mem ∧ z.regs side = t.val ∧ z.regs word = selected ∧
          z.regs val = value i := by
        wram_exec [readSource, cur, show x.regs arcs = A from arg arcs,
          show x.regs widths = widthBase from arg widths,
          show x.regs routes = routeBase from arg routes,
          show x.regs one = 1 from arg one, ← num, ← bit,
          (low _ wlow).trans (widthAt e), low _ rlow]
        · exact ⟨rfl, rfl, (ite_eq_left (Nat.lt_one_iff.mp hc)).symm, rfl⟩
        · exact ⟨rfl, rfl, (ite_eq_right (mt Nat.lt_one_iff.mpr hc)).symm, rfl⟩
      have rc (k : Fin 19) (hk : k.val < 10 := by decide) : z.regs k = x.regs k :=
        read.regs_eq (Code.preserves_of_preservesAllPred (P := fun l => l.val < 10)
          (by decide) k hk)
      obtain ⟨u, wr, inc, updated⟩ := emit (w := w) z ((rc ports).trans (arg ports))
        ((rc lanes).trans (arg lanes)) ((rc dest).trans (arg dest)) ((rc two).trans (arg two))
        ((rc one).trans (arg one)) old wordAt b ((rc idx).trans cur) cell
        (room.of_le (Nat.add_le_add_left (perm i).isLt.le target)) selectedFit
        (room.of_le (i.isLt.trans_le (Nat.le_add_left ..)))
      have full := read.seq wr
      exact ⟨u, full, fun k hk => (full.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun l => 0 < l.val ∧ l.val < 10) (by decide) k hk)).trans (layout k hk),
        inc, s ▸ updated⟩)
  refine ⟨y, run, ?_, frame⟩
  intro region tie
  obtain ⟨⟨t, e⟩, eq⟩ := (demandOrder L).surjective (region, tie)
  have image := written (src (t, e))
  have destEq := (demandPermutation_source L t e).trans (congrArg (demandTargets n p r) eq)
  change y.mem (target + (demandPermutation L (src (t, e))).val) = value (src (t, e)) at image
  rw [destEq] at image
  have orig : value (src (t, e)) = N.width e :=
    congrArg (fun a => N.width a.2) (src.symm_apply_apply (t, e))
  exact image.trans (orig.trans (eq ▸ demandOrder_width L N t e).symm)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeDemandTable
