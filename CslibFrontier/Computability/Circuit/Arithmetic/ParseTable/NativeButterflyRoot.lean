/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.UpdateSimp

/-!
# Write the padded butterfly into numbered memory

The first shrinking stage starts from the padded cyclic butterfly
(`BinaryLane.paddedButterflyLevel`), whose arcs carry the widths
`BinaryLane.paddedButterflyWidth`. The native program stores this network as two dense arrays
indexed by arc number (`BinaryLane.ShrinkVertexStep.arcNumber`): the width of each arc, and the
number of the arc it is routed to. This file gives a word-RAM loop that writes both arrays,
padding slots included, from the dimensions alone. The arc number determines the cursor, slot
and lane by Euclidean division. Slot one flips the lane bit of the cursor, every slot moves to
the next cursor and keeps its slot number, and only the two butterfly slots have nonzero width.

## Main definitions

* `BinaryLane.ButterflyRoot.code`: the loop over all numbered arcs.
* `BinaryLane.ButterflyRoot.initial`: its registers, from the dimensions, the port width and
  the two array addresses.

## Main results

* `BinaryLane.ButterflyRoot.exec`: within `26 * (h * d * 2 ^ h) + 2` steps, the loop writes
  the width and the routed arc number of every numbered arc, and keeps the memory below the
  width array.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Routing the rows” (pp. 61–62)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

open WordRAM ShrinkVertexStep

/-- Width of the arc with number `i`: the port width on slots zero and one, and zero on the
padding slots. -/
private def widthWord (lanes d width i : ℕ) := if i / lanes % d < 2 then width else 0

/-- Number of the target of the arc with number `i`. Slot one flips bit number `cursor` of the
lane. Every slot moves to the next cursor and keeps its slot number. -/
private def routeWord (h d i : ℕ) :=
  let lanes := 2 ^ h
  let base := i / lanes
  let cursor := base / d
  let slot := base % d
  let suffix := i % lanes
  let lane := if slot = 1 then suffix ^^^ 2 ^ cursor else suffix
  lane + lanes * (slot + d * ((cursor + 1) % h))

private theorem widthWord_eq {h d : ℕ} (w : ℕ) (a : Arc h d h) :
    widthWord (2 ^ h) d w (arcNumber _ _ _ a).val = paddedButterflyWidth w a := by
  obtain ⟨row, _, _, slot, _⟩ := PlacementTable.Tables.arcNumber_coordinates a.1 a.2
  have hslot : (arcNumber _ _ _ a).val / 2 ^ h % d = a.slot.val :=
    (congrArg (· % d) row).trans slot
  rw [widthWord, hslot]
  rfl

private theorem routeWord_eq {h d : ℕ} (hh : 2 ≤ h) (a : Arc h d h) :
    routeWord h d (arcNumber _ _ _ a).val =
      (arcNumber _ _ _ ((paddedButterflyLevel hh d).route a)).val := by
  obtain ⟨⟨c, slot⟩, g⟩ := a
  obtain ⟨row, hl, hc, hs, _⟩ := PlacementTable.Tables.arcNumber_coordinates (c, slot) g
  let _ : NeZero h := ⟨by omega⟩
  have rotate : (finRotate h c).val = (c.val + 1) % h := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < h)]
  have route : (paddedButterflyLevel hh d).route ((c, slot), g) =
      ((finRotate h c, slot), g + (paddedButterflyLevel hh d).shift (c, slot)) := by
    simp only [Level.route, Equiv.prodShear_apply, paddedButterflyLevel_base, Equiv.coe_addRight]
  simp only [routeWord, row, hs, hc, hl, route]
  change (if slot.val = 1 then (BitString.equivFin h g).val ^^^ 2 ^ c.val
      else (BitString.equivFin h g).val) + 2 ^ h * (slot.val + d * ((c.val + 1) % h)) =
    (BitString.equivFin h (g + (paddedButterflyLevel hh d).shift (c, slot))).val +
      2 ^ h * (slot.val + d * (finRotate h c).val)
  rw [rotate, paddedButterflyLevel_shift]
  by_cases active : slot.val = 1
  · simp only [active, ↓reduceIte, BitString.val_equivFin_add, Equiv.apply_symm_apply]
  · simp only [active, ↓reduceIte, add_zero]

private abbrev ix : Fin 17 := 0
private abbrev count : Fin 17 := 1
private abbrev span : Fin 17 := 2
private abbrev deg : Fin 17 := 3
private abbrev height : Fin 17 := 4
private abbrev widths : Fin 17 := 5
private abbrev routes : Fin 17 := 6
private abbrev width : Fin 17 := 7
private abbrev one : Fin 17 := 8
private abbrev two : Fin 17 := 9
private abbrev zero : Fin 17 := 10
private abbrev dart : Fin 17 := 11
private abbrev slot : Fin 17 := 12
private abbrev vertex : Fin 17 := 13
private abbrev lane : Fin 17 := 14
private abbrev tmp : Fin 17 := 15
private abbrev ptr : Fin 17 := 16

/-- One iteration: store the width and the target number of the arc with number `ix`. -/
private def visit : Code .exact 17 :=
  ram_exact[dart ← ix / span; slot ← dart % deg; ptr ← widths + ix;
    if slot < two then [*ptr ← width] else [*ptr ← zero];
    vertex ← dart / deg; lane ← ix % span;
    if slot = one then [tmp ← one <<< vertex; lane ← lane ^^^ tmp] else [lane ← lane];
    vertex ← vertex + one; vertex ← vertex % height; tmp ← deg * vertex;
    tmp ← slot + tmp; tmp ← span * tmp; tmp ← lane + tmp;
    ptr ← routes + ix; *ptr ← tmp; ix ← ix + one]

/-- Loop over the arc numbers below the arc count and store the width and the target number of
each arc. One program serves all dimensions. -/
def code : Code .exact 17 := .loop (.lt ix count) visit

/-- Registers of `code` for `h` cursors, degree `d`, port width `port`, width array at `wb` and
route array at `rb`. They also hold the arc count `h * d * 2 ^ h`, the lane count `2 ^ h` and the
constants one and two; the counter and the scratch registers start at zero. -/
@[expose] def initial (h d port wb rb : ℕ) (mem : ℕ → ℕ) : Data 17 :=
  ⟨![0, h * d * 2 ^ h, 2 ^ h, d, h, wb, rb, port, 1, 2, 0, 0, 0, 0, 0, 0, 0], mem⟩

/-- One visit of arc number `i` stores its width at `wb + i` and its target number at `rb + i`,
and advances the counter. -/
private theorem visit_exec {h d port wb rb w : ℕ} {z : Data 17}
    (regs : ∀ k : Fin 17, 0 < k.val ∧ k.val < 11 →
      z.regs k = (initial h d port wb rb z.mem).regs k)
    (more : z.regs ix < h * d * 2 ^ h) (separate : wb + h * d * 2 ^ h ≤ rb)
    (room : Fits w (rb + h * d * 2 ^ h)) :
    ∃ y, ExecWithin w visit z y 24 ∧ y.regs ix = z.regs ix + 1 ∧
      y.mem = Function.update (Function.update z.mem (wb + z.regs ix)
        (widthWord (2 ^ h) d port (z.regs ix))) (rb + z.regs ix) (routeWord h d (z.regs ix)) := by
  have arg (k : Fin 17) (hk : 0 < k.val ∧ k.val < 11 := by decide) := regs k hk
  have rl : z.regs span = 2 ^ h := arg span
  have rd : z.regs deg = d := arg deg
  have rh : z.regs height = h := arg height
  have rw₀ : z.regs widths = wb := arg widths
  have rr : z.regs routes = rb := arg routes
  have rp : z.regs width = port := arg width
  have ro : z.regs one = 1 := arg one
  have rt : z.regs two = 2 := arg two
  have rz : z.regs zero = 0 := arg zero
  generalize ri : z.regs ix = i at more ⊢
  let m := h * d * 2 ^ h
  let a := i / 2 ^ h
  let c := a / d
  let s := a % d
  let g := i % 2 ^ h
  let next := (c + 1) % h
  let out := s + d * next
  obtain ⟨hd, pos⟩ := CanonicallyOrderedAdd.mul_pos.1 (Nat.zero_lt_of_lt more)
  obtain ⟨hp, hd⟩ := CanonicallyOrderedAdd.mul_pos.1 hd
  have da : a < h * d := (Nat.div_lt_iff_lt_mul pos).2 more
  have cc : c < h := (Nat.div_lt_iff_lt_mul hd).2 da
  have ss : s < d := Nat.mod_lt _ hd
  have gg : g < 2 ^ h := Nat.mod_lt _ pos
  have nn : next < h := Nat.mod_lt _ hp
  have dest : out < h * d :=
    (Nat.add_mul_lt_mul_of_lt_of_lt ss nn).trans_eq (Nat.mul_comm d h)
  have pack (l : ℕ) (lt : l < 2 ^ h) : l + 2 ^ h * out < m :=
    (Nat.add_mul_lt_mul_of_lt_of_lt lt dest).trans_eq (Nat.mul_comm _ _)
  have mask : 2 ^ c < 2 ^ h := Nat.pow_lt_pow_right Nat.one_lt_two cc
  have xor := Nat.xor_lt_two_pow gg mask
  have cap (j : ℕ) (le : j ≤ m) := room.of_le (le.trans (Nat.le_add_left ..))
  have shifted : 1 <<< c = 2 ^ c := by simp [Nat.shiftLeft_eq]
  have plain := cap _ (pack g gg).le
  have flipped := cap _ (pack _ xor).le
  apply WP.exists_execWithin
  dsimp only [a, c, s, g, next, out] at shifted plain flipped
  by_cases physical : i / 2 ^ h % d < 2 <;> by_cases flip : i / 2 ^ h % d = 1
  all_goals try simp only [flip] at plain flipped
  all_goals
    wram_exec [visit, ri, rl, rd, rh, rw₀, rr, rp, ro, rt, rz,
      shifted, plain, flipped, physical, flip]
    exact ⟨rfl, by simp [Data.set, Data.write, widthWord, routeWord, flip, physical]⟩

/-- In time linear in the padded arc count, `code` writes the width (`paddedButterflyWidth`)
of every arc of the padded butterfly at `wb` plus its arc number, and the number of its routed
target at `rb` plus its arc number. Memory below `wb` is unchanged. -/
theorem exec {h w : ℕ} (hh : 2 ≤ h) (d port wb rb : ℕ) (mem : ℕ → ℕ)
    (separate : wb + h * d * 2 ^ h ≤ rb) (room : Fits w (rb + h * d * 2 ^ h)) :
    ∃ y, ExecWithin w code (initial h d port wb rb mem) y (26 * (h * d * 2 ^ h) + 2) ∧
      (∀ a : Arc h d h, y.mem (wb + (arcNumber _ _ _ a).val) = paddedButterflyWidth port a) ∧
      (∀ a, y.mem (rb + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ ((paddedButterflyLevel hh d).route a)).val) ∧
      ∀ a < wb, y.mem a = mem a := by
  let m := h * d * 2 ^ h
  let x := initial h d port wb rb mem
  let inv (k : ℕ) (z : Data 17) := (∀ r : Fin 17, 0 < r.val ∧ r.val < 11 → z.regs r = x.regs r) ∧
    (∀ i < k, z.mem (wb + i) = widthWord (2 ^ h) d port i ∧
      z.mem (rb + i) = routeWord h d i) ∧ ∀ a < wb, z.mem a = mem a
  have step (z : Data 17) (ok : inv (z.regs ix) z) (more : z.regs ix < m) :
      ∃ y, ExecWithin w visit z y 24 ∧ inv (z.regs ix + 1) y ∧
        y.regs ix = z.regs ix + 1 := by
    obtain ⟨config, saved, framed⟩ := ok
    obtain ⟨y, run, inc, data⟩ := visit_exec config more separate room
    refine ⟨y, run, ⟨fun r hr => (run.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun r => 0 < r.val ∧ r.val < 11) (by decide) r hr)).trans (config r hr),
      fun i hi => ?_, fun a ha => ?_⟩, inc⟩ <;> rw [data]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | rfl
      · update_simp using saved i lt
      · update_simp using ⟨rfl, rfl⟩
    · update_simp using framed a ha
  obtain ⟨y, run, ⟨_, records, frame⟩, _⟩ := ExecWithin.loop_count
    (index := ix) (limit := count) (N := m) (x := x) inv
    (fun _ h => h.1 count (by decide)) step (Nat.zero_le _)
    ⟨fun _ _ => rfl, fun _ lt => (Nat.not_lt_zero _ lt).elim, fun _ _ => rfl⟩
  have got (a : Arc h d h) := records _ (arcNumber _ _ _ a).isLt
  refine ⟨y, ?_, fun a => (got a).1.trans (widthWord_eq port a),
    fun a => (got a).2.trans (routeWord_eq hh a), frame⟩
  change ExecWithin w (.loop (.lt ix count) visit) x y (26 * m + 2)
  simpa only [show x.regs ix = 0 from rfl, Nat.sub_zero, Nat.mul_comm m] using run

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
