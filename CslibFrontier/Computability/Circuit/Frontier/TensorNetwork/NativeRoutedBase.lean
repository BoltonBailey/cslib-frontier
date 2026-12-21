/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRoutedBaseGraph
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# A native pass for the next shrinking level's graph

For every base dart, read the routed dart of its zero lane. Write its target vertex
and shift at the source ordinal and its source ordinal at the inverse address.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeRoutedBase

open WordRAM ShrinkVertexStep

private abbrev ix : Fin 14 := 0
private abbrev count : Fin 14 := 1
private abbrev span : Fin 14 := 2
private abbrev deg : Fin 14 := 3
private abbrev route : Fin 14 := 4
private abbrev targetBase : Fin 14 := 5
private abbrev shiftBase : Fin 14 := 6
private abbrev inverseBase : Fin 14 := 7
private abbrev one : Fin 14 := 8
private abbrev ptr : Fin 14 := 9
private abbrev dart : Fin 14 := 10
private abbrev dest : Fin 14 := 11
private abbrev shift : Fin 14 := 12
private abbrev vertex : Fin 14 := 13

private def visit : Code .exact 14 :=
  ram_exact[ptr ← ix * span; ptr ← route + ptr; dart ← *ptr; dest ← dart / span;
    shift ← dart % span; vertex ← dest / deg; ptr ← targetBase + ix; *ptr ← vertex;
    ptr ← shiftBase + ix; *ptr ← shift; ptr ← inverseBase + dest; *ptr ← ix; ix ← ix + one]

/-- Fixed pass building all three base graph arrays from the zero lane of each dart. -/
def code : Code .exact 14 := .loop (.lt ix count) visit

/-- Addresses, base dart count, lane count and degree of the next shrinking level. -/
@[expose] def initial (T : Arrays) (routeBase len lanes degree : ℕ) (mem : ℕ → ℕ) : Data 14 :=
  ⟨![0, len, lanes, degree, routeBase, T.targets, T.shifts, T.inverse, 1, 0, 0, 0, 0, 0], mem⟩

/-- One run constructs all the graph rows consumed by the existing coloring and offset passes.
The clock is linear in the number of base darts, independent of the width of each lane fiber. -/
theorem exec {n j r w routeBase : ℕ} (B : Level n (2 ^ j) (shrinkBits j r)) (T : Arrays)
    (mem : ℕ → ℕ)
    (routes : ∀ i : Fin (n * 2 ^ j), mem (routeBase + i.val * 2 ^ shrinkBits j r) =
      B.routedZero i)
    (routeEnd : routeBase + n * 2 ^ j * 2 ^ shrinkBits j r ≤ T.targets)
    (targetEnd : T.targets + n * 2 ^ j ≤ T.shifts)
    (shiftEnd : T.shifts + n * 2 ^ j ≤ T.inverse) (room : Fits w (T.inverse + n * 2 ^ j)) :
    ∃ y, ExecWithin w code (initial T routeBase (n * 2 ^ j) (2 ^ shrinkBits j r) (2 ^ j) mem) y
        (15 * (n * 2 ^ j) + 2) ∧ Graph B T y.mem ∧
      ∀ k, k < T.targets ∨ T.inverse + n * 2 ^ j ≤ k → y.mem k = mem k := by
  let l := 2 ^ shrinkBits j r
  let d := 2 ^ j
  let m := n * d
  let x := initial T routeBase m l d mem
  let cfg (z : Data 14) := ∀ k : Fin 14, 0 < k.val ∧ k.val < 9 → z.regs k = x.regs k
  let row (memory : ℕ → ℕ) (i : Fin m) := memory (T.targets + i.val) = B.routedZero i / l / d ∧
    memory (T.shifts + i.val) = B.routedZero i % l ∧ memory (T.inverse + (B.baseOrd i).val) = i.val
  let outside (k : ℕ) := k < T.targets ∨ T.inverse + m ≤ k
  let inv (j : ℕ) (z : Data 14) := cfg z ∧
    (∀ i : Fin m, i.val < j → row z.mem i) ∧ ∀ k, outside k → z.mem k = mem k
  change T.targets + m ≤ T.shifts at targetEnd
  change T.shifts + m ≤ T.inverse at shiftEnd
  change routeBase + m * l ≤ T.targets at routeEnd
  have start : inv (x.regs ix) x := ⟨fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ => rfl⟩
  have advance (z : Data 14) (ok : inv (z.regs ix) z) (more : z.regs ix < m) :
      ∃ y, ExecWithin w visit z y 13 ∧ inv (z.regs ix + 1) y ∧ y.regs ix = z.regs ix + 1 := by
    obtain ⟨layout, saved, frame⟩ := ok
    let i : Fin m := ⟨z.regs ix, more⟩
    have cur : z.regs ix = i.val := rfl
    have lp : 0 < l := Nat.two_pow_pos _
    have dp : 0 < d := Nat.two_pow_pos _
    have inner : i.val * l < m * l := Nat.mul_lt_mul_of_pos_right i.isLt lp
    have read : z.mem (routeBase + i.val * l) = B.routedZero i := by
      rw [frame _ (Or.inl (by omega))]
      exact routes i
    let v := (B.baseOrd i).val
    have vb : v < m := (B.baseOrd i).isLt
    have decode : B.routedZero i / l = v := (B.routedZero_decode i).1
    have cap (k) (hk : k ≤ T.inverse + m) := room.of_le hk
    have targetFit := cap (v / d) ((Nat.div_le_self ..).trans (by omega))
    have shiftFit := cap (B.routedZero i % l) (by
      have less := Nat.mod_lt (B.routedZero i) lp
      have oneBlock := Nat.le_mul_of_pos_left l (Nat.zero_lt_of_lt i.isLt)
      omega)
    let update := Function.update (Function.update (Function.update z.mem
      (T.targets + i.val) (v / d)) (T.shifts + i.val) (B.routedZero i % l))
      (T.inverse + v) i.val
    obtain ⟨y, run, next, data⟩ : ∃ y, ExecWithin w visit z y 13 ∧ y.regs ix = i.val + 1 ∧
        y.mem = update := by
      apply WP.exists_execWithin
      unfold cfg at layout
      wram_exec [visit, cur, layout, x, initial, Matrix.cons_val, span, deg, route, targetBase,
        shiftBase, inverseBase, one, cap, read, decode, targetFit, shiftFit, lp, dp]
      exact ⟨rfl, rfl⟩
    have sep (t : Fin m) : T.targets + t.val < T.shifts ∧ T.shifts + t.val < T.inverse := by
      have := t.isLt; omega
    have other (k : ℕ) (a : k ≠ T.targets + i.val) (b : k ≠ T.shifts + i.val)
        (c : k ≠ T.inverse + v) : y.mem k = z.mem k := by
      simp only [data, update, Function.update_of_ne a, Function.update_of_ne b,
        Function.update_of_ne c]
    refine ⟨y, run, ⟨fun k hk => (run.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 0 < k.val ∧ k.val < 9) (by decide) k hk)).trans (layout k hk),
      ?_, ?_⟩, next⟩
    · intro t lt
      have ti := t.isLt
      have splits := sep t
      have splits' := sep i
      by_cases same : t = i
      · subst t
        dsimp only [row]
        rw [decode, data]
        change update (T.targets + i.val) = v / d ∧ update (T.shifts + i.val) = B.routedZero i % l ∧
          update (T.inverse + v) = i.val
        simp only [update, Function.update_self, Function.update_of_ne
          (show T.targets + i.val ≠ T.inverse + v by omega), Function.update_of_ne
          (show T.targets + i.val ≠ T.shifts + i.val by omega), Function.update_of_ne
          (show T.shifts + i.val ≠ T.inverse + v by omega), and_self]
      · have ne : t.val ≠ i.val := fun eq => same (Fin.ext eq)
        have distinct : (B.baseOrd t).val ≠ v := fun eq => same ((B.baseOrd).injective (Fin.ext eq))
        have old := saved t (by change t.val < i.val; omega)
        dsimp only [row] at old ⊢
        rw [other _ (by omega) (by omega) (by omega),
          other (T.shifts + t.val) (by omega) (by omega) (by omega),
          other (T.inverse + (B.baseOrd t).val) (by omega) (by omega) (by omega)]
        exact old
    · intro k h
      have sizes := sep i
      have bounds := i.isLt
      change k < T.targets ∨ T.inverse + m ≤ k at h
      exact (other k (by omega) (by omega) (by omega)).trans (frame k h)
  obtain ⟨y, ex, ⟨_, records, frame⟩, _⟩ := ExecWithin.loop_count
    (index := ix) (limit := count) (N := m) (x := x) inv
    (fun _ ok => ok.1 count (by decide)) advance (Nat.zero_le _) start
  have atRow (i : Fin m) := records i i.isLt
  refine ⟨y, ?_,
    graph_of_routedZero B T _ (fun i => (atRow i).1) (fun i => (atRow i).2.1)
      (fun i => (atRow i).2.2), frame⟩
  change ExecWithin w (.loop (.lt ix count) visit) x y (15 * m + 2)
  simpa only [show x.regs ix = 0 from rfl, Nat.sub_zero, Nat.mul_comm m] using ex

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeRoutedBase
