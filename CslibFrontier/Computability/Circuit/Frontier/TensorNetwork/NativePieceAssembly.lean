/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePieceTable

/-!
# Constructing physical motif descriptors directly from a shrinking graph

A fixed native program reads the graph arrays and the old arc widths, builds the ordered
bundle lists, and writes the paired AB and CD descriptors. The program and its clock coefficient
are chosen before the graph and widths. The descriptors depend on the numbered
input and can be shared by all choices at that shrinking step.

## Main result

* `exists_builder` gives the four words per motif, the retained ordering and
  preservation of the input memory below the workspace.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieceTable

open WordRAM ShrinkVertexStep

/-- The scanning bank uses five public register arguments. -/
def regs (count table wb q dst : ℕ) : Fin 23 → ℕ :=
  ![0, wb, q, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, count, table, dst, 0, 0, 0]

/-- The graph and old widths occupy the initial memory. The remaining registers give only
public geometry and the base addresses of the allocated regions. -/
def initial (k : ℕ) (T : Tables) (n j r base wb : ℕ) (mem : ℕ → ℕ) :
    Data (NativeOrdered.Registers k + 23) :=
  let src := arcCount n j r
  let count := bundleCount n j r
  let table := base + 2 * src + count + 2 * src + src
  Data.banks (NativeOrdered.initial k T n j r base mem)
    (regs count table wb (Geometry.quarter (2 ^ j)) (table + src))

private theorem descriptorStride_le (j r : ℕ) :
    4 * (3 * Geometry.quarter (2 ^ j)) ≤ 2 ^ shrinkBits j r := by
  let d := 2 ^ j
  have hd : 0 < d := Nat.two_pow_pos _
  have ht : 3 ≤ 2 ^ tagBits d := by
    have h := Nat.mul_le_mul (show 1 ≤ d by omega)
      (show 1 ≤ (d + 1) + (d + 1) ^ 2 by omega)
    have cap := tagBits_capacity d
    rw [Nat.mul_assoc] at cap
    omega
  rw [← Nat.one_mul (2 ^ shrinkBits j r), shrink_positions, Nat.one_mul]
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul (ht.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r)))
    (Nat.mul_div_le _ _)

/-- The shared native program produces every selected motif's AB bit offset, AB width,
original CD ordinal, and CD width. Both the original graph and input widths are framed. -/
theorem exists_builder : ∃ (k C : ℕ) (program : Code .exact (NativeOrdered.Registers k + 23)),
    ∀ {K : Type} {n j r out w base wb W : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (T : Tables) (step : ShrinkVertexStep A B)
      (N : A.Network K) (mem : ℕ → ℕ),
      let src := arcCount n j r
      let count := bundleCount n j r
      let q := Geometry.quarter (2 ^ j)
      let table := base + 2 * src + count + 2 * src + src
      let dst := table + src
      let O := relativeBundleOrder step.geometry
      (∀ z, Fits w (mem z)) → T.Allocated n (2 ^ j) base → T.Holds step mem →
      wb + src ≤ base →
      (∀ e : Fin src, mem (wb + e.val) = N.width ((arcNumber n _ _).symm e)) →
      (∀ e, N.width e ≤ W) → Fits w (q * W) → Fits w (2 ^ shrinkBits j r) →
      Fits w (dst + count * (4 * (3 * q))) →
      ∃ y, ExecWithin w program (initial k T n j r base wb mem) y
          (C * (src + count + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
            (count * (8 * q + 25 * (3 * q) + 17) + 8)) ∧
        (∀ z < base, y.mem z = mem z) ∧
        (∀ (v : Fin count) (k : Fin (bundleStride j)),
          y.mem (table + (v.val * bundleStride j + k.val)) = (step.orderedAt v k).val.val) ∧
        ∀ b (i : Fin (3 * q)),
          let v := bundleNumber n j r b
          let a := dst + v.val * (4 * (3 * q)) + 4 * i.val
          let demand (h : Fin (3 * q)) :=
            O.demandAt (step.inputNetwork N).width (O.motifOrder (b, h))
          y.mem a = ∑ t : Fin i.val, demand ⟨t.val, t.isLt.trans i.isLt⟩ .ab ∧
            y.mem (a + 1) = demand i .ab ∧
            y.mem (a + 2) = (step.orderedAt v ⟨q + i.val, by
              have := i.isLt
              change q + i.val < 4 * q
              omega⟩).val.val ∧
            y.mem (a + 3) = demand i .cd := by
  obtain ⟨k, C, order, build⟩ := NativeOrdered.exists_builder
  refine ⟨k, C, order.followedBy code, ?_⟩
  intro K n j r out w base wb W A B T step N mem src count q table dst O hm alloc graph
    low widths bounded fit span room
  have stride := span.of_le (descriptorStride_le j r)
  have four : Fits w 4 := span.of_le (Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show 2 ≤ shrinkBits j r by have := Nat.two_pow_pos j; unfold shrinkBits; omega))
  have layout : count * (4 * q) = src := bundle_table_size n j r
  have baseLe : base ≤ dst := by dsimp only [dst, table]; omega
  have countLe : count ≤ dst := by dsimp only [dst, table]; omega
  have before := room.of_le (Nat.le_add_right dst _)
  obtain ⟨z, sorted, old, lists⟩ := build T step mem hm alloc graph span before
  let x : Data 23 := ⟨regs count table wb q dst, z.mem⟩
  have stored (v : Fin count) (a : Fin (bundleStride j)) :
      x.mem (table + (v.val * (4 * q) + a.val)) = (step.orderedAt v a).val.val := lists v a
  have inputs (e : Fin src) : x.mem (wb + e.val) = N.width ((arcNumber n _ _).symm e) :=
    (old _ (by have := e.isLt; omega)).trans (widths e)
  have raw (v : Fin count) (h : ℕ) (hh : h < 4 * q) :
      x.mem (table + v.val * (4 * q) + h) < src := by
    rw [Nat.add_assoc, stored v ⟨h, hh⟩]
    exact Fin.isLt _
  have mass (v : Fin count) : Fits w (heavyWidth x.mem wb (table + v.val * (4 * q)) q) := by
    apply fit.of_le
    calc
      _ ≤ ∑ _ : Fin q, W := Finset.sum_le_sum fun i _ => by
        let u : Fin src := ⟨_, raw v i.val (by have := i.isLt; omega)⟩
        exact (inputs u).trans_le (bounded _)
      _ = _ := by simp
  obtain ⟨s, run, words, frame⟩ := exec (count := count) (wb := wb) (q := q)
    (table := table) (dst := dst) x (ls := rfl) (ws := rfl) (nr := rfl)
    (out := rfl) (size := rfl) raw (by rw [layout]) (low.trans baseLe) room (before.of_le countLe)
    stride four mass
  obtain ⟨y, both, high⟩ := sorted.followedBy run rfl
  have same : y.mem = s.mem := congrArg Data.mem high
  refine ⟨y, both, fun h hh => (congrFun same _).trans
    ((frame _ (.inl (hh.trans_le baseLe))).trans (old _ hh)), ?_, ?_⟩
  · intro v k
    have room := Nat.mul_le_mul_right (bundleStride j) v.isLt
    rw [Nat.succ_mul, bundle_table_size n j r] at room
    have beforeTable : table + (v.val * bundleStride j + k.val) < dst := by
      have := k.isLt
      unfold dst
      omega
    exact (congrFun same _).trans ((frame _ (.inl beforeTable)).trans (lists v k))
  · intro b i v a demand
    have physical := step.demandWidths_read N b x.mem table wb (stored v) inputs
    have val (c : Fin 4) := (congrFun same _).trans (words v i c)
    refine ⟨(val 0).trans ((Packing.pieceStart_eq_sum _ _ i).trans ?_),
      (val 1).trans (physical i).1.symm, (val 2).trans ?_, (val 3).trans (physical i).2.symm⟩
    · exact Finset.sum_congr rfl fun t _ => (physical ⟨t.val, t.isLt.trans i.isLt⟩).1.symm
    · change x.mem (table + v.val * (4 * q) + (q + i.val)) = _
      rw [Nat.add_assoc]
      exact stored v ⟨q + i.val, by
        have := i.isLt
        change q + i.val < 4 * q
        omega⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieceTable
