/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifArc
import CslibFrontier.Foundations.Data.List.RowMajor
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkFieldBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePieceAssembly
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePayloadLevel

/-!
# Admitting a shrinking-level tape directly from the numbered graph

The first register bank builds the physical motif descriptors from graph arrays and incoming
widths. The second scans those descriptors together with the raw guesses. Its verdict recognizes
the indexed children even when the expansion is empty.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable

namespace NativePieceTable

open ShrinkVertexStep

/-- The ordered old wires and the A/B offset column written immediately after them. -/
structure PieceImage {K : Type} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) (desc : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The ordered wires fit below the descriptor base. -/
  before : arcCount n j r ≤ desc
  /-- The preceding table lists the ordered wires. -/
  ordered : ∀ (v : Fin (bundleCount n j r)) (k : Fin (bundleStride j)),
    mem (desc - arcCount n j r + (v.val * bundleStride j + k.val)) =
      (step.orderedAt v k).val.val
  /-- Each first word is the preceding total of AB demand widths in its bundle. -/
  offsets : ∀ b (i : Fin (3 * Geometry.quarter (2 ^ j))),
    let O := relativeBundleOrder step.geometry
    let a := desc + (bundleNumber n j r b).val * (4 * (3 * Geometry.quarter (2 ^ j))) + 4 * i.val
    mem a = ∑ t : Fin i.val, O.demandAt (step.inputNetwork N).width
      (O.motifOrder (b, ⟨t.val, t.isLt.trans i.isLt⟩)) .ab

/-- Preserve the ordered wires and offsets through a write beyond the descriptor region. -/
theorem PieceImage.congr_prefix {K : Type} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {step : ShrinkVertexStep A B} {N : A.Network K} {desc : ℕ} {mem next : ℕ → ℕ}
    (image : PieceImage step N desc mem)
    (keep : ∀ k < desc + bundleCount n j r * (3 * Geometry.quarter (2 ^ j)) * 4, next k = mem k) :
    PieceImage step N desc next := by
  refine ⟨image.before, ?_, ?_⟩
  · intro v k
    have bound := Nat.mul_le_mul_right (bundleStride j) v.isLt
    rw [Nat.succ_mul, bundle_table_size n j r] at bound
    exact (keep _ (by have := image.before; omega)).trans (image.ordered v k)
  · intro b i
    dsimp only
    let v := bundleNumber n j r b
    let p := 3 * Geometry.quarter (2 ^ j)
    have bound := Nat.mul_le_mul_right (4 * p) v.isLt
    rw [Nat.succ_mul] at bound
    have size : bundleCount n j r * (4 * p) = bundleCount n j r * p * 4 := by ring
    rw [size] at bound
    change next (desc + v.val * (4 * p) + 4 * i.val) = _
    have within : desc + v.val * (4 * p) + 4 * i.val < desc + bundleCount n j r * p * 4 := by
      have inner : i.val < p := i.isLt
      omega
    exact (keep _ within).trans (image.offsets b i)

end NativePieceTable

namespace NativeGraphAdmission

open WordRAM SixPartyLayout ShrinkVertexStep

/-- Initialize the admission bank from eleven public arguments. Before register 38 the
truncated subtraction repeats the first argument in unused registers. -/
def regs {K : Type} (S : ShrinkGrid K) (m : ℕ) (T : NativePayloadLevel.Tables) : Fin 53 → ℕ :=
  fun k => if h : k.val - 38 < 11 then
    NativePayloadLevel.arguments S m T ⟨k.val - 38, h⟩ else 0

/-- Both demand widths stored in each physical four-word motif descriptor. -/
structure DemandImage {m : ℕ} (value : Fin m → Demand → ℕ) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The second word stores the AB demand. -/
  ab : ∀ i, mem (base + i.val * 4 + 1) = value i .ab
  /-- The fourth word stores the CD demand. -/
  cd : ∀ i, mem (base + i.val * 4 + 3) = value i .cd

/-- Keep both demand columns when a subsequent stage preserves the descriptor prefix. -/
theorem DemandImage.congr_prefix {m : ℕ} {value : Fin m → Demand → ℕ}
    {base : ℕ} {mem next : ℕ → ℕ} (image : DemandImage value base mem)
    (keep : ∀ a < base + m * 4, next a = mem a) : DemandImage value base next := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact (keep _ (by omega)).trans (image.ab i)
  · exact (keep _ (by omega)).trans (image.cd i)

/-- The admission bit is the decoder verdict. The output also retains the demand widths,
source arc numbers, ordering and offsets needed to construct the chosen child. -/
def Builder (k C : ℕ) (program : Code .exact ((NativeOrdered.Registers k + 23) + 53)) : Prop :=
  ∀ {K I : Type} (S : ShrinkGrid K) {n j r out w base wb R guesses shapes : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (T : Tables) (step : ShrinkVertexStep A B) (N : A.Network K) (mem : ℕ → ℕ),
      let src := arcCount n j r
      let bundles := bundleCount n j r
      let q := Geometry.quarter (2 ^ j)
      let m := bundles * (3 * q)
      let dst := base + 2 * src + bundles + 2 * src + src + src
      let L : NativePayloadLevel.Tables := ⟨dst, guesses, shapes, dst + m * 4⟩
      ∀ (idx : S.GuessIndex m I),
      (∀ t, idx.demand t = (relativeBundleOrder step.geometry).demandAt
        (step.inputNetwork N).width (step.motifAt t)) →
      (∀ z, Fits w (mem z)) → T.Allocated n (2 ^ j) base → T.Holds step mem →
      wb + src ≤ base → (∀ e : Fin src, mem (wb + e.val) = N.width ((arcNumber n _ _).symm e)) →
      (∀ e, N.width e ≤ R) → Fits w (q * R) → Fits w (2 ^ shrinkBits j r) →
      guesses + m * 8 ≤ base →
      shapes + (S.resolution + 1) * (S.resolution + 1) ≤ base →
      NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes mem →
      0 < S.power →
      Fits w (L.widths + m * 8) →
      (let W := (R + 1) * S.fieldFactor
       let D := 4 * R ^ 2
       Fits w (31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D) ∧
         Fits w (80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance)) →
      let words (i : Fin m) (c : Fin 8) := mem (guesses + i.val * 8 + c.val)
      ∃ y, ExecWithin w program
          (Data.banks (NativePieceTable.initial k T n j r base wb mem) (regs S m L)) y
          (C * (src + bundles + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
            (bundles * (8 * q + 25 * (3 * q) + 17) + 8) + (216 * m + 7)) ∧
        y.regs (Fin.natAdd _ NativePayloadLevel.result) =
          ((PayloadCodec.ofIndex idx).read words).isSome.toNat ∧
        (∀ (i : Fin m) (c : Fin 8), let u := gridCopies (idx.demand i) S.resolution S.power
          y.mem (L.widths + i.val * 8 + c.val) = u * S.power +
            if words i c ≤ u * (S.shape (idx.direction i)).bound then words i c else 0) ∧
        (∀ t : Fin m, y.mem (dst + t.val * 4 + 2) =
          (arcNumber n _ _ (step.motifArc (step.motifAt t))).val) ∧
        DemandImage idx.demand dst y.mem ∧
        NativePieceTable.PieceImage step N dst y.mem ∧
        ∀ z < base, y.mem z = mem z


/-- One fixed machine builds the descriptors, tests the guesses and returns the acceptance
bit in its last register bank. It computes widths with out-of-rectangle words replaced by
zero. On acceptance these are the announced widths. -/
theorem exists_deciding_builder : ∃ (k C : ℕ)
    (p : Code .exact ((NativeOrdered.Registers k + 23) + 53)),
    Builder k C p := by
  obtain ⟨k, C, p, build⟩ := NativePieceTable.exists_builder
  refine ⟨k, C, p.followedBy NativePayloadLevel.code, ?_⟩
  intro K I S n j r out w base wb R guesses shapes A B T step N mem src bundles q m dst L
    idx demands fit alloc graph before widths bounded mass lanes guessEnd shapeEnd
    shape powPos room budget words
  have baseLe : base ≤ dst := by dsimp [dst]; omega
  have dEnd : dst + m * 4 = dst + bundles * (4 * (3 * q)) := by dsimp [m]; ring
  have fitsDesc := room.of_le (show dst + bundles * (4 * (3 * q)) ≤ L.widths + m * 8 by
    rw [← dEnd]; exact Nat.le_add_right ..)
  obtain ⟨x, first, frame, ordered, pieces⟩ :=
    build T step N mem fit alloc graph before widths bounded mass lanes fitsDesc
  let x' : Data 53 := ⟨regs S m L, x.mem⟩
  have args (j : Fin 11) : x'.regs (NativePayloadLevel.arg j) =
      NativePayloadLevel.arguments S m L j := by
    simp [x', regs, NativePayloadLevel.arg, j.isLt]
  have rows (t : Fin m) : let a := L.descriptors + t.val * 4
      x'.mem (a + 1) = idx.demand t .ab ∧ x'.mem (a + 3) = idx.demand t .cd ∧
        x'.mem (a + 2) = (arcNumber n _ _ (step.motifArc (step.motifAt t))).val := by
    rw [demands]
    exact step.motifDescriptor_read ((relativeBundleOrder step.geometry).demandAt
      (step.inputNetwork N).width) x.mem dst (fun b i => (pieces b i).2) t
  have readWords (i : Fin m) (c : Fin 8) :
      x'.mem (L.guesses + i.val * 8 + c.val) = words i c := by
    apply frame
    have := i.isLt
    have := c.isLt
    change guesses + i.val * 8 + c.val < base
    omega
  have grid : NativeGridAdmission.Holds S.resolution
      (fun z => (S.shape z).bound) shapes x'.mem := by
    intro z
    apply (frame _ ?_).trans (shape z)
    exact (Nat.add_lt_add_left (List.mul_add_lt_sq (z .ab).isLt (z .cd).isLt) _).trans_le shapeEnd
  have oldBound (i : Fin m) (e) : idx.demand i e ≤ R := by
    rw [demands]
    exact (relativeBundleOrder step.geometry).demandAt_le _ (fun a => bounded _) _ e
  obtain ⟨lf, rf⟩ := budget
  have factor : 0 < S.fieldFactor := powPos.trans_le (Nat.le_add_right _ _)
  have bound : Fits w (82 * (R + 1) ^ 2) := lf.of_le <|
    (Nat.mul_le_mul_left 82 (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (R + 1) factor) 2)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 31) S.rate.den_pos)).trans
        (Nat.le_add_right _ _))
  have big : Fits w 8 := bound.of_le <|
    (by decide : 8 ≤ 82).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have df : Fits w (4 * R ^ 2) := bound.of_le <|
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have scan := NativePayloadLevel.exec idx L x' args
    (fun t => ⟨(rows t).1, (rows t).2.1⟩) grid powPos
    (le_refl _) (guessEnd.trans (baseLe.trans (Nat.le_add_right ..)))
    (shapeEnd.trans (baseLe.trans (Nat.le_add_right ..))) room big
    (NativePayloadLevel.rowFits_of_width_bound idx oldBound df lf rf)
  obtain ⟨y, second, yes, vals, preserved⟩ := scan
  obtain ⟨z, run, high⟩ := first.followedBy second rfl
  have same : z.mem = y.mem := congrArg Data.mem high
  have keep (a : ℕ) (ha : a < dst + m * 4) : z.mem a = x.mem a :=
    (congrFun same a).trans (preserved a (.inl ha))
  refine ⟨z, run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show z.regs (Fin.natAdd _ NativePayloadLevel.result) = y.regs NativePayloadLevel.result
      from congrArg (fun u => u.regs NativePayloadLevel.result) high]
    simpa only [readWords] using yes
  · intro i c
    exact (congrFun same _).trans (by simpa only [readWords] using vals i c)
  · intro t
    exact (keep _ (by omega)).trans (rows t).2.2
  · exact DemandImage.congr_prefix ⟨fun t => (rows t).1, fun t => (rows t).2.1⟩ keep
  · have values : NativePieceTable.PieceImage step N dst x.mem := by
      refine ⟨?_, ?_, fun b i => (pieces b i).1⟩
      · change src ≤ dst
        dsimp only [dst]
        omega
      · intro v k
        change x.mem (dst - src + (v.val * bundleStride j + k.val)) = _
        have tableEq : dst - src = base + 2 * src + bundles + 2 * src + src := by
          unfold dst
          omega
        rw [tableEq]
        exact ordered v k
    exact values.congr_prefix keep
  · intro a ha
    exact (keep a (ha.trans_le (baseLe.trans (Nat.le_add_right ..)))).trans (frame _ ha)

end NativeGraphAdmission

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
