/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRegisterBuilder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkWord

/-!
# Compact registers for the hidden word of a shrinking step

A compact shrinking leaf computes the layout of the hidden word of a shrinking step
(`BinaryLane.ShrinkVertexStep.hiddenWord`) with a register program of `Recipe.CompactReg`
instructions, rather than reading it from a table indexed by the widths. At an output position
`v` the hidden word holds the half-wires of the old tensors over `v`, owner by owner, followed by
the private supply words absorbed at `v`. The emitters below read the widths of input arcs from
registers `inReg` and the selected payload words from registers `payReg`, and append registers
for the widths and offsets of these fields. Each emitter has a `_prefix` and a `_length` lemma
(it only appends, and appends a fixed number of registers), a `_bounded` lemma (its instructions
satisfy `CompactReg.Bounded`) and a `_sound` lemma (its registers hold the intended values when
those values fit under the register cap).

## Main definitions

* `BinaryLane.ShrinkVertexStep.motifAbArc`: the input arcs of the AB bundle of a motif. The CD
  wire of a motif is main's `BinaryLane.ShrinkVertexStep.motifArc`.
* `BinaryLane.ShrinkVertexStep.ownerHalfArc`: the input arc of a half-wire of the fiber.
* `BinaryLane.ShrinkVertexStep.emitMotifBatch`: for a family of motifs, the total width of each
  AB bundle, its AB demand and its grid copy count.
* `BinaryLane.ShrinkVertexStep.emitShrinkFiberRegs`: the fiber width, the offset of each
  half-wire and a zero register.
* `BinaryLane.ShrinkVertexStep.emitShrinkPrivRegs`: the width and offset of each private word
  and the width of the whole hidden word.

## Main results

* `BinaryLane.ShrinkVertexStep.emitMotifBatch_sound`: the batch holds the AB totals, the AB
  demands and the grid copy counts.
* `BinaryLane.ShrinkVertexStep.emitShrinkFiberRegs_sound`: the registers hold the fiber width,
  zero and every half-wire offset.
* `BinaryLane.ShrinkVertexStep.emitShrinkPrivRegs_sound`: the registers hold every private
  width and offset and the hidden width `fiberWidth + privateWidth`.
-/

@[expose] public section

open Cslib.ForMathlib.Fin (balancedBlockSize balancedBlockSize_le_of_le_mul)

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Recipe Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-! ### Motif arcs and their width bounds -/

/-- The numbered input arc corresponding to thick AB component `i` of motif `m`. -/
def motifAbArc (m : step.geometry.Motif) (i : Fin (quarter (2 ^ j))) :
    Arc n (2 ^ j) (shrinkBits j r) :=
  let O := relativeBundleOrder step.geometry
  step.inputNumbering.edges.symm (O.abArc (O.motifOrder.symm m).1 i)

private theorem demandAt_ab_eq {K : Type*} (N : A.Network K) (m : step.geometry.Motif) :
    (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .ab =
      balancedBlockSize
        (∑ i : Fin (quarter (2 ^ j)), N.width (step.motifAbArc m i))
        (3 * quarter (2 ^ j)) ((relativeBundleOrder step.geometry).motifOrder.symm m).2 := rfl

/-- The CD demand of motif `m` is the width of its input arc `motifArc m`. -/
theorem demandAt_cd_eq {K : Type*} (N : A.Network K) (m : step.geometry.Motif) :
    (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .cd =
      N.width (step.motifArc m) :=
  congrArg (fun a => N.width (step.inputNumbering.edges.symm a))
    (congrArg Subtype.val ((relativeBundleOrder step.geometry).motifOrder.apply_symm_apply m))

/-- `quarter (2 ^ j)`, the number of AB arcs of a motif (see `motifAbArc`), is at least `2`. -/
theorem two_le_quarter (j : ℕ) : 2 ≤ quarter (2 ^ j) := by
  have h1 := Nat.one_le_two_pow (n := j)
  have h8 : 2 ^ 3 ≤ 2 ^ (2 * 2 ^ j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hm := Nat.le_mul_of_pos_right (2 ^ (2 * 2 ^ j + 1)) h1
  unfold quarter
  omega

/-- A supply width of a packed term on the grid is the grid copy count of its motif times the base
power plus the selected payload word. -/
theorem term_width_eq_grid {K : Type*} [CommSemiring K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (m : step.geometry.Motif) (e : Supply) :
    term.width m e =
      gridCopies ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m)
        S.resolution S.power * S.power + ((grid.choice m).val e).val := by
  rw [grid.width_eq m, AdmittedPayload.width]
  exact congrArg (fun O : step.geometry.BundleOrder =>
    gridCopies (O.demandAt (step.inputNetwork N).width m) S.resolution S.power * S.power +
      ((grid.choice m).val e).val) horder

/-- A supply of a packed term on the grid whose motif has at most `C` grid copies and whose
selected payload word is at most `WordMax` has width at most `C * S.power + WordMax`. -/
theorem term_width_le {K : Type*} [CommSemiring K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    {m : step.geometry.Motif} {e : Supply} {C WordMax : ℕ}
    (hcop : gridCopies ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m)
      S.resolution S.power ≤ C)
    (hword : ((grid.choice m).val e).val ≤ WordMax) :
    term.width m e ≤ C * S.power + WordMax := by
  rw [step.term_width_eq_grid S N term horder grid]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hcop) hword

/-- Bounds, in terms of an arc-width bound `W`, on the three values computed for one motif: the
total width of its AB bundle, its AB demand and its grid copy count. -/
structure MotifBounds {K : Type*} (res power : ℕ) (N : A.Network K)
    (m : step.geometry.Motif) (W : ℕ) : Prop where
  /-- The total width of the AB bundle. -/
  total : (∑ i, N.width (step.motifAbArc m i)) ≤ quarter (2 ^ j) * W
  /-- The AB demand. -/
  ab : (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .ab ≤ W
  /-- The grid copy count. -/
  copies : gridCopies ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m)
    res power ≤ W + 1

/-- `MotifBounds` holds as soon as the arcs of the AB bundle and the CD wire of the motif have
width at most `W`. -/
theorem motifBounds {K : Type*} (res power : ℕ) (N : A.Network K)
    (m : step.geometry.Motif) {W : ℕ}
    (hab : ∀ i, N.width (step.motifAbArc m i) ≤ W) (hcd : N.width (step.motifArc m) ≤ W) :
    step.MotifBounds res power N m W := by
  have htotal : (∑ i, N.width (step.motifAbArc m i)) ≤ quarter (2 ^ j) * W := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hab i)
  have hpart : (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .ab ≤
      W := by
    rw [step.demandAt_ab_eq N m]
    exact balancedBlockSize_le_of_le_mul _
      (htotal.trans (Nat.mul_le_mul_right W (Nat.le_mul_of_pos_left _ (by decide))))
  refine ⟨htotal, hpart, Nat.succ_le_succ ((Nat.div_le_self _ _).trans (max_le hpart ?_))⟩
  rw [step.demandAt_cd_eq N m]
  exact hcd

/-! ### Half-wire arcs of the fiber -/

/-- The input arc corresponding to half-wire `i` of fiber owner `o` at output position `v`. -/
def ownerHalfArc (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) : Arc n (2 ^ j) (shrinkBits j r) :=
  let u := (step.ownerAt v owners o).val
  let d := match finSumFinEquiv.symm i with
    | .inl s => incidentDart u s
    | .inr s => step.geometry.move.symm (incidentDart u s)
  step.inputNumbering.edges.symm d

/-- The width of a half-wire arc of the fiber is its width in the hidden word. -/
theorem width_ownerHalfArc {K : Type} (N : A.Network K)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) :
    N.width (step.ownerHalfArc v owners o i) = step.halfWidth N v owners o i := by
  unfold ownerHalfArc halfWidth Geometry.slotWidth
  cases finSumFinEquiv.symm i <;> rfl

/-! ### Registers of a batch of motifs -/

/-- The registers emitted for a batch of `c` motifs, and the extended program. -/
structure MotifBatchRegs (c : ℕ) where
  /-- The total width of each AB bundle. -/
  abTot : Fin c → ℕ
  /-- The AB demand of each motif. -/
  demAb : Fin c → ℕ
  /-- The grid copy count of each motif. -/
  cop : Fin c → ℕ
  /-- The program after the batch. -/
  prog : List CompactReg

section MotifBatch

variable (res power : ℕ) {c : ℕ} (motif : Fin c → step.geometry.Motif)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (prog : List CompactReg)

/-- Emit the AB total, the AB demand and the grid copy count of each of `c` motifs, in `3 * c`
registers. -/
def emitMotifBatch : MotifBatchRegs c :=
  let r1 := emitFinRegs (fun i : Fin c =>
    .sum (List.ofFn fun k : Fin (quarter (2 ^ j)) => inReg (step.motifAbArc (motif i) k))) prog
  let r2 := emitFinRegs (fun i : Fin c =>
    .balanced (r1.1 i) (3 * quarter (2 ^ j))
      ((relativeBundleOrder step.geometry).motifOrder.symm (motif i)).2.val) r1.2
  let r3 := emitFinRegs (fun i : Fin c =>
    .gridCopies [r2.1 i, inReg (step.motifArc (motif i))] (power * res)) r2.2
  ⟨r1.1, r2.1, r3.1, r3.2⟩

/-- `emitMotifBatch` only appends to the program. -/
theorem emitMotifBatch_prefix :
    prog <+: (step.emitMotifBatch res power motif inReg prog).prog :=
  ((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)

/-- `emitMotifBatch` appends `3 * c` registers. -/
theorem emitMotifBatch_length :
    (step.emitMotifBatch res power motif inReg prog).prog.length = prog.length + 3 * c := by
  unfold emitMotifBatch; simp only [emitFinRegs_length]; ring

/-- The instructions of `emitMotifBatch` are bounded, and so are its register indices. -/
theorem emitMotifBatch_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hab : ∀ i k, inReg (step.motifAbArc (motif i) k) ≤ M)
    (hcd : ∀ i, inReg (step.motifArc (motif i)) ≤ M)
    (hL : quarter (2 ^ j) ≤ L)
    (hM : max (prog.length + 3 * c) (max (3 * quarter (2 ^ j)) (power * res)) ≤ M) :
    let b := step.emitMotifBatch res power motif inReg prog
    (∀ g ∈ b.prog, g.Bounded M L B_bits) ∧
    (∀ i, b.abTot i ≤ M) ∧ (∀ i, b.demAb i ≤ M) ∧ (∀ i, b.cop i ≤ M) := by
  unfold emitMotifBatch
  extract_lets r1 r2 r3
  have hl : r3.2.length ≤ M :=
    (step.emitMotifBatch_length res power motif inReg prog).trans_le (le_of_max_le_left hM)
  obtain ⟨hl, h3_le⟩ := emitFinRegs_le_of_length_le hl
  obtain ⟨hl, h2_le⟩ := emitFinRegs_le_of_length_le hl
  obtain ⟨-, h1_le⟩ := emitFinRegs_le_of_length_le hl
  simp only [max_le_iff] at hM
  obtain ⟨_, hq, hpr⟩ := hM
  refine ⟨?_, h1_le, h2_le, h3_le⟩
  iterate 3 refine emitFinRegs_bounded _ _ ?_ ?_
  exacts [hp, fun i => .sum_ofFn hL fun _ => hab i _, fun i => ⟨h1_le i, hq,
    ((relativeBundleOrder step.geometry).motifOrder.symm (motif i)).2.isLt.le.trans hq⟩,
    fun i => ⟨(two_le_quarter j).trans hL,
      List.forall_mem_cons.2 ⟨h2_le i, List.forall_mem_singleton.2 (hcd i)⟩, hpr⟩]

end MotifBatch

/-- If `inReg` holds the widths of the AB and CD arcs of the motifs, each at most `Wmax`, and
`max (quarter (2 ^ j) * Wmax) (Wmax + 1) ≤ bound`, the batch holds the AB totals, AB demands and
grid copy counts. -/
theorem emitMotifBatch_sound {K : Type*} (res power : ℕ) (N : A.Network K)
    {c : ℕ} (motif : Fin c → step.geometry.Motif)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    {bound Wmax : ℕ} {halo : List Bool} {prog : List CompactReg}
    (hinAb : ∀ i k, RegHolds bound halo prog (inReg (step.motifAbArc (motif i) k))
        (N.width (step.motifAbArc (motif i) k)) ∧
      N.width (step.motifAbArc (motif i) k) ≤ Wmax)
    (hinCd : ∀ i, RegHolds bound halo prog (inReg (step.motifArc (motif i)))
        (N.width (step.motifArc (motif i))) ∧
      N.width (step.motifArc (motif i)) ≤ Wmax)
    (hbd : max (quarter (2 ^ j) * Wmax) (Wmax + 1) ≤ bound) :
    let b := step.emitMotifBatch res power motif inReg prog
    (∀ i, RegHolds bound halo b.prog (b.abTot i)
      (∑ k : Fin (quarter (2 ^ j)), N.width (step.motifAbArc (motif i) k))) ∧
    (∀ i, RegHolds bound halo b.prog (b.demAb i)
      ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width (motif i) .ab)) ∧
    (∀ i, RegHolds bound halo b.prog (b.cop i)
      (gridCopies ((relativeBundleOrder step.geometry).demandAt
        (step.inputNetwork N).width (motif i)) res power)) := by
  have hsize (i) := step.motifBounds res power N (motif i) (fun k => (hinAb i k).2) (hinCd i).2
  rw [max_le_iff] at hbd
  unfold emitMotifBatch
  extract_lets r1 r2 r3
  have hr1 (i) := RegHolds.emitFinRegs_sum_ofFn (fun i k => (hinAb i k).1)
    (fun i => (hsize i).total.trans hbd.1) i
  have hr2 (i) := RegHolds.emitFinRegs_balanced (p := fun _ => 3 * quarter (2 ^ j))
    (idx := fun i => ((relativeBundleOrder step.geometry).motifOrder.symm (motif i)).2.val) hr1 i
  have hcd (i) : RegHolds bound halo r2.2 (inReg (step.motifArc (motif i)))
      ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width (motif i) .cd) := by
    rw [step.demandAt_cd_eq N]
    exact (hinCd i).1.mono ((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..))
  have hr3 (i) := RegHolds.emitFinRegs_gridCopies_pair hr2 hcd
    (fun i => (hsize i).copies.trans hbd.2) i
  exact ⟨fun i => (hr1 i).mono ((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)),
    fun i => (hr2 i).mono (emitFinRegs_prefix ..), hr3⟩

/-- If `inReg` holds the widths of the AB and CD arcs of the motifs, each at most `Wmax`, and, when
`0 < S.power`, `max (quarter (2 ^ j) * Wmax) (Wmax + 1) ≤ bound`, the width of supply `e` of motif
`i` in a packed term on the grid is the copy register of `i` in the batch times `S.power` plus the
selected payload word. -/
theorem term_width_eq_batch {K : Type*} [CommSemiring K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    {c : ℕ} (motif : Fin c → step.geometry.Motif)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    {bound Wmax : ℕ} {halo : List Bool} {prog : List CompactReg}
    (hinAb : ∀ i k, RegHolds bound halo prog (inReg (step.motifAbArc (motif i) k))
        (N.width (step.motifAbArc (motif i) k)) ∧
      N.width (step.motifAbArc (motif i) k) ≤ Wmax)
    (hinCd : ∀ i, RegHolds bound halo prog (inReg (step.motifArc (motif i)))
        (N.width (step.motifArc (motif i))) ∧
      N.width (step.motifArc (motif i)) ≤ Wmax)
    (hbd : 0 < S.power → max (quarter (2 ^ j) * Wmax) (Wmax + 1) ≤ bound)
    (i : Fin c) (e : Supply) :
    term.width (motif i) e =
      (runCompactRegs bound halo
        (step.emitMotifBatch S.resolution S.power motif inReg prog).prog).getD
        ((step.emitMotifBatch S.resolution S.power motif inReg prog).cop i) 0 * S.power +
      ((grid.choice (motif i)).val e).val := by
  rw [step.term_width_eq_grid S N term horder grid]
  -- The copy register only matters when `S.power > 0`; it is multiplied by `0` otherwise.
  rcases Nat.eq_zero_or_pos S.power with h0 | hpos
  · simp [h0]
  rw [((step.emitMotifBatch_sound S.resolution S.power N motif inReg hinAb hinCd
    (hbd hpos)).2.2 i).2]

/-! ### Registers of the fiber -/

/-- The registers emitted for the fiber of `oc` owners with `d + d` half-wires each, and the
extended program. -/
structure ShrinkFiberRegs (oc d : ℕ) where
  /-- The fiber width. -/
  fiberW : ℕ
  /-- The offset of each half-wire, indexed by `finProdFinEquiv`. -/
  halfOff : Fin (oc * (d + d)) → ℕ
  /-- A register holding zero. -/
  zeroR : ℕ
  /-- The program after the fiber registers. -/
  prog : List CompactReg

/-- The number of registers `emitShrinkFiberRegs` appends. -/
def shrinkFiberRegCount (oc j : ℕ) : ℕ :=
  oc + 1 + oc * (2 ^ j + 2 ^ j) + 1

section FiberRegs

variable (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (prog : List CompactReg)

/-- Emit the fiber width, the half-wire offsets and a zero register for the fiber at `v`. The
owner widths, which the fiber width and the offsets sum, come first and are not returned. -/
def emitShrinkFiberRegs : ShrinkFiberRegs oc (2 ^ j) :=
  let r1 := emitFinRegs (fun o : Fin oc =>
    .sum (List.ofFn fun i : Fin (2 ^ j + 2 ^ j) => inReg (step.ownerHalfArc v owners o i))) prog
  let r2 := emitReg r1.2 (.sum (List.ofFn r1.1))
  let r3 := emitFinRegs (fun oi : Fin (oc * (2 ^ j + 2 ^ j)) =>
    let p := finProdFinEquiv.symm oi
    .sum ((List.ofFn fun o' : Fin p.1.val => r1.1 (Fin.castLE p.1.isLt.le o')) ++
      List.ofFn fun i' : Fin p.2.val =>
        inReg (step.ownerHalfArc v owners p.1 (Fin.castLE p.2.isLt.le i')))) r2.2
  let r0 := emitReg r3.2 (.const 0)
  ⟨r2.1, r3.1, r0.1, r0.2⟩

/-- `emitShrinkFiberRegs` only appends to the program. -/
theorem emitShrinkFiberRegs_prefix :
    prog <+: (step.emitShrinkFiberRegs v owners inReg prog).prog :=
  (((emitFinRegs_prefix ..).trans (emitReg_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (emitReg_prefix ..)

/-- `emitShrinkFiberRegs` appends `shrinkFiberRegCount oc j` registers. -/
theorem emitShrinkFiberRegs_length :
    (step.emitShrinkFiberRegs v owners inReg prog).prog.length =
      prog.length + shrinkFiberRegCount oc j := by
  unfold emitShrinkFiberRegs shrinkFiberRegCount
  simp only [emitFinRegs_length, emitReg, List.length_append, List.length_singleton]; ring

/-- The instructions of `emitShrinkFiberRegs` are bounded, and so are its fiber width, half-wire
offset and zero registers. -/
theorem emitShrinkFiberRegs_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hin : ∀ o i, inReg (step.ownerHalfArc v owners o i) ≤ M)
    (hL : max (2 ^ j + 2 ^ j) (oc + (2 ^ j + 2 ^ j) - 2) ≤ L)
    (hM : prog.length + shrinkFiberRegCount oc j ≤ M) :
    let fib := step.emitShrinkFiberRegs v owners inReg prog
    (∀ g ∈ fib.prog, g.Bounded M L B_bits) ∧
    fib.fiberW ≤ M ∧ (∀ oi, fib.halfOff oi ≤ M) ∧ fib.zeroR ≤ M := by
  unfold emitShrinkFiberRegs
  extract_lets r1 r2 r3 r0
  have h0_le : r3.2.length ≤ M := (emitReg_prefix ..).length_le.trans
    ((step.emitShrinkFiberRegs_length v owners inReg prog).trans_le hM)
  obtain ⟨hl2, h3_le⟩ := emitFinRegs_le_of_length_le h0_le
  have h2_le : r1.2.length ≤ M := (emitReg_prefix ..).length_le.trans hl2
  obtain ⟨-, h1_le⟩ := emitFinRegs_le_of_length_le h2_le
  have := Nat.one_le_two_pow (n := j)
  rw [max_le_iff] at hL
  refine ⟨emitReg_bounded (emitFinRegs_bounded _ _ (emitReg_bounded
    (emitFinRegs_bounded _ _ hp fun o => .sum_ofFn (by simpa using hL.1) fun _ => hin o _)
    (.sum_ofFn (by omega) h1_le)) fun oi =>
      ⟨by
        have := (finProdFinEquiv.symm oi).1.isLt
        have := (finProdFinEquiv.symm oi).2.isLt
        simp only [List.length_append, List.length_ofFn]
        omega,
      List.forall_mem_append.mpr ⟨List.forall_mem_ofFn_iff.mpr fun _ => h1_le _,
        List.forall_mem_ofFn_iff.mpr fun _ => hin _ _⟩⟩) (Nat.zero_le _),
    h2_le, h3_le, h0_le⟩

end FiberRegs

/-- If `inReg` holds the widths of the half-wire arcs of the fiber and the fiber width is at most
`bound`, the fiber registers hold the fiber width, zero and every half-wire offset. -/
theorem emitShrinkFiberRegs_sound {K : Type} (N : A.Network K)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    {bound : ℕ} {halo : List Bool} {prog : List CompactReg}
    (hin : ∀ o i, RegHolds bound halo prog (inReg (step.ownerHalfArc v owners o i))
      (N.width (step.ownerHalfArc v owners o i)))
    (hbd : step.fiberWidth N v owners ≤ bound) :
    let fib := step.emitShrinkFiberRegs v owners inReg prog
    RegHolds bound halo fib.prog fib.fiberW (step.fiberWidth N v owners) ∧
    RegHolds bound halo fib.prog fib.zeroR 0 ∧
    ∀ o i, RegHolds bound halo fib.prog (fib.halfOff (finProdFinEquiv (o, i)))
      (step.halfOffset N v owners o i) := by
  have hown (o) : step.ownerWidth N v owners o ≤ bound :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)).trans hbd
  unfold emitShrinkFiberRegs
  extract_lets r1 r2 r3 r0
  have hr1 (o) : RegHolds bound halo r1.2 (r1.1 o) (step.ownerWidth N v owners o) :=
    RegHolds.emitFinRegs_sum_ofFn
      (fun o i => ⟨(hin o i).1, (hin o i).2.trans (step.width_ownerHalfArc ..)⟩) hown o
  have hr2 : RegHolds bound halo r2.2 r2.1 (step.fiberWidth N v owners) :=
    RegHolds.emitReg_sum_ofFn hr1 hbd
  have hr3 : ∀ oi, RegHolds bound halo r3.2 (r3.1 oi)
      (step.halfOffset N v owners (finProdFinEquiv.symm oi).1 (finProdFinEquiv.symm oi).2) :=
    RegHolds.of_emitFinRegs _ _ (fun oi _ hrs => by
      simp only [CompactReg.evalRaw, List.map_append, List.sum_append, List.map_ofFn,
        List.sum_ofFn, Function.comp_apply, halfOffset, Packing.offset_id_eq_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun o' _ =>
        let h := hr1 _; getD_of_prefix_agreement hrs (emitReg_prefix ..) h.1 h.2)
        (Finset.sum_congr rfl fun i' _ => by
          have h := hin (finProdFinEquiv.symm oi).1
            (Fin.castLE (finProdFinEquiv.symm oi).2.isLt.le i')
          exact (getD_of_prefix_agreement hrs ((emitFinRegs_prefix ..).trans (emitReg_prefix ..))
            h.1 h.2).trans (step.width_ownerHalfArc ..)))
      (fun oi => ((Nat.le_add_right _ _).trans (step.halfOffset_end N v owners _ _)).trans hbd)
  refine ⟨hr2.mono ((emitFinRegs_prefix ..).trans (emitReg_prefix ..)),
    .emitReg_const (Nat.zero_le _), fun o i => ?_⟩
  have h := (hr3 (finProdFinEquiv (o, i))).mono (emitReg_prefix r3.2 (.const 0))
  rwa [Equiv.symm_apply_apply] at h

/-! ### Registers of the private words -/

/-- The registers emitted for `pc` private words, and the extended program. -/
structure ShrinkPrivRegs (pc : ℕ) where
  /-- The width of each private word. -/
  privW : Fin pc → ℕ
  /-- The offset of each private word in the hidden word. -/
  privOff : Fin pc → ℕ
  /-- The width of the hidden word. -/
  hiddenR : ℕ
  /-- The program after the private registers. -/
  prog : List CompactReg

/-- The number of registers `emitShrinkPrivRegs` appends: the motif batch, the private widths,
their total, the private offsets and the hidden width. -/
def shrinkPrivRegCount (pc : ℕ) : ℕ :=
  3 * pc + pc + 1 + pc + 1

section PrivRegs

variable (res power : ℕ) (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {pc : ℕ}
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
  (payReg : step.geometry.Motif → Supply → ℕ) (fiberWReg : ℕ) (prog : List CompactReg)

/-- Emit the width and offset of each private word at `v` and the width of the hidden word, given
the register `fiberWReg` of the fiber width. The motif batch and the total width of the private
words, from which these are computed, are not returned. -/
def emitShrinkPrivRegs : ShrinkPrivRegs pc :=
  let b := step.emitMotifBatch res power (fun i : Fin pc => (privOrder.symm i).1.val.1) inReg prog
  let r1 := emitFinRegs (fun i : Fin pc =>
    .linear (b.cop i) power (payReg (privOrder.symm i).1.val.1 (privOrder.symm i).2.val)) b.prog
  let r2 := emitReg r1.2 (.sum (List.ofFn r1.1))
  let r3 := emitFinRegs (fun i : Fin pc =>
    .sum (fiberWReg :: List.ofFn fun i' : Fin i.val => r1.1 (Fin.castLE i.isLt.le i'))) r2.2
  let r4 := emitReg r3.2 (.sum [fiberWReg, r2.1])
  ⟨r1.1, r3.1, r4.1, r4.2⟩

/-- `emitShrinkPrivRegs` only appends to the program. -/
theorem emitShrinkPrivRegs_prefix :
    prog <+: (step.emitShrinkPrivRegs res power v privOrder inReg payReg fiberWReg prog).prog :=
  ((((step.emitMotifBatch_prefix ..).trans (emitFinRegs_prefix ..)).trans
    (emitReg_prefix ..)).trans (emitFinRegs_prefix ..)).trans (emitReg_prefix ..)

/-- `emitShrinkPrivRegs` appends `shrinkPrivRegCount pc` registers. -/
theorem emitShrinkPrivRegs_length :
    (step.emitShrinkPrivRegs res power v privOrder inReg payReg fiberWReg prog).prog.length =
      prog.length + shrinkPrivRegCount pc := by
  simp only [emitShrinkPrivRegs, shrinkPrivRegCount, emitFinRegs_length, emitReg,
    List.length_append, List.length_singleton, step.emitMotifBatch_length]; ring

/-- The instructions of `emitShrinkPrivRegs` are bounded, and so are its private width, private
offset and hidden width registers. -/
theorem emitShrinkPrivRegs_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hab : ∀ i k, inReg (step.motifAbArc (privOrder.symm i).1.val.1 k) ≤ M)
    (hcd : ∀ i, inReg (step.motifArc (privOrder.symm i).1.val.1) ≤ M)
    (hpay : ∀ i, payReg (privOrder.symm i).1.val.1 (privOrder.symm i).2.val ≤ M)
    (hfib : fiberWReg ≤ M)
    (hL : max (quarter (2 ^ j)) pc ≤ L)
    (hM : max (prog.length + shrinkPrivRegCount pc)
      (max (3 * quarter (2 ^ j)) (max (power * res) power)) ≤ M) :
    let priv := step.emitShrinkPrivRegs res power v privOrder inReg payReg fiberWReg prog
    (∀ g ∈ priv.prog, g.Bounded M L B_bits) ∧
    (∀ i, priv.privW i ≤ M) ∧ (∀ i, priv.privOff i ≤ M) ∧ priv.hiddenR ≤ M := by
  unfold emitShrinkPrivRegs
  extract_lets b r1 r2 r3 r4
  have h4_le : r3.2.length ≤ M := (emitReg_prefix ..).length_le.trans
    ((step.emitShrinkPrivRegs_length res power v privOrder inReg payReg fiberWReg prog).trans_le
      (le_of_max_le_left hM))
  obtain ⟨hl2, h3_le⟩ := emitFinRegs_le_of_length_le h4_le
  have h2_le : r1.2.length ≤ M := (emitReg_prefix ..).length_le.trans hl2
  obtain ⟨hb, h1_le⟩ := emitFinRegs_le_of_length_le h2_le
  simp only [max_le_iff] at hL hM
  obtain ⟨hq, hpc⟩ := hL
  have htwo := (two_le_quarter j).trans hq
  obtain ⟨_, hq', hpr, hpow⟩ := hM
  obtain ⟨hpB, _, _, hcop⟩ := step.emitMotifBatch_bounded res power
    (fun i : Fin pc => (privOrder.symm i).1.val.1) inReg prog hp hab hcd hq
    (max_le ((step.emitMotifBatch_length ..).symm.trans_le hb) (max_le hq' hpr))
  exact ⟨emitReg_bounded (emitFinRegs_bounded _ _ (emitReg_bounded
    (emitFinRegs_bounded _ _ hpB fun i => ⟨hcop i, hpow, hpay i⟩)
    (.sum_ofFn hpc h1_le)) fun i =>
      .sum_cons_ofFn (i.isLt.trans_le hpc) hfib fun _ => h1_le _)
    (.sum_pair htwo hfib h2_le), h1_le, h3_le, h4_le⟩

end PrivRegs

/-- If `fiberWReg` holds the fiber width, `inReg` holds the widths of the AB and CD arcs of the
private motifs, each at most `Wmax`, `payReg` holds their selected payload words, each at most
`WordMax`, `quarter (2 ^ j) * Wmax ≤ bound`, and the fiber width plus `pc` times the supply-width
bound `(Wmax + 1) * S.power + WordMax` is at most `bound`, the private registers hold every
private width and offset and the hidden width. -/
theorem emitShrinkPrivRegs_sound {K : Type} [CommSemiring K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) ≃ Fin pc)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ)
    (fiberWReg : ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog : List CompactReg}
    (hfib : RegHolds bound halo prog fiberWReg (step.fiberWidth N v owners))
    (hinAb : ∀ i k, RegHolds bound halo prog (inReg (step.motifAbArc (privOrder.symm i).1.val.1 k))
        (N.width (step.motifAbArc (privOrder.symm i).1.val.1 k)) ∧
      N.width (step.motifAbArc (privOrder.symm i).1.val.1 k) ≤ Wmax)
    (hinCd : ∀ i, RegHolds bound halo prog (inReg (step.motifArc (privOrder.symm i).1.val.1))
        (N.width (step.motifArc (privOrder.symm i).1.val.1)) ∧
      N.width (step.motifArc (privOrder.symm i).1.val.1) ≤ Wmax)
    (hpay : ∀ i, RegHolds bound halo prog
        (payReg (privOrder.symm i).1.val.1 (privOrder.symm i).2.val)
        ((grid.choice (privOrder.symm i).1.val.1).val (privOrder.symm i).2.val).val ∧
      ((grid.choice (privOrder.symm i).1.val.1).val (privOrder.symm i).2.val).val ≤ WordMax)
    (hab : quarter (2 ^ j) * Wmax ≤ bound)
    (hbd : step.fiberWidth N v owners + pc * ((Wmax + 1) * S.power + WordMax) ≤ bound) :
    let priv := step.emitShrinkPrivRegs S.resolution S.power v privOrder inReg payReg fiberWReg prog
    (∀ i, RegHolds bound halo priv.prog (priv.privW i) (step.privWidth N term v privOrder i)) ∧
    (∀ i, RegHolds bound halo priv.prog (priv.privOff i)
      (step.privOffset N term v owners privOrder i)) ∧
    RegHolds bound halo priv.prog priv.hiddenR
      (step.fiberWidth N v owners + step.privateWidth N term v privOrder) := by
  set U := (Wmax + 1) * S.power + WordMax
  have hU_le (i : Fin pc) : U ≤ bound :=
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.isLt)).trans ((Nat.le_add_left ..).trans hbd)
  have hprivLe (i) : step.privWidth N term v privOrder i ≤ U :=
    step.term_width_le S N term horder grid (step.motifBounds S.resolution S.power N _
      (fun k => (hinAb i k).2) (hinCd i).2).copies (hpay i).2
  have hprivSumLe : step.privateWidth N term v privOrder ≤ pc * U := by
    simpa [privateWidth] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hprivLe i
  have hhidLe : step.fiberWidth N v owners + step.privateWidth N term v privOrder ≤ bound :=
    (Nat.add_le_add_left hprivSumLe _).trans hbd
  unfold emitShrinkPrivRegs
  extract_lets b r1 r2 r3 r4
  have hcop (i : Fin pc) : RegHolds bound halo b.prog (b.cop i)
      ((runCompactRegs bound halo b.prog).getD (b.cop i) 0) := ⟨emitFinRegs_lt _ _ i, rfl⟩
  have hval (i : Fin pc) : (runCompactRegs bound halo b.prog).getD (b.cop i) 0 * S.power +
      ((grid.choice (privOrder.symm i).1.val.1).val (privOrder.symm i).2.val).val =
      step.privWidth N term v privOrder i :=
    (step.term_width_eq_batch S N term horder grid _ inReg hinAb hinCd (fun hpos => max_le hab
      ((Nat.le_mul_of_pos_right _ hpos).trans ((Nat.le_add_right ..).trans (hU_le i)))) i _).symm
  have hr1 (i) : RegHolds bound halo r1.2 (r1.1 i) (step.privWidth N term v privOrder i) := by
    rw [← hval i]
    exact RegHolds.emitFinRegs_linear hcop
      (fun i => (hpay i).1.mono (step.emitMotifBatch_prefix ..))
      (fun i => (hval i).trans_le ((hprivLe i).trans (hU_le i))) i
  have hr2 : RegHolds bound halo r2.2 r2.1 (step.privateWidth N term v privOrder) :=
    RegHolds.emitReg_sum_ofFn hr1 ((Nat.le_add_left ..).trans hhidLe)
  have hp02 : prog <+: r2.2 :=
    ((step.emitMotifBatch_prefix ..).trans (emitFinRegs_prefix ..)).trans (emitReg_prefix ..)
  have hr3 (i) : RegHolds bound halo r3.2 (r3.1 i)
      (step.privOffset N term v owners privOrder i) :=
    ⟨emitFinRegs_lt .., getD_runCompactRegs_offsetsFrom fiberWReg r1.1
      (step.privWidth N term v privOrder) id hp02 (emitReg_prefix ..) hfib.1 hfib.2 hr1 hhidLe i⟩
  exact ⟨fun i => (hr1 i).mono
      (((emitReg_prefix ..).trans (emitFinRegs_prefix ..)).trans (emitReg_prefix ..)),
    fun i => (hr3 i).mono (emitReg_prefix ..),
    .emitReg_sum_pair (hfib.mono (hp02.trans (emitFinRegs_prefix ..)))
      (hr2.mono (emitFinRegs_prefix ..)) hhidLe⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

end
