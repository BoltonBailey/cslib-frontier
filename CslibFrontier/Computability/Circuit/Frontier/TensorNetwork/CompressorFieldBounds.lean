/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPhysicalSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkFieldBounds

/-!
# Widths of the fields in one selected physical term

These families include the old fields, concatenations and subdivisions,
padded demand fields, selector headers, and the corresponding copy arguments.
Their indices use the actual grid direction and announced payload.

## Main definitions

* `Compressor.KernelWidthHistory` records intermediate widths and repetition counts.
  Its `identity`, `append` and `reindex` operations compose these bounds along a network.
* `ShrinkGrid.KernelField` and `BundlePlan.KernelField` index the two families.
  Each has a `kernelFieldWidth` and a `kernelFactor` bounding the growth.
* `ShrinkGrid.kernelGrowth` multiplies the factors for a sequence of shrink steps.

## Main results

* `ShrinkGrid.kernelWidths` and `BundlePlan.kernelWidths` construct histories for single
  steps.
-/

@[expose] public section

universe u

namespace Cslib.Circuits.Frontier.Compressor

/-- Width data along a chosen sequence of local contractions. The incoming and
outgoing width functions use the network's actual dart labels. -/
structure KernelWidthHistory {E F : Type u} (input : E → ℕ) (output : F → ℕ) (growth : ℕ) where
  /-- Positive amplification, including the accumulated factors of a composite history. -/
  growth_pos : 0 < growth
  /-- All local fields along the selected stages. -/
  FieldLabel : Type u
  /-- Actual length of a field along the history. -/
  width : FieldLabel → ℕ
  /-- All map occurrences along the selected stages. -/
  MapLabel : Type u
  /-- Repetitions of the base map in one occurrence. -/
  copies : MapLabel → ℕ
  /-- All these lengths are bounded using an input envelope that includes one
  extra unit at every wire. -/
  bounds : ∀ W, 0 < W → (∀ e, input e + 1 ≤ W) →
    (∀ e, output e + 1 ≤ growth * W) ∧
      (∀ l, width l ≤ growth * W) ∧ ∀ l, copies l ≤ growth * W

namespace KernelWidthHistory

variable {E F G : Type u} {w : E → ℕ} {x : F → ℕ} {y : G → ℕ} {a b : ℕ}

/-- A history of zero stages has just the original wires and no new map occurrences. -/
def identity (w : E → ℕ) : KernelWidthHistory w w 1 where
  growth_pos := Nat.one_pos
  FieldLabel := E
  width := w
  MapLabel := PEmpty
  copies := fun _ => 0
  bounds W _ h := ⟨fun e => by simpa using h e, fun e => by have := h e; omega,
    fun l => l.elim⟩

/-- Keep the earlier and later fields and maps. The common wire-width function
is the outgoing bound of the earlier history and the input to the later one. -/
def append (first : KernelWidthHistory w x a) (last : KernelWidthHistory x y b) :
    KernelWidthHistory w y (b * a) where
  growth_pos := Nat.mul_pos last.growth_pos first.growth_pos
  FieldLabel := first.FieldLabel ⊕ last.FieldLabel
  width := Sum.elim first.width last.width
  MapLabel := first.MapLabel ⊕ last.MapLabel
  copies := Sum.elim first.copies last.copies
  bounds W hW h := by
    obtain ⟨middle, hw, hc⟩ := first.bounds W hW h
    obtain ⟨final, fw, fc⟩ := last.bounds (a * W) (Nat.mul_pos first.growth_pos hW) middle
    have grow : a * W ≤ (b * a) * W := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ last.growth_pos
    refine ⟨fun e => by simpa only [Nat.mul_assoc] using final e, ?_, ?_⟩
    · rintro (l | l)
      · exact (hw l).trans grow
      · change last.width l ≤ _
        simpa only [Nat.mul_assoc] using fw l
    · rintro (l | l)
      · exact (hc l).trans grow
      · change last.copies l ≤ _
        simpa only [Nat.mul_assoc] using fc l

/-- Rename the endpoint wire labels through equivalences realizing their widths.
The already recorded intermediate fields and map counts are carried literally. -/
def reindex {E' F' : Type u} {w' : E' → ℕ} {x' : F' → ℕ}
    (history : KernelWidthHistory w x a) (src : E' ≃ E) (dst : F' ≃ F)
    (old : ∀ e, w (src e) = w' e) (new : ∀ e, x (dst e) = x' e) :
    KernelWidthHistory w' x' a where
  growth_pos := history.growth_pos
  FieldLabel := history.FieldLabel
  width := history.width
  MapLabel := history.MapLabel
  copies := history.copies
  bounds W hW h := by
    have ho (e : E) : w e + 1 ≤ W := by
      rw [← src.apply_symm_apply e, old]
      exact h (src.symm e)
    obtain ⟨final, fields, maps⟩ := history.bounds W hW ho
    exact ⟨fun e => by rw [← new]; exact final (dst e), fields, maps⟩

end KernelWidthHistory

private theorem scale {x W a b : ℕ} (h : x ≤ (W + 1) * a) (hab : a ≤ b) :
    x ≤ b * (W + 1) :=
  (h.trans (Nat.mul_le_mul_left _ hab)).trans_eq (Nat.mul_comm ..)

private theorem scale_wire {x W a b : ℕ} (h : x ≤ (W + 1) * a) (hab : a + 1 ≤ b) :
    x + 1 ≤ b * (W + 1) := by
  apply scale _ hab
  rw [Nat.mul_add]
  exact Nat.add_le_add h (by omega)

private theorem scale_one {x W b : ℕ} (hx : x ≤ W + 1) (hb : 0 < b) :
    x ≤ b * (W + 1) :=
  hx.trans (Nat.le_mul_of_pos_left _ hb)

end Cslib.Circuits.Frontier.Compressor

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open SixPartyLayout Geometry Compressor Finset

variable {K : Type*} {X T L : Type u} [AddGroup T] {d : ℕ} {G : Geometry X T L d} (S : ShrinkGrid K)

/-- A local field of a shrinking term, indexed by its physical producer and the
selected grid direction. Copy-level fields use the fixed base table dimensions. -/
inductive KernelField (G : Geometry X T L d) (S : ShrinkGrid K)
    (direction : G.Motif → Demand → Fin (S.resolution + 1)) (first : Bool) (out : ℕ)
  | oldWire (e : Dart X T L d)
  | concatenatedDemand (b : Bundle X T L d)
  | exterior (m : G.Motif) (p : Party)
  | paddedDemand (m : G.Motif) (p : Party)
  | selector (m : G.Motif)
  | payload (m : G.Motif) (e : Supply)
  | supply (m : G.Motif) (e : Supply)
  | copySelector
  | copyDemand (m : G.Motif) (p : Party)
  | copySupply (m : G.Motif) (k : Fin (S.shape (direction m)).count) (e : Supply)
  | slot (a : G.PaddedSlot first out)

/-- Amplification covering the raw bundle, the padded demand, and all outgoing fields. -/
def kernelFactor (d : ℕ) :=
  max (quarter d) (max (S.power * S.resolution) (S.fieldFactor + 1))

/-- Product of the intermediate-field amplification factors in the shrinking prefix. -/
def kernelGrowth : List ℕ → ℕ
  | [] => 1
  | j :: js => kernelGrowth js * S.kernelFactor (2 ^ j)

variable (O : G.BundleOrder) (w : Dart X T L d → ℕ)
  (z : G.Motif → Demand → Fin (S.resolution + 1))
  (t : (m : G.Motif) → AdmittedPayload (O.demandAt w m) S.rate S.allowance
    (gridCopies (O.demandAt w m) S.resolution S.power) S.power (S.shape (z m)).bound)
  {first : Bool} {out : ℕ}

/-- The field's exact length for the selected grid direction and announced payload. -/
def kernelFieldWidth : KernelField G S z first out → ℕ
  | .oldWire e => w e
  | .concatenatedDemand b => ∑ i, w (O.abArc b i)
  | .exterior m p => targetWidth (O.demandAt w m) p
  | .paddedDemand m p =>
    ∑ _ : Fin (gridCopies (O.demandAt w m) S.resolution S.power),
      targetWidth (fun a => S.power * (z m a).val) p
  | .selector m => gridCopies (O.demandAt w m) S.resolution S.power * S.power
  | .payload m e => ((t m).val e).val
  | .supply m e => (t m).width e
  | .copySelector => S.power
  | .copyDemand m p => targetWidth (fun a => S.power * (z m a).val) p
  | .copySupply m k e => (S.shape (z m)).width k e
  | .slot a => G.paddedWidth (fun m => (t m).width) a

private theorem field_factor_le : S.fieldFactor + 1 ≤ S.kernelFactor d :=
  (le_max_right (S.power * S.resolution) _).trans (le_max_right (quarter d) _)

private theorem padded_factor_le : S.power * S.resolution ≤ S.kernelFactor d :=
  (le_max_left _ _).trans (le_max_right (quarter d) _)

private theorem kernelFactor_pos : 0 < S.kernelFactor d :=
  (Nat.succ_pos _).trans_le (S.field_factor_le (d := d))

private theorem kernelFieldWidth_le {W : ℕ} (hw : ∀ e, w e ≤ W)
    (a : KernelField G S z first out) :
    S.kernelFieldWidth O w z t a ≤ S.kernelFactor d * (W + 1) := by
  have factor : S.fieldFactor ≤ S.kernelFactor d :=
    (Nat.le_succ _).trans (S.field_factor_le (d := d))
  have supp (m : G.Motif) (e : Supply) :
      (t m).width e ≤ S.kernelFactor d * (W + 1) :=
    scale (S.supplyField_le O w hw m (z m) e (t m)) factor
  have small (x : ℕ) (h : x ≤ S.fieldFactor) : x ≤ S.kernelFactor d * (W + 1) :=
    (h.trans factor).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  cases a with
  | oldWire e => exact scale_one ((hw e).trans (Nat.le_succ _)) (S.kernelFactor_pos (d := d))
  | concatenatedDemand b =>
    apply scale _ (le_max_left ..)
    exact ((O.concatWidth_le w hw b).trans
      (Nat.mul_le_mul_left _ (Nat.le_succ W))).trans_eq (Nat.mul_comm ..)
  | exterior m p =>
    apply scale_one _ (S.kernelFactor_pos (d := d))
    apply Nat.le_trans _ (Nat.le_succ W)
    change targetWidth (O.demandAt w m) p ≤ W
    cases p <;> first
      | exact O.demandAt_le w hw m .ab
      | exact O.demandAt_le w hw m .cd
      | exact Nat.zero_le _
  | paddedDemand m p =>
    exact scale (S.targetField_le O w hw m (z m) p) (S.padded_factor_le (d := d))
  | selector m => exact (Nat.le_add_right ..).trans (supp m Supply.ac)
  | payload m e => exact (Nat.le_add_left ..).trans (supp m e)
  | supply m e => exact supp m e
  | copySelector =>
    apply small
    exact Nat.le_add_right ..
  | copyDemand m p =>
    apply Nat.le_trans _ ((S.padded_factor_le (d := d)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    cases p <;> first
      | exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (z m _).isLt)
      | exact Nat.zero_le _
  | copySupply m k e =>
    apply small
    have each := (S.shape (z m)).width_le k e
    exact each.trans ((le_sup (f := fun q => (S.shape q).bound) (mem_univ (z m))).trans
      (Nat.le_add_left ..))
  | slot a => exact scale (S.paddedField_le O w hw first z t a) factor

/-- The selected shrinking term retains its physical wire and kernel-field lengths. -/
def kernelWidths
    (first : Bool) (out : ℕ) :
    KernelWidthHistory w (G.paddedWidth (first := first) (out := out) (fun m => (t m).width))
      (S.kernelFactor d) where
  growth_pos := by exact S.kernelFactor_pos (d := d)
  FieldLabel := KernelField G S z first out
  width := S.kernelFieldWidth O w z t
  MapLabel := G.Motif × Party
  copies := fun (m, _) => gridCopies (O.demandAt w m) S.resolution S.power
  bounds W hW h := by
    let cap := W - 1
    have hcap : cap + 1 = W := Nat.sub_add_cancel hW
    have hw (e) : w e ≤ cap := by have := h e; omega
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [← hcap]
      exact scale_wire (S.paddedField_le O w hw first z t a) (S.field_factor_le (d := d))
    · intro a
      rw [← hcap]
      exact S.kernelFieldWidth_le O w z t hw a
    · rintro ⟨m, _⟩
      rw [← hcap]
      exact scale_one (S.copies_le O w hw m) (S.kernelFactor_pos (d := d))

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open RotationMap PartyTensor Compressor Finset

variable {X : Type u} {D : Type} {K : Type*} {n B s d₀ C pad : ℕ} {rate : ℚ}
  {G : RotationMap (Fin n) D} (P : BundlePlan X n)
  (S : (z : RefreshTie (Fin n) → Fin (B + 1)) →
    RefreshTable G (fun a => s * (z a).val) K)

/-- A field of the physical refresh term. The demand temporarily consists of
independent halves, while a restored assignment uses one string per actual slot. -/
inductive KernelField (P : BundlePlan X n)
    (S : (z : RefreshTie (Fin n) → Fin (B + 1)) →
      RefreshTable G (fun a => s * (z a).val) K)
    (direction : X → RefreshTie (Fin n) → Fin (B + 1)) (pad : ℕ)
  | oldWire (e : X × Fin n) (j : Fin n)
  | external (e : X × Fin n)
  | demand (x : X) (a : RefreshTie (Fin n))
  | paddedDemand (x : X) (a : RefreshTie (Fin n))
  | selector (x : X)
  | payload (x : X) (e : Fin n × D)
  | internal (x : X) (e : Fin n × D)
  | copySelector
  | copyDemand (x : X) (a : RefreshTie (Fin n))
  | copySupply (x : X) (k : Fin (S (direction x)).count) (e : Fin n × D)
  | slot (a : (X × Fin n) × Slot D pad)

variable [Fintype D]

/-- Amplification covering the padded tie arguments and the physical restored slots. -/
def kernelFactor :=
  max (s * B) (max n (s + univ.sup (fun y => (S y).bound)) + 1)

variable (z : X → RefreshTie (Fin n) → Fin (B + 1))
  (t : (x : X) → Admitted (D := D) (P.blockWidth x) d₀ rate C
    (WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s) s (S (z x)).bound)

/-- The field's exact length for the selected direction and announced refresh payload. -/
def kernelFieldWidth : KernelField P S z pad → ℕ
  | .oldWire e j => P.width e j
  | .external e => ∑ j, P.width e j
  | .demand x a => P.blockWidth x a
  | .paddedDemand x a =>
    ∑ _ : Fin (WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s), s * (z x a).val
  | .selector x => WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s * s
  | .payload x e => ((t x).val e).val
  | .internal x e => (t x).arcWidth e
  | .copySelector => s
  | .copyDemand x a => s * (z x a).val
  | .copySupply x k e => (S (z x)).width k e
  | .slot a => P.slotWidth (fun x => (t x).arcWidth) a

private theorem slot_factor_le : max n (s + univ.sup (fun y => (S y).bound)) + 1 ≤ kernelFactor S :=
  le_max_right ..

private theorem kernelFactor_pos : 0 < kernelFactor S :=
  (Nat.succ_pos _).trans_le (slot_factor_le S)

private theorem kernelFieldWidth_le {W : ℕ} (hw : ∀ e j, P.width e j ≤ W)
    (a : KernelField P S z pad) :
    P.kernelFieldWidth S z t a ≤ kernelFactor S * (W + 1) := by
  let sup := univ.sup fun y => (S y).bound
  have base : max n (s + sup) ≤ kernelFactor S :=
    (Nat.le_succ _).trans (slot_factor_le S)
  have slots (e : (X × Fin n) × Slot D pad) :
      P.slotWidth (fun x => (t x).arcWidth) e ≤ kernelFactor S * (W + 1) :=
    scale (P.slotWidth_le S hw z t e) base
  have small (q : ℕ) (h : q ≤ s + sup) : q ≤ kernelFactor S * (W + 1) :=
    ((h.trans (le_max_right n _)).trans base).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  cases a with
  | oldWire e j => exact scale_one ((hw e j).trans (Nat.le_succ _)) (kernelFactor_pos S)
  | external e => exact slots (e, .inl ())
  | demand x a =>
    exact scale_one ((P.blockWidth_le hw x a).trans (Nat.le_succ _)) (kernelFactor_pos S)
  | paddedDemand x a => exact scale (P.demandField_le hw x B s (z x) a) (le_max_left ..)
  | selector x =>
    exact scale (Nat.mul_le_mul_right s (P.copies_le hw x B s))
      ((Nat.le_add_right s sup).trans ((le_max_right n _).trans base))
  | payload x e => exact (Nat.le_add_left ..).trans (slots ((x, e.1), .inr (.inl e.2)))
  | internal x e => exact slots ((x, e.1), .inr (.inl e.2))
  | copySelector => exact small s (Nat.le_add_right ..)
  | copyDemand x a =>
    apply Nat.le_trans _ ((le_max_left (s * B) _).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos W)))
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (z x a).isLt)
  | copySupply x k e =>
    apply small
    have each := (S (z x)).width_le k e
    exact each.trans ((le_sup (f := fun q => (S q).bound) (mem_univ (z x))).trans
      (Nat.le_add_left ..))
  | slot a => exact slots a

/-- The resources of one physical refresh child on its literal restored slots. -/
def kernelWidths (pad : ℕ) :
    KernelWidthHistory (fun e : (X × Fin n) × Fin n => P.width e.1 e.2)
      (P.slotWidth (pad := pad) (fun x => (t x).arcWidth)) (kernelFactor S) where
  growth_pos := by exact kernelFactor_pos S
  FieldLabel := KernelField P S z pad
  width := P.kernelFieldWidth S z t
  MapLabel := X × Fin n
  copies := fun (x, _) => WireEnergyGrid.copies (univ.sup (P.blockWidth x)) B s
  bounds W hW h := by
    let cap := W - 1
    have hcap : cap + 1 = W := Nat.sub_add_cancel hW
    have hw (e : X × Fin n) (j : Fin n) : P.width e j ≤ cap := by
      have old : P.width e j + 1 ≤ W := h (e, j)
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [← hcap]
      exact scale_wire (P.slotWidth_le S hw z t a) (slot_factor_le S)
    · intro a
      rw [← hcap]
      exact P.kernelFieldWidth_le S z t hw a
    · rintro ⟨x, _⟩
      rw [← hcap]
      exact scale_one (P.copies_le hw x B s) (kernelFactor_pos S)

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
