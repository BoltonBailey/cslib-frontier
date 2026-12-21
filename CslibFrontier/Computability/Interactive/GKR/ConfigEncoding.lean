/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.StepMatrix
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype

/-!
# Configurations of a window machine as bit strings

A configuration of a machine with `k` work tapes is stored in bit fields: a mode, a control
state, an output tag, the position of the input head, a counter, and for every work tape a head
pointer and a circular window of `2 ^ b` cells of two bits each. A step that reads the control
fields and the cells under the head pointers, and rewrites these fields and cells, is a local
rule on the bits. So the multilinear extension of its transition matrix factors
(`eval_matrixExtension_bitStep`), for every such step. The machine semantics of a particular step
is not part of this file.

## Main definitions

* `Cslib.Interactive.GKR.ConfigEncoding.Slot`, `Cslib.Interactive.GKR.ConfigEncoding.slotCount`,
  `Cslib.Interactive.GKR.ConfigEncoding.slotEquiv`: the bit positions of a configuration and their
  linear bit-offset numbering.
* `Cslib.Interactive.GKR.ConfigEncoding.Ctrl`, `Cslib.Interactive.GKR.ConfigEncoding.Fields`: the
  control fields, and all fields, of a configuration.
* `Cslib.Interactive.GKR.ConfigEncoding.encode`, `Cslib.Interactive.GKR.ConfigEncoding.decode`,
  `Cslib.Interactive.GKR.ConfigEncoding.encodeFin`: the fields of a configuration as bits, and back.
* `Cslib.Interactive.GKR.ConfigEncoding.Fields.next`,
  `Cslib.Interactive.GKR.ConfigEncoding.bitStep`, `Cslib.Interactive.GKR.ConfigEncoding.bitStepFin`:
  the step of a local function on fields and on bits.
* `Cslib.Interactive.GKR.ConfigEncoding.rule`: the local rule of a local function.

## Main results

* `Cslib.Interactive.GKR.ConfigEncoding.card_slot`: the number of bits of a configuration.
* `Cslib.Interactive.GKR.ConfigEncoding.decode_encode`,
  `Cslib.Interactive.GKR.ConfigEncoding.encode_decode`: bits and fields correspond.
* `Cslib.Interactive.GKR.ConfigEncoding.eval_matrixExtension_bitStep`,
  `Cslib.Interactive.GKR.ConfigEncoding.eval_multilinearExtension_bitStepFin`: the factored
  extension of the transition matrix of a local function.
-/

@[expose] public section

open MvPolynomial Cslib.BitString

namespace Cslib.Interactive.GKR.ConfigEncoding

variable (k b bq bin : ℕ)

/-- The bit positions of a configuration: the bits of the mode, the control state, the output
tag, the input position, the counter, the head pointer of every work tape, and the two bits of
every cell of every window. -/
inductive Slot
  | mode (e : Fin 2)
  | state (e : Fin bq)
  | out (e : Fin 2)
  | pos (e : Fin bin)
  | cnt (e : Fin b)
  | ptr (t : Fin k) (e : Fin b)
  | cell (t : Fin k) (c : Fin (2 ^ b)) (e : Fin 2)
  deriving DecidableEq, Fintype

/-- The total number of bit positions of a configuration. -/
def slotCount : ℕ :=
  2 + bq + 2 + bin + b + k * b + k * 2 ^ b * 2

/-- Decompose `Slot k b bq bin` as an iterated sum-and-product of `Fin` index types. -/
def slotSumEquiv : Slot k b bq bin ≃
    ((((((Fin 2 ⊕ Fin bq) ⊕ Fin 2) ⊕ Fin bin) ⊕ Fin b) ⊕ (Fin k × Fin b)) ⊕
      ((Fin k × Fin (2 ^ b)) × Fin 2)) where
  toFun
    | .mode e => .inl (.inl (.inl (.inl (.inl (.inl e)))))
    | .state e => .inl (.inl (.inl (.inl (.inl (.inr e)))))
    | .out e => .inl (.inl (.inl (.inl (.inr e))))
    | .pos e => .inl (.inl (.inl (.inr e)))
    | .cnt e => .inl (.inl (.inr e))
    | .ptr t e => .inl (.inr (t, e))
    | .cell t c e => .inr ((t, c), e)
  invFun
    | .inl (.inl (.inl (.inl (.inl (.inl e))))) => .mode e
    | .inl (.inl (.inl (.inl (.inl (.inr e))))) => .state e
    | .inl (.inl (.inl (.inl (.inr e)))) => .out e
    | .inl (.inl (.inl (.inr e))) => .pos e
    | .inl (.inl (.inr e)) => .cnt e
    | .inl (.inr (t, e)) => .ptr t e
    | .inr ((t, c), e) => .cell t c e
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with (((((e | e) | e) | e) | e) | ⟨t, e⟩) | ⟨⟨t, c⟩, e⟩ <;> rfl

/-- The linear bit-offset numbering of `Slot k b bq bin`: mode, state, output, input position,
counter, head pointers, and window cells, in that order. -/
def slotEquiv : Slot k b bq bin ≃ Fin (slotCount k b bq bin) :=
  (slotSumEquiv k b bq bin).trans <|
    ((((((finSumFinEquiv.sumCongr (.refl _)).trans finSumFinEquiv).sumCongr (.refl _)).trans
      finSumFinEquiv).sumCongr (.refl _)).trans finSumFinEquiv).sumCongr
        finProdFinEquiv |>.trans finSumFinEquiv |>.sumCongr
      ((finProdFinEquiv.prodCongr (.refl _)).trans finProdFinEquiv) |>.trans finSumFinEquiv

/-- The number of bit positions of a configuration is `slotCount k b bq bin`. -/
theorem card_slot : Fintype.card (Slot k b bq bin) = slotCount k b bq bin := by
  simpa using Fintype.card_congr (slotEquiv k b bq bin)

/-- Factor a product over `Slot k b bq bin` by bit-field kind. -/
theorem prod_slot {k b bq bin : ℕ} {M : Type*} [CommMonoid M] (g : Slot k b bq bin → M) :
    (∏ j : Slot k b bq bin, g j) =
      (∏ e : Fin 2, g (.mode e)) *
      (∏ e : Fin bq, g (.state e)) *
      (∏ e : Fin 2, g (.out e)) *
      (∏ e : Fin bin, g (.pos e)) *
      (∏ e : Fin b, g (.cnt e)) *
      (∏ t : Fin k, ∏ e : Fin b, g (.ptr t e)) *
      (∏ t : Fin k, ∏ c : Fin (2 ^ b), ∏ e : Fin 2, g (.cell t c e)) := by
  rw [← (slotSumEquiv k b bq bin).symm.prod_comp]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

@[simp]
theorem slotEquiv_mode_val (e : Fin 2) :
    (slotEquiv k b bq bin (.mode e)).val = e.val := rfl

@[simp]
theorem slotEquiv_state_val (e : Fin bq) :
    (slotEquiv k b bq bin (.state e)).val = 2 + e.val := rfl

@[simp]
theorem slotEquiv_out_val (e : Fin 2) :
    (slotEquiv k b bq bin (.out e)).val = 2 + bq + e.val := rfl

@[simp]
theorem slotEquiv_pos_val (e : Fin bin) :
    (slotEquiv k b bq bin (.pos e)).val = 2 + bq + 2 + e.val := rfl

@[simp]
theorem slotEquiv_cnt_val (e : Fin b) :
    (slotEquiv k b bq bin (.cnt e)).val = 2 + bq + 2 + bin + e.val := rfl

@[simp]
theorem slotEquiv_ptr_val (t : Fin k) (e : Fin b) :
    (slotEquiv k b bq bin (.ptr t e)).val = 2 + bq + 2 + bin + b + (t.val * b + e.val) := by
  change 2 + bq + 2 + bin + b + (e.val + b * t.val) = _
  ring

@[simp]
theorem slotEquiv_cell_val (t : Fin k) (c : Fin (2 ^ b)) (e : Fin 2) :
    (slotEquiv k b bq bin (.cell t c e)).val =
      2 + bq + 2 + bin + b + k * b + ((t.val * 2 ^ b + c.val) * 2 + e.val) := by
  change 2 + bq + 2 + bin + b + k * b + (e.val + 2 * (c.val + 2 ^ b * t.val)) = _
  ring

/-- The control fields of a configuration. -/
@[ext]
structure Ctrl where
  /-- The mode of the machine. -/
  mode : Fin (2 ^ 2)
  /-- The code of the control state. -/
  state : Fin (2 ^ bq)
  /-- The output tag. -/
  out : Fin (2 ^ 2)
  /-- The position of the input head. -/
  pos : Fin (2 ^ bin)
  /-- A counter. -/
  cnt : Fin (2 ^ b)
  /-- The head pointer of every work tape. -/
  ptr : Fin k → Fin (2 ^ b)
  deriving DecidableEq

/-- The control fields as a tuple. -/
def Ctrl.equivProd : Ctrl k b bq bin ≃
    Fin (2 ^ 2) × Fin (2 ^ bq) × Fin (2 ^ 2) × Fin (2 ^ bin) × Fin (2 ^ b) ×
      (Fin k → Fin (2 ^ b)) where
  toFun c := (c.mode, c.state, c.out, c.pos, c.cnt, c.ptr)
  invFun := fun (mode, state, out, pos, cnt, ptr) => ⟨mode, state, out, pos, cnt, ptr⟩
  left_inv _ := rfl
  right_inv := fun (_, _, _, _, _, _) => rfl

instance : Fintype (Ctrl k b bq bin) := Fintype.ofEquiv _ (Ctrl.equivProd k b bq bin).symm

/-- The values of the cells under the head pointers. -/
abbrev Heads := Fin k → Fin (2 ^ 2)

/-- All fields of a configuration: the control fields and the cells of every window. -/
structure Fields where
  /-- The control fields. -/
  ctrl : Ctrl k b bq bin
  /-- The cells of the window of every work tape. -/
  cell : Fin k → Fin (2 ^ b) → Fin (2 ^ 2)

variable {k b bq bin}

/-- The cells under the head pointers. -/
def Fields.heads (F : Fields k b bq bin) : Heads k := fun t => F.cell t (F.ctrl.ptr t)

/-- What a local step reads: the control fields and the cells under the head pointers. -/
def Fields.view (F : Fields k b bq bin) : Ctrl k b bq bin × Heads k := (F.ctrl, F.heads)

/-- The fields of a configuration as bits, every field in binary. -/
def encode (F : Fields k b bq bin) : Slot k b bq bin → Bool
  | .mode e => (equivFin 2).symm F.ctrl.mode e
  | .state e => (equivFin bq).symm F.ctrl.state e
  | .out e => (equivFin 2).symm F.ctrl.out e
  | .pos e => (equivFin bin).symm F.ctrl.pos e
  | .cnt e => (equivFin b).symm F.ctrl.cnt e
  | .ptr t e => (equivFin b).symm (F.ctrl.ptr t) e
  | .cell t c e => (equivFin 2).symm (F.cell t c) e

/-- The fields stored in the bits of a configuration. -/
def decode (a : Slot k b bq bin → Bool) : Fields k b bq bin where
  ctrl :=
    { mode := equivFin 2 fun e => a (.mode e)
      state := equivFin bq fun e => a (.state e)
      out := equivFin 2 fun e => a (.out e)
      pos := equivFin bin fun e => a (.pos e)
      cnt := equivFin b fun e => a (.cnt e)
      ptr := fun t => equivFin b fun e => a (.ptr t e) }
  cell := fun t c => equivFin 2 fun e => a (.cell t c e)

@[simp]
theorem decode_encode (F : Fields k b bq bin) : decode (encode F) = F := by
  cases F
  simp [decode, encode]

@[simp]
theorem encode_decode (a : Slot k b bq bin → Bool) : encode (decode a) = a := by
  funext j
  cases j <;> simp [decode, encode]

/-- The step of a local function `f`: it rewrites the control fields and the cells under the head
pointers, and keeps all other cells. -/
def Fields.next (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k)
    (F : Fields k b bq bin) : Fields k b bq bin :=
  ⟨(f F.view).1, fun t c => if c = F.ctrl.ptr t then (f F.view).2 t else F.cell t c⟩

/-- The step of a local function on the bits of a configuration. -/
def bitStep (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k)
    (a : Slot k b bq bin → Bool) : Slot k b bq bin → Bool :=
  encode ((decode a).next f)

/-- A local function that fixes the view of a configuration fixes the configuration. -/
theorem Fields.next_of_view_eq {f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k}
    {F : Fields k b bq bin} (h : f F.view = F.view) : F.next f = F := by
  cases F
  rw [Fields.next, h]
  exact congrArg (Fields.mk _)
    (funext fun t => funext fun c => by split_ifs <;> simp_all [Fields.view, Fields.heads])

/-- Encoding fields as bits is injective. -/
theorem encode_injective : Function.Injective (encode (k := k) (b := b) (bq := bq) (bin := bin)) :=
  Function.LeftInverse.injective decode_encode

/-- The fields of a configuration as a flat bit string indexed by `Fin (slotCount k b bq bin)`. -/
def encodeFin (F : Fields k b bq bin) : BitString (slotCount k b bq bin) :=
  encode F ∘ (slotEquiv k b bq bin).symm

/-- The step of a local function on flat bit strings indexed by `Fin (slotCount k b bq bin)`. -/
def bitStepFin (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k)
    (a : BitString (slotCount k b bq bin)) : BitString (slotCount k b bq bin) :=
  bitStep f (a ∘ slotEquiv k b bq bin) ∘ (slotEquiv k b bq bin).symm

/-- Iterating the step on bits is iterating it on fields. -/
theorem iterate_bitStep_encode (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k)
    (F : Fields k b bq bin) (n : ℕ) :
    (bitStep f)^[n] (encode F) = encode ((Fields.next f)^[n] F) :=
  (Function.Semiconj.iterate_right (fun F => by simp [bitStep]) n F).symm

/-- Fields with the given control fields in which every cell of a tape has the head value. -/
def ofView (L : Ctrl k b bq bin × Heads k) : Fields k b bq bin := ⟨L.1, fun t _ => L.2 t⟩

/-- The positions a view reads: all control bits, and the bits of the cells under its head
pointers. -/
def IsLocal (L : Ctrl k b bq bin × Heads k) : Slot k b bq bin → Prop
  | .cell t c _ => c = L.1.ptr t
  | _ => True

instance (L : Ctrl k b bq bin × Heads k) : DecidablePred (IsLocal L) := fun j => by
  cases j <;> unfold IsLocal <;> infer_instance

/-- The local rule of a local function: a view is the control fields with the cells under the
head pointers. -/
def rule (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k) :
    LocalRule (Slot k b bq bin) (Ctrl k b bq bin × Heads k) where
  support L := Finset.univ.filter (IsLocal L)
  guard L := encode (ofView L)
  update L := encode (ofView (f L))

/-- A configuration matches exactly its own view. -/
theorem matches_rule_iff (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k)
    (a : Slot k b bq bin → Bool) (L : Ctrl k b bq bin × Heads k) :
    (rule f).Matches L a ↔ (decode a).view = L := by
  simp only [LocalRule.Matches, rule, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have hctrl : (decode a).ctrl = L.1 := by
      ext1 <;> (try funext t) <;>
        exact (equivFin _).eq_symm_apply.mp (funext fun e => h _ trivial)
    exact Prod.ext hctrl (funext fun t => by
      simp only [Fields.view, Fields.heads, hctrl]
      exact (equivFin 2).eq_symm_apply.mp (funext fun e => h (.cell t (L.1.ptr t) e) rfl))
  · rintro rfl j hj
    cases j <;> simp_all [IsLocal, encode, ofView, Fields.view, Fields.heads, decode]

/-- The step on bits rewrites the support of the view of a configuration. -/
theorem bitStep_eq_apply (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k)
    (a : Slot k b bq bin → Bool) : bitStep f a = (rule f).apply (decode a).view a := by
  funext j
  cases j with
  | cell t c e =>
    simp only [bitStep, LocalRule.apply, rule, Finset.mem_filter, Finset.mem_univ, true_and,
      IsLocal, encode, ofView, Fields.next, Fields.view]
    split_ifs <;> simp [decode]
  | _ => simp [bitStep, LocalRule.apply, rule, IsLocal, encode, ofView, Fields.next]

/-- **The factored extension of the transition matrix of a local function.** The extension at
`(u, v)` is a sum over the views, the control fields with the cells under the head pointers, of
a product over all bit positions. -/
theorem eval_matrixExtension_bitStep {R : Type*} [CommRing R]
    (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k)
    (u v : Slot k b bq bin → R) :
    eval (Sum.elim u v) (matrixExtension (stepMatrix R (bitStep f))) =
      ∑ L, ∏ j, (rule f).factor L u v j :=
  (rule f).eval_matrixExtension_stepMatrix (view := fun a => (decode a).view)
    (matches_rule_iff f) (bitStep_eq_apply f) u v

/-- **The factored extension of the flat bit-string transition matrix.** In the row-major table
convention used by `MatrixPower`, the multilinear extension of `stepMatrix R (bitStepFin f)` at
`Fin.append u v` equals the same sum-of-products over local views evaluated at
`u ∘ slotEquiv` and `v ∘ slotEquiv`. -/
theorem eval_multilinearExtension_bitStepFin {R : Type*} [CommRing R]
    (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k)
    (u v : Fin (slotCount k b bq bin) → R) :
    eval (Fin.append u v) (multilinearExtension fun x :
        Fin (slotCount k b bq bin + slotCount k b bq bin) → Bool =>
          stepMatrix R (bitStepFin f)
            (x ∘ Fin.castAdd (slotCount k b bq bin))
            (x ∘ Fin.natAdd (slotCount k b bq bin))) =
      ∑ L, ∏ j, (rule f).factor L (u ∘ slotEquiv k b bq bin) (v ∘ slotEquiv k b bq bin) j :=
  (eval_multilinearExtension_stepMatrix_equiv (slotEquiv k b bq bin) (bitStep f) u v).trans
    (eval_matrixExtension_bitStep f _ _)

end Cslib.Interactive.GKR.ConfigEncoding
