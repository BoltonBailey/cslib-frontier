/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLayers
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Flat
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Algorithms.Lean.Sort.Bitonic.XorLayer

/-!
# Batcher row transitions on a closed butterfly

The high part of the comparator displacement chooses the physical lane route.
The low part selects the returning slot within its bucket. Each local comparison
therefore reads the two original row payloads even when both belong to one bucket.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Batcher

open Layers BitonicSort

variable {h low width : ℕ}

/-- The row at a given bucket and low offset. -/
def row (l : Lane h) (o : Offset low) : Fin (2 ^ (h + low)) :=
  (finProdFinEquiv (l, o)).cast (pow_add 2 h low).symm

/-- The absolute time of an offset in a lane of `2 ^ low` consecutive rows. -/
theorem row_val (l : Lane h) (o : Offset low) :
    (row l o).val = l.val * 2 ^ low + o.val :=
  (Nat.add_comm ..).trans (congrArg (· + o.val) (Nat.mul_comm ..))

/-- Split a whole row into its high-bit lane and low-bit offset. -/
def coordinates (h low : ℕ) : Fin (2 ^ (h + low)) ≃ Lane h × Offset low :=
  ((@finProdFinEquiv (2 ^ h) (2 ^ low)).trans (finCongr (pow_add 2 h low).symm)).symm

@[simp] theorem coordinates_row (l : Lane h) (o : Offset low) :
    coordinates h low (row l o) = (l, o) := (coordinates h low).apply_symm_apply (l, o)

private theorem row_div (l : Lane h) (o : Offset low) : (row l o).val / 2 ^ low = l.val :=
  congrArg (fun p => p.1.val) (coordinates_row l o)

private theorem row_mod (l : Lane h) (o : Offset low) : (row l o).val % 2 ^ low = o.val :=
  congrArg (fun p => p.2.val) (coordinates_row l o)

/-- Full row displacement of a rectangular Batcher layer, including the idle layers. -/
def displacement (d t : ℕ) : Fin (2 ^ d) :=
  if ha : t % d ≤ t / d ∧ t / d < d then
    ⟨2 ^ (t / d - t % d), Nat.pow_lt_pow_right Nat.one_lt_two (by omega)⟩
  else ⟨0, Nat.two_pow_pos _⟩

/-- Partner offset obtained by applying the low displacement bits. -/
def offsetAt (o : Offset low) (m : ℕ) : Offset low :=
  ⟨o.val ^^^ (m % 2 ^ low), Nat.xor_lt_two_pow o.isLt (Nat.mod_lt _ (Nat.two_pow_pos _))⟩

private theorem partner_row (l : Lane h) (o : Offset low) (m : Fin (2 ^ (h + low))) :
    (row ((route ((coordinates h low m).1) h).symm l) (offsetAt o m.val)).val =
      (row l o).val ^^^ m.val := by
  let s := (route ((coordinates h low m).1) h).symm l
  have lane : s.val = l.val ^^^ (m.val / 2 ^ low) :=
    route_end ((coordinates h low m).1) l
  have hd : (row s (offsetAt o m.val)).val / 2 ^ low = ((row l o).val ^^^ m.val) / 2 ^ low := by
    rw [row_div, Nat.xor_div_two_pow, row_div, lane]
  have hm : (row s (offsetAt o m.val)).val % 2 ^ low = ((row l o).val ^^^ m.val) % 2 ^ low := by
    rw [row_mod, Nat.xor_mod_two_pow, row_mod]
    rfl
  exact (Nat.ext_div_mod_iff (2 ^ low) _ _).mpr ⟨hd, hm⟩

/-- Compute the value for one side of a comparator using its two physical word inputs. -/
def compareAt {α κ : Type*} [LinearOrder κ] (key : α → κ)
    (d s sub i : ℕ) (own other : α) : α :=
  let e := s - sub
  let high := i.testBit e
  let upper := if high then own else other
  let lower := if high then other else own
  let inversion := decide (key upper < key lower)
  let swap := if dirFn d true (s + 1) (BitonicSort.low e i) then inversion else !inversion
  if swap then other else own

private theorem pick {α : Type*} {n : ℕ} (v : Fin n → α) (fallback : α) (i j : Fin n)
    (P : Prop) [Decidable P] :
    (if h : (if P then j.val else i.val) < n then v ⟨_, h⟩ else fallback) =
      if P then v j else v i := by
  by_cases hp : P <;> simp [hp]

private theorem flat_at {α κ : Type*} [LinearOrder κ] (key : α → κ)
    {d s sub : ℕ} (ha : sub ≤ s ∧ s < d) (v : Fin (2 ^ d) → α) (i : Fin (2 ^ d)) :
    flatBitonicLayer key d s sub true v i = compareAt key d s sub i.val (v i)
      (v ⟨partner (s - sub) i.val, partner_lt (by omega) i.isLt⟩) := by
  rw [flatBitonicLayer, ite_eq_left ha]
  simp only [swapLayer, swapSource, cmpFlag, compareAt]
  have hp := partner_lt (e := s - sub) (by omega : s - sub < d) i.isLt
  by_cases hb : i.val.testBit (s - sub) = true
  · have hle := Nat.ge_two_pow_of_testBit hb
    have hbound : i.val - 2 ^ (s - sub) < 2 ^ d := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    simp only [BitonicSort.low, hb, ↓reduceIte, Nat.sub_add_cancel hle, i.isLt, ↓reduceDIte,
      Fin.eta, hbound, Bool.ite_eq_true_distrib, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, not_lt, partner, Fin.mk_zero']
    split_ifs <;> exact pick v _ i ⟨_, hbound⟩ _
  · have hbound : i.val + 2 ^ (s - sub) < 2 ^ d := by simpa [partner, hb] using hp
    have hf : i.val.testBit (s - sub) = false := by simpa using hb
    simp only [BitonicSort.low, hf, Bool.false_eq_true, ↓reduceIte, hbound, ↓reduceDIte,
      i.isLt, Fin.eta, Bool.ite_eq_true_distrib, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, not_lt, partner, Fin.mk_zero']
    split_ifs <;> exact pick v _ i ⟨_, hbound⟩ _

/-- The rectangular Batcher schedule, using full payload comparisons in the bucket
and only the prescribed lane and offset for the remote word. -/
def schedule {κ : Type*} [LinearOrder κ] (key : BitString width → κ) (h low : ℕ) :
    Schedule h low width ((h + low) * (h + low)) where
  mask t := (coordinates h low (displacement (h + low) t.val)).1
  offset t o := offsetAt o (displacement (h + low) t.val).val
  update t l o a b :=
    let d := h + low
    if t.val % d ≤ t.val / d ∧ t.val / d < d then
      compareAt key d (t.val / d) (t.val % d) (row l o).val a b
    else a

private def reference {κ : Type*} [LinearOrder κ] (key : BitString width → κ) (d : ℕ)
    (x : Fin (2 ^ d) → BitString width) : ℕ → Fin (2 ^ d) → BitString width
  | 0 => x
  | n + 1 => flatBitonicLayer key d (n / d) (n % d) true (reference key d x n)

private theorem reference_last {κ : Type*} [LinearOrder κ] (key : BitString width → κ) (d : ℕ)
    (x : Fin (2 ^ d) → BitString width) :
    reference key d x (d * d) = flatBitonicSort key d d true x := by
  apply flatBitonicSort_of_layers key d d true (reference key d x)
  intro s hs sub hsub
  obtain ⟨hq, hr⟩ := (Nat.div_mod_unique (a := s * d + sub) (d := s)
    (Nat.zero_lt_of_lt hsub)).mpr ⟨by rw [Nat.mul_comm d, Nat.add_comm], hsub⟩
  rw [reference, hq, hr]

private theorem rows_reference {κ : Type*} [LinearOrder κ] (key : BitString width → κ)
    (x : Fin (2 ^ (h + low)) → BitString width) (t : Fin ((h + low) * (h + low) + 1)) :
    ∀ l o, rows (schedule key h low) (fun l o => x (row l o)) t l o =
      reference key (h + low) x t.val (row l o) := by
  induction t using Fin.induction with
  | zero => intro l o; rfl
  | succ t ih =>
    intro l o
    let d := h + low
    let s := t.val / d
    let sub := t.val % d
    change _ = flatBitonicLayer key d s sub true (reference key d x t.val) (row l o)
    rw [rows_succ, ih, ih]
    change (if sub ≤ s ∧ s < d then compareAt key d s sub (row l o).val
      (reference key d x t.val (row l o)) (reference key d x t.val
        (row ((route (coordinates h low (displacement d t.val)).1 h).symm l)
          (offsetAt o (displacement d t.val).val))) else reference key d x t.val (row l o)) = _
    by_cases ha : sub ≤ s ∧ s < d
    · rw [ite_eq_left ha, flat_at key ha]
      apply congrArg (compareAt key d s sub (row l o).val (reference key d x t.val (row l o)))
      apply congrArg (reference key d x t.val)
      apply Fin.ext
      change _ = partner (s - sub) (row l o).val
      rw [partner_row, ← xor_one_shiftLeft_eq_partner, Nat.shiftLeft_eq, one_mul]
      rw [displacement, dite_eq_left ha]
    · rw [ite_eq_right ha, flatBitonicLayer, ite_eq_right ha]

/-- The last local ports contain the full sorted words, including their payload. -/
theorem rows_last {κ : Type*} [LinearOrder κ] (key : BitString width → κ)
    (x : Fin (2 ^ (h + low)) → BitString width) (l : Lane h) (o : Offset low) :
    rows (schedule key h low) (fun l o => x (row l o)) (Fin.last _) l o =
      flatBitonicSort key (h + low) (h + low) true x (row l o) :=
  (rows_reference key x (Fin.last _) l o).trans (congrFun (reference_last key (h + low) x) _)

/-- The actual contraction of the closed degree-four network evaluates the terminal
bucket weights on Batcher-sorted rows for arbitrary input words. -/
theorem contraction_sort {κ R : Type*} [LinearOrder κ] [CommSemiring R] (hh : 0 < h)
    (key : BitString width → κ) (x : Fin (2 ^ (h + low)) → BitString width)
    (weight : Lane h → (Offset low → BitString width) → R) :
    let d := h + low
    let p := schedule key h low
    (network (fun s : Cell (d * d) low width => p.mask s.1) (fun _ _ => true)
      (factor p (fun l o => x (row l o)) weight)).contraction =
      ∏ l, weight l (fun o => flatBitonicSort key d d true x (row l o)) := by
  intro d p
  rw [Layers.contraction p hh]
  apply Finset.prod_congr rfl
  intro l _
  congr 1
  funext o
  exact rows_last key x l o

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Batcher
