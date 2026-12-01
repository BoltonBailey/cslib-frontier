/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.VertexEquality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The catalytic vertex-equality test on stored numbers

`Cslib.Catalytic.vertexEqProc` works on registers of residues, in types that depend on the
parameters. Here its memory is a record of lists of numbers, and its visits are passes over these
lists with a constant number of arithmetic operations per entry. The run follows that of
`vertexEqProc` (`nativeVertexProc_step`), so that it restores the memory and tests equality
(`run_nativeVertexProc`). The space of a visit is bounded in
`CslibFrontier.Computability.Catalytic.VertexEqualitySpace`.

## Main definitions

* `Cslib.Catalytic.Sweep`, `Cslib.Catalytic.Sweep.run`: a pass over a register, which adds
  multiples of the digits of a number to the register and a quadratic form in both to an
  accumulator.
* `Cslib.Catalytic.VertexWidths`, `Cslib.Catalytic.vertexWidths`: the parameters of the test.
* `Cslib.Catalytic.VertexMemory`, `Cslib.Catalytic.VertexMemory.ofState`: the stored memory, and
  that of a typed state.
* `Cslib.Catalytic.nativeVertexProc`: the test on stored numbers.

## Main results

* `Cslib.Catalytic.nativeVertexProc_step`: the test follows `Cslib.Catalytic.vertexEqProc`.
* `Cslib.Catalytic.run_nativeVertexProc`: it restores the memory and tests equality.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 9.6, Lemma 9.9 (`lem:fp-catalytic`), as for
  `CslibFrontier.Computability.Catalytic.VertexEquality`.
-/

@[expose] public section

namespace Cslib.Catalytic

/-- One pass over a register: the coefficients are residues modulo `top + 1`, and the digits of
the visited value are to the base `digitTop + 1`. -/
structure Sweep where
  /-- The modulus, minus one. -/
  top : ℕ
  /-- The base of the digits, minus one. -/
  digitTop : ℕ
  /-- The length of the register. -/
  len : ℕ
  /-- The multiple of the digits that is added to the register. -/
  mask : ℕ
  /-- The multiple of the squares of the digits that is added to the accumulator. -/
  norm : ℕ
  /-- The multiple of the inner product that is added to the accumulator. -/
  dot : ℕ

/-- The state of a pass: the register so far, the accumulator and the remaining digits. -/
structure SweepState where
  /-- The register entries that the pass has written. -/
  reg : List ℕ
  /-- The accumulator. -/
  acc : ℕ
  /-- The visited value without the digits that the pass has read. -/
  rest : ℕ

/-- One entry of a pass. -/
def Sweep.step (w : Sweep) (s : SweepState) (r : ℕ) : SweepState :=
  ⟨s.reg ++ [(r + w.mask * (s.rest % (w.digitTop + 1))) % (w.top + 1)],
    (s.acc + (w.norm * (s.rest % (w.digitTop + 1)) + w.dot * r) *
      (s.rest % (w.digitTop + 1))) % (w.top + 1),
    s.rest / (w.digitTop + 1)⟩

/-- A pass over a register. -/
def Sweep.run (w : Sweep) (reg : List ℕ) (acc v : ℕ) : SweepState :=
  (reg.take w.len).foldl w.step ⟨[], acc, v⟩

/-- The residues of a register. -/
def residues {M ℓ : ℕ} (R : Fin ℓ → ZMod M) : List ℕ := List.ofFn fun i => (R i).val

private theorem Sweep.foldl_eq {M ℓ : ℕ} (w : Sweep) (hM : w.top + 1 = M) (R : Fin ℓ → ZMod M)
    (out : List ℕ) (z : ZMod M) (v : ℕ) :
    (residues R).foldl w.step ⟨out, z.val, v⟩ =
      ⟨out ++ residues fun i : Fin ℓ =>
          R i + (w.mask : ZMod M) * (Radix.digit (w.digitTop + 1) v i : ZMod M),
        (z + ∑ i : Fin ℓ, ((w.norm : ZMod M) * (Radix.digit (w.digitTop + 1) v i : ZMod M) +
          w.dot * R i) * (Radix.digit (w.digitTop + 1) v i : ZMod M)).val,
        v / (w.digitTop + 1) ^ ℓ⟩ := by
  have : NeZero M := ⟨by omega⟩
  induction ℓ generalizing out z v with
  | zero => simp [residues]
  | succ ℓ ih =>
    have hstep : w.step ⟨out, z.val, v⟩ (R 0).val =
        ⟨out ++ [(R 0 + (w.mask : ZMod M) * (Radix.digit (w.digitTop + 1) v 0 : ZMod M)).val],
          (z + ((w.norm : ZMod M) * (Radix.digit (w.digitTop + 1) v 0 : ZMod M) +
            w.dot * R 0) * (Radix.digit (w.digitTop + 1) v 0 : ZMod M)).val,
          v / (w.digitTop + 1)⟩ := by
      simp only [Sweep.step, hM, ← ZMod.val_natCast]
      push_cast
      simp [Radix.digit]
    have hres : residues R = (R 0).val :: residues fun i : Fin ℓ => R i.succ := by
      simp [residues, List.ofFn_succ]
    rw [hres, List.foldl_cons, hstep, ih]
    simp only [residues, List.ofFn_succ, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      Radix.digit, List.append_assoc, List.singleton_append, Nat.div_div_eq_div_mul, pow_succ',
      add_assoc]

/-- A pass over the residues of a register. -/
private theorem Sweep.run_eq {M ℓ : ℕ} (w : Sweep) (hM : w.top + 1 = M) (hℓ : w.len = ℓ)
    (R : Fin ℓ → ZMod M) (z : ZMod M) (v : ℕ) :
    ((w.run (residues R) z.val v).reg, (w.run (residues R) z.val v).acc) =
      (residues fun i : Fin ℓ =>
          R i + (w.mask : ZMod M) * (Radix.digit (w.digitTop + 1) v i : ZMod M),
        (z + ∑ i : Fin ℓ, ((w.norm : ZMod M) * (Radix.digit (w.digitTop + 1) v i : ZMod M) +
          w.dot * R i) * (Radix.digit (w.digitTop + 1) v i : ZMod M)).val) := by
  rw [Sweep.run, List.take_of_length_le (by simp [residues, hℓ]), w.foldl_eq hM]
  rfl

/-- The pass of the squared-distance test at a phase, with the sign of the test. -/
def sqDistSweep (top digitTop len : ℕ) (neg : Bool) (p : Fin 4) : Sweep where
  top := top
  digitTop := digitTop
  len := len
  mask := if p.val = 0 then 1 else if p.val = 2 then top else 0
  norm := if p.val < 2 then (if neg then top else 1) else 0
  dot := if p.val = 1 then (if neg then 2 else top * 2)
    else if p.val = 3 then (if neg then top * 2 else 2) else 0

private theorem sqDistSweep_eq {M ℓ top digitTop len : ℕ} (hM : top + 1 = M) (hℓ : len = ℓ)
    (neg : Bool) (p : Fin 4) (R : Fin ℓ → ZMod M) (z : ZMod M) (v : ℕ) :
    (((sqDistSweep top digitTop len neg p).run (residues R) z.val v).reg,
      ((sqDistSweep top digitTop len neg p).run (residues R) z.val v).acc) =
    let T := (sqDistProc (if neg then -1 else 1) () (fun v (i : Fin ℓ) =>
      (Radix.digit (digitTop + 1) v i : ZMod M))).step p v (fun _ : Unit => R, z)
    (residues (T.1 ()), T.2.val) := by
  have htop : (top : ZMod M) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_self M ▸ congrArg Nat.cast hM)
  rw [Sweep.run_eq _ (M := M) hM hℓ]
  fin_cases p <;> cases neg <;>
    simp [sqDistSweep, sqDistProc, htop, dotProduct, Finset.mul_sum, Finset.sum_add_distrib,
      sub_eq_add_neg, mul_add, mul_assoc, mul_comm, mul_left_comm] <;>
    rfl

/-- The moduli, the digit bases and the register lengths of the vertex test, the moduli and bases
minus one. -/
structure VertexWidths where
  /-- The modulus of the first stage, minus one. -/
  top₁ : ℕ
  /-- The base of the digits of the first stage, minus one. -/
  digitTop₁ : ℕ
  /-- The length of the register of the first stage. -/
  len₁ : ℕ
  /-- The modulus of the second stage, minus one. -/
  top₂ : ℕ
  /-- The base of the digits of the second stage, minus one. -/
  digitTop₂ : ℕ
  /-- The length of the register of the second stage. -/
  len₂ : ℕ

/-- The widths of the vertex test with key table of size `O(B)` on identifiers of `n` bits. -/
def vertexWidths (B n : ℕ) : VertexWidths where
  top₁ := 2 ^ outerAccBits B n - 1
  digitTop₁ := 2 ^ outerChunkBits B - 1
  len₁ := outerDigits B n
  top₂ := 2 ^ innerAccBits B n - 1
  digitTop₂ := 2 ^ innerChunkBits B - 1
  len₂ := innerDigits B n

/-- The shared memory of the vertex test: the registers and accumulators of the two stages and
the key table, as numbers. -/
structure VertexMemory where
  /-- The register of the first stage. -/
  reg₁ : List ℕ
  /-- The accumulator of the first stage. -/
  acc₁ : ℕ
  /-- The register of the second stage. -/
  reg₂ : List ℕ
  /-- The accumulator of the second stage. -/
  acc₂ : ℕ
  /-- The key table. -/
  table : List ℕ

/-- The stored form of a catalytic state. -/
def VertexMemory.ofState {B n : ℕ} (T : VertexCatState B n) : VertexMemory :=
  let (T₁, T₂, W) := T
  { reg₁ := residues (T₁.1 ())
    acc₁ := T₁.2.val
    reg₂ := residues (T₂.1 ())
    acc₂ := T₂.2.val
    table := List.ofFn fun i : Fin (2 ^ innerAccBits B n) => (W (i : ℕ)).val }

/-- The visit of the key test at a phase. -/
def VertexMemory.key (p : Fin 4) (s : VertexMemory × ZMod 2) : VertexMemory × ZMod 2 :=
  if p.val % 2 = 0 then
    ({ s.1 with table := s.1.table.set s.1.acc₂ (1 - s.1.table.getD s.1.acc₂ 0) }, s.2)
  else (s.1, s.2 + s.1.table.getD s.1.acc₂ 0)

/-- The visit of the second stage at a phase. -/
def VertexMemory.inner (w : VertexWidths) (neg : Bool) (p : Fin 4) (s : VertexMemory) :
    VertexMemory :=
  let r := (sqDistSweep w.top₂ w.digitTop₂ w.len₂ neg p).run s.reg₂ s.acc₂ s.acc₁
  { s with reg₂ := r.reg, acc₂ := r.acc }

/-- The visit of the first stage at a phase. -/
def VertexMemory.outer (w : VertexWidths) (neg : Bool) (p : Fin 4) (v : ℕ) (s : VertexMemory) :
    VertexMemory :=
  let r := (sqDistSweep w.top₁ w.digitTop₁ w.len₁ neg p).run s.reg₁ s.acc₁ v
  { s with reg₁ := r.reg, acc₁ := r.acc }

/-- The phases of the three tests that a phase of the vertex test combines. -/
structure VertexPhase where
  /-- The phase of the key test. -/
  key : Fin 4
  /-- The phase of the second stage. -/
  inner : Fin 4
  /-- The phase of the first stage. -/
  outer : Fin 4

/-- The digits of a phase to the base four. -/
def vertexPhase (p : Fin 64) : VertexPhase :=
  ⟨⟨p.val / 16, by omega⟩, ⟨p.val / 4 % 4, by omega⟩, ⟨p.val % 4, by omega⟩⟩

/-- The key test at the start of a block of sixteen visits. -/
def VertexMemory.keyStep (p : Fin 64) (s : VertexMemory × ZMod 2) : VertexMemory × ZMod 2 :=
  if p.val % 16 = 0 then VertexMemory.key (vertexPhase p).key s else s

/-- The second stage at the start of a block of four visits. -/
def VertexMemory.innerStep (w : VertexWidths) (p : Fin 64) (s : VertexMemory) : VertexMemory :=
  if p.val % 4 = 0 then
    s.inner w (decide ((vertexPhase p).key.val % 2 = 1)) (vertexPhase p).inner
  else s

/-- The visit of the vertex test at a phase, on stored numbers. -/
def VertexMemory.step (w : VertexWidths) (p : Fin 64) (v : ℕ) (s : VertexMemory × ZMod 2) :
    VertexMemory × ZMod 2 :=
  let s := VertexMemory.keyStep p s
  ((s.1.innerStep w p).outer w (decide ((vertexPhase p).inner.val % 2 = 1))
    (vertexPhase p).outer v, s.2)

/-- The vertex test on stored numbers. -/
def nativeVertexProc (w : VertexWidths) : ExcursionProc 64 ℕ (VertexMemory × ZMod 2) where
  side p := decide (p.val % 2 = 1)
  step := VertexMemory.step w

section Typed

variable (B n : ℕ)

/-- The key test of a typed state. -/
private def typedKey (p : Fin 64) (s : VertexCatState B n × ZMod 2) :
    VertexCatState B n × ZMod 2 :=
  if p.val % 16 = 0 then
    let r := (keyTestProc (1 : ZMod 2) id).step (vertexPhase p).key s.1.2.1.2 (s.1.2.2, s.2)
    ((s.1.1, s.1.2.1, r.1), r.2)
  else s

/-- The second stage of a typed state. -/
private def typedInner (p : Fin 64) (s : VertexCatState B n) : VertexCatState B n :=
  if p.val % 4 = 0 then
    (s.1, (sqDistProc (if decide ((vertexPhase p).key.val % 2 = 1) then -1 else 1) ()
      fun (z : ℕ) (i : Fin (innerDigits B n)) =>
        ((Radix.digit (2 ^ innerChunkBits B) z i : ℕ) : ZMod (2 ^ innerAccBits B n))).step
      (vertexPhase p).inner s.1.2.val s.2.1, s.2.2)
  else s

/-- The first stage of a typed state. -/
private def typedOuter (p : Fin 64) (v : ℕ) (s : VertexCatState B n) : VertexCatState B n :=
  ((sqDistProc (if decide ((vertexPhase p).inner.val % 2 = 1) then -1 else 1) ()
      fun (z : ℕ) (i : Fin (outerDigits B n)) =>
        ((Radix.digit (2 ^ outerChunkBits B) z i : ℕ) : ZMod (2 ^ outerAccBits B n))).step
      (vertexPhase p).outer v s.1, s.2)

private theorem vertexEqProc_step (p : Fin 64) (v : ℕ) (s : VertexCatState B n × ZMod 2) :
    (vertexEqProc B n).step p v s =
      (typedOuter B n p v (typedInner B n p (typedKey B n p s).1), (typedKey B n p s).2) := by
  obtain ⟨⟨T₁, T₂, W⟩, l⟩ := s
  fin_cases p <;> rfl

private theorem vertexEqProc_side (p : Fin 64) :
    (vertexEqProc B n).side p = decide (p.val % 2 = 1) := by
  fin_cases p <;> rfl

private theorem ofState_key (p : Fin 64) (s : VertexCatState B n × ZMod 2) :
    VertexMemory.keyStep p (.ofState s.1, s.2) =
      (.ofState (typedKey B n p s).1, (typedKey B n p s).2) := by
  unfold VertexMemory.keyStep typedKey
  by_cases h : p.val % 16 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨⟨T₁, T₂, W⟩, l⟩ := s
    generalize (vertexPhase p).key = q
    have hget : (VertexMemory.ofState (B := B) (n := n) (T₁, T₂, W)).table.getD T₂.2.val 0 =
        (W T₂.2).val := by
      simp [VertexMemory.ofState, List.getD_eq_getElem?_getD, ZMod.val_lt]
    have hset (b : ZMod 2) (hb : b.val = 1 - (W T₂.2).val) :
        (VertexMemory.ofState (B := B) (n := n) (T₁, T₂, W)).table.set T₂.2.val
            (1 - (W T₂.2).val) =
          (VertexMemory.ofState (B := B) (n := n) (T₁, T₂, Function.update W T₂.2 b)).table := by
      refine List.ext_getElem (by simp [VertexMemory.ofState]) fun i h₁ h₂ => ?_
      have hi : i < 2 ^ innerAccBits B n := by simpa [VertexMemory.ofState] using h₂
      rw [List.getElem_set]
      simp only [VertexMemory.ofState, List.getElem_ofFn]
      by_cases hiz : T₂.2.val = i
      · subst hiz
        simp [hb]
      · have : ((i : ℕ) : ZMod (2 ^ innerAccBits B n)) ≠ T₂.2 := fun e => hiz (by
          rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt hi])
        rw [ite_eq_right hiz, Function.update_of_ne this]
    have hadd : ∀ b : ZMod 2, (b + 1).val = 1 - b.val ∧ (b - 1).val = 1 - b.val := by decide
    have hsub : ∀ a b : ZMod 2, a + b = a - b := by decide
    have hacc : (VertexMemory.ofState (B := B) (n := n) (T₁, T₂, W)).acc₂ = T₂.2.val := rfl
    simp only [VertexMemory.key, hacc, hget, ZMod.natCast_val, ZMod.cast_id', id_eq]
    fin_cases q
    · simp only [hset _ (hadd (W T₂.2)).1]
      rfl
    · rfl
    · simp only [hset _ (hadd (W T₂.2)).2]
      rfl
    · simp only [hsub]
      rfl
  · rw [ite_eq_right h, ite_eq_right h]

private theorem ofState_inner (p : Fin 64) (s : VertexCatState B n) :
    (VertexMemory.ofState s).innerStep (vertexWidths B n) p =
      .ofState (typedInner B n p s) := by
  unfold VertexMemory.innerStep typedInner
  by_cases h : p.val % 4 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    have hd : 2 ^ innerChunkBits B - 1 + 1 = 2 ^ innerChunkBits B :=
      Nat.sub_add_cancel Nat.one_le_two_pow
    have hs := sqDistSweep_eq (M := 2 ^ innerAccBits B n) (top := 2 ^ innerAccBits B n - 1)
      (digitTop := 2 ^ innerChunkBits B - 1) (len := innerDigits B n)
      (Nat.sub_add_cancel Nat.one_le_two_pow) rfl (decide ((vertexPhase p).key.val % 2 = 1))
      (vertexPhase p).inner (s.2.1.1 ()) s.2.1.2 s.1.2.val
    rw [hd, Prod.ext_iff] at hs
    obtain ⟨h₁, h₂⟩ := hs
    dsimp only at h₁ h₂
    simp only [VertexMemory.inner, VertexMemory.ofState, vertexWidths, h₁, h₂]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem ofState_outer (p : Fin 64) (v : ℕ) (s : VertexCatState B n) :
    (VertexMemory.ofState s).outer (vertexWidths B n)
        (decide ((vertexPhase p).inner.val % 2 = 1)) (vertexPhase p).outer v =
      .ofState (typedOuter B n p v s) := by
  have hd : 2 ^ outerChunkBits B - 1 + 1 = 2 ^ outerChunkBits B :=
    Nat.sub_add_cancel Nat.one_le_two_pow
  have hs := sqDistSweep_eq (M := 2 ^ outerAccBits B n) (top := 2 ^ outerAccBits B n - 1)
    (digitTop := 2 ^ outerChunkBits B - 1) (len := outerDigits B n)
    (Nat.sub_add_cancel Nat.one_le_two_pow) rfl (decide ((vertexPhase p).inner.val % 2 = 1))
    (vertexPhase p).outer (s.1.1 ()) s.1.2 v
  rw [hd, Prod.ext_iff] at hs
  obtain ⟨h₁, h₂⟩ := hs
  dsimp only at h₁ h₂
  simp only [VertexMemory.outer, VertexMemory.ofState, vertexWidths, h₁, h₂]
  rfl

/-- The vertex test on stored numbers follows the typed test. -/
theorem nativeVertexProc_step (p : Fin 64) (v : ℕ) (s : VertexCatState B n × ZMod 2) :
    (nativeVertexProc (vertexWidths B n)).step p v (.ofState s.1, s.2) =
      (.ofState ((vertexEqProc B n).step p v s).1, ((vertexEqProc B n).step p v s).2) := by
  rw [vertexEqProc_step]
  simp only [nativeVertexProc, VertexMemory.step, ofState_key, ofState_inner, ofState_outer]

/-- The vertex test on stored numbers restores the memory and adds the truth value of the
equality to the local bit. -/
theorem run_nativeVertexProc {x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (T : VertexCatState B n) (l : ZMod 2) :
    (nativeVertexProc (vertexWidths B n)).run x y (.ofState T, l) =
      (.ofState T, l + if x = y then 1 else 0) := by
  have h := run_vertexEqProc hx hy T l
  simp only [ExcursionProc.run, Fin.foldl_eq_finRange_foldl] at h ⊢
  have hhom := List.foldl_hom (l := List.finRange 64) (init := (T, l))
    (fun s : VertexCatState B n × ZMod 2 => (VertexMemory.ofState s.1, s.2))
    (g₁ := fun s p => (vertexEqProc B n).step p (bif (vertexEqProc B n).side p then y else x) s)
    (g₂ := fun s p => (nativeVertexProc (vertexWidths B n)).step p
      (bif (nativeVertexProc (vertexWidths B n)).side p then y else x) s)
    fun s p => by
      rw [nativeVertexProc_step, vertexEqProc_side]
      rfl
  rw [hhom, h]

end Typed

end Cslib.Catalytic
