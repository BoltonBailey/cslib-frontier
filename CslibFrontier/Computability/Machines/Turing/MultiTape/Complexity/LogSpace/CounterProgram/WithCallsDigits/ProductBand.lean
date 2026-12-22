/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Multiplication
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Band sums of the product of signed-digit streams as counter programs

The product of signed-digit streams by minimum-index dyadic bands
(`Cslib.SignedDigitStream.mulApprox`) needs, for each band `k`, the windowed band sum
`Cslib.SignedDigitStream.bandWindowSum` modulo `2 ^ (4 + bandMargin k)`. This file computes it as
a loop of a counter program with calls that asks the operand digit procedures for the digits of
each retained pair. The loop runs over the smaller index `m` of a pair and the offset `e` of its
diagonal `t + bandMargin k - e` below the top one (`bandWindowSum_eq`).

The place register holds the request place `t` between pairs. For a pair, the program moves it to
the larger index and asks there with only small registers waiting. Then it saves `t`, computed from
there, in a local register and asks at the smaller index, where `t` is paid by how far that index
lies below `t`. So the call budget is `D * t + const` for `8 ≤ D` (`bandNeed_of`).

## Main results

* `Turing.CounterProgram.WithCalls.Digits.bandWindowSum_eq`: the band sum by the smaller index
  and the offset of the diagonal.
* `Turing.CounterProgram.WithCalls.Digits.bandLoop_runs_band`: the loop adds the band sum of band
  `k` to a residue modulo `2 ^ (4 + bandMargin k)`.
* `Turing.CounterProgram.WithCalls.Digits.bandNeed_of`: the budget of its calls.

-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM Finset

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-! ### The band sum by the smaller index -/

/-- The two terms of the band sum with the smaller index `m` on the diagonal `s`, at the weight
`2 ^ e`: `x m * y (s - m)` if `m ≤ s - m`, and `x (s - m) * y m` if `m < s - m`. -/
@[expose] def pairVal (x y : ℕ → ℤ) (s m e : ℕ) : ℤ :=
  ((if 2 * m ≤ s then x m * y (s - m) else 0) + (if 2 * m < s then x (s - m) * y m else 0)) *
    2 ^ e

/-- The windowed band sum (`Cslib.SignedDigitStream.bandWindowSum` for `q = 4`) summed over the
smaller index `m` of the band and the offset `e` from the top diagonal `t + bandMargin k`. -/
theorem bandWindowSum_eq (x y : ℕ → ℤ) (t k : ℕ) :
    bandWindowSum x y t 4 k = ∑ m ∈ Ico (bandStart k) (bandEnd k),
      ∑ e ∈ range (min (bandMargin k + 4) (t + bandMargin k + 1)),
        pairVal x y (t + bandMargin k - e) m e := by
  unfold bandWindowSum bandWindowPairs bandPairs
  generalize bandStart k = a, bandEnd k = c, bandMargin k = h
  simp only [pairVal, add_mul, sum_add_distrib, ← sum_product', ite_mul, zero_mul]
  conv_lhs => rw [← sum_filter_add_sum_filter_not _ (fun p : ℕ × ℕ => p.1 ≤ p.2)]
  rw [← sum_filter, ← sum_filter]
  congr 1
  · refine sum_nbij' (fun p => (p.1, t + h - (p.1 + p.2))) (fun q => (q.1, t + h - q.2 - q.1))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_range, mem_Ico] at hp ⊢
      omega
    · intro q hq
      simp only [mem_filter, mem_product, mem_range, mem_Ico] at hq ⊢
      omega
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      ext <;> simp; omega
    · intro q hq
      simp only [mem_filter, mem_product, mem_range, mem_Ico] at hq
      ext <;> simp; omega
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      rw [show t + h - (t + h - (p.1 + p.2)) - p.1 = p.2 by omega]
  · refine sum_nbij' (fun p => (p.2, t + h - (p.1 + p.2))) (fun q => (t + h - q.2 - q.1, q.1))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_range, mem_Ico] at hp ⊢
      omega
    · intro q hq
      simp only [mem_filter, mem_product, mem_range, mem_Ico] at hq ⊢
      omega
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      ext <;> simp; omega
    · intro q hq
      simp only [mem_filter, mem_product, mem_range, mem_Ico] at hq
      ext <;> simp; omega
    · intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      rw [show t + h - (t + h - (p.1 + p.2)) - p.2 = p.1 by omega]

/-! ### Registers -/

/-- The local registers of the product: `r0` scratch, `c1` and `c2` the codes of the digits of a
pair, `T` the saved place, `m` the smaller index, `e` the offset from the top diagonal, `A` the
accumulated residue, `M` the modulus, `P = 2 ^ e`, `h` the band margin, `E` the bound of `e`, `be`
the end of the band, and `kk`, `aux` for the band loop. -/
structure Frame where
  /-- Register `0`. -/
  r0 : ℕ
  /-- Register `1`. -/
  c1 : ℕ
  /-- Register `2`. -/
  c2 : ℕ
  /-- Register `3`. -/
  T : ℕ
  /-- Register `4`. -/
  m : ℕ
  /-- Register `5`. -/
  e : ℕ
  /-- Register `6`. -/
  A : ℕ
  /-- Register `7`. -/
  M : ℕ
  /-- Register `8`. -/
  P : ℕ
  /-- Register `9`. -/
  h : ℕ
  /-- Register `10`. -/
  E : ℕ
  /-- Register `11`. -/
  be : ℕ
  /-- Register `12`. -/
  kk : ℕ
  /-- Register `13`. -/
  aux : ℕ

namespace Frame

/-- The registers of a frame as a list. -/
@[expose] def regs (f : Frame) : List ℕ :=
  [f.r0, f.c1, f.c2, f.T, f.m, f.e, f.A, f.M, f.P, f.h, f.E, f.be, f.kk, f.aux]

/-! Stated with `List.getD` for `simp [-List.getD_eq_getElem?_getD]` and `frame_norm`, which the
register proofs use; the `getElem?_regs_*` versions are in simp-normal form. -/

@[simp, nolint simpNF] theorem getD_regs_0 (f : Frame) : f.regs.getD 0 0 = f.r0 := rfl
@[simp, nolint simpNF] theorem getD_regs_1 (f : Frame) : f.regs.getD 1 0 = f.c1 := rfl
@[simp, nolint simpNF] theorem getD_regs_2 (f : Frame) : f.regs.getD 2 0 = f.c2 := rfl
@[simp, nolint simpNF] theorem getD_regs_3 (f : Frame) : f.regs.getD 3 0 = f.T := rfl
@[simp, nolint simpNF] theorem getD_regs_4 (f : Frame) : f.regs.getD 4 0 = f.m := rfl
@[simp, nolint simpNF] theorem getD_regs_5 (f : Frame) : f.regs.getD 5 0 = f.e := rfl
@[simp, nolint simpNF] theorem getD_regs_6 (f : Frame) : f.regs.getD 6 0 = f.A := rfl
@[simp, nolint simpNF] theorem getD_regs_7 (f : Frame) : f.regs.getD 7 0 = f.M := rfl
@[simp, nolint simpNF] theorem getD_regs_8 (f : Frame) : f.regs.getD 8 0 = f.P := rfl
@[simp, nolint simpNF] theorem getD_regs_9 (f : Frame) : f.regs.getD 9 0 = f.h := rfl
@[simp, nolint simpNF] theorem getD_regs_10 (f : Frame) : f.regs.getD 10 0 = f.E := rfl
@[simp, nolint simpNF] theorem getD_regs_11 (f : Frame) : f.regs.getD 11 0 = f.be := rfl
@[simp, nolint simpNF] theorem getD_regs_12 (f : Frame) : f.regs.getD 12 0 = f.kk := rfl
@[simp, nolint simpNF] theorem getD_regs_13 (f : Frame) : f.regs.getD 13 0 = f.aux := rfl

@[simp] theorem getElem?_regs_0 (f : Frame) : f.regs[0]? = some f.r0 := rfl
@[simp] theorem getElem?_regs_1 (f : Frame) : f.regs[1]? = some f.c1 := rfl
@[simp] theorem getElem?_regs_2 (f : Frame) : f.regs[2]? = some f.c2 := rfl
@[simp] theorem getElem?_regs_3 (f : Frame) : f.regs[3]? = some f.T := rfl
@[simp] theorem getElem?_regs_4 (f : Frame) : f.regs[4]? = some f.m := rfl
@[simp] theorem getElem?_regs_5 (f : Frame) : f.regs[5]? = some f.e := rfl
@[simp] theorem getElem?_regs_6 (f : Frame) : f.regs[6]? = some f.A := rfl
@[simp] theorem getElem?_regs_7 (f : Frame) : f.regs[7]? = some f.M := rfl
@[simp] theorem getElem?_regs_8 (f : Frame) : f.regs[8]? = some f.P := rfl
@[simp] theorem getElem?_regs_9 (f : Frame) : f.regs[9]? = some f.h := rfl
@[simp] theorem getElem?_regs_10 (f : Frame) : f.regs[10]? = some f.E := rfl
@[simp] theorem getElem?_regs_11 (f : Frame) : f.regs[11]? = some f.be := rfl
@[simp] theorem getElem?_regs_12 (f : Frame) : f.regs[12]? = some f.kk := rfl
@[simp] theorem getElem?_regs_13 (f : Frame) : f.regs[13]? = some f.aux := rfl

@[simp] theorem write_regs_0 (f : Frame) (v : ℕ) :
    write f.regs 0 v = { f with r0 := v }.regs := rfl
@[simp] theorem write_regs_1 (f : Frame) (v : ℕ) :
    write f.regs 1 v = { f with c1 := v }.regs := rfl
@[simp] theorem write_regs_2 (f : Frame) (v : ℕ) :
    write f.regs 2 v = { f with c2 := v }.regs := rfl
@[simp] theorem write_regs_3 (f : Frame) (v : ℕ) :
    write f.regs 3 v = { f with T := v }.regs := rfl
@[simp] theorem write_regs_4 (f : Frame) (v : ℕ) :
    write f.regs 4 v = { f with m := v }.regs := rfl
@[simp] theorem write_regs_5 (f : Frame) (v : ℕ) :
    write f.regs 5 v = { f with e := v }.regs := rfl
@[simp] theorem write_regs_6 (f : Frame) (v : ℕ) :
    write f.regs 6 v = { f with A := v }.regs := rfl
@[simp] theorem write_regs_7 (f : Frame) (v : ℕ) :
    write f.regs 7 v = { f with M := v }.regs := rfl
@[simp] theorem write_regs_8 (f : Frame) (v : ℕ) :
    write f.regs 8 v = { f with P := v }.regs := rfl
@[simp] theorem write_regs_9 (f : Frame) (v : ℕ) :
    write f.regs 9 v = { f with h := v }.regs := rfl
@[simp] theorem write_regs_10 (f : Frame) (v : ℕ) :
    write f.regs 10 v = { f with E := v }.regs := rfl
@[simp] theorem write_regs_11 (f : Frame) (v : ℕ) :
    write f.regs 11 v = { f with be := v }.regs := rfl
@[simp] theorem write_regs_12 (f : Frame) (v : ℕ) :
    write f.regs 12 v = { f with kk := v }.regs := rfl
@[simp] theorem write_regs_13 (f : Frame) (v : ℕ) :
    write f.regs 13 v = { f with aux := v }.regs := rfl

@[simp] theorem length_regs (f : Frame) : f.regs.length = 14 := rfl

@[simp] theorem eval_decodeExpr (f : Frame) : decodeExpr.eval f.regs = decodeCode f.c1 f.c2 f.r0 :=
  rfl

theorem forall_mem_regs {p : ℕ → Prop} (f : Frame) :
    (∀ v ∈ f.regs, p v) ↔ p f.r0 ∧ p f.c1 ∧ p f.c2 ∧ p f.T ∧ p f.m ∧ p f.e ∧ p f.A ∧ p f.M ∧
      p f.P ∧ p f.h ∧ p f.E ∧ p f.be ∧ p f.kk ∧ p f.aux := by
  simp [regs]

end Frame

/-- The frame of `14` zero registers. -/
@[expose] def zeroFrame : Frame := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `RoomB W G pl J B g`: the global registers `g` with any place up to `J` in the place register
and at most `16` local registers below `2 ^ B` fit the widths `W` and `G`. -/
@[expose] def RoomB (W G pl J B : ℕ) (g : List ℕ) : Prop :=
  ∀ j ≤ J, ∀ r : List ℕ, r.length ≤ 16 → (∀ v ∈ r, v < 2 ^ B) → Fits W G (write g pl j, r)

theorem roomB_of_le {pl J B : ℕ} {g : List ℕ} (hW : 16 * (2 * B + 1) ≤ W)
    (hG : ∀ j ≤ J, width (write g pl j) ≤ G) : RoomB W G pl J B g :=
  fun j hj _ hl hr => ⟨hG j hj, (width_le_of_bound hl hr).trans hW⟩

theorem RoomB.frame {pl J B : ℕ} {g : List ℕ} (hR : RoomB W G pl J B g) {j : ℕ} (hj : j ≤ J)
    (f : Frame) (hf : ∀ v ∈ f.regs, v < 2 ^ B) : Fits W G (write g pl j, f.regs) :=
  hR j hj _ (by simp) hf

/-- A loop through the states `st 0, …, st n`. -/
theorem runs_loop_count {a b : Expr} {s : Stmt} {N n : ℕ} (st : ℕ → List ℕ × List ℕ)
    (hlt : ∀ i < n, a.eval (st i).2 < b.eval (st i).2) (hge : b.eval (st n).2 ≤ a.eval (st n).2)
    (hfit : Fits W G (st n)) (hs : ∀ i < n, P.Runs w W G s (st i) N (st (i + 1))) :
    P.Runs w W G (.loop a b s) (st 0) N (st n) := by
  suffices ∀ i ≤ n, P.Runs w W G (.loop a b s) (st (n - i)) N (st n) by simpa using this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => .loop_ge hfit hge
  | succ i ih =>
    intro hi
    have h := hs (n - (i + 1)) (by omega)
    rw [show n - (i + 1) + 1 = n - i by omega] at h
    exact .loop_lt (hlt _ (by omega)) h (ih (by omega))

/-- An assignment to an explicit end state. -/
theorem runs_assign_eq {i : ℕ} {e : Expr} {g r r' : List ℕ} {n : ℕ} (h₁ : Fits W G (g, r))
    (h₂ : Fits W G (g, r')) (h : write r i (e.eval r) = r') :
    P.Runs w W G (.assign i e) (g, r) n (g, r') := h ▸ .assign h₁ (h ▸ h₂)

/-- A store to an explicit end state. -/
theorem runs_store_eq {j : ℕ} {e : Expr} {g g' r : List ℕ} {n : ℕ} (h₁ : Fits W G (g, r))
    (h₂ : Fits W G (g', r)) (h : write g j (e.eval r) = g') :
    P.Runs w W G (.store j e) (g, r) n (g', r) := h ▸ .store h₁ (h ▸ h₂)

/-- A sequence nested on the left runs as the sequence nested on the right. -/
theorem runs_seq_seq {s₁ s₂ s₃ : Stmt} {x y : List ℕ × List ℕ} {n : ℕ}
    (h : P.Runs w W G (.seq s₁ (.seq s₂ s₃)) x n y) :
    P.Runs w W G (.seq (.seq s₁ s₂) s₃) x n y := by
  obtain _ | _ | _ | _ | _ | _ | ⟨h₁, _ | _ | _ | _ | _ | _ | ⟨h₂, h₃⟩⟩ := h
  exact .seq (.seq h₁ h₂) h₃

/-- Prove that the registers of a frame are below a power of two by `omega`. -/
scoped macro (name := frameBound) "frame_bound" : tactic =>
  `(tactic| (simp only [Frame.forall_mem_regs]; omega))

/-- `frame_norm [hs]` brings the states of a run on the registers of a frame into frame form: it
evaluates the expressions on the frame registers, reads the place register back, and folds writes
of frame registers into the frame, rewriting with `hs` as well. -/
scoped syntax (name := frameNorm) "frame_norm" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

scoped macro_rules
  | `(tactic| frame_norm) => `(tactic| frame_norm [])
  | `(tactic| frame_norm [$args,*]) => `(tactic| simp only [Expr.eval_const, Expr.eval_reg,
      Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_div, Expr.eval_mod,
      Frame.getD_regs_0, Frame.getD_regs_1, Frame.getD_regs_2, Frame.getD_regs_3,
      Frame.getD_regs_4, Frame.getD_regs_5, Frame.getD_regs_6, Frame.getD_regs_7,
      Frame.getD_regs_8, Frame.getD_regs_9, Frame.getD_regs_10, Frame.getD_regs_11,
      Frame.getD_regs_12, Frame.getD_regs_13, Frame.write_regs_0, Frame.write_regs_1,
      Frame.write_regs_2, Frame.write_regs_3, Frame.write_regs_4, Frame.write_regs_5,
      Frame.write_regs_6, Frame.write_regs_7, Frame.write_regs_8, Frame.write_regs_9,
      Frame.write_regs_10, Frame.write_regs_11, Frame.write_regs_12, Frame.write_regs_13,
      Frame.eval_decodeExpr, getD_write_self, write_write, $args,*])

/-- `frame_fit [hs]` proves `Fits W G (write g pl j, f.regs)` after `frame_norm [hs]`, by
`RoomB.frame` from a hypothesis `RoomB W G pl J B g`, `omega` for `j ≤ J` and `frame_bound`, or
from a hypothesis that all frames below `2 ^ B` fit. -/
scoped syntax (name := frameFit) "frame_fit" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

scoped macro_rules
  | `(tactic| frame_fit) => `(tactic| frame_fit [])
  | `(tactic| frame_fit [$args,*]) => `(tactic| (
      try frame_norm [$args,*]
      first
        | exact RoomB.frame ‹_› (by omega) _ (by frame_bound)
        | exact ‹∀ f : Frame, (∀ u ∈ f.regs, u < 2 ^ _) → Fits _ _ (_, f.regs)› _ (by frame_bound)))

/-- `frame_step [hs]` runs the `assign`, `load` or `store` at the head of a straight-line program
on the registers of a frame, without unfolding named statements: it proves both `Fits` goals by
`frame_fit [hs]` and brings the next state into frame form by `frame_norm [hs]`. On the last
statement it leaves the equation of the end state, unless `frame_norm [hs]` closes it. -/
scoped syntax (name := frameStep) "frame_step" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

scoped macro_rules
  | `(tactic| frame_step) => `(tactic| frame_step [])
  | `(tactic| frame_step [$args,*]) => `(tactic| (
      first
        | with_reducible refine .seq (.assign ?_ ?_) ?_
        | with_reducible refine .seq (.load ?_ ?_) ?_
        | with_reducible refine .seq (.store ?_ ?_) ?_
        | with_reducible refine runs_of_end_eq (.assign ?_ ?_) ?_
        | with_reducible refine runs_of_end_eq (.load ?_ ?_) ?_
        | with_reducible refine runs_of_end_eq (.store ?_ ?_) ?_
      on_goal 1 => frame_fit [$args,*]
      on_goal 1 => frame_fit [$args,*]
      try frame_norm [$args,*]))

/-- `frame_steps [hs]` repeats `frame_step [hs]`, flattening nested sequences, up to the next call,
loop or conditional. -/
scoped syntax (name := frameSteps) "frame_steps" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

scoped macro_rules
  | `(tactic| frame_steps) => `(tactic| frame_steps [])
  | `(tactic| frame_steps [$args,*]) => `(tactic|
      repeat (first | with_reducible refine runs_seq_seq ?_ | frame_step [$args,*]))

/-! ### Powers of two -/

/-- Multiply local register `i` by `2 ^ e`, counting down `e` (local register `5`). -/
@[expose] def dblLoop (i : ℕ) : Stmt :=
  .loop (.const 0) (.reg 5) (.seq (.assign i (.mul (.const 2) (.reg i)))
    (.assign 5 (.sub (.reg 5) (.const 1))))

theorem dblLoop_m_runs {g : List ℕ} {B N : ℕ} {f : Frame}
    (hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (g, f'.regs))
    (hf : ∀ u ∈ f.regs, u < 2 ^ B) (hv : f.m * 2 ^ f.e < 2 ^ B) :
    P.Runs w W G (dblLoop 4) (g, f.regs) N (g, { f with m := f.m * 2 ^ f.e, e := 0 }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  have hle : ∀ j ≤ f.e, f.m * 2 ^ j ≤ f.m * 2 ^ f.e := fun j hj =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj)
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .const 0) (b := .reg 5)
    (s := .seq (.assign 4 (.mul (.const 2) (.reg 4))) (.assign 5 (.sub (.reg 5) (.const 1))))
    (N := N) (n := f.e) (fun j => (g, { f with m := f.m * 2 ^ j, e := f.e - j }.regs))
    (fun j hj => by simp [-List.getD_eq_getElem?_getD]; omega)
    (by simp [-List.getD_eq_getElem?_getD])
    (hF _ (by have := hle f.e le_rfl; frame_bound))
    (fun j hj => by
      have h₁ := hle j hj.le
      have h₂ := hle (j + 1) hj
      exact .seq (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with m := f.m * 2 ^ (j + 1), e := f.e - j } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, pow_succ, mul_comm, mul_left_comm]))
        (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with m := f.m * 2 ^ (j + 1), e := f.e - (j + 1) } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, Nat.sub_sub])))
  simpa [dblLoop] using h

theorem dblLoop_M_runs {g : List ℕ} {B N : ℕ} {f : Frame}
    (hF : ∀ f' : Frame, (∀ u ∈ f'.regs, u < 2 ^ B) → Fits W G (g, f'.regs))
    (hf : ∀ u ∈ f.regs, u < 2 ^ B) (hv : f.M * 2 ^ f.e < 2 ^ B) :
    P.Runs w W G (dblLoop 7) (g, f.regs) N (g, { f with M := f.M * 2 ^ f.e, e := 0 }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  have hle : ∀ j ≤ f.e, f.M * 2 ^ j ≤ f.M * 2 ^ f.e := fun j hj =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj)
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .const 0) (b := .reg 5)
    (s := .seq (.assign 7 (.mul (.const 2) (.reg 7))) (.assign 5 (.sub (.reg 5) (.const 1))))
    (N := N) (n := f.e) (fun j => (g, { f with M := f.M * 2 ^ j, e := f.e - j }.regs))
    (fun j hj => by simp [-List.getD_eq_getElem?_getD]; omega)
    (by simp [-List.getD_eq_getElem?_getD])
    (hF _ (by have := hle f.e le_rfl; frame_bound))
    (fun j hj => by
      have h₁ := hle j hj.le
      have h₂ := hle (j + 1) hj
      exact .seq (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with M := f.M * 2 ^ (j + 1), e := f.e - j } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, pow_succ, mul_comm, mul_left_comm]))
        (runs_assign_eq (hF _ (by frame_bound))
        (hF { f with M := f.M * 2 ^ (j + 1), e := f.e - (j + 1) } (by frame_bound))
        (by simp [-List.getD_eq_getElem?_getD, Nat.sub_sub])))
  simpa [dblLoop] using h

/-! ### One term -/

/-- `(A + (c₁ c₂ + 72 - 6 c₁ - 6 c₂) P + 36 M - 36 P) % M`: add `(c₁ - 6) (c₂ - 6) P` to the
residue `A` modulo `M`. -/
@[expose] def termExpr : Expr :=
  .mod (.sub (.add (.add (.reg 6) (.mul (.sub (.add (.mul (.reg 1) (.reg 2)) (.const 72))
    (.add (.mul (.const 6) (.reg 1)) (.mul (.const 6) (.reg 2)))) (.reg 8)))
    (.mul (.const 36) (.reg 7))) (.mul (.const 36) (.reg 8))) (.reg 7)

private theorem termVal {A M Q : ℕ} {a b : ℤ} (ha : IsSignedDigit a) (hb : IsSignedDigit b)
    (hQ : Q ≤ M) :
    (((A + (code a * code b + 72 - (6 * code a + 6 * code b)) * Q + 36 * M - 36 * Q) % M : ℕ) :
      ℤ) = ((A : ℤ) + b * a * Q) % M := by
  have h₁ := code_cast ha
  have h₂ := code_cast hb
  have ha' := isSignedDigit_iff_le.1 ha
  have hb' := isSignedDigit_iff_le.1 hb
  have hU : ((code a * code b + 72 - (6 * code a + 6 * code b) : ℕ) : ℤ) = a * b + 36 := by
    have : 6 * code a + 6 * code b ≤ code a * code b + 72 := by
      zify
      rw [h₁, h₂]
      nlinarith
    push_cast [this]
    rw [h₁, h₂]
    ring
  have hle : 36 * Q ≤ A + (code a * code b + 72 - (6 * code a + 6 * code b)) * Q + 36 * M := by
    nlinarith
  push_cast [hle, Nat.cast_sub hle]
  rw [hU, show (A : ℤ) + (a * b + 36) * Q + 36 * M - 36 * Q = (A + b * a * Q) + M * 36 by ring,
    Int.add_mul_emod_self_left]

/-- Add the term `xS m * xB (s - m) * 2 ^ e` of the diagonal `s = t + h - e` to the residue: move
the place register to `s - m` and ask `dB`, save the place `t` from there, move to `m` and ask `dS`,
and move back to `t`. -/
@[expose] def pairBlock (pl dB dS : ℕ) : Stmt :=
  .seq (.load 0 pl) <|
  .seq (.store pl (.sub (.sub (.add (.reg 0) (.reg 9)) (.reg 5)) (.reg 4))) <|
  .seq (.assign 0 (.const 0)) <| .seq (.call 1 dB []) <| .seq (.load 0 pl) <|
  .seq (.assign 3 (.sub (.add (.add (.reg 0) (.reg 4)) (.reg 5)) (.reg 9))) <|
  .seq (.assign 0 (.const 0)) <| .seq (.store pl (.reg 4)) <| .seq (.call 2 dS []) <|
  .seq (.store pl (.reg 3)) <| .seq (.assign 6 termExpr) <|
  .seq (.assign 1 (.const 0)) <| .seq (.assign 2 (.const 0)) (.assign 3 (.const 0))

theorem pairBlock_runs {pl dB dS J D b N B t : ℕ} {Ok : List ℕ → Prop}
    {xB xS : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hB : DigitProc P w W G pl dB Ok xB J D b) (hS : DigitProc P w W G pl dS Ok xS J D b)
    (hxB : IsSignedStream (xB g)) (hxS : IsSignedStream (xS g))
    (hR : RoomB W G pl J B g) {f : Frame} (hc1 : f.c1 = 0) (hc2 : f.c2 = 0) (hT : f.T = 0)
    (hem : f.e + f.m ≤ t + f.h) (hJ : t + f.h - f.e - f.m ≤ J) (ht : t ≤ J) (hmJ : f.m ≤ J)
    (hJB : J < 2 ^ B) (h13 : 13 ≤ 2 ^ B) (hf : ∀ v ∈ f.regs, v < 2 ^ B) (hM : 0 < f.M)
    (hPM : f.P ≤ f.M)
    (hN₁ : width { f with r0 := 0 }.regs + 1 + (D * (t + f.h - f.e - f.m) + b) ≤ N)
    (hN₂ : width { f with r0 := 0, c1 := code (xB g (t + f.h - f.e - f.m)), T := t }.regs + 1 +
      (D * f.m + b) ≤ N) :
    P.Runs w W G (pairBlock pl dB dS) (write g pl t, f.regs) N
      (write g pl t, { f with r0 := 0, A := ((f.A + xS g f.m * xB g (t + f.h - f.e - f.m) * f.P
        : ℤ) % f.M).toNat }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  have hcB := code_le (hxB (t + f.h - f.e - f.m))
  have hcS := code_le (hxS f.m)
  have hT' : t + f.h - f.e - f.m + f.m + f.e - f.h = t := by omega
  rw [← termVal (hxB _) (hxS _) hPM, Int.toNat_natCast]
  have := Nat.mod_lt (f.A + (code (xB g (t + f.h - f.e - f.m)) * code (xS g f.m) + 72 -
    (6 * code (xB g (t + f.h - f.e - f.m)) + 6 * code (xS g f.m))) * f.P + 36 * f.M - 36 * f.P) hM
  unfold pairBlock
  frame_steps
  have hfB : ∀ r, Fits W G (write g pl (t + f.h - f.e - f.m), r) → width r ≤ W := fun _ h => h.2
  refine .seq (hB.runs_call hg hJ (hfB _ (by frame_fit)) (hfB _ (by frame_fit)) hN₁) ?_
  frame_norm
  frame_steps [hT']
  have hfS : ∀ r, Fits W G (write g pl f.m, r) → width r ≤ W := fun _ h => h.2
  refine .seq (hS.runs_call hg hmJ (hfS _ (by frame_fit)) (hfS _ (by frame_fit)) hN₂) ?_
  frame_norm
  frame_steps [termExpr, hc1, hc2, hT]

/-! ### The offsets on the diagonals -/

/-- The residue modulo `M` of `a + z`. -/
@[expose] def addMod (a : ℕ) (z : ℤ) (M : ℕ) : ℕ := (((a : ℤ) + z) % M).toNat

theorem addMod_lt {M : ℕ} (hM : 0 < M) (a : ℕ) (z : ℤ) : addMod a z M < M := by
  unfold addMod
  have := Int.emod_nonneg ((a : ℤ) + z) (by omega : (M : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos ((a : ℤ) + z) (by omega : (0 : ℤ) < M)
  omega

theorem addMod_addMod {M : ℕ} (hM : 0 < M) (a : ℕ) (z₁ z₂ : ℤ) :
    addMod (addMod a z₁ M) z₂ M = addMod a (z₁ + z₂) M := by
  unfold addMod
  have := Int.emod_nonneg ((a : ℤ) + z₁) (by omega : (M : ℤ) ≠ 0)
  rw [Int.toNat_of_nonneg this, Int.emod_add_emod, add_assoc]

theorem addMod_zero {M a : ℕ} (ha : a < M) : addMod a 0 M = a := by
  unfold addMod
  rw [add_zero, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

/-- One offset `e`: add the terms of `pairVal` on the diagonal `t + h - e` and step `e` and
`P = 2 ^ e`. -/
@[expose] def eBody (pl dx dy : ℕ) : Stmt :=
  .seq (.load 0 pl) <|
  .seq (.ite (.mul (.const 2) (.reg 4)) (.sub (.add (.add (.reg 0) (.reg 9)) (.const 1)) (.reg 5))
    (pairBlock pl dy dx) (.assign 0 (.const 0))) <|
  .seq (.load 0 pl) <|
  .seq (.ite (.mul (.const 2) (.reg 4)) (.sub (.add (.reg 0) (.reg 9)) (.reg 5))
    (pairBlock pl dx dy) (.assign 0 (.const 0))) <|
  .seq (.assign 5 (.add (.reg 5) (.const 1))) (.assign 8 (.mul (.const 2) (.reg 8)))

/-- The budget of the calls of the band sum: the waiting registers at the call of the operand at
the larger index `t + h - e - m` and at the smaller index `m`. -/
@[expose] def BandNeed (f : Frame) (t D b N : ℕ) : Prop :=
  ∀ m e A c, f.m ≤ m → m < f.be → e < f.E → 2 * m ≤ t + f.h - e → A < f.M → c ≤ 12 →
    width { f with r0 := 0, c1 := 0, m := m, e := e, A := A, P := 2 ^ e }.regs + 1 +
      (D * (t + f.h - e - m) + b) ≤ N ∧
    width { f with r0 := 0, c1 := c, T := t, m := m, e := e, A := A, P := 2 ^ e }.regs + 1 +
      (D * m + b) ≤ N

theorem eBody_runs {pl dx dy J D b N B t m i a : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g))
    (hR : RoomB W G pl J B g) {f : Frame} (hc1 : f.c1 = 0) (hc2 : f.c2 = 0) (hT : f.T = 0)
    (hm : f.m ≤ m) (hmbe : m < f.be) (hi : i < f.E) (hiE : i ≤ t + f.h) (hMP : 2 ^ f.E ≤ f.M)
    (ht : t ≤ J) (hJB : J < 2 ^ B) (h13 : 13 ≤ 2 ^ B)
    (hf : ∀ v ∈ f.regs, v < 2 ^ B) (ha : a < f.M)
    (hidx : ∀ e < f.E, 2 * m ≤ t + f.h - e → m ≤ J ∧ t + f.h - e - m ≤ J)
    (hN : BandNeed f t D b N) :
    P.Runs w W G (eBody pl dx dy)
      (write g pl t, { f with r0 := 0, m := m, e := i, P := 2 ^ i, A := a }.regs) N
      (write g pl t, { f with
        r0 := 0, m := m, e := i + 1, P := 2 ^ (i + 1),
        A := addMod a (pairVal (x g) (y g) (t + f.h - i) m i) f.M }.regs) := by
  simp only [Frame.forall_mem_regs] at hf
  have hM0 : 0 < f.M := by omega
  have hPi : 2 ^ i ≤ 2 ^ f.E := Nat.pow_le_pow_right (by norm_num) hi.le
  have hPi' : 2 ^ (i + 1) ≤ 2 ^ f.E := Nat.pow_le_pow_right (by norm_num) hi
  set s := t + f.h - i with hs
  have hpair : ∀ {dB dS : ℕ} {xB xS : List ℕ → ℕ → ℤ} (a' : ℕ),
      DigitProc P w W G pl dB Ok xB J D b → DigitProc P w W G pl dS Ok xS J D b →
      IsSignedStream (xB g) → IsSignedStream (xS g) → a' < f.M → 2 * m ≤ s →
      P.Runs w W G (pairBlock pl dB dS)
        (write g pl t, { f with r0 := t, m := m, e := i, P := 2 ^ i, A := a' }.regs) N
        (write g pl t, { f with
          r0 := 0, m := m, e := i, P := 2 ^ i,
          A := addMod a' (xS g m * xB g (s - m) * 2 ^ i) f.M }.regs) := by
    intro dB dS xB xS a' hB hS hxB hxS ha' hms
    have hN' := hN m i a' (code (xB g (s - m))) hm hmbe hi hms ha' (code_le (hxB _))
    have := pairBlock_runs (f := { f with r0 := t, m := m, e := i, P := 2 ^ i, A := a' }) (t := t)
      hg hB hS hxB hxS hR hc1 hc2 hT (by dsimp only; omega) (by simpa using (hidx i hi hms).2) ht
      (by simpa using (hidx i hi hms).1) hJB h13 (by frame_bound) hM0 (by dsimp only; omega)
      (by simpa [hc1] using hN'.1) (by simpa [hc2] using hN'.2)
    simpa [addMod, hs] using this
  set a₁ := if 2 * m ≤ s then addMod a (x g m * y g (s - m) * 2 ^ i) f.M else a with ha₁
  set a₂ := if 2 * m < s then addMod a₁ (y g m * x g (s - m) * 2 ^ i) f.M else a₁ with ha₂
  have ha₁M : a₁ < f.M := by rw [ha₁]; split_ifs <;> first | exact addMod_lt hM0 _ _ | exact ha
  have ha₂M : a₂ < f.M := by rw [ha₂]; split_ifs <;> first | exact addMod_lt hM0 _ _ | exact ha₁M
  have hval : a₂ = addMod a (pairVal (x g) (y g) s m i) f.M := by
    rw [ha₂, ha₁]
    unfold pairVal
    by_cases h₁ : 2 * m ≤ s <;> by_cases h₂ : 2 * m < s <;>
      simp only [h₁, h₂, ↓reduceIte, addMod_addMod hM0]
    · congr 1; ring
    · congr 1; ring
    · omega
    · rw [zero_add, zero_mul, addMod_zero ha]
  rw [← hval]
  unfold eBody
  frame_step
  refine .seq (P := P) (x₁ := (write g pl t, { f with
    r0 := 0, m := m, e := i, P := 2 ^ i, A := a₁ }.regs)) ?_ ?_
  · by_cases h₁ : 2 * m ≤ s
    · refine .ite_lt (by frame_norm; omega) ?_
      simpa [ha₁, h₁] using hpair (xB := y) (xS := x) a hdy hdx hy hx ha h₁
    · exact .ite_ge (by frame_norm; omega) (by frame_step [ha₁, h₁, ↓reduceIte])
  frame_step
  refine .seq (P := P) (x₁ := (write g pl t, { f with
    r0 := 0, m := m, e := i, P := 2 ^ i, A := a₂ }.regs)) ?_ ?_
  · by_cases h₂ : 2 * m < s
    · refine .ite_lt (by frame_norm; omega) ?_
      simpa [ha₂, h₂] using hpair (xB := x) (xS := y) a₁ hdx hdy hx hy ha₁M (by omega)
    · exact .ite_ge (by frame_norm; omega) (by frame_step [ha₂, h₂, ↓reduceIte])
  frame_steps [← pow_succ']

/-- The loop over the offsets `e < E` from the top diagonal for the smaller index `m`. -/
@[expose] def eLoop (pl dx dy : ℕ) : Stmt := .loop (.reg 5) (.reg 10) (eBody pl dx dy)

theorem eLoop_runs {pl dx dy J D b N B t m a : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g))
    (hR : RoomB W G pl J B g) {f : Frame} (hc1 : f.c1 = 0) (hc2 : f.c2 = 0) (hT : f.T = 0)
    (hm : f.m ≤ m) (hmbe : m < f.be) (hE : f.E ≤ t + f.h + 1) (hMP : 2 ^ f.E ≤ f.M)
    (ht : t ≤ J) (hJB : J < 2 ^ B) (h13 : 13 ≤ 2 ^ B)
    (hf : ∀ v ∈ f.regs, v < 2 ^ B) (ha : a < f.M)
    (hidx : ∀ e < f.E, 2 * m ≤ t + f.h - e → m ≤ J ∧ t + f.h - e - m ≤ J)
    (hN : BandNeed f t D b N) :
    P.Runs w W G (eLoop pl dx dy)
      (write g pl t, { f with r0 := 0, m := m, e := 0, P := 1, A := a }.regs) N
      (write g pl t, { f with
        r0 := 0, m := m, e := f.E, P := 2 ^ f.E,
        A := addMod a (∑ e ∈ range f.E, pairVal (x g) (y g) (t + f.h - e) m e) f.M }.regs) := by
  have hM0 : 0 < f.M := by have := Nat.one_le_two_pow (n := f.E); omega
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .reg 5) (b := .reg 10)
    (s := eBody pl dx dy) (N := N) (n := f.E)
    (fun i => (write g pl t, { f with
      r0 := 0, m := m, e := i, P := 2 ^ i,
      A := addMod a (∑ e ∈ range i, pairVal (x g) (y g) (t + f.h - e) m e) f.M }.regs))
    (fun i hi => by simpa [-List.getD_eq_getElem?_getD] using hi)
    (by simp [-List.getD_eq_getElem?_getD])
    (hR.frame ht _ (by
      have := addMod_lt hM0 a (∑ e ∈ range f.E, pairVal (x g) (y g) (t + f.h - e) m e)
      simp only [Frame.forall_mem_regs] at hf ⊢
      omega))
    (fun i hi => by
      have := eBody_runs (i := i) (a := addMod a (∑ e ∈ range i,
        pairVal (x g) (y g) (t + f.h - e) m e) f.M) hg hdx hdy hx hy hR hc1 hc2 hT hm hmbe hi
        (by omega) hMP ht hJB h13 hf (addMod_lt hM0 _ _) hidx hN
      rwa [addMod_addMod hM0, ← sum_range_succ] at this)
  simpa [addMod_zero ha, eLoop] using h

/-- One smaller index `m`: the offsets, then the next `m`. -/
@[expose] def mBody (pl dx dy : ℕ) : Stmt :=
  .seq (eLoop pl dx dy) <| .seq (.assign 5 (.const 0)) <| .seq (.assign 8 (.const 1))
    (.assign 4 (.add (.reg 4) (.const 1)))

/-- **The band sum**: the loop over the smaller indices `m` from local register `4` up to the end
`be` of the band, adding the terms `pairVal` of the diagonals `t + h - e` for `e < E` to the
residue modulo `M`. -/
@[expose] def bandLoop (pl dx dy : ℕ) : Stmt := .loop (.reg 4) (.reg 11) (mBody pl dx dy)

theorem bandLoop_runs {pl dx dy J D b N B t a : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g))
    (hR : RoomB W G pl J B g) {f : Frame} (hc1 : f.c1 = 0) (hc2 : f.c2 = 0) (hT : f.T = 0)
    (hbe : f.m ≤ f.be) (hE : f.E ≤ t + f.h + 1) (hMP : 2 ^ f.E ≤ f.M)
    (ht : t ≤ J) (hJB : J < 2 ^ B) (h13 : 13 ≤ 2 ^ B)
    (hf : ∀ v ∈ f.regs, v < 2 ^ B) (ha : a < f.M)
    (hidx : ∀ m, f.m ≤ m → m < f.be → ∀ e < f.E, 2 * m ≤ t + f.h - e →
      m ≤ J ∧ t + f.h - e - m ≤ J)
    (hN : BandNeed f t D b N) :
    P.Runs w W G (bandLoop pl dx dy)
      (write g pl t, { f with r0 := 0, e := 0, P := 1, A := a }.regs) N
      (write g pl t, { f with
        r0 := 0, m := f.be, e := 0, P := 1,
        A := addMod a (∑ m ∈ Ico f.m f.be, ∑ e ∈ range f.E,
          pairVal (x g) (y g) (t + f.h - e) m e) f.M }.regs) := by
  have hM0 : 0 < f.M := by have := Nat.one_le_two_pow (n := f.E); omega
  have hfb := hf
  simp only [Frame.forall_mem_regs] at hfb
  have hPE : 2 ^ f.E < 2 ^ B := by omega
  have h := runs_loop_count (P := P) (w := w) (W := W) (G := G) (a := .reg 4) (b := .reg 11)
    (s := mBody pl dx dy) (N := N) (n := f.be - f.m)
    (fun i => (write g pl t, { f with
      r0 := 0, m := f.m + i, e := 0, P := 1,
      A := addMod a (∑ m ∈ Ico f.m (f.m + i), ∑ e ∈ range f.E,
        pairVal (x g) (y g) (t + f.h - e) m e) f.M }.regs))
    (fun i hi => by simp [-List.getD_eq_getElem?_getD]; omega)
    (by simp [-List.getD_eq_getElem?_getD]; omega)
    (hR.frame ht _ (by
      have := addMod_lt hM0 a (∑ m ∈ Ico f.m (f.m + (f.be - f.m)), ∑ e ∈ range f.E,
        pairVal (x g) (y g) (t + f.h - e) m e)
      simp only [Frame.forall_mem_regs]
      omega))
    (fun i hi => by
      have hl := eLoop_runs (m := f.m + i) (a := addMod a (∑ m ∈ Ico f.m (f.m + i),
        ∑ e ∈ range f.E, pairVal (x g) (y g) (t + f.h - e) m e) f.M) hg hdx hdy hx hy hR hc1 hc2
        hT (by omega) (by omega) hE hMP ht hJB h13 hf (addMod_lt hM0 _ _)
        (hidx (f.m + i) (by omega) (by omega)) hN
      rw [addMod_addMod hM0, ← sum_Ico_succ_top (by omega)] at hl
      have := addMod_lt hM0 a (∑ m ∈ Ico f.m (f.m + (i + 1)), ∑ e ∈ range f.E,
        pairVal (x g) (y g) (t + f.h - e) m e)
      exact .seq hl (by frame_steps [Nat.add_assoc]))
  simpa [addMod_zero ha, bandLoop, show f.m + (f.be - f.m) = f.be by omega] using h

/-- The band sum of band `k` (`Cslib.SignedDigitStream.bandWindowSum` for `q = 4`). -/
theorem bandLoop_runs_band {pl dx dy J D b N B t a k : ℕ} {Ok : List ℕ → Prop}
    {x y : List ℕ → ℕ → ℤ} {g : List ℕ} (hg : Ok g)
    (hdx : DigitProc P w W G pl dx Ok x J D b) (hdy : DigitProc P w W G pl dy Ok y J D b)
    (hx : IsSignedStream (x g)) (hy : IsSignedStream (y g))
    (hR : RoomB W G pl J B g) {f : Frame} (hc1 : f.c1 = 0) (hc2 : f.c2 = 0) (hT : f.T = 0)
    (hm : f.m = bandStart k) (hbe : f.be = bandEnd k) (hh : f.h = bandMargin k)
    (hE : f.E = min (f.h + 4) (t + f.h + 1)) (hM : f.M = 2 ^ (f.h + 4))
    (ht : t + 16 ≤ J) (hJB : J < 2 ^ B)
    (hf : ∀ v ∈ f.regs, v < 2 ^ B) (ha : a < f.M) (hN : BandNeed f t D b N) :
    P.Runs w W G (bandLoop pl dx dy)
      (write g pl t, { f with r0 := 0, e := 0, P := 1, A := a }.regs) N
      (write g pl t, { f with
        r0 := 0, m := f.be, e := 0, P := 1,
        A := addMod a (bandWindowSum (x g) (y g) t 4 k) f.M }.regs) := by
  have hbs := bandStart_lt_bandEnd k
  have hmar : bandMargin k = 16 + bandStart k / 4 := rfl
  have h := bandLoop_runs hg hdx hdy hx hy hR hc1 hc2 hT (by omega) (by omega)
    (by rw [hM]; exact Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega) hJB (by omega) hf
    ha (fun m h₁ h₂ e _ h₃ => ⟨by omega, by omega⟩) hN
  rwa [bandWindowSum_eq, ← hm, ← hbe, ← hh, ← hE]

/-! ### The budget of the band sum -/

theorem width_regs (f : Frame) : width f.regs =
    2 * (encNat f.r0).length + 2 * (encNat f.c1).length + 2 * (encNat f.c2).length +
    2 * (encNat f.T).length + 2 * (encNat f.m).length +
    2 * (encNat f.e).length + 2 * (encNat f.A).length + 2 * (encNat f.M).length +
    2 * (encNat f.P).length + 2 * (encNat f.h).length + 2 * (encNat f.E).length +
    2 * (encNat f.be).length + 2 * (encNat f.kk).length + 2 * (encNat f.aux).length + 14 := by
  simp only [Frame.regs, width_cons, width_nil]
  omega

private theorem length_encNat_le_div (n : ℕ) : (encNat n).length ≤ n / 32 + 6 := by
  refine length_encNat_le_of_lt_two_pow ?_
  have h₁ : n / 32 + 1 ≤ 2 ^ (n / 32) := Nat.lt_two_pow_self
  rw [pow_add]
  omega

/-- **The budget of the band sum.** With `8 ≤ D`, the calls of the band sum of a band with start
`f.m` fit the budget `D * t + (b + 16 D + 2000)`: the registers that wait at a call of the
operands at the larger index are paid by how far that index is below `t + 16`
(`Cslib.SignedDigitStream.three_mul_bandStart_le_four_mul_drop`), and those that wait at a call at
the smaller index, among them the saved place, by how far it is below `t`. -/
theorem bandNeed_of {f : Frame} {t D b : ℕ} (hD : 8 ≤ D) (hc2 : f.c2 = 0) (hT : f.T = 0)
    (hh : f.h = 16 + f.m / 4) (hbe : f.be ≤ 2 * f.m + 1) (hE : f.E ≤ f.h + 4)
    (hM : f.M ≤ 2 ^ (f.h + 4)) (hkk : f.kk ≤ f.m + 64) (haux : f.aux ≤ f.m + 64) :
    BandNeed f t D b (D * t + (b + 16 * D + 2000)) := by
  intro m e A c hm hmbe he hs hA hc
  have hlen : ∀ v : ℕ, ∀ L, v < 2 ^ L → (encNat v).length ≤ L :=
    fun v L h => length_encNat_le_of_lt_two_pow h
  have hP : 2 ^ e < 2 ^ (f.h + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have lA := hlen A (f.h + 4) (by omega)
  have lM := hlen f.M (f.h + 5) (hM.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have lP := hlen (2 ^ e) (f.h + 4) hP
  have lsmall : ∀ v, v ≤ 4 * f.m + 64 → (encNat v).length ≤ f.m / 8 + 8 := fun v hv =>
    (length_encNat_le_div v).trans (by omega)
  have l0 := lsmall 0 (by omega)
  have lc := lsmall c (by omega)
  have lm := lsmall m (by omega)
  have le := lsmall e (by omega)
  have lh := lsmall f.h (by omega)
  have lE := lsmall f.E (by omega)
  have lbe := lsmall f.be (by omega)
  have lkk := lsmall f.kk (by omega)
  have laux := lsmall f.aux (by omega)
  have lt := length_encNat_le_div t
  -- the widths of the two frames
  have w₁ : width { f with r0 := 0, c1 := 0, m := m, e := e, A := A, P := 2 ^ e }.regs ≤
      6 * f.h + 33 + 11 * (2 * (f.m / 8 + 8) + 1) := by
    rw [width_regs]
    dsimp only
    rw [hc2, hT]
    omega
  have w₂ : width { f with r0 := 0, c1 := c, T := t, m := m, e := e, A := A, P := 2 ^ e }.regs ≤
      6 * f.h + 33 + 10 * (2 * (f.m / 8 + 8) + 1) + 2 * (t / 32 + 6) + 1 := by
    rw [width_regs]
    dsimp only
    rw [hc2]
    omega
  have hm2 : 7 * m ≤ 4 * t + 64 := by omega
  have h₁ : D * (t + f.h - e - m) + 8 * (t + 16 - (t + f.h - e - m)) ≤ D * (t + 16) := by
    have : 8 * (t + 16 - (t + f.h - e - m)) ≤ D * (t + 16 - (t + f.h - e - m)) :=
      Nat.mul_le_mul_right _ hD
    calc D * (t + f.h - e - m) + 8 * (t + 16 - (t + f.h - e - m))
        ≤ D * (t + f.h - e - m) + D * (t + 16 - (t + f.h - e - m)) := by omega
      _ = D * (t + 16) := by rw [← Nat.mul_add]; congr 1; omega
  have h₂ : D * m + 8 * (t - m) ≤ D * (t + 16) := by
    have : 8 * (t - m) ≤ D * (t - m) := Nat.mul_le_mul_right _ hD
    calc D * m + 8 * (t - m) ≤ D * m + D * (t - m) := by omega
      _ ≤ D * (t + 16) := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have h₃ : D * (t + 16) = D * t + 16 * D := by ring
  constructor
  · omega
  · omega

end Turing.CounterProgram.WithCalls.Digits
