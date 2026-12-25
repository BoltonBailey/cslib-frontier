/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Compare
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Elementary
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms

/-!
# Sums of many digit streams as digit procedures

The digits of a scaled sum of `n ≤ 2 ^ (w + 1)` streams
(`Cslib.SignedDigitStream.scaledSumDigits v n w`) are those of a balanced tree of averages of
depth `w + 1` (`Cslib.SignedDigitStream.NumExpr.halfSum`), doubled `v` times
(`Cslib.SignedDigitStream.NumExpr.doubled`). Here they are answered by a fixed set of procedures
of a counter program with calls, for depths `v` and `w` and a count `n` that are known only when
the program runs, as for the increments of a row, whose number of descriptors depends on the slack
of the group.

The position in the tree lives in global registers, never in a frame: the offset `s` of the first
leaf below the node, the number `2 ^ w` of leaves below it, the count `n`, and the number of
doublings that remain. A node of the tree is the shift and clip by `0` of the average of its two
children (`Turing.CounterProgram.WithCalls.Digits.clipBody`,
`Turing.CounterProgram.WithCalls.Digits.avgBody`). Each child is asked through a *wrapper* that
moves the global registers to the child, asks the node procedure and moves them back by
recomputing from the global registers, so a waiting frame holds only codes and zeros. A leaf
calls the leaf procedure, which reads the index `s` from its global register, or answers the zero
digit past `n`. A doubling is the shift and clip by `1` of the average of two copies of the
previous level.

Every level adds a constant to the budget and ten (eleven for a doubling) places to the lookahead,
so a sum of depth `w + 1` doubled `v` times costs `O(v + w)` more than its leaves, at places
`O(v + w)` further on.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.SumIdx`: the numbers of the procedures and of the global
  registers.
* `Turing.CounterProgram.WithCalls.Digits.nodeBody`, `leftBody`, `rightBody`, `dblBody`,
  `dwrapBody`: the bodies.
* `Turing.CounterProgram.WithCalls.Digits.SumHyp`: the program has the bodies, and the leaf
  procedure answers the leaves.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.SumHyp.node_digitProc`: a node answers the digits of
  `halfSum`.
* `Turing.CounterProgram.WithCalls.Digits.SumHyp.scaledSum_digitProc`: the doubling procedure
  answers the digits of the scaled sum.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

/-! ### The procedures -/

/-- The numbers of the procedures of a sum and of its global registers. -/
structure SumIdx where
  /-- A node of the average tree: a leaf, or the shift and clip of the average of two children. -/
  node : ℕ
  /-- The shift and clip by `0` of the average of the two children of a node. -/
  clip : ℕ
  /-- The average of the two children of a node. -/
  avg : ℕ
  /-- The left child of a node. -/
  left : ℕ
  /-- The right child of a node. -/
  right : ℕ
  /-- The digits of a leaf, whose index is in the global register `off`. -/
  leaf : ℕ
  /-- A doubled tree: the tree, or the shift and clip by `1` of the average of two copies. -/
  dbl : ℕ
  /-- The shift and clip by `1` of a doubling. -/
  dclip : ℕ
  /-- The average of a doubling. -/
  davg : ℕ
  /-- The copy of a doubling: one doubling less. -/
  dwrap : ℕ
  /-- The global register of the offset of the first leaf below a node. -/
  off : ℕ
  /-- The global register of the number `2 ^ w` of leaves below a node. -/
  half : ℕ
  /-- The global register of the number of leaves. -/
  cnt : ℕ
  /-- The global register of the number of doublings. -/
  dk : ℕ

/-- A node: if fewer than two leaves are below it, the leaf procedure if the leaf exists and the
zero digit otherwise; else the shift and clip of the average of its children. -/
@[expose] def nodeBody (a : SumIdx) : Stmt :=
  .seq (.load 0 a.half) <| .ite (.reg 0) (.const 2)
    (.seq (.load 0 a.off) <| .seq (.load 1 a.cnt) <| .ite (.reg 0) (.reg 1)
      (.seq (.assign 0 (.const 0)) <| .seq (.assign 1 (.const 0)) (.call 0 a.leaf []))
      (.assign 0 (.const 6)))
    (.seq (.assign 0 (.const 0)) (.call 0 a.clip []))

/-- The left child: halve the number of leaves, ask the node and double it back. -/
@[expose] def leftBody (a : SumIdx) : Stmt :=
  .seq (.load 0 a.half) <| .seq (.store a.half (.div (.reg 0) (.const 2))) <|
  .seq (.assign 0 (.const 0)) <| .seq (.call 0 a.node []) <|
  .seq (.load 1 a.half) <| .seq (.store a.half (.mul (.reg 1) (.const 2))) (.assign 1 (.const 0))

/-- The right child: halve the number of leaves and move the offset past the left half, ask the
node and move both back. -/
@[expose] def rightBody (a : SumIdx) : Stmt :=
  .seq (.load 0 a.half) <| .seq (.store a.half (.div (.reg 0) (.const 2))) <|
  .seq (.load 1 a.off) <| .seq (.store a.off (.add (.reg 1) (.div (.reg 0) (.const 2)))) <|
  .seq (.assign 0 (.const 0)) <| .seq (.assign 1 (.const 0)) <| .seq (.call 0 a.node []) <|
  .seq (.load 1 a.half) <| .seq (.load 2 a.off) <| .seq (.store a.off (.sub (.reg 2) (.reg 1))) <|
  .seq (.store a.half (.mul (.reg 1) (.const 2))) <|
  .seq (.assign 1 (.const 0)) (.assign 2 (.const 0))

/-- A doubled tree: the tree if no doubling remains, and the doubling otherwise. -/
@[expose] def dblBody (a : SumIdx) : Stmt :=
  .seq (.load 0 a.dk) <| .ite (.reg 0) (.const 1) (.call 0 a.node [])
    (.seq (.assign 0 (.const 0)) (.call 0 a.dclip []))

/-- A copy of a doubling: one doubling less, ask the doubled tree and count the doubling back. -/
@[expose] def dwrapBody (a : SumIdx) : Stmt :=
  .seq (.load 0 a.dk) <| .seq (.store a.dk (.sub (.reg 0) (.const 1))) <|
  .seq (.assign 0 (.const 0)) <| .seq (.call 0 a.dbl []) <|
  .seq (.load 1 a.dk) <| .seq (.store a.dk (.add (.reg 1) (.const 1))) (.assign 1 (.const 0))

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- The hypotheses of a sum: the bodies at the numbers `a`, the leaf procedure answering the
digits `y g s` of the leaf `s` in the global register `a.off` below the count in `a.cnt`, the base
global registers `Base`, closed under writes of values up to `V` to the registers of the tree and
not changing the leaves, and the widths. -/
structure SumHyp (P : WithCalls) (w : List Bool) (W G : ℕ) (a : SumIdx) (pl : ℕ)
    (Base : List ℕ → Prop) (y : List ℕ → ℕ → ℕ → Dig) (V JL D b M : ℕ) : Prop where
  node : P.body a.node = nodeBody a
  clip : P.body a.clip = clipBody pl a.avg 0
  avg : P.body a.avg = avgBody pl a.left a.right
  left : P.body a.left = leftBody a
  right : P.body a.right = rightBody a
  dbl : P.body a.dbl = dblBody a
  dclip : P.body a.dclip = clipBody pl a.davg 1
  davg : P.body a.davg = avgBody pl a.dwrap a.dwrap
  dwrap : P.body a.dwrap = dwrapBody a
  leaf : DigitProc P w W G pl a.leaf (fun g => Base g ∧ g.getD a.off 0 < g.getD a.cnt 0)
    (fun g j => (y g (g.getD a.off 0) j).val) JL D b
  normal (g : List ℕ) : Base g → ∀ i < g.getD a.cnt 0, |streamVal fun j => (y g i j).val| ≤ 1
  pl_off : pl ≠ a.off
  pl_half : pl ≠ a.half
  pl_cnt : pl ≠ a.cnt
  pl_dk : pl ≠ a.dk
  off_half : a.off ≠ a.half
  off_cnt : a.off ≠ a.cnt
  off_dk : a.off ≠ a.dk
  half_cnt : a.half ≠ a.cnt
  half_dk : a.half ≠ a.dk
  cnt_dk : a.cnt ≠ a.dk
  len (g : List ℕ) : Base g → a.off < g.length ∧ a.half < g.length ∧ a.dk < g.length
  base_off (g : List ℕ) (u : ℕ) : Base g → u ≤ V → Base (write g a.off u)
  base_half (g : List ℕ) (u : ℕ) : Base g → u ≤ V → Base (write g a.half u)
  base_dk (g : List ℕ) (u : ℕ) : Base g → u ≤ V → Base (write g a.dk u)
  y_off (g : List ℕ) (u : ℕ) : Base g → y (write g a.off u) = y g
  y_half (g : List ℕ) (u : ℕ) : Base g → y (write g a.half u) = y g
  y_dk (g : List ℕ) (u : ℕ) : Base g → y (write g a.dk u) = y g
  hG (g : List ℕ) : Base g → ∀ j ≤ JL, width (write g pl j) ≤ G
  hWV : 3 * (2 * (encNat V).length + 1) ≤ W
  hW : 12 * (2 * M + 1) ≤ W
  hM : JL + 1024 ≤ 2 ^ M
  hD : 2 ≤ D

/-- The global registers at a node of `2 ^ w` leaves. -/
@[expose] def NodeOk (a : SumIdx) (Base : List ℕ → Prop) (V w : ℕ) (g : List ℕ) : Prop :=
  Base g ∧ g.getD a.half 0 = 2 ^ w ∧ g.getD a.off 0 + 2 ^ w ≤ V ∧ g.getD a.cnt 0 ≤ V

/-- The digits at a node of `2 ^ w` leaves. -/
@[expose] def nodeX (a : SumIdx) (y : List ℕ → ℕ → ℕ → Dig) (w : ℕ) (g : List ℕ) (j : ℕ) : ℤ :=
  ((NumExpr.halfSum (g.getD a.cnt 0) w (g.getD a.off 0)).digits (y g) j).val

/-- The global registers of a doubled tree of `2 ^ (w + 1)` leaves with `k` doublings left. -/
@[expose] def DblOk (a : SumIdx) (Base : List ℕ → Prop) (V w k : ℕ) (g : List ℕ) : Prop :=
  NodeOk a Base V (w + 1) g ∧ g.getD a.off 0 = 0 ∧ g.getD a.dk 0 = k ∧ k ≤ V

/-- The digits of a doubled tree of `2 ^ (w + 1)` leaves with `k` doublings. -/
@[expose] def dblX (a : SumIdx) (y : List ℕ → ℕ → ℕ → Dig) (w k : ℕ) (g : List ℕ) (j : ℕ) : ℤ :=
  (((NumExpr.halfSum (g.getD a.cnt 0) (w + 1) 0).doubled k).digits (y g) j).val

/-- The budget added by a level of the tree. -/
abbrev sumLevelCost (D : ℕ) : ℕ := 10 * D + 200

/-- The budget added by a doubling. -/
abbrev sumDblCost (D : ℕ) : ℕ := 11 * D + 200

namespace SumHyp

variable {a : SumIdx} {pl : ℕ} {Base : List ℕ → Prop} {y : List ℕ → ℕ → ℕ → Dig}
  {V JL D b M : ℕ}

/-- The bound on the registers of the procedures: the values up to `V` and the digit codes. -/
private def capV (V : ℕ) : ℕ := max V 12

private theorem capV_ge : V ≤ capV V ∧ 12 ≤ capV V := ⟨le_max_left _ _, le_max_right _ _⟩

private theorem widthV (h : SumHyp P w W G a pl Base y V JL D b M) {r : List ℕ}
    (hl : r.length ≤ 3) (hr : ∀ v ∈ r, v ≤ capV V) : width r ≤ W := by
  rcases le_total 12 V with hV | hV
  · rw [capV, max_eq_left hV] at hr
    exact width_le_of_le hr ((Nat.mul_le_mul_right _ hl).trans h.hWV)
  · rw [capV, max_eq_right hV] at hr
    have hM : 10 ≤ M := by
      by_contra hlt
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show M ≤ 9 by omega)
      have := h.hM
      omega
    have h12 : (encNat 12).length = 4 := by decide
    refine width_le_of_le hr ((Nat.mul_le_mul_right _ hl).trans ?_)
    have := h.hW
    rw [h12]
    omega

private theorem fitsV (h : SumHyp P w W G a pl Base y V JL D b M) {g r : List ℕ}
    (hg : width g ≤ G) (hl : r.length ≤ 3) (hr : ∀ v ∈ r, v ≤ capV V) : Fits W G (g, r) :=
  ⟨hg, h.widthV hl hr⟩

private theorem width_zeros_le : width [0, 0] ≤ 6 := by decide

private theorem width_zero_le : width [0] ≤ 3 := by decide

private theorem code_le_V (V : ℕ) (d : Dig) :
    code d.val ≤ capV V :=
  (code_le (isSignedStream_val (fun _ => d) 0)).trans capV_ge.2

/-- A node of `2 ^ 0` leaves is a leaf or zero. -/
private theorem node_zero (h : SumHyp P w W G a pl Base y V JL D b M) {J : ℕ} (hJ : J ≤ JL) :
    DigitProc P w W G pl a.node (NodeOk a Base V 0) (nodeX a y 0) J D (b + 8) := by
  intro g ⟨hB, hh, hoff, hcV⟩ t ht _ rfl
  rw [h.node]
  have hG := h.hG g hB t (ht.trans hJ)
  set g₀ := write g pl t
  have hhalf : g₀.getD a.half 0 = 1 := by rw [getD_write_ne h.pl_half.symm, hh, pow_zero]
  have hoff' : g₀.getD a.off 0 = g.getD a.off 0 := getD_write_ne h.pl_off.symm
  have hcnt : g₀.getD a.cnt 0 = g.getD a.cnt 0 := getD_write_ne h.pl_cnt.symm
  have hoV : g.getD a.off 0 ≤ V := by have := Nat.one_le_two_pow (n := 0); omega
  have hV := capV_ge (V := V)
  set s := g.getD a.off 0
  set c := g.getD a.cnt 0
  have r₁ : P.Runs w W G (.load 0 a.half) (g₀, []) (D * t + (b + 8)) (g₀, [1]) :=
    runs_load_eq (h.fitsV hG (by simp) (by simp)) (h.fitsV hG (by simp) (by simp; omega))
      (by simp [write, hhalf])
  have r₂ : P.Runs w W G (.load 0 a.off) (g₀, [1]) (D * t + (b + 8)) (g₀, [s]) :=
    runs_load_eq (h.fitsV hG (by simp) (by simp; omega)) (h.fitsV hG (by simp) (by simp; omega))
      (by simp [write, hoff'])
  have r₃ : P.Runs w W G (.load 1 a.cnt) (g₀, [s]) (D * t + (b + 8)) (g₀, [s, c]) :=
    runs_load_eq (h.fitsV hG (by simp) (by simp; omega)) (h.fitsV hG (by simp) (by simp; omega))
      (by simp [write, hcnt])
  have hx : nodeX a y 0 g t = if s < c then (y g s t).val else 0 := by
    simp only [nodeX, NumExpr.halfSum]
    split_ifs
    exacts [rfl, NumExpr.digits_const_zero _ _]
  by_cases hs : s < c
  · have hcode := code_le_V V (y g s t)
    have r₄ : P.Runs w W G (.assign 0 (.const 0)) (g₀, [s, c]) (D * t + (b + 8)) (g₀, [0, c]) :=
      runs_assign_eq (h.fitsV hG (by simp) (by simp; omega))
        (h.fitsV hG (by simp) (by simp; omega)) (by simp [write])
    have r₅ : P.Runs w W G (.assign 1 (.const 0)) (g₀, [0, c]) (D * t + (b + 8)) (g₀, [0, 0]) :=
      runs_assign_eq (h.fitsV hG (by simp) (by simp; omega))
        (h.fitsV hG (by simp) (by simp)) (by simp [write])
    have r₆ := h.leaf.runs_call (g := g) (r := [0, 0]) (i := 0) (n := D * t + (b + 8))
      ⟨hB, hs⟩ (ht.trans hJ) (h.widthV (by simp) (by simp))
      (h.widthV (by simp [write]) (by simp [write]; omega))
      (by have := width_zeros_le; omega)
    refine ⟨_, .seq r₁ (.ite_lt (by simp) (.seq r₂ (.seq r₃
      (.ite_lt (by simpa using hs) (.seq r₄ (.seq r₅ r₆)))))), rfl, ?_⟩
    simp [write, hx, hs, s]
  · have r₄ : P.Runs w W G (.assign 0 (.const 6)) (g₀, [s, c]) (D * t + (b + 8)) (g₀, [6, c]) :=
      runs_assign_eq (h.fitsV hG (by simp) (by simp; omega))
        (h.fitsV hG (by simp) (by simp; omega)) (by simp [write])
    refine ⟨_, .seq r₁ (.ite_lt (by simp) (.seq r₂ (.seq r₃
      (.ite_ge (by simpa using hs) r₄)))), rfl, ?_⟩
    simp [hx, hs, code]

/-- The left child of a node of `2 ^ (u + 1)` leaves is the node of the first `2 ^ u`. -/
theorem left_digitProc (h : SumHyp P w W G a pl Base y V JL D b M) {u J bn : ℕ}
    (hJ : J ≤ JL) (hn : DigitProc P w W G pl a.node (NodeOk a Base V u) (nodeX a y u) J D bn) :
    DigitProc P w W G pl a.left (NodeOk a Base V (u + 1))
      (fun g j => ((NumExpr.halfSum (g.getD a.cnt 0) u (g.getD a.off 0)).digits (y g) j).val)
      J D (bn + 4) := by
  intro g ⟨hB, hh, hoff, hcV⟩ t ht _ rfl
  rw [h.left]
  have hV := capV_ge (V := V)
  have hp : 2 ^ (u + 1) = 2 * 2 ^ u := by ring
  have hpos := Nat.one_le_two_pow (n := u)
  set g₁ := write g a.half (2 ^ u)
  have hB₁ : Base g₁ := h.base_half g _ hB (by omega)
  have hok : NodeOk a Base V u g₁ := ⟨hB₁, getD_write_self _ _ _,
    by rw [getD_write_ne h.off_half]; omega, by rw [getD_write_ne h.half_cnt.symm]; omega⟩
  have hG := h.hG g hB t (ht.trans hJ)
  have hG₁ := h.hG g₁ hB₁ t (ht.trans hJ)
  have hl := (h.len g hB).2.1
  have e₁ : write (write g pl t) a.half (2 ^ (u + 1) / 2) = write g₁ pl t := by
    rw [hp, Nat.mul_div_cancel_left _ (by norm_num), write_comm _ h.pl_half]
  have e₂ : write (write g₁ pl t) a.half (2 ^ u * 2) = write g pl t := by
    rw [write_comm _ h.pl_half, write_write, show 2 ^ u * 2 = 2 ^ (u + 1) by ring, ← hh,
      write_getD_self hl]
  have hc := code_le_V V ((NumExpr.halfSum (g₁.getD a.cnt 0) u (g₁.getD a.off 0)).digits
    (y g₁) t)
  have r₄ := hn.runs_call (g := g₁) (r := [0]) (i := 0) (n := D * t + (bn + 4)) hok ht
    (h.widthV (by simp) (by simp))
    (h.widthV (by simp [write]) (forall_mem_write (by simp) (Nat.zero_le _) (code_le_V V _)))
    (by have := width_zero_le; omega)
  simp only [write, List.tail_cons] at r₄
  set cd := code (nodeX a y u g₁ t)
  have hcd : cd ≤ capV V := hc
  refine ⟨_, .seq (runs_load_eq (h.fitsV hG (by simp) (by simp))
      (h.fitsV (r := [2 ^ (u + 1)]) hG (by simp) (by simp; omega))
      (by simp [write, getD_write_ne h.pl_half.symm, hh]))
    (.seq (runs_store_eq (h.fitsV hG (by simp) (by simp; omega))
      (h.fitsV hG₁ (by simp) (by simp; omega)) (by simpa using e₁))
    (.seq (runs_assign_eq (r' := [0]) (h.fitsV hG₁ (by simp) (by simp; omega))
      (h.fitsV hG₁ (by simp) (by simp)) (by simp [write]))
    (.seq r₄
    (.seq (runs_load_eq (r' := [cd, 2 ^ u]) (h.fitsV hG₁ (by simp) (by simp; omega))
      (h.fitsV hG₁ (by simp) (by simp; omega))
      (by simp [write, getD_write_ne h.pl_half.symm, g₁, getD_write_self]))
    (.seq (runs_store_eq (h.fitsV hG₁ (by simp) (by simp; omega))
      (h.fitsV hG (by simp) (by simp; omega)) (by simpa using e₂))
    (runs_assign_eq (r' := [cd, 0]) (h.fitsV hG (by simp) (by simp; omega))
      (h.fitsV hG (by simp) (by simp; omega)) (by simp [write]))))))), rfl, ?_⟩
  simp only [List.getD_cons_zero, cd, nodeX, g₁, h.y_half g _ hB,
    getD_write_ne h.off_half, getD_write_ne h.half_cnt.symm]

/-- The right child of a node of `2 ^ (u + 1)` leaves is the node of the last `2 ^ u`. -/
theorem right_digitProc (h : SumHyp P w W G a pl Base y V JL D b M) {u J bn : ℕ}
    (hJ : J ≤ JL) (hn : DigitProc P w W G pl a.node (NodeOk a Base V u) (nodeX a y u) J D bn) :
    DigitProc P w W G pl a.right (NodeOk a Base V (u + 1))
      (fun g j => ((NumExpr.halfSum (g.getD a.cnt 0) u (g.getD a.off 0 + 2 ^ u)).digits (y g)
        j).val) J D (bn + 8) := by
  intro g ⟨hB, hh, hoff, hcV⟩ t ht _ rfl
  rw [h.right]
  have hV := capV_ge (V := V)
  have hp : 2 ^ (u + 1) = 2 * 2 ^ u := by ring
  have hpos := Nat.one_le_two_pow (n := u)
  set s := g.getD a.off 0
  set g₁ := write g a.half (2 ^ u)
  set g₂ := write g₁ a.off (s + 2 ^ u)
  have hB₁ : Base g₁ := h.base_half g _ hB (by omega)
  have hB₂ : Base g₂ := h.base_off g₁ _ hB₁ (by omega)
  have hok : NodeOk a Base V u g₂ := ⟨hB₂,
    by rw [getD_write_ne h.off_half.symm, getD_write_self],
    by rw [getD_write_self]; omega,
    by rw [getD_write_ne h.off_cnt.symm, getD_write_ne h.half_cnt.symm]; omega⟩
  have hG := h.hG g hB t (ht.trans hJ)
  have hG₁ := h.hG g₁ hB₁ t (ht.trans hJ)
  have hG₂ := h.hG g₂ hB₂ t (ht.trans hJ)
  obtain ⟨hlo, hlh, -⟩ := h.len g hB
  have e₁ : write (write g pl t) a.half (2 ^ (u + 1) / 2) = write g₁ pl t := by
    rw [hp, Nat.mul_div_cancel_left _ (by norm_num), write_comm _ h.pl_half]
  have e₂ : write (write g₁ pl t) a.off (s + 2 ^ (u + 1) / 2) = write g₂ pl t := by
    rw [hp, Nat.mul_div_cancel_left _ (by norm_num), write_comm _ h.pl_off]
  have e₃ : write (write g₂ pl t) a.off (s + 2 ^ u - 2 ^ u) = write g₁ pl t := by
    have hs₁ : g₁.getD a.off 0 = s := getD_write_ne h.off_half
    rw [Nat.add_sub_cancel, write_comm _ h.pl_off, write_write, ← hs₁,
      write_getD_self (by simp [length_write, g₁]; omega)]
  have e₄ : write (write g₁ pl t) a.half (2 ^ u * 2) = write g pl t := by
    rw [write_comm _ h.pl_half, write_write, show 2 ^ u * 2 = 2 ^ (u + 1) by ring, ← hh,
      write_getD_self hlh]
  have hg₂o : (write g₂ pl t).getD a.off 0 = s + 2 ^ u := by
    rw [getD_write_ne h.pl_off.symm, getD_write_self]
  have hg₂h : (write g₂ pl t).getD a.half 0 = 2 ^ u := by
    rw [getD_write_ne h.pl_half.symm, getD_write_ne h.off_half.symm, getD_write_self]
  have hg₁o : (write g₁ pl t).getD a.off 0 = s := by
    rw [getD_write_ne h.pl_off.symm, getD_write_ne h.off_half]
  have hc := code_le_V V ((NumExpr.halfSum (g₂.getD a.cnt 0) u (g₂.getD a.off 0)).digits
    (y g₂) t)
  have r₇ := hn.runs_call (g := g₂) (r := [0, 0]) (i := 0) (n := D * t + (bn + 8)) hok ht
    (h.widthV (by simp) (by simp))
    (h.widthV (by simp [write]) (forall_mem_write (by simp) (Nat.zero_le _) (code_le_V V _)))
    (by have := width_zeros_le; omega)
  simp only [write, List.tail_cons] at r₇
  set cd := code (nodeX a y u g₂ t)
  have hcd : cd ≤ capV V := hc
  refine ⟨_, .seq (runs_load_eq (h.fitsV hG (by simp) (by simp))
      (h.fitsV (r := [2 ^ (u + 1)]) hG (by simp) (by simp; omega))
      (by simp [write, getD_write_ne h.pl_half.symm, hh]))
    (.seq (runs_store_eq (h.fitsV hG (by simp) (by simp; omega))
      (h.fitsV hG₁ (by simp) (by simp; omega)) (by simpa using e₁))
    (.seq (runs_load_eq (r' := [2 ^ (u + 1), s]) (h.fitsV hG₁ (by simp) (by simp; omega))
      (h.fitsV hG₁ (by simp) (by simp; omega)) (by simp [write, hg₁o]))
    (.seq (runs_store_eq (h.fitsV hG₁ (by simp) (by simp; omega))
      (h.fitsV hG₂ (by simp) (by simp; omega)) (by simpa using e₂))
    (.seq (runs_assign_eq (r' := [0, s]) (h.fitsV hG₂ (by simp) (by simp; omega))
      (h.fitsV hG₂ (by simp) (by simp; omega)) (by simp [write]))
    (.seq (runs_assign_eq (r' := [0, 0]) (h.fitsV hG₂ (by simp) (by simp; omega))
      (h.fitsV hG₂ (by simp) (by simp)) (by simp [write]))
    (.seq r₇
    (.seq (runs_load_eq (r' := [cd, 2 ^ u]) (h.fitsV hG₂ (by simp) (by simp; omega))
      (h.fitsV hG₂ (by simp) (by simp; omega)) (by simp [write, hg₂h]))
    (.seq (runs_load_eq (r' := [cd, 2 ^ u, s + 2 ^ u]) (h.fitsV hG₂ (by simp) (by simp; omega))
      (h.fitsV hG₂ (by simp) (by simp; omega)) (by simp [write, hg₂o]))
    (.seq (runs_store_eq (h.fitsV hG₂ (by simp) (by simp; omega))
      (h.fitsV hG₁ (by simp) (by simp; omega)) (by simpa using e₃))
    (.seq (runs_store_eq (h.fitsV hG₁ (by simp) (by simp; omega))
      (h.fitsV hG (by simp) (by simp; omega)) (by simpa using e₄))
    (.seq (runs_assign_eq (r' := [cd, 0, s + 2 ^ u]) (h.fitsV hG (by simp) (by simp; omega))
      (h.fitsV hG (by simp) (by simp; omega)) (by simp [write]))
    (runs_assign_eq (r' := [cd, 0, 0]) (h.fitsV hG (by simp) (by simp; omega))
      (h.fitsV hG (by simp) (by simp; omega)) (by simp [write]))))))))))))), rfl, ?_⟩
  simp only [List.getD_cons_zero, cd, nodeX, g₂, g₁, h.y_off _ _ hB₁, h.y_half g _ hB,
    getD_write_self, getD_write_ne h.off_cnt.symm, getD_write_ne h.half_cnt.symm]
  rfl

/-- **A node of the average tree** of `2 ^ u` leaves answers the digits of `halfSum` at the
places up to `J` with `J + 10 u ≤ JL`. -/
theorem node_digitProc (h : SumHyp P w W G a pl Base y V JL D b M) :
    ∀ u J, J + 10 * u ≤ JL →
      DigitProc P w W G pl a.node (NodeOk a Base V u) (nodeX a y u) J D
        (b + 8 + u * sumLevelCost D)
  | 0, J, hJ => by simpa using node_zero h (J := J) (by omega)
  | u + 1, J, hJ => by
    have ih := node_digitProc h u (J + 10) (by rw [Nat.mul_succ] at hJ; omega)
    have hJL : J + 10 ≤ JL := by rw [Nat.mul_succ] at hJ; omega
    have hl := (left_digitProc h hJL ih).mono (b' := b + 8 + u * sumLevelCost D + 8) (by omega)
    have hr := right_digitProc h hJL ih
    have hnorm (g : List ℕ) (hg : NodeOk a Base V (u + 1) g) (s : ℕ) :=
      NumExpr.abs_streamVal_halfSum_le (h.normal g hg.1) u s
    have havg := avgBody_digitProc (J' := J + 5) h.avg hl hr (fun _ _ => isSignedStream_val _)
      (fun _ _ => isSignedStream_val _) (fun g hg => hnorm g hg _) (fun g hg => hnorm g hg _) h.hD
      (h.hM.trans' (by omega)) h.hW (by omega)
    have hclip := clipBody_digitProc (J' := J) h.clip havg
      (fun g hg => isSignedStream_diffDigit_pairAvgApprox (isSignedStream_val _)
        (isSignedStream_val _) (hnorm g hg _) (hnorm g hg _))
      h.hD (h.hM.trans' (by omega)) h.hW (by omega)
    intro g hg t ht _ rfl
    obtain ⟨hB, hh, hoff, hcV⟩ := hg
    rw [h.node]
    have hV := capV_ge (V := V)
    have hG := h.hG g hB t (by omega)
    have h2 : 2 ≤ 2 ^ (u + 1) := Nat.le_self_pow (Nat.succ_ne_zero u) 2
    have r₃ := hclip.runs_call (g := g) (r := [0]) (i := 0)
      (n := D * t + (b + 8 + (u + 1) * sumLevelCost D)) ⟨hB, hh, hoff, hcV⟩ ht
      (h.widthV (by simp) (by simp))
      (h.widthV (by simp [write]) (by
        simp only [write, List.tail_cons, List.forall_mem_cons, List.not_mem_nil,
          IsEmpty.forall_iff, forall_const, and_true]
        exact (code_le (diffDigit_isSignedStream (abs_shiftClipVal_le_one _ _)
          (shiftClipApprox_isScaledApprox _ (isSignedStream_diffDigit_pairAvgApprox
            (isSignedStream_val _) (isSignedStream_val _) (hnorm g ⟨hB, hh, hoff, hcV⟩ _)
            (hnorm g ⟨hB, hh, hoff, hcV⟩ _))) t)).trans hV.2))
      (by
        have := width_zero_le
        have : (0 + 5) * D = 5 * D := by ring
        simp only [sumLevelCost]
        have e : (u + 1) * (10 * D + 200) = u * (10 * D + 200) + (10 * D + 200) :=
          Nat.succ_mul _ _
        omega)
    simp only [write, List.tail_cons] at r₃
    refine ⟨_, .seq (runs_load_eq (r' := [2 ^ (u + 1)]) (h.fitsV hG (by simp) (by simp))
        (h.fitsV hG (by simp) (by simp; omega))
        (by simp [write, getD_write_ne h.pl_half.symm, hh]))
      (.ite_ge (by simpa using h2) (.seq (runs_assign_eq (r' := [0])
        (h.fitsV hG (by simp) (by simp; omega)) (h.fitsV hG (by simp) (by simp))
        (by simp [write])) r₃)), rfl, ?_⟩
    simp only [List.getD_cons_zero, nodeX, NumExpr.halfSum]
    rw [NumExpr.digits_add_val _ 0 1 (NumExpr.abs_streamVal_halfSum_le (h.normal g hB) u _)
      (NumExpr.abs_streamVal_halfSum_le (h.normal g hB) u _)]
    norm_num

/-- A copy of a doubling of `k + 1` is the doubled tree with `k` doublings. -/
theorem dwrap_digitProc (h : SumHyp P w W G a pl Base y V JL D b M) {u k J bn : ℕ}
    (hJ : J ≤ JL)
    (hn : DigitProc P w W G pl a.dbl (DblOk a Base V u k) (dblX a y u k) J D bn) :
    DigitProc P w W G pl a.dwrap (DblOk a Base V u (k + 1)) (dblX a y u k) J D (bn + 4) := by
  intro g ⟨hN, ho, hk, hkV⟩ t ht _ rfl
  rw [h.dwrap]
  have hB := hN.1
  have hV := capV_ge (V := V)
  set g₁ := write g a.dk k
  have hB₁ : Base g₁ := h.base_dk g _ hB (by omega)
  have hok : DblOk a Base V u k g₁ := ⟨⟨hB₁,
    by rw [getD_write_ne h.half_dk]; exact hN.2.1,
    by rw [getD_write_ne h.off_dk]; exact hN.2.2.1,
    by rw [getD_write_ne h.cnt_dk]; exact hN.2.2.2⟩,
    by rw [getD_write_ne h.off_dk]; exact ho, getD_write_self _ _ _, by omega⟩
  have hG := h.hG g hB t (ht.trans hJ)
  have hG₁ := h.hG g₁ hB₁ t (ht.trans hJ)
  have hl := (h.len g hB).2.2
  have e₁ : write (write g pl t) a.dk (k + 1 - 1) = write g₁ pl t := by
    rw [Nat.add_sub_cancel, write_comm _ h.pl_dk]
  have e₂ : write (write g₁ pl t) a.dk (k + 1) = write g pl t := by
    rw [write_comm _ h.pl_dk, write_write, ← hk, write_getD_self hl]
  have r₄ := hn.runs_call (g := g₁) (r := [0]) (i := 0) (n := D * t + (bn + 4)) hok ht
    (h.widthV (by simp) (by simp))
    (h.widthV (by simp [write])
      (forall_mem_write (by simp) (Nat.zero_le _) (code_le_V V _)))
    (by have := width_zero_le; omega)
  simp only [write, List.tail_cons] at r₄
  set cd := code (dblX a y u k g₁ t)
  have hcd : cd ≤ capV V := code_le_V V _
  refine ⟨_, .seq (runs_load_eq (r' := [k + 1]) (h.fitsV hG (by simp) (by simp))
      (h.fitsV hG (by simp) (by simp; omega))
      (by simp [write, getD_write_ne h.pl_dk.symm, hk]))
    (.seq (runs_store_eq (h.fitsV hG (by simp) (by simp; omega))
      (h.fitsV hG₁ (by simp) (by simp; omega)) (by simpa using e₁))
    (.seq (runs_assign_eq (r' := [0]) (h.fitsV hG₁ (by simp) (by simp; omega))
      (h.fitsV hG₁ (by simp) (by simp)) (by simp [write]))
    (.seq r₄
    (.seq (runs_load_eq (r' := [cd, k]) (h.fitsV hG₁ (by simp) (by simp; omega))
      (h.fitsV hG₁ (by simp) (by simp; omega))
      (by simp [write, getD_write_ne h.pl_dk.symm, g₁, getD_write_self]))
    (.seq (runs_store_eq (h.fitsV hG₁ (by simp) (by simp; omega))
      (h.fitsV hG (by simp) (by simp; omega)) (by simpa using e₂))
    (runs_assign_eq (r' := [cd, 0]) (h.fitsV hG (by simp) (by simp; omega))
      (h.fitsV hG (by simp) (by simp; omega)) (by simp [write]))))))), rfl, ?_⟩
  simp only [List.getD_cons_zero, cd, dblX, g₁, h.y_dk g _ hB, getD_write_ne h.cnt_dk]

/-- **A doubled tree** of `2 ^ (u + 1)` leaves with `k` doublings answers its digits at the
places up to `J` with `J + 11 k + 10 (u + 1) ≤ JL`. -/
theorem dbl_digitProc (h : SumHyp P w W G a pl Base y V JL D b M) (u : ℕ) :
    ∀ k J, J + 11 * k + 10 * (u + 1) ≤ JL →
      DigitProc P w W G pl a.dbl (DblOk a Base V u k) (dblX a y u k) J D
        (b + 12 + (u + 1) * sumLevelCost D + k * sumDblCost D)
  | 0, J, hJ => by
    have hn := node_digitProc h (u + 1) J (by omega)
    intro g hg t ht _ rfl
    obtain ⟨hN, ho, hk, -⟩ := hg
    rw [h.dbl]
    have hV := capV_ge (V := V)
    have hG := h.hG g hN.1 t (by omega)
    have r₂ := hn.runs_call (g := g) (r := [0]) (i := 0)
      (n := D * t + (b + 12 + (u + 1) * sumLevelCost D + 0 * sumDblCost D)) hN ht
      (h.widthV (by simp) (by simp))
      (h.widthV (by simp [write])
      (forall_mem_write (by simp) (Nat.zero_le _) (code_le_V V _)))
      (by have := width_zero_le; omega)
    simp only [write, List.tail_cons] at r₂
    refine ⟨_, .seq (runs_load_eq (r' := [0]) (h.fitsV hG (by simp) (by simp))
        (h.fitsV hG (by simp) (by simp)) (by simp [write, getD_write_ne h.pl_dk.symm, hk]))
      (.ite_lt (by simp) r₂), rfl, ?_⟩
    simp [nodeX, dblX, NumExpr.doubled, ho]
  | k + 1, J, hJ => by
    have ih := dbl_digitProc h u k (J + 11) (by rw [Nat.mul_succ] at hJ; omega)
    have hJL : J + 11 ≤ JL := by rw [Nat.mul_succ] at hJ; omega
    have hw := dwrap_digitProc h hJL ih
    have hnorm (g : List ℕ) (hg : DblOk a Base V u (k + 1) g) :=
      NumExpr.abs_streamVal_doubled_le (y g)
        (NumExpr.abs_streamVal_halfSum_le (h.normal g hg.1.1) (u + 1) 0) k
    have havg := avgBody_digitProc (J' := J + 6) h.davg hw hw (fun _ _ => isSignedStream_val _)
      (fun _ _ => isSignedStream_val _) hnorm hnorm h.hD
      (h.hM.trans' (by omega)) h.hW (by omega)
    have hclip := clipBody_digitProc (J' := J) h.dclip havg
      (fun g hg => isSignedStream_diffDigit_pairAvgApprox (isSignedStream_val _)
        (isSignedStream_val _) (hnorm g hg) (hnorm g hg))
      h.hD (h.hM.trans' (by omega)) h.hW
      (by omega)
    intro g hg t ht _ rfl
    obtain ⟨hN, ho, hk, hkV⟩ := hg
    rw [h.dbl]
    have hV := capV_ge (V := V)
    have hG := h.hG g hN.1 t (by omega)
    have r₃ := hclip.runs_call (g := g) (r := [0]) (i := 0)
      (n := D * t + (b + 12 + (u + 1) * sumLevelCost D + (k + 1) * sumDblCost D))
      ⟨hN, ho, hk, hkV⟩ ht (h.widthV (by simp) (by simp))
      (h.widthV (by simp [write]) (by
        simp only [write, List.tail_cons, List.forall_mem_cons, List.not_mem_nil,
          IsEmpty.forall_iff, forall_const, and_true]
        exact (code_le (diffDigit_isSignedStream (abs_shiftClipVal_le_one _ _)
          (shiftClipApprox_isScaledApprox _ (isSignedStream_diffDigit_pairAvgApprox
            (isSignedStream_val _) (isSignedStream_val _) (hnorm g ⟨hN, ho, hk, hkV⟩)
            (hnorm g ⟨hN, ho, hk, hkV⟩))) t)).trans hV.2))
      (by
        have := width_zero_le
        have : (1 + 5) * D = 6 * D := by ring
        simp only [sumDblCost]
        have e : (k + 1) * (11 * D + 200) = k * (11 * D + 200) + (11 * D + 200) :=
          Nat.succ_mul _ _
        omega)
    simp only [write, List.tail_cons] at r₃
    refine ⟨_, .seq (runs_load_eq (r' := [k + 1]) (h.fitsV hG (by simp) (by simp))
        (h.fitsV hG (by simp) (by simp; omega))
        (by simp [write, getD_write_ne h.pl_dk.symm, hk]))
      (.ite_ge (by simp) (.seq (runs_assign_eq (r' := [0])
        (h.fitsV hG (by simp) (by simp; omega)) (h.fitsV hG (by simp) (by simp))
        (by simp [write])) r₃)), rfl, ?_⟩
    simp only [List.getD_cons_zero, dblX, NumExpr.doubled]
    rw [NumExpr.digits_add_val _ 1 1 (NumExpr.abs_streamVal_doubled_le _
      (NumExpr.abs_streamVal_halfSum_le (h.normal g hN.1) (u + 1) 0) k)
      (NumExpr.abs_streamVal_doubled_le _
        (NumExpr.abs_streamVal_halfSum_le (h.normal g hN.1) (u + 1) 0) k)]
    norm_num
    rfl

/-- **The scaled sum as a digit procedure.** With the offset `0`, `2 ^ (u + 1)` leaves, the count
`n` and `v` doublings in the global registers, the doubling procedure answers the digits of the
scaled sum `scaledSumDigits v n u` of the leaves at the places up to `J` with
`J + 11 v + 10 (u + 1) ≤ JL`. Its budget exceeds that of the leaves by `O(v + u)`. -/
theorem scaledSum_digitProc (h : SumHyp P w W G a pl Base y V JL D b M) {v n u J : ℕ}
    (hJ : J + 11 * v + 10 * (u + 1) ≤ JL) :
    DigitProc P w W G pl a.dbl (fun g => DblOk a Base V u v g ∧ g.getD a.cnt 0 = n)
      (fun g j => (scaledSumDigits v n u (y g) j).val) J D
      (b + 12 + (u + 1) * sumLevelCost D + v * sumDblCost D) := by
  intro g hg t ht
  have := dbl_digitProc h u v J hJ g hg.1 t ht
  simpa only [dblX, hg.2, scaledSumDigits, NumExpr.scaledSumExpr] using this

end SumHyp

end Turing.CounterProgram.WithCalls.Digits
