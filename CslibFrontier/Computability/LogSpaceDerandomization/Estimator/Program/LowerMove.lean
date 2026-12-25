/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentEdge
import CslibFrontier.Foundations.Data.List.GetD

/-!
# The move of a line along a lower row

A line of the capped descent that ends at, or passes through, the capped position of a lower row
of correction kind (the left factor of a product, a negative correction, the preparation of a
correction row) moves the cursor by the capped move of that row, guarded by a test of the source
and a test of the target (`guardMove`). The capped move of the lower row is the move of its own
tour, made by the same procedures as the tour of the current row
(`Turing.CounterProgram.WithCalls.Tour.move_holdsAt`); they learn the root row of the tour from
the context register of the layout (`CtxRb`).

A row procedure runs with the node of the descent in the node register, and the tour of the lower
row needs that register for its own nodes. So the move of a line *enters* the line: it puts the
node in front of the context and clears the node register (`pushBody`), calls the move, and then
takes the node off the context and back into its register (`popBody`). The context then names
the lower row through the node, which holds the line and the records; no record is passed in the
frame of a call.

This file gives the procedures of the two directions of such a move, for the step and the
predecessor step of the descent:

* `lowUpBody`: if the source test holds, enter, move up from the port of the line and leave; if
  the target test fails, enter again and move back down with the token. This is the forward move
  `(guardMove M g).up` of the line with the guard `g x z = src x && guard z`.
* `lowBackBody`: if the target test holds at the cursor, enter, move down with the token and
  leave; if the port is not that of the line or the source test fails, enter again and move back
  up. This is the cursor before the move whose forward move reproduces the cursor and the token.

The procedures keep only the group code, the term, the port, a token and test bits in their local
registers while the move runs, so they cost a constant number of registers of the size of these
numbers more than the move. The tests, the port and the move are hypotheses: calls of procedures
at numbers (`LowerIdx`).

## Main definitions

* `LowerIdx`: the numbers of the procedures, the primitives and the registers.
* `pushBody`, `popBody`: enter and leave a line through the context register.
* `lowUpBody`, `lowBackBody`: the two directions of the move of a line along a lower row.

## Main results

* `pushBody_triple`, `popBody_triple`: entering and leaving a line.
* `lowUp_triple`: the forward move of the line.
* `lowBack_triple`: the cursor before the move of the line, and `guardMove_back`: it is the
  predecessor check of the descent for a guarded move.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

/-- The numbers of the procedures, primitives and registers of the move of a line along a lower
row. -/
structure LowerIdx where
  /-- The context register. -/
  ctx : ℕ
  /-- The node register. -/
  node : ℕ
  /-- Enter the line, on `[]`. -/
  push : ℕ
  /-- Leave the line, on `[]`. -/
  pop : ℕ
  /-- The capped move of the lower row, on `[d, a]`. -/
  move : ℕ
  /-- The source test at the cursor, on `[ℓ, e]`. -/
  src : ℕ
  /-- The target test at the cursor, on `[ℓ, e]`. -/
  guard : ℕ
  /-- The port of the line, on `[ℓ, e]`. -/
  port : ℕ
  /-- A primitive that computes `Turing.CounterProgram.WithCalls.Nums.nth`. -/
  nth : ℕ
  /-- A primitive that computes `Turing.CounterProgram.WithCalls.Nums.drop`. -/
  drop : ℕ
  /-- A primitive that computes `Turing.CounterProgram.WithCalls.Nums.cons`. -/
  cons : ℕ

section Bodies

variable (a : LowerIdx)

/-- Enter a line: put the node in front of the context and clear the node register. -/
def pushBody : Stmt :=
  .seq (.load 0 a.node) (.seq (.load 1 a.ctx) (.seq (.prim 1 a.cons [.reg 0, .reg 1])
    (.seq (.store a.ctx (.reg 1)) (.seq (.store a.node (.const 0)) (.assign 0 (.const 0))))))

/-- Leave a line: take the node in front of the context back into the node register. -/
def popBody : Stmt :=
  .seq (.load 0 a.ctx) (.seq (.prim 1 a.nth [.const 0, .reg 0])
    (.seq (.prim 0 a.drop [.const 1, .reg 0]) (.seq (.store a.ctx (.reg 0))
      (.seq (.store a.node (.reg 1)) (.assign 0 (.const 0))))))

/-- Enter the line, make the move in direction `d` with the port or token `t`, store its value
in register `i`, and leave the line. -/
def lowGo (i : ℕ) (d t : Expr) (k : Stmt) : Stmt :=
  .seq (.call i a.push []) (.seq (.call i a.move [d, t]) (.seq (.call (i + 1) a.pop []) k))

/-- **The forward move of a line along a lower row**, on `[ℓ, e]`: the source test, the port
`q`, the move up from `q`, the target test, and the move back down if it fails. -/
def lowUpBody : Stmt :=
  .seq (.call 2 a.src [.reg 0, .reg 1]) (.ite (.reg 2) (.const 1) (.assign 0 (.const 0))
    (.seq (.call 3 a.port [.reg 0, .reg 1]) (lowGo a 4 (.const 0) (.reg 3)
      (.ite (.reg 4) (.const 1) (.assign 0 (.const 0))
        (.seq (.call 6 a.guard [.reg 0, .reg 1]) (.ite (.reg 6) (.const 1)
          (lowGo a 7 (.const 1) (.sub (.reg 4) (.const 1)) (.assign 0 (.const 0)))
          (.assign 0 (.reg 4))))))))

/-- **The cursor before the move of a line along a lower row**, on `[ℓ, e, u]`: the target
test, the move down with the token `u`, the check of the port and the source test, and the move
back up if they fail. -/
def lowBackBody : Stmt :=
  .seq (.call 3 a.guard [.reg 0, .reg 1]) (.ite (.reg 3) (.const 1) (.assign 0 (.const 0))
    (.seq (.call 4 a.port [.reg 0, .reg 1]) (lowGo a 5 (.const 1) (.reg 2)
      (.ite (.reg 5) (.const 1) (.assign 0 (.const 0))
        (.seq (.call 7 a.src [.reg 0, .reg 1])
          (.ite (.mul (.reg 7) (.sub (.const 1) (.add (.sub (.reg 5) (.add (.reg 4) (.const 1)))
              (.sub (.add (.reg 4) (.const 1)) (.reg 5))))) (.const 1)
            (lowGo a 8 (.const 0) (.sub (.reg 5) (.const 1)) (.assign 0 (.const 0)))
            (.assign 0 (.const 1))))))))

end Bodies

/-! ### The layout with a context -/

section Layout

variable {Lg cur node ctx : ℕ} {X : ℕ → Prop} {f : ℕ → ℕ}

/-- **Entering a line**: putting the node `k` in front of the context `v` and clearing the node
register gives the layout without a node, with the context `Nums.cons k v`. -/
theorem CtxRb.push {v k : ℕ} {g : List ℕ} {x : ℕ} (h : CtxRb Lg cur node ctx v X f g x)
    (hn : node < Lg) (hc : ctx < Lg) (hnc : node ≠ cur) (hcc : ctx ≠ cur) (hcn : ctx ≠ node)
    (hXn : ¬ X node) (hXc : ¬ X ctx) :
    EdgeRb (CtxRb Lg cur node ctx (Nums.cons k v) X f) node
      (write (write g ctx (Nums.cons k v)) node 0) x := by
  have h1 := h.1.write_node (v := Nums.cons k v) hc hcc fun hz => hz.2.2.1 rfl
  refine ⟨⟨h1.write_node hn hnc fun hz => hz.2.1 rfl, by rw [getD_write_ne hcn, getD_write_self],
    fun j hj => ?_⟩, getD_write_self _ _ _⟩
  rw [getD_write_ne fun e : j = node => hXn (e ▸ hj),
    getD_write_ne fun e : j = ctx => hXc (e ▸ hj), h.2.2 j hj]

/-- **Leaving a line**: taking the node `k` off the context back into the node register gives the
layout with the context `v` and the node `k`. -/
theorem EdgeRb.pop {v k : ℕ} {g : List ℕ} {x : ℕ}
    (h : EdgeRb (CtxRb Lg cur node ctx (Nums.cons k v) X f) node g x) (hn : node < Lg)
    (hc : ctx < Lg) (hnc : node ≠ cur) (hcc : ctx ≠ cur) (hcn : ctx ≠ node) (hXn : ¬ X node)
    (hXc : ¬ X ctx) :
    CtxRb Lg cur node ctx v X f (write (write g ctx v) node k) x ∧
      (write (write g ctx v) node k).getD node 0 = k := by
  have h1 := h.1.1.write_node (v := v) hc hcc fun hz => hz.2.2.1 rfl
  refine ⟨⟨h1.write_node hn hnc fun hz => hz.2.1 rfl, by rw [getD_write_ne hcn, getD_write_self],
    fun j hj => ?_⟩, getD_write_self _ _ _⟩
  rw [getD_write_ne fun e : j = node => hXn (e ▸ hj),
    getD_write_ne fun e : j = ctx => hXc (e ▸ hj), h.1.2.2 j hj]

/-- **The layout determines the global registers**: with the kept registers `X` holding the
values `f`, the cursor, the context and the node fix them. -/
theorem CtxRb.eq {v : ℕ} {g g' : List ℕ} {x : ℕ} (h : CtxRb Lg cur node ctx v X f g x)
    (h' : CtxRb Lg cur node ctx v X f g' x) (hn : g.getD node 0 = g'.getD node 0) : g = g' := by
  refine Cslib.ForMathlib.List.ext_getD 0 (h.1.1.trans h'.1.1.symm) fun j _ => ?_
  by_cases hc : j = cur
  · rw [hc, h.1.2.1, h'.1.2.1]
  by_cases hj : j = node
  · rw [hj, hn]
  by_cases hr : j = ctx
  · rw [hr, h.2.1, h'.2.1]
  by_cases hX : X j
  · rw [h.2.2 j hX, h'.2.2 j hX]
  · rw [h.1.2.2 j ⟨hc, hj, hr, hX⟩, h'.1.2.2 j ⟨hc, hj, hr, hX⟩]

end Layout

/-! ### Entering and leaving a line -/

section PushPop

variable {P : WithCalls} {w : List Bool} {W G n s : ℕ} {a : LowerIdx}

/-- **Entering a line** puts the node in front of the context and clears the node register. -/
theorem pushBody_triple (hcons : PrimComputes P a.cons Nums.cons) {g : List ℕ}
    (hW : 16 * (2 * s + 1) ≤ W)
    (hs : Nums.cons (g.getD a.node 0) (g.getD a.ctx 0) < 2 ^ s) (hg : width g ≤ G)
    (hg₁ : width (write g a.ctx (Nums.cons (g.getD a.node 0) (g.getD a.ctx 0))) ≤ G)
    (hg₂ : width (write (write g a.ctx (Nums.cons (g.getD a.node 0) (g.getD a.ctx 0)))
      a.node 0) ≤ G) :
    P.Triple w W G n (· = (g, [])) (pushBody a) fun y =>
      y.1 = write (write g a.ctx (Nums.cons (g.getD a.node 0) (g.getD a.ctx 0))) a.node 0 ∧
        y.2.getD 0 0 = 0 := by
  have hr : Small 16 s [] := ⟨by simp, by simp⟩
  have h1 := Nums.le_cons_left (g.getD a.node 0) (g.getD a.ctx 0)
  have h2 := Nums.le_cons_right (g.getD a.node 0) (g.getD a.ctx 0)
  unfold pushBody
  refine Triple.load_seq_of_small (c := 16) hW hg hr (i := 0) (by omega) (by omega)
    fun hr₁ => Triple.load_seq_of_small (c := 16) hW hg hr₁ (i := 1) (by omega) (by omega)
      fun hr₂ => Triple.prim_seq_of_small (c := 16) hW hg hr₂ (i := 1) (by omega)
        (by simpa [hcons, getD_write] using hs) fun hr₃ => ?_
  have e : (Expr.reg 1).eval (write (write (write [] 0 (g.getD a.node 0)) 1 (g.getD a.ctx 0)) 1
      ((P.prim a.cons).f ([Expr.reg 0, .reg 1].map (·.eval (write (write [] 0
        (g.getD a.node 0)) 1 (g.getD a.ctx 0))), w))) =
      Nums.cons (g.getD a.node 0) (g.getD a.ctx 0) := by
    simp [hcons, getD_write]
  refine Triple.store_seq_of_small (c := 16) hW hg (e ▸ hg₁) hr₃ ?_
  rw [e]
  refine Triple.store_seq_of_small (c := 16) hW hg₁ hg₂ hr₃ ?_
  exact Triple.assign_of_small (c := 16) hW hg₂ hr₃ (i := 0) (by omega) (Nat.two_pow_pos s)
    fun _ => ⟨rfl, getD_write_self _ _ _⟩

/-- **Leaving a line** takes the node in front of the context back into the node register. -/
theorem popBody_triple (hnth : PrimComputes P a.nth Nums.nth)
    (hdrop : PrimComputes P a.drop Nums.drop) {g : List ℕ} (hW : 16 * (2 * s + 1) ≤ W)
    (hs : g.getD a.ctx 0 < 2 ^ s) (hg : width g ≤ G)
    (hg₁ : width (write g a.ctx (Nums.drop 1 (g.getD a.ctx 0))) ≤ G)
    (hg₂ : width (write (write g a.ctx (Nums.drop 1 (g.getD a.ctx 0))) a.node
      (Nums.nth 0 (g.getD a.ctx 0))) ≤ G) :
    P.Triple w W G n (· = (g, [])) (popBody a) fun y =>
      y.1 = write (write g a.ctx (Nums.drop 1 (g.getD a.ctx 0))) a.node
        (Nums.nth 0 (g.getD a.ctx 0)) ∧ y.2.getD 0 0 = 0 := by
  have hr : Small 16 s [] := ⟨by simp, by simp⟩
  have hd := Nums.drop_le 1 (g.getD a.ctx 0)
  have ht := Nums.nth_le 0 (g.getD a.ctx 0)
  unfold popBody
  refine Triple.load_seq_of_small (c := 16) hW hg hr (i := 0) (by omega) hs
    fun hr₁ => Triple.prim_seq_of_small (c := 16) hW hg hr₁ (i := 1) (by omega)
      (by simp [hnth, getD_write]; omega) fun hr₂ =>
    Triple.prim_seq_of_small (c := 16) hW hg hr₂ (i := 0) (by omega)
      (by simp [hdrop, getD_write]; omega) fun hr₃ => ?_
  simp only [hnth, hdrop, List.map_cons, List.map_nil, Expr.eval, getD_write,
    Nat.reduceEqDiff, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ] at hr₃ ⊢
  refine Triple.store_seq_of_small (c := 16) hW hg (by simpa [getD_write] using hg₁) hr₃ ?_
  refine Triple.store_seq_of_small (c := 16) hW (by simpa [getD_write] using hg₁)
    (by simpa [getD_write] using hg₂) hr₃ ?_
  exact Triple.assign_of_small (c := 16) hW (by simpa [getD_write] using hg₂) hr₃ (i := 0)
    (by omega) (Nat.two_pow_pos s) fun _ => ⟨by simp [getD_write], getD_write_self _ _ _⟩

end PushPop

/-! ### The move of a line -/

section Move

variable {S : Spec} {P : WithCalls} {w : List Bool} {W G n s : ℕ} {a : LowerIdx}
  {Lg cur : ℕ} {Mv : Move ℕ} {src guard : ℕ → Bool} {K Pc v k ℓ e q nC : ℕ} {X : ℕ → Prop}
  {f : ℕ → ℕ}

variable (S P w W G Lg cur a Mv src guard K Pc v k ℓ e q nC X f) in
/-- **The hypotheses of the move of the line** of term `e` of group code `ℓ` of the node packed
as `k` along a lower row, in the layout with the context `v`: the move `Mv` of the lower row is a
partial bijection on the cursors below `Pc` with tokens below `K`; the port `q` of the line is
below `K`; the procedures of the source test `src`, the target test `guard` and the port leave
the global registers as they are; entering the line puts `k` in front of the context and clears
the node register, and leaving it takes `k` back; the move procedure makes the move `Mv` in the
layout without a node and with the context of the lower row; and the global registers fit in both
layouts. In both layouts the kept registers `X` hold the values `f`, and neither the node nor the
context register is kept (`node_not_kept`, `ctx_not_kept`). Every call needs at most `nC`. -/
structure LowerHyp : Prop where
  valid : Mv.Valid K (· < Pc)
  port_lt : q < K
  src {g : List ℕ} {x : ℕ} : CtxRb Lg cur a.node a.ctx v X f g x → g.getD a.node 0 = k → x < Pc →
    S.Call P w W G a.src g [ℓ, e] nC fun g' u => g' = g ∧ u = (src x).toNat
  guard {g : List ℕ} {x : ℕ} : CtxRb Lg cur a.node a.ctx v X f g x → g.getD a.node 0 = k → x < Pc →
    S.Call P w W G a.guard g [ℓ, e] nC fun g' u => g' = g ∧ u = (guard x).toNat
  port {g : List ℕ} {x : ℕ} : CtxRb Lg cur a.node a.ctx v X f g x → g.getD a.node 0 = k → x < Pc →
    S.Call P w W G a.port g [ℓ, e] nC fun g' u => g' = g ∧ u = q
  push {g : List ℕ} {x : ℕ} : CtxRb Lg cur a.node a.ctx v X f g x → g.getD a.node 0 = k → x < Pc →
    S.Call P w W G a.push g [] nC fun g' u =>
      g' = write (write g a.ctx (Nums.cons k v)) a.node 0 ∧ u = 0
  pop {g : List ℕ} {x : ℕ} :
    EdgeRb (CtxRb Lg cur a.node a.ctx (Nums.cons k v) X f) a.node g x → x < Pc →
    S.Call P w W G a.pop g [] nC fun g' u => g' = write (write g a.ctx v) a.node k ∧ u = 0
  move {g : List ℕ} {x d b : ℕ} :
    EdgeRb (CtxRb Lg cur a.node a.ctx (Nums.cons k v) X f) a.node g x → x < Pc → d ≤ 1 → b < K →
    S.Call P w W G a.move g [d, b] nC fun g' u =>
      EdgeRb (CtxRb Lg cur a.node a.ctx (Nums.cons k v) X f) a.node g' (Move.cur x (Mv.go d b x)) ∧
        u = Move.tok (Mv.go d b x)
  fit {g : List ℕ} {x : ℕ} : CtxRb Lg cur a.node a.ctx v X f g x → g.getD a.node 0 = k → x < Pc →
    width g ≤ G
  fit_push {g : List ℕ} {x : ℕ} :
    EdgeRb (CtxRb Lg cur a.node a.ctx (Nums.cons k v) X f) a.node g x → x < Pc → width g ≤ G
  node_lt : a.node < Lg
  ctx_lt : a.ctx < Lg
  node_ne_cur : a.node ≠ cur
  ctx_ne_cur : a.ctx ≠ cur
  ctx_ne_node : a.ctx ≠ a.node
  node_not_kept : ¬ X a.node
  ctx_not_kept : ¬ X a.ctx

/-- Entering the line, making the move in direction `d` with `b`, and leaving it. -/
private theorem lowGo_triple (h : LowerHyp S P w W G a Lg cur Mv src guard K Pc v k ℓ e q nC X f)
    (hW : 16 * (2 * s + 1) ≤ W) (hn : 16 * (2 * s + 1) + 1 + nC ≤ n) (hK : K + 1 < 2 ^ s)
    {g r : List ℕ} {x i d b : ℕ} {dE bE : Expr} {st : Stmt} {Q : List ℕ × List ℕ → Prop}
    (hx : CtxRb Lg cur a.node a.ctx v X f g x) (hk : g.getD a.node 0 = k) (hxP : x < Pc)
    (hr : Small 16 s r) (hi : i + 1 < 16) (hd : dE.eval (write r i 0) = d)
    (hb : bE.eval (write r i 0) = b) (hd1 : d ≤ 1) (hbK : b < K)
    (hst : ∀ g', CtxRb Lg cur a.node a.ctx v X f g' (Move.cur x (Mv.go d b x)) →
      g'.getD a.node 0 = k →
      Small 16 s (write (write (write r i 0) i (Move.tok (Mv.go d b x))) (i + 1) 0) →
      P.Triple w W G n
        (· = (g', write (write (write r i 0) i (Move.tok (Mv.go d b x))) (i + 1) 0)) st Q) :
    P.Triple w W G n (· = (g, r)) (lowGo a i dE bE st) Q := by
  unfold lowGo
  refine tCallC hW le_rfl (vals := []) rfl (h.push hx hk hxP) (h.fit hx hk hxP) hr hn
    (by omega) ?_
  rintro g₁ u ⟨rfl, rfl⟩
  have hx₁ := hx.push (k := k) h.node_lt h.ctx_lt h.node_ne_cur h.ctx_ne_cur h.ctx_ne_node
    h.node_not_kept h.ctx_not_kept
  refine ⟨h.fit_push hx₁ hxP, Nat.two_pow_pos s, fun hr₁ => ?_⟩
  refine tCallC hW le_rfl (vals := [d, b]) (by simp [hd, hb]) (h.move hx₁ hxP hd1 hbK)
    (h.fit_push hx₁ hxP) hr₁ hn (by omega) ?_
  rintro g₂ u ⟨hx₂, rfl⟩
  obtain ⟨htok, hcur⟩ := h.valid.go (d := d) hbK hxP
  refine ⟨h.fit_push hx₂ hcur, by omega, fun hr₂ => ?_⟩
  refine tCallC hW le_rfl (vals := []) rfl (h.pop hx₂ hcur) (h.fit_push hx₂ hcur) hr₂ hn
    (by omega) ?_
  rintro g₃ u ⟨rfl, rfl⟩
  obtain ⟨hx₃, hk₃⟩ := EdgeRb.pop hx₂ h.node_lt h.ctx_lt h.node_ne_cur h.ctx_ne_cur h.ctx_ne_node
    h.node_not_kept h.ctx_not_kept
  exact ⟨h.fit hx₃ hk₃ hcur, Nat.two_pow_pos s, fun hr₃ => hst _ hx₃ hk₃ hr₃⟩

/-- **The forward move of a line along a lower row**: from the cursor `x` in the layout with the
context `v` and the node `k`, the procedure makes the move
`(guardMove Mv fun x z => src x && guard z).up q x` of the line. -/
theorem lowUp_triple (h : LowerHyp S P w W G a Lg cur Mv src guard K Pc v k ℓ e q nC X f)
    {g : List ℕ} {x : ℕ} (hx : CtxRb Lg cur a.node a.ctx v X f g x) (hk : g.getD a.node 0 = k)
    (hxP : x < Pc) (hW : 16 * (2 * s + 1) ≤ W) (hs : ℓ < 2 ^ s ∧ e < 2 ^ s ∧ K + 1 < 2 ^ s)
    (hn : 16 * (2 * s + 1) + 1 + nC ≤ n) :
    P.Triple w W G n (· = (g, [ℓ, e])) (lowUpBody a) fun y =>
      Moved (CtxRb Lg cur a.node a.ctx v X f) a.node g y.1 (y.2.getD 0 0)
        ((Mv.up q x).filter fun tz => src x && guard tz.2) := by
  obtain ⟨hℓ, he, hK⟩ := hs
  have hr : Small 16 s [ℓ, e] := ⟨by simp, by simp; omega⟩
  have hq := h.port_lt
  have hg := h.fit hx hk hxP
  unfold lowUpBody
  refine tCallC hW le_rfl (vals := [ℓ, e]) (by simp) (h.src hx hk hxP) hg hr hn (by omega) ?_
  rintro g' u ⟨rfl, rfl⟩
  refine ⟨hg, lt_of_le_of_lt (Bool.toNat_le _) (by omega), fun hr₁ => ?_⟩
  cases hsx : src x <;> rw [hsx] at hr₁
  · refine Triple.ite_of_lt (by simp [getD_write]) (Triple.assign_of_small (c := 16) hW hg hr₁
      (i := 0) (by omega) (Nat.two_pow_pos s) fun _ => ?_)
    simp [Moved, getD_write]
  refine Triple.ite_of_ge (by simp [getD_write]) ?_
  refine tCallC hW le_rfl (vals := [ℓ, e]) (by simp [getD_write]) (h.port hx hk hxP) hg hr₁ hn
    (by omega) ?_
  rintro g' u ⟨rfl, hu⟩
  rw [hu]
  refine ⟨hg, by omega, fun hr₂ => ?_⟩
  refine lowGo_triple h hW hn hK hx hk hxP hr₂ (by omega) (d := 0) (b := q) (by simp)
    (by simp [getD_write]) (by omega) hq fun g₃ hx₃ hk₃ hr₃ => ?_
  simp only [Move.go, ↓reduceIte] at hx₃ hr₃ ⊢
  have hup' : ∀ t z, Mv.up q x = some (t, z) → t < K ∧ z < Pc ∧ Mv.down t z = some (q, x) :=
    fun _ _ hu => h.valid.up_eq hq hxP hu
  generalize hup : Mv.up q x = o at hx₃ hr₃ hup' ⊢
  rcases o with _ | ⟨t, z⟩
  · refine Triple.ite_of_lt (by simp [getD_write, Move.tok])
      (Triple.assign_of_small (c := 16) hW (h.fit hx₃ hk₃ hxP) hr₃ (i := 0) (by omega)
        (Nat.two_pow_pos s) fun _ => ?_)
    exact ⟨CtxRb.eq hx₃ hx (by rw [hk₃, hk]), rfl⟩
  obtain ⟨ht, hzP, hdown⟩ := hup' t z rfl
  simp only [Move.cur] at hx₃
  refine Triple.ite_of_ge (by simp [getD_write, Move.tok]) ?_
  refine tCallC hW le_rfl (vals := [ℓ, e]) (by simp [getD_write]) (h.guard hx₃ hk₃ hzP)
    (h.fit hx₃ hk₃ hzP) hr₃ hn (by omega) ?_
  rintro g' u ⟨rfl, rfl⟩
  refine ⟨h.fit hx₃ hk₃ hzP, lt_of_le_of_lt (Bool.toNat_le _) (by omega), fun hr₄ => ?_⟩
  cases hgz : guard z <;> rw [hgz] at hr₄
  · refine Triple.ite_of_lt (by simp [getD_write]) ?_
    refine lowGo_triple h hW hn hK hx₃ hk₃ hzP hr₄ (by omega) (d := 1) (b := t) (by simp)
      (by simp [getD_write, Move.tok]) le_rfl ht fun g₆ hx₆ hk₆ hr₆ => ?_
    simp only [Move.go, one_ne_zero, ↓reduceIte, hdown, Move.cur] at hx₆
    refine Triple.assign_of_small (c := 16) hW (h.fit hx₆ hk₆ hxP) hr₆ (i := 0) (by omega)
      (Nat.two_pow_pos s) fun _ => ?_
    simp only [Moved, Option.filter_some, hgz, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    exact ⟨CtxRb.eq hx₆ hx (by rw [hk₆, hk]), rfl⟩
  · refine Triple.ite_of_ge (by simp [getD_write]) (Triple.assign_of_small (c := 16) hW
      (h.fit hx₃ hk₃ hzP) hr₄ (i := 0) (by omega) (by simp [getD_write, Move.tok]; omega)
      fun _ => ?_)
    simp only [Moved, Option.filter_some, hgz]
    exact ⟨hx₃, by rw [hk₃, hk], by simp [getD_write, Move.tok]⟩

open Classical in
/-- **The cursor before the move of a line along a lower row**: from the cursor `x` in the layout
with the context `v` and the node `k`, with the token `u`, the procedure moves to the cursor
before the move whose port is that of the line and whose source and target tests hold, if there
is one. -/
theorem lowBack_triple (h : LowerHyp S P w W G a Lg cur Mv src guard K Pc v k ℓ e q nC X f)
    {g : List ℕ} {x u : ℕ} (hx : CtxRb Lg cur a.node a.ctx v X f g x) (hk : g.getD a.node 0 = k)
    (hxP : x < Pc) (hu : u < K) (hW : 16 * (2 * s + 1) ≤ W)
    (hs : ℓ < 2 ^ s ∧ e < 2 ^ s ∧ K + 1 < 2 ^ s) (hn : 16 * (2 * s + 1) + 1 + nC ≤ n) :
    P.Triple w W G n (· = (g, [ℓ, e, u])) (lowBackBody a) fun y =>
      Moved (CtxRb Lg cur a.node a.ctx v X f) a.node g y.1 (y.2.getD 0 0)
        (((Mv.down u x).filter fun pz => decide (pz.1 = q ∧ src pz.2 = true ∧ guard x = true)).map
          fun pz => (0, pz.2)) := by
  obtain ⟨hℓ, he, hK⟩ := hs
  have hr : Small 16 s [ℓ, e, u] := ⟨by simp, by simp; omega⟩
  have hq := h.port_lt
  have hg := h.fit hx hk hxP
  unfold lowBackBody
  refine tCallC hW le_rfl (vals := [ℓ, e]) (by simp) (h.guard hx hk hxP) hg hr hn (by omega) ?_
  rintro g' b ⟨rfl, rfl⟩
  refine ⟨hg, lt_of_le_of_lt (Bool.toNat_le _) (by omega), fun hr₁ => ?_⟩
  cases hgx : guard x <;> rw [hgx] at hr₁
  · refine Triple.ite_of_lt (by simp [getD_write]) (Triple.assign_of_small (c := 16) hW hg hr₁
      (i := 0) (by omega) (Nat.two_pow_pos s) fun _ => ?_)
    simp [Moved, getD_write]
  refine Triple.ite_of_ge (by simp [getD_write]) ?_
  refine tCallC hW le_rfl (vals := [ℓ, e]) (by simp [getD_write]) (h.port hx hk hxP) hg hr₁ hn
    (by omega) ?_
  rintro g' b ⟨rfl, hb⟩
  rw [hb]
  refine ⟨hg, by omega, fun hr₂ => ?_⟩
  refine lowGo_triple h hW hn hK hx hk hxP hr₂ (by omega) (d := 1) (b := u) (by simp)
    (by simp [getD_write]) le_rfl hu fun g₃ hx₃ hk₃ hr₃ => ?_
  simp only [Move.go, one_ne_zero, ↓reduceIte] at hx₃ hr₃ ⊢
  have hdown' : ∀ p z, Mv.down u x = some (p, z) → p < K ∧ z < Pc ∧ Mv.up p z = some (u, x) :=
    fun _ _ hd => h.valid.down_eq hu hxP hd
  generalize hdown : Mv.down u x = o at hx₃ hr₃ hdown' ⊢
  rcases o with _ | ⟨p, z⟩
  · refine Triple.ite_of_lt (by simp [getD_write, Move.tok])
      (Triple.assign_of_small (c := 16) hW (h.fit hx₃ hk₃ hxP) hr₃ (i := 0) (by omega)
        (Nat.two_pow_pos s) fun _ => ?_)
    exact ⟨CtxRb.eq hx₃ hx (by rw [hk₃, hk]), rfl⟩
  obtain ⟨hp, hzP, hup⟩ := hdown' p z rfl
  simp only [Move.cur] at hx₃
  refine Triple.ite_of_ge (by simp [getD_write, Move.tok]) ?_
  refine tCallC hW le_rfl (vals := [ℓ, e]) (by simp [getD_write]) (h.src hx₃ hk₃ hzP)
    (h.fit hx₃ hk₃ hzP) hr₃ hn (by omega) ?_
  rintro g' b ⟨rfl, rfl⟩
  refine ⟨h.fit hx₃ hk₃ hzP, lt_of_le_of_lt (Bool.toNat_le _) (by omega), fun hr₄ => ?_⟩
  by_cases hok : p = q ∧ src z = true
  · obtain ⟨rfl, hsz⟩ := hok
    refine Triple.ite_of_ge (by simp [getD_write, Move.tok, hsz])
      (Triple.assign_of_small (c := 16) hW (h.fit hx₃ hk₃ hzP) hr₄ (i := 0) (by omega)
        (show 1 < 2 ^ s by omega) fun _ => ?_)
    simp only [Moved, Option.filter_some, hsz, and_self, decide_true, ↓reduceIte,
      Option.map_some]
    exact ⟨hx₃, by rw [hk₃, hk], by simp [getD_write]⟩
  · refine Triple.ite_of_lt ?_ ?_
    · by_cases hpq : p = q
      · have hsz : src z = false := by simpa [hpq] using hok
        simp [getD_write, Move.tok, hsz]
      · simp [getD_write, Move.tok]
        omega
    refine lowGo_triple h hW hn hK hx₃ hk₃ hzP hr₄ (by omega) (d := 0) (b := p) (by simp)
      (by simp [getD_write, Move.tok]) (by omega) hp fun g₆ hx₆ hk₆ hr₆ => ?_
    simp only [Move.go, ↓reduceIte, hup, Move.cur] at hx₆
    refine Triple.assign_of_small (c := 16) hW (h.fit hx₆ hk₆ hxP) hr₆ (i := 0) (by omega)
      (Nat.two_pow_pos s) fun _ => ?_
    simp only [Moved, Option.filter_some]
    rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact fun h' => hok ⟨h'.1, h'.2.1⟩)]
    exact ⟨CtxRb.eq hx₆ hx (by rw [hk₆, hk]), rfl⟩

/-- The cursor before the guarded move of a valid move: the inverse move whose port is that of
the line and whose guard holds. -/
theorem guardMove_back {Mv : Move ℕ} {K Pc q u x : ℕ} {src guard : ℕ → Bool}
    (hv : Mv.Valid K (· < Pc)) (hu : u < K) (hq : q < K) (hxP : x < Pc) :
    (((guardMove Mv fun x z => src x && guard z).down u x).map Prod.snd).filter
        (fun px => (guardMove Mv fun x z => src x && guard z).up q px = some (u, x)) =
      ((Mv.down u x).filter fun pz => decide (pz.1 = q ∧ src pz.2 = true ∧ guard x = true)).map
        Prod.snd := by
  change ((Mv.down u x).map Prod.snd).filter _ = _
  rcases hd : Mv.down u x with _ | ⟨p, z⟩
  · rfl
  obtain ⟨-, hz, hup⟩ := hv.down_eq hu hxP hd
  have key : (guardMove Mv fun x z => src x && guard z).up q z = some (u, x) ↔
      p = q ∧ src z = true ∧ guard x = true := by
    simp only [guardMove, Option.filter_eq_some_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := (hv.up_eq hq hz h1).2.2
      rw [hd] at this
      exact ⟨(Prod.mk.inj (Option.some.inj this)).1, h2, h3⟩
    · rintro ⟨rfl, h2, h3⟩
      exact ⟨hup, h2, h3⟩
  simp only [Option.map_some, Option.filter_some]
  have hk : decide ((guardMove Mv fun x z => src x && guard z).up q z = some (u, x)) =
      decide (p = q ∧ src z = true ∧ guard x = true) := decide_eq_decide.mpr key
  rw [hk]
  by_cases hc : p = q ∧ src z = true ∧ guard x = true <;> simp [hc]

end Move

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
