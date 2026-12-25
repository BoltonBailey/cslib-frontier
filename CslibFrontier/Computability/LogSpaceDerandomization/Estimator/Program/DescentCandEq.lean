/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentEdge
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Comparing two endpoints of the descent by restoring visits

The route of a group keeps a candidate only if no smaller candidate has the same position
(`Cslib.RowCompression.IsRep`). The positions are endpoints of runs of the descent tour, too large
to keep in a frame, so the comparison runs the catalytic vertex test with the phases at the
endpoints (`Cslib.Catalytic.vertexEqLeafBody`): each phase runs a restoring visit
(`Turing.CounterProgram.WithCalls.Tour.visitBody`) from the node of a candidate to the close of
the record it opens (`PositionDescent.stopAt`), and the action of the visit runs the phase there
on the cursor.

The global registers of the descent keep, besides the cursor, the node and the context, the stack
of the visits and the twelve registers of the vertex test (`visKept`); the layout fixes their
values (`visVals`).

This file holds the layout of the kept registers, the action of a visit and the opening of the
visit of a candidate. The visit itself and the vertex test over it are in `DescentCandEqVisit`.

## Main definitions

* `visKept`, `visVals`: the kept registers of the visits and their values.
* `actBody`: the action of a visit, a phase of the vertex test on the cursor.
* `PositionDescent.candNode`, `PositionDescent.candOpen`: the node of a candidate and the opening
  of its visit.

## Main results

* `CtxRb.block_eq`, `CtxRb.block_set`: the registers of the vertex test, as a block of the global
  registers.
* `act_triple`: the action calls the phase on the cursor.
* `PositionDescent.count_triple`: counting the records of a node.
* `PositionDescent.buildNode_triple`: storing a walk or chosen node.
* `PositionDescent.candOpen_triple`: opening the visit stores the node of the candidate.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### The kept registers of the visits -/

/-- The kept registers of the visits: the stack `vis` and the twelve registers of the vertex test
from `base` on. -/
def visKept (vis base j : ℕ) : Prop := j = vis ∨ base ≤ j ∧ j < base + 12

/-- The values of the kept registers: the stack `s` and the block `blk` of the vertex test. -/
def visVals (vis base s : ℕ) (blk : List ℕ) : ℕ → ℕ :=
  Function.update (fun j => blk.getD (j - base) 0) vis s

section Layout

variable {Lg cur node ctx v vis base : ℕ} {X : ℕ → Prop} {f : ℕ → ℕ}

variable {s : ℕ} {blk : List ℕ}

private theorem visVals_block {j : ℕ} (hvis : vis < base ∨ base + 12 ≤ vis) (hj : base ≤ j)
    (hj' : j < base + 12) : visVals vis base s blk j = blk.getD (j - base) 0 := by
  rw [visVals, Function.update_of_ne (by omega)]

/-- **The registers of the vertex test form a block** of the global registers. -/
theorem CtxRb.block_eq {g : List ℕ} {x : ℕ}
    (h : CtxRb Lg cur node ctx v (visKept vis base) (visVals vis base s blk) g x)
    (hbl : blk.length = 12) (hL : base + 12 ≤ Lg) (hvis : vis < base ∨ base + 12 ≤ vis) :
    g = g.take base ++ (blk ++ g.drop (base + 12)) := by
  have hg := h.1.1
  refine Cslib.ForMathlib.List.ext_getD 0 (by simp; omega) fun j _ => ?_
  rcases Nat.lt_or_ge j base with hj | hj
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, hj]
  rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_take_of_le (by omega)]
  rcases Nat.lt_or_ge j (base + 12) with hj' | hj'
  · rw [List.getD_append _ _ _ _ (by omega), h.2.2 j (.inr ⟨hj, hj'⟩), visVals_block hvis hj hj']
  · rw [List.getD_append_right _ _ _ _ (by omega), hbl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    omega

/-- Outside the block, replacing the block of a list keeps the entries. -/
theorem getD_block_out {pre post blk blk' : List ℕ} (hpre : pre.length = base)
    (hbl : blk.length = 12) (hbl' : blk'.length = 12) {j : ℕ} (hj : ¬ (base ≤ j ∧ j < base + 12)) :
    (pre ++ (blk' ++ post)).getD j 0 = (pre ++ (blk ++ post)).getD j 0 := by
  rcases Nat.lt_or_ge j base with hj₁ | hj₁
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      hbl, hbl']

/-- **Replacing the block** of the vertex test gives the layout with the new block. -/
theorem CtxRb.block_set {pre post blk' : List ℕ} {x : ℕ}
    (h : CtxRb Lg cur node ctx v (visKept vis base) (visVals vis base s blk)
      (pre ++ (blk ++ post)) x)
    (hpre : pre.length = base) (hbl : blk.length = 12) (hbl' : blk'.length = 12)
    (hvis : vis < base ∨ base + 12 ≤ vis) (hc : cur < base ∨ base + 12 ≤ cur)
    (hr : ctx < base ∨ base + 12 ≤ ctx) :
    CtxRb Lg cur node ctx v (visKept vis base) (visVals vis base s blk')
      (pre ++ (blk' ++ post)) x := by
  have hout := fun j => getD_block_out (post := post) hpre hbl hbl' (j := j)
  refine ⟨⟨by simpa [hbl, hbl'] using h.1.1, (hout cur (by omega)).trans h.1.2.1,
    fun j hj => (hout j fun h' => hj.2.2.2 (.inr h')).trans (h.1.2.2 j hj)⟩,
    (hout ctx (by omega)).trans h.2.1, fun j hj => ?_⟩
  rcases hj with rfl | ⟨hj, hj'⟩
  · rw [hout _ (by omega), h.2.2 _ (.inl rfl)]
    simp [visVals]
  · rw [visVals_block hvis hj hj', List.getD_append_right _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega), hpre]

end Layout

/-! ### The action of a visit -/

/-- The action of a visit on `[p, 0]`: the phase procedure `ph` on `[p, x]`, with the cursor `x`
from register `cur`; its value is the value of the action. -/
def actBody (cur ph : ℕ) : Stmt :=
  .seq (.load 1 cur) (.seq (.call 0 ph [.reg 0, .reg 1]) (.assign 1 (.const 0)))

/-- **The action** calls the phase procedure on the phase and the cursor and returns its value. -/
theorem act_triple {S : Spec} {P : WithCalls} {w : List Bool} {W G n nP sL cur ph p x : ℕ}
    {g : List ℕ} {Q : List ℕ → ℕ → Prop} (hW : 2 * (2 * sL + 1) ≤ W) (hg : width g ≤ G)
    (hx : g.getD cur 0 = x) (hp : p < 2 ^ sL) (hxs : x < 2 ^ sL)
    (hc : S.Call P w W G ph g [p, x] nP Q) (hQ : ∀ g' v, Q g' v → width g' ≤ G ∧ v < 2 ^ sL)
    (hn : 2 * (2 * sL + 1) + 1 + nP ≤ n) :
    P.Triple w W G n (· = (g, [p, 0])) (actBody cur ph) fun y => Q y.1 (y.2.getD 0 0) := by
  have hr : Small 2 sL [p, 0] := ⟨by simp, by simp [hp]⟩
  refine Triple.load_seq_of_small hW hg hr (i := 1) (j := cur) (by omega) (hx ▸ hxs)
    fun hr₁ => ?_
  rw [hx] at hr₁ ⊢
  have hargs : [Expr.reg 0, .reg 1].map (·.eval (write [p, 0] 1 x)) = [p, x] := by
    simp [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ]
  refine Triple.call_seq_of_small hW (hargs ▸ hc.1) (hargs ▸ hc.2.1) hg hr₁
    (by have := hc.2.2.1; rw [hargs]; omega) (i := 0) (by omega) fun g' v hq => ?_
  have hq' := hc.2.2.2 g' v (hargs ▸ hq)
  refine ⟨(hQ g' v hq').1, (hQ g' v hq').2, fun hr₂ => ?_⟩
  refine Triple.assign_of_small hW (hQ g' v hq').1 hr₂ (i := 1) (by omega) (Nat.two_pow_pos _)
    fun _ => ?_
  simpa [write, List.getD_cons_zero] using hq'

/-! ### The visit of a candidate -/

namespace PositionDescent

/-- The node of a candidate of the group with code `ℓ` at the records `rs`, from its code `t`: the
term `t / 2` of the group for even `t`, the number `t / 2` of the list after the group for odd
`t`. A visit from it runs to the position of the candidate. -/
def candNode (rs : List Record) (ℓ t : ℕ) : Node :=
  if t % 2 = 0 then .chosen rs ℓ (t / 2) else .walk rs (ℓ + 1) (t / 2)

section Body

variable (a : DescentIdx) (B unpair : ℕ)

/-- Count the records encoded in register `7` into register `8`, clearing register `7`. -/
def countRecs : Stmt :=
  .seq (.assign 8 (.const 0)) <|
    .loop (.const 0) (.reg 7) (.seq (.prim 7 a.drop [.const 3, .reg 7])
      (.assign 8 (.add (.reg 8) (.const 1))))

/-- At the walk node of the route of group `ℓ`, on `[u, side, p]`: the code `t` of the candidate
of the side (`unpair`), the group `ℓ`, the number `o` and the records of the node, the node of the
candidate (`PositionDescent.candNode`) stored, the records counted, and the frame cleared of them.
-/
def candOpen : Stmt :=
  .seq (.prim 3 unpair [.reg 0, .reg 1]) <| .seq (.load 4 a.node) <|
  .seq (.assign 4 (.div (.reg 4) (.const (2 * B * B * B)))) <|
  .seq (.prim 5 a.nth [.const 1, .reg 4]) <| .seq (.prim 6 a.nth [.const 2, .reg 4]) <|
  .seq (.prim 7 a.drop [.const 3, .reg 4]) <| .seq (.assign 4 (.const 0)) <|
  .seq (.ite (.mod (.reg 3) (.const 2)) (.const 1)
    (build a B [.const 2, .reg 5, .div (.reg 3) (.const 2)] (.reg 7) (.const 2) (.const 0)
      (.const 0))
    (build a B [.const 1, .add (.reg 5) (.const 1), .div (.reg 3) (.const 2)] (.reg 7) (.const 2)
      (.const 0) (.const 0))) <|
  .seq (.assign 9 (.const 0)) (countRecs a)

end Body

private theorem recNums_drop (rs : List Record) (j : ℕ) :
    recNums (rs.drop j) = (recNums rs).drop (3 * j) := by
  induction rs generalizing j with
  | nil => simp [recNums]
  | cons r rs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.drop_succ_cons, ih, show 3 * (j + 1) = 3 * j + 3 by ring]
      simp [recNums]

private theorem recEnc_drop (rs : List Record) (j : ℕ) :
    recEnc (rs.drop j) = Nums.drop (3 * j) (recEnc rs) := by
  rw [recEnc, recEnc, Nums.drop_enc, recNums_drop]

private theorem length_le_recEnc (rs : List Record) : rs.length ≤ recEnc rs := by
  have h := Nums.length_le_enc (recNums rs)
  rw [length_recNums] at h
  rw [recEnc]
  omega

section Count

variable {P : WithCalls} {w : List Bool} {W G n s : ℕ} {a : DescentIdx}

/-- **Counting the records**: from the encoding of `rs` in register `7`, register `8` gets the
number of records and register `7` is cleared. -/
theorem count_triple (hW : 16 * (2 * s + 1) ≤ W) (hdrop : PrimComputes P a.drop Nums.drop)
    {g r : List ℕ} {rs : List Record} (hg : width g ≤ G) (hr : Small 16 s r)
    (h7 : r.getD 7 0 = recEnc rs) :
    P.Triple w W G n (· = (g, r)) (countRecs a) (· = (g, write (write r 7 0) 8 rs.length)) := by
  have hR : recEnc rs < 2 ^ s := h7 ▸ hr.getD_lt 7
  have hl : rs.length < 2 ^ s := (length_le_recEnc rs).trans_lt hR
  let I : List ℕ × List ℕ → Prop := fun x => ∃ j ≤ rs.length,
    x = (g, write (write r 8 j) 7 (recEnc (rs.drop j)))
  have hsm : ∀ j ≤ rs.length, Small 16 s (write (write r 8 j) 7 (recEnc (rs.drop j))) :=
    fun j hj => (hr.write (by omega) (by omega)).write (by omega)
      (by rw [recEnc_drop]; exact (Nums.drop_le _ _).trans_lt hR)
  refine Triple.assign_seq_of_small hW hg hr (i := 8) (by omega) (Nat.two_pow_pos s) fun _ => ?_
  have hbody : ∀ k, P.Triple w W G n (fun x => I x ∧ (Expr.const 0).eval x.2 <
      (Expr.reg 7).eval x.2 ∧ rs.length - x.2.getD 8 0 = k)
      (.seq (.prim 7 a.drop [.const 3, .reg 7]) (.assign 8 (.add (.reg 8) (.const 1))))
      fun x => I x ∧ rs.length - x.2.getD 8 0 < k := by
    rintro k x ⟨⟨j, hj, rfl⟩, hc, hk⟩
    simp only [Expr.eval, getD_write_self, getD_write_ne (show 8 ≠ 7 by omega)] at hc hk
    have hjl : j < rs.length := by
      by_contra h'
      rw [List.drop_eq_nil_of_le (by omega)] at hc
      simp [recEnc, recNums, Nums.enc] at hc
    have hstep : Nums.drop 3 (recEnc (rs.drop j)) = recEnc (rs.drop (j + 1)) := by
      simpa [List.drop_drop, Nat.add_comm] using (recEnc_drop (rs.drop j) 1).symm
    have hv : (P.prim a.drop).f ([Expr.const 3, .reg 7].map (·.eval (write (write r 8 j) 7
        (recEnc (rs.drop j)))), w) = recEnc (rs.drop (j + 1)) := by
      simp [hdrop, Expr.eval, getD_write_self, List.getD_cons_zero, List.getD_cons_succ, hstep]
    refine (Triple.prim_seq_of_small hW hg (hsm j hj) (i := 7) (by omega) ?_ fun hr₁ => ?_) _ rfl
    · rw [hv]
      exact (hsm (j + 1) hjl).getD_lt 7 |>.trans_eq' (by simp [getD_write_self])
    rw [hv, write_write] at hr₁ ⊢
    refine Triple.assign_of_small hW hg hr₁ (i := 8) (by omega) ?_ fun _ => ⟨⟨j + 1, hjl, ?_⟩, ?_⟩
    · simp only [Expr.eval, getD_write_ne (show 8 ≠ 7 by omega), getD_write_self]
      exact (lt_of_le_of_lt (by omega) hl)
    · simp only [Expr.eval, getD_write_ne (show 8 ≠ 7 by omega), getD_write_self]
      rw [write_comm _ (show 7 ≠ 8 by omega), write_write]
    · simp only [Expr.eval, getD_write_ne (show 8 ≠ 7 by omega), getD_write_self]
      omega
  refine (Triple.loop (I := I) (fun x => rs.length - x.2.getD 8 0)
    (fun x ⟨j, hj, hx⟩ _ => hx ▸ fits_of_small hW hg (hsm j hj)) hbody).conseq ?_ ?_
  · rintro x rfl
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [List.drop_zero, Expr.eval_const, ← h7, ← getD_write_ne (show 7 ≠ 8 by omega) (v := 0),
      write_getD_self (by rw [length_write]; omega)]
  · rintro x ⟨⟨j, hj, rfl⟩, hc⟩
    simp only [Expr.eval, getD_write_self, Nat.le_zero, recEnc_eq_zero,
      List.drop_eq_nil_iff] at hc
    rw [show j = rs.length by omega, List.drop_length, write_comm _ (by omega)]
    rfl

end Count

private theorem consAll_drop_le (vs : List ℕ) (E j : ℕ) : consAll (vs.drop j) E ≤ consAll vs E := by
  induction vs generalizing j with
  | nil => simp
  | cons v vs ih =>
    cases j with
    | zero => exact le_rfl
    | succ j => exact (ih j).trans (Nums.le_cons_right v _)

section Open

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}
  {P : WithCalls} {w : List Bool} {W G n s : ℕ} {a : DescentIdx} {B : ℕ}

private theorem pos_of_pk_lt {k : Node} (hk : ∀ j, k ≠ .start j)
    (hpk : D.pk root B k < 2 ^ s) : 0 < s := by
  have := nc_lt_pk (D := D) (root := root) (B := B) hk
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [h, pow_zero] at hpk
  omega

/-- The code of the candidate of a side: the first half of `u` for side `0`, else the second. -/
abbrev sideCode (u side : ℕ) : ℕ := if side = 0 then u.unpair.1 else u.unpair.2

/-- Store a walk or chosen node `k` whose numbers are those of `vs` in front of register `7`. -/
theorem buildNode_triple (hB : 7 ≤ B) (hW : 16 * (2 * s + 1) ≤ W)
    (hcons : PrimComputes P a.cons Nums.cons) {vs : List Expr} {g r : List ℕ} {k : Node}
    (hg : width g ≤ G) (hr : Small 16 s r) (hno : ∀ e ∈ vs, No9 e r)
    (hnc : nc k + 1 = 2) (hidx : idx k = 0)
    (hfull : consAll (vs.map (·.eval r)) ((Expr.reg 7).eval r) = Nums.enc k.nums)
    (hpk : D.pk root B k < 2 ^ s) (hg' : width (write g a.node (D.pk root B k)) ≤ G) :
    P.Triple w W G n (· = (g, r)) (build a B vs (.reg 7) (.const 2) (.const 0) (.const 0))
      (· = (write g a.node (D.pk root B k), write (write r 9 (Nums.enc k.nums)) 0 1)) := by
  have hk : ∀ j, k ≠ .start j := by
    rintro j rfl
    simp [nc] at hnc
  have hfin : ((D.tour root).final k).toNat = 0 := by
    cases k <;> simp_all [PositionDescent.tour, idx]
  have hE := (enc_le_pk (D := D) (root := root) hB hk).trans_lt hpk
  have hs := pos_of_pk_lt hk hpk
  refine tBuild hW hs hcons hg hr hno (by simp [No9, Expr.eval]) (by simp [No9, Expr.eval])
    (by simp [No9, Expr.eval]) ?_ ?_ hg' ?_
  · intro j _
    rw [List.map_drop]
    exact (consAll_drop_le _ _ j).trans_lt (hfull ▸ hE)
  · rw [hfull, pk_eq hk hnc hidx hfin]
    simp [Expr.eval]
  · rw [hfull]

/-- **Storing the node of a candidate**, from the registers with the code `t`, the group `ℓ` and
the records of the walk node, and counting the records. -/
private theorem candBuild_triple (hB : 7 ≤ B) (hW : 16 * (2 * s + 1) ≤ W)
    (hdrop : PrimComputes P a.drop Nums.drop) (hcons : PrimComputes P a.cons Nums.cons)
    {g r : List ℕ} {rs : List Record} {ℓ t : ℕ} (hg : width g ≤ G) (hr : Small 16 s r)
    (h3 : r.getD 3 0 = t) (h5 : r.getD 5 0 = ℓ) (h7 : r.getD 7 0 = recEnc rs)
    (hpk : D.pk root B (candNode rs ℓ t) < 2 ^ s)
    (hg' : width (write g a.node (D.pk root B (candNode rs ℓ t))) ≤ G) :
    P.Triple w W G n (· = (g, r))
      (.seq (.ite (.mod (.reg 3) (.const 2)) (.const 1)
        (build a B [.const 2, .reg 5, .div (.reg 3) (.const 2)] (.reg 7) (.const 2) (.const 0)
          (.const 0))
        (build a B [.const 1, .add (.reg 5) (.const 1), .div (.reg 3) (.const 2)] (.reg 7)
          (.const 2) (.const 0) (.const 0))) <|
        .seq (.assign 9 (.const 0)) (countRecs a))
      (· = (write g a.node (D.pk root B (candNode rs ℓ t)), write (write (write (write
        (write r 9 (Nums.enc (candNode rs ℓ t).nums)) 0 1) 9 0) 7 0) 8 rs.length)) := by
  have hk : ∀ j, candNode rs ℓ t ≠ .start j := by unfold candNode; split <;> simp
  have hs := pos_of_pk_lt hk hpk
  have hb : ∀ {vs : List Expr} (k : Node), candNode rs ℓ t = k → (∀ e ∈ vs, No9 e r) →
      consAll (vs.map (·.eval r)) (r.getD 7 0) = Nums.enc k.nums → nc k + 1 = 2 → idx k = 0 →
      P.Triple w W G n (· = (g, r)) (build a B vs (.reg 7) (.const 2) (.const 0) (.const 0))
        (· = (write g a.node (D.pk root B (candNode rs ℓ t)),
          write (write r 9 (Nums.enc (candNode rs ℓ t).nums)) 0 1)) := by
    rintro vs k rfl hno hfull hnc hidx
    exact buildNode_triple hB hW hcons hg hr hno hnc hidx hfull hpk hg'
  refine Triple.seq ?_ (Triple.assign_seq_of_small hW hg' ((hr.write (by omega)
    ((enc_le_pk hB hk).trans_lt hpk)).write (by omega) (Nat.one_lt_two_pow_iff.mpr hs.ne'))
    (i := 9) (e := .const 0) (by omega) (Nat.two_pow_pos s) fun hr₁ =>
      count_triple hW hdrop hg' hr₁ (by simp [getD_write_ne, h7]))
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · exact Triple.ite_of_lt (by simp [Expr.eval, h3, ht]) (hb (.chosen rs ℓ (t / 2))
      (by simp [candNode, ht]) (by simp [No9, Expr.eval, getD_write_ne])
      (by simp [consAll, Node.nums, Nums.enc, recEnc, Expr.eval, h3, h5, h7]) rfl rfl)
  · exact Triple.ite_of_ge (by simp [Expr.eval, h3, ht]) (hb (.walk rs (ℓ + 1) (t / 2))
      (by simp [candNode, ht]) (by simp [No9, Expr.eval, getD_write_ne])
      (by simp [consAll, Node.nums, Nums.enc, recEnc, Expr.eval, h3, h5, h7]) rfl rfl)

/-- **Opening the visit of a candidate** at the walk node `walk rs ℓ o`: the node of the candidate
of the side is stored, and the local registers hold the side, the phase, the code of the
candidate, `ℓ`, `o` and the number of records, but no record. -/
theorem candOpen_triple (hB : 7 ≤ B) (hW : 16 * (2 * s + 1) ≤ W)
    (hnth : PrimComputes P a.nth Nums.nth) (hdrop : PrimComputes P a.drop Nums.drop)
    (hcons : PrimComputes P a.cons Nums.cons) {unpair : ℕ}
    (hunpair : PrimComputes P unpair sideCode)
    {g : List ℕ} {rs : List Record} {ℓ o u side p : ℕ} (hg : width g ≤ G)
    (hnode : g.getD a.node 0 = D.pk root B (.walk rs ℓ o))
    (hpk : D.pk root B (.walk rs ℓ o) < 2 ^ s)
    (hpk' : D.pk root B (candNode rs ℓ (sideCode u side)) < 2 ^ s) (hu : u < 2 ^ s)
    (hside : side < 2 ^ s) (hp : p < 2 ^ s)
    (hg' : width (write g a.node (D.pk root B (candNode rs ℓ (sideCode u side)))) ≤ G) :
    P.Triple w W G n (· = (g, [u, side, p])) (candOpen a B unpair)
      (· = (write g a.node (D.pk root B (candNode rs ℓ (sideCode u side))),
        [1, side, p, sideCode u side, 0, ℓ, o, 0, rs.length, 0])) := by
  have hE := (pk_mod_div (D := D) (root := root) hB (k := .walk rs ℓ o) (by simp)).2
  have hEle := enc_le_pk (D := D) (root := root) hB (k := .walk rs ℓ o) (by simp)
  simp only [Node.nums] at hE hEle
  have ht : sideCode u side < 2 ^ s := by
    refine lt_of_le_of_lt ?_ hu
    unfold sideCode; split <;> [exact Nat.unpair_left_le u; exact Nat.unpair_right_le u]
  refine Triple.prim_seq_of_small hW hg (r := [u, side, p]) ⟨by simp, by simp [hu, hside, hp]⟩
    (i := 3) (by omega) (by simpa [hunpair, Expr.eval, List.getD_cons_succ, List.getD_cons_zero])
    fun hr₁ => ?_
  refine Triple.load_seq_of_small hW hg hr₁ (i := 4) (j := a.node) (by omega) (hnode ▸ hpk)
    fun hr₂ => ?_
  rw [hnode] at hr₂ ⊢
  refine Triple.assign_seq_of_small hW hg hr₂ (i := 4) (by omega) ?_ fun hr₃ => ?_
  · simp only [Expr.eval, getD_write_self, hE]
    omega
  refine tNth hW hnth hg hr₃ (i := 5) (j := 1) (m := 4) (by omega) fun hr₄ => ?_
  refine tNth hW hnth hg hr₄ (i := 6) (j := 2) (m := 4) (by omega) fun hr₅ => ?_
  refine tDrop hW hdrop hg hr₅ (i := 7) (j := 3) (m := 4) (by omega) fun hr₆ => ?_
  refine Triple.assign_seq_of_small hW hg hr₆ (i := 4) (e := .const 0) (by omega)
    (Nat.two_pow_pos s) fun hr₇ => ?_
  refine (candBuild_triple hB hW hdrop hcons hg hr₇ ?_ ?_ ?_ hpk' hg').conseq (fun _ h => h)
    fun x hx => hx.trans ?_
  all_goals simp [write, Expr.eval, hunpair, hE, Nums.enc, recEnc, List.getD_cons_succ,
    List.getD_cons_zero]

end Open

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
