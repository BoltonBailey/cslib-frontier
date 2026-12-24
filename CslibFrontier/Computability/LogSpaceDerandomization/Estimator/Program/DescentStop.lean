/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentVisit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Boolean

/-!
# The stop test of a visit of the descent tour as a procedure

A restoring visit of the descent tour stops at the first accepted node it reaches, if it reaches
one: a pop node `pop rs ℓ n` with `m` records (`PositionDescent.stopAt`), which from the entries
of a visit is the node right after the close of the record it opened. The procedure `stopBody`
decides this from the packed node in the node register (`PositionDescent.pk`) for a radix
`7 ≤ B`: the packing is `6` modulo the radix, which holds exactly at pop nodes (`0` at starts, `2`
at the other nodes), and the numbers of the node after its tag, its group code and its number are
exactly the `3 * m` numbers of `m` records, which two drops of the encoded numbers check. The
radix bound is needed: with radix `6`, a pop onto the empty stack has residue `0`.

## Main definitions

* `PositionDescent.stopBody`: the stop test on the argument `[m]`.

## Main results

* `PositionDescent.stop_triple`: the stop test returns `stopAt m` of the node in the node
  register and leaves the global registers as they are.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls

attribute [-simp] List.getD_eq_getElem?_getD

namespace PositionDescent

/-- The test of the stop: the packing in register `1` is `6` modulo `B`, the encoded numbers in
register `3` are empty and those in register `4` are not. -/
private def stopE (B : ℕ) : Expr :=
  .andB (.andB (.eqB (.mod (.reg 1) (.const B)) (.const 6)) (.eqB (.reg 3) (.const 0)))
    (.notB (.eqB (.reg 4) (.const 0)))

/-- The stop test on the argument `[m]`, with the node register `node`, the radix `B` and the
primitive `drop` of encoded lists: the packing of the node, its encoded numbers, and those after
`3 + 3 * m` and `2 + 3 * m` of them, tested by a Boolean expression. -/
def stopBody (node B drop : ℕ) : Stmt :=
  .seq (.load 1 node) <| .seq (.assign 2 (.div (.reg 1) (.const (2 * B * B * B)))) <|
  .seq (.prim 3 drop [.add (.const 3) (.mul (.const 3) (.reg 0)), .reg 2]) <|
  .seq (.prim 4 drop [.add (.const 2) (.mul (.const 3) (.reg 0)), .reg 2]) <|
  .assign 0 (stopE B)

variable {ρ σ : Type} {D : PositionDescent ρ σ} {root : ρ}

/-- The test on the packing of a node and its numbers after `3 + 3 * m` and `2 + 3 * m` is
`stopAt m` of the node: only pops are `6` modulo `B`, and the two drops are empty and nonempty
exactly at `m` records. -/
private theorem stop_pk {B : ℕ} (hB : 7 ≤ B) (k : Node) (m : ℕ) :
    (decide (D.pk root B k % B = 6) &&
      decide (Nums.drop (3 + 3 * m) (D.pk root B k / (2 * B * B * B)) = 0) &&
      !decide (Nums.drop (2 + 3 * m) (D.pk root B k / (2 * B * B * B)) = 0)) = stopAt m k := by
  by_cases hs : ∃ i, k = .start i
  · obtain ⟨i, rfl⟩ := hs
    simp [pk_start_mod, stopAt]
  obtain ⟨hmod, hdiv⟩ := pk_mod_div (D := D) (root := root) hB fun j h => hs ⟨j, h⟩
  simp only [hmod, hdiv, Nums.drop_enc, Nums.enc_eq_zero, List.drop_eq_nil_iff]
  cases k with
  | pop rs ℓ n =>
    have hl := length_recNums rs
    simp only [Node.nums, List.length_cons, hl, nc, stopAt]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, beq_iff_eq]
    exact ⟨fun h => by omega, fun h => ⟨⟨trivial, by omega⟩, by omega⟩⟩
  | start i => exact absurd ⟨i, rfl⟩ hs
  | _ => simp [nc, stopAt]

/-- The test of the stop evaluates to `stopAt m k` at registers with the packing of `k` and its
numbers after `3 + 3 * m` and `2 + 3 * m`. -/
private theorem eval_stopE {B : ℕ} (hB : 7 ≤ B) (k : Node) (m : ℕ) {r : List ℕ}
    (h1 : r.getD 1 0 = D.pk root B k)
    (h3 : r.getD 3 0 = Nums.drop (3 + 3 * m) (D.pk root B k / (2 * B * B * B)))
    (h4 : r.getD 4 0 = Nums.drop (2 + 3 * m) (D.pk root B k / (2 * B * B * B))) :
    (stopE B).eval r = (stopAt m k).toNat := by
  rw [stopE, Expr.eval_andB (Expr.eval_andB Expr.eval_eqB Expr.eval_eqB)
    (Expr.eval_notB Expr.eval_eqB), ← stop_pk (D := D) (root := root) hB k m]
  simp only [Expr.eval, h1, h3, h4]

variable {P : WithCalls} {w : List Bool} {W G n s : ℕ} {g : List ℕ}

/-- **The stop test** on `[m]` returns `stopAt m` of the node packed in the node register and
leaves the global registers as they are, if the packing and `m` have at most `s` digits. -/
theorem stop_triple {B node idrop m : ℕ} {k : Node} (hB : 7 ≤ B)
    (hdrop : PrimComputes P idrop Nums.drop) (hW : 5 * (2 * s + 1) ≤ W) (hg : width g ≤ G)
    (hnode : g.getD node 0 = D.pk root B k) (hpk : D.pk root B k < 2 ^ s) (hm : m < 2 ^ s) :
    P.Triple w W G n (· = (g, [m])) (stopBody node B idrop) fun x =>
      x.1 = g ∧ x.2.getD 0 0 = (stopAt m k).toNat := by
  set pk := D.pk root B k
  set E := pk / (2 * B * B * B)
  have hE : E ≤ pk := Nat.div_le_self _ _
  have hr₀ : Small 5 s [m] := ⟨by simp, by simp [hm]⟩
  refine Triple.load_seq_of_small (i := 1) (j := node) hW hg hr₀ (by omega)
    (by rw [hnode]; exact hpk) fun hr₁ => ?_
  rw [hnode] at hr₁ ⊢
  refine Triple.assign_seq_of_small hW hg hr₁ (i := 2) (by omega)
    (by simpa [Expr.eval, getD_write_self, getD_write_ne] using hE.trans_lt hpk) fun hr₂ => ?_
  refine Triple.prim_seq_of_small hW hg hr₂ (i := 3) (by omega)
    (by simpa [hdrop, Expr.eval, getD_write_self, getD_write_ne, List.getD_cons_zero,
        List.getD_cons_succ, E] using
        ((Nums.drop_le _ _).trans hE).trans_lt hpk) fun hr₃ => ?_
  refine Triple.prim_seq_of_small hW hg hr₃ (i := 4) (by omega)
    (by simpa [hdrop, Expr.eval, getD_write_self, getD_write_ne, List.getD_cons_zero,
        List.getD_cons_succ, E] using
        ((Nums.drop_le _ _).trans hE).trans_lt hpk) fun hr₄ => ?_
  refine Triple.assign_of_small hW hg hr₄ (i := 0) (by omega) ?_ fun _ => ⟨rfl, ?_⟩
  · rw [eval_stopE (D := D) (root := root) hB k m]
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · have h0 : D.pk root B k = 0 := by simpa using hpk
        rw [← stop_pk (D := D) (root := root) hB k m, h0]
        simp
      · exact (Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow hs.ne')
    all_goals simp [getD_write_ne, getD_write_self, hdrop, Expr.eval, List.getD_cons_zero,
      List.getD_cons_succ, pk]
  · rw [getD_write_self, eval_stopE (D := D) (root := root) hB k m]
    all_goals simp [getD_write_ne, getD_write_self, hdrop, Expr.eval, List.getD_cons_zero,
      List.getD_cons_succ, pk]

/-- The stop test on `[0]` accepts a pop onto the empty stack: the close of a record of the root
row. -/
example {B node idrop ℓ j : ℕ} (hB : 7 ≤ B) (hdrop : PrimComputes P idrop Nums.drop)
    (hW : 5 * (2 * s + 1) ≤ W) (hg : width g ≤ G)
    (hnode : g.getD node 0 = D.pk root B (.pop [] ℓ j)) (hpk : D.pk root B (.pop [] ℓ j) < 2 ^ s) :
    P.Triple w W G n (· = (g, [0])) (stopBody node B idrop) fun x =>
      x.1 = g ∧ x.2.getD 0 0 = 1 :=
  stop_triple hB hdrop hW hg hnode hpk (Nat.two_pow_pos s)

/-- The stop test on `[0]` rejects a pop onto a record: a nested close. -/
example {B node idrop ℓ j : ℕ} {r : Record} (hB : 7 ≤ B) (hdrop : PrimComputes P idrop Nums.drop)
    (hW : 5 * (2 * s + 1) ≤ W) (hg : width g ≤ G)
    (hnode : g.getD node 0 = D.pk root B (.pop [r] ℓ j))
    (hpk : D.pk root B (.pop [r] ℓ j) < 2 ^ s) :
    P.Triple w W G n (· = (g, [0])) (stopBody node B idrop) fun x =>
      x.1 = g ∧ x.2.getD 0 0 = 0 :=
  stop_triple hB hdrop hW hg hnode hpk (Nat.two_pow_pos s)

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
