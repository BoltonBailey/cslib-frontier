/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeCompositionPolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeEncodingBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecode
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecipeRoutingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Postfix recipe programs run in polynomial time

`ePostfixOp` encodes an operation of a postfix recipe program (`Recipe.PostfixOp`), with all
numbers in unary, and `Recipe.computableInPolyTime_evalOps` shows that a multi-tape Turing
machine evaluates a postfix recipe program (`Recipe.evalOps`) in time polynomial in its encoding.

One step is polynomial-time: a leaf resolves its stage data, and `rekey` and `append` reuse the
polynomial-time rekeying and composition of local recipes. The program is a fold of steps over a
stack of recipes, so the time bound rests on a bound for every reachable stack. Sizes do not blow
up, even for adversarial programs. Each recipe on the stack is consumed by at most one
composition, so the total hidden width and the total number of selector maps of the stack never
exceed what the leaves pushed. Every recipe on the stack is therefore small
(`Recipe.LocalRecipe.Small`) for `S` the encoded length of the program, hence at most
`376 * (S + 1) ^ 4` long (`Recipe.length_eLocalRecipe_le`), and every reachable stack is at most
`753 * (S + 1) ^ 5` long.

## Main definitions

* `Recipe.ePostfixOp`: the encoding of an operation of a postfix recipe program.

## Main results

* `Recipe.computableInPolyTime_evalOps`: a postfix recipe program is polynomial-time.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Encoding of an operation of a postfix recipe program: a constructor tag, then its stage
data, or its unary data (identity field count and width, rekey route, number of lower recipes,
composition route). -/
enc_inductive ePostfixOp : PostfixOp where
  | shrink : eStageData
  | refresh : eCopyStageData
  | identity : encUnary, encUnary
  | rekey : (encList (encOption encUnary))
  | append : encUnary, eRoute

attribute [nolint defsWithUnderscore] ePostfixOp_toSum ePostfixOp_elim

/-- One step of a postfix recipe program is polynomial-time, jointly in the stack and the
operation. -/
private theorem computableInPolyTime_step :
    ComputableInPolyTime (fun p : List LocalRecipe × PostfixOp => p.2.step p.1)
      (encProd (encList eLocalRecipe) ePostfixOp) (encList eLocalRecipe) :=
  (ePostfixOp_elim_polyTime (encP := encList eLocalRecipe) (encE := encList eLocalRecipe)
    (g0 := fun q : List LocalRecipe × StageData => q.2.recipe :: q.1)
    (g1 := fun q : List LocalRecipe × CopyStageData => q.2.recipe :: q.1)
    (g2 := fun q : List LocalRecipe × ℕ × ℕ => LocalRecipe.identity q.2.1 q.2.2 :: q.1)
    (g3 := fun q : List LocalRecipe × List (Option ℕ) => (q.1.headD .empty).rekey q.2 :: q.1.tail)
    (g4 := fun q : List LocalRecipe × ℕ × LocalRecipe.Route =>
      (q.1.headD .empty).compose (q.1.tail.take q.2.1).reverse q.2.2 :: q.1.tail.drop q.2.1)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)).of_enc_eq
    fun ⟨_, o⟩ => by
      apply congrArg (encList eLocalRecipe)
      cases o <;> simp [ePostfixOp_elim, ePostfixOp_toSum, PostfixOp.step]

/-! ### The stack bound -/

/-- The total encoded length of the operations of a postfix program. -/
private def opsWeight (ops : List PostfixOp) : ℕ :=
  (ops.map fun o => (ePostfixOp o).length).sum

private theorem opsWeight_append_singleton (c : List PostfixOp) (o : PostfixOp) :
    opsWeight (c ++ [o]) = opsWeight c + (ePostfixOp o).length := by
  simp [opsWeight]

/-- The bound on the stack after the prefix `consumed` of a postfix program: it has at most one
recipe per operation, its hidden widths and its numbers of maps add up to at most the encoded
length of the prefix, and each of its recipes is small for `S`. -/
private structure PostfixStackBound (S : ℕ) (consumed : List PostfixOp)
    (stack : List LocalRecipe) : Prop where
  length : stack.length ≤ consumed.length
  hidden : (stack.map (·.hidden)).sum ≤ opsWeight consumed
  maps : (stack.map (·.maps.length)).sum ≤ opsWeight consumed
  small : ∀ R ∈ stack, R.Small S

private theorem PostfixStackBound.nil (S : ℕ) : PostfixStackBound S [] [] :=
  ⟨le_rfl, by simp [opsWeight], by simp [opsWeight], by simp⟩

private theorem small_headD {S : ℕ} {st : List LocalRecipe} (h : ∀ R ∈ st, R.Small S) :
    (st.headD .empty).Small S :=
  match st with
  | [] => LocalRecipe.small_empty S
  | R :: _ => h R List.mem_cons_self

/-- A function vanishing on the empty recipe sums over a stack as its head plus its tail. -/
private theorem sum_map_headD_tail (f : LocalRecipe → ℕ) (hf : f .empty = 0)
    (st : List LocalRecipe) : f (st.headD .empty) + (st.tail.map f).sum = (st.map f).sum := by
  cases st <;> simp [hf]

/-- Splitting a stack at an append: its head, the reversed lower recipes and the rest. -/
private theorem sum_split_append (f : LocalRecipe → ℕ) (hf : f .empty = 0)
    (st : List LocalRecipe) (lower : ℕ) : f (st.headD .empty) +
      (((st.tail.take lower).reverse).map f).sum + ((st.tail.drop lower).map f).sum =
      (st.map f).sum := by
  rw [← sum_map_headD_tail f hf st, List.map_reverse, List.sum_reverse, Nat.add_assoc,
    ← List.sum_append, ← List.map_append, List.take_append_drop]

/-- Pushing a recipe that is small for the length of the operation. -/
private theorem PostfixStackBound.push {S : ℕ} {c : List PostfixOp} {st : List LocalRecipe}
    (h : PostfixStackBound S c st) {o : PostfixOp} {L : LocalRecipe}
    (hL : L.Small (ePostfixOp o).length) (hS : (ePostfixOp o).length ≤ S) :
    PostfixStackBound S (c ++ [o]) (L :: st) where
  length := by simpa using h.length
  hidden := by
    simpa only [List.map_cons, List.sum_cons, opsWeight_append_singleton, Nat.add_comm] using
      Nat.add_le_add h.hidden hL.hidden
  maps := by
    simpa only [List.map_cons, List.sum_cons, opsWeight_append_singleton, Nat.add_comm] using
      Nat.add_le_add h.maps hL.mapsLength
  small R hR := (List.mem_cons.1 hR).elim (fun hr => hr ▸ hL.mono hS) (h.small R)

/-- **One step keeps the stack bound**, for an operation and a prefix of encoded length at
most `S`. -/
private theorem PostfixStackBound.step {S : ℕ} {c : List PostfixOp} {st : List LocalRecipe}
    (h : PostfixStackBound S c st) (o : PostfixOp) (hS : (ePostfixOp o).length ≤ S)
    (hc : opsWeight c ≤ S) : PostfixStackBound S (c ++ [o]) (o.step st) := by
  have hhead := small_headD h.small
  have hle : opsWeight c ≤ opsWeight (c ++ [o]) := by rw [opsWeight_append_singleton]; omega
  have hH := h.hidden; have hM := h.maps; have hL := h.length
  cases o with
  | shrink D =>
    exact h.push (D.small_recipe.mono (by enc_len [ePostfixOp_apply, ePostfixOp_toSum])) hS
  | refresh D =>
    exact h.push (D.small_recipe.mono (by enc_len [ePostfixOp_apply, ePostfixOp_toSum])) hS
  | identity fields width =>
    have : fields + width + 1 ≤ (ePostfixOp (.identity fields width)).length := by
      enc_len [ePostfixOp_apply, ePostfixOp_toSum]
    exact h.push (LocalRecipe.small_identity (by omega) (by omega) (by omega)) hS
  | rekey route =>
    have hroute : route.length ≤ S :=
      le_trans (by simp [ePostfixOp_apply, ePostfixOp_toSum]; omega) hS
    have := sum_map_headD_tail (·.hidden) rfl st
    have := sum_map_headD_tail (·.maps.length) rfl st
    refine ⟨by simp only [PostfixOp.step, List.length_cons, List.length_tail,
        List.length_append]; omega,
      by simp only [PostfixOp.step, List.map_cons, List.sum_cons, LocalRecipe.rekey]; omega,
      by simp only [PostfixOp.step, List.map_cons, List.sum_cons, LocalRecipe.rekey]; omega,
      List.forall_mem_cons.mpr ⟨hhead.rekey hroute, fun R hR =>
        h.small R (List.mem_of_mem_tail hR)⟩⟩
  | append lower route =>
    have hroute : route.fields.length + route.old.length ≤ S :=
      le_trans (by simp [ePostfixOp_apply, ePostfixOp_toSum, eRoute_apply]; omega) hS
    have := sum_split_append (·.hidden) rfl st lower
    have := sum_split_append (·.maps.length) rfl st lower
    have := LocalRecipe.compose_hidden_le (st.headD .empty) (st.tail.take lower).reverse route
    have := LocalRecipe.compose_maps_le (st.headD .empty) (st.tail.take lower).reverse route
    refine ⟨by simp only [PostfixOp.step, List.length_cons, List.length_drop, List.length_tail,
        List.length_append]; omega,
      by simp only [PostfixOp.step, List.map_cons, List.sum_cons]; omega,
      by simp only [PostfixOp.step, List.map_cons, List.sum_cons]; omega,
      List.forall_mem_cons.mpr ⟨hhead.compose (fun R hR => h.small R
          (List.mem_of_mem_tail (List.mem_of_mem_take (List.mem_reverse.1 hR))))
          (by omega) (by omega) (by omega) (by omega),
        fun R hR => h.small R (List.mem_of_mem_tail (List.mem_of_mem_drop hR))⟩⟩

/-- A stack within the bound for a prefix of a program is at most `753 * (S + 1) ^ 5` long, for
`S` the encoded length of the program. -/
private theorem PostfixStackBound.length_le {c ops : List PostfixOp} {st : List LocalRecipe}
    (h : PostfixStackBound (encList ePostfixOp ops).length c st) (hc : c <+: ops) :
    (encList eLocalRecipe st).length ≤ 753 * ((encList ePostfixOp ops).length + 1) ^ 5 := by
  set S := (encList ePostfixOp ops).length
  have hX : 1 ≤ (S + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos S)
  refine (length_encList_le_mul eLocalRecipe (n := S) (b := 376 * (S + 1) ^ 4)
    (h.length.trans (hc.length_le.trans (length_le_length_encList ePostfixOp ops)))
    fun R hR => length_eLocalRecipe_le (h.small R hR)).trans ?_
  rw [pow_succ]
  nlinarith

/-! ### Evaluation -/

/-- **A postfix recipe program is polynomial-time.** -/
theorem computableInPolyTime_evalOps :
    ComputableInPolyTime evalOps (encList ePostfixOp) eLocalRecipe := by
  unfold evalOps
  refine listHeadDWithInput (foldl_spec (list := fun ops => ops) (init := fun _ => [])
    (step := PostfixOp.step) id' (const []) computableInPolyTime_step
    (fun ops c st => PostfixStackBound (encList ePostfixOp ops).length c st)
    (fun _ => .nil _) ?_ (size := fun ops => 753 * ((encList ePostfixOp ops).length + 1) ^ 5)
    (.of_forall_le 753 5 fun _ => le_rfl) fun _ _ _ hpre h => h.length_le hpre).1 (const _)
  intro ops c st o hpre h
  have hc : opsWeight (c ++ [o]) ≤ _ := ((hpre.sublist.map _).sum_le_sum fun _ _ =>
    Nat.zero_le _).trans (sum_length_le_length_encList ePostfixOp ops)
  rw [opsWeight_append_singleton] at hc
  exact h.step o (by omega) (by omega)

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
