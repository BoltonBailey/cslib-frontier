/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactRegisterBuilder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeBundleMatch

/-!
# Compiling local data to a compact head

`Recipe.LocalData` describes a composite recipe as a tree whose leaves are stages and whose inner
nodes rekey or append. `Recipe.LocalData.compileWith` compiles such a tree to the operations of a
compact head (`Recipe.CompactOp`): it calls a leaf compiler `f` at every leaf path, which returns
the leaf's operation and a register program that the next call receives, and emits the `rekey` and
`append` nodes in postfix order (lower children first, then the upper child, then the node).

The compiled operations and registers depend only on the skeleton (`Recipe.LocalData.skel`) of
the tree (`Recipe.LocalData.compileWith_congr_skel`). The soundness theorem
`Recipe.LocalData.decodeCompactRecipe_of_compileWith` says that the head decodes to the recipe of
any local data `d'` with the same skeleton as the compiled tree, as long as every leaf operation
yields the recipe of the leaf of `d'` at its path. So one compact head serves every tree of that
skeleton.

The size of the head is bounded without encoding materialized widths in unary.
`Recipe.LocalData.length_compileWith_fst` counts the operations,
`Recipe.LocalData.length_compileWith_snd_le` the registers, and
`Recipe.LocalData.compileWith_bounded` bounds every structural natural and list length in them,
and the bit length of every binary constant (`Recipe.CompactReg.Bounded`,
`Recipe.CompactOp.Bounded`), once the leaf compiler stays within its budget and the routes of the
tree are bounded (`Recipe.LocalData.RoutesBounded`). Rekeyed and appended bundles have bounded
routes when their address and owner families are small (`Recipe.Bundle.routesBounded_rekey`,
`Recipe.Bundle.routesBounded_append`).

## Main definitions

* `Recipe.LocalData.compileWith`: the tree compiler.
* `Recipe.LocalData.RoutesBounded`, `Recipe.LocalData.RoutesBoundedList`: every `rekey` and
  `append` node of a tree is a bounded compact operation.

## Main results

* `Recipe.LocalData.decodeCompactRecipe_of_compileWith`: a compiled head decodes to the recipe of
  every tree with the same skeleton whose leaves the leaf operations yield.
* `Recipe.LocalData.compileWith_congr_skel`: trees with the same skeleton compile alike.
* `Recipe.LocalData.compileWith_prefix`, `Recipe.LocalData.length_compileWith_fst`,
  `Recipe.LocalData.length_compileWith_snd_le`, `Recipe.LocalData.compileWith_bounded`: the
  compiler extends the register program when the leaf compiler does, emits one operation per node
  and a bounded number of registers per leaf, and keeps everything bounded.
* `Recipe.Bundle.routesBounded_rekey`, `Recipe.Bundle.routesBounded_append`: bounded routes of
  rekeyed and appended bundles.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-! ### The tree compiler -/

mutual

/-- Compile local data to postfix `CompactOp`s and a register program, calling `f` at every leaf
path: child `0` is the inner stage of a rekey and the upper stage of an append, and child `i + 1` is
lower stage `i`, as in `LocalData.leafAt`. Lower children are compiled first, then the upper child,
then the node. The register program is threaded through the calls of `f` in that order, starting
from `prog`, and the compiler returns the program of the last call. It extends `prog` when every
call of `f` extends its input (`LocalData.compileWith_prefix`). -/
def LocalData.compileWith (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    LocalData → List CompactReg → List CompactOp × List CompactReg
  | .shrink _, prog => let r := f [] prog; ([r.1], r.2)
  | .refresh _, prog => let r := f [] prog; ([r.1], r.2)
  | .identity _ _, prog => let r := f [] prog; ([r.1], r.2)
  | .rekey data route, prog =>
    let r := data.compileWith (f <| 0 :: ·) prog
    (r.1 ++ [.rekey route], r.2)
  | .append upper lower route, prog =>
    let l := LocalData.compileWithList f lower 0 prog
    let u := upper.compileWith (f <| 0 :: ·) l.2
    (l.1 ++ u.1 ++ [.append lower.length route], u.2)

/-- Compile a list of lower stages, starting at lower stage `i` (child `i + 1`). -/
private def LocalData.compileWithList
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    List LocalData → ℕ → List CompactReg → List CompactOp × List CompactReg
  | [], _, prog => ([], prog)
  | data :: rest, i, prog =>
    let r1 := data.compileWith (f <| (i + 1) :: ·) prog
    let r2 := LocalData.compileWithList f rest (i + 1) r1.2
    (r1.1 ++ r2.1, r2.2)

end

mutual

/-- Every `rekey` and `append` node of local data is a `CompactOp.Bounded M L` operation. -/
@[expose] def LocalData.RoutesBounded (M L : ℕ) : LocalData → Prop
  | .shrink _ => True
  | .refresh _ => True
  | .identity _ _ => True
  | .rekey data route => data.RoutesBounded M L ∧ (CompactOp.rekey route).Bounded M L
  | .append upper lower route =>
    upper.RoutesBounded M L ∧ LocalData.RoutesBoundedList M L lower ∧
      (CompactOp.append lower.length route).Bounded M L

/-- Every entry of a list of local data has `LocalData.RoutesBounded M L`. -/
@[expose] def LocalData.RoutesBoundedList (M L : ℕ) : List LocalData → Prop
  | [] => True
  | data :: rest => data.RoutesBounded M L ∧ LocalData.RoutesBoundedList M L rest

end

private theorem LocalData.routesBoundedList_ofFn {M L m : ℕ} {g : Fin m → LocalData}
    (hg : ∀ i, (g i).RoutesBounded M L) : LocalData.RoutesBoundedList M L (List.ofFn g) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    rw [List.ofFn_succ]
    exact ⟨hg 0, ih fun i => hg i.succ⟩

mutual

private theorem LocalData.compileWith_congr_skel_aux
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    ∀ (d d' : LocalData) (prog : List CompactReg),
      d.skel = d'.skel → d.compileWith f prog = d'.compileWith f prog
  | .shrink _, d', _, h | .refresh _, d', _, h | .identity _ _, d', _, h => by
    cases d' <;> simp only [LocalData.skel, reduceCtorEq] at h
    simp only [LocalData.compileWith]
  | .rekey d₁ _, d', prog, h => by
    rcases d' with _ | _ | ⟨_, _⟩ | ⟨d₂, _⟩ | ⟨_, _, _⟩ <;>
      simp only [LocalData.skel, LocalData.rekey.injEq, reduceCtorEq] at h
    rcases h with ⟨hd, rfl⟩
    simp only [LocalData.compileWith, compileWith_congr_skel_aux (f <| 0 :: ·) d₁ d₂ prog hd]
  | .append u₁ l₁ _, d', prog, h => by
    rcases d' with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨u₂, l₂, _⟩ <;>
      simp only [LocalData.skel, LocalData.append.injEq, reduceCtorEq] at h
    rcases h with ⟨hu, hl, rfl⟩
    have hlen : l₁.length = l₂.length := by
      simpa only [LocalData.length_skelList] using congrArg List.length hl
    simp only [LocalData.compileWith, hlen]
    rw [LocalData.compileWithList_congr_skel f l₁ l₂ 0 prog hl,
      compileWith_congr_skel_aux (f <| 0 :: ·) u₁ u₂ _ hu]

private theorem LocalData.compileWithList_congr_skel
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    ∀ (l l' : List LocalData) (i : ℕ) (prog : List CompactReg),
      LocalData.skelList l = LocalData.skelList l' →
      LocalData.compileWithList f l i prog = LocalData.compileWithList f l' i prog
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [LocalData.skelList] at h
  | d :: l, d' :: l', i, prog, h => by
    simp only [LocalData.skelList, List.cons.injEq] at h
    simp only [LocalData.compileWithList,
      compileWith_congr_skel_aux (f <| (i + 1) :: ·) d d' prog h.1,
      LocalData.compileWithList_congr_skel f l l' (i + 1) _ h.2]

end

/-- **Trees with the same skeleton compile alike**: the compiled operations and registers depend
only on the skeleton of the tree. -/
theorem LocalData.compileWith_congr_skel
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    ∀ (d d' : LocalData) (prog : List CompactReg),
      d.skel = d'.skel → d.compileWith f prog = d'.compileWith f prog :=
  LocalData.compileWith_congr_skel_aux f

mutual

private theorem LocalData.compileWith_prefix_aux
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf : ∀ p prog, prog <+: (f p prog).2) :
    ∀ (d : LocalData) (prog : List CompactReg), prog <+: (d.compileWith f prog).2
  | .shrink _, prog | .refresh _, prog | .identity _ _, prog => hf [] prog
  | .rekey data _, prog => data.compileWith_prefix_aux (f <| 0 :: ·) (hf <| 0 :: ·) prog
  | .append upper lower _, prog =>
    (LocalData.compileWithList_prefix f hf lower 0 prog).trans
      (upper.compileWith_prefix_aux (f <| 0 :: ·) (hf <| 0 :: ·) _)

private theorem LocalData.compileWithList_prefix
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf : ∀ p prog, prog <+: (f p prog).2) :
    ∀ (l : List LocalData) (i : ℕ) (prog : List CompactReg),
      prog <+: (LocalData.compileWithList f l i prog).2
  | [], _, prog => List.prefix_refl prog
  | data :: rest, i, prog =>
    (data.compileWith_prefix_aux (f <| (i + 1) :: ·) (hf <| (i + 1) :: ·) prog).trans
      (LocalData.compileWithList_prefix f hf rest (i + 1) _)

end

/-- If the leaf compiler only extends the register program, so does the tree compiler. -/
theorem LocalData.compileWith_prefix (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf : ∀ p prog, prog <+: (f p prog).2) :
    ∀ (d : LocalData) (prog : List CompactReg), prog <+: (d.compileWith f prog).2 :=
  LocalData.compileWith_prefix_aux f hf

mutual

private theorem LocalData.length_compileWith_fst_aux
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    ∀ (d : LocalData) (prog : List CompactReg), (d.compileWith f prog).1.length = d.nodeCount
  | .shrink _, _ | .refresh _, _ | .identity _ _, _ => rfl
  | .rekey data _, prog => by
    simp [LocalData.compileWith, LocalData.nodeCount,
      LocalData.length_compileWith_fst_aux (f <| 0 :: ·) data prog]
  | .append upper lower _, prog => by
    simp [LocalData.compileWith, LocalData.nodeCount, Nat.add_assoc,
      LocalData.length_compileWithList_fst f lower 0 prog,
      LocalData.length_compileWith_fst_aux (f <| 0 :: ·) upper]

private theorem LocalData.length_compileWithList_fst
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    ∀ (l : List LocalData) (i : ℕ) (prog : List CompactReg),
      (LocalData.compileWithList f l i prog).1.length = LocalData.nodeCountList l
  | [], _, _ => rfl
  | data :: rest, i, prog => by
    simp [LocalData.compileWithList, LocalData.nodeCountList,
      LocalData.length_compileWith_fst_aux (f <| (i + 1) :: ·) data prog,
      LocalData.length_compileWithList_fst f rest (i + 1)]

end

/-- The tree compiler emits one operation per node. -/
@[simp]
theorem LocalData.length_compileWith_fst
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg) :
    ∀ (d : LocalData) (prog : List CompactReg), (d.compileWith f prog).1.length = d.nodeCount :=
  LocalData.length_compileWith_fst_aux f

mutual

private theorem LocalData.length_compileWith_snd_le_aux
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (C : ℕ) (hf : ∀ p prog, (f p prog).2.length ≤ prog.length + C) :
    ∀ (d : LocalData) (prog : List CompactReg),
      (d.compileWith f prog).2.length ≤ prog.length + d.leafCount * C
  | .shrink _, prog | .refresh _, prog | .identity _ _, prog => by
    simpa [LocalData.leafCount, LocalData.compileWith] using hf [] prog
  | .rekey data _, prog => data.length_compileWith_snd_le_aux (f <| 0 :: ·) C (hf <| 0 :: ·) prog
  | .append upper lower _, prog => by
    rw [LocalData.leafCount, Nat.add_mul, ← Nat.add_assoc]
    exact (upper.length_compileWith_snd_le_aux (f <| 0 :: ·) C (hf <| 0 :: ·) _).trans
      (Nat.add_le_add_right (LocalData.length_compileWithList_snd_le f C hf lower 0 prog) _)

private theorem LocalData.length_compileWithList_snd_le
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (C : ℕ) (hf : ∀ p prog, (f p prog).2.length ≤ prog.length + C) :
    ∀ (l : List LocalData) (i : ℕ) (prog : List CompactReg),
      (LocalData.compileWithList f l i prog).2.length ≤
        prog.length + LocalData.leafCountList l * C
  | [], _, prog => by simp [LocalData.compileWithList, LocalData.leafCountList]
  | data :: rest, i, prog => by
    rw [LocalData.leafCountList, Nat.add_mul, ← Nat.add_assoc]
    exact (LocalData.length_compileWithList_snd_le f C hf rest (i + 1) _).trans
      (Nat.add_le_add_right
        (data.length_compileWith_snd_le_aux (f <| (i + 1) :: ·) C (hf <| (i + 1) :: ·) prog) _)

end

/-- The tree compiler emits at most `C` registers per leaf when the leaf compiler emits at most
`C`. -/
theorem LocalData.length_compileWith_snd_le
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (C : ℕ) (hf : ∀ p prog, (f p prog).2.length ≤ prog.length + C) :
    ∀ (d : LocalData) (prog : List CompactReg),
      (d.compileWith f prog).2.length ≤ prog.length + d.leafCount * C :=
  LocalData.length_compileWith_snd_le_aux f C hf

mutual

private theorem LocalData.compileWith_bounded_aux {M L B C : ℕ}
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_len : ∀ p prog, (f p prog).2.length ≤ prog.length + C)
    (hf_bd : ∀ p prog, (∀ g ∈ prog, g.Bounded M L B) → prog.length + C ≤ M →
      (∀ g ∈ (f p prog).2, g.Bounded M L B) ∧ (f p prog).1.Bounded M L) :
    ∀ (d : LocalData) (prog : List CompactReg),
      d.RoutesBounded M L →
      (∀ g ∈ prog, g.Bounded M L B) →
      prog.length + d.leafCount * C ≤ M →
      (∀ g ∈ (d.compileWith f prog).2, g.Bounded M L B) ∧
      (∀ op ∈ (d.compileWith f prog).1, op.Bounded M L)
  | .shrink _, prog, _, hp, hlen | .refresh _, prog, _, hp, hlen
  | .identity _ _, prog, _, hp, hlen => by
    have h := hf_bd [] prog hp (by simpa [LocalData.leafCount] using hlen)
    exact ⟨h.1, List.forall_mem_singleton.mpr h.2⟩
  | .rekey data _, prog, ⟨hd, hr⟩, hp, hlen => by
    have ih := data.compileWith_bounded_aux (f <| 0 :: ·) (hf_len <| 0 :: ·) (hf_bd <| 0 :: ·) prog
      hd hp hlen
    exact ⟨ih.1, List.forall_mem_append.mpr ⟨ih.2, List.forall_mem_singleton.mpr hr⟩⟩
  | .append upper lower _, prog, ⟨hu, hl, hop⟩, hp, hlen => by
    rw [LocalData.leafCount, Nat.add_mul, ← Nat.add_assoc] at hlen
    have hl_len := LocalData.length_compileWithList_snd_le f C hf_len lower 0 prog
    have il := LocalData.compileWithList_bounded f hf_len hf_bd lower 0 prog hl hp
      (Nat.le_of_add_right_le hlen)
    have iu := upper.compileWith_bounded_aux (f <| 0 :: ·) (hf_len <| 0 :: ·) (hf_bd <| 0 :: ·) _ hu
      il.1 ((Nat.add_le_add_right hl_len _).trans hlen)
    exact ⟨iu.1, List.forall_mem_append.mpr
      ⟨List.forall_mem_append.mpr ⟨il.2, iu.2⟩, List.forall_mem_singleton.mpr hop⟩⟩

private theorem LocalData.compileWithList_bounded {M L B C : ℕ}
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_len : ∀ p prog, (f p prog).2.length ≤ prog.length + C)
    (hf_bd : ∀ p prog, (∀ g ∈ prog, g.Bounded M L B) → prog.length + C ≤ M →
      (∀ g ∈ (f p prog).2, g.Bounded M L B) ∧ (f p prog).1.Bounded M L) :
    ∀ (l : List LocalData) (i : ℕ) (prog : List CompactReg),
      LocalData.RoutesBoundedList M L l →
      (∀ g ∈ prog, g.Bounded M L B) →
      prog.length + LocalData.leafCountList l * C ≤ M →
      (∀ g ∈ (LocalData.compileWithList f l i prog).2, g.Bounded M L B) ∧
      (∀ op ∈ (LocalData.compileWithList f l i prog).1, op.Bounded M L)
  | [], _, prog, _, hp, _ => ⟨hp, fun _ h => by cases h⟩
  | data :: rest, i, prog, ⟨h1, h2⟩, hp, hlen => by
    rw [LocalData.leafCountList, Nat.add_mul, ← Nat.add_assoc] at hlen
    have hd_len :=
      data.length_compileWith_snd_le (f <| (i + 1) :: ·) C (hf_len <| (i + 1) :: ·) prog
    have i1 := data.compileWith_bounded_aux (f <| (i + 1) :: ·) (hf_len <| (i + 1) :: ·)
      (hf_bd <| (i + 1) :: ·) prog h1 hp (Nat.le_of_add_right_le hlen)
    have i2 := LocalData.compileWithList_bounded f hf_len hf_bd rest (i + 1) _ h2 i1.1
      ((Nat.add_le_add_right hd_len _).trans hlen)
    exact ⟨i2.1, List.forall_mem_append.mpr ⟨i1.2, i2.2⟩⟩

end

/-- If the leaf compiler emits at most `C` registers and keeps registers and its operation
bounded while the program, after `C` more registers, still has at most `M` registers, then the
tree compiler keeps every register and operation bounded, for a tree with bounded routes and a
program that leaves room for `C` registers per leaf. -/
theorem LocalData.compileWith_bounded {M L B C : ℕ}
    (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_len : ∀ p prog, (f p prog).2.length ≤ prog.length + C)
    (hf_bd : ∀ p prog, (∀ g ∈ prog, g.Bounded M L B) → prog.length + C ≤ M →
      (∀ g ∈ (f p prog).2, g.Bounded M L B) ∧ (f p prog).1.Bounded M L) :
    ∀ (d : LocalData) (prog : List CompactReg),
      d.RoutesBounded M L →
      (∀ g ∈ prog, g.Bounded M L B) →
      prog.length + d.leafCount * C ≤ M →
      (∀ g ∈ (d.compileWith f prog).2, g.Bounded M L B) ∧
      (∀ op ∈ (d.compileWith f prog).1, op.Bounded M L) :=
  LocalData.compileWith_bounded_aux f hf_len hf_bd

/-! ### Soundness of the tree compiler -/

mutual

/-- Running the materialized operations of a compiled tree pushes its recipe, when the leaf
operations yield the recipes of its leaves. -/
private theorem LocalData.evalOps_compileWith (cat : CompactCatalog) (bound : ℕ)
    (regs : List ℕ) (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_pref : ∀ p q, q <+: (f p q).2) :
    ∀ (d : LocalData) (prog prog' : List CompactReg) (stack : List LocalRecipe),
      (d.compileWith f prog).2 <+: prog' →
      (∀ p ℓ q, d.leafAt p = some ℓ → prog <+: q → (f p q).2 <+: prog' →
        ((f p q).1.materialize cat bound regs).Yields ℓ.recipe) →
      ((d.compileWith f prog).1.map (CompactOp.materialize cat bound regs)).foldl
        PostfixOp.step stack = d.recipe :: stack
  | .shrink _, prog, _, stack, hpref, hleaf | .refresh _, prog, _, stack, hpref, hleaf
  | .identity _ _, prog, _, stack, hpref, hleaf => by
    simpa [LocalData.compileWith] using hleaf [] _ prog rfl (List.prefix_refl prog) hpref stack
  | .rekey data _, prog, prog', stack, hpref, hleaf => by
    dsimp only [LocalData.compileWith]
    rw [List.map_append, List.foldl_append,
      data.evalOps_compileWith cat bound regs (f <| 0 :: ·) (hf_pref <| 0 :: ·) prog prog' stack
        hpref (hleaf <| 0 :: ·)]
    simp [CompactOp.materialize, PostfixOp.step, LocalData.recipe]
  | .append upper lower _, prog, prog', stack, hpref, hleaf => by
    dsimp only [LocalData.compileWith] at hpref ⊢
    set lres := LocalData.compileWithList f lower 0 prog
    have hl_pref := LocalData.compileWithList_prefix f hf_pref lower 0 prog
    have hu_pref := upper.compileWith_prefix (f <| 0 :: ·) (hf_pref <| 0 :: ·) lres.2
    rw [List.map_append, List.map_append, List.foldl_append, List.foldl_append,
      LocalData.evalOps_compileWithList cat bound regs f hf_pref lower 0 prog prog' stack
        (hu_pref.trans hpref) (fun i p ℓ q hℓ hq hp => by
          simp only [Nat.zero_add] at hp ⊢; exact hleaf ((i + 1) :: p) ℓ q hℓ hq hp),
      upper.evalOps_compileWith cat bound regs (f <| 0 :: ·) (hf_pref <| 0 :: ·) lres.2 prog' _
        hpref (fun p ℓ q hℓ hq => hleaf (0 :: p) ℓ q hℓ (hl_pref.trans hq))]
    simp only [List.map_cons, List.map_nil, CompactOp.materialize, List.foldl_cons, List.foldl_nil,
      PostfixOp.step, List.headD_cons, List.tail_cons, LocalData.recipe]
    have hlenR : (lower.reverse.map LocalData.recipe).length = lower.length := by simp
    rw [← hlenR, List.take_left, List.drop_left, List.map_reverse, List.reverse_reverse,
      LocalData.recipes_eq_map]

private theorem LocalData.evalOps_compileWithList (cat : CompactCatalog) (bound : ℕ)
    (regs : List ℕ) (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_pref : ∀ p q, q <+: (f p q).2) :
    ∀ (l : List LocalData) (i : ℕ) (prog prog' : List CompactReg) (stack : List LocalRecipe),
      (LocalData.compileWithList f l i prog).2 <+: prog' →
      (∀ j p ℓ q, LocalData.leafAtList l j p = some ℓ → prog <+: q →
        (f ((i + j + 1) :: p) q).2 <+: prog' →
        ((f ((i + j + 1) :: p) q).1.materialize cat bound regs).Yields ℓ.recipe) →
      ((LocalData.compileWithList f l i prog).1.map (CompactOp.materialize cat bound regs)).foldl
        PostfixOp.step stack = l.reverse.map LocalData.recipe ++ stack
  | [], _, _, _, _, _, _ => rfl
  | data :: rest, i, prog, prog', stack, hpref, hleaf => by
    dsimp only [LocalData.compileWithList] at hpref ⊢
    set r1 := data.compileWith (f <| (i + 1) :: ·) prog
    have h1_pref := data.compileWith_prefix (f <| (i + 1) :: ·) (hf_pref <| (i + 1) :: ·) prog
    have h2_pref := LocalData.compileWithList_prefix f hf_pref rest (i + 1) r1.2
    rw [List.map_append, List.foldl_append,
      data.evalOps_compileWith cat bound regs (f <| (i + 1) :: ·) (hf_pref <| (i + 1) :: ·)
        prog prog' stack (h2_pref.trans hpref)
        (fun p ℓ q hℓ hq hp => hleaf 0 p ℓ q hℓ hq (by simpa using hp)),
      LocalData.evalOps_compileWithList cat bound regs f hf_pref rest (i + 1) r1.2 prog'
        (data.recipe :: stack) hpref (fun j p ℓ q hℓ hq hp => by
          have hidx : i + 1 + j + 1 = i + (j + 1) + 1 := by omega
          rw [hidx]; exact hleaf (j + 1) p ℓ q hℓ (h1_pref.trans hq) (hidx ▸ hp))]
    simp [List.reverse_cons]

end

/-- **Soundness of the tree compiler.** Compile `d` with a leaf compiler `f` that only extends the
register program, and run the registers `prog'`, which extend the compiled ones. If, for every leaf
`ℓ` of `d'` at a path `p` and every program `q` between `prog` and `prog'`, the operation that `f`
emits at `p` yields `ℓ`'s recipe under the registers of `prog'`, then the compact head decodes to
the recipe of `d'`, for any `d'` with the same skeleton as `d`. -/
theorem LocalData.decodeCompactRecipe_of_compileWith (cat : CompactCatalog) (root : ℕ)
    (halo : List Bool) (f : List ℕ → List CompactReg → CompactOp × List CompactReg)
    (hf_pref : ∀ p q, q <+: (f p q).2)
    {d d' : LocalData} {prog prog' : List CompactReg}
    (hskel : d.skel = d'.skel)
    (hpref : (d.compileWith f prog).2 <+: prog')
    (hleaf : ∀ p ℓ q, d'.leafAt p = some ℓ → prog <+: q → (f p q).2 <+: prog' →
      ((f p q).1.materialize cat (root ^ 10) (runCompactRegs (root ^ 10) halo prog')).Yields
        ℓ.recipe) :
    decodeCompactRecipe cat root (prog', (d.compileWith f prog).1) halo = d'.recipe := by
  rw [LocalData.compileWith_congr_skel f d d' prog hskel] at hpref ⊢
  unfold decodeCompactRecipe evalOps
  dsimp only
  rw [d'.evalOps_compileWith cat (root ^ 10) _ f hf_pref prog prog' [] hpref hleaf]
  rfl

/-! ### Bounded routes of bundles -/

/-- A rekeyed bundle has bounded routes if its inner bundle does, it has at most `L_bd` new
addresses, and the inner bundle has at most `M_bd + 1` fields, so that the field numbers in the
route are at most `M_bd`. -/
theorem Bundle.routesBounded_rekey {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
    {M : WidthNetwork src' dst' K} {place : V → W} {A A' : W → Type} {k : ℕ}
    {scalar : Fin k → K} {eval : PreparedContraction N M place A}
    (key : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v)) {v : W}
    {bank : (eval.rekey key decode).ScalarBank v scalar}
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {c M_bd L_bd : ℕ} (order' : A' v ≃ Fin c) (inner : Bundle eval v bank.unrekey recOf lowerRec)
    (hin : inner.data.RoutesBounded M_bd L_bd) (hc : c ≤ L_bd)
    (hfields : inner.data.recipe.fields.length ≤ M_bd + 1) :
    (Bundle.rekey key decode order' inner).data.RoutesBounded M_bd L_bd := by
  refine ⟨hin, by simp [LocalRecipe.rekeyRoute, hc], fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact Nat.le_of_lt_succ ((inner.order a).isLt.trans_le hfields)

section Append

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type} {k : ℕ} {scalar : Fin k → K}
  {a : PreparedContraction N M first A} {b : PreparedContraction M T last B}
  {earlierKey : ∀ v (mid : {z // last z = v}), A mid.val → B v}
  {decode : ∀ v, B v → Option ((mid : {z // last z = v}) × A mid.val)} {v : U}
  {recOf : ((e : H) → BitString (T.width e)) → List Bool}
  {lowerB : {z // last z = v} → ((e : F) → BitString (M.width e)) → List Bool}
  {lowerA : ∀ mid : {z // last z = v}, {u : V // first u = mid.val} →
    ((e : E) → BitString (N.width e)) → List Bool}

/-- An appended bundle has bounded routes if its upper and lower bundles do, the upper bundle has
at most `L_bd` and at most `M_bd + 1` fields and at most `M_bd` owners, every lower bundle has at
most `M_bd + 1` fields and owners, and the lower bundles have at most `L_bd` owners in total. -/
theorem Bundle.routesBounded_append
    (bank : (a.append b earlierKey decode).ScalarBank v scalar)
    (ub : Bundle b v bank.upper recOf lowerB)
    (lb : ∀ mid, Bundle a mid.val (bank.lower mid) (lowerB mid) (lowerA mid)) {M_bd L_bd : ℕ}
    (hu : ub.data.RoutesBounded M_bd L_bd) (hl : ∀ mid, (lb mid).data.RoutesBounded M_bd L_bd)
    (huL : ub.data.recipe.fields.length ≤ L_bd) (huM : ub.data.recipe.fields.length ≤ M_bd + 1)
    (huO : ub.data.recipe.oldOut.length ≤ M_bd)
    (hlF : ∀ mid, (lb mid).data.recipe.fields.length ≤ M_bd + 1)
    (hlO : ∀ mid, (lb mid).data.recipe.oldOut.length ≤ M_bd + 1)
    (htotO : ∑ i, Bundle.lowerCounts bank ub lb i ≤ L_bd) :
    (Bundle.append bank ub lb).data.RoutesBounded M_bd L_bd := by
  refine ⟨hu, LocalData.routesBoundedList_ofFn fun i => hl _,
    by simp [Bundle.lowers, huO], ?_⟩
  refine ⟨by simp [Bundle.appendRoute, LocalRecipe.Route.ofOrders, huL],
    fun x hx => ?_, by simp [Bundle.appendRoute, LocalRecipe.Route.ofOrders, htotO],
    fun p hp => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    cases hd : decode v (ub.order.symm i) with
    | none => exact Nat.le_of_lt_succ (i.isLt.trans_le huM)
    | some p =>
      exact ⟨(ub.owners p.1).isLt.le.trans huO,
        Nat.le_of_lt_succ (((lb p.1).order p.2).isLt.trans_le (hlF p.1))⟩
  · obtain ⟨k', rfl⟩ := List.mem_ofFn.mp hp
    set q := finSigmaFinEquiv.symm k'
    exact ⟨q.1.isLt.le.trans huO, Nat.le_of_lt_succ (q.2.isLt.trans_le
      ((Bundle.lowerCounts_eq bank ub lb _).trans_le (hlO _)))⟩

end Append

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
