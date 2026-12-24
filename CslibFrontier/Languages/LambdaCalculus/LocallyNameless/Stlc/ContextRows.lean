/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ContextLayout

/-!
# Existence and size of shared context layouts

List the subtrees of the enclosing types, share equal entries and put
the atoms first. Insert the source occurrences after this table using the
designated root of each stack entry. This proves representability of each
well-scoped input. The parallel program starts with this data already supplied.

## Main results

* `ContextLayout.exists_layout` bounds the row count by the total number of
  syntax nodes and unshared type nodes. No typing assumption is used.
* `ContextLayout.exists_named_layout` covers locally closed terms with
  free variables declared by an ordinary named context.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc

open Untyped

universe u v

variable {Var : Type u} {Base : Type v} {t : Term Var}

/-- The unshared size counts one node per source occurrence and type node
in the supplied list of enclosing types. -/
@[expose] def openInputSize (Δ : List (Ty Base)) (t : Term Var) : ℕ :=
  t.nodeCount + (Δ.flatMap Ty.subtrees).length

namespace ContextLayout

variable {F : Type*}

private theorem intern (Δ : List (Ty (Base ⊕ F))) :
    ∃ (pool : List (Ty (Base ⊕ F))) (k : ℕ) (names : Fin k ↪ Base) (small : k ≤ pool.length),
      pool.length ≤ (Δ.flatMap Ty.subtrees).length ∧
      (∀ B, B ∈ pool ↔ B ∈ Δ.flatMap Ty.subtrees) ∧
      Function.Injective pool.get ∧
      (∀ a, pool.get (a.castLE small) = .base (.inl (names a))) ∧
      ∀ i b, pool.get i = .base (.inl b) → ∃ a, i = a.castLE small ∧ names a = b := by
  classical
  let nodes := Δ.flatMap Ty.subtrees
  let atom (T : Ty (Base ⊕ F)) := decide (∃ b, T = .base (.inl b))
  let distinct := nodes.dedup
  let atoms := distinct.filter atom
  let rest := distinct.filter fun t => !atom t
  let pool := atoms ++ rest
  have perm : pool.Perm distinct := List.filter_append_perm _ _
  have unique := List.nodup_iff_injective_get.mp
    (perm.nodup_iff.mpr (List.nodup_dedup _))
  have small : atoms.length ≤ pool.length := by simp [pool]
  have named (a : Fin atoms.length) : ∃ b, pool.get (a.castLE small) = .base (.inl b) := by
    change ∃ b, (atoms ++ rest)[a.val]'(lt_of_lt_of_le a.isLt small) = Ty.base (.inl b)
    rw [List.getElem_append_left a.isLt]
    exact of_decide_eq_true (List.mem_filter.mp (atoms.get_mem a)).2
  choose name value using named
  have inj : Function.Injective name := by
    intro a b h
    have eq := value a
    rw [h, ← value b] at eq
    exact (Fin.castLEEmb small).injective (unique eq)
  refine ⟨pool, atoms.length, ⟨name, inj⟩, small,
    perm.length_eq.trans_le (List.dedup_sublist _).length_le, ?_, unique, value, ?_⟩
  · exact fun _ => perm.mem_iff.trans List.mem_dedup
  · intro i b h
    have before : i.val < atoms.length := by
      by_contra! le
      rw [List.get_eq_getElem, List.getElem_append_right le] at h
      have member : Ty.base (.inl b) ∈ rest := List.mem_of_getElem h
      simpa [atom] using (List.mem_filter.mp member).2
    let a : Fin atoms.length := ⟨i.val, before⟩
    exact ⟨a, rfl, Sum.inl.inj (Ty.base.inj ((value a).symm.trans h))⟩

private theorem split_rows (c l : ℕ) :
    let first := (List.finRange c).map (Fin.castLEEmb (Nat.le_add_right c l))
    let last := List.ofFn (Fin.natAdd c : Fin l → Fin (c + l))
    (last ++ first).Perm (List.finRange (c + l)) := by
  rw [← List.ofFn_id (c + l), List.ofFn_add]
  dsimp only [id_eq]
  rw [List.ofFn_eq_map (f := fun i : Fin c => i.castLE (Nat.le_add_right c l))]
  exact List.perm_append_comm

/-- Any well-scoped fragment with enclosing stack `Δ` has a resolved layout
with at most one row per syntax occurrence and unshared type node. The
construction works even for an empty stack or an untypable source. -/
theorem exists_layout [DecidableEq Var] (Δ : List (Ty (Base ⊕ F))) (free : t.fv = ∅)
    (closedAt : t.LcAt Δ.length) :
    ∃ (n k : ℕ) (rows : Fin n → ScopedRow n) (scope : List (Fin n))
      (r : Fin n) (names : Fin k ↪ Base) (source : ResolvedLayout rows scope r t),
      Nonempty (ContextLayout source names Δ) ∧ n ≤ openInputSize Δ t := by
  classical
  obtain ⟨pool, k, names, small, len, mem, inj, atoms, atom⟩ := intern Δ
  have present (A : {A // A ∈ Δ}) : ∃ i, pool.get i = A.val :=
    List.mem_iff_get.mp ((mem _).mpr (List.mem_flatMap.mpr ⟨A.val, A.property, A.val.mem_subtrees⟩))
  choose rootOf atRoot using present
  let roots := Δ.attach.map rootOf
  have stack : roots.map pool.get = Δ := by
    simp only [roots, List.map_map, Function.comp_def, atRoot, List.attach_map_subtype_val]
  let c := pool.length
  let l := t.nodeCount
  let n := c + l
  let row : Fin c ↪ Fin n := Fin.castLEEmb (Nat.le_add_right c l)
  let places := List.ofFn (Fin.natAdd c : Fin l → Fin n)
  have partition : (places ++ (List.finRange c).map row).Perm (List.finRange n) := split_rows c l
  obtain ⟨unique, _, separate⟩ := List.nodup_append'.mp
    (partition.nodup_iff.mpr (List.nodup_finRange _))
  have sub (i : Fin c) : pool.get i ∈ Δ.flatMap Ty.subtrees :=
    (mem _).mp (List.get_mem _ _)
  have desc (i : Fin c) : ∃ data : ScopedRow n,
      (∀ b, pool.get i = .base b → data = .leaf (row i)) ∧
      ∀ A B, pool.get i = .arrow A B →
        ∃ j l, data = .arrow (row j) (row l) ∧ pool.get j = A ∧ pool.get l = B := by
    have tree := sub i
    cases eq : pool.get i with
    | base b => exact ⟨.leaf (row i), fun _ _ => rfl, fun _ _ h => by cases h⟩
    | arrow a b =>
      obtain ⟨C, hc, sub⟩ := List.mem_flatMap.mp (eq ▸ tree : Ty.arrow a b ∈ Δ.flatMap Ty.subtrees)
      have child (X) (h : X ∈ (Ty.arrow a b).subtrees) : ∃ j, pool.get j = X :=
        List.mem_iff_get.mp ((mem _).mpr (List.mem_flatMap.mpr ⟨C, hc, Ty.subtrees_subset sub h⟩))
      obtain ⟨j, hj⟩ := child a (List.mem_cons_of_mem _ (List.mem_append_left _ a.mem_subtrees))
      obtain ⟨l, hl⟩ := child b (List.mem_cons_of_mem _ (List.mem_append_right _ b.mem_subtrees))
      refine ⟨.arrow (row j) (row l), (fun _ h => by cases h), ?_⟩
      rintro _ _ eq
      cases eq
      exact ⟨j, l, rfl, hj, hl⟩
  choose data spec using desc
  let initial := Function.extend row data ScopedRow.bound
  have indices : t.LcAt (roots.map row).length := by
    have length := congrArg List.length stack
    rw [List.length_map] at length ⊢
    rwa [length]
  obtain ⟨rows, root, source, preorder, other⟩ :=
    ResolvedLayout.realize free indices places unique (List.length_ofFn) initial
  have stored (i) : rows (row i) = data i :=
    (other _ (List.disjoint_right.mp separate
      (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩))).trans (row.injective.extend_apply _ _ i)
  have fit : k ≤ n := small.trans (Nat.le_add_right _ _)
  refine ⟨n, k, rows, _, root, names, source, ⟨⟨c, row, pool.get, roots, rfl, stack,
    preorder.symm ▸ partition, sub, fit, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · exact fun a => ⟨a.castLE small, rfl, atoms a⟩
  · exact fun i b h => ⟨(stored _).trans ((spec _).1 b h), fun _ hj => inj (hj.trans h.symm)⟩
  · intro i b h
    obtain ⟨a, rfl, eq⟩ := atom i b h
    exact ⟨a, rfl, eq⟩
  · intro i A B h
    rw [stored]
    exact (spec i).2 A B h
  · exact (Nat.add_le_add_right len l).trans_eq (Nat.add_comm _ _)

/-- Resolve an ordinary open term and obtain a table that reopens to the
original syntax. The row bound counts the supplied types and the original
term. No typing derivation or well-formedness of the context is needed here. -/
theorem exists_named_layout [DecidableEq Var] [HasFresh Var]
    {Γ : Context Var (Ty (Base ⊕ F))}
    (lc : t.LC) (declared : t.fv ⊆ Γ.dom) :
    let s := closeStack 0 Γ.keys t
    openStack 0 Γ.keys s = t ∧
    ∃ (n k : ℕ) (rows : Fin n → ScopedRow n) (scope : List (Fin n))
      (r : Fin n) (names : Fin k ↪ Base) (source : ResolvedLayout rows scope r s),
      Nonempty (ContextLayout source names (stackOf Γ)) ∧
        n ≤ openInputSize (stackOf Γ) t := by
  obtain ⟨free, indices, back, length⟩ :=
    closeStack_spec (xs := Γ.keys) ((Term.lcAt_iff_LC _).mpr lc) declared
  refine ⟨back, ?_⟩
  have len : 0 + Γ.keys.length = (stackOf Γ).length := by simp [List.keys, stackOf]
  rw [len] at indices
  simpa only [openInputSize, length] using exists_layout (stackOf Γ) free indices

end ContextLayout

end Cslib.LambdaCalculus.LocallyNameless.Stlc
