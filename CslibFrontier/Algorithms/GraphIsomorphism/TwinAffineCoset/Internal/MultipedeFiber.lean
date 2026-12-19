/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset.Multipede
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum

/-!
# Internal fiber-quotient and `1`-WL spine machinery for twisted multipedes

Privately imported implementation substrate for
`CslibFrontier.Algorithms.GraphIsomorphism.TwinAffineCoset`: equitable fiber quotient
(`MultipedeFiber`, `vertexFiber`, `fiberCard`, `fiberNeighborCount`), exact fiber/neighbor counts,
shift bijections (`multipedeShiftEquiv`), and quotient-level `1`-WL spine identification
(`multipedeGraph_stableColoring_eq_iff`, `vertexFiber_iso_eq`).
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset.Internal

open SimpleGraph Finset Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset

/-! ### `ZMod 2` and parity-assignment counting helpers -/

/-- Row-weight `≥ 2` guarantees nonempty row support. -/
theorem nonempty_row_support {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card) (j : Fin m) :
    Nonempty {i : Fin s // A j i ≠ 0} := by
  have hc : 2 ≤ Fintype.card {i : Fin s // A j i ≠ 0} := by
    rw [Fintype.card_subtype]
    exact hrow j
  exact Fintype.card_pos_iff.1 (by omega)

/-- Matrix-vector product over `ZMod 2` equals the sum over the nonzero row support. -/
theorem mulVec_eq_sum_support {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (γ : Fin s → ZMod 2) (j : Fin m) :
    A.mulVec γ j = ∑ u : {i : Fin s // A j i ≠ 0}, γ u.val := by
  rw [Matrix.mulVec, dotProduct,
    (Finset.sum_subtype (Finset.univ.filter fun i : Fin s => A j i ≠ 0)
      (p := fun i : Fin s => A j i ≠ 0) (fun _ => by simp) γ).symm]
  exact ForMathlib.sum_zmodTwo_smul_eq_sum_filter Finset.univ (A j) γ

private theorem card_parity_subtype_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (c : ZMod 2) :
    Fintype.card {α : ι → ZMod 2 // ∑ i, α i = c} = 2 ^ (Fintype.card ι - 1) := by
  let e : {α : ι → ZMod 2 // ∑ i, α i = c} ≃ ({j : ι // j ≠ i₀} → ZMod 2) :=
    { toFun := fun α j => α.val j.val
      invFun := fun β => ⟨fun j => if h : j = i₀ then c + ∑ k, β k else β ⟨j, h⟩, by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
        simp only [↓reduceDIte]
        rw [Fintype.sum_congr _ _ fun k => dite_eq_right k.property, add_assoc,
          CharTwo.add_self_eq_zero, add_zero]⟩
      left_inv := fun ⟨α, hc⟩ => Subtype.ext <| funext fun j => by
        by_cases hj : j = i₀
        · subst hj
          simp only [↓reduceDIte]
          rw [Fintype.sum_eq_add_sum_subtype_ne α j] at hc
          simpa [add_assoc, CharTwo.add_self_eq_zero] using
            (congrArg (· + ∑ k : {k : ι // k ≠ j}, α k.val) hc).symm
        · simp [hj]
      right_inv := fun _ => funext fun j => by simp [j.property] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

private theorem card_parity_subtype_fixed_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (c x : ZMod 2) :
    Fintype.card {α : {α : ι → ZMod 2 // ∑ i, α i = c} // α.val i₀ = x} =
      2 ^ (Fintype.card ι - 2) := by
  let e : {α : {α : ι → ZMod 2 // ∑ i, α i = c} // α.val i₀ = x} ≃
      {β : {j : ι // j ≠ i₀} → ZMod 2 // ∑ j, β j = c + x} :=
    { toFun := fun ⟨⟨α, hc⟩, hx⟩ => ⟨fun j => α j.val, by
        change α i₀ = x at hx
        rw [Fintype.sum_eq_add_sum_subtype_ne α i₀, hx] at hc
        simpa [← add_assoc, CharTwo.add_self_eq_zero, add_comm] using congrArg (x + ·) hc⟩
      invFun := fun ⟨β, hβ⟩ => ⟨⟨fun j => if h : j = i₀ then x else β ⟨j, h⟩, by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
        simp only [↓reduceDIte]
        rw [Fintype.sum_congr _ _ fun j => dite_eq_right j.property, hβ, add_comm c x, ← add_assoc,
          CharTwo.add_self_eq_zero, zero_add]⟩, by simp⟩
      left_inv := fun ⟨⟨α, _⟩, hx⟩ => Subtype.ext <| Subtype.ext <| funext fun j => by
        change α i₀ = x at hx
        by_cases hj : j = i₀ <;> simp [hj, hx]
      right_inv := fun _ => Subtype.ext <| funext fun j => by simp [j.property] }
  rw [Fintype.card_congr e, card_parity_subtype_eq ⟨i₁, hne.symm⟩ (c + x),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Nat.sub_sub]

private theorem card_parityAssign_fixed {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (j : Fin m) (i : Fin s) (hi : A j i ≠ 0) (bit : ZMod 2) :
    letI : Fintype {α : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α u = b j} := Subtype.fintype _
    ((Finset.univ : Finset {α : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α u = b j}).filter
      fun α => α.val ⟨i, hi⟩ = bit).card =
      2 ^ ((Finset.univ.filter fun k : Fin s => A j k ≠ 0).card - 2) := by
  have hc : 2 ≤ Fintype.card {k : Fin s // A j k ≠ 0} := by
    rw [Fintype.card_subtype]
    exact hrow j
  have ⟨u₁, hne⟩ : ∃ u₁ : {k : Fin s // A j k ≠ 0}, (⟨i, hi⟩ : {k : Fin s // A j k ≠ 0}) ≠ u₁ := by
    obtain ⟨a, b', hab⟩ := Fintype.one_lt_card_iff.1
      (by omega : 1 < Fintype.card {k : Fin s // A j k ≠ 0})
    by_cases ha : (⟨i, hi⟩ : {k : Fin s // A j k ≠ 0}) = a
    · exact ⟨b', ha.symm ▸ hab⟩
    · exact ⟨a, ha⟩
  rw [← Fintype.card_subtype, card_parity_subtype_fixed_coord ⟨i, hi⟩ u₁ hne (b j) bit,
    Fintype.card_subtype]

/-- Fiber-preserving shift bijection between `MultipedeVertex m s A b₁` and
`MultipedeVertex m s A b₂` induced by foot shifts `γFoot` and clause shifts `δClause`. -/
@[expose] def multipedeShiftEquiv {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b₁ b₂ : Fin m → ZMod 2}
    (γFoot : Fin s → ZMod 2)
    (δClause : (j : Fin m) → {i : Fin s // A j i ≠ 0} → ZMod 2)
    (hδ : ∀ j, ∑ k, δClause j k = b₁ j + b₂ j) :
    MultipedeVertex m s A b₁ ≃ MultipedeVertex m s A b₂ :=
  let shift {c₁ c₂ : Fin m → ZMod 2} (h : ∀ j, ∑ k, δClause j k = c₁ j + c₂ j) :
      MultipedeVertex m s A c₁ → MultipedeVertex m s A c₂
    | .foot i x => .foot i (x + γFoot i)
    | .parity j α hα => .parity j (fun k => α k + δClause j k) (by
        rw [Finset.sum_add_distrib, hα, h j, ← add_assoc, CharTwo.add_self_eq_zero, zero_add])
    | .segHub i => .segHub i
    | .clsHub j => .clsHub j
    | .tailMid => .tailMid
    | .tailLeaf => .tailLeaf
  have hinv {c₁ c₂ : Fin m → ZMod 2} (h₁ : ∀ j, ∑ k, δClause j k = c₁ j + c₂ j)
      (h₂ : ∀ j, ∑ k, δClause j k = c₂ j + c₁ j) (v : MultipedeVertex m s A c₁) :
      shift h₂ (shift h₁ v) = v := by
    cases v with
    | foot _ _ => simp [shift, add_assoc, CharTwo.add_self_eq_zero]
    | parity _ _ _ =>
      simp only [shift, MultipedeVertex.parity.injEq, heq_eq_eq, true_and]
      funext k
      simp [add_assoc, CharTwo.add_self_eq_zero]
    | segHub _ | clsHub _ | tailMid | tailLeaf => rfl
  let hδ' : ∀ j, ∑ k, δClause j k = b₂ j + b₁ j := fun j => (hδ j).trans (add_comm _ _)
  ⟨shift hδ, shift hδ', hinv hδ hδ', hinv hδ' hδ⟩

/-! ### Equitable fiber quotient `MultipedeFiber` -/

/-- The twist-independent fiber index of a vertex of `multipedeGraph A b`. -/
inductive MultipedeFiber (m s : ℕ) : Type
  /-- The 2-vertex foot pair of segment `seg`. -/
  | foot (seg : Fin s)
  /-- The parity-gadget class of clause `cls`. -/
  | parity (cls : Fin m)
  /-- Spine hub of segment `seg`. -/
  | segHub (seg : Fin s)
  /-- Spine hub of clause `cls`. -/
  | clsHub (cls : Fin m)
  /-- Penultimate spine-anchor vertex. -/
  | tailMid
  /-- Degree-`1` spine-anchor leaf. -/
  | tailLeaf
  deriving DecidableEq

instance {m s : ℕ} : Fintype (MultipedeFiber m s) :=
  Fintype.ofEquiv (Fin s ⊕ Fin m ⊕ Fin s ⊕ Fin m ⊕ Bool)
    { toFun
        | .inl i => .foot i
        | .inr (.inl j) => .parity j
        | .inr (.inr (.inl i)) => .segHub i
        | .inr (.inr (.inr (.inl j))) => .clsHub j
        | .inr (.inr (.inr (.inr false))) => .tailMid
        | .inr (.inr (.inr (.inr true))) => .tailLeaf
      invFun
        | .foot i => .inl i
        | .parity j => .inr (.inl j)
        | .segHub i => .inr (.inr (.inl i))
        | .clsHub j => .inr (.inr (.inr (.inl j)))
        | .tailMid => .inr (.inr (.inr (.inr false)))
        | .tailLeaf => .inr (.inr (.inr (.inr true)))
      left_inv y := by rcases y with _ | _ | _ | _ | (_ | _) <;> rfl
      right_inv x := by cases x <;> rfl }

/-- Summation over `MultipedeFiber m s` split by constructor family. -/
theorem sum_multipedeFiber {m s : ℕ} {R : Type*} [AddCommMonoid R] (g : MultipedeFiber m s → R) :
    ∑ f : MultipedeFiber m s, g f =
      (∑ i : Fin s, g (.foot i)) + (∑ j : Fin m, g (.parity j)) +
      (∑ i : Fin s, g (.segHub i)) + (∑ j : Fin m, g (.clsHub j)) +
      (g .tailLeaf + g .tailMid) := by
  change (Finset.univ.map _).sum g = _
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Equiv.coe_fn_mk,
    Fintype.sum_sum_type, Fintype.sum_bool, add_assoc]

/-- Projection of a multipede vertex to its twist-independent fiber. -/
@[expose] def vertexFiber {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} : MultipedeVertex m s A b → MultipedeFiber m s
  | .foot i _ => .foot i
  | .parity j _ _ => .parity j
  | .segHub i => .segHub i
  | .clsHub j => .clsHub j
  | .tailMid => .tailMid
  | .tailLeaf => .tailLeaf

/-- Exact size of fiber `f` in `MultipedeVertex m s A b` (independent of `b`). -/
@[expose] def fiberCard {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) : MultipedeFiber m s → ℕ
  | .foot _ => 2
  | .parity j => 2 ^ ((Finset.univ.filter fun i : Fin s => A j i ≠ 0).card - 1)
  | .segHub _ | .clsHub _ | .tailMid | .tailLeaf => 1

/-- Exact number of neighbors in fiber `f'` of any vertex in fiber `f` (independent of `b`). -/
@[expose] def fiberNeighborCount {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) :
    MultipedeFiber m s → MultipedeFiber m s → ℕ
  | .tailLeaf, .tailMid => 1
  | .tailMid, .tailLeaf => 1
  | .tailMid, .segHub i => if i.val = 0 then 1 else 0
  | .segHub i, .tailMid => if i.val = 0 then 1 else 0
  | .segHub i₁, .segHub i₂ => if i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val then 1 else 0
  | .segHub i, .clsHub j => if i.val + 1 = s ∧ j.val = 0 then 1 else 0
  | .clsHub j, .segHub i => if i.val + 1 = s ∧ j.val = 0 then 1 else 0
  | .clsHub j₁, .clsHub j₂ => if j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val then 1 else 0
  | .segHub i₁, .foot i₂ => if i₁ = i₂ then 2 else 0
  | .foot i₁, .segHub i₂ => if i₁ = i₂ then 1 else 0
  | .foot i₁, .foot i₂ => if i₁ = i₂ then 1 else 0
  | .clsHub j₁, .parity j₂ =>
    if j₁ = j₂ then 2 ^ ((Finset.univ.filter fun i : Fin s => A j₁ i ≠ 0).card - 1) else 0
  | .parity j₁, .clsHub j₂ => if j₁ = j₂ then 1 else 0
  | .parity j, .foot i => if A j i ≠ 0 then 1 else 0
  | .foot i, .parity j =>
    if A j i ≠ 0 then 2 ^ ((Finset.univ.filter fun k : Fin s => A j k ≠ 0).card - 2) else 0
  | _, _ => 0

private theorem card_filter_vertexFiber_singleton {m s : ℕ}
    {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2}
    {f : MultipedeFiber m s} {v₀ : MultipedeVertex m s A b}
    (hf : ∀ v : MultipedeVertex m s A b, vertexFiber v = f ↔ v = v₀)
    (P : MultipedeVertex m s A b → Prop) [DecidablePred P] :
    (Finset.univ.filter fun v => vertexFiber v = f ∧ P v).card = if P v₀ then 1 else 0 := by
  have hset : (Finset.univ.filter fun v => vertexFiber v = f ∧ P v) =
      if P v₀ then {v₀} else ∅ := by
    ext v
    by_cases h : P v₀
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf, ite_eq_left h,
        Finset.mem_singleton]
      exact ⟨fun hv => hv.1, fun hv => ⟨hv, hv ▸ h⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf, ite_eq_right h,
        Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact h
  rw [hset]
  split_ifs <;> simp

private theorem card_filter_vertexFiber_and {m s : ℕ}
    {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2}
    (f : MultipedeFiber m s) (P : MultipedeVertex m s A b → Prop) [DecidablePred P] :
    (Finset.univ.filter fun v => vertexFiber v = f ∧ P v).card =
      match f with
      | .foot i => (if P (.foot i 0) then 1 else 0) + (if P (.foot i 1) then 1 else 0)
      | .parity j =>
        letI : Fintype {α : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α u = b j} :=
          Subtype.fintype _
        ((Finset.univ : Finset {α : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α u = b j}).filter
          fun α => P (.parity j α.val α.property)).card
      | .segHub i => if P (.segHub i) then 1 else 0
      | .clsHub j => if P (.clsHub j) then 1 else 0
      | .tailMid => if P .tailMid then 1 else 0
      | .tailLeaf => if P .tailLeaf then 1 else 0 := by
  cases f with
  | foot i =>
    have hset : (Finset.univ.filter fun v : MultipedeVertex m s A b =>
        vertexFiber v = .foot i ∧ P v) = ({.foot i 0, .foot i 1} : Finset _).filter P := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      cases v with
      | foot i' x =>
        rcases ZMod.eq_zero_or_one x with rfl | rfl <;>
          simp [vertexFiber, and_comm, eq_comm]
      | parity _ _ _ | segHub _ | clsHub _ | tailMid | tailLeaf => simp [vertexFiber]
    rw [hset, Finset.card_filter, Finset.sum_pair (fun h => zero_ne_one (by injection h))]
  | parity j =>
    let _ : Fintype {α : {k : Fin s // A j k ≠ 0} → ZMod 2 // ∑ u, α u = b j} := Subtype.fintype _
    symm
    refine Finset.card_bij (fun α _ => .parity j α.val α.property)
      (fun α hα => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.1 hα).2⟩)
      (fun _ _ _ _ h => Subtype.ext (by injection h))
      (fun v hv => by
        obtain ⟨_, hf, hP⟩ := Finset.mem_filter.1 hv
        cases v with
        | parity j' α hα =>
          have hj : j' = j := by simpa [vertexFiber] using hf
          subst hj
          exact ⟨⟨α, hα⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩, rfl⟩
        | foot _ _ | segHub _ | clsHub _ | tailMid | tailLeaf => simp [vertexFiber] at hf)
  | segHub i =>
    exact card_filter_vertexFiber_singleton (fun v => by cases v <;> simp [vertexFiber]) P
  | clsHub j =>
    exact card_filter_vertexFiber_singleton (fun v => by cases v <;> simp [vertexFiber]) P
  | tailMid =>
    exact card_filter_vertexFiber_singleton (fun v => by cases v <;> simp [vertexFiber]) P
  | tailLeaf =>
    exact card_filter_vertexFiber_singleton (fun v => by cases v <;> simp [vertexFiber]) P

/-- Every fiber `f` has exact cardinality `fiberCard A f` in `MultipedeVertex m s A b`. -/
theorem card_filter_vertexFiber {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (f : MultipedeFiber m s) :
    (Finset.univ.filter fun v : MultipedeVertex m s A b => vertexFiber v = f).card =
      fiberCard A f := by
  have h := card_filter_vertexFiber_and (A := A) (b := b) f (fun _ => True)
  simp only [and_true, ↓reduceIte, Finset.filter_true] at h
  rw [h]
  cases f with
  | parity j =>
    dsimp only
    obtain ⟨u₀⟩ := nonempty_row_support hrow j
    rw [Finset.card_univ, card_parity_subtype_eq u₀ (b j), Fintype.card_subtype]
    rfl
  | foot _ | segHub _ | clsHub _ | tailMid | tailLeaf => rfl

/-- Every vertex in fiber `f` has exactly `fiberNeighborCount A f f'` neighbors in fiber `f'`. -/
theorem card_neighborFinset_filter_vertexFiber {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (u : MultipedeVertex m s A b) (f' : MultipedeFiber m s) :
    (((multipedeGraph A b).neighborFinset u).filter (vertexFiber · = f')).card =
      fiberNeighborCount A (vertexFiber u) f' := by
  have hset : ((multipedeGraph A b).neighborFinset u).filter (vertexFiber · = f') =
      Finset.univ.filter fun v => vertexFiber v = f' ∧ (multipedeGraph A b).Adj u v := by
    ext v
    simp [mem_neighborFinset, and_comm]
  rw [hset, card_filter_vertexFiber_and]
  cases f' <;> cases u
  all_goals try solve | simp [vertexFiber, fiberNeighborCount]
  · rename_i i' i x
    simp only [vertexFiber, fiberNeighborCount, multipedeGraph_adj_foot_foot]
    by_cases hi : i = i'
    · subst hi
      simp only [true_and, ↓reduceIte]
      rcases ZMod.eq_zero_or_one x with rfl | rfl <;> decide
    · simp [hi]
  · rename_i i' j α hα
    simp only [vertexFiber, fiberNeighborCount, multipedeGraph_adj_parity_foot]
    by_cases hi : A j i' ≠ 0
    · rw [ite_eq_left hi]
      have hbit (x : ZMod 2) : (∃ hi' : A j i' ≠ 0, α ⟨i', hi'⟩ = x) ↔ α ⟨i', hi⟩ = x :=
        ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
      simp only [hbit]
      rcases ZMod.eq_zero_or_one (α ⟨i', hi⟩) with hval | hval <;> simp [hval]
    · simp [hi]
  · rename_i i' i
    by_cases hi : i = i' <;> simp [vertexFiber, fiberNeighborCount, hi]
  · rename_i j i x
    simp only [vertexFiber, fiberNeighborCount, multipedeGraph_adj_foot_parity]
    by_cases hi : A j i ≠ 0
    · rw [ite_eq_left hi]
      have hpred : ∀ α : {k : Fin s // A j k ≠ 0} → ZMod 2,
          (∃ hi' : A j i ≠ 0, α ⟨i, hi'⟩ = x) ↔ α ⟨i, hi⟩ = x :=
        fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
      simp_rw [hpred]
      exact card_parityAssign_fixed A hrow b j i hi x
    · simp [hi]
  · rename_i j' j
    simp only [vertexFiber, fiberNeighborCount, multipedeGraph_adj_clsHub_parity]
    by_cases hj : j = j'
    · subst hj
      obtain ⟨u₀⟩ := nonempty_row_support hrow j
      simp only [↓reduceIte, Finset.filter_true, Finset.card_univ]
      rw [card_parity_subtype_eq u₀ (b j), Fintype.card_subtype]
    · simp [hj]

/-- Detailed balance of the fiber-quotient graph:
`|f₁| * deg(f₁ → f₂) = |f₂| * deg(f₂ → f₁)`. -/
theorem fiberCard_mul_fiberNeighborCount_comm {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (f₁ f₂ : MultipedeFiber m s) :
    fiberCard A f₁ * fiberNeighborCount A f₁ f₂ = fiberCard A f₂ * fiberNeighborCount A f₂ f₁ := by
  have hfp (i : Fin s) (j : Fin m) :
      2 * (if A j i ≠ 0 then 2 ^ ((Finset.univ.filter fun k : Fin s => A j k ≠ 0).card - 2)
        else 0) =
      2 ^ ((Finset.univ.filter fun k : Fin s => A j k ≠ 0).card - 1) *
        (if A j i ≠ 0 then 1 else 0) := by
    by_cases hi : A j i ≠ 0
    · have hge := hrow j
      have hd : (Finset.univ.filter fun k : Fin s => A j k ≠ 0).card - 1 =
          ((Finset.univ.filter fun k : Fin s => A j k ≠ 0).card - 2) + 1 := by omega
      rw [ite_eq_left hi, ite_eq_left hi, mul_one, hd, pow_succ']
    · simp [hi]
  cases f₁ <;> cases f₂ <;> simp only [fiberCard, fiberNeighborCount]
  all_goals try rfl
  all_goals try solve | simp [eq_comm]
  all_goals try solve | simp [or_comm]
  · exact hfp _ _
  · exact (hfp _ _).symm
  · rename_i j₁ j₂
    by_cases hj : j₁ = j₂ <;> simp [hj, eq_comm]
  · rename_i j₁ j₂
    by_cases hj : j₁ = j₂ <;> simp [hj, eq_comm]

/-! ### Quotient-level `1`-WL spine identification and isomorphism fiber-preservation -/

private def fiberNeighborMultiset {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (f : MultipedeFiber m s) : Multiset (MultipedeFiber m s) :=
  (Finset.univ : Finset (MultipedeFiber m s)).val.bind fun f' =>
    Multiset.replicate (fiberNeighborCount A f f') f'

private def fiberColor {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) :
    (r : ℕ) → MultipedeFiber m s → RefinementColor Unit r
  | 0, _ => ()
  | r + 1, f => (fiberColor A r f, (fiberNeighborMultiset A f).map (fiberColor A r))

private theorem neighborFinset_map_vertexFiber {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (u : MultipedeVertex m s A b) :
    ((multipedeGraph A b).neighborFinset u).val.map vertexFiber =
      fiberNeighborMultiset A (vertexFiber u) := by
  ext f'
  rw [Multiset.count_map, fiberNeighborMultiset, Multiset.count_bind]
  have hL : (Multiset.filter (fun v => f' = vertexFiber v)
      ((multipedeGraph A b).neighborFinset u).val).card =
      (((multipedeGraph A b).neighborFinset u).filter (vertexFiber · = f')).card := by
    rw [Finset.card_def, Finset.filter_val]
    congr 2
    ext v
    exact eq_comm
  rw [hL, card_neighborFinset_filter_vertexFiber A hrow b u f']
  change _ = ∑ f'' : MultipedeFiber m s,
    Multiset.count f' (Multiset.replicate (fiberNeighborCount A (vertexFiber u) f'') f'')
  simp [Multiset.count_replicate]

private theorem refinementColoring_eq_fiberColor {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (r : ℕ) (u : MultipedeVertex m s A b) :
    (multipedeGraph A b).refinementColoring (fun _ => ()) r u =
      fiberColor A r (vertexFiber u) := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    rw [refinementColoring_succ, refineColoring_apply, ih u]
    change _ = (fiberColor A r (vertexFiber u),
      (fiberNeighborMultiset A (vertexFiber u)).map (fiberColor A r))
    congr 1
    rw [show (multipedeGraph A b).refinementColoring (fun _ => ()) r =
        fiberColor A r ∘ vertexFiber from funext ih,
      ← Multiset.map_map, neighborFinset_map_vertexFiber A hrow b u]

private theorem exists_vertex_of_fiber {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (f : MultipedeFiber m s) :
    ∃ v : MultipedeVertex m s A b, vertexFiber v = f := by
  cases f with
  | foot i => exact ⟨.foot i 0, rfl⟩
  | parity j =>
    obtain ⟨u₀⟩ := nonempty_row_support hrow j
    exact ⟨.parity j (fun u => if u = u₀ then b j else 0) (by simp), rfl⟩
  | segHub i => exact ⟨.segHub i, rfl⟩
  | clsHub j => exact ⟨.clsHub j, rfl⟩
  | tailMid => exact ⟨.tailMid, rfl⟩
  | tailLeaf => exact ⟨.tailLeaf, rfl⟩

section QuotientWL1

variable {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2}

private abbrev stFiberColor (A : Matrix (Fin m) (Fin s) (ZMod 2)) (b : Fin m → ZMod 2) :=
  fiberColor A (Fintype.card (MultipedeVertex m s A b))

@[local simp] private theorem pos_ite_one_zero {p : Prop} [Decidable p] :
    0 < (if p then 1 else 0) ↔ p := by
  split_ifs with h <;> simp [h]

@[local simp] private theorem pos_ite_two_zero {p : Prop} [Decidable p] :
    0 < (if p then 2 else 0) ↔ p := by
  split_ifs with h <;> simp [h]

private theorem fiberNeighborMultiset_map_eq_of_eq
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {f₁ f₂ : MultipedeFiber m s} (h : stFiberColor A b f₁ = stFiberColor A b f₂) :
    (fiberNeighborMultiset A f₁).map (stFiberColor A b) =
      (fiberNeighborMultiset A f₂).map (stFiberColor A b) := by
  obtain ⟨u₁, hu₁⟩ := exists_vertex_of_fiber hrow b f₁
  obtain ⟨u₂, hu₂⟩ := exists_vertex_of_fiber hrow b f₂
  have hst : (multipedeGraph A b).stableColoring (fun _ => ()) = stFiberColor A b ∘ vertexFiber :=
    funext fun u => by
      rw [stableColoring_eq, refinementColoring_eq_fiberColor A hrow b]
      rfl
  have hcol : (multipedeGraph A b).stableColoring (fun _ => ()) u₁ =
      (multipedeGraph A b).stableColoring (fun _ => ()) u₂ := by
    simp only [hst, Function.comp_apply, hu₁, hu₂, h]
  have heq := isEquitable_iff.1 (multipedeGraph A b).isEquitable_stableColoring hcol
  simpa only [hst, ← Multiset.map_map, neighborFinset_map_vertexFiber A hrow b, hu₁, hu₂] using heq

private theorem fiber_deg_eq_of_eq
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {f₁ f₂ : MultipedeFiber m s} (h : stFiberColor A b f₁ = stFiberColor A b f₂) :
    ∑ g : MultipedeFiber m s, fiberNeighborCount A f₁ g =
      ∑ g : MultipedeFiber m s, fiberNeighborCount A f₂ g := by
  have hcard := congrArg Multiset.card (fiberNeighborMultiset_map_eq_of_eq hrow h)
  simpa [fiberNeighborMultiset, Multiset.card_bind, Multiset.card_replicate] using hcard

private theorem fiber_exists_adj_of_eq
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {f₁ f₂ a : MultipedeFiber m s} (h : stFiberColor A b f₁ = stFiberColor A b f₂)
    (hadj : 0 < fiberNeighborCount A f₁ a) :
    ∃ g, stFiberColor A b g = stFiberColor A b a ∧ 0 < fiberNeighborCount A f₂ g := by
  have hmem : stFiberColor A b a ∈ (fiberNeighborMultiset A f₂).map (stFiberColor A b) := by
    rw [← fiberNeighborMultiset_map_eq_of_eq hrow h]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_bind.2
      ⟨a, Finset.mem_univ a, Multiset.mem_replicate.2 ⟨hadj.ne', rfl⟩⟩)
  obtain ⟨g, hg, hcol⟩ := Multiset.mem_map.1 hmem
  obtain ⟨g', _, hrep⟩ := Multiset.mem_bind.1 hg
  obtain ⟨hpos, rfl⟩ := Multiset.mem_replicate.1 hrep
  exact ⟨g, hcol, Nat.pos_of_ne_zero hpos⟩

private theorem fiber_adj_of_unique
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {f f₀ a : MultipedeFiber m s} (h : stFiberColor A b f = stFiberColor A b f₀)
    (h0 : 0 < fiberNeighborCount A f₀ a)
    (huniq : ∀ g, stFiberColor A b g = stFiberColor A b a → g = a) :
    0 < fiberNeighborCount A f a := by
  obtain ⟨g, hg, hfg⟩ := fiber_exists_adj_of_eq hrow h.symm h0
  rwa [huniq g hg] at hfg

private theorem fiber_deg_ge_two (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {f : MultipedeFiber m s} (hf : f ≠ .tailLeaf) :
    2 ≤ ∑ g : MultipedeFiber m s, fiberNeighborCount A f g := by
  have hpair (a c : MultipedeFiber m s) (hac : a ≠ c)
      (h2 : 2 ≤ fiberNeighborCount A f a + fiberNeighborCount A f c) :
      2 ≤ ∑ g : MultipedeFiber m s, fiberNeighborCount A f g := by
    have hsum := Finset.sum_le_sum_of_subset (f := fiberNeighborCount A f)
      (Finset.subset_univ ({a, c} : Finset (MultipedeFiber m s)))
    rw [Finset.sum_pair hac] at hsum
    exact h2.trans hsum
  cases f with
  | tailLeaf => exact absurd rfl hf
  | tailMid =>
    exact hpair .tailLeaf (.segHub ⟨0, hs⟩) (by simp) (by simp [fiberNeighborCount])
  | segHub i =>
    exact (show 2 ≤ fiberNeighborCount A (.segHub i) (.foot i) by simp [fiberNeighborCount]).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (MultipedeFiber.foot i)))
  | foot i => exact hpair (.segHub i) (.foot i) (by simp) (by simp [fiberNeighborCount])
  | clsHub j =>
    have h1 : 1 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card - 1 := by
      have := hrow j
      omega
    have h2 : 2 ≤ fiberNeighborCount A (.clsHub j) (.parity j) := by
      simp only [fiberNeighborCount, ↓reduceIte]
      exact (Nat.pow_le_pow_right (by decide) h1 : 2 ^ 1 ≤ _)
    exact h2.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (MultipedeFiber.parity j)))
  | parity j =>
    obtain ⟨u₀⟩ := nonempty_row_support hrow j
    exact hpair (.clsHub j) (.foot u₀.val) (by simp) (by simp [fiberNeighborCount, u₀.property])

private theorem fiber_triangle_segHub {i : Fin s} {f g : MultipedeFiber m s}
    (h1 : 0 < fiberNeighborCount A f (.segHub i))
    (h2 : 0 < fiberNeighborCount A g (.segHub i))
    (h3 : 0 < fiberNeighborCount A f g) : f = .foot i := by
  cases f <;> cases g <;> simp [fiberNeighborCount] at h1 h2 h3
  all_goals first
    | omega
    | (subst_vars
       rfl)

private theorem fin_succ_of_adj_chain {n k : ℕ} (hk : k + 1 < n) {idx : Fin n}
    (hadj : k + 1 = idx.val ∨ idx.val + 1 = k)
    (hne : ∀ t : Fin n, t.val < k + 1 → idx ≠ t) : idx = ⟨k + 1, hk⟩ := by
  rcases hadj with h1 | h2
  · exact Fin.ext h1.symm
  · exact absurd rfl (hne idx (by omega))

private theorem fiberColor_tail_unique (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card) :
    (∀ f, stFiberColor A b f = stFiberColor A b .tailLeaf → f = .tailLeaf) ∧
    (∀ f, stFiberColor A b f = stFiberColor A b .tailMid → f = .tailMid) := by
  have hL (f : MultipedeFiber m s) (hf : stFiberColor A b f = stFiberColor A b .tailLeaf) :
      f = .tailLeaf := by
    by_contra hne
    have hdeg := fiber_deg_eq_of_eq hrow hf
    have h1 : ∑ g : MultipedeFiber m s, fiberNeighborCount A .tailLeaf g = 1 := by
      rw [Finset.sum_eq_single .tailMid
        (fun g _ hg => by cases g <;> simp [fiberNeighborCount] at hg ⊢)
        (fun h => absurd (Finset.mem_univ _) h)]
      rfl
    have h2 := fiber_deg_ge_two (A := A) hs hrow hne
    omega
  refine ⟨hL, fun f hf => ?_⟩
  have hpos := fiber_adj_of_unique hrow hf (a := .tailLeaf) (by simp [fiberNeighborCount]) hL
  cases f <;> simp [fiberNeighborCount] at hpos
  rfl

private theorem fiberColor_seg_unique (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card) :
    ∀ k (hk : k < s),
      (∀ f, stFiberColor A b f = stFiberColor A b (.segHub ⟨k, hk⟩) → f = .segHub ⟨k, hk⟩) ∧
      (∀ f, stFiberColor A b f = stFiberColor A b (.foot ⟨k, hk⟩) → f = .foot ⟨k, hk⟩) := by
  obtain ⟨hL, hM⟩ := fiberColor_tail_unique (A := A) (b := b) hs hrow
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hhub (f : MultipedeFiber m s)
        (hf : stFiberColor A b f = stFiberColor A b (.segHub ⟨k, hk⟩)) : f = .segHub ⟨k, hk⟩ := by
      cases k with
      | zero =>
        have hpos := fiber_adj_of_unique hrow hf (a := .tailMid) (by simp [fiberNeighborCount]) hM
        cases f <;>
          simp only [fiberNeighborCount, pos_ite_one_zero, lt_self_iff_false, Nat.zero_lt_one]
            at hpos
        · exact congrArg MultipedeFiber.segHub (Fin.ext hpos)
        · exact absurd (hL _ hf.symm) (by simp)
      | succ k' =>
        have hk' : k' < s := Nat.lt_of_succ_lt hk
        obtain ⟨ihH, ihF⟩ := ih k' (Nat.lt_succ_self k') hk'
        have hpos := fiber_adj_of_unique hrow hf (a := .segHub ⟨k', hk'⟩)
          (by simp [fiberNeighborCount]) ihH
        cases f <;>
          simp only [fiberNeighborCount, pos_ite_one_zero, lt_self_iff_false] at hpos
        · subst hpos
          exact absurd (ihF _ hf.symm) (by simp)
        · refine congrArg MultipedeFiber.segHub (fin_succ_of_adj_chain hk hpos.symm
            fun t ht heq => ?_)
          rcases heq with rfl
          have h' := (ih _ ht _).1 _ hf.symm
          have hval := congrArg Fin.val (by injection h' : (⟨k' + 1, hk⟩ : Fin s) = _)
          dsimp only at hval
          omega
        · omega
        · exact absurd (hM _ hf.symm) (by simp)
    refine ⟨hhub, fun f hf => ?_⟩
    have hto (z : MultipedeFiber m s) (hz : stFiberColor A b z = stFiberColor A b (.foot ⟨k, hk⟩)) :
        0 < fiberNeighborCount A z (.segHub ⟨k, hk⟩) :=
      fiber_adj_of_unique hrow hz (a := .segHub ⟨k, hk⟩) (by simp [fiberNeighborCount]) hhub
    obtain ⟨g, hg, hfg⟩ := fiber_exists_adj_of_eq hrow hf.symm (a := .foot ⟨k, hk⟩)
      (by simp [fiberNeighborCount])
    exact fiber_triangle_segHub (hto f hf) (hto g hg) hfg

private theorem fiberColor_cls_unique (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card) :
    ∀ k (hk : k < m),
      (∀ f, stFiberColor A b f = stFiberColor A b (.clsHub ⟨k, hk⟩) → f = .clsHub ⟨k, hk⟩) ∧
      (∀ f, stFiberColor A b f = stFiberColor A b (.parity ⟨k, hk⟩) → f = .parity ⟨k, hk⟩) := by
  obtain ⟨_, hM⟩ := fiberColor_tail_unique (A := A) (b := b) hs hrow
  have hseg := fiberColor_seg_unique (A := A) (b := b) hs hrow
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hhub (f : MultipedeFiber m s)
        (hf : stFiberColor A b f = stFiberColor A b (.clsHub ⟨k, hk⟩)) : f = .clsHub ⟨k, hk⟩ := by
      cases k with
      | zero =>
        obtain ⟨hlastH, hlastF⟩ := hseg (s - 1) (by omega)
        have hpos := fiber_adj_of_unique hrow hf (a := .segHub ⟨s - 1, by omega⟩)
          (by simp [fiberNeighborCount, Nat.sub_add_cancel hs]) hlastH
        cases f <;>
          simp only [fiberNeighborCount, pos_ite_one_zero, lt_self_iff_false] at hpos
        · subst hpos
          exact absurd (hlastF _ hf.symm) (by simp)
        · exact absurd ((hseg _ _).1 _ hf.symm) (by simp)
        · exact congrArg MultipedeFiber.clsHub (Fin.ext hpos.2)
        · exact absurd (hM _ hf.symm) (by simp)
      | succ k' =>
        have hk' : k' < m := Nat.lt_of_succ_lt hk
        obtain ⟨ihH, ihP⟩ := ih k' (Nat.lt_succ_self k') hk'
        have hpos := fiber_adj_of_unique hrow hf (a := .clsHub ⟨k', hk'⟩)
          (by simp [fiberNeighborCount]) ihH
        cases f <;>
          simp only [fiberNeighborCount, pos_ite_one_zero, lt_self_iff_false] at hpos
        · subst hpos
          exact absurd (ihP _ hf.symm) (by simp)
        · exact absurd ((hseg _ _).1 _ hf.symm) (by simp)
        · refine congrArg MultipedeFiber.clsHub (fin_succ_of_adj_chain hk hpos.symm
            fun t ht heq => ?_)
          rcases heq with rfl
          have h' := (ih _ ht _).1 _ hf.symm
          have hval := congrArg Fin.val (by injection h' : (⟨k' + 1, hk⟩ : Fin m) = _)
          dsimp only at hval
          omega
    refine ⟨hhub, fun f hf => ?_⟩
    obtain ⟨u₀⟩ := nonempty_row_support hrow ⟨k, hk⟩
    have h1 := fiber_adj_of_unique hrow hf (a := .clsHub ⟨k, hk⟩)
      (by simp [fiberNeighborCount]) hhub
    have h2 := fiber_adj_of_unique hrow hf (a := .foot u₀.val)
      (by simp [fiberNeighborCount, u₀.property]) (hseg u₀.val.val u₀.val.isLt).2
    cases f <;>
      simp only [fiberNeighborCount, pos_ite_one_zero, pos_ite_two_zero, lt_self_iff_false] at h1 h2
    · subst h1
      rfl
    · exact absurd ((hseg _ _).1 _ hf.symm) (by simp)

private theorem fiberColor_injective (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card) :
    Function.Injective (stFiberColor A b) := by
  obtain ⟨hL, hM⟩ := fiberColor_tail_unique (A := A) (b := b) hs hrow
  have hseg := fiberColor_seg_unique (A := A) (b := b) hs hrow
  have hcls := fiberColor_cls_unique (A := A) (b := b) hs hrow
  intro f₁ f₂ h
  cases f₂ with
  | tailLeaf => exact hL f₁ h
  | tailMid => exact hM f₁ h
  | segHub i => exact (hseg i.val i.isLt).1 f₁ h
  | foot i => exact (hseg i.val i.isLt).2 f₁ h
  | clsHub j => exact (hcls j.val j.isLt).1 f₁ h
  | parity j => exact (hcls j.val j.isLt).2 f₁ h

end QuotientWL1

/-- Exact `1`-WL stable-coloring classification of `multipedeGraph A b`: two vertices have the
same stable `1`-WL color iff they lie in the same `vertexFiber`. -/
theorem multipedeGraph_stableColoring_eq_iff {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    (b : Fin m → ZMod 2) (u w : MultipedeVertex m s A b) :
    (multipedeGraph A b).stableColoring (fun _ => ()) u =
      (multipedeGraph A b).stableColoring (fun _ => ()) w ↔
      vertexFiber u = vertexFiber w := by
  rw [stableColoring_eq, refinementColoring_eq_fiberColor A hrow b,
    refinementColoring_eq_fiberColor A hrow b]
  exact (fiberColor_injective (A := A) (b := b) hs hrow).eq_iff

/-- Every graph isomorphism `multipedeGraph A b₁ ≃g multipedeGraph A b₂` preserves `vertexFiber`
pointwise (fixing the entire spine and preserving every foot pair and clause parity class). -/
theorem vertexFiber_iso_eq {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) (hs : 0 < s)
    (hrow : ∀ j : Fin m, 2 ≤ (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card)
    {b₁ b₂ : Fin m → ZMod 2} (φ : multipedeGraph A b₁ ≃g multipedeGraph A b₂)
    (u : MultipedeVertex m s A b₁) :
    vertexFiber (φ u) = vertexFiber u := by
  obtain ⟨u', hu'⟩ := exists_vertex_of_fiber hrow b₂ (vertexFiber u)
  have hcol : (multipedeGraph A b₂).stableColoring (fun _ => ()) (φ u) =
      (multipedeGraph A b₂).stableColoring (fun _ => ()) u' := by
    rw [stableColoring_eq, φ.refinementColoring_apply (fun _ => rfl),
      refinementColoring_eq_fiberColor A hrow b₁,
      refinementColoring_eq_fiberColor A hrow b₂, hu']
  exact ((multipedeGraph_stableColoring_eq_iff A hs hrow b₂ (φ u) u').1 hcol).trans hu'

end Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset.Internal
