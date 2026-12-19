/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Restriction
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Computability.DecisionTree.Leaves

/-!
# Leaf compatibility and restriction-composition union bounds

Internal leaf-partition machinery for multi-stage Håstad–Tal `AC⁰` collapse built on
`PartialAssignment.Compatible` and `PartialAssignment.comp` from
`CslibFrontier.Computability.Circuit.Boolean.Restriction`: leaf-binding evaluation
(`eval_bind_compatible_leaf`), leaf free-coordinate margins
(`mul_sub_le_free_of_leaf_extends`), and the unified leaf union-bound lemma
`card_filter_bad_of_tree_leaves` shared by inductive multi-switching stages and top-gate
leaf stitching.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded.MultiSwitchingHastadTal.Internal

open Cslib.BitString Cslib.DecisionTree Finset
open scoped BigOperators

variable {n : ℕ}

private theorem free_unassign (τ : PartialAssignment (Fin n)) (U : Finset (Fin n)) :
    (τ.unassign U).free = τ.free ∪ U := by
  ext i
  by_cases hi : i ∈ U <;> simp [hi]

/-- Bind a per-leaf continuation tree `f` onto `T` for an extension `ρ'` of `ρ`: every input `x`
reaches a compatible leaf `σ` whose composition `σ.comp ρ'` preserves `ρ'.fill x`, and
`(T.bind f).eval (ρ'.fill x)` equals `(f σ).eval (ρ'.fill x)`. -/
theorem eval_bind_compatible_leaf {β : Type*}
    {T : DecisionTree (Fin n) (PartialAssignment (Fin n))} {ρ ρ' : PartialAssignment (Fin n)}
    (hρ' : ρ'.Extends ρ) (hTfill : ∀ x, (T.eval (ρ.fill x)).fill x = ρ.fill x)
    (f : PartialAssignment (Fin n) → DecisionTree (Fin n) β) (x : BitString n) :
    let σ := T.eval (ρ.fill (ρ'.fill x))
    σ ∈ (univ : Finset (BitString n)).image (fun z => T.eval (ρ.fill z)) ∧
      σ.Compatible ρ' ∧ (σ.comp ρ').fill x = ρ'.fill x ∧
      (T.bind f).eval (ρ'.fill x) = (f σ).eval (ρ'.fill x) := by
  intro σ
  have hσeq : T.eval (ρ'.fill x) = σ :=
    congrArg T.eval (PartialAssignment.fill_fill_of_extends hρ' x).symm
  have hfill : σ.fill (ρ'.fill x) = ρ'.fill x := by
    simpa only [PartialAssignment.fill_fill_of_extends hρ' x, hσeq] using hTfill (ρ'.fill x)
  exact ⟨mem_image.2 ⟨ρ'.fill x, mem_univ _, rfl⟩, fun i b₁ b₂ h₁ h₂ => by
    have := congrFun hfill i
    simp_all, by rw [PartialAssignment.fill_comp, hfill], by rw [eval_bind, hσeq]⟩

private theorem unassign_comp_inter {σ ρ ρ' : PartialAssignment (Fin n)}
    (hρ' : ρ'.Extends ρ) (hc : σ.Compatible ρ') :
    (σ.comp ρ').unassign (ρ'.free ∩ (ρ.free \ σ.free)) = ρ' := by
  funext i
  by_cases hi : i ∈ ρ'.free ∩ (ρ.free \ σ.free)
  · rw [PartialAssignment.unassign_of_mem hi, PartialAssignment.mem_free.1 (mem_inter.1 hi).1]
  · rw [PartialAssignment.unassign_of_notMem hi]
    cases hσi : σ i with
    | none => simp [PartialAssignment.comp, hσi]
    | some b =>
      cases hρ'i : ρ' i with
      | some c => simp [PartialAssignment.comp, hσi, hc i b c hσi hρ'i]
      | none =>
        exact absurd (mem_inter.2 ⟨PartialAssignment.mem_free.2 hρ'i,
          mem_sdiff.2 ⟨hρ'.free_subset (PartialAssignment.mem_free.2 hρ'i), by simp [hσi]⟩⟩) hi

private theorem sum_card_extensions_sdiff_le {ρ σ : PartialAssignment (Fin n)} (hσ : σ.Extends ρ)
    (ℓ' : ℕ) :
    ∑ U ∈ (ρ.free \ σ.free).powerset.filter fun U => #U ≤ ℓ', #(σ.extensions (ℓ' - #U)) ≤
      #(ρ.extensions ℓ') := by
  set F := ρ.free \ σ.free
  rw [← card_sigma]
  have hdisjF {τ : PartialAssignment (Fin n)} (hτ : τ.Extends σ) : Disjoint τ.free F :=
    disjoint_left.2 fun _ h₁ h₂ => (mem_sdiff.1 h₂).2 (hτ.free_subset h₁)
  have hrec {U : Finset (Fin n)} {τ : PartialAssignment (Fin n)}
      (hUF : U ⊆ F) (hτ : τ.Extends σ) :
      (τ.unassign U).free ∩ F = U ∧ σ.comp (τ.unassign U) = τ := by
    refine ⟨by rw [free_unassign, union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.1 (hdisjF hτ), empty_union, inter_eq_left.2 hUF],
      funext fun i => ?_⟩
    cases hσi : σ i with
    | none =>
      have hiU : i ∉ U := fun hi => (mem_sdiff.1 (hUF hi)).2 (PartialAssignment.mem_free.2 hσi)
      simp [PartialAssignment.comp, hσi, hiU]
    | some b => simp [PartialAssignment.comp, hσi, hτ i b hσi]
  refine card_le_card_of_injOn (fun ⟨U, τ⟩ => τ.unassign U)
    (fun ⟨U, τ⟩ hp => ?_) (fun ⟨U₁, τ₁⟩ h₁ ⟨U₂, τ₂⟩ h₂ heq => ?_)
  · simp only [mem_coe, mem_sigma, mem_filter, mem_powerset, PartialAssignment.mem_extensions] at hp
    obtain ⟨⟨hUF, hUle⟩, ⟨hτext, hτfree⟩⟩ := hp
    refine PartialAssignment.mem_extensions.2 ⟨fun i b hi => ?_, by
      rw [free_unassign, card_union_of_disjoint ((hdisjF hτext).mono_right hUF), hτfree]
      omega⟩
    simpa [show i ∉ U from fun hmem => by
      simp [PartialAssignment.mem_free.1 (mem_sdiff.1 (hUF hmem)).1] at hi] using
        (hτext.trans hσ) i b hi
  · simp only [mem_coe, mem_sigma, mem_filter, mem_powerset,
      PartialAssignment.mem_extensions] at h₁ h₂
    dsimp only at heq
    obtain ⟨⟨hUF₁, -⟩, ⟨hτ₁, -⟩⟩ := h₁
    obtain ⟨⟨hUF₂, -⟩, ⟨hτ₂, -⟩⟩ := h₂
    have hr₁ := hrec hUF₁ hτ₁
    have hr₂ := hrec hUF₂ hτ₂
    exact Sigma.ext (by rw [← hr₁.1, ← hr₂.1, heq]) (heq_of_eq (by rw [← hr₁.2, ← hr₂.2, heq]))

private theorem card_filter_compatible_comp_le {ρ σ : PartialAssignment (Fin n)}
    (hσ : σ.Extends ρ) {ℓ' C_den C_num : ℕ} {Bad : PartialAssignment (Fin n) → Prop}
    [DecidablePred Bad]
    (hbound : ∀ U ⊆ ρ.free \ σ.free, #U ≤ ℓ' →
      C_den * #{τ ∈ σ.extensions (ℓ' - #U) | Bad τ} ≤ C_num * #(σ.extensions (ℓ' - #U))) :
    C_den * #{ρ' ∈ ρ.extensions ℓ' | σ.Compatible ρ' ∧ Bad (σ.comp ρ')} ≤
      C_num * #(ρ.extensions ℓ') := by
  set F := ρ.free \ σ.free
  set S := {ρ' ∈ ρ.extensions ℓ' | σ.Compatible ρ' ∧ Bad (σ.comp ρ')}
  set T := F.powerset.filter fun U => #U ≤ ℓ'
  have hmaps : ∀ ρ' ∈ S, ρ'.free ∩ F ∈ T := fun ρ' hρ' =>
    mem_filter.2 ⟨mem_powerset.2 inter_subset_right, (card_le_card inter_subset_left).trans_eq
      (PartialAssignment.mem_extensions.1 (mem_filter.1 hρ').1).2⟩
  have hfiber (U : Finset (Fin n)) (_ : U ∈ T) :
      #{ρ' ∈ S | ρ'.free ∩ F = U} ≤ #{τ ∈ σ.extensions (ℓ' - #U) | Bad τ} := by
    refine card_le_card_of_injOn (σ.comp) (fun ρ' hρ' => ?_) (fun ρ₁ h₁ ρ₂ h₂ heq => ?_)
    · simp only [S, mem_coe, mem_filter, PartialAssignment.mem_extensions] at hρ'
      obtain ⟨⟨⟨hext, hcard⟩, -, hbad⟩, hUeq⟩ := hρ'
      rw [← inter_sdiff_assoc, inter_eq_left.2 hext.free_subset] at hUeq
      have hsum := card_sdiff_add_card_inter ρ'.free σ.free
      rw [hUeq, inter_comm, ← PartialAssignment.free_comp, hcard] at hsum
      exact mem_filter.2
        ⟨PartialAssignment.mem_extensions.2 ⟨PartialAssignment.extends_comp_left σ ρ', by omega⟩,
          hbad⟩
    · simp only [S, mem_coe, mem_filter, PartialAssignment.mem_extensions] at h₁ h₂
      obtain ⟨⟨⟨hext₁, -⟩, hc₁, -⟩, hU₁⟩ := h₁
      obtain ⟨⟨⟨hext₂, -⟩, hc₂, -⟩, hU₂⟩ := h₂
      rw [← unassign_comp_inter hext₁ hc₁, ← unassign_comp_inter hext₂ hc₂, hU₁, hU₂, heq]
  calc C_den * #S
      ≤ ∑ U ∈ T, C_den * #{τ ∈ σ.extensions (ℓ' - #U) | Bad τ} :=
        ((congrArg (C_den * ·) (card_eq_sum_card_fiberwise hmaps)).trans (mul_sum ..)).trans_le
          (sum_le_sum fun U hU => Nat.mul_le_mul_left _ (hfiber U hU))
    _ ≤ ∑ U ∈ T, C_num * #(σ.extensions (ℓ' - #U)) :=
        sum_le_sum fun U hU => hbound U (mem_powerset.1 (mem_filter.1 hU).1) (mem_filter.1 hU).2
    _ ≤ C_num * #(ρ.extensions ℓ') :=
        (mul_sum _ _ _).symm.trans_le (Nat.mul_le_mul_left _ (sum_card_extensions_sdiff_le hσ ℓ'))

private theorem card_sdiff_free_le_depth {T : DecisionTree (Fin n) (PartialAssignment (Fin n))}
    {ρ : PartialAssignment (Fin n)}
    (hfill : ∀ x : BitString n, (T.eval (ρ.fill x)).fill x = ρ.fill x) (x : BitString n) :
    #(ρ.free \ (T.eval (ρ.fill x)).free) ≤ T.depth := by
  refine (card_le_card fun v hv => ?_).trans (T.card_queries_le_depth (ρ.fill x))
  by_contra hnq
  obtain ⟨hvρ, hvσ⟩ := mem_sdiff.1 hv
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun h => hvσ (PartialAssignment.mem_free.2 h)
  set y : BitString n := Function.update x v (!c)
  have heq : T.eval (ρ.fill y) = T.eval (ρ.fill x) :=
    DecisionTree.eval_eq_of_forall_mem_queries T fun i hi => by
      simp [PartialAssignment.fill, y,
        Function.update_of_ne (show i ≠ v from fun h => hnq (h ▸ hi))]
  have h1 := congrFun (hfill y) v
  rw [heq, PartialAssignment.fill_of_eq_some hc,
    PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.1 hvρ)] at h1
  cases c <;> simp [y] at h1

private theorem card_image_tree_eval_le {D : ℕ}
    (T : DecisionTree (Fin n) (PartialAssignment (Fin n))) (hTd : T.depth ≤ D)
    (ρ : PartialAssignment (Fin n)) :
    #((univ : Finset (BitString n)).image fun x => T.eval (ρ.fill x)) ≤ 2 ^ D :=
  (card_le_card fun _ hσ => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 hσ
    exact mem_image.2 ⟨ρ.fill x, mem_image.2 ⟨x, mem_univ x, rfl⟩, rfl⟩).trans
    ((card_image_eval_le_leafCount T (univ.image ρ.fill)).trans
      ((leafCount_le_two_pow_depth T).trans (Nat.pow_le_pow_right (by omega) hTd)))

private theorem eval_extends_of_fill_eq {T : DecisionTree (Fin n) (PartialAssignment (Fin n))}
    {ρ : PartialAssignment (Fin n)}
    (hTfill : ∀ x : BitString n, (T.eval (ρ.fill x)).fill x = ρ.fill x) (x : BitString n) :
    (T.eval (ρ.fill x)).Extends ρ := by
  intro i b hi
  have hρeq : ρ.fill (Function.update x i (!b)) = ρ.fill x :=
    PartialAssignment.fill_update_of_ne_none (by simp [hi]) x (!b)
  have h1 := congrFun (hTfill (Function.update x i (!b))) i
  rw [hρeq, PartialAssignment.fill_of_eq_some hi] at h1
  cases hσ : T.eval (ρ.fill x) i with
  | none =>
    rw [PartialAssignment.fill_of_eq_none hσ, Function.update_self] at h1
    cases b <;> simp at h1
  | some c =>
    rw [PartialAssignment.fill_of_eq_some hσ] at h1
    exact congrArg some h1

/-- Free-coordinate margin at `σ` relative to `ρ` when `#(ρ.free \ σ.free) ≤ d * m * ℓ` and
`(c + d) * m * ℓ ≤ #ρ.free`. -/
theorem mul_sub_le_free_of_leaf_extends {c d m ℓ u : ℕ}
    {ρ σ : PartialAssignment (Fin n)} (hFcard : #(ρ.free \ σ.free) ≤ d * m * ℓ)
    (hm : 1 ≤ m) (hc : 1 ≤ c) (hstep : (c + d) * m * ℓ ≤ #ρ.free) :
    (c * (m - 1) + 1) * (ℓ - u) ≤ #σ.free := by
  have := card_le_card_sdiff_add_card (s := ρ.free) (t := σ.free)
  have h1 : c * (m - 1) + c = c * m := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hm]
  have h2 := Nat.mul_le_mul (show c * (m - 1) + 1 ≤ c * m by omega) (Nat.sub_le ℓ u)
  have : c * m * ℓ + d * m * ℓ = (c + d) * m * ℓ := by simp only [add_mul]
  omega

/-- Unified leaf union bound: if `T` is a depth-`≤ D` leaf-restriction tree over `ρ` such that
`BadGlobal ρ'` holds only when some compatible leaf `σ` satisfies `BadLeaf σ (σ.comp ρ')`, and
each leaf has bad fraction at most `C_num / C_den` on `σ.extensions (ℓ - #U)`, then `BadGlobal`
has fraction at most `2 ^ D * C_num / C_den` on `ρ.extensions ℓ`. -/
theorem card_filter_bad_of_tree_leaves
    {T : DecisionTree (Fin n) (PartialAssignment (Fin n))} {D : ℕ} (hTd : T.depth ≤ D)
    {ρ : PartialAssignment (Fin n)} {ℓ C_den C_num : ℕ}
    (hTfill : ∀ x, (T.eval (ρ.fill x)).fill x = ρ.fill x)
    {BadGlobal : PartialAssignment (Fin n) → Prop} [DecidablePred BadGlobal]
    {BadLeaf : PartialAssignment (Fin n) → PartialAssignment (Fin n) → Prop}
    [∀ σ, DecidablePred (BadLeaf σ)]
    (hstitch : ∀ ρ' ∈ ρ.extensions ℓ,
      (∀ σ ∈ (univ : Finset (BitString n)).image (fun x => T.eval (ρ.fill x)),
        σ.Compatible ρ' → ¬ BadLeaf σ (σ.comp ρ')) → ¬ BadGlobal ρ')
    (hleaf : ∀ x, ∀ U ⊆ ρ.free \ (T.eval (ρ.fill x)).free, #U ≤ ℓ →
      #(ρ.free \ (T.eval (ρ.fill x)).free) ≤ D →
      C_den * #{τ ∈ (T.eval (ρ.fill x)).extensions (ℓ - #U) | BadLeaf (T.eval (ρ.fill x)) τ} ≤
        C_num * #((T.eval (ρ.fill x)).extensions (ℓ - #U))) :
    C_den * #{ρ' ∈ ρ.extensions ℓ | BadGlobal ρ'} ≤ 2 ^ D * C_num * #(ρ.extensions ℓ) := by
  set L := (univ : Finset (BitString n)).image fun x => T.eval (ρ.fill x)
  have hsub : {ρ' ∈ ρ.extensions ℓ | BadGlobal ρ'} ⊆
      L.biUnion fun σ => {ρ' ∈ ρ.extensions ℓ | σ.Compatible ρ' ∧ BadLeaf σ (σ.comp ρ')} :=
    fun ρ' hρ' => by
      obtain ⟨hρ'ext, hbad⟩ := mem_filter.1 hρ'
      by_contra hnone
      exact hstitch ρ' hρ'ext (fun σ hσ hc hbadσ =>
        hnone (mem_biUnion.2 ⟨σ, hσ, mem_filter.2 ⟨hρ'ext, hc, hbadσ⟩⟩)) hbad
  calc C_den * #{ρ' ∈ ρ.extensions ℓ | BadGlobal ρ'}
      ≤ ∑ σ ∈ L, C_den * #{ρ' ∈ ρ.extensions ℓ | σ.Compatible ρ' ∧ BadLeaf σ (σ.comp ρ')} :=
        (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)).trans_eq (mul_sum _ _ _)
    _ ≤ ∑ _σ ∈ L, (C_num * #(ρ.extensions ℓ)) := sum_le_sum fun σ hσL => by
        obtain ⟨x₀, -, rfl⟩ := mem_image.1 hσL
        exact card_filter_compatible_comp_le (Bad := BadLeaf (T.eval (ρ.fill x₀)))
          (eval_extends_of_fill_eq hTfill x₀)
          fun U hUF hUle => hleaf x₀ U hUF hUle ((card_sdiff_free_le_depth hTfill x₀).trans hTd)
    _ ≤ 2 ^ D * C_num * #(ρ.extensions ℓ) := by
        rw [sum_const, smul_eq_mul, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_image_tree_eval_le T hTd ρ))

end Cslib.Circuits.Boolean.Unbounded.MultiSwitchingHastadTal.Internal

end
