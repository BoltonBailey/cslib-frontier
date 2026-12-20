/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.GateSweep.Steiner
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Scores
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Foundations.Probability.EfronStein
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete uniform gate sweeps and unit-fanout forest grouping

This file constructs low-width layouts on `Compiler.Node c` and balanced two-colorings for
quadratic-form correlation using only finite uniform averages (`𝔼`) over `κ → Fin M`:

* **Supporting-line tangents** (`one_sub_pow_add_pow_le`, `one_sub_two_pow_le_tangent`,
  `two_pow_neg_ge_tangent`, `four_mul_one_sub_two_pow_le`). Elementary convexity of
  `α^k + (1 - α)^k` caps every threshold straddle probability `1 - (j/M)^k - (1 - j/M)^k` at the
  midpoint value `1 - 2^{1 - k}`, and discrete secant lines bound `1 - 2^{1 - k}` above at
  `(k₀, k₀ + 1)`.
* **Uniform bucket layouts** (`exists_layout_signalWidth_le`). Combining coordinate independence
  with `Fintype.exists_forall_abs_sub_expect_le`
  (`CslibFrontier/Foundations/Probability/EfronStein.lean`) and sorting `Node c` by uniform bucket
  scores `Node c → Fin M` bounds `signalWidth c π` by
  `∑_w (1 - 2^{1 - |support w|}) + (r + 1) |Node c| / M + (r + 1) √(M |Node c|)`.
* **Unit-fanout forest grouping** (`exists_layout_signalWidth_reuse_le`). At fan-in two, bottom-up
  splitting of the unit-fanout gate forest into pieces of size at most `2 B + 1` eliminates every
  unsevered fan-out-one gate wire from strict bucket cuts while severing at most
  `|Node c| / (B + 1)` edges.
* **Balanced two-coloring cuts** (`exists_node_cut_margin`). A uniform `Node c → Bool` cut
  simultaneously controls monochromatic reachable inputs on both sides and straddling inner gates.
-/

public section

namespace Cslib.Circuits.Frontier.Compiler

open Set
open scoped BigOperators

/-! ### Elementary convexity and supporting-line tangents -/

/-- Midpoint convexity of `α ↦ α^k + (1 - α)^k` on `[0, 1]`: for `k ≥ 1`,
`1 - α^k - (1 - α)^k ≤ 1 - (1/2)^{k - 1}`. -/
theorem one_sub_pow_add_pow_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - α ^ k - (1 - α) ^ k ≤ 1 - (1 / 2 : ℝ) ^ (k - 1) := by
  suffices hmid : ∀ m : ℕ, (1 / 2 : ℝ) ^ m ≤ α ^ (m + 1) + (1 - α) ^ (m + 1) by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have := hmid m
    simp only [Nat.add_sub_cancel]
    linarith
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hprod : 0 ≤ (α ^ (m + 1) - (1 - α) ^ (m + 1)) * (α - (1 - α)) := by
      rcases le_total α (1 - α) with hle | hge
      · nlinarith [pow_le_pow_left₀ h0 hle (m + 1)]
      · nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1 - α) hge (m + 1)]
    have hid : 2 * (α ^ (m + 2) + (1 - α) ^ (m + 2)) - (α ^ (m + 1) + (1 - α) ^ (m + 1)) =
        (α ^ (m + 1) - (1 - α) ^ (m + 1)) * (α - (1 - α)) := by ring
    have hpow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2) * (1 / 2 : ℝ) ^ m := by ring
    linarith

/-- Discrete supporting secant of `k ↦ 1 - 2^{1 - k}` through `k = k₀` and `k = k₀ + 1`. -/
theorem one_sub_two_pow_le_tangent (k₀ : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) - (1 / 2 : ℝ) ^ (k - 1) ≤
      (1 - (k₀ + 2 : ℝ) / (2 : ℝ) ^ k₀) + (k : ℝ) / (2 : ℝ) ^ k₀ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k₀ := by positivity
  have hcore : (k₀ + 2 : ℝ) ≤ (2 : ℝ) ^ k₀ * (1 / 2 : ℝ) ^ (k - 1) + k := by
    rcases lt_or_ge (k₀ + 1) k with hbig | hsmall
    · have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ k₀ * (1 / 2 : ℝ) ^ (k - 1) := by positivity
      cast_linarith
    · set d := k₀ + 1 - k
      have hprod : (2 : ℝ) ^ k₀ * (1 / 2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ d := by
        rw [show k₀ = d + (k - 1) by omega, pow_add, mul_assoc, ← mul_pow]
        norm_num
      have hd := d.lt_two_pow_self
      have : k₀ + 2 ≤ 2 ^ d + k := by omega
      cast_linarith
  have hdiv := div_le_div_of_nonneg_right hcore hpos.le
  conv_rhs at hdiv => rw [add_div, mul_div_cancel_left₀ _ hpos.ne']
  linarith

/-- Summing the supporting secants bounds the sum of `1 - 2^(1 - |support|)` over an indexed
family of active signals using its size and total support size. -/
theorem sum_straddle_le_tangent {σ : Signature} {n m : ℕ} {c : Circuit σ n m} {ι : Type*}
    (k₀ : ℕ) (S : Finset ι) (signal : ι → ActiveSignal c) :
    (∑ i ∈ S, (1 - (1 / 2 : ℝ) ^ ((support c (signal i)).ncard - 1))) ≤
      (1 - (k₀ + 2 : ℝ) / (2 : ℝ) ^ k₀) * S.card +
        (∑ i ∈ S, ((support c (signal i)).ncard : ℝ)) / (2 : ℝ) ^ k₀ := by
  have h := Finset.sum_le_sum (s := S) fun i _ => one_sub_two_pow_le_tangent k₀
    ((ncard_pos (toFinite _)).mpr (support_nonempty (signal i)))
  rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ),
    ← Finset.sum_div] at h

/-- Discrete supporting secant of `k ↦ 2^{-k}` through `k = k₀ - 1` and `k = k₀` (`k₀ ≥ 1`). -/
theorem two_pow_neg_ge_tangent {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {k : ℕ} (hk : 1 ≤ k) :
    ((k₀ + 1 : ℝ) - k) / (2 : ℝ) ^ k₀ ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk₀
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have htan := one_sub_two_pow_le_tangent m (Nat.le_add_left 1 j)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ] at htan ⊢
  field_simp at htan ⊢
  linarith

/-- Tight universal linear upper bound `4 (1 - 2^{1 - k}) ≤ k` for all `k : ℕ` (with equality at
`k = 0, 2, 3`). -/
theorem four_mul_one_sub_two_pow_le : ∀ k : ℕ, 4 * ((1 : ℝ) - (1 / 2 : ℝ) ^ (k - 1)) ≤ k
  | 0 | 1 | 2 | 3 => by norm_num
  | m + 4 => by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 3) := by positivity
    change 4 * ((1 : ℝ) - (1 / 2 : ℝ) ^ (m + 3)) ≤ (m + 4 : ℕ)
    cast_linarith

/-! ### Product indicator expectations on finite buckets -/

section Concentration

/-- The uniform expectation that all coordinates in `S` satisfy `p` is `(𝔼 a, 1[p a]) ^ |S|`. -/
private theorem expect_all_apply {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [Nonempty α]
    (S : Finset κ) (p : α → Prop) [DecidablePred p] :
    (𝔼 ω : κ → α, if ∀ u ∈ S, p (ω u) then (1 : ℝ) else 0) =
      (𝔼 a : α, if p a then (1 : ℝ) else 0) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u₀ S hu₀ ih =>
    rw [← Fintype.expect_expect_update _ u₀, Finset.card_insert_of_notMem hu₀, pow_succ']
    have hstep (ω : κ → α) (a : α) :
        (if ∀ u ∈ insert u₀ S, p (Function.update ω u₀ a u) then (1 : ℝ) else 0) =
          (if p a then (1 : ℝ) else 0) * (if ∀ u ∈ S, p (ω u) then (1 : ℝ) else 0) := by
      have hiff : (∀ u ∈ insert u₀ S, p (Function.update ω u₀ a u)) ↔ p a ∧ ∀ u ∈ S, p (ω u) := by
        simp only [Finset.mem_insert, forall_eq_or_imp, Function.update_self]
        exact and_congr_right fun _ => forall₂_congr fun u hu => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hu₀)]
      simp only [hiff]
      split_ifs <;> simp_all
    simp_rw [hstep, ← Finset.expect_mul, ← Finset.mul_expect, ih]

/-- For disjoint predicates `p, q` on `α`, the probability that `ω` on nonempty `S` neither stays
inside `p` nor inside `q` is `1 - (𝔼 1[p])^|S| - (𝔼 1[q])^|S|`. -/
private theorem expect_neither_all {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]
    [Nonempty α] {S : Finset κ} (hS : S.Nonempty) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] (hdisj : ∀ a, ¬(p a ∧ q a)) :
    (𝔼 ω : κ → α, if (∃ u ∈ S, ¬p (ω u)) ∧ (∃ u ∈ S, ¬q (ω u)) then (1 : ℝ) else 0) =
      1 - (𝔼 a : α, if p a then (1 : ℝ) else 0) ^ S.card -
        (𝔼 a : α, if q a then (1 : ℝ) else 0) ^ S.card := by
  have hpwise (ω : κ → α) :
      (if (∃ u ∈ S, ¬p (ω u)) ∧ (∃ u ∈ S, ¬q (ω u)) then (1 : ℝ) else 0) =
        1 - (if ∀ u ∈ S, p (ω u) then (1 : ℝ) else 0) -
          (if ∀ u ∈ S, q (ω u) then (1 : ℝ) else 0) := by
    have hiff : ((∃ u ∈ S, ¬p (ω u)) ∧ ∃ u ∈ S, ¬q (ω u)) ↔
        (¬∀ u ∈ S, p (ω u)) ∧ ¬∀ u ∈ S, q (ω u) := by simp
    simp only [hiff]
    obtain ⟨u₀, hu₀⟩ := hS
    by_cases h1 : ∀ u ∈ S, p (ω u) <;> by_cases h2 : ∀ u ∈ S, q (ω u)
    · exact absurd ⟨h1 u₀ hu₀, h2 u₀ hu₀⟩ (hdisj _)
    · simp only [eq_true h1, h2, not_true_eq_false, false_and, ↓reduceIte]
      norm_num
    · simp only [h1, eq_true h2, not_true_eq_false, and_false, ↓reduceIte]
      norm_num
    · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte]
      norm_num
  simp_rw [hpwise, Finset.expect_sub_distrib, Fintype.expect_const, expect_all_apply S p,
    expect_all_apply S q]

/-- Uniform probability on `Fin M` of falling strictly below `j ≤ M`. -/
private theorem expect_fin_lt {M j : ℕ} (hj : j ≤ M) :
    (𝔼 a : Fin M, if (a : ℕ) < j then (1 : ℝ) else 0) = (j : ℝ) / M := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fin]
  suffices h : (Finset.univ.filter fun a : Fin M => (a : ℕ) < j).card = j by rw [h]
  conv_rhs => rw [← Finset.card_range j]
  exact Finset.card_bij (fun a _ => a.val)
    (fun _ ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
    (fun _ _ _ _ h => Fin.ext h) fun k hk =>
      ⟨⟨k, (Finset.mem_range.mp hk).trans_le hj⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩

/-- Updating coordinate `u` of `ω` changes `# {x | P x ω}` by at most `# {x | u ∈ S x}` whenever
`P x` depends only on `S x`. -/
private theorem abs_card_filter_update_le {α κ β : Type*} [Fintype α] [DecidableEq κ]
    (S : α → Finset κ) {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (ω : κ → β) (u : κ) (a b : β)
    (hlocal : ∀ x, (∀ v ∈ S x, Function.update ω u a v = Function.update ω u b v) → (p x ↔ q x)) :
    |((Finset.univ.filter p).card : ℝ) - (Finset.univ.filter q).card| ≤
      (Finset.univ.filter fun x => u ∈ S x).card := by
  classical
  let T := Finset.univ.filter fun x => u ∈ S x
  have hagree (x : α) (hx : x ∉ T) : p x ↔ q x := hlocal x fun v hv => by
    have hvu : v ≠ u := fun heq => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq ▸ hv⟩)
    rw [Function.update_of_ne hvu, Function.update_of_ne hvu]
  have hle {r s : α → Prop} [DecidablePred r] [DecidablePred s] (h : ∀ x, x ∉ T → r x → s x) :
      (Finset.univ.filter r).card ≤ (Finset.univ.filter s).card + T.card :=
    (Finset.card_le_card fun x hx => by
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_right _ hxT
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x hxT (Finset.mem_filter.mp hx).2⟩)).trans
      (Finset.card_union_le _ _)
  have h1 := hle fun x hx => (hagree x hx).mp
  have h2 := hle fun x hx => (hagree x hx).mpr
  exact abs_le.mpr ⟨by cast_linarith [h2, h1], by cast_linarith⟩

end Concentration

/-! ### Bottom-up splitting of bounded-degree forests -/

section ForestSplit

private def subComp {V : Type*} [Fintype V] [DecidableEq V] (parent : V → Option V)
    (rank : V → ℕ) (hrank : ∀ v u, parent v = some u → rank v < rank u) (B : ℕ) (u : V) :
    Finset V :=
  insert u ((Finset.univ.filter fun v => parent v = some u).attach.biUnion fun v =>
    have : rank v.val < rank u := hrank v.val u (Finset.mem_filter.mp v.property).2
    let sc := subComp parent rank hrank B v.val
    if sc.card ≤ B then sc else ∅)
termination_by rank u

private theorem subComp_eq {V : Type*} [Fintype V] [DecidableEq V] (parent : V → Option V)
    (rank : V → ℕ) (hrank : ∀ v u, parent v = some u → rank v < rank u) (B : ℕ) (u : V) :
    subComp parent rank hrank B u = insert u ((Finset.univ.filter fun v =>
      parent v = some u ∧ (subComp parent rank hrank B v).card ≤ B).biUnion
        (subComp parent rank hrank B)) := by
  rw [subComp]
  ext x
  simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_univ]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨v, hvp, hx⟩
    split_ifs at hx with hle
    · exact ⟨v, ⟨hvp, hle⟩, hx⟩
    · simp at hx
  · rintro ⟨v, ⟨hvp, hle⟩, hx⟩
    exact ⟨v, hvp, by simp [hle, hx]⟩

private def pieceRoot {V : Type*} [Fintype V] [DecidableEq V] (parent : V → Option V)
    (rank : V → ℕ) (hrank : ∀ v u, parent v = some u → rank v < rank u) (B : ℕ) (x : V) : V :=
  match h : parent x with
  | some p =>
    if (subComp parent rank hrank B x).card ≤ B then
      have : Finset.univ.sup rank - rank p < Finset.univ.sup rank - rank x :=
        Nat.sub_lt_sub_left
          (lt_of_lt_of_le (hrank x p h) (Finset.le_sup (Finset.mem_univ p))) (hrank x p h)
      pieceRoot parent rank hrank B p
    else x
  | none => x
termination_by Finset.univ.sup rank - rank x

/-- **Bottom-up forest partitioning.** Every directed forest on `V` in which each vertex has at most
two incoming edges (`parent v = some u` with `rank v < rank u`) decomposes into pieces
`piece : V → V` of size at most `2 B + 1` severing at most `|V| / (B + 1)` edges. -/
private theorem exists_forest_pieces {V : Type*} [Fintype V] [DecidableEq V]
    (parent : V → Option V) (rank : V → ℕ)
    (hrank : ∀ v u, parent v = some u → rank v < rank u)
    (hdeg : ∀ u : V, (Finset.univ.filter fun v => parent v = some u).card ≤ 2) (B : ℕ) :
    ∃ piece : V → V,
      (∀ r : V, {x : V | piece x = r}.ncard ≤ 2 * B + 1) ∧
      (B + 1) * {v : V | ∃ u, parent v = some u ∧ piece v ≠ piece u}.ncard ≤ Fintype.card V := by
  let sc := subComp parent rank hrank B
  let rt := pieceRoot parent rank hrank B
  have hsc (u : V) : sc u = insert u ((Finset.univ.filter fun v =>
      parent v = some u ∧ (sc v).card ≤ B).biUnion sc) := subComp_eq parent rank hrank B u
  have hrt_step (v : V) : rt v = match parent v with
      | some p => if (sc v).card ≤ B then rt p else v
      | none => v := by
    conv_lhs => rw [show rt v = pieceRoot parent rank hrank B v from rfl, pieceRoot]
    split
    · next p hp => rw [hp]
    · next hp => rw [hp]
  have hcard_sc (u : V) : (sc u).card ≤ 2 * B + 1 := by
    let kids := Finset.univ.filter fun v => parent v = some u ∧ (sc v).card ≤ B
    have hkids : kids.card ≤ 2 := (Finset.card_le_card fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        And.left (Finset.mem_filter.mp hv).2⟩).trans (hdeg u)
    have hbi := Finset.card_biUnion_le_card_mul kids sc B fun v hv =>
      And.right (Finset.mem_filter.mp hv).2
    have hins := hsc u ▸ Finset.card_insert_le u (kids.biUnion sc)
    nlinarith
  have hmem_rt : ∀ u x, x ∈ sc u → rt x = rt u := by
    intro u
    induction hu : rank u using Nat.strong_induction_on generalizing u with
    | ind k ih =>
      intro x hx
      rcases Finset.mem_insert.mp (hsc u ▸ hx) with rfl | hx'
      · rfl
      · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx'
        obtain ⟨hvp, hvB⟩ := (Finset.mem_filter.mp hv).2
        exact (ih (rank v) (hu ▸ hrank v u hvp) v rfl x hxv).trans (by simp [hrt_step v, hvp, hvB])
  have hsub_rt : ∀ x, sc x ⊆ sc (rt x) := by
    intro x
    induction hx : Finset.univ.sup rank - rank x using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      rw [hrt_step x]
      cases hp : parent x with
      | none => exact Subset.rfl
      | some p =>
        split_ifs with hle
        · have := hrank x p hp
          have := Finset.le_sup (f := rank) (Finset.mem_univ p)
          exact Finset.Subset.trans (fun z hz => hsc p ▸ Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨x, by simp [hp, hle], hz⟩)) (ih _ (by omega) p rfl)
        · exact Subset.rfl
  refine ⟨rt, fun r => (ncard_le_ncard (s := {x : V | rt x = r}) (t := (sc r : Set V)) (fun x hx =>
      hx ▸ hsub_rt x (hsc x ▸ Finset.mem_insert_self x _)) (toFinite _)).trans
      ((ncard_coe_finset (sc r)).trans_le (hcard_sc r)), ?_⟩
  have hheavy : {v : V | ∃ u, parent v = some u ∧ rt v ≠ rt u} ⊆
      {r : V | B + 1 ≤ {x ∈ (univ : Set V) | rt x = r}.ncard} := by
    rintro v ⟨u, hvu, hne⟩
    have hrt := hvu ▸ hrt_step v
    have hnotB : ¬ (sc v).card ≤ B := fun hle => hne (by simpa [hle] using hrt)
    simp only [hnotB, ↓reduceIte] at hrt
    exact (Nat.lt_of_not_ge hnotB).trans_le ((ncard_coe_finset (sc v)).symm.trans_le <|
      ncard_le_ncard (t := {x ∈ (univ : Set V) | rt x = v})
        (fun x hx => ⟨mem_univ x, (hmem_rt v x hx).trans hrt⟩) (toFinite _))
  exact ((Nat.mul_le_mul_left (B + 1) (ncard_le_ncard hheavy (toFinite _))).trans
    (Set.mul_ncard_setOf_le_ncard_fiber_le (toFinite _) rt (B + 1))).trans_eq
    (by rw [ncard_univ, Nat.card_eq_fintype_card])

end ForestSplit

/-! ### Uniform bucket layouts on `Node c` -/

section BucketLayouts

variable {σ : Signature} {n m : ℕ}

/-- **Master piece-grouped uniform bucket layout.** Given any assignment `piece : Node c → κ` whose
fibers have size at most `R` on a circuit of fan-in at most `r`, and any bucket count `M ≥ 1`, some
layout `π : Layout (Node c)` bounds `signalWidth c π` by
`∑_w (1 - 2^{1 - |piece(support w)|}) + (r + 1)|Node c|/M + (r + 1)√(M R |Node c|)`. -/
theorem exists_layout_signalWidth_of_piece (c : Circuit σ n m) {r : ℕ} (hfan : c.FanInAtMost r)
    {κ : Type*} [Finite κ] [Fintype (ActiveSignal c)]
    (piece : Node c → κ) {R : ℕ} (hR : ∀ u : κ, {v : Node c | piece v = u}.ncard ≤ R)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ π : Layout (Node c),
      (signalWidth c π : ℝ) ≤
        (∑ w : ActiveSignal c,
          (1 - (1 / 2 : ℝ) ^ ((toFinite (piece '' support c w)).toFinset.card - 1))) +
        ((r + 1) * Nat.card (Node c) : ℝ) / M +
        (r + 1 : ℝ) * √((M * R * Nat.card (Node c) : ℝ)) := by
  classical
  have : NeZero M := ⟨by omega⟩
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite (Node c)
  let P (w : ActiveSignal c) : Finset κ := (toFinite (piece '' support c w)).toFinset
  have hP_ne (w : ActiveSignal c) : (P w).Nonempty :=
    (toFinite _).toFinset_nonempty.mpr ((support_nonempty w).image piece)
  let f (j : Fin M) (ω : κ → Fin M) : ℝ := (Finset.univ.filter fun w =>
    (∃ u ∈ P w, ¬(ω u : ℕ) < j.val) ∧ (∃ u ∈ P w, ¬j.val < (ω u : ℕ))).card
  let T (u : κ) : Finset (ActiveSignal c) := Finset.univ.filter fun w => u ∈ P w
  have hT_le (u : κ) : (T u).card ≤ (r + 1) * {v : Node c | piece v = u}.ncard :=
    (Finset.card_le_card (t := (Finset.univ.filter fun v => piece v = u).biUnion fun v =>
      Finset.univ.filter fun w : ActiveSignal c => v ∈ support c w) fun w hw => by
        obtain ⟨v, hv, hpv⟩ := (toFinite _).mem_toFinset.mp (Finset.mem_filter.mp hw).2
        simpa using ⟨v, hpv, hv⟩).trans <|
      (Finset.card_biUnion_le_card_mul _ _ (r + 1) fun v _ => by
        simpa [ncard_eq_toFinset_card'] using ncard_activeSignal_mem_support_le hfan v).trans_eq
        (by rw [ncard_eq_toFinset_card', toFinset_ofPred, mul_comm])
  have hfib_sum : ∑ u : κ, ({v : Node c | piece v = u}.ncard : ℝ) = Nat.card (Node c) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_univ (piece v), Nat.cast_sum]
    simp only [ncard_eq_toFinset_card', toFinset_ofPred]
  have hdev : √(∑ _j : Fin M, ∑ u : κ, ((T u).card : ℝ) ^ 2) ≤
      (r + 1 : ℝ) * √((M * R * Nat.card (Node c) : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show (r + 1 : ℝ) ^ 2 * (M * R * Nat.card (Node c)) =
        M * (((r + 1 : ℝ) ^ 2 * R) * Nat.card (Node c)) by ring, ← hfib_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ =>
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT_le u :
        ((T u).card : ℝ) ≤ (r + 1) * {v : Node c | piece v = u}.ncard) 2).trans <| by
          rw [mul_pow, sq ({v : Node c | piece v = u}.ncard : ℝ), ← mul_assoc]
          gcongr
          exact_mod_cast hR u
  have hexp_f (j : Fin M) : (𝔼 ω : κ → Fin M, f j ω) ≤
      (∑ w : ActiveSignal c, (1 - (1 / 2 : ℝ) ^ ((P w).card - 1))) +
      ((r + 1) * Nat.card (Node c) : ℝ) / M := by
    set a : ℝ := 1 - (j.val : ℝ) / M
    set b : ℝ := 1 - ((j.val + 1 : ℕ) : ℝ) / M
    have hj1 : (j.val : ℝ) / M ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt.le)
    have hb0 : 0 ≤ b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt))
    have hab : a - b = 1 / M := by simp only [a, b, Nat.cast_add, Nat.cast_one]; ring
    have hdiff (k : ℕ) : a ^ k - b ^ k ≤ (k : ℝ) / M := by
      induction k with
      | zero => simp
      | succ k ih =>
        have : a ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hj1) (sub_le_self 1 (by positivity))
        simp only [Nat.cast_add, Nat.cast_one, add_div]
        nlinarith [pow_succ a k, pow_succ b k, show (0 : ℝ) ≤ 1 / M by positivity,
          show (0 : ℝ) ≤ (k : ℝ) / M by positivity, sub_le_self (1 : ℝ)
            (by positivity : (0 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / M)]
    have hgt : (𝔼 x : Fin M, if j.val < (x : ℕ) then (1 : ℝ) else 0) = b := by
      have h (x : Fin M) : (if j.val < (x : ℕ) then (1 : ℝ) else 0) =
          1 - if (x : ℕ) < j.val + 1 then 1 else 0 := by split_ifs <;> first | omega | norm_num
      simp_rw [h, Finset.expect_sub_distrib, Fintype.expect_const, expect_fin_lt j.isLt]
      rfl
    have hinc : ∑ w : ActiveSignal c, ((P w).card : ℝ) ≤ (r + 1) * Nat.card (Node c) := by
      rw [show ∑ w : ActiveSignal c, ((P w).card : ℝ) = ∑ u : κ, ((T u).card : ℝ) by
        simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter, T]
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_mem], ← hfib_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ => by exact_mod_cast hT_le u
    simp only [f, Finset.natCast_card_filter, Finset.expect_sum_comm]
    refine (Finset.sum_le_sum (g := fun w =>
        (1 - (1 / 2 : ℝ) ^ ((P w).card - 1)) + ((P w).card : ℝ) / M) fun w _ => ?_).trans <| by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      linarith [div_le_div_of_nonneg_right hinc (Nat.cast_nonneg M)]
    rw [expect_neither_all (hP_ne w) (fun x : Fin M => (x : ℕ) < j.val)
      (fun x : Fin M => j.val < (x : ℕ)) (fun _ ⟨h1, h2⟩ => by omega), expect_fin_lt j.isLt.le, hgt]
    linarith [hdiff (P w).card, one_sub_pow_add_pow_le
      (α := (j.val : ℝ) / M) (by positivity) hj1 (Finset.card_pos.mpr (hP_ne w))]
  obtain ⟨ω, hω⟩ := Fintype.exists_forall_abs_sub_expect_le f (fun _ u => ((T u).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) fun _ ω u a b => abs_card_filter_update_le P ω u a b fun _ hag =>
      and_congr (exists_congr fun z => and_congr_right fun hz => by rw [hag z hz])
        (exists_congr fun z => and_congr_right fun hz => by rw [hag z hz])
  obtain ⟨π, hπ⟩ := Layout.exists_threshold fun v : Node c => ((ω (piece v) : ℕ) : ℝ)
  have hbound (j : Fin M) :=
    (sub_le_iff_le_add'.mp ((le_abs_self _).trans (hω j))).trans (add_le_add (hexp_f j) hdev)
  have hB_nn := (Nat.cast_nonneg _).trans (hbound ⟨0, hM⟩)
  refine ⟨π, width_steinerGraph_eq (c := c) (π := π) ▸
    (steinerGraph c π).width_le_of_ncard_frontier_le π hB_nn fun t ht => ?_⟩
  rw [ncard_frontier_steinerGraph_eq]
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simpa only [Layout.initial_zero, signalFrontier_empty, ncard_empty, Nat.cast_zero] using hB_nn
  · obtain ⟨μ, hlo, hhi⟩ := hπ t ht
    let j : Fin M := ⟨⌊μ⌋₊, (Nat.floor_lt ((Nat.cast_nonneg _).trans
      (hlo (π.symm ⟨0, ht0.trans ht⟩) (by simpa [Layout.mem_initial] using ht0)))).2
      ((hhi (π.symm ⟨t, ht⟩) (by simp [Layout.mem_initial])).trans_lt (Nat.cast_lt.mpr (ω _).isLt))⟩
    rw [ncard_eq_toFinset_card _ (toFinite _)]
    refine (Nat.cast_le.mpr (Finset.card_le_card fun w hw => by
      obtain ⟨⟨u, hu, huP⟩, ⟨v, hv, hvPc⟩⟩ := (toFinite _).mem_toFinset.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨piece v, (toFinite _).mem_toFinset.mpr ⟨v, hv, rfl⟩,
          Nat.not_lt.mpr (Nat.floor_le_of_le (hhi v hvPc))⟩,
        ⟨piece u, (toFinite _).mem_toFinset.mpr ⟨u, hu, rfl⟩,
          Nat.not_lt.mpr (Nat.le_floor (hlo u huP))⟩⟩)).trans (hbound j)

/-- **Discrete uniform gate-sweep layout.** For any `M ≥ 1` and circuit `c` of fan-in at most `r`,
some layout `π : Layout (Node c)` satisfies
`signalWidth c π ≤ ∑_w (1 - 2^{1 - |support w|}) + (r + 1)|Node c|/M + (r + 1)√(M |Node c|)`. -/
theorem exists_layout_signalWidth_le (c : Circuit σ n m) {r : ℕ} (hfan : c.FanInAtMost r)
    [Fintype (ActiveSignal c)] {M : ℕ} (hM : 1 ≤ M) :
    ∃ π : Layout (Node c),
      (signalWidth c π : ℝ) ≤
        (∑ w : ActiveSignal c, (1 - (1 / 2 : ℝ) ^ ((support c w).ncard - 1))) +
        ((r + 1) * Nat.card (Node c) : ℝ) / M +
        (r + 1 : ℝ) * √((M * Nat.card (Node c) : ℝ)) := by
  obtain ⟨π, hπ⟩ := exists_layout_signalWidth_of_piece c hfan (id : Node c → Node c) (R := 1)
    (fun u => by simp) hM
  refine ⟨π, hπ.trans_eq ?_⟩
  simp only [image_id, ← ncard_eq_toFinset_card _ (toFinite _), Nat.cast_one, mul_one]

/-- **Low-reuse uniform gate-sweep layout at fan-in two.** Grouping unit-fanout gate trees into
pieces of size at most `2 B + 1` eliminates unsevered unit-fanout gates from strict cuts, leaving at
most `|Node c| / (2 (B + 1))` from severed tree edges. -/
theorem exists_layout_signalWidth_reuse_le (c : Circuit σ n m) (hfan : c.FanInAtMost 2)
    [Fintype (ActiveSignal c)] [DecidablePred (IsUnitGateSignal c)] (B : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ π : Layout (Node c),
      (signalWidth c π : ℝ) ≤
        (∑ w : ActiveSignal c with ¬IsUnitGateSignal c w,
          (1 - (1 / 2 : ℝ) ^ ((support c w).ncard - 1))) +
        (Nat.card (Node c) : ℝ) / (2 * (B + 1)) +
        (3 * Nat.card (Node c) : ℝ) / M +
        3 * √((M * (2 * B + 1) * Nat.card (Node c) : ℝ)) := by
  classical
  have := Fintype.ofFinite (Node c)
  let parent : Node c → Option (Node c)
    | .output _ => none
    | .gate g => if hg : IsUnitGateSignal c (.gate g) then
        some (exists_support_eq_pair_of_isUnitGateSignal hg).choose else none
  have hparent_spec : ∀ {v u}, parent v = some u →
      v.rank < u.rank ∧ ∃ g : InnerGate c, v = .gate g ∧ support c (.gate g) = {v, u} := by
    rintro (g | _) u h
    · dsimp only [parent] at h
      split_ifs at h with hg
      obtain rfl := Option.some.inj h
      exact ⟨(exists_support_eq_pair_of_isUnitGateSignal hg).choose_spec.1, g, rfl,
        (exists_support_eq_pair_of_isUnitGateSignal hg).choose_spec.2⟩
    · cases h
  have hdeg (u : Node c) : (Finset.univ.filter fun v => parent v = some u).card ≤ 2 := by
    rw [← ncard_coe_finset]
    refine (ncard_le_ncard
      (t := Node.gate '' {g : InnerGate c | u ∈ support c (.gate g) ∧ Node.gate g ≠ u})
      fun v hv => by
        obtain ⟨hlt, g, rfl, hsup⟩ := hparent_spec (Finset.mem_filter.mp hv).2
        exact ⟨g, ⟨by simp [hsup], fun h => lt_irrefl _ (h ▸ hlt)⟩, rfl⟩).trans <|
      (ncard_image_le (toFinite _)).trans <|
        (ncard_gate_mem_support_ne_le hfan u).trans_eq (by decide)
  obtain ⟨piece, hR, hsev⟩ :=
    exists_forest_pieces parent Node.rank (fun _ _ h => (hparent_spec h).1) hdeg B
  obtain ⟨π, hπ⟩ := exists_layout_signalWidth_of_piece c hfan piece hR hM
  refine ⟨π, hπ.trans ?_⟩
  let P (w : ActiveSignal c) : Finset (Node c) := (toFinite (piece '' support c w)).toFinset
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (IsUnitGateSignal c)
    fun w => (1 - (1 / 2 : ℝ) ^ ((P w).card - 1))).symm
  have hnonUnit :
      ∑ w : ActiveSignal c with ¬IsUnitGateSignal c w, (1 - (1 / 2 : ℝ) ^ ((P w).card - 1)) ≤
      ∑ w : ActiveSignal c with ¬IsUnitGateSignal c w,
        (1 - (1 / 2 : ℝ) ^ ((support c w).ncard - 1)) :=
    Finset.sum_le_sum fun w _ => sub_le_sub_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) <|
        Nat.sub_le_sub_right ((ncard_eq_toFinset_card _ (toFinite _)).symm.trans_le
          (ncard_image_le (toFinite _))) 1) 1
  have hUnit : ∑ w : ActiveSignal c with IsUnitGateSignal c w,
      (1 - (1 / 2 : ℝ) ^ ((P w).card - 1)) ≤ (Nat.card (Node c) : ℝ) / (2 * (B + 1)) := by
    let F := Finset.univ.filter fun w : ActiveSignal c => IsUnitGateSignal c w ∧ 1 < (P w).card
    let S_sev := Finset.univ.filter fun v : Node c => ∃ u, parent v = some u ∧ piece v ≠ piece u
    let toSig : Node c → Finset (ActiveSignal c) | .gate g => {.gate g} | .output _ => ∅
    have hF_le : F.card ≤ S_sev.card := (Finset.card_le_card fun w hw => by
      obtain ⟨huw, hgt⟩ := (Finset.mem_filter.mp hw).2
      cases w with
      | input _ _ => exact absurd huw id
      | gate g =>
        set u := (exists_support_eq_pair_of_isUnitGateSignal huw).choose
        have hne : piece (.gate g) ≠ piece u := fun heq => absurd (show (P (.gate g)).card = 1 by
          rw [← ncard_eq_toFinset_card _ (toFinite _),
            (exists_support_eq_pair_of_isUnitGateSignal huw).choose_spec.2, image_pair, heq,
            pair_eq_singleton, ncard_singleton]) (by omega)
        exact Finset.mem_biUnion.mpr
          ⟨.gate g, by simp [S_sev, parent, huw, u, hne], by simp [toSig]⟩).trans <|
      (Finset.card_biUnion_le_card_mul S_sev toSig 1 fun v _ => by
        cases v <;> simp [toSig]).trans_eq (mul_one _)
    rw [← Finset.sum_subset (s₁ := F) (fun _ hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        And.left (Finset.mem_filter.mp hw).2⟩) fun w hw hF => by
        have h1 : (P w).card ≤ 1 := by
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and,
            (Finset.mem_filter.mp hw).2] at hF
          omega
        simp [Nat.sub_eq_zero_of_le h1]]
    refine ((Finset.sum_le_sum (g := fun _ => (1 / 2 : ℝ)) fun w hw => ?_).trans_eq
      (c := (F.card : ℝ) / 2) (by simp [div_eq_mul_inv])).trans ?_
    · obtain ⟨huw, hgt⟩ := (Finset.mem_filter.mp hw).2
      cases w with
      | input _ _ => exact absurd huw id
      | gate g =>
        have hle2 : (P (.gate g)).card ≤ 2 := (ncard_eq_toFinset_card _ (toFinite _)).symm.trans_le
          ((ncard_image_le (toFinite _)).trans_eq (ncard_support_gate_eq_two huw))
        rw [show (P (.gate g)).card = 2 by omega]
        norm_num
    · rw [Nat.card_eq_fintype_card, div_le_div_iff₀ two_pos (by positivity)]
      have hS : S_sev.card = {v : Node c | ∃ u, parent v = some u ∧ piece v ≠ piece u}.ncard :=
        (ncard_coe_finset S_sev).symm.trans (congrArg Set.ncard (Set.ext fun v => by simp [S_sev]))
      cast_linarith [(Nat.mul_le_mul_left (B + 1) (hS ▸ hF_le)).trans hsev]
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num,
    show ((2 * B + 1 : ℕ) : ℝ) = 2 * (B : ℝ) + 1 by push_cast; ring]
  linarith [hsplit, hnonUnit, hUnit]

/-! ### Balanced two-colorings on `Node c` for quadratic-form correlation -/

private theorem abs_card_filter_support_update_le {c : Circuit σ n m} {α β : Type*} [Fintype α]
    (emb : α ↪ ActiveSignal c) {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (ω : Node c → β) (u : Node c) (a b : β)
    (hlocal : ∀ x, (∀ v ∈ (toFinite (support c (emb x))).toFinset,
      Function.update ω u a v = Function.update ω u b v) → (p x ↔ q x)) :
    |((Finset.univ.filter p).card : ℝ) - (Finset.univ.filter q).card| ≤
      {w : ActiveSignal c | u ∈ support c w}.ncard := by
  refine (abs_card_filter_update_le (fun x => (toFinite (support c (emb x))).toFinset) ω u a b
    hlocal).trans (Nat.cast_le.mpr ?_)
  rw [← Finset.card_map emb, ← ncard_coe_finset]
  refine ncard_le_ncard (fun w hw => ?_) (toFinite _)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
  exact (toFinite (support c (emb x))).mem_toFinset.mp (Finset.mem_filter.mp hx).2

/-- **Simultaneous two-coloring margin on `Node c`.** Under a uniform `Node c → Bool` cut, some
node set `A ⊆ Node c` simultaneously makes the monochromatic reachable input sets `L` (in `A`) and
`R'` (in `Aᶜ`) at least `∑_i 2^{-|support i|} - (r + 1)√(3 |Node c|)` while cutting at most
`∑_g (1 - 2^{1 - |support g|}) + (r + 1)√(3 |Node c|)` inner-gate signals. -/
theorem exists_node_cut_margin (c : Circuit σ n m) {r : ℕ} (hfan : c.FanInAtMost r)
    [Fintype {i : Fin n // Reach c (.input i)}] [Fintype (InnerGate c)] :
    ∃ A : Set (Node c),
      (∑ i : {i : Fin n // Reach c (.input i)},
        (1 / 2 : ℝ) ^ (support c (.input i.val i.property)).ncard) -
        (r + 1 : ℝ) * √(3 * (Nat.card (Node c) : ℝ)) ≤
          ({i : Fin n | ∃ hi : Reach c (.input i), support c (.input i hi) ⊆ A}.ncard : ℝ) ∧
      (∑ i : {i : Fin n // Reach c (.input i)},
        (1 / 2 : ℝ) ^ (support c (.input i.val i.property)).ncard) -
        (r + 1 : ℝ) * √(3 * (Nat.card (Node c) : ℝ)) ≤
          ({i : Fin n | ∃ hi : Reach c (.input i), support c (.input i hi) ⊆ Aᶜ}.ncard : ℝ) ∧
      ({g : InnerGate c | ActiveSignal.gate g ∈ signalFrontier c A}.ncard : ℝ) ≤
        (∑ g : InnerGate c, (1 - (1 / 2 : ℝ) ^ ((support c (.gate g)).ncard - 1))) +
          (r + 1 : ℝ) * √(3 * (Nat.card (Node c) : ℝ)) := by
  classical
  have := Fintype.ofFinite (Node c)
  let emb_in : {i : Fin n // Reach c (.input i)} ↪ ActiveSignal c :=
    ⟨fun x => .input x.val x.property, fun _ _ h => Subtype.ext (ActiveSignal.input.inj h)⟩
  let emb_gt : InnerGate c ↪ ActiveSignal c := ⟨.gate, fun _ _ h => ActiveSignal.gate.inj h⟩
  let S_in (x : {i : Fin n // Reach c (.input i)}) : Finset (Node c) :=
    (toFinite (support c (.input x.val x.property))).toFinset
  let S_gt (g : InnerGate c) : Finset (Node c) := (toFinite (support c (.gate g))).toFinset
  let f : Fin 3 → (Node c → Bool) → ℝ
    | ⟨0, _⟩, ω => ((Finset.univ.filter fun x => ∀ v ∈ S_in x, ω v = false).card : ℝ)
    | ⟨1, _⟩, ω => ((Finset.univ.filter fun x => ∀ v ∈ S_in x, ω v = true).card : ℝ)
    | ⟨2, _⟩, ω => ((Finset.univ.filter fun g =>
        (∃ v ∈ S_gt g, ω v = false) ∧ (∃ v ∈ S_gt g, ω v = true)).card : ℝ)
  let deg (u : Node c) : ℕ := {w : ActiveSignal c | u ∈ support c w}.ncard
  have hosc : ∀ (j : Fin 3) (ω : Node c → Bool) (u : Node c) (a b : Bool),
      |f j (Function.update ω u a) - f j (Function.update ω u b)| ≤ deg u := by
    rintro ⟨j, hj⟩ ω u a b
    match j, hj with
    | 0, _ | 1, _ =>
      exact abs_card_filter_support_update_le emb_in ω u a b fun _ h =>
        forall₂_congr fun v hv => by rw [h v hv]
    | 2, _ =>
      exact abs_card_filter_support_update_le emb_gt ω u a b fun _ h => and_congr
        (exists_congr fun v => and_congr_right fun hv => by rw [h v hv])
        (exists_congr fun v => and_congr_right fun hv => by rw [h v hv])
    | _ + 3, hj => omega
  obtain ⟨ω, hω⟩ := Fintype.exists_forall_abs_sub_expect_le f (fun _ u => (deg u : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hosc
  have hdev : √(∑ _j : Fin 3, ∑ u : Node c, (deg u : ℝ) ^ 2) ≤
      (r + 1 : ℝ) * √(3 * (Nat.card (Node c) : ℝ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,
      (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun u _ =>
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast ncard_activeSignal_mem_support_le hfan u : (deg u : ℝ) ≤ r + 1)
          2).trans_eq ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.card_eq_fintype_card]
    ring
  have hexp0 (b : Bool) : (𝔼 ω' : Node c → Bool,
      ((Finset.univ.filter fun x => ∀ v ∈ S_in x, ω' v = b).card : ℝ)) =
      ∑ x : {i : Fin n // Reach c (.input i)},
        (1 / 2 : ℝ) ^ (support c (.input x.val x.property)).ncard := by
    simp only [Finset.natCast_card_filter, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun x _ => by
      rw [expect_all_apply (S_in x) (fun a : Bool => a = b), Fintype.expect_bool,
        ← ncard_eq_toFinset_card _ (toFinite _)]
      cases b <;> norm_num
  have hexp2 : (𝔼 ω' : Node c → Bool, f 2 ω') =
      ∑ g : InnerGate c, (1 - (1 / 2 : ℝ) ^ ((support c (.gate g)).ncard - 1)) := by
    simp only [f, Finset.natCast_card_filter, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hstr := expect_neither_all
      ((toFinite _).toFinset_nonempty.mpr (support_nonempty (.gate g)))
      (fun b : Bool => b = true) (fun b : Bool => b = false) (by simp)
    simp only [Bool.not_eq_true, Bool.not_eq_false, Fintype.expect_bool, reduceCtorEq,
      ↓reduceIte] at hstr
    rw [hstr, ← ncard_eq_toFinset_card _ (toFinite _)]
    conv_lhs =>
      rw [← Nat.sub_add_cancel (Nat.le_of_succ_le (two_le_ncard_support_gate g)), pow_succ]
    ring
  let A : Set (Node c) := {v | ω v = false}
  have hcard_in (b : Bool) (B : Set (Node c)) (hB : ∀ v, v ∈ B ↔ ω v = b) :
      ({i : Fin n | ∃ hi : Reach c (.input i), support c (.input i hi) ⊆ B}.ncard : ℝ) =
        (Finset.univ.filter fun x => ∀ v ∈ S_in x, ω v = b).card := by
    rw [← ncard_coe_finset, ← ncard_image_of_injective _ Subtype.val_injective]
    exact congrArg (Nat.cast ∘ Set.ncard) (Set.ext fun i => by simp [S_in, subset_def, hB])
  have hcardG :
      ({g : InnerGate c | ActiveSignal.gate g ∈ signalFrontier c A}.ncard : ℝ) = f 2 ω := by
    rw [show f 2 ω = (Finset.univ.filter fun g =>
        (∃ v ∈ S_gt g, ω v = false) ∧ (∃ v ∈ S_gt g, ω v = true)).card from rfl, ← ncard_coe_finset]
    exact congrArg (Nat.cast ∘ Set.ncard)
      (Set.ext fun g => by simp [S_gt, signalFrontier, A, Set.Nonempty, mem_inter_iff])
  refine ⟨A, ?_, ?_, ?_⟩
  · linarith [hcard_in false A fun _ => Iff.rfl, (abs_le.mp (hω 0)).1,
      show 𝔼 ω', f 0 ω' = _ from hexp0 false]
  · linarith [hcard_in true Aᶜ fun _ => by simp [A], (abs_le.mp (hω 1)).1,
      show 𝔼 ω', f 1 ω' = _ from hexp0 true]
  · linarith [(abs_le.mp (hω 2)).2, hexp2]

end BucketLayouts

end Cslib.Circuits.Frontier.Compiler
