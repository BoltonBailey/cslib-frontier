/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Multigraph
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Connectivity
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Ring.RingNF

/-!
# Internal Kirchhoff Flow, Eulerian Peeling, Binary Lifting, Co-Tree, and Hall Matching Helpers

Shared internal infrastructure for Veblen's `2`-flow theorem, Jaeger's `4`- and `8`-flow theorems,
Tait's theorem, Petersen's snark, and Petersen's `2`-factorization. Imported privately by sibling
submodules and never re-exported publicly from the umbrella barrel.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal

open scoped BigOperators
open Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

universe u

/-! ### 1. Subgraph degrees, Kirchhoff functoriality, cut-sum, and orientation flips -/

/-- Degree of vertex `v` within edge subset `F` (self-loops contribute `2`). -/
@[expose] def subDeg {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) (v : Fin n) : ℕ :=
  (F.filter fun e => G.tail e = v).card + (F.filter fun e => G.head e = v).card

/-- Splitting a filtered cardinality across a subset and its complement. -/
theorem card_filter_add_card_filter_sdiff {α : Type u} [DecidableEq α]
    {C F : Finset α} (hsub : C ⊆ F) (P : α → Prop) [DecidablePred P] :
    (C.filter P).card + ((F \ C).filter P).card = (F.filter P).card := by
  rw [← Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) Finset.disjoint_sdiff),
    ← Finset.filter_union, Finset.union_sdiff_of_subset hsub]

/-- Additivity of `subDeg` across a subset and its complement. -/
theorem subDeg_add_sdiff {n m : ℕ} (G : FinLoopMultigraph n m)
    {C F : Finset (Fin m)} (hsub : C ⊆ F) (v : Fin n) :
    subDeg G C v + subDeg G (F \ C) v = subDeg G F v := by
  unfold subDeg
  have h1 := card_filter_add_card_filter_sdiff hsub (fun e => G.tail e = v)
  have h2 := card_filter_add_card_filter_sdiff hsub (fun e => G.head e = v)
  omega

/-- Reversing edge orientations leaves `subDeg` invariant. -/
theorem subDeg_flipEdgeOrient {n m : ℕ} (G : FinLoopMultigraph n m)
    (R F : Finset (Fin m)) (v : Fin n) :
    subDeg (flipEdgeOrient G R) F v = subDeg G F v := by
  unfold subDeg
  have hsum (H : FinLoopMultigraph n m) :
      (F.filter fun e => H.tail e = v).card + (F.filter fun e => H.head e = v).card =
      ∑ e ∈ F, ((if H.tail e = v then 1 else 0) + (if H.head e = v then 1 else 0)) := by
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
  rw [hsum (flipEdgeOrient G R), hsum G]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [flipEdgeOrient]
  split_ifs <;> omega

private theorem subDeg_insert_of_notMem {n m : ℕ} (G : FinLoopMultigraph n m)
    {F : Finset (Fin m)} {e : Fin m} (he : e ∉ F) (x : Fin n) :
    subDeg G (insert e F) x =
      subDeg G F x + (if G.tail e = x then 1 else 0) + (if G.head e = x then 1 else 0) := by
  unfold subDeg
  have hfilt : ∀ (P : Fin m → Prop) [DecidablePred P],
      ((insert e F).filter P).card = (F.filter P).card + if P e then 1 else 0 := fun P _ => by
    rw [Finset.filter_insert]
    split_ifs with hP
    · rw [Finset.card_insert_of_notMem (fun h => he (Finset.mem_filter.mp h).left)]
    · rw [add_zero]
  have h1 := hfilt (fun y => G.tail y = x)
  have h2 := hfilt (fun y => G.head y = x)
  omega

/-- Two-torsion cancellation: if every element has order dividing `2`, then `a + b = 0 → a = b`. -/
theorem eq_of_add_eq_zero_two_torsion {A : Type u} [AddCommGroup A]
    (h2 : ∀ x : A, x + x = 0) {a b : A} (hab : a + b = 0) : a = b := by
  calc
    a = a + (b + b) := by rw [h2 b, add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = b := by rw [hab, zero_add]

/-- Signed-difference form of Kirchhoff flow conservation. -/
theorem isKirchhoffFlow_iff_sum_sub_eq_zero {n m : ℕ} (G : FinLoopMultigraph n m)
    {A : Type u} [AddCommGroup A] (φ : Fin m → A) :
    IsKirchhoffFlow G φ ↔
      ∀ v : Fin n,
        (∑ e : Fin m, ((if G.tail e = v then φ e else 0) -
          (if G.head e = v then φ e else 0))) = 0 := by
  unfold IsKirchhoffFlow
  refine forall_congr' fun v => ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero]

/-- Post-composition by an additive group homomorphism preserves Kirchhoff flow conservation. -/
theorem isKirchhoffFlow_map {n m : ℕ} {G : FinLoopMultigraph n m} {A B : Type u}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) {φ : Fin m → A} (hK : IsKirchhoffFlow G φ) :
    IsKirchhoffFlow G (fun e => f (φ e)) := fun v => by
  rw [← map_sum f, hK v, map_sum f]

private theorem isKirchhoffFlow_add {n m : ℕ} {G : FinLoopMultigraph n m} {A : Type u}
    [AddCommGroup A] {φ₁ φ₂ : Fin m → A} (h1 : IsKirchhoffFlow G φ₁)
    (h2 : IsKirchhoffFlow G φ₂) : IsKirchhoffFlow G (fun e => φ₁ e + φ₂ e) := fun v => by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1 v, h2 v]

private theorem isKirchhoffFlow_const_mul {n m : ℕ} {G : FinLoopMultigraph n m} (c : ℤ)
    {φ : Fin m → ℤ} (hK : IsKirchhoffFlow G φ) : IsKirchhoffFlow G (fun e => c * φ e) := fun v => by
  rw [← Finset.mul_sum, ← Finset.mul_sum, hK v]

/-- Product pairing of two Kirchhoff flows is a Kirchhoff flow. -/
theorem isKirchhoffFlow_prod {n m : ℕ} {G : FinLoopMultigraph n m}
    {A B : Type u} [AddCommGroup A] [AddCommGroup B] {φ₁ : Fin m → A} {φ₂ : Fin m → B}
    (h1 : IsKirchhoffFlow G φ₁) (h2 : IsKirchhoffFlow G φ₂) :
    IsKirchhoffFlow G (fun e => (φ₁ e, φ₂ e)) := fun v =>
  Prod.ext (by simp only [Prod.fst_sum, h1 v]) (by simp only [Prod.snd_sum, h2 v])

/-- Cut-sum conservation for any Kirchhoff flow across any vertex set `S`. -/
theorem kirchhoff_cut_sum {n m : ℕ} {G : FinLoopMultigraph n m} {A : Type u}
    [AddCommGroup A] {φ : Fin m → A} (hφ : IsKirchhoffFlow G φ) (S : Finset (Fin n)) :
    (∑ e ∈ Finset.univ.filter (fun e => G.tail e ∈ S ∧ G.head e ∉ S), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => G.tail e ∉ S ∧ G.head e ∈ S), φ e := by
  have h0 : ∑ v ∈ S, ∑ e : Fin m,
      ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0)) = 0 :=
    Finset.sum_eq_zero fun v _ => (isKirchhoffFlow_iff_sum_sub_eq_zero G φ).mp hφ v
  rw [Finset.sum_comm] at h0
  have hterm (e : Fin m) :
      (∑ v ∈ S, ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0))) =
        (if G.tail e ∈ S ∧ G.head e ∉ S then φ e else 0) -
          (if G.tail e ∉ S ∧ G.head e ∈ S then φ e else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;>
      simp only [ht, hh, and_self, and_true, and_false, not_true_eq_false, not_false_eq_true,
        ↓reduceIte, sub_self, sub_zero, zero_sub]
  rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_sub_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, sub_eq_zero] at h0
  exact h0

/-- Flipping edge orientations in `R` twice returns the original multigraph. -/
theorem flipEdgeOrient_involutive {n m : ℕ} (G : FinLoopMultigraph n m)
    (R : Finset (Fin m)) : flipEdgeOrient (flipEdgeOrient G R) R = G := by
  cases G with
  | mk tail head =>
    simp only [flipEdgeOrient]
    congr 1 <;> funext e <;> by_cases he : e ∈ R <;> simp only [he, ↓reduceIte]

/-- Negating flow values on `R` transports a Kirchhoff flow across `flipEdgeOrient G R`. -/
theorem isKirchhoffFlow_flipEdgeOrient {n m : ℕ} {G : FinLoopMultigraph n m}
    {R : Finset (Fin m)} {A : Type u} [AddCommGroup A] {φ : Fin m → A}
    (hφ : IsKirchhoffFlow G φ) :
    IsKirchhoffFlow (flipEdgeOrient G R) (fun e => if e ∈ R then -φ e else φ e) := by
  rw [isKirchhoffFlow_iff_sum_sub_eq_zero] at hφ ⊢
  intro v
  trans (∑ e : Fin m, ((if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0)))
  · refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [flipEdgeOrient]
    by_cases he : e ∈ R
    · simp only [he, ↓reduceIte]
      by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
        simp only [ht, hh, ↓reduceIte, sub_self, zero_sub, neg_neg, sub_zero]
    · simp only [he, ↓reduceIte]
  · exact hφ v

/-! ### 2. Eulerian trail peeling and balanced ±1 orientations -/

private def stepSrc {n m : ℕ} (G : FinLoopMultigraph n m) (p : Fin m × Bool) : Fin n :=
  if p.snd then G.tail p.fst else G.head p.fst

private def stepDst {n m : ℕ} (G : FinLoopMultigraph n m) (p : Fin m × Bool) : Fin n :=
  if p.snd then G.head p.fst else G.tail p.fst

private def IsTrail {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    Fin n → Fin n → List (Fin m × Bool) → Prop
  | s, t, [] => s = t
  | s, t, p :: L =>
      p.fst ∈ F ∧ p.fst ∉ L.map Prod.fst ∧ s = stepSrc G p ∧ IsTrail G F (stepDst G p) t L

private def trailFlow {m : ℕ} : List (Fin m × Bool) → Fin m → ℤ
  | [], _ => 0
  | p :: L, e => (if e = p.fst then (if p.snd then 1 else -1) else 0) + trailFlow L e

private theorem isTrail_nodup_and_subset {n m : ℕ} {G : FinLoopMultigraph n m}
    {F : Finset (Fin m)} :
    ∀ {s t : Fin n} {L : List (Fin m × Bool)},
      IsTrail G F s t L → (L.map Prod.fst).Nodup ∧ (L.map Prod.fst).toFinset ⊆ F
  | _, _, [], _ => ⟨List.nodup_nil, Finset.empty_subset F⟩
  | _, _, p :: L, ⟨hpF, hpNot, _, hrest⟩ => by
    rcases isTrail_nodup_and_subset hrest with ⟨hnd, hsub⟩
    refine ⟨List.nodup_cons.mpr ⟨hpNot, hnd⟩, fun e he => ?_⟩
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at he
    exact he.elim (fun h => h ▸ hpF) (fun h => hsub h)

private theorem trailFlow_nodup {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)} :
    ∀ {s t : Fin n} {L : List (Fin m × Bool)}, IsTrail G F s t L →
      (∀ e : Fin m, e ∉ L.map Prod.fst → trailFlow L e = 0) ∧
      (∀ e : Fin m, e ∈ L.map Prod.fst → trailFlow L e = 1 ∨ trailFlow L e = -1)
  | _, _, [], _ => ⟨fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | _, _, p :: L, ⟨_, hnot, _, htr⟩ => by
    rcases trailFlow_nodup htr with ⟨hzero, hpm⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at he
      simp only [trailFlow, ite_eq_right_iff.mpr fun h => absurd h he.left, zero_add,
        hzero e he.right]
    · simp only [List.map_cons, List.mem_cons] at he
      rcases he with rfl | heL
      · simp only [trailFlow, ↓reduceIte, hzero p.fst hnot, add_zero]
        cases p.snd <;> simp only [↓reduceIte, Bool.false_eq_true, or_true, true_or]
      · have hne : e ≠ p.fst := fun h => hnot (h ▸ heL)
        simp only [trailFlow, ite_eq_right_iff.mpr fun h => absurd h hne, zero_add]
        exact hpm e heL

private def signedTerm {n m : ℕ} (G : FinLoopMultigraph n m) (φ : Fin m → ℤ)
    (v : Fin n) (e : Fin m) : ℤ :=
  (if G.tail e = v then φ e else 0) - (if G.head e = v then φ e else 0)

private theorem trailFlow_balance {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)} :
    ∀ {s t : Fin n} {L : List (Fin m × Bool)}, IsTrail G F s t L →
      ∀ v : Fin n, (∑ e : Fin m, signedTerm G (trailFlow L) v e) =
        (if v = s then (1 : ℤ) else 0) - (if v = t then 1 else 0)
  | s, t, [], h => fun v => by
    change s = t at h
    subst h
    simp only [signedTerm, trailFlow, ite_self, sub_self, Finset.sum_const_zero]
  | s, t, p :: L, ⟨_, _, hs, htr⟩ => fun v => by
    let δ : Fin m → ℤ := fun e => if e = p.fst then (if p.snd then 1 else -1) else 0
    have hsplit (e : Fin m) : signedTerm G (trailFlow (p :: L)) v e =
        signedTerm G δ v e + signedTerm G (trailFlow L) v e := by
      simp only [signedTerm, trailFlow, δ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun e _ => hsplit e, Finset.sum_add_distrib, trailFlow_balance htr v]
    have hsingle : (∑ e : Fin m, signedTerm G δ v e) =
        (if v = stepSrc G p then (1 : ℤ) else 0) - (if v = stepDst G p then 1 else 0) := by
      rw [Finset.sum_eq_single p.fst (fun e _ hne => by
          simp only [signedTerm, δ, hne, ↓reduceIte, ite_self, sub_self])
        (fun h => absurd (Finset.mem_univ p.fst) h)]
      rcases p with ⟨pe, pd⟩
      simp only [signedTerm, δ, ↓reduceIte, stepSrc, stepDst]
      cases pd <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        by_cases ht : G.tail pe = v <;> by_cases hh : G.head pe = v <;>
        simp only [ht, hh, eq_comm, ↓reduceIte] <;> omega
    rw [hsingle, hs]
    ring

private theorem trail_append_step {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {s t : Fin n} {L : List (Fin m × Bool)} (hL : IsTrail G F s t L)
    {p : Fin m × Bool} (hpF : p.fst ∈ F) (hpNot : p.fst ∉ L.map Prod.fst)
    (ht : t = stepSrc G p) :
    IsTrail G F s (stepDst G p) (L ++ [p]) := by
  induction L generalizing s with
  | nil => exact (show s = t from hL) ▸ ⟨hpF, List.not_mem_nil, ht, rfl⟩
  | cons q rest ih =>
    rcases hL with ⟨hqF, hqNot, hsq, hrest⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hpNot
    refine ⟨hqF, fun hmem => ?_, hsq, ih hrest hpNot.right⟩
    change q.fst ∈ (rest ++ [p]).map Prod.fst at hmem
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at hmem
    exact hmem.elim hqNot fun h => hpNot.left h.symm

private theorem trail_even_parity {n m : ℕ} {G : FinLoopMultigraph n m} {F : Finset (Fin m)}
    {s t : Fin n} {L : List (Fin m × Bool)} (hL : IsTrail G F s t L) (v : Fin n) :
    (((∑ e : Fin m, signedTerm G (trailFlow L) v e) : ℤ) : ZMod 2) =
      (subDeg G (L.map Prod.fst).toFinset v : ZMod 2) := by
  rcases trailFlow_nodup hL with ⟨hzero, hpm⟩
  set C := (L.map Prod.fst).toFinset
  have h1 (e : Fin m) : ((signedTerm G (trailFlow L) v e : ℤ) : ZMod 2) =
      (if e ∈ C ∧ G.tail e = v then (1 : ZMod 2) else 0) +
        (if e ∈ C ∧ G.head e = v then (1 : ZMod 2) else 0) := by
    by_cases he : e ∈ C
    · have hcast : ((trailFlow L e : ℤ) : ZMod 2) = 1 := by
        rcases hpm e (List.mem_toFinset.mp he) with h | h <;> rw [h] <;> decide
      by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
        simp only [signedTerm, he, ht, hh, true_and, ↓reduceIte, sub_self, sub_zero, zero_sub,
          Int.cast_zero, Int.cast_neg, hcast, add_zero, zero_add] <;> decide
    · simp only [signedTerm, hzero e (fun h => he (List.mem_toFinset.mpr h)), he, false_and,
        ↓reduceIte, ite_self, sub_self, Int.cast_zero, add_zero]
  have hsum : ((∑ e : Fin m, signedTerm G (trailFlow L) v e : ℤ) : ZMod 2) =
      ∑ e : Fin m, ((signedTerm G (trailFlow L) v e : ℤ) : ZMod 2) :=
    map_sum (Int.castRingHom (ZMod 2)) _ _
  rw [hsum, Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib]
  unfold subDeg
  rw [Nat.cast_add]
  congr 1 <;>
    · rw [Finset.sum_boole]
      congr 2
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem exists_trail_step_of_open {n m : ℕ} {G : FinLoopMultigraph n m}
    {F : Finset (Fin m)} (heven : ∀ v : Fin n, Even (subDeg G F v))
    {s t : Fin n} {L : List (Fin m × Bool)} (hL : IsTrail G F s t L) (hst : s ≠ t) :
    ∃ (p : Fin m × Bool), p.fst ∈ F ∧ p.fst ∉ L.map Prod.fst ∧ t = stepSrc G p := by
  have hsub := (isTrail_nodup_and_subset hL).right
  set C := (L.map Prod.fst).toFinset
  have hpar := trail_even_parity hL t
  rw [trailFlow_balance hL t] at hpar
  simp only [Ne.symm hst, ↓reduceIte, zero_sub] at hpar
  have hC_odd : (subDeg G C t : ZMod 2) = 1 := hpar.symm.trans (by decide)
  have hdiff_ne : subDeg G (F \ C) t ≠ 0 := fun hz => by
    have hadd := subDeg_add_sdiff G hsub t
    rw [hz, add_zero] at hadd
    rw [hadd, ZMod.natCast_eq_zero_iff_even.mpr (heven t)] at hC_odd
    exact absurd hC_odd (by decide)
  have hinc : ∃ e ∈ F \ C, G.tail e = t ∨ G.head e = t := by
    unfold subDeg at hdiff_ne
    by_cases h1 : 0 < ((F \ C).filter fun e => G.tail e = t).card
    · rcases Finset.card_pos.mp h1 with ⟨e, he⟩
      exact ⟨e, (Finset.mem_filter.mp he).left, Or.inl (Finset.mem_filter.mp he).right⟩
    · rcases Finset.card_pos.mp (by omega : 0 < ((F \ C).filter fun e => G.head e = t).card) with
        ⟨e, he⟩
      exact ⟨e, (Finset.mem_filter.mp he).left, Or.inr (Finset.mem_filter.mp he).right⟩
  rcases hinc with ⟨e, heFC, ht_or⟩
  refine ⟨(e, decide (G.tail e = t)), (Finset.mem_sdiff.mp heFC).left,
    fun h => (Finset.mem_sdiff.mp heFC).right (List.mem_toFinset.mpr h), ?_⟩
  dsimp only [stepSrc]
  by_cases ht_eq : G.tail e = t
  · simp only [ht_eq, decide_true, ↓reduceIte]
  · simp only [ht_eq, decide_false, Bool.false_eq_true, ↓reduceIte, ht_or.resolve_left ht_eq]

private theorem exists_closed_trail_of_even {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (heven : ∀ v : Fin n, Even (subDeg G F v)) (hne : F.Nonempty) :
    ∃ (s : Fin n) (L : List (Fin m × Bool)), L ≠ [] ∧ IsTrail G F s s L := by
  have hclose : ∀ (rem : ℕ) (s t : Fin n) (L : List (Fin m × Bool)),
      F.card - L.length = rem → L ≠ [] → IsTrail G F s t L →
      ∃ (s' : Fin n) (L' : List (Fin m × Bool)), L' ≠ [] ∧ IsTrail G F s' s' L' := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro s t L hrem hLne hL
      by_cases hst : s = t
      · exact ⟨s, L, hLne, hst ▸ hL⟩
      · rcases exists_trail_step_of_open heven hL hst with ⟨p, hpF, hpNot, hsrc⟩
        rcases isTrail_nodup_and_subset hL with ⟨hnd, hsub⟩
        have hlt : L.length < F.card := by
          have hcard : (L.map Prod.fst).toFinset.card = L.length := by
            rw [List.toFinset_card_of_nodup hnd, List.length_map]
          have hss : (L.map Prod.fst).toFinset ⊂ F :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hpNot (List.mem_toFinset.mp (h ▸ hpF))⟩
          have := Finset.card_lt_card hss
          omega
        have hlt' : F.card - (L ++ [p]).length < rem := by
          simp only [List.length_append, List.length_singleton]
          omega
        exact ih (F.card - (L ++ [p]).length) hlt'
          s (stepDst G p) (L ++ [p]) rfl
          (List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _))
          (trail_append_step hL hpF hpNot hsrc)
  rcases hne with ⟨e₀, he₀⟩
  exact hclose _ (G.tail e₀) (G.head e₀) [(e₀, true)] rfl (List.cons_ne_nil _ _)
    ⟨he₀, List.not_mem_nil, rfl, rfl⟩

/-- Every even-degree edge subset `F` admits a balanced `±1` Kirchhoff flow supported on `F`. -/
theorem exists_balanced_orient_of_even_degree {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (heven : ∀ v : Fin n, Even (subDeg G F v)) :
    ∃ φ : Fin m → ℤ, IsKirchhoffFlow G φ ∧
      (∀ e ∉ F, φ e = 0) ∧ (∀ e ∈ F, φ e = 1 ∨ φ e = -1) := by
  induction hk : F.card using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases hFe : F = ∅
    · exact ⟨fun _ => 0, fun _ => by simp only [Finset.sum_const_zero],
        fun _ _ => rfl, fun e he => absurd (hFe ▸ he) (Finset.notMem_empty e)⟩
    · rcases exists_closed_trail_of_even G F heven (Finset.ne_empty_iff_nonempty.mp hFe) with
        ⟨s, L, hLne, hL⟩
      set C := (L.map Prod.fst).toFinset
      have hCsub : C ⊆ F := (isTrail_nodup_and_subset hL).right
      have hCne : C.Nonempty := by
        cases L with
        | nil => exact absurd rfl hLne
        | cons p _ =>
          exact ⟨p.fst, List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)⟩
      have hKirC : IsKirchhoffFlow G (trailFlow L) :=
        (isKirchhoffFlow_iff_sum_sub_eq_zero G _).mpr fun v => by
          change (∑ e : Fin m, signedTerm G (trailFlow L) v e) = 0
          rw [trailFlow_balance hL v, sub_self]
      have hevenRem (v : Fin n) : Even (subDeg G (F \ C) v) := by
        have hpar := trail_even_parity hL v
        rw [trailFlow_balance hL v, sub_self, Int.cast_zero] at hpar
        change (0 : ZMod 2) = (subDeg G C v : ZMod 2) at hpar
        rcases heven v with ⟨dF, hdF⟩
        rcases ZMod.natCast_eq_zero_iff_even.mp hpar.symm with ⟨dC, hdC⟩
        have hadd := subDeg_add_sdiff G hCsub v
        exact ⟨dF - dC, by omega⟩
      have hlt : (F \ C).card < k :=
        hk ▸ Finset.card_lt_card (Finset.sdiff_ssubset hCsub hCne)
      rcases ih (F \ C).card hlt (F \ C) hevenRem rfl with ⟨φ', hKir', hzero', hpm'⟩
      rcases trailFlow_nodup hL with ⟨hzeroC, hpmC⟩
      refine ⟨fun e => trailFlow L e + φ' e, isKirchhoffFlow_add hKirC hKir',
        fun e heF => by
          dsimp only
          rw [hzeroC e (fun h => heF (hCsub (List.mem_toFinset.mpr h))),
            hzero' e (fun h => heF (Finset.mem_sdiff.mp h).left), add_zero],
        fun e heF => ?_⟩
      dsimp only
      by_cases heC : e ∈ C
      · rw [hzero' e (fun h => (Finset.mem_sdiff.mp h).right heC), add_zero]
        exact hpmC e (List.mem_toFinset.mp heC)
      · rw [hzeroC e (fun h => heC (List.mem_toFinset.mpr h)), zero_add]
        exact hpm' e (Finset.mem_sdiff.mpr ⟨heF, heC⟩)

/-! ### 3. Binary lifting and co-tree fundamental-cycle `ZMod 2` flows -/

private theorem exists_int_sign_flow_of_zmod2 {n m : ℕ} {G : FinLoopMultigraph n m}
    {ψ : Fin m → ZMod 2} (hK : IsKirchhoffFlow G ψ) :
    ∃ φ : Fin m → ℤ, IsKirchhoffFlow G φ ∧
      ∀ e : Fin m, (φ e = 0 ∨ φ e = 1 ∨ φ e = -1) ∧ (φ e = 0 ↔ ψ e = 0) := by
  let F : Finset (Fin m) := Finset.univ.filter fun e => ψ e ≠ 0
  have heven (v : Fin n) : Even (subDeg G F v) := by
    have hv := hK v
    have hsum_eq : ∀ (P : Fin m → Prop) [DecidablePred P],
        (∑ e ∈ Finset.univ.filter P, ψ e) = ((F.filter P).card : ZMod 2) := fun P _ => by
      rw [ForMathlib.sum_zmodTwo_eq_card_filter, Finset.filter_filter, Finset.filter_filter]
      simp only [and_comm]
    rw [hsum_eq, hsum_eq] at hv
    refine ZMod.natCast_eq_zero_iff_even.mp ?_
    unfold subDeg
    rw [Nat.cast_add, hv, CharTwo.add_self_eq_zero]
  rcases exists_balanced_orient_of_even_degree G F heven with ⟨φ, hKφ, hzero, hpm⟩
  refine ⟨φ, hKφ, fun e => ?_⟩
  by_cases h0 : ψ e = 0
  · have hφ0 := hzero e (fun h => (Finset.mem_filter.mp h).right h0)
    exact ⟨Or.inl hφ0, ⟨fun _ => h0, fun _ => hφ0⟩⟩
  · have hφpm := hpm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    exact ⟨Or.inr hφpm, ⟨fun h => by rcases hφpm with hp | hp <;> omega, fun h => absurd h h0⟩⟩

/-- Binary lifting from a nowhere-zero `ZMod 2 × ZMod 2` flow to a nowhere-zero integer `4`-flow. -/
theorem exists_int_four_flow_of_zmod2_prod {n m : ℕ} {G : FinLoopMultigraph n m}
    (h : HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2)) : HasNowhereZeroIntFlow G 4 := by
  rcases h with ⟨ψ, hK, hnz⟩
  rcases exists_int_sign_flow_of_zmod2
      (isKirchhoffFlow_map (AddMonoidHom.fst (ZMod 2) (ZMod 2)) hK) with ⟨φ₁, hK₁, hs₁⟩
  rcases exists_int_sign_flow_of_zmod2
      (isKirchhoffFlow_map (AddMonoidHom.snd (ZMod 2) (ZMod 2)) hK) with ⟨φ₂, hK₂, hs₂⟩
  have hbi : ∀ a b : ℤ, (a = 0 ∨ a = 1 ∨ a = -1) → (b = 0 ∨ b = 1 ∨ b = -1) →
      ¬ (a = 0 ∧ b = 0) → 1 ≤ |a + 2 * b| ∧ |a + 2 * b| + 1 ≤ (4 : ℤ) := by
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;>
      first | exact absurd ⟨rfl, rfl⟩ hne | decide
  exact ⟨fun e => φ₁ e + 2 * φ₂ e,
    isKirchhoffFlow_add hK₁ (isKirchhoffFlow_const_mul 2 hK₂), fun e =>
      hbi _ _ (hs₁ e).left (hs₂ e).left fun ⟨z1, z2⟩ =>
        hnz e (Prod.ext ((hs₁ e).right.mp z1) ((hs₂ e).right.mp z2))⟩

/-- Shorthand for the elementary abelian group `(ZMod 2)^3`. -/
abbrev Z2Cube := ZMod 2 × ZMod 2 × ZMod 2

/-- Binary lifting from a nowhere-zero `(ZMod 2)^3` flow to a nowhere-zero integer `8`-flow. -/
theorem exists_int_eight_flow_of_z2Cube {n m : ℕ} {G : FinLoopMultigraph n m}
    (h : HasNowhereZeroGroupFlow G Z2Cube) : HasNowhereZeroIntFlow G 8 := by
  rcases h with ⟨ψ, hK, hnz⟩
  let p1 : Z2Cube →+ ZMod 2 := AddMonoidHom.fst (ZMod 2) (ZMod 2 × ZMod 2)
  let p2 : Z2Cube →+ ZMod 2 :=
    (AddMonoidHom.fst (ZMod 2) (ZMod 2)).comp (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 2))
  let p3 : Z2Cube →+ ZMod 2 :=
    (AddMonoidHom.snd (ZMod 2) (ZMod 2)).comp (AddMonoidHom.snd (ZMod 2) (ZMod 2 × ZMod 2))
  rcases exists_int_sign_flow_of_zmod2 (isKirchhoffFlow_map p1 hK) with ⟨φ₁, hK₁, hs₁⟩
  rcases exists_int_sign_flow_of_zmod2 (isKirchhoffFlow_map p2 hK) with ⟨φ₂, hK₂, hs₂⟩
  rcases exists_int_sign_flow_of_zmod2 (isKirchhoffFlow_map p3 hK) with ⟨φ₃, hK₃, hs₃⟩
  have htri : ∀ (a b c : ℤ), (a = 0 ∨ a = 1 ∨ a = -1) → (b = 0 ∨ b = 1 ∨ b = -1) →
      (c = 0 ∨ c = 1 ∨ c = -1) → ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
      1 ≤ |a + 2 * b + 4 * c| ∧ |a + 2 * b + 4 * c| + 1 ≤ (8 : ℤ) := by
    rintro a b c (rfl | rfl | rfl) (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;>
      first | exact absurd ⟨rfl, rfl, rfl⟩ hne | decide
  exact ⟨fun e => φ₁ e + 2 * φ₂ e + 4 * φ₃ e,
    isKirchhoffFlow_add (isKirchhoffFlow_add hK₁ (isKirchhoffFlow_const_mul 2 hK₂))
      (isKirchhoffFlow_const_mul 4 hK₃), fun e =>
      htri _ _ _ (hs₁ e).left (hs₂ e).left (hs₃ e).left fun ⟨z1, z2, z3⟩ =>
        hnz e (Prod.ext ((hs₁ e).right.mp z1)
          (Prod.ext ((hs₂ e).right.mp z2) ((hs₃ e).right.mp z3)))⟩

private theorem natCast_ite_one_zero_zmod2 {n : ℕ} (a b : Fin n) :
    ((if a = b then 1 else 0 : ℕ) : ZMod 2) = if b = a then 1 else 0 := by
  by_cases h : b = a
  · simp only [h, ↓reduceIte, Nat.cast_one]
  · simp only [h, Ne.symm h, ↓reduceIte, Nat.cast_zero]

private theorem fundPath_deg_parity {n m : ℕ} (G : FinLoopMultigraph n m)
    (P : Finset (Fin m)) (u v : Fin n) (hfor : IsMultiForest G P) (hconn : MultiEdgeConn G P u v)
    (hmin : ∀ y ∈ P, ¬ MultiEdgeConn G (P.erase y) u v) (x : Fin n) :
    (subDeg G P x : ZMod 2) = (if x = u then (1 : ZMod 2) else 0) + (if x = v then 1 else 0) := by
  induction hk : P.card using Nat.strong_induction_on generalizing P u with
  | ind k ih =>
    by_cases huv : u = v
    · subst huv
      have hP : P = ∅ := Finset.eq_empty_of_forall_notMem fun y hy =>
        hmin y hy (multiEdgeConn_refl G (P.erase y) u)
      subst hP
      simp only [subDeg, Finset.filter_empty, Finset.card_empty, add_zero, Nat.cast_zero,
        CharTwo.add_self_eq_zero]
    · rcases exists_incident_of_conn_ne hconn huv with ⟨e₁, he₁P, hinc⟩
      have ⟨w, hends⟩ : ∃ w, (G.tail e₁ = u ∧ G.head e₁ = w) ∨ (G.tail e₁ = w ∧ G.head e₁ = u) :=
        hinc.elim (fun ht => ⟨G.head e₁, Or.inl ⟨ht, rfl⟩⟩)
          (fun hh => ⟨G.tail e₁, Or.inr ⟨rfl, hh⟩⟩)
      set P' := P.erase e₁
      have hnot_uw : ¬ MultiEdgeConn G P' u w := by
        have hacyc := isMultiForest_acyclic hfor he₁P
        rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rwa [← ht, ← hh]
        · exact fun hc => hacyc (ht.symm ▸ hh.symm ▸ multiEdgeConn_symm hc)
      have hP'_wv : MultiEdgeConn G P' w v := by
        have hins : MultiEdgeConn G (insert e₁ P') u v := by rwa [Finset.insert_erase he₁P]
        rcases (multiEdgeConn_insert_iff G P' e₁ u v).mp hins with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h0 (hmin e₁ he₁P)
        · exact hends.elim (fun ⟨_, hh⟩ => hh ▸ h2) (fun ⟨ht, _⟩ => absurd (ht ▸ h1) hnot_uw)
        · exact hends.elim (fun ⟨_, hh⟩ => absurd (hh ▸ h1) hnot_uw) (fun ⟨ht, _⟩ => ht ▸ h2)
      have hP'_min : ∀ y ∈ P', ¬ MultiEdgeConn G (P'.erase y) w v := fun y hy hc => by
        have hsub : insert e₁ (P'.erase y) ⊆ P.erase y := fun z hz => by grind
        have huw : MultiEdgeConn G (insert e₁ (P'.erase y)) u w :=
          multiEdgeConn_of_adj ⟨e₁, Finset.mem_insert_self e₁ _, hends⟩
        exact hmin y (Finset.mem_of_mem_erase hy) (multiEdgeConn_mono hsub
          (multiEdgeConn_trans huw (multiEdgeConn_mono (Finset.subset_insert e₁ _) hc)))
      have hih := ih P'.card (hk ▸ Finset.card_erase_lt_of_mem he₁P) P' w
        (isMultiForest_subset hfor (Finset.erase_subset e₁ P)) hP'_wv hP'_min rfl
      have hdeg := subDeg_insert_of_notMem G (Finset.notMem_erase e₁ P) x
      rw [Finset.insert_erase he₁P] at hdeg
      rw [hdeg, Nat.cast_add, Nat.cast_add, hih, natCast_ite_one_zero_zmod2,
        natCast_ite_one_zero_zmod2]
      have hpair : (if x = G.tail e₁ then (1 : ZMod 2) else 0) +
          (if x = G.head e₁ then 1 else 0) =
          (if x = u then (1 : ZMod 2) else 0) + (if x = w then 1 else 0) := by
        rcases hends with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [ht, hh]
        · rw [ht, hh, add_comm]
      rw [add_assoc, hpair]
      exact (by decide : ∀ a b c : ZMod 2, (a + b) + (c + a) = c + b) _ _ _

private theorem isKirchhoffFlow_indicator_zmod2 {n m : ℕ} {G : FinLoopMultigraph n m}
    {C : Finset (Fin m)} (heven : ∀ v : Fin n, (subDeg G C v : ZMod 2) = 0) :
    IsKirchhoffFlow G (fun e => if e ∈ C then (1 : ZMod 2) else 0) := fun v => by
  have hsum : ∀ (P : Fin m → Prop) [DecidablePred P],
      (∑ e ∈ Finset.univ.filter P, if e ∈ C then (1 : ZMod 2) else 0) =
        ((C.filter P).card : ZMod 2) := fun P _ => by
    rw [Finset.sum_boole, Finset.filter_filter]
    congr 2
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  rw [hsum, hsum]
  have hv := heven v
  unfold subDeg at hv
  rw [Nat.cast_add] at hv
  exact eq_of_add_eq_zero_two_torsion CharTwo.add_self_eq_zero hv

/-- For any spanning tree `S`, there is a `ZMod 2` Kirchhoff flow equal to `1` on every edge
outside `S`. -/
theorem exists_cotree_zmod2_flow {n m : ℕ} {G : FinLoopMultigraph n m}
    {S : Finset (Fin m)} (hS : IsMultiSpanningTree G S) :
    ∃ φ : Fin m → ZMod 2, IsKirchhoffFlow G φ ∧ ∀ e : Fin m, e ∉ S → φ e = 1 := by
  let cyc (e : Fin m) : Finset (Fin m) := insert e (fundPath G S (G.tail e) (G.head e))
  have hcyc_kir : ∀ e ∈ Finset.univ \ S,
      IsKirchhoffFlow G (fun x => if x ∈ cyc e then (1 : ZMod 2) else 0) := fun e he => by
    have heS := (Finset.mem_sdiff.mp he).right
    have hfp := fundPath_spec hS.left
      (multiEdgeConn_of_compCount_eq_one hS.right (G.tail e) (G.head e))
    have hfp_sub : fundPath G S (G.tail e) (G.head e) ⊆ S := Finset.filter_subset _ _
    refine isKirchhoffFlow_indicator_zmod2 fun v => ?_
    have hpar := fundPath_deg_parity G (fundPath G S (G.tail e) (G.head e)) (G.tail e) (G.head e)
      (isMultiForest_subset hS.left hfp_sub) hfp.left hfp.right v
    have hdeg := subDeg_insert_of_notMem G (fun h => heS (hfp_sub h)) v
    change subDeg G (cyc e) v = _ at hdeg
    rw [hdeg, Nat.cast_add, Nat.cast_add, hpar, natCast_ite_one_zero_zmod2,
      natCast_ite_one_zero_zmod2]
    exact (by decide : ∀ a b : ZMod 2, a + b + a + b = 0) _ _
  let φ : Fin m → ZMod 2 := fun x =>
    ∑ e ∈ Finset.univ \ S, if x ∈ cyc e then (1 : ZMod 2) else 0
  refine ⟨φ, fun v => ?_, fun x hxS => ?_⟩
  · dsimp only [φ]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ.filter (fun e => G.head e = v))]
    exact Finset.sum_congr rfl fun e he => hcyc_kir e he v
  · dsimp only [φ]
    rw [Finset.sum_eq_single x]
    · simp only [cyc, Finset.mem_insert_self, ↓reduceIte]
    · intro e _ hne
      have hnot : x ∉ cyc e := by
        simp only [cyc, Finset.mem_insert, not_or]
        exact ⟨Ne.symm hne, fun h => hxS (Finset.filter_subset _ _ h)⟩
      simp only [hnot, ↓reduceIte]
    · exact fun h => absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩) h

/-! ### 4. Regular bipartite Hall matching peeling and cubic `3`-coloring helpers -/

private theorem card_biUnion_filter_const {n m : ℕ} (E : Finset (Fin m))
    (g : Fin m → Fin n) (U : Finset (Fin n)) (r : ℕ)
    (hdeg : ∀ u ∈ U, (E.filter fun e => g e = u).card = r) :
    (U.biUnion fun u => E.filter fun e => g e = u).card = U.card * r := by
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun u hu => hdeg u hu, Finset.sum_const, smul_eq_mul]
  · exact fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).right.symm.trans (Finset.mem_filter.mp h2).right)

/-- Peels a single perfect matching from an `r`-regular directed bipartite multigraph (`r ≥ 1`)
using Hall's marriage theorem. -/
theorem hall_peel_matching {n m : ℕ} (G : FinLoopMultigraph n m)
    (E : Finset (Fin m)) (S T : Finset (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (hE_src : ∀ e ∈ E, G.tail e ∈ S) (hE_dst : ∀ e ∈ E, G.head e ∈ T)
    (hout : ∀ v ∈ S, (E.filter fun e => G.tail e = v).card = r)
    (hin : ∀ w ∈ T, (E.filter fun e => G.head e = w).card = r) :
    ∃ M ⊆ E,
      (∀ v ∈ S, (M.filter fun e => G.tail e = v).card = 1) ∧
      (∀ w ∈ T, (M.filter fun e => G.head e = w).card = 1) := by
  have hfiber (g : Fin m → Fin n) (U : Finset (Fin n))
      (hmem : ∀ e ∈ E, g e ∈ U) (hdeg : ∀ u ∈ U, (E.filter fun e => g e = u).card = r) :
      E.card = U.card * r := by
    have hunion : U.biUnion (fun u => E.filter fun e => g e = u) = E := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, heE, _⟩ => heE, fun heE => ⟨g e, hmem e heE, heE, rfl⟩⟩
    rw [← hunion, card_biUnion_filter_const E g U r hdeg]
  have hST_card : S.card = T.card := Nat.eq_of_mul_eq_mul_right hr
    ((hfiber G.tail S hE_src hout).symm.trans (hfiber G.head T hE_dst hin))
  let nbr : {v : Fin n // v ∈ S} → Finset (Fin n) :=
    fun v => (E.filter fun e => G.tail e = v.val).image G.head
  have hhall (A : Finset {v : Fin n // v ∈ S}) : A.card ≤ (A.biUnion nbr).card := by
    let Av := A.image Subtype.val
    let EA := Av.biUnion fun v => E.filter fun e => G.tail e = v
    have hAv_sub : Av ⊆ S := fun _ hv => by
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact x.property
    have hN_sub : A.biUnion nbr ⊆ T := fun _ hw => by
      simp only [Finset.mem_biUnion, nbr, Finset.mem_image, Finset.mem_filter] at hw
      rcases hw with ⟨_, _, e, ⟨heE, _⟩, rfl⟩
      exact hE_dst e heE
    have hEA_sub : EA ⊆ (A.biUnion nbr).biUnion fun w => E.filter fun e => G.head e = w := by
      intro e he
      simp only [EA, Av, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, nbr] at he ⊢
      rcases he with ⟨_, ⟨x, hxA, rfl⟩, heE, ht⟩
      exact ⟨G.head e, ⟨x, hxA, e, ⟨heE, ht⟩, rfl⟩, heE, rfl⟩
    have hEA_card : EA.card = A.card * r := by
      rw [card_biUnion_filter_const E G.tail Av r (fun v hv => hout v (hAv_sub hv)),
        Finset.card_image_of_injective A Subtype.val_injective]
    exact Nat.le_of_mul_le_mul_right (hEA_card ▸ (Finset.card_le_card hEA_sub).trans_eq
      (card_biUnion_filter_const E G.head (A.biUnion nbr) r (fun w hw => hin w (hN_sub hw)))) hr
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hhall with ⟨f, hfinj, hfnbr⟩
  have hf_img : (Finset.univ : Finset {v : Fin n // v ∈ S}).image f = T :=
    Finset.eq_of_subset_of_card_le
      (fun _ hw => by
        rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩
        rcases Finset.mem_image.mp (hfnbr v) with ⟨e, he, hEq⟩
        exact hEq ▸ hE_dst e (Finset.mem_filter.mp he).left)
      (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe, hST_card])
  have hcands_ne (v : {v : Fin n // v ∈ S}) :
      (E.filter fun e => G.tail e = v.val ∧ G.head e = f v).Nonempty := by
    rcases Finset.mem_image.mp (hfnbr v) with ⟨e, he, hEq⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).left,
      (Finset.mem_filter.mp he).right, hEq⟩⟩
  let pick (v : {v : Fin n // v ∈ S}) : Fin m :=
    (E.filter fun e => G.tail e = v.val ∧ G.head e = f v).min' (hcands_ne v)
  have hpick (v : {v : Fin n // v ∈ S}) :
      pick v ∈ E ∧ G.tail (pick v) = v.val ∧ G.head (pick v) = f v := by
    simpa only [Finset.mem_filter] using Finset.min'_mem _ (hcands_ne v)
  let M : Finset (Fin m) := (Finset.univ : Finset {v : Fin n // v ∈ S}).image pick
  have hcard_one (g : Fin m → Fin n) (x₀ : {v : Fin n // v ∈ S}) (w : Fin n)
      (hx₀ : g (pick x₀) = w) (huniq : ∀ x, g (pick x) = w → x = x₀) :
      (M.filter fun e => g e = w).card = 1 :=
    Finset.card_eq_one.mpr ⟨pick x₀, by
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, M, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨⟨x, hx⟩, hg⟩ => hx ▸ congrArg pick (huniq x (hx ▸ hg)),
        fun h => h ▸ ⟨⟨x₀, rfl⟩, hx₀⟩⟩⟩
  refine ⟨M, fun _ he => by
      rcases Finset.mem_image.mp he with ⟨v, _, rfl⟩
      exact (hpick v).left,
    fun v hvS => hcard_one G.tail ⟨v, hvS⟩ v (hpick ⟨v, hvS⟩).right.left
      (fun x hx => Subtype.ext ((hpick x).right.left.symm.trans hx)),
    fun w hwT => ?_⟩
  rcases Finset.mem_image.mp (hf_img.symm ▸ hwT) with ⟨v₀, _, hv₀⟩
  exact hcard_one G.head v₀ w ((hpick v₀).right.right.trans hv₀)
    (fun x hx => hfinj ((hpick x).right.right.symm.trans (hx.trans hv₀.symm)))

/-- Bijection between `Fin 3` colors and the three nonzero elements of `ZMod 2 × ZMod 2`. -/
@[expose] def colorToV4 : Fin 3 → ZMod 2 × ZMod 2
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (1, 1)

/-- Two edges both incident to vertex `v` share an endpoint. -/
theorem multiEdge_share_vertex {n m : ℕ} {G : FinLoopMultigraph n m}
    {e₁ e₂ : Fin m} {v : Fin n}
    (h1 : G.tail e₁ = v ∨ G.head e₁ = v) (h2 : G.tail e₂ = v ∨ G.head e₂ = v) :
    G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
      G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂ := by
  grind

private theorem loopless_inc_partition {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (v : Fin n) :
    Disjoint (Finset.univ.filter fun e => G.tail e = v)
        (Finset.univ.filter fun e => G.head e = v) ∧
      (Finset.univ.filter fun e => G.tail e = v) ∪ (Finset.univ.filter fun e => G.head e = v) =
        Finset.univ.filter fun e => G.tail e = v ∨ G.head e = v :=
  ⟨Finset.disjoint_left.mpr fun e h1 h2 =>
      hloop e ((Finset.mem_filter.mp h1).right.trans (Finset.mem_filter.mp h2).right.symm),
   by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]⟩

/-- In a properly `3`-edge-colored loopless cubic multigraph, the `3` incident edges at `v` receive
all `3` colors bijectively. -/
theorem cubic_incident_color_bij {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (hreg : ∀ v : Fin n, multiVertDegree G v = 3)
    {col : Fin m → Fin 3}
    (hcol : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
      (G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
        G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂) → col e₁ ≠ col e₂)
    (v : Fin n) :
    let incSet := Finset.univ.filter fun e : Fin m => G.tail e = v ∨ G.head e = v
    Set.InjOn col (incSet : Set (Fin m)) ∧ incSet.image col = Finset.univ := by
  dsimp only
  rcases loopless_inc_partition hloop v with ⟨hdisj, hunion⟩
  have hcard : (Finset.univ.filter fun e : Fin m => G.tail e = v ∨ G.head e = v).card = 3 := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
    exact hreg v
  have hinj : Set.InjOn col
      ((Finset.univ.filter fun e : Fin m => G.tail e = v ∨ G.head e = v) : Set (Fin m)) :=
    fun e₁ h1 e₂ h2 hEq => by_contra fun hne =>
      hcol e₁ e₂ hne (multiEdge_share_vertex (Finset.mem_filter.mp h1).right
        (Finset.mem_filter.mp h2).right) hEq
  exact ⟨hinj, Finset.eq_univ_of_card _
    (by rw [Finset.card_image_of_injOn hinj, hcard, Fintype.card_fin])⟩

/-- Converting a proper `3`-edge-coloring of a loopless cubic multigraph into a nowhere-zero
`ZMod 2 × ZMod 2` flow via `colorToV4`. -/
theorem colorToV4_flow_of_cubic_coloring {n m : ℕ} {G : FinLoopMultigraph n m}
    (hloop : IsLooplessMulti G) (hreg : ∀ v : Fin n, multiVertDegree G v = 3)
    {col : Fin m → Fin 3}
    (hcol : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
      (G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
        G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂) → col e₁ ≠ col e₂) :
    IsNowhereZeroGroupFlow G (fun e => colorToV4 (col e)) := by
  refine ⟨fun v => ?_, fun e => (by decide : ∀ c : Fin 3, colorToV4 c ≠ 0) (col e)⟩
  rcases loopless_inc_partition hloop v with ⟨hdisj, hunion⟩
  rcases cubic_incident_color_bij hloop hreg hcol v with ⟨hinj, himg⟩
  have hsum0 : (∑ e ∈ Finset.univ.filter fun e => G.tail e = v, colorToV4 (col e)) +
      (∑ e ∈ Finset.univ.filter fun e => G.head e = v, colorToV4 (col e)) = 0 := by
    rw [← Finset.sum_union hdisj, hunion, ← Finset.sum_image hinj, himg]
    decide
  exact eq_of_add_eq_zero_two_torsion (by decide) hsum0

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors.Internal
