/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Multigraph

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Connectivity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Internal.Flows
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.TaitAndTwoFactors
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.JaegerFlowsVeblenTaitAndPetersenTwoFactors.Veblen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Petersen's Snark and Nowhere-Zero Flow Sharpness

Constructs the `10`-vertex, `15`-edge Petersen snark (`petersenSnarkMulti`) with its explicit
nowhere-zero integer `5`-flow (`petersenFiveFlow`), and proves exact flow sharpness: loopless,
cubic, `3`-edge-connected, bridgeless, admitting no `2`-, `3`-, or `4`-flow (and no proper
`3`-edge-coloring), yet admitting a nowhere-zero `5`-flow (J. Petersen, 1898).

## Main definitions

* `petersenSnarkMulti`: the `10`-vertex, `15`-edge Petersen snark multigraph.
* `petersenFiveFlow`: explicit nowhere-zero integer `5`-flow on `petersenSnarkMulti`.

## Main results

* `petersenSnarkMulti_flow_sharpness`: the Petersen snark is loopless, cubic, `3`-edge-connected,
  bridgeless, admits no `2`-, `3`-, or `4`-flow or `3`-edge-coloring, and admits `petersenFiveFlow`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

open scoped BigOperators
open Internal

/-- The Petersen snark on `10` vertices and `15` edges (outer `5`-cycle `0..4`, spokes `5..9`,
inner pentagram `10..14`). -/
@[expose] def petersenSnarkMulti : FinLoopMultigraph 10 15 where
  tail
    | ⟨0, _⟩ | ⟨5, _⟩ => 0
    | ⟨1, _⟩ | ⟨6, _⟩ => 1
    | ⟨2, _⟩ | ⟨7, _⟩ => 2
    | ⟨3, _⟩ | ⟨8, _⟩ => 3
    | ⟨4, _⟩ | ⟨9, _⟩ => 4
    | ⟨10, _⟩ => 5
    | ⟨11, _⟩ => 6
    | ⟨12, _⟩ => 7
    | ⟨13, _⟩ => 8
    | ⟨14, _⟩ => 9
  head
    | ⟨4, _⟩ => 0
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 4
    | ⟨5, _⟩ | ⟨13, _⟩ => 5
    | ⟨6, _⟩ | ⟨14, _⟩ => 6
    | ⟨7, _⟩ | ⟨10, _⟩ => 7
    | ⟨8, _⟩ | ⟨11, _⟩ => 8
    | ⟨9, _⟩ | ⟨12, _⟩ => 9

/-- Explicit nowhere-zero integer `5`-flow on `petersenSnarkMulti`. -/
@[expose] def petersenFiveFlow : Fin 15 → ℤ
  | ⟨0, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => 2
  | ⟨1, _⟩ | ⟨6, _⟩ | ⟨8, _⟩ | ⟨10, _⟩ => 1
  | ⟨2, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨7, _⟩ | ⟨9, _⟩ | ⟨11, _⟩ => -2
  | ⟨12, _⟩ | ⟨13, _⟩ => -1
  | ⟨14, _⟩ => -3

private def petersenNbr : Fin 10 → Finset (Fin 10)
  | ⟨0, _⟩ => {1, 4, 5}
  | ⟨1, _⟩ => {0, 2, 6}
  | ⟨2, _⟩ => {1, 3, 7}
  | ⟨3, _⟩ => {2, 4, 8}
  | ⟨4, _⟩ => {3, 0, 9}
  | ⟨5, _⟩ => {0, 7, 8}
  | ⟨6, _⟩ => {1, 8, 9}
  | ⟨7, _⟩ => {2, 9, 5}
  | ⟨8, _⟩ => {3, 5, 6}
  | ⟨9, _⟩ => {4, 6, 7}

private theorem petersen_loopless : IsLooplessMulti petersenSnarkMulti := by decide

private theorem petersen_deg_three : ∀ v : Fin 10, multiVertDegree petersenSnarkMulti v = 3 := by
  decide

private theorem petersen_cut_eq_sum_sdiff (S : Finset (Fin 10)) :
    cutMultiEdgeCount petersenSnarkMulti S = ∑ v ∈ S, (petersenNbr v \ S).card := by
  set G := petersenSnarkMulti
  have h1 : ∀ e, G.head e ∈ petersenNbr (G.tail e) ∧ G.tail e ∈ petersenNbr (G.head e) := by decide
  have h2 : ∀ e₁ e₂, (G.tail e₁ = G.tail e₂ ∧ G.head e₁ = G.head e₂) ∨
      (G.tail e₁ = G.head e₂ ∧ G.head e₁ = G.tail e₂) → e₁ = e₂ := by decide
  have h3 : ∀ v u, u ∈ petersenNbr v →
      ∃ e, (G.tail e = v ∧ G.head e = u) ∨ (G.tail e = u ∧ G.head e = v) := by decide
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun e _ => if G.tail e ∈ S then ⟨G.tail e, G.head e⟩
    else ⟨G.head e, G.tail e⟩) (fun e he => by
      rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [ht, hh, h1 e])
    (fun e₁ h₁ e₂ h₂ heq => by
      rcases (Finset.mem_filter.mp h₁).2 with ⟨ht₁, hh₁⟩ | ⟨hh₁, ht₁⟩ <;>
        rcases (Finset.mem_filter.mp h₂).2 with ⟨ht₂, hh₂⟩ | ⟨hh₂, ht₂⟩ <;>
        simp only [ht₁, hh₁, ht₂, hh₂, ↓reduceIte, Sigma.mk.inj_iff, heq_eq_eq] at heq <;>
        exact h2 e₁ e₂ (by tauto))
    (fun ⟨v, u⟩ hp => by
      have ⟨hv, huS⟩ := Finset.mem_sigma.mp hp
      have ⟨hu, hunS⟩ := Finset.mem_sdiff.mp huS
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h3 v u hu
      · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hv, hunS⟩⟩, by simp [hv]⟩
      · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hunS, hv⟩⟩, by simp [hunS]⟩)

private theorem petersen_cut_ge_three_of_le_five (S : Finset (Fin 10)) (hS1 : 1 ≤ S.card)
    (hS5 : S.card ≤ 5) : 3 ≤ cutMultiEdgeCount petersenSnarkMulti S := by
  have hprop : (∀ v : Fin 10, v ∉ petersenNbr v) ∧ (∀ v : Fin 10, (petersenNbr v).card = 3) ∧
      (∀ u v : Fin 10, u ∈ petersenNbr v → v ∈ petersenNbr u) ∧
      (∀ u v : Fin 10, v ∈ petersenNbr u → Disjoint (petersenNbr u) (petersenNbr v)) ∧
      (∀ u v : Fin 10, u ≠ v → (petersenNbr u ∩ petersenNbr v).card ≤ 1) := by decide
  obtain ⟨hno_self, hdeg, hsym, hno_tri, hcommon⟩ := hprop
  have hcut : cutMultiEdgeCount petersenSnarkMulti S + ∑ v ∈ S, (petersenNbr v ∩ S).card =
      3 * S.card := by
    rw [petersen_cut_eq_sum_sdiff, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun v _ => (Finset.card_sdiff_add_card_inter ..).trans (hdeg v),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  by_cases hS2 : S.card ≤ 2
  · have hle := Finset.sum_le_card_nsmul S (fun v => (petersenNbr v ∩ S).card) (S.card - 1)
      fun v hv => Nat.le_sub_one_of_lt <| Finset.card_lt_card
        ⟨Finset.inter_subset_right, fun h => hno_self v (Finset.mem_inter.mp (h hv)).1⟩
    have : S.card * (S.card - 1) ≤ 2 * (S.card - 1) := Nat.mul_le_mul_right _ hS2
    simp only [smul_eq_mul] at hle
    omega
  by_cases hall2 : ∀ v ∈ S, (petersenNbr v ∩ S).card ≤ 2
  · have hle := Finset.sum_le_card_nsmul S (fun v => (petersenNbr v ∩ S).card) 2 hall2
    simp only [smul_eq_mul] at hle
    omega
  push Not at hall2
  rcases hall2 with ⟨v, hvS, hv3⟩
  have hsub_nbr : petersenNbr v ⊆ S :=
    (Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := petersenNbr v) (s₂ := S))
      (hdeg v ▸ Nat.succ_le_of_lt hv3)) ▸ Finset.inter_subset_right
  set T := insert v (petersenNbr v)
  have hTsub : T ⊆ S := Finset.insert_subset hvS hsub_nbr
  have hTcard : T.card = 4 := by rw [Finset.card_insert_of_notMem (hno_self v), hdeg v]
  have hRem : (S \ T).card = S.card - 4 := by rw [Finset.card_sdiff_of_subset hTsub, hTcard]
  have hsplit := Finset.sum_union (f := fun x => (petersenNbr x ∩ S).card)
    (Finset.disjoint_sdiff : Disjoint T (S \ T))
  rw [Finset.union_sdiff_of_subset hTsub, Finset.sum_insert (hno_self v),
    Finset.inter_eq_left.mpr hsub_nbr, hdeg v] at hsplit
  have hsum_u := Finset.sum_le_card_nsmul (petersenNbr v) (fun u => (petersenNbr u ∩ S).card)
    ((S \ T).card + 1) fun u hu =>
      (Finset.card_le_card (t := insert v (S \ T)) fun z hz => by
        have hdis := Finset.disjoint_left.mp (hno_tri v u hu)
        grind).trans (Finset.card_insert_le v (S \ T))
  have hsum_w := Finset.sum_le_card_nsmul (S \ T) (fun w => (petersenNbr w ∩ S).card) 1
    fun w hw => (Finset.card_le_card fun z hz => by
      have hzw := (Finset.mem_inter.mp hz).1
      have hzv_ne : z ≠ v := fun h =>
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem (hsym v w (h ▸ hzw)))
      have hzT : z ∈ T := by_contra fun hznotT => hno_self w <|
        (Finset.card_le_one.mp (by omega : (S \ T).card ≤ 1)
          z (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2, hznotT⟩) w hw) ▸ hzw
      exact Finset.mem_inter.mpr ⟨(Finset.mem_insert.mp hzT).resolve_left hzv_ne, hzw⟩).trans
      (hcommon v w fun h => (Finset.mem_sdiff.mp hw).2 (h.symm ▸ Finset.mem_insert_self v _))
  simp only [smul_eq_mul, hdeg v, mul_one] at hsum_u hsum_w
  have hS4 : 4 ≤ S.card := hTcard ▸ Finset.card_le_card hTsub
  omega

private theorem petersen_isMultiKEdgeConn_three : IsMultiKEdgeConn petersenSnarkMulti 3 := by
  intro S hSne hSuniv
  by_cases hle5 : S.card ≤ 5
  · exact petersen_cut_ge_three_of_le_five S (Finset.card_pos.mpr hSne) hle5
  · have hSc_ne : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.mpr fun h =>
      hSuniv (Finset.eq_univ_iff_forall.mpr fun v => h (Finset.mem_univ v))
    have hSc_card : (Finset.univ \ S).card = 10 - S.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
    rw [← cutMultiEdgeCount_sdiff_univ petersenSnarkMulti S]
    exact petersen_cut_ge_three_of_le_five (Finset.univ \ S) (Finset.card_pos.mpr hSc_ne) (by omega)

private theorem petersen_spoke_inc : ∀ (ring : Fin 2) (k a : Fin 5),
    (petersenSnarkMulti.tail ⟨k.val + 5, by omega⟩ = ⟨a.val + 5 * ring.val, by omega⟩ ∨
      petersenSnarkMulti.head ⟨k.val + 5, by omega⟩ = ⟨a.val + 5 * ring.val, by omega⟩) ↔
    k = a := by decide

private theorem petersen_ring_adj : ∀ (ring : Fin 2) (a : Fin 5) (e' : Fin 15),
    e' ≠ ⟨a.val + 5, by omega⟩ →
    (petersenSnarkMulti.tail e' = ⟨a.val + 5 * ring.val, by omega⟩ ∨
      petersenSnarkMulti.head e' = ⟨a.val + 5 * ring.val, by omega⟩) →
    ∃ k : Fin 5, k ≠ a ∧
      ((a.val + (ring.val + 1)) % 5 = k.val ∨ (k.val + (ring.val + 1)) % 5 = a.val) ∧
      (petersenSnarkMulti.tail e' = ⟨k.val + 5 * ring.val, by omega⟩ ∨
        petersenSnarkMulti.head e' = ⟨k.val + 5 * ring.val, by omega⟩) := by decide

private theorem petersen_not_three_flow : ¬ HasNowhereZeroIntFlow petersenSnarkMulti 3 := by
  rintro ⟨φ, hK, hbd⟩
  let R : Finset (Fin 15) := Finset.univ.filter fun e => (φ e : ZMod 3) = 2
  let G' : FinLoopMultigraph 10 15 := flipEdgeOrient petersenSnarkMulti R
  let φ' : Fin 15 → ℤ := fun e => if e ∈ R then -φ e else φ e
  have hK' : IsKirchhoffFlow G' φ' := isKirchhoffFlow_flipEdgeOrient hK
  have hmod3 (e : Fin 15) : (φ' e : ZMod 3) = 1 := by
    have h1 := (hbd e).1
    have hbd2 := (hbd e).2
    have h2 := abs_le.mp (by omega : |φ e| ≤ 2)
    have hne0 : φ e ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at h1
      omega
    have hvals : φ e = 1 ∨ φ e = 2 ∨ φ e = -1 ∨ φ e = -2 := by omega
    dsimp only [φ', R]
    rcases hvals with h | h | h | h <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h] <;> decide
  have hsrc_or_sink (v : Fin 10) :
      ((Finset.univ.filter fun e => G'.tail e = v).card = 3 ∧
        (Finset.univ.filter fun e => G'.head e = v).card = 0) ∨
      ((Finset.univ.filter fun e => G'.tail e = v).card = 0 ∧
        (Finset.univ.filter fun e => G'.head e = v).card = 3) := by
    have hKv := congrArg (Int.castRingHom (ZMod 3)) (hK' v)
    simp only [map_sum, Int.coe_castRingHom, hmod3, Finset.sum_const, nsmul_eq_mul, mul_one] at hKv
    have hd : (Finset.univ.filter fun e => G'.tail e = v).card +
        (Finset.univ.filter fun e => G'.head e = v).card = 3 :=
      (subDeg_flipEdgeOrient petersenSnarkMulti R Finset.univ v).trans (petersen_deg_three v)
    have hEq_mod : (Finset.univ.filter fun e => G'.tail e = v).card % 3 =
        (Finset.univ.filter fun e => G'.head e = v).card % 3 := by
      rw [← ZMod.val_natCast (n := 3), ← ZMod.val_natCast (n := 3), hKv]
    omega
  let Q (v : Fin 10) : Prop := (Finset.univ.filter fun x => G'.tail x = v).card = 3
  have hP (e : Fin 15) : Q (petersenSnarkMulti.tail e) ↔ ¬ Q (petersenSnarkMulti.head e) := by
    have hgt : Q (G'.tail e) := by
      have hpos : 0 < (Finset.univ.filter fun x => G'.tail x = G'.tail e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rcases hsrc_or_sink (G'.tail e) with ⟨h3, _⟩ | ⟨h0, _⟩ <;> [exact h3; omega]
    have hnh : ¬ Q (G'.head e) := by
      have hpos : 0 < (Finset.univ.filter fun x => G'.head x = G'.head e).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      rcases hsrc_or_sink (G'.head e) with ⟨_, h0⟩ | ⟨h0, _⟩ <;> [omega; exact fun h => by omega]
    by_cases he : e ∈ R <;> simp only [G', flipEdgeOrient, he, ↓reduceIte] at hgt hnh
    · exact ⟨fun h => absurd h hnh, fun h => absurd hgt h⟩
    · exact ⟨fun _ => hnh, fun _ => hgt⟩
  have hodd : ∀ P₀ P₁ P₂ P₃ P₄ : Prop, (P₀ ↔ ¬ P₁) → (P₁ ↔ ¬ P₂) → (P₂ ↔ ¬ P₃) →
      (P₃ ↔ ¬ P₄) → (P₄ ↔ ¬ P₀) → False := by tauto
  exact hodd (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) (hP 0) (hP 1) (hP 2) (hP 3) (hP 4)

private theorem petersen_not_three_edge_colorable :
    ¬ IsProperMultiEdgeColorable petersenSnarkMulti 3 := by
  rintro ⟨col, hcol⟩
  have hflow := colorToV4_flow_of_cubic_coloring petersen_loopless petersen_deg_three hcol
  let S : Finset (Fin 10) := {0, 1, 2, 3, 4}
  have hcut := kirchhoff_cut_sum hflow.left S
  have hL : (Finset.univ.filter fun e : Fin 15 =>
      petersenSnarkMulti.tail e ∈ S ∧ petersenSnarkMulti.head e ∉ S) = {5, 6, 7, 8, 9} := by decide
  have hR : (Finset.univ.filter fun e : Fin 15 =>
      petersenSnarkMulti.tail e ∉ S ∧ petersenSnarkMulti.head e ∈ S) = ∅ := by decide
  rw [hL, hR, Finset.sum_empty] at hcut
  let s : Fin 5 → Fin 3 := fun i => col ⟨i.val + 5, by omega⟩
  have hsum5 : (∑ i : Fin 5, colorToV4 (s i)) = 0 := by
    rw [Fin.sum_univ_five]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, add_assoc, s] at hcut ⊢
    exact hcut
  let cnt (c : Fin 3) : ℕ := (Finset.univ.filter fun k : Fin 5 => s k = c).card
  have hcnt_sum : cnt 0 + cnt 1 + cnt 2 = 5 := by
    simpa only [cnt, Fin.sum_univ_three, Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin 5)) Finset.univ s
  have hcomp (p : ZMod 2 × ZMod 2 →+ ZMod 2) (a : Fin 3)
      (hp : ∀ z : Fin 3, p (colorToV4 z) = (if z = a then 1 else 0) + (if z = 2 then 1 else 0)) :
      2 ∣ cnt a + cnt 2 := by
    have h0 : (∑ i : Fin 5, p (colorToV4 (s i))) = 0 := by rw [← map_sum, hsum5, map_zero]
    simp only [hp, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      mul_one, mul_zero, add_zero, ← Nat.cast_add] at h0
    exact (ZMod.natCast_eq_zero_iff (cnt a + cnt 2) 2).mp h0
  obtain ⟨a, ha⟩ := hcomp (AddMonoidHom.fst _ _) 0 (fun z => by fin_cases z <;> decide)
  obtain ⟨b, hb⟩ := hcomp (AddMonoidHom.snd _ _) 1 (fun z => by fin_cases z <;> decide)
  obtain ⟨c, hcnt_c⟩ : ∃ c : Fin 3, cnt c = 3 :=
    if h0 : cnt 0 = 3 then ⟨0, h0⟩ else if h1 : cnt 1 = 3 then ⟨1, h1⟩ else ⟨2, by omega⟩
  have hrem_card : (Finset.univ.filter fun k : Fin 5 => s k ≠ c).card = 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (s · = c))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact Nat.add_left_cancel (h.trans (by rw [hcnt_c] : 5 = cnt c + 2))
  rcases Finset.card_eq_two.mp hrem_card with ⟨i, j, _, hrem_eq⟩
  have hspoke_iff (k : Fin 5) : s k ≠ c ↔ k = i ∨ k = j := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using Finset.ext_iff.mp hrem_eq k
  have hring (ring : Fin 2) :
      (i.val + (ring.val + 1)) % 5 = j.val ∨ (j.val + (ring.val + 1)) % 5 = i.val := by
    have himg := (cubic_incident_color_bij petersen_loopless petersen_deg_three hcol
      ⟨i.val + 5 * ring.val, by omega⟩).right
    rcases Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ c) with ⟨e, he, he_col⟩
    have he_inc := (Finset.mem_filter.mp he).right
    have he_ne : e ≠ ⟨i.val + 5, by omega⟩ := fun h =>
      (hspoke_iff i).mpr (Or.inl rfl) ((congrArg col h.symm).trans he_col)
    rcases petersen_ring_adj ring i e he_ne he_inc with ⟨k, hki, hadj, hk_inc⟩
    have hsk_ne : s k ≠ c := fun hsk =>
      hcol e ⟨k.val + 5, by omega⟩
        (fun h => hki ((petersen_spoke_inc ring k i).mp (h ▸ he_inc)))
        (multiEdge_share_vertex hk_inc ((petersen_spoke_inc ring k k).mpr rfl))
        (he_col.trans hsk.symm)
    have hkj : k = j := ((hspoke_iff k).mp hsk_ne).resolve_left hki
    rwa [← hkj]
  exact (by decide : ∀ a b : Fin 5,
    ((a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val) →
    ((a.val + 2) % 5 = b.val ∨ (b.val + 2) % 5 = a.val) → False) i j (hring 0) (hring 1)

/-- J. Petersen's snark (1898): loopless, cubic, `3`-edge-connected, bridgeless, admits no
nowhere-zero `2`-, `3`-, or `4`-flow (and no `3`-edge-coloring), and admits an explicit `5`-flow. -/
theorem petersenSnarkMulti_flow_sharpness :
    IsLooplessMulti petersenSnarkMulti ∧
      (∀ v : Fin 10, multiVertDegree petersenSnarkMulti v = 3) ∧
      IsMultiKEdgeConn petersenSnarkMulti 3 ∧
      IsBridgelessMulti petersenSnarkMulti ∧
      ¬ HasNowhereZeroIntFlow petersenSnarkMulti 2 ∧
      ¬ HasNowhereZeroIntFlow petersenSnarkMulti 3 ∧
      ¬ HasNowhereZeroIntFlow petersenSnarkMulti 4 ∧
      ¬ IsProperMultiEdgeColorable petersenSnarkMulti 3 ∧
      IsNowhereZeroIntFlow petersenSnarkMulti 5 petersenFiveFlow := by
  have hbr : IsBridgelessMulti petersenSnarkMulti :=
    (isBridgelessMulti_iff_cut_ne_one petersenSnarkMulti).mpr fun S h1 => by
      by_cases hSe : S = ∅
      · exact absurd (hSe ▸ h1) (by decide)
      · by_cases hSu : S = Finset.univ
        · exact absurd (hSu ▸ h1) (by decide)
        · have := petersen_isMultiKEdgeConn_three S (Finset.ne_empty_iff_nonempty.mp hSe) hSu
          omega
  have hno2 : ¬ HasNowhereZeroIntFlow petersenSnarkMulti 2 := fun h2 => by
    rcases (veblen_two_flow_iff_even_degree petersenSnarkMulti).left.mp h2 0 with ⟨d, hd⟩
    rw [petersen_deg_three 0] at hd
    omega
  have hno4 : ¬ HasNowhereZeroIntFlow petersenSnarkMulti 4 := fun h4 =>
    petersen_not_three_edge_colorable
      ((tait_cubic_four_flow_iff_three_edge_colorable petersenSnarkMulti
        petersen_loopless petersen_deg_three).mp h4)
  have h5 : IsNowhereZeroIntFlow petersenSnarkMulti 5 petersenFiveFlow :=
    ⟨fun v => by fin_cases v <;> decide, fun e => by fin_cases e <;> decide⟩
  exact ⟨petersen_loopless, petersen_deg_three, petersen_isMultiKEdgeConn_three, hbr, hno2,
    petersen_not_three_flow, hno4, petersen_not_three_edge_colorable, h5⟩

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors
