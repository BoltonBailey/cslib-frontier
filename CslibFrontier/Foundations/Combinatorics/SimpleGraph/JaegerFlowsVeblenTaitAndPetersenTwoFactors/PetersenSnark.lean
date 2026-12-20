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

private def petersenCut10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℕ :=
  (if b0 != b1 then 1 else 0) + ((if b1 != b2 then 1 else 0) + ((if b2 != b3 then 1 else 0) +
  ((if b3 != b4 then 1 else 0) + ((if b4 != b0 then 1 else 0) + ((if b0 != b5 then 1 else 0) +
  ((if b1 != b6 then 1 else 0) + ((if b2 != b7 then 1 else 0) + ((if b3 != b8 then 1 else 0) +
  ((if b4 != b9 then 1 else 0) + ((if b5 != b7 then 1 else 0) + ((if b6 != b8 then 1 else 0) +
  ((if b7 != b9 then 1 else 0) + ((if b8 != b5 then 1 else 0) +
  (if b9 != b6 then 1 else 0))))))))))))))

private theorem petersen_loopless : IsLooplessMulti petersenSnarkMulti := by decide

private theorem petersen_deg_three : ∀ v : Fin 10, multiVertDegree petersenSnarkMulti v = 3 := by
  decide

private theorem petersen_isMultiKEdgeConn_three : IsMultiKEdgeConn petersenSnarkMulti 3 := by
  intro S hSne hSuniv
  let f (i : Fin 10) : Bool := decide (i ∈ S)
  have hxor {p q : Prop} [Decidable p] [Decidable q] :
      (p ∧ ¬ q ∨ ¬ p ∧ q) ↔ (decide p != decide q) = true := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  have hcut : cutMultiEdgeCount petersenSnarkMulti S =
      petersenCut10 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) := by
    rw [cutMultiEdgeCount, cutMultiEdgeSet, Finset.card_filter,
      show (Finset.univ : Finset (Fin 15)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} by
        decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, petersenSnarkMulti, petersenCut10, f, hxor]
  have hne : (f 0 || f 1 || f 2 || f 3 || f 4 || f 5 || f 6 || f 7 || f 8 || f 9) = true := by
    obtain ⟨v, hv⟩ := hSne
    match v with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [f, hv]
  have hnu : (f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9) = false := by
    obtain ⟨v, hv⟩ := not_forall.mp fun h => hSuniv (Finset.eq_univ_iff_forall.mpr h)
    match v with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [f, hv]
  exact hcut ▸ (by decide : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (b0 || b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8 || b9) = true →
    (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9) = false →
    3 ≤ petersenCut10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9) _ _ _ _ _ _ _ _ _ _ hne hnu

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
  let ψ (e : Fin 15) : ZMod 3 := (φ e : ZMod 3)
  have hnz (e : Fin 15) : ψ e ≠ 0 := by
    have ⟨h1, h2⟩ := hbd e
    have hvals : φ e = 1 ∨ φ e = 2 ∨ φ e = -1 ∨ φ e = -2 := by
      rcases abs_cases (φ e) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    rcases hvals with h | h | h | h <;> simp only [ψ, h] <;> decide
  have hinc : ∀ j : Fin 5,
      (Finset.univ.filter fun e => petersenSnarkMulti.tail e = ⟨j.val, by omega⟩) =
        {⟨j.val, by omega⟩, ⟨j.val + 5, by omega⟩} ∧
      (Finset.univ.filter fun e => petersenSnarkMulti.head e = ⟨j.val, by omega⟩) =
        {⟨(j.val + 4) % 5, by omega⟩} := by decide
  have hstep (i : Fin 5) : ψ ⟨(i.val + 4) % 5, by omega⟩ = -ψ ⟨i.val, by omega⟩ :=
    (by decide : ∀ x y z : ZMod 3, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y = z → z = -x)
      _ _ _ (hnz _) (hnz _) (hnz _) (by
        simpa only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, (hinc i).1, (hinc i).2,
          Finset.sum_pair (show (⟨i.val, by omega⟩ : Fin 15) ≠ ⟨i.val + 5, by omega⟩ by
            simp [Fin.ext_iff]), Finset.sum_singleton] using
          isKirchhoffFlow_map (⟨⟨Int.cast, Int.cast_zero⟩, Int.cast_add⟩ : ℤ →+ ZMod 3) hK
            ⟨i.val, by omega⟩)
  exact (by decide : ∀ x0 x1 x2 x3 x4 : ZMod 3, x0 ≠ 0 →
      x4 = -x0 → x0 = -x1 → x1 = -x2 → x2 = -x3 → x3 = -x4 → False)
    (ψ 0) (ψ 1) (ψ 2) (ψ 3) (ψ 4) (hnz 0) (hstep 0) (hstep 1) (hstep 2) (hstep 3) (hstep 4)

private theorem petersen_not_three_edge_colorable :
    ¬ IsProperMultiEdgeColorable petersenSnarkMulti 3 := by
  rintro ⟨col, hcol⟩
  let S : Finset (Fin 10) := {0, 1, 2, 3, 4}
  have hcut : colorToV4 (col 5) + (colorToV4 (col 6) + (colorToV4 (col 7) +
      (colorToV4 (col 8) + colorToV4 (col 9)))) = 0 := by
    simpa only [show (Finset.univ.filter fun e => petersenSnarkMulti.tail e ∈ S ∧
          petersenSnarkMulti.head e ∉ S) = {5, 6, 7, 8, 9} by decide,
        show (Finset.univ.filter fun e => petersenSnarkMulti.tail e ∉ S ∧
          petersenSnarkMulti.head e ∈ S) = ∅ by decide,
        Finset.sum_empty, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true] using
      kirchhoff_cut_sum
        (colorToV4_flow_of_cubic_coloring petersen_loopless petersen_deg_three hcol).1 S
  obtain ⟨c, i, j, hspoke_iff⟩ := (by decide : ∀ c0 c1 c2 c3 c4 : Fin 3,
      colorToV4 c0 + (colorToV4 c1 + (colorToV4 c2 + (colorToV4 c3 + colorToV4 c4))) = 0 →
      ∃ c : Fin 3, ∃ i j : Fin 5, ∀ k : Fin 5,
        ((match k with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4) ≠ c ↔ k = i ∨ k = j))
    (col 5) (col 6) (col 7) (col 8) (col 9) hcut
  have hs_iff : ∀ k : Fin 5, col ⟨k.val + 5, by omega⟩ ≠ c ↔ k = i ∨ k = j
    | 0 => hspoke_iff 0 | 1 => hspoke_iff 1 | 2 => hspoke_iff 2
    | 3 => hspoke_iff 3 | 4 => hspoke_iff 4
  have hring (ring : Fin 2) :
      (i.val + (ring.val + 1)) % 5 = j.val ∨ (j.val + (ring.val + 1)) % 5 = i.val := by
    obtain ⟨e, he, he_col⟩ := Finset.mem_image.mp
      ((cubic_incident_color_bij petersen_loopless petersen_deg_three hcol
        ⟨i.val + 5 * ring.val, by omega⟩).2.symm ▸ Finset.mem_univ c)
    obtain ⟨k, hki, hadj, hk_inc⟩ := petersen_ring_adj ring i e
      (fun h => (hs_iff i).mpr (Or.inl rfl) ((congrArg col h.symm).trans he_col))
      (Finset.mem_filter.mp he).2
    rwa [← ((hs_iff k).mp fun h => hcol e ⟨k.val + 5, by omega⟩
      (fun h' => hki ((petersen_spoke_inc ring k i).mp (h' ▸ (Finset.mem_filter.mp he).2)))
      (multiEdge_share_vertex hk_inc ((petersen_spoke_inc ring k k).mpr rfl))
      (he_col.trans h.symm)).resolve_left hki]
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
      IsNowhereZeroIntFlow petersenSnarkMulti 5 petersenFiveFlow :=
  ⟨petersen_loopless, petersen_deg_three, petersen_isMultiKEdgeConn_three,
   (isBridgelessMulti_iff_cut_ne_one _).mpr fun S h1 =>
      S.eq_empty_or_nonempty.elim (fun h => absurd (h ▸ h1) (by decide)) fun hne =>
        (eq_or_ne S Finset.univ).elim (fun h => absurd (h ▸ h1) (by decide)) fun hSu =>
          Nat.not_lt.2 (petersen_isMultiKEdgeConn_three S hne hSu) (h1.symm ▸ by decide),
   fun h2 => (by decide : ¬ Even 3)
      (petersen_deg_three 0 ▸ (veblen_two_flow_iff_even_degree _).1.mp h2 0),
   petersen_not_three_flow,
   fun h4 => petersen_not_three_edge_colorable
    ((tait_cubic_four_flow_iff_three_edge_colorable _ petersen_loopless petersen_deg_three).mp h4),
   petersen_not_three_edge_colorable,
   ⟨fun v => by fin_cases v <;> decide, fun e => by fin_cases e <;> decide⟩⟩

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors
