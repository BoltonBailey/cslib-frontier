/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Drawing
import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.PlanarEuler
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Straight-Line Crossing Number Inequality

Proves the straight-line Crossing Number Inequality via the probabilistic-method sampling argument
applied to the linear Euler lower bound `PlanarEuler`, together with the resulting rectilinear
crossing-number lower bound for complete bipartite graphs `K_{m, m}`
([AjtaiChvatalNewbornSzemeredi1982]; [Leighton1983]; [Szekely1997]).

## Main results

* `Cslib.Incidence.StraightLineDrawing.cube_le_sixtyfour_mul_sq_mul_crossingCount`: for every
  straight-line drawing `D` of `G` with `4 * n ≤ e`, `e ^ 3 ≤ 64 * n ^ 2 * D.crossingCount`.
* `Cslib.Incidence.crossingCount_completeBipartite_ge`: every straight-line drawing of `K_{m, m}`
  with `8 ≤ m` has at least `m ^ 4 / 256` crossings.

## Implementation notes

* Independent vertex sampling with probability `p ∈ [0, 1]` is modeled directly as a finite
  weighted sum over `f : V → Bool` with `sampleWeight p f = ∏ v, if f v then p else 1 - p`,
  avoiding measure-theoretic overhead.
-/

namespace Cslib.Incidence

/-! ### Probabilistic vertex-sampling helpers -/

private def sampleWeight {V : Type*} [Fintype V] (p : ℝ) (f : V → Bool) : ℝ :=
  ∏ v : V, if f v then p else 1 - p

private theorem sampleWeight_nonneg {V : Type*} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : V → Bool) : 0 ≤ sampleWeight p f := by
  refine Finset.prod_nonneg fun v _ => ?_
  split_ifs <;> linarith

private theorem sum_sampleWeight_filter {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (S : Finset V) :
    (∑ f : V → Bool, if ∀ v ∈ S, f v = true then sampleWeight p f else 0) = p ^ S.card := by
  let g : V → Bool → ℝ := fun v b => if b then p else if v ∈ S then 0 else 1 - p
  have hprod (f : V → Bool) :
      (if ∀ v ∈ S, f v = true then sampleWeight p f else 0) = ∏ v : V, g v (f v) := by
    split_ifs with hf
    · refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hfv : f v = true
      · simp [g, hfv]
      · simp [g, hfv, show v ∉ S from fun hv => hfv (hf v hv)]
    · push Not at hf
      rcases hf with ⟨v₀, hv₀, hfv₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [g, hv₀, hfv₀])).symm
  calc
    (∑ f : V → Bool, if ∀ v ∈ S, f v = true then sampleWeight p f else 0)
        = ∑ f : V → Bool, ∏ v : V, g v (f v) := Finset.sum_congr rfl fun f _ => hprod f
    _ = ∏ v : V, ∑ b : Bool, g v b := (Fintype.prod_sum g).symm
    _ = ∏ v : V, (if v ∈ S then p else 1) := Finset.prod_congr rfl fun v _ => by
          rw [Fintype.sum_bool]
          split_ifs <;> simp [g, *]
    _ = p ^ S.card := by simp [Finset.prod_ite_mem]

private theorem edgeFinset_induce_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card := by
  refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_
    (fun _ _ _ _ h => Sym2.map.injective Subtype.coe_injective h) ?_
  · intro e he
    induction e using Sym2.ind with | _ a b
    refine Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr ((G.induce (S : Set V)).mem_edgeFinset.mp he), fun v hv => ?_⟩
    rcases Sym2.mem_iff.mp (Sym2.map_mk .. ▸ hv) with rfl | rfl <;> exact Subtype.coe_prop _
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he_mem, hsub⟩
    induction e using Sym2.ind with | _ u v
    exact ⟨s(⟨u, hsub u (Sym2.mem_mk_left u v)⟩, ⟨v, hsub v (Sym2.mem_mk_right u v)⟩),
      (G.induce (S : Set V)).mem_edgeFinset.mpr (G.mem_edgeFinset.mp he_mem), Sym2.map_mk ..⟩

private def pairVerts {V : Type*} [DecidableEq V] (q : Sym2 (Sym2 V)) : Finset V :=
  q.toFinset.biUnion Sym2.toFinset

private theorem edge_toFinset_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : e.toFinset.card = 2 := by
  induction e using Sym2.ind with | _ u v
  have heq : (s(u, v) : Sym2 V).toFinset = {u, v} := Finset.ext fun w => by
    simp [Sym2.mem_toFinset, Sym2.mem_iff]
  rw [heq, Finset.card_pair (G.ne_of_adj he)]

private theorem crossingPairs_induce_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G) (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (D.induce S).crossingPairs.card ≤
      (D.crossingPairs.filter fun q => ∀ v ∈ pairVerts q, v ∈ S).card := by
  let liftEdge : Sym2 S → Sym2 V := Sym2.map Subtype.val
  have hliftEdge_inj : Function.Injective liftEdge := Sym2.map.injective Subtype.coe_injective
  refine (Finset.card_image_of_injective _ (Sym2.map.injective hliftEdge_inj)).symm.trans_le
    (Finset.card_le_card fun q hq => ?_)
  rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
  induction q' using Sym2.ind with | _ e₁ e₂
  obtain ⟨he₁, he₂, hne', hx'⟩ :=
    (StraightLineDrawing.mem_crossingPairs_mk (D.induce S) e₁ e₂).mp hq'
  induction e₁ using Sym2.ind with | _ a b
  induction e₂ using Sym2.ind with | _ c d
  refine Finset.mem_filter.mpr ⟨?_, fun v hv => ?_⟩
  · simp only [liftEdge, Sym2.map_mk]
    refine (StraightLineDrawing.mem_crossingPairs_mk D _ _).mpr
      ⟨G.mem_edgeFinset.mpr ((G.induce (S : Set V)).mem_edgeFinset.mp he₁),
       G.mem_edgeFinset.mpr ((G.induce (S : Set V)).mem_edgeFinset.mp he₂),
       fun h => hne' (hliftEdge_inj (by simpa only [liftEdge, Sym2.map_mk] using h)),
       (StraightLineDrawing.crosses_mk D ..).mpr
         (by simpa only [StraightLineDrawing.induce_pos] using
           (StraightLineDrawing.crosses_mk (D.induce S) a b c d).mp hx')⟩
  · simp only [pairVerts, liftEdge, Sym2.map_mk, Finset.mem_biUnion, Sym2.mem_toFinset] at hv
    rcases hv with ⟨e, he, hve⟩
    rcases Sym2.mem_iff.mp he with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hve with rfl | rfl <;> exact Subtype.coe_prop _

private theorem pairVerts_card_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    {q : Sym2 (Sym2 V)} (hq : q ∈ D.crossingPairs) : (pairVerts q).card = 4 := by
  induction q using Sym2.ind with | _ e₁ e₂
  obtain ⟨he₁, he₂, hne, hcr⟩ := (StraightLineDrawing.mem_crossingPairs_mk D e₁ e₂).mp hq
  have hdisj : Disjoint e₁.toFinset e₂.toFinset :=
    Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
      D.disjoint_of_crosses (G.mem_edgeFinset.mp he₁) (G.mem_edgeFinset.mp he₂) hne hcr v
        (Sym2.mem_toFinset.mp hv₁) (Sym2.mem_toFinset.mp hv₂)
  have heq : pairVerts s(e₁, e₂) = e₁.toFinset ∪ e₂.toFinset := Finset.ext fun v => by
    simp [pairVerts, Sym2.mem_toFinset, Sym2.mem_iff]
  rw [heq, Finset.card_union_of_disjoint hdisj,
    edge_toFinset_card (G.mem_edgeFinset.mp he₁), edge_toFinset_card (G.mem_edgeFinset.mp he₂)]

/-- Expected number of elements of `S` whose `verts` all survive independent vertex sampling
with probability `p` equals `∑ x ∈ S, p ^ (verts x).card`. -/
private theorem sum_sampleWeight_mul_filter_card {V α : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (S : Finset α) (verts : α → Finset V) :
    (∑ f : V → Bool, sampleWeight p f *
      ((S.filter fun x => ∀ v ∈ verts x, f v = true).card : ℝ)) =
      ∑ x ∈ S, p ^ (verts x).card := by
  rw [Finset.sum_congr rfl fun x _ => (sum_sampleWeight_filter p (verts x)).symm]
  sum_ring [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero]

/-- Probabilistic-method bound for the crossing number inequality: for every straight-line
drawing `D` and probability `p ∈ [0, 1]`, `p ^ 2 * e - 3 * p * n ≤ p ^ 4 * cr(D)`. -/
private theorem crossingNumber_prob_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * G.edgeFinset.card - 3 * p * Fintype.card V ≤ p ^ 4 * D.crossingCount := by
  classical
  let S : (V → Bool) → Finset V := fun f => Finset.univ.filter fun v => f v = true
  have hsum_le :
      (∑ f : V → Bool, sampleWeight p f * ((G.induce (S f : Set V)).edgeFinset.card : ℝ)) -
        3 * (∑ f : V → Bool, sampleWeight p f * ((S f).card : ℝ)) ≤
      ∑ f : V → Bool, sampleWeight p f * ((D.induce (S f)).crossingCount : ℝ) := by
    have hs :
        (∑ f : V → Bool, sampleWeight p f *
            (((G.induce (S f : Set V)).edgeFinset.card : ℝ) - 3 * ((S f).card : ℝ))) ≤
        ∑ f : V → Bool, sampleWeight p f * ((D.induce (S f)).crossingCount : ℝ) :=
      Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (by
        have hcast : (((G.induce (S f : Set V)).edgeFinset.card : ℤ) -
            3 * (Fintype.card ↥(S f) : ℤ) : ℝ) ≤ ((D.induce (S f)).crossingCount : ℝ) := by
          exact_mod_cast
            StraightLineDrawing.edgeCount_sub_three_mul_le_crossingCount (D.induce (S f))
        rw [Fintype.card_coe] at hcast
        push_cast at hcast
        exact hcast) (sampleWeight_nonneg hp0 hp1 f)
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hs
    have h3 : (∑ f : V → Bool, sampleWeight p f * (3 * ((S f).card : ℝ))) =
        3 * ∑ f : V → Bool, sampleWeight p f * ((S f).card : ℝ) := by sum_ring
    linarith only [hs, h3]
  have hV_sum : (∑ f : V → Bool, sampleWeight p f * ((S f).card : ℝ)) = p * Fintype.card V := by
    have h := sum_sampleWeight_mul_filter_card p (Finset.univ : Finset V) (fun v => {v})
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at h
  have hE_sum :
      (∑ f : V → Bool, sampleWeight p f * ((G.induce (S f : Set V)).edgeFinset.card : ℝ)) =
        p ^ 2 * G.edgeFinset.card := by
    have h := sum_sampleWeight_mul_filter_card p G.edgeFinset Sym2.toFinset
    rw [Finset.sum_congr rfl fun e he => congrArg (p ^ ·)
        (edge_toFinset_card (G.mem_edgeFinset.mp he)),
      Finset.sum_const, nsmul_eq_mul, mul_comm] at h
    refine (Finset.sum_congr rfl fun f _ => congrArg (sampleWeight p f * ·) (congrArg Nat.cast
      ((edgeFinset_induce_card (S f)).trans (congrArg Finset.card
        (Finset.filter_congr fun e _ => by simp [S, Sym2.mem_toFinset]))))).trans h
  have hCr_sum :
      (∑ f : V → Bool, sampleWeight p f * ((D.induce (S f)).crossingCount : ℝ)) ≤
        p ^ 4 * D.crossingCount := by
    have h := sum_sampleWeight_mul_filter_card p D.crossingPairs pairVerts
    rw [Finset.sum_congr rfl fun q hq => congrArg (p ^ ·) (pairVerts_card_eq_four D hq),
      Finset.sum_const, nsmul_eq_mul, ← StraightLineDrawing.crossingCount_eq_card, mul_comm] at h
    refine (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_
      (sampleWeight_nonneg hp0 hp1 f)).trans_eq h
    have hc := crossingPairs_induce_card_le D (S f)
    rw [← StraightLineDrawing.crossingCount_eq_card] at hc
    exact_mod_cast hc.trans_eq (congrArg Finset.card (Finset.filter_congr fun q _ => by simp [S]))
  linarith only [hsum_le, hV_sum, hE_sum, hCr_sum]

/-! ### Main crossing number theorems -/

/-- Straight-line restriction of the Crossing Number Inequality
([AjtaiChvatalNewbornSzemeredi1982], [Leighton1983], [Szekely1997]): for every straight-line
drawing `D` of `G` with `4 * n ≤ e`, `e ^ 3 ≤ 64 * n ^ 2 * D.crossingCount`. -/
public theorem StraightLineDrawing.cube_le_sixtyfour_mul_sq_mul_crossingCount {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : StraightLineDrawing V G) (he : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    G.edgeFinset.card ^ 3 ≤ 64 * Fintype.card V ^ 2 * D.crossingCount := by
  by_cases hn : 1 ≤ Fintype.card V
  · have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have he_pos : (0 : ℝ) < G.edgeFinset.card := by
      exact_mod_cast (show 0 < G.edgeFinset.card by omega)
    let p : ℝ := (4 * Fintype.card V : ℝ) / (G.edgeFinset.card : ℝ)
    have hp0 : 0 ≤ p := div_nonneg (by linarith only [hn_pos]) he_pos.le
    have hp1 : p ≤ 1 := (div_le_one he_pos).mpr (by exact_mod_cast he)
    have hpe : p * (G.edgeFinset.card : ℝ) = 4 * Fintype.card V := div_mul_cancel₀ _ he_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left (crossingNumber_prob_bound D hp0 hp1)
      (pow_nonneg he_pos.le 4)
    have hlhs : (G.edgeFinset.card : ℝ) ^ 4 *
        (p ^ 2 * G.edgeFinset.card - 3 * p * Fintype.card V) =
        4 * (Fintype.card V : ℝ) ^ 2 * (G.edgeFinset.card : ℝ) ^ 3 := by
      calc (G.edgeFinset.card : ℝ) ^ 4 * (p ^ 2 * G.edgeFinset.card - 3 * p * Fintype.card V)
          = (G.edgeFinset.card : ℝ) ^ 3 *
              ((p * G.edgeFinset.card) ^ 2 - 3 * (p * G.edgeFinset.card) * Fintype.card V) := by
                ring
        _ = 4 * (Fintype.card V : ℝ) ^ 2 * (G.edgeFinset.card : ℝ) ^ 3 := by
              rw [hpe]
              ring
    have hrhs : (G.edgeFinset.card : ℝ) ^ 4 * (p ^ 4 * D.crossingCount) =
        4 * (Fintype.card V : ℝ) ^ 2 *
          (64 * (Fintype.card V : ℝ) ^ 2 * D.crossingCount) := by
      calc (G.edgeFinset.card : ℝ) ^ 4 * (p ^ 4 * D.crossingCount)
          = (p * G.edgeFinset.card) ^ 4 * D.crossingCount := by ring
        _ = 4 * (Fintype.card V : ℝ) ^ 2 *
              (64 * (Fintype.card V : ℝ) ^ 2 * D.crossingCount) := by
              rw [hpe]
              ring
    rw [hlhs, hrhs] at hmul
    have hreal : (G.edgeFinset.card : ℝ) ^ 3 ≤
        64 * (Fintype.card V : ℝ) ^ 2 * D.crossingCount :=
      le_of_mul_le_mul_left hmul (mul_pos (by linarith) (sq_pos_of_pos hn_pos))
    exact_mod_cast hreal
  · have hn0 : Fintype.card V = 0 := by omega
    have he0 : G.edgeFinset.card = 0 := by
      by_contra hne
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨e, _⟩
      induction e using Sym2.ind with | _ u _
      have := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    simp [hn0, he0]

private theorem edgeFinset_completeBipartiteGraph_card (W₁ W₂ : Type*)
    [Fintype W₁] [Fintype W₂]
    [DecidableRel (completeBipartiteGraph W₁ W₂).Adj] :
    (completeBipartiteGraph W₁ W₂).edgeFinset.card = Fintype.card W₁ * Fintype.card W₂ := by
  rw [← Fintype.card_prod, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun x _ => s(Sum.inl x.1, Sum.inr x.2))
    (fun _ _ => (completeBipartiteGraph W₁ W₂).mem_edgeFinset.mpr (by simp))
    (fun _ _ _ _ h => (Sym2.eq_iff.mp h).elim
      (fun ⟨h1, h2⟩ => Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      (fun ⟨h1, _⟩ => absurd h1 (by simp))) ?_
  intro e he
  induction e using Sym2.ind with | _ u v
  have hadj := (completeBipartiteGraph W₁ W₂).mem_edgeFinset.mp he
  cases u <;> cases v <;> simp at hadj
  · exact ⟨(_, _), Finset.mem_univ _, rfl⟩
  · exact ⟨(_, _), Finset.mem_univ _, Sym2.eq_swap⟩

/-- Rectilinear (straight-line) crossing-number lower bound for complete bipartite graphs
`K_{m, m}` (`8 ≤ m`): every straight-line drawing of `K_{m, m}` has at least `m ^ 4 / 256`
crossings. -/
public theorem crossingCount_completeBipartite_ge (m : ℕ) (hm : 8 ≤ m)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin m)).Adj]
    (D : StraightLineDrawing (Fin m ⊕ Fin m) (completeBipartiteGraph (Fin m) (Fin m))) :
    (m : ℝ) ^ 4 / 256 ≤ D.crossingCount := by
  have hedge : (completeBipartiteGraph (Fin m) (Fin m)).edgeFinset.card = m * m := by
    rw [edgeFinset_completeBipartiteGraph_card, Fintype.card_fin]
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have he : 4 * Fintype.card (Fin m ⊕ Fin m) ≤
      (completeBipartiteGraph (Fin m) (Fin m)).edgeFinset.card := by
    rw [hedge, hcard]
    nlinarith only [hm]
  have hcr : ((m * m) ^ 3 : ℝ) ≤ 64 * (2 * m : ℝ) ^ 2 * D.crossingCount := by
    have hnat := D.cube_le_sixtyfour_mul_sq_mul_crossingCount he
    rw [hedge, hcard] at hnat
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 256)]
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hm_pos)
  linarith only [hcr, show (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = ((m : ℝ) * m) ^ 3 by ring,
    show (m : ℝ) ^ 2 * (D.crossingCount * 256) = 64 * (2 * (m : ℝ)) ^ 2 * D.crossingCount by ring]

end Cslib.Incidence
