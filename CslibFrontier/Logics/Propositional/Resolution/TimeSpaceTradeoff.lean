/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/
module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Resolution.PebblingSpace
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Tactic.FinsetCard

/-!
# Unconditional Resolution Time–Space Tradeoffs via XOR-Pebbling on Layered Expander DAGs

Formalizes unconditional Resolution clause-space vs. proof-length (time) tradeoffs for
bounded-width CNFs with linear-size unconstrained refutations in the sublinear-space regime
`s ≤ Ω(N^{2/3})`, following the XOR-substitution clause-space framework of Ben-Sasson and Nordström
[BenSassonNordstrom2011] and the stacked-expander pebbling tradeoff exposition of Nordström
[Nordstrom2013] (cf. [Nordstrom2015Survey], [BussNordstrom2021], and Ben-Sasson's variable-space
precursor [BenSasson2009], [BenSassonWigderson2001], [AlekhnovichBenSassonRazborovWigderson2002]).

## Scope

* The subsequent superlinear-space (`s ≥ N^{1+ε}`) Resolution time–space tradeoff of
  Beame–Beck–Impagliazzo [BeameBeckImpagliazzo2016] is **not** formalized in this module.
* The black-pebbling clause-space upper bound (`refutableInSpace_xorPebbling_of_blackPebblable`)
  and the footprint-bounded chunked black-white pebbling simulation
  (`chunkedBWPebbling_of_refutableInSpaceAndTime_xorPebbling`) live in
  `CslibFrontier.Logics.Propositional.Resolution.PebblingSpace`.
* The separating `6`-CNF family is **non-explicit** (existential `∃ f` in the bipartite expander
  wiring `exists_bipartite_vertex_expander`).

## Main results

1. **Bipartite vertex-expander existence (`exists_bipartite_vertex_expander`)**: proves existence of
   a `20`-left-bounded `(m / 100, 6)`-vertex expander over `Fin m`.
2. **Layered binarized expander DAG (`layeredExpanderDAG`, `blackPebblable_layeredExpanderDAG`)**:
   constructs a finite acyclic in-degree-`≤ 2` DAG family over `LayeredVertex k m 20` with
   `O(k + log m)` black-pebbling budget.
3. **Chunked pebbling and Resolution time–space tradeoff
   (`le_length_of_chunkedBWPebbling_layeredExpanderDAG`,
   `length_lowerBound_xorPebbling_layeredExpanderDAG`,
   `unconditional_resolution_time_space_tradeoff`, `exists_exponential_time_space_tradeoff`)**:
   the `6`-CNF `xorPebbling` instances on `layeredExpanderDAG` admit linear-size refutations
   (`≤ 13 * N + 5`) and `O(k + log m)` clause-space refutations, yet force `4 ^ k ≤ L + 1`
   Resolution steps whenever clause space satisfies `8 * (2 * s + 4) ≤ m / 100` (yielding
   `2 ^ Ω(N^{1/3})` length up to `s ≤ Ω(N^{2/3})` space).

## References

* [E. Ben-Sasson, J. Nordström, *Understanding Space in Proof Complexity: Separations and
  Trade-offs via Substitutions*, ICS 2011][BenSassonNordstrom2011]
* [J. Nordström, *Pebble Games, Proof Complexity, and Time-Space Trade-offs*, LMCS 2013]
  [Nordstrom2013]
* [J. Nordström, *New Wine into Old Wineskins*][Nordstrom2015Survey]
* [S. Buss, J. Nordström, *Proof Complexity and SAT Solving*][BussNordstrom2021]
* [E. Ben-Sasson, *Size-Space Tradeoffs for Resolution*, SICOMP 2009][BenSasson2009]
* [E. Ben-Sasson, A. Wigderson, *Short Proofs Are Narrow---Resolution Made Simple*]
  [BenSassonWigderson2001]
* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space Complexity in Propositional
  Calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [P. Beame, C. Beck, R. Impagliazzo, *Time-Space Tradeoffs in Resolution: Superpolynomial Lower
  Bounds for Superlinear Space*][BeameBeckImpagliazzo2016]
-/

public section

namespace Cslib.Logic.PL.CNF.PebblingSpace

open Cslib.Logic.PL Cslib.Pebbling

/-! ### 1. Bipartite vertex-expander existence and layered in-degree-2 expander DAG -/

section ExpanderExistence

private theorem four_pow_mul_card_badExpanderA_le {m a : ℕ} (ha1 : 1 ≤ a) (ha100 : 100 * a ≤ m) :
    4 ^ a * (Cslib.Bipartite.badMaps m m 20 a (6 * a)).card ≤ m ^ (20 * m) := by
  have hc1 := Nat.choose_mul_pow_le_three_mul_pow m a
  have hc2 := Nat.choose_mul_pow_le_three_mul_pow m (6 * a)
  have h13 : 6 * 4 * 3 ^ 7 * (6 * a) ^ 13 ≤ m ^ 13 := by
    refine (Nat.pow_le_pow_left ha100 13).trans' ?_
    simpa only [mul_pow, mul_assoc] using
      Nat.mul_le_mul_right (a ^ 13) (by decide : 6 * 4 * 3 ^ 7 * 6 ^ 13 ≤ 100 ^ 13)
  refine Nat.le_of_mul_le_mul_right (c := (6 * a) ^ (7 * a)) (calc
    4 ^ a * (Cslib.Bipartite.badMaps m m 20 a (6 * a)).card * (6 * a) ^ (7 * a)
        ≤ 4 ^ a * (m.choose a * m.choose (6 * a) * ((6 * a) ^ (20 * a) * m ^ (20 * (m - a)))) *
            (6 * a) ^ (7 * a) := by
          have := Cslib.Bipartite.card_badMaps_le m m 20 a (6 * a); gcongr
    _ = 4 ^ a * 6 ^ a * (m.choose a * a ^ a) * (m.choose (6 * a) * (6 * a) ^ (6 * a)) *
          (6 * a) ^ (20 * a) * m ^ (20 * (m - a)) := by
          simp only [show 7 * a = a + 6 * a by omega, pow_add, mul_pow]; ring
    _ ≤ 4 ^ a * 6 ^ a * (3 * m) ^ a * (3 * m) ^ (6 * a) *
          (6 * a) ^ (20 * a) * m ^ (20 * (m - a)) := by gcongr
    _ = (6 * 4 * 3 ^ 7 * (6 * a) ^ 13) ^ a * m ^ (7 * a) * m ^ (20 * (m - a)) *
          (6 * a) ^ (7 * a) := by
          simp only [show 20 * a = 13 * a + 7 * a by omega, show 7 * a = a + 6 * a by omega,
            show (3 : ℕ) ^ 7 = 3 ^ 1 * 3 ^ 6 by decide, mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (m ^ 13) ^ a * m ^ (7 * a) * m ^ (20 * (m - a)) * (6 * a) ^ (7 * a) := by gcongr
    _ = m ^ (20 * m) * (6 * a) ^ (7 * a) := by
          rw [← pow_mul, ← pow_add, ← pow_add,
            show 13 * a + 7 * a + 20 * (m - a) = 20 * m by omega])
    (pow_pos (by omega : 0 < 6 * a) (7 * a))

private theorem isLeftBounded_of_fun {m : ℕ} (f : Fin m → Fin 20 → Fin m) :
    Cslib.Bipartite.IsLeftBounded (fun u v => ∃ j, f u j = v) 20 := fun u =>
  (Finset.card_le_card (t := Finset.univ.image (f u)) fun _ hv =>
    let ⟨j, hj⟩ := (Finset.mem_filter.1 hv).2
    hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)).trans
    (Finset.card_image_le.trans (by simp))

/-- Existence of a `20`-left-bounded bipartite `(m / 100, 6)`-vertex expander over `Fin m`. -/
theorem exists_bipartite_vertex_expander (m : ℕ) :
    ∃ f : Fin m → Fin 20 → Fin m,
      let B : Fin m → Fin m → Prop := fun u v => ∃ j, f u j = v
      Cslib.Bipartite.IsLeftBounded B 20 ∧ Cslib.Bipartite.IsVertexExpander B (m / 100) 6 := by
  classical
  by_cases hm : m < 100
  · exact ⟨fun u _ => u, isLeftBounded_of_fun _, fun S hS => by simp [show S.card = 0 by omega]⟩
  · obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := (Finset.Ico 1 (m / 100 + 1)).biUnion fun a => Cslib.Bipartite.badMaps m m 20 a (6 * a))
      (t := Finset.univ) <| by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
        exact Finset.card_biUnion_le.trans_lt
          (Nat.sum_Ico_lt_of_four_pow_mul_le (m / 100) _ (pow_pos (by omega) _) _ fun a ha =>
            four_pow_mul_card_badExpanderA_le (Finset.mem_Ico.1 ha).1
              (by have := (Finset.mem_Ico.1 ha).2; omega))
    refine ⟨f, isLeftBounded_of_fun f, fun S hS => by_contra fun hlt => ?_⟩
    have hlt_nat : (Cslib.Bipartite.neighbors (fun u v => ∃ j : Fin 20, f u j = v) S).card <
        6 * S.card := Nat.lt_of_not_ge fun hge => hlt (by exact_mod_cast hge)
    obtain ⟨T, hsubT, hcardT⟩ := Finset.exists_superset_card_eq hlt_nat.le
      (by rw [Fintype.card_fin]; omega)
    exact hf_not (Finset.mem_biUnion.2 ⟨S.card, Finset.mem_Ico.2 ⟨by omega, by omega⟩,
      Cslib.Bipartite.mem_badMaps.2 ⟨S, rfl, T, hcardT, fun u hu j =>
        hsubT (by simp only [Cslib.Bipartite.neighbors, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact ⟨u, hu, j, rfl⟩)⟩⟩)

end ExpanderExistence

section LayeredDAG

/-- Vertices of a layered expander DAG with `k + 1` primary layers of width `m`, internal
degree-`≤ 2` heap gadget trees of size `c`, and a top binary fan-in tree over layer `k`. -/
inductive LayeredVertex (k m c : ℕ) where
  | primary (i : Fin (k + 1)) (u : Fin m)
  | gadget (i : Fin k) (u : Fin m) (h : Fin c) (hh : 2 ≤ h.val)
  | topTree (x : Fin m) (hx : 1 ≤ x.val)
  deriving DecidableEq

/-- Fintype instance on `LayeredVertex k m c`. -/
instance instFintypeLayeredVertex (k m c : ℕ) : Fintype (LayeredVertex k m c) :=
  Fintype.ofEquiv ((Fin (k + 1) × Fin m) ⊕ (Fin k × Fin m × Fin (c - 2)) ⊕ Fin (m - 1))
    { toFun := fun
        | Sum.inl (i, u) => .primary i u
        | Sum.inr (Sum.inl (i, u, y)) =>
            .gadget i u ⟨y.val + 2, by have := y.isLt; omega⟩ (Nat.le_add_left 2 y.val)
        | Sum.inr (Sum.inr y) => .topTree ⟨y.val + 1,
            by have := y.isLt; omega⟩ (Nat.le_add_left 1 y.val)
      invFun := fun
        | .primary i u => Sum.inl (i, u)
        | .gadget i u h hh => Sum.inr (Sum.inl (i, u, ⟨h.val - 2, by omega⟩))
        | .topTree x hx => Sum.inr (Sum.inr ⟨x.val - 1, by omega⟩)
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr (Sum.inl (_, _, _)) => by simp only [Nat.add_sub_cancel]
        | Sum.inr (Sum.inr _) => by simp only [Nat.add_sub_cancel]
      right_inv := fun
        | .primary _ _ => rfl
        | .gadget _ _ _ hh => by simp only [Nat.sub_add_cancel hh]
        | .topTree _ hx => by simp only [Nat.sub_add_cancel hx] }

/-- Exact vertex count of `LayeredVertex k m c`. -/
theorem card_layeredVertex (k m c : ℕ) :
    Fintype.card (LayeredVertex k m c) = (k + 1) * m + k * m * (c - 2) + (m - 1) := by
  change (Finset.map _ _).card = _
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Nat.mul_assoc, Nat.add_assoc]

private def gadgetNode {k m : ℕ} (f : Fin m → Fin 20 → Fin m)
    (i : Fin k) (u : Fin m) (idx : ℕ) : LayeredVertex k m 20 :=
  if h1 : idx ≤ 1 then .primary i.succ u
  else if h2 : idx < 20 then .gadget i u ⟨idx, h2⟩ (by dsimp only; omega)
  else .primary i.castSucc (f u ⟨(idx - 20) % 20, Nat.mod_lt _ (by decide)⟩)

private def topNode {k m : ℕ} (hm : 1 ≤ m) (x : ℕ) : LayeredVertex k m 20 :=
  if h1 : 1 ≤ x ∧ x < m then .topTree ⟨x, h1.2⟩ h1.1
  else .primary ⟨k, Nat.lt_succ_self k⟩ ⟨(x - m) % m, Nat.mod_lt _ hm⟩

/-- Predecessor list of a vertex in `layeredExpanderDAG`. -/
def layeredExpanderChildren {k m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m) :
    LayeredVertex k m 20 → List (LayeredVertex k m 20)
  | .primary i u =>
    if hi : i.val = 0 then []
    else [gadgetNode f ⟨i.val - 1, by omega⟩ u 2, gadgetNode f ⟨i.val - 1, by omega⟩ u 3]
  | .gadget i u h _ => [gadgetNode f i u (2 * h.val), gadgetNode f i u (2 * h.val + 1)]
  | .topTree x _ => [topNode hm (2 * x.val), topNode hm (2 * x.val + 1)]

/-- Layered bipartite expander DAG with `k + 1` primary layers of width `m`, degree-`≤ 2`
binarized heap gadget trees of size `20`, and a top binary tree combining layer `k` to a single
sink vertex. -/
@[expose] def layeredExpanderDAG (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m) :
    Digraph (LayeredVertex k m 20) where
  Adj u v := u ∈ layeredExpanderChildren hm f v

/-- Computable adjacency relation on `layeredExpanderDAG`. -/
instance instDecidableRelLayeredExpanderAdj (k m : ℕ) (hm : 1 ≤ m)
    (f : Fin m → Fin 20 → Fin m) : DecidableRel (layeredExpanderDAG k m hm f).Adj :=
  fun u v => List.instDecidableMemOfLawfulBEq u (layeredExpanderChildren hm f v)

/-- Unique top sink vertex of `layeredExpanderDAG k m hm f`. -/
def layeredExpanderDAGSink (k m : ℕ) (hm : 1 ≤ m) : LayeredVertex k m 20 :=
  topNode hm 1

private def vertexRank {k m : ℕ} : LayeredVertex k m 20 → ℕ
  | .primary i _ => i.val * 5
  | .gadget i _ h _ => i.val * 5 + (5 - Nat.log2 h.val)
  | .topTree x _ => k * 5 + (Nat.clog 2 m - Nat.log2 x.val)

private theorem log2_two_mul_add_bit {x b : ℕ} (hx : 1 ≤ x) (hb : b ≤ 1) :
    Nat.log2 (2 * x + b) = Nat.log2 x + 1 := by
  have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (by omega)
  have h2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have : Nat.log2 x + 1 ≤ Nat.log2 (2 * x + b) :=
    (Nat.le_log2 (by omega)).2 (by rw [pow_succ']; omega)
  have : Nat.log2 (2 * x + b) < Nat.log2 x + 2 :=
    (Nat.log2_lt (by omega)).2 (by rw [pow_succ']; omega)
  omega

private theorem vertexRank_lt_of_adj {k m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {u v : LayeredVertex k m 20} (h : (layeredExpanderDAG k m hm f).Adj u v) :
    vertexRank u < vertexRank v := by
  change u ∈ layeredExpanderChildren hm f v at h
  cases v with
  | primary i iv =>
    dsimp only [layeredExpanderChildren] at h
    split_ifs at h with hi
    · cases h
    · rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using h) with rfl | rfl <;>
        (simp [gadgetNode, vertexRank, show Nat.log2 2 = 1 by decide,
          show Nat.log2 3 = 1 by decide]; omega)
  | gadget i iv gh ghh =>
    suffices ∀ b ≤ 1,
        vertexRank (gadgetNode f i iv (2 * gh.val + b)) < vertexRank (.gadget i iv gh ghh) by
      simp only [layeredExpanderChildren, List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim (· ▸ this 0 (by omega)) (· ▸ this 1 le_rfl)
    intro b hb
    have := (Nat.log2_lt (by omega)).2 (by have := gh.isLt; omega : gh.val < 2 ^ 5)
    have := log2_two_mul_add_bit (by omega : 1 ≤ gh.val) hb
    dsimp only [gadgetNode, vertexRank]
    split_ifs <;> (dsimp only [vertexRank, Fin.val_castSucc]; omega)
  | topTree x hx =>
    suffices ∀ b ≤ 1,
        vertexRank (topNode (k := k) hm (2 * x.val + b)) < vertexRank (k := k) (.topTree x hx) by
      simp only [layeredExpanderChildren, List.mem_cons, List.not_mem_nil, or_false] at h
      exact h.elim (· ▸ this 0 (by omega)) (· ▸ this 1 le_rfl)
    intro b hb
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) m
    have := (Nat.log2_lt (by omega)).2 (x.isLt.trans_le hpow)
    have := log2_two_mul_add_bit hx hb
    dsimp only [topNode, vertexRank]
    split_ifs <;> (dsimp only [vertexRank]; omega)

/-- Every `layeredExpanderDAG` is acyclic (`WellFounded`). -/
theorem layeredExpanderDAG_wellFounded (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m) :
    WellFounded (layeredExpanderDAG k m hm f).Adj :=
  Subrelation.wf (r := InvImage (· < ·) vertexRank)
    (fun {_ _} huv => vertexRank_lt_of_adj hm f huv) (measure vertexRank).wf

/-- Every `layeredExpanderDAG` is loopless. -/
theorem layeredExpanderDAG_irrefl (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    (v : LayeredVertex k m 20) : ¬ (layeredExpanderDAG k m hm f).Adj v v :=
  fun h => Nat.lt_irrefl _ (vertexRank_lt_of_adj hm f h)

/-- Every vertex of `layeredExpanderDAG` has in-degree at most `2`. -/
theorem layeredExpanderDAG_inDeg_le_two (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    (v : LayeredVertex k m 20) :
    (Finset.univ.filter ((layeredExpanderDAG k m hm f).Adj · v)).card ≤ 2 := by
  refine (Finset.card_le_card fun _ hu => List.mem_toFinset.2 (Finset.mem_filter.1 hu).2).trans
    ((List.toFinset_card_le _).trans ?_)
  cases v with
  | primary _ _ => dsimp only [layeredExpanderChildren]; split_ifs <;> simp
  | _ => simp [layeredExpanderChildren]

/-- **Black pebbling upper bound** on `layeredExpanderDAG`: the sink is pebblable with at most
`5 * k + Nat.clog 2 m + 2` black pebbles. -/
theorem blackPebblable_layeredExpanderDAG (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m) :
    BlackPebblable (layeredExpanderDAG k m hm f) (5 * k + Nat.clog 2 m + 2)
      (layeredExpanderDAGSink k m hm) := by
  suffices ∀ r v, vertexRank v ≤ r → BlackPebblable (layeredExpanderDAG k m hm f) (r + 2) v from
    this _ _ (by dsimp only [layeredExpanderDAGSink, topNode]; split_ifs <;>
      simp only [vertexRank, show Nat.log2 1 = 0 by decide, Nat.sub_zero] <;> omega)
  intro r
  induction r with
  | zero => exact fun v hr => (blackPebblable_one_of_source fun _ hu => by
      have := vertexRank_lt_of_adj hm f hu; omega).mono (by omega)
  | succ r ih =>
    intro v hr
    have := layeredExpanderDAG_inDeg_le_two k m hm f v
    exact BlackPebblable.of_forall_adj (s := r + 2)
      (Finset.univ.filter ((layeredExpanderDAG k m hm f).Adj · v))
      (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)
      (fun u hu => ih u (by have := vertexRank_lt_of_adj hm f (Finset.mem_filter.1 hu).2; omega))
      (by omega) (by omega)

end LayeredDAG

/-! ### 2. Active-vertex layer recursion and unconditional Resolution time–space tradeoff -/

section ActiveLowerBound

private theorem mem_pebbles_of_placeBlack_or_white {V : Type*} [DecidableEq V] {G : Digraph V}
    {K : ℕ} {C D : BWConfig V} {ms : List (BWMove V)} {v : V}
    (h : (blackWhitePebbleGame G K).MTr C ms D) (hvC : v ∉ C.black) (hvD : v ∈ D.black) :
    BWMove.placeBlack v ∈ ms := by
  induction h with
  | refl => exact absurd hvD hvC
  | @stepL _ _ C₂ _ _ htr _ ih =>
    by_cases hv₂ : v ∈ C₂.black
    · cases htr.1 <;> grind
    · exact List.mem_cons_of_mem _ (ih hv₂ hvD)

private theorem removeWhite_of_mem_white {V : Type*} [DecidableEq V] {G : Digraph V}
    {K : ℕ} {C D : BWConfig V} {ms : List (BWMove V)} {v : V}
    (h : (blackWhitePebbleGame G K).MTr C ms D) (hvC : v ∈ C.white) (hvD : v ∉ D.white) :
    BWMove.removeWhite v ∈ ms := by
  induction h with
  | refl => exact absurd hvC hvD
  | @stepL _ _ C₂ _ _ htr _ ih =>
    by_cases hv₂ : v ∈ C₂.white
    · exact List.mem_cons_of_mem _ (ih hv₂ hvD)
    · cases htr.1 <;> grind

private theorem active_of_visited {V : Type*} [DecidableEq V] {G : Digraph V} {K : ℕ}
    {C D E : BWConfig V} {ms₁ ms₂ : List (BWMove V)} {v : V}
    (h₁ : (blackWhitePebbleGame G K).MTr C ms₁ D)
    (h₂ : (blackWhitePebbleGame G K).MTr D ms₂ E)
    (hvD : v ∈ D.pebbles) (hvC : v ∉ C.pebbles) (hvE : v ∉ E.pebbles) :
    BWMove.placeBlack v ∈ ms₁ ++ ms₂ ∨ BWMove.removeWhite v ∈ ms₁ ++ ms₂ :=
  (Finset.mem_union.1 hvD).imp
    (fun hDb => List.mem_append_left _
      (mem_pebbles_of_placeBlack_or_white h₁ (fun h => hvC (Finset.mem_union_left _ h)) hDb))
    fun hDw => List.mem_append_right _
      (removeWhite_of_mem_white h₂ hDw fun h => hvE (Finset.mem_union_right _ h))

private def isActiveMove {V : Type*} : BWMove V → Bool
  | .placeBlack _ | .removeWhite _ => true
  | .removeBlack _ | .placeWhite _ => false

private def activeVerts {V : Type*} [DecidableEq V] (ms : List (BWMove V)) : Finset V :=
  ((ms.filter isActiveMove).map BWMove.vertex).toFinset

private theorem activeVerts_nil {V : Type*} [DecidableEq V] :
    activeVerts ([] : List (BWMove V)) = ∅ := by
  simp only [activeVerts, List.filter_nil, List.map_nil, List.toFinset_nil]

private theorem mem_activeVerts {V : Type*} [DecidableEq V] {ms : List (BWMove V)} {v : V} :
    v ∈ activeVerts ms ↔ BWMove.placeBlack v ∈ ms ∨ BWMove.removeWhite v ∈ ms := by
  simp only [activeVerts, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_ | _ | _ | _, ⟨hm, ha⟩, rfl⟩ <;> simp_all [isActiveMove, BWMove.vertex]
  · rintro (h | h) <;> exact ⟨_, ⟨h, rfl⟩, rfl⟩

private theorem activeVerts_append {V : Type*} [DecidableEq V] (ms₁ ms₂ : List (BWMove V)) :
    activeVerts (ms₁ ++ ms₂) = activeVerts ms₁ ∪ activeVerts ms₂ :=
  Finset.ext fun _ => by simp only [Finset.mem_union, mem_activeVerts, List.mem_append]; tauto

private theorem card_activeVerts_append_inter {V : Type*} [DecidableEq V]
    (ms₁ ms₂ : List (BWMove V)) (A : Finset V) :
    (activeVerts (ms₁ ++ ms₂) ∩ A).card =
      (activeVerts ms₁ ∩ A).card + (activeVerts ms₂ ∩ (A \ activeVerts ms₁)).card := by
  rw [activeVerts_append]
  finset_card

private theorem activeVerts_subset_of_support {V : Type*} [DecidableEq V] {ms : List (BWMove V)}
    {S : Finset V} (h : ∀ m ∈ ms, m.vertex ∈ S) : activeVerts ms ⊆ S := fun _ hv =>
  (mem_activeVerts.1 hv).elim (h _) (h _)

private theorem active_pred_of_active {V : Type*} [DecidableEq V] {G : Digraph V} {K : ℕ}
    {C₀ C₁ : BWConfig V} {ms : List (BWMove V)} (h : (blackWhitePebbleGame G K).MTr C₀ ms C₁)
    {v u : V} (hv : v ∈ activeVerts ms) (huv : G.Adj u v)
    (hnot : u ∉ C₀.pebbles ∪ C₁.pebbles) : u ∈ activeVerts ms := by
  induction h with
  | refl => simp [activeVerts_nil] at hv
  | @stepL Ca m Cb ms' _ htr hrest ih =>
    by_cases huCb : u ∈ Cb.pebbles
    · exact mem_activeVerts.2 <| active_of_visited (.stepL htr .refl) hrest huCb
        (fun h => hnot (Finset.mem_union_left _ h)) (fun h => hnot (Finset.mem_union_right _ h))
    · have hnotm : ¬ (m = .placeBlack v ∨ m = .removeWhite v) := by
        rintro (rfl | rfl) <;> cases htr.1 <;> grind
      exact mem_activeVerts.2 <| (mem_activeVerts.1 <| ih
        (by simp only [mem_activeVerts, List.mem_cons] at hv ⊢; tauto) (by grind)).imp
        (.tail _) (.tail _)

/-- Generic binary-heap active-vertex descent: if `node 1` is active and every `2 ≤ x < hi` is
an unpebbled predecessor of `node (x / 2)`, then every `node x` (`1 ≤ x < hi`) is active. -/
private theorem heap_active_of_root {V : Type*} [DecidableEq V] {G : Digraph V} {K hi : ℕ}
    {C₀ C₁ : BWConfig V} {ms : List (BWMove V)}
    (hrun : (blackWhitePebbleGame G K).MTr C₀ ms C₁) (node : ℕ → V)
    (hroot : node 1 ∈ activeVerts ms)
    (hadj : ∀ x, 2 ≤ x → x < hi → G.Adj (node x) (node (x / 2)))
    (hnot : ∀ x, 2 ≤ x → x < hi → node x ∉ C₀.pebbles ∪ C₁.pebbles) :
    ∀ x, 1 ≤ x → x < hi → node x ∈ activeVerts ms := fun x =>
  Nat.strong_induction_on x fun x ih hx1 hxhi =>
    if hx1' : x = 1 then hx1' ▸ hroot
    else active_pred_of_active hrun (ih (x / 2) (by omega) (by omega) (by omega))
      (hadj x (by omega) hxhi) (hnot x (by omega) hxhi)

private theorem topNode_adj {k m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {x : ℕ} (hx2 : 2 ≤ x) (hx2m : x < 2 * m) :
    (layeredExpanderDAG k m hm f).Adj (topNode hm x) (topNode hm (x / 2)) := by
  change topNode hm x ∈ layeredExpanderChildren hm f (topNode hm (x / 2))
  rw [topNode, dite_eq_left (by omega : 1 ≤ x / 2 ∧ x / 2 < m)]
  dsimp only [layeredExpanderChildren]
  rcases (show 2 * (x / 2) = x ∨ 2 * (x / 2) + 1 = x by omega) with hc | hc <;> simp [hc]

private theorem topNode_active_of_sink {k m K : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr .empty ms .empty)
    (hsink : layeredExpanderDAGSink k m hm ∈ activeVerts ms) :
    ∀ u : Fin m, LayeredVertex.primary ⟨k, Nat.lt_succ_self k⟩ u ∈ activeVerts ms := fun u => by
  have hall := heap_active_of_root hrun (topNode (k := k) hm) hsink
    (fun _ hx2 hx2m => topNode_adj hm f hx2 hx2m)
    (fun _ _ _ => by simp [BWConfig.pebbles, BWConfig.empty])
  have hnode : topNode (k := k) hm (m + u.val) = .primary ⟨k, Nat.lt_succ_self k⟩ u := by
    simp [topNode, Nat.not_lt.2 (Nat.le_add_right m u.val), Nat.mod_eq_of_lt u.isLt]
  exact hnode ▸ hall (m + u.val) (by omega) (by have := u.isLt; omega)

private def gadgetScope {k m : ℕ} (i : Fin k) (u : Fin m) : Finset (LayeredVertex k m 20) :=
  Finset.univ.filter fun x =>
    (match x with
    | .primary i' u' => decide (i' = i.succ ∧ u' = u)
    | .gadget i' u' _ _ => decide (i' = i ∧ u' = u)
    | .topTree _ _ => false) = true

private theorem mem_gadgetScope {k m : ℕ} {i : Fin k} {u : Fin m} {x : LayeredVertex k m 20} :
    x ∈ gadgetScope i u ↔
      match x with
      | .primary i' u' => i' = i.succ ∧ u' = u
      | .gadget i' u' _ _ => i' = i ∧ u' = u
      | .topTree _ _ => False := by
  cases x <;> simp [gadgetScope]

private theorem gadgetScope_disjoint {k m : ℕ} {i : Fin k} {u u' : Fin m} (hne : u ≠ u') :
    Disjoint (gadgetScope i u) (gadgetScope i u') :=
  Finset.disjoint_left.2 fun x hx hx' => by
    cases x <;> simp only [mem_gadgetScope] at hx hx' <;> grind

private theorem gadgetNode_adj {k m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    (i : Fin k) (u : Fin m) {x : ℕ} (hx2 : 2 ≤ x) (hx40 : x < 40) :
    (layeredExpanderDAG k m hm f).Adj (gadgetNode f i u x) (gadgetNode f i u (x / 2)) := by
  change gadgetNode f i u x ∈ layeredExpanderChildren hm f (gadgetNode f i u (x / 2))
  by_cases hp1 : x / 2 = 1
  · rw [gadgetNode, dite_eq_left (by omega)]
    simp only [layeredExpanderChildren, Fin.val_succ, Nat.add_sub_cancel]
    rcases (show x = 2 ∨ x = 3 by omega) with rfl | rfl <;> simp
  · rw [gadgetNode, dite_eq_right (by omega), dite_eq_left (by omega)]
    dsimp only [layeredExpanderChildren]
    rcases (show 2 * (x / 2) = x ∨ 2 * (x / 2) + 1 = x by omega) with hc | hc <;> simp [hc]

private theorem gadget_pred_active {k m K : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {C₀ C₁ : BWConfig (LayeredVertex k m 20)}
    {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ ms C₁)
    {i : Fin k} {u : Fin m}
    (hdisj : Disjoint (C₀.pebbles ∪ C₁.pebbles) (gadgetScope i u))
    (hu : LayeredVertex.primary i.succ u ∈ activeVerts ms) :
    ∀ j : Fin 20,
      LayeredVertex.primary i.castSucc (f u j) ∉ C₀.pebbles ∪ C₁.pebbles →
      LayeredVertex.primary i.castSucc (f u j) ∈ activeVerts ms := fun j hnot => by
  have hall := heap_active_of_root (hi := 20) hrun (gadgetNode f i u)
    (by simpa [gadgetNode] using hu) (fun _ hx2 _ => gadgetNode_adj hm f i u hx2 (by omega))
    (fun _ _ _ => Finset.disjoint_right.1 hdisj <| by
      rw [mem_gadgetScope]; dsimp only [gadgetNode]; split_ifs <;> exact ⟨rfl, rfl⟩)
  have hleaf : gadgetNode f i u (20 + j.val) = .primary i.castSucc (f u j) := by
    simp [gadgetNode, Nat.mod_eq_of_lt j.isLt]; omega
  exact hleaf ▸ active_pred_of_active hrun (hall ((20 + j.val) / 2) (by omega) (by omega))
    (gadgetNode_adj hm f i u (by omega) (by have := j.isLt; omega)) (hleaf.symm ▸ hnot)

private theorem primary_injective {k m c : ℕ} (i : Fin (k + 1)) :
    Function.Injective (LayeredVertex.primary (k := k) (m := m) (c := c) i) :=
  fun _ _ h => by cases h; rfl

private def layerSet (k m : ℕ) (i : Fin (k + 1)) : Finset (LayeredVertex k m 20) :=
  Finset.univ.image (LayeredVertex.primary i)

private theorem card_dirty_le_bdy_g {k m : ℕ} (i : Fin k) (S : Finset (Fin m))
    (Bdy : Finset (LayeredVertex k m 20)) :
    (S \ S.filter (fun u => Disjoint Bdy (gadgetScope i u))).card ≤
      (Bdy.filter fun x => ∃ u : Fin m, x ∈ gadgetScope i u).card := by
  choose gx hgx_in hgx_sc using
    fun u : { u // u ∈ S \ S.filter (fun u => Disjoint Bdy (gadgetScope i u)) } =>
      let ⟨hxS, hnd⟩ := Finset.mem_sdiff.1 u.property
      let ⟨x, hxB, hxg⟩ := Finset.not_disjoint_iff.1 fun h => hnd (Finset.mem_filter.2 ⟨hxS, h⟩)
      (⟨x, Finset.mem_filter.2 ⟨hxB, u.val, hxg⟩, hxg⟩ :
        ∃ x ∈ Bdy.filter fun x => ∃ u : Fin m, x ∈ gadgetScope i u, x ∈ gadgetScope i u.val)
  exact Finset.card_attach.symm.trans_le <|
    (Finset.card_image_of_injective _ (f := gx) fun a b hab => by_contra fun hne =>
      Finset.disjoint_left.1 (gadgetScope_disjoint (i := i) (fun e => hne (Subtype.ext e)))
        (hgx_sc a) (hab ▸ hgx_sc b)).symm.trans_le
      (Finset.card_le_card (Finset.image_subset_iff.2 fun u _ => hgx_in u))

private theorem card_clean_neighbors_le {k m K : ℕ} (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    {C₀ C₁ : BWConfig (LayeredVertex k m 20)} {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ ms C₁)
    (i : Fin k) {S : Finset (Fin m)}
    (hS_act : ∀ u ∈ S, LayeredVertex.primary i.succ u ∈ activeVerts ms) :
    (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v)
      (S.filter fun u => Disjoint (C₀.pebbles ∪ C₁.pebbles) (gadgetScope i u))).card ≤
      (activeVerts ms ∩ layerSet k m i.castSucc).card +
        ((C₀.pebbles ∪ C₁.pebbles) ∩ layerSet k m i.castSucc).card := by
  rw [← Finset.card_image_of_injective _ (primary_injective (k := k) (m := m) (c := 20) i.castSucc)]
  have hsub : ((Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v)
      (S.filter fun u => Disjoint (C₀.pebbles ∪ C₁.pebbles) (gadgetScope i u))).image
        (LayeredVertex.primary i.castSucc)) \
      ((C₀.pebbles ∪ C₁.pebbles) ∩ layerSet k m i.castSucc) ⊆
      activeVerts ms ∩ layerSet k m i.castSucc := fun x hx => by
    obtain ⟨hxN, hxB⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨_, hwN, rfl⟩ := Finset.mem_image.1 hxN
    simp only [Cslib.Bipartite.neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hwN
    obtain ⟨u, ⟨huS, huD⟩, j, rfl⟩ := hwN
    exact Finset.mem_inter.2 ⟨gadget_pred_active hm f hrun huD (hS_act u huS) j fun hmB =>
      hxB (Finset.mem_inter.2 ⟨hmB, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  finset_card [hsub]

private theorem expand_active_layer {k m K : ℕ} (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    (hexp : Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) (m / 100) 6)
    (hmK : 8 * K ≤ m / 100)
    {C₀ C₁ : BWConfig (LayeredVertex k m 20)} {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ ms C₁)
    (hC₀ : C₀.card ≤ K) (hC₁ : C₁.card ≤ K) (i : Fin k)
    (hact : 8 * K ≤ (activeVerts ms ∩ layerSet k m i.succ).card) :
    36 * K ≤ (activeVerts ms ∩ layerSet k m i.castSucc).card := by
  let Bdy := C₀.pebbles ∪ C₁.pebbles
  have hBdy_card : Bdy.card ≤ 2 * K := by
    dsimp only [Bdy, BWConfig.pebbles, BWConfig.card] at *; finset_card
  let actNext := Finset.univ.filter fun u : Fin m => LayeredVertex.primary i.succ u ∈ activeVerts ms
  have hactNext_card : 8 * K ≤ actNext.card := by
    rw [← Finset.card_image_of_injective actNext (primary_injective i.succ)]
    exact hact.trans_eq <| congrArg Finset.card <| Finset.ext fun _ => by
      simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, actNext, layerSet]
      exact ⟨fun ⟨h1, u, he⟩ => ⟨u, he ▸ h1, he⟩, fun ⟨u, hu, he⟩ => ⟨he ▸ hu, u, he⟩⟩
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hactNext_card
  let Bdy_g := Bdy.filter fun x => ∃ u : Fin m, x ∈ gadgetScope i u
  let Bdy_p := Bdy ∩ layerSet k m i.castSucc
  have hgp_card : Bdy_g.card + Bdy_p.card ≤ 2 * K := by
    have hdisj : Disjoint Bdy_g Bdy_p := Finset.disjoint_left.2 fun _ hg hp => by
      obtain ⟨_, hxu⟩ := (Finset.mem_filter.1 hg).2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hp).2
      exact absurd (congrArg Fin.val (mem_gadgetScope.1 hxu).1) (by simp)
    exact (Finset.card_union_of_disjoint hdisj).symm.trans_le <| (Finset.card_le_card <|
      Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left).trans hBdy_card
  let S_clean := S.filter fun u => Disjoint Bdy (gadgetScope i u)
  have : (S \ S_clean).card ≤ Bdy_g.card := card_dirty_le_bdy_g i S Bdy
  have : (S \ S_clean).card + S_clean.card = S.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
  have : 6 * S_clean.card ≤
      (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).card := by
    exact_mod_cast hexp S_clean (by omega)
  have : (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).card ≤
      (activeVerts ms ∩ layerSet k m i.castSucc).card + Bdy_p.card :=
    card_clean_neighbors_le hm hrun i fun u hu => (Finset.mem_filter.1 (hS_sub hu)).2
  omega

private theorem peel_active_prefix {V : Type*} [DecidableEq V] {G : Digraph V} {K K' : ℕ}
    (hKK : K' ≤ K) :
    ∀ (chunks : List (List (BWMove V))) (C₀ C₁ : BWConfig V) (A : Finset V) (T : ℕ),
      1 ≤ T →
      (blackWhitePebbleGame G K).MTr C₀ chunks.flatten C₁ →
      (∀ ch ∈ chunks, ∃ S : Finset V, S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S) →
      T ≤ (activeVerts chunks.flatten ∩ A).card →
      ∃ (pre suf : List (List (BWMove V))) (C_mid : BWConfig V),
        pre ++ suf = chunks ∧
        (blackWhitePebbleGame G K).MTr C₀ pre.flatten C_mid ∧
        (blackWhitePebbleGame G K).MTr C_mid suf.flatten C₁ ∧
        T ≤ (activeVerts pre.flatten ∩ A).card ∧
        (activeVerts pre.flatten ∩ A).card ≤ T + K
  | [], _, _, _, T, hT, _, _, hle => by simp [activeVerts_nil] at hle; omega
  | ch :: rest, C₀, C₁, A, T, hT, hrun, hsupp, hle => by
    obtain ⟨S_ch, hS_card, hS_mv⟩ := hsupp ch (.head _)
    have hch_card : (activeVerts ch ∩ A).card ≤ K :=
      (Finset.card_le_card <| Finset.inter_subset_left.trans <|
        activeVerts_subset_of_support hS_mv).trans (hS_card.trans hKK)
    rw [List.flatten_cons] at hrun hle
    obtain ⟨C_step, h1, h2⟩ := (LTS.MTr.append_iff _).1 hrun
    by_cases hch_ge : T ≤ (activeVerts ch ∩ A).card
    · exact ⟨[ch], rest, C_step, rfl, by simpa using h1, h2, by simpa using hch_ge,
        by simpa using hch_card.trans (Nat.le_add_left K T)⟩
    · rw [card_activeVerts_append_inter] at hle
      obtain ⟨pre', suf, C_mid, rfl, h1', h2', hlow', hhigh'⟩ :=
        peel_active_prefix hKK rest C_step C₁ (A \ activeVerts ch) (T - (activeVerts ch ∩ A).card)
          (by omega) h2 (fun x hx => hsupp x (.tail _ hx)) (by omega)
      have := card_activeVerts_append_inter ch pre'.flatten A
      exact ⟨ch :: pre', suf, C_mid, rfl, List.flatten_cons ▸ LTS.MTr.comp _ h1 h1', h2',
        by rw [List.flatten_cons]; omega, by rw [List.flatten_cons]; omega⟩

private theorem layer_active_length_ge {k m K K' : ℕ} (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    (hexp : Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) (m / 100) 6)
    (hK1 : 1 ≤ K) (hKK : K' ≤ K) (hmK : 8 * K ≤ m / 100) :
    ∀ (r : ℕ) (i : Fin (k + 1)), r ≤ i.val →
      ∀ (sub : List (List (BWMove (LayeredVertex k m 20))))
        (C₀ C₁ : BWConfig (LayeredVertex k m 20)),
        (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ sub.flatten C₁ →
        C₀.card ≤ K → C₁.card ≤ K →
        (∀ ch ∈ sub, ∃ S : Finset (LayeredVertex k m 20), S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S) →
        8 * K ≤ (activeVerts sub.flatten ∩ layerSet k m i).card →
        4 ^ r ≤ sub.length
  | 0, _, _, [], _, _, _, _, _, _, hcard =>
    absurd (by simpa [activeVerts_nil] using hcard : 8 * K ≤ 0) (by omega)
  | 0, _, _, _ :: _, _, _, _, _, _, _, _ => by simp
  | r + 1, i, hr, sub, C₀, C₁, hrun, hC₀, hC₁, hsub_supp, hcard => by
    let i' : Fin k := ⟨i.val - 1, by omega⟩
    have hi_eq : i = i'.succ := Fin.ext (Nat.sub_add_cancel (by omega)).symm
    have hexp_next := expand_active_layer hm hexp hmK hrun hC₀ hC₁ i' (hi_eq ▸ hcard)
    have ih := layer_active_length_ge hm hexp hK1 hKK hmK r i'.castSucc (Nat.le_sub_of_add_le hr)
    have hpeel : ∀ t (full : List (List (BWMove (LayeredVertex k m 20))))
        (Cs : BWConfig (LayeredVertex k m 20)),
        (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr Cs full.flatten C₁ →
        Cs.card ≤ K →
        (∀ ch ∈ full, ∃ S : Finset (LayeredVertex k m 20), S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S) →
        9 * t * K ≤ (activeVerts full.flatten ∩ layerSet k m i'.castSucc).card →
        t * 4 ^ r ≤ full.length := by
      intro t
      induction t with
      | zero => exact fun _ _ _ _ _ _ => by simp
      | succ t iht =>
        intro full Cs hrun_f hCs hfsupp hfcard
        obtain ⟨c, suf, Cm, rfl, hrun_c, hrun_s, hlow, hhigh⟩ :=
          peel_active_prefix hKK full Cs C₁ (layerSet k m i'.castSucc) (8 * K) (by omega)
            hrun_f hfsupp (by nlinarith)
        have hCm := card_le_of_blackWhitePebbleGame_mTr hrun_c hCs
        have hlen_c := ih c Cs Cm hrun_c hCs hCm
          (fun ch hch => hfsupp ch (List.mem_append_left suf hch)) hlow
        have hle_u : (activeVerts (c ++ suf).flatten ∩ layerSet k m i'.castSucc).card ≤
            (activeVerts c.flatten ∩ layerSet k m i'.castSucc).card +
            (activeVerts suf.flatten ∩ layerSet k m i'.castSucc).card := by
          rw [List.flatten_append, activeVerts_append]
          finset_card
        have hlen_s := iht suf Cm hrun_s hCm
          (fun ch hch => hfsupp ch (List.mem_append_right c hch)) (by nlinarith)
        simp only [List.length_append]
        nlinarith
    simpa only [pow_succ'] using hpeel 4 sub C₀ hrun hC₀ hsub_supp hexp_next

/-- **Chunked black-white pebbling length lower bound** on `layeredExpanderDAG`: if `f` induces a
`(m / 100, 6)`-vertex expander and `8 * K ≤ m / 100` (`K' ≤ K`, `1 ≤ K`), any chunked visiting
black-white pebbling has at least `4 ^ k` chunks. -/
theorem le_length_of_chunkedBWPebbling_layeredExpanderDAG {k m K K' len : ℕ}
    (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    (hexp : Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) (m / 100) 6)
    (hK1 : 1 ≤ K) (hKK : K' ≤ K) (hmK : 8 * K ≤ m / 100)
    (hchunk : ChunkedBWPebbling (layeredExpanderDAG k m hm f) K K' len
      (layeredExpanderDAGSink k m hm)) :
    4 ^ k ≤ len := by
  obtain ⟨chunks, hlen, hsupp, _, _, _, hflat, h1, htC, h2⟩ := hchunk
  have hrun_full : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr
      .empty chunks.flatten .empty := hflat ▸ LTS.MTr.comp _ h1 h2
  have htop_act := topNode_active_of_sink hm f hrun_full <| hflat ▸ (mem_activeVerts.2 <|
    active_of_visited h1 h2 htC (by simp [BWConfig.pebbles, BWConfig.empty])
      (by simp [BWConfig.pebbles, BWConfig.empty]))
  exact (layer_active_length_ge hm hexp hK1 hKK hmK k ⟨k, Nat.lt_succ_self k⟩ le_rfl chunks
    .empty .empty hrun_full (by simp) (by simp) hsupp <|
      (hmK.trans (Nat.div_le_self m 100)).trans <|
        (by simp [layerSet, Finset.card_image_of_injective _ (primary_injective _)] :
          m ≤ (layerSet k m ⟨k, Nat.lt_succ_self k⟩).card).trans <|
        Finset.card_le_card fun _ hx => let ⟨u, _, h⟩ := Finset.mem_image.1 hx
          Finset.mem_inter.2 ⟨h ▸ htop_act u, hx⟩).trans hlen

/-- **Resolution proof-length lower bound** on `xorPebbling (layeredExpanderDAG k m hm f) sink`:
whenever `f` defines a `(m / 100, 6)`-vertex expander and clause space `s` satisfies
`8 * (2 * s + 4) ≤ m / 100`, every space-`s` length-`L` Resolution refutation satisfies
`4 ^ k ≤ L + 1`. -/
theorem length_lowerBound_xorPebbling_layeredExpanderDAG {k m s L : ℕ} (hm : 1 ≤ m)
    {f : Fin m → Fin 20 → Fin m}
    (hexp : Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) (m / 100) 6)
    (h : (xorPebbling (layeredExpanderDAG k m hm f)
      (layeredExpanderDAGSink k m hm)).RefutableInSpaceAndTime s L)
    (hmK : 8 * (2 * s + 4) ≤ m / 100) : 4 ^ k ≤ L + 1 :=
  le_length_of_chunkedBWPebbling_layeredExpanderDAG hm hexp (by omega) (by omega) hmK
    (chunkedBWPebbling_of_refutableInSpaceAndTime_xorPebbling
      (layeredExpanderDAG_irrefl k m hm f) (layeredExpanderDAG_inDeg_le_two k m hm f) h)

/-- **Unconditional Resolution time–space tradeoff (parametric family)**: for every `k, m` with
`1 ≤ m`, there exists a `20`-left-bounded expander wiring `f` such that
`φ := xorPebbling (layeredExpanderDAG k m hm f) (layeredExpanderDAGSink k m hm)` over
`N ≤ 40 * (k + 1) * m` propositional variables satisfies simultaneously:
1. a single unconstrained Resolution refutation of simultaneous width at most `6` and at most
   `13 * N + 5` lines,
2. small clause-space refutations (`φ.RefutableInSpace (10 * k + 2 * Nat.clog 2 m + 10)`), and
3. exponential proof-length lower bound `4 ^ k ≤ L + 1` for every Resolution refutation in
   clause space `s` satisfying `8 * (2 * s + 4) ≤ m / 100`. -/
theorem unconditional_resolution_time_space_tradeoff (k m : ℕ) (hm : 1 ≤ m) :
    ∃ f : Fin m → Fin 20 → Fin m,
      let G := layeredExpanderDAG k m hm f
      let t := layeredExpanderDAGSink k m hm
      let φ := xorPebbling G t
      let N := Fintype.card (LayeredVertex k m 20 × Bool)
      N ≤ 40 * (k + 1) * m ∧
      (∀ c ∈ φ, c.width ≤ 6) ∧
      (∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 13 * N + 5 ∧ ∀ c ∈ ls, c.width ≤ 6) ∧
      φ.RefutableInSpace (10 * k + 2 * Nat.clog 2 m + 10) ∧
      ∀ s L, φ.RefutableInSpaceAndTime s L → 8 * (2 * s + 4) ≤ m / 100 → 4 ^ k ≤ L + 1 := by
  obtain ⟨f, _, hexp⟩ := exists_bipartite_vertex_expander m
  refine ⟨f, ?_,
    fun _ hc => width_le_of_mem_xorPebbling (layeredExpanderDAG_inDeg_le_two k m hm f) _ hc,
    ?_, ?_, fun _ _ hst hmK => length_lowerBound_xorPebbling_layeredExpanderDAG hm hexp hst hmK⟩
  · rw [Fintype.card_prod, card_layeredVertex, Fintype.card_bool]
    nlinarith [Nat.sub_le m 1]
  · obtain ⟨ls, hls, hnil, hlen, hw⟩ :=
      exists_refutation_xorPebbling (layeredExpanderDAG_wellFounded k m hm f)
        (layeredExpanderDAG_inDeg_le_two k m hm f) (layeredExpanderDAGSink k m hm)
    exact ⟨ls, hls, hnil, by rw [Fintype.card_prod, Fintype.card_bool]; omega, hw⟩
  · exact (refutableInSpace_xorPebbling_of_blackPebblable (layeredExpanderDAG_irrefl k m hm f)
      (layeredExpanderDAG_inDeg_le_two k m hm f)
      (blackPebblable_layeredExpanderDAG k m hm f)).mono (by omega)

/-- **Concrete `2 ^ Ω(N^{1/3})` Resolution time–space separation at `Ω(N^{2/3})` clause space
[BenSassonNordstrom2011], [Nordstrom2013]** (cf. [BenSasson2009] for the variable-space precursor;
sublinear-space regime only, not the superlinear-space [BeameBeckImpagliazzo2016] tradeoff):
for every `n ≥ 1`, taking `k = n` and `m = 131072 * n ^ 2` gives a non-explicit `6`-CNF family
(existential `∃ f` in the expander wiring) over `N ≤ 5242880 * n ^ 2 * (n + 1)` variables
(`O(n ^ 3)`) that simultaneously has:
- a single unconstrained Resolution refutation of simultaneous linear size (`≤ 13 * N + 5`) and
  width `≤ 6`,
- small clause-space refutations in space `14 * n + 44` (`O(N^{1/3})`), and
- exponential length lower bound `4 ^ n ≤ L + 1` for every refutation using clause space
  `s ≤ 64 * n ^ 2` (`Ω(N^{2/3})`, strictly exceeding `14 * n + 44` for every `n ≥ 1`). -/
theorem exists_exponential_time_space_tradeoff (n : ℕ) (hn : 1 ≤ n) :
    let m := 131072 * n ^ 2
    have hm : 1 ≤ m := by
      have h1 : 1 ≤ n ^ 2 := one_le_pow₀ hn
      dsimp only [m]
      omega
    ∃ f : Fin m → Fin 20 → Fin m,
      let G := layeredExpanderDAG n m hm f
      let t := layeredExpanderDAGSink n m hm
      let φ := xorPebbling G t
      let N := Fintype.card (LayeredVertex n m 20 × Bool)
      N ≤ 5242880 * n ^ 2 * (n + 1) ∧
      (∀ c ∈ φ, c.width ≤ 6) ∧
      (∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 13 * N + 5 ∧ ∀ c ∈ ls, c.width ≤ 6) ∧
      φ.RefutableInSpace (14 * n + 44) ∧
      ∀ s L, φ.RefutableInSpaceAndTime s L → s ≤ 64 * n ^ 2 → 4 ^ n ≤ L + 1 := by
  intro m hm
  obtain ⟨f, hN, hw, href, hsp, hlb⟩ := unconditional_resolution_time_space_tradeoff n m hm
  have hclog : Nat.clog 2 m ≤ 17 + 2 * n :=
    (Nat.clog_le_iff_le_pow (by decide)).2 <| by
      rw [pow_add, mul_comm 2 n, pow_mul]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
  exact ⟨f, hN.trans_eq (by ring), hw, href, hsp.mono (by omega),
    fun s L hst hs => hlb s L hst (by have := one_le_pow₀ (n := 2) hn; dsimp only [m]; omega)⟩

end ActiveLowerBound

end Cslib.Logic.PL.CNF.PebblingSpace
