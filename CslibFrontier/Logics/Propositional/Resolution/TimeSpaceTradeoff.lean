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
  have h13 : 6 * 4 * 3 ^ 7 * (6 * a) ^ 13 ≤ m ^ 13 := calc
    6 * 4 * 3 ^ 7 * (6 * a) ^ 13 = (6 * 4 * 3 ^ 7 * 6 ^ 13) * a ^ 13 := by rw [mul_pow]; ring
    _ ≤ 100 ^ 13 * a ^ 13 := Nat.mul_le_mul_right _ (by decide)
    _ = (100 * a) ^ 13 := (mul_pow 100 a 13).symm
    _ ≤ m ^ 13 := Nat.pow_le_pow_left ha100 13
  have hbig :
      (4 ^ a * (m.choose a * m.choose (6 * a) * (6 * a) ^ (20 * a))) * (6 * a) ^ (7 * a) ≤
        m ^ (20 * a) * (6 * a) ^ (7 * a) := calc
    (4 ^ a * (m.choose a * m.choose (6 * a) * (6 * a) ^ (20 * a))) * (6 * a) ^ (7 * a)
        = 4 ^ a * 6 ^ a * (m.choose a * a ^ a) *
            (m.choose (6 * a) * (6 * a) ^ (6 * a)) * (6 * a) ^ (20 * a) := by
          rw [show 7 * a = a + 6 * a by omega, pow_add, mul_pow]; ring
    _ ≤ 4 ^ a * 6 ^ a * (3 * m) ^ a * (3 * m) ^ (6 * a) * (6 * a) ^ (20 * a) := by gcongr
    _ = (6 * 4 * 3 ^ 7 * (6 * a) ^ 13) ^ a * m ^ (7 * a) * (6 * a) ^ (7 * a) := by
          rw [show (6 * a) ^ (20 * a) = (6 * a) ^ (13 * a) * (6 * a) ^ (7 * a) by
            rw [← pow_add, show 13 * a + 7 * a = 20 * a by omega]]
          rw [show 7 * a = a + 6 * a by omega, show (3 : ℕ) ^ 7 = 3 ^ 1 * 3 ^ 6 by decide]
          simp only [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (m ^ 13) ^ a * m ^ (7 * a) * (6 * a) ^ (7 * a) := by gcongr
    _ = m ^ (20 * a) * (6 * a) ^ (7 * a) := by
          rw [← pow_mul, ← pow_add, show 13 * a + 7 * a = 20 * a by omega]
  have hcore := Nat.le_of_mul_le_mul_right hbig (pow_pos (by omega : 0 < 6 * a) (7 * a))
  calc 4 ^ a * (Cslib.Bipartite.badMaps m m 20 a (6 * a)).card
      ≤ 4 ^ a * (m.choose a * m.choose (6 * a) * ((6 * a) ^ (20 * a) * m ^ (20 * (m - a)))) :=
        Nat.mul_le_mul_left _ (Cslib.Bipartite.card_badMaps_le m m 20 a (6 * a))
    _ = (4 ^ a * (m.choose a * m.choose (6 * a) * (6 * a) ^ (20 * a))) * m ^ (20 * (m - a)) := by
        ring
    _ ≤ m ^ (20 * a) * m ^ (20 * (m - a)) := Nat.mul_le_mul_right _ hcore
    _ = m ^ (20 * m) := by rw [← pow_add, show 20 * a + 20 * (m - a) = 20 * m by omega]

private theorem isLeftBounded_of_fun {m : ℕ} (f : Fin m → Fin 20 → Fin m) :
    Cslib.Bipartite.IsLeftBounded (fun u v => ∃ j, f u j = v) 20 := fun u => by
  have hsub : Finset.bipartiteAbove (fun u v => ∃ j : Fin 20, f u j = v) Finset.univ u ⊆
      Finset.univ.image (f u) := fun v hv => by
    obtain ⟨_, j, rfl⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Existence of a `20`-left-bounded bipartite `(m / 100, 6)`-vertex expander over `Fin m`. -/
theorem exists_bipartite_vertex_expander (m : ℕ) :
    ∃ f : Fin m → Fin 20 → Fin m,
      let B : Fin m → Fin m → Prop := fun u v => ∃ j, f u j = v
      Cslib.Bipartite.IsLeftBounded B 20 ∧ Cslib.Bipartite.IsVertexExpander B (m / 100) 6 := by
  classical
  by_cases hm : m < 100
  · refine ⟨fun u _ => u, isLeftBounded_of_fun _, fun S hS => ?_⟩
    have hSc : S.card = 0 := by omega
    simp [hSc]
  · push Not at hm
    let allBad : Finset (Fin m → Fin 20 → Fin m) :=
      (Finset.Ico 1 (m / 100 + 1)).biUnion fun a => Cslib.Bipartite.badMaps m m 20 a (6 * a)
    have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin m → Fin 20 → Fin m)).card := by
      have hcard_univ : (Finset.univ : Finset (Fin m → Fin 20 → Fin m)).card = m ^ (20 * m) := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
      rw [hcard_univ]
      refine Finset.card_biUnion_le.trans_lt
        (Nat.sum_Ico_lt_of_four_pow_mul_le (m / 100) _ (pow_pos (by omega) _) _ fun a ha => ?_)
      obtain ⟨ha1, ha2⟩ := Finset.mem_Ico.1 ha
      exact four_pow_mul_card_badExpanderA_le ha1 (by omega)
    obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
    refine ⟨f, isLeftBounded_of_fun f, fun S hS => ?_⟩
    by_cases hSe : S.card = 0
    · simp [hSe]
    · by_contra hlt
      have hlt_nat : (Cslib.Bipartite.neighbors (fun u v => ∃ j : Fin 20, f u j = v) S).card <
          6 * S.card := by
        by_contra! hge
        exact hlt (by exact_mod_cast hge)
      obtain ⟨T, hsubT, hcardT⟩ := Finset.exists_superset_card_eq hlt_nat.le
        (by rw [Fintype.card_fin]; omega)
      have hf_badA : f ∈ Cslib.Bipartite.badMaps m m 20 S.card (6 * S.card) :=
        Cslib.Bipartite.mem_badMaps.2 ⟨S, rfl, T, hcardT, fun u hu j => hsubT (by
          dsimp only [Cslib.Bipartite.neighbors]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨u, hu, j, rfl⟩)⟩
      exact hf_not (Finset.mem_biUnion.2 ⟨S.card, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hf_badA⟩)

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

private theorem log2_lt_five (h : Fin 20) : Nat.log2 h.val < 5 := by
  by_cases hv0 : h.val = 0
  · rw [hv0, Nat.log2_zero]; decide
  · exact (Nat.log2_lt hv0).2 (by have := h.isLt; omega)

private theorem log2_two_mul_add_bit {x b : ℕ} (hx : 1 ≤ x) (hb : b ≤ 1) :
    Nat.log2 (2 * x + b) = Nat.log2 x + 1 := by
  have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le (by omega)
  have h2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have hlo : Nat.log2 x + 1 ≤ Nat.log2 (2 * x + b) :=
    (Nat.le_log2 (by omega)).2 (by rw [pow_succ']; omega)
  have hhi : Nat.log2 (2 * x + b) < Nat.log2 x + 2 :=
    (Nat.log2_lt (by omega)).2 (by rw [pow_succ']; omega)
  omega

private theorem log2_lt_clog_of_lt {m x : ℕ} (hm : 2 ≤ m) (hx : x < m) :
    Nat.log2 x < Nat.clog 2 m := by
  by_cases hx0 : x = 0
  · subst hx0; rw [Nat.log2_zero]; exact Nat.clog_pos (by decide) hm
  · exact (Nat.log2_lt hx0).2 (hx.trans_le (Nat.le_pow_clog (by decide) m))

private theorem vertexRank_lt_of_adj {k m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {u v : LayeredVertex k m 20} (h : (layeredExpanderDAG k m hm f).Adj u v) :
    vertexRank u < vertexRank v := by
  change u ∈ layeredExpanderChildren hm f v at h
  cases v with
  | primary i iv =>
    dsimp only [layeredExpanderChildren] at h
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceDIte, List.not_mem_nil] at h
    · simp only [hi, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        · dsimp only [gadgetNode, vertexRank]
          simp only [show ¬ (2 ≤ 1) by decide, show ¬ (3 ≤ 1) by decide, ↓reduceDIte,
            show (2 : ℕ) < 20 by decide, show (3 : ℕ) < 20 by decide,
            show Nat.log2 2 = 1 by decide, show Nat.log2 3 = 1 by decide]
          omega
  | gadget i iv gh ghh =>
    have hgadget (b : ℕ) (hb : b ≤ 1) :
        vertexRank (gadgetNode f i iv (2 * gh.val + b)) < vertexRank (.gadget i iv gh ghh) := by
      dsimp only [gadgetNode, vertexRank]
      rw [dite_eq_right (by omega)]
      split_ifs with hlt
      · have hl1 := log2_lt_five ⟨2 * gh.val + b, hlt⟩
        have hl2 := log2_two_mul_add_bit (by omega : 1 ≤ gh.val) hb
        dsimp only [vertexRank] at hl1 ⊢; omega
      · have hl := log2_lt_five gh
        dsimp only [vertexRank, Fin.val_castSucc]; omega
    rcases List.mem_cons.1 h with rfl | h'
    · exact hgadget 0 (by omega)
    · rw [List.mem_singleton.1 h']; exact hgadget 1 le_rfl
  | topTree x hx =>
    have htop (b : ℕ) (hb : b ≤ 1) :
        vertexRank (topNode (k := k) hm (2 * x.val + b)) < vertexRank (k := k) (.topTree x hx) := by
      have hm2 : 2 ≤ m := by have := x.isLt; omega
      have hlt1 := log2_lt_clog_of_lt hm2 x.isLt
      have hstep := log2_two_mul_add_bit hx hb
      dsimp only [topNode, vertexRank]
      split_ifs with hlt
      · have hlt2 := log2_lt_clog_of_lt hm2 hlt.2
        dsimp only [vertexRank]; omega
      · dsimp only [vertexRank]; omega
    rcases List.mem_cons.1 h with rfl | h'
    · exact htop 0 (by omega)
    · rw [List.mem_singleton.1 h']; exact htop 1 le_rfl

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
  have hsub : Finset.univ.filter ((layeredExpanderDAG k m hm f).Adj · v) ⊆
      (layeredExpanderChildren hm f v).toFinset := fun u hu =>
    List.mem_toFinset.2 (Finset.mem_filter.1 hu).2
  have hlen : (layeredExpanderChildren hm f v).length ≤ 2 := by
    cases v with
    | primary i _ => dsimp only [layeredExpanderChildren]; split_ifs <;> simp
    | gadget _ _ _ _ => simp [layeredExpanderChildren]
    | topTree _ _ => simp [layeredExpanderChildren]
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hlen)

private theorem vertexRank_sink_le {k m : ℕ} (hm : 1 ≤ m) :
    vertexRank (layeredExpanderDAGSink k m hm) ≤ 5 * k + Nat.clog 2 m := by
  dsimp only [layeredExpanderDAGSink, topNode]
  split_ifs with hlt
  · have hl1 : Nat.log2 1 = 0 := by decide
    simp only [vertexRank, hl1, Nat.sub_zero]; omega
  · simp only [vertexRank]; omega

/-- **Black pebbling upper bound** on `layeredExpanderDAG`: the sink is pebblable with at most
`5 * k + Nat.clog 2 m + 2` black pebbles. -/
theorem blackPebblable_layeredExpanderDAG (k m : ℕ) (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m) :
    BlackPebblable (layeredExpanderDAG k m hm f) (5 * k + Nat.clog 2 m + 2)
      (layeredExpanderDAGSink k m hm) := by
  have hrank : ∀ r : ℕ, ∀ v : LayeredVertex k m 20, vertexRank v ≤ r →
      BlackPebblable (layeredExpanderDAG k m hm f) (r + 2) v := by
    intro r
    induction r with
    | zero =>
      intro v hr
      have hsrc : ∀ u, ¬ (layeredExpanderDAG k m hm f).Adj u v := fun u hu => by
        have := vertexRank_lt_of_adj hm f hu; omega
      exact (blackPebblable_one_of_source hsrc).mono (by omega)
    | succ r ih =>
      intro v hr
      let ps := Finset.univ.filter ((layeredExpanderDAG k m hm f).Adj · v)
      have hps_card : ps.card ≤ 2 := layeredExpanderDAG_inDeg_le_two k m hm f v
      refine BlackPebblable.of_forall_adj (s := r + 2) ps
        (fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩) ?_ ?_ ?_
      · intro u hu
        have hu_adj := (Finset.mem_filter.1 hu).2
        have hu_rank := vertexRank_lt_of_adj hm f hu_adj
        exact ih u (by omega)
      · omega
      · omega
  exact hrank _ _ (vertexRank_sink_le hm)

end LayeredDAG

/-! ### 2. Active-vertex layer recursion and unconditional Resolution time–space tradeoff -/

section ActiveLowerBound

private theorem mem_pebbles_of_placeBlack_or_white {V : Type*} [DecidableEq V] {G : Digraph V}
    {K : ℕ} {C D : BWConfig V} {ms : List (BWMove V)} {v : V}
    (h : (blackWhitePebbleGame G K).MTr C ms D) (hvC : v ∉ C.black) (hvD : v ∈ D.black) :
    BWMove.placeBlack v ∈ ms := by
  induction h with
  | refl => exact absurd hvD hvC
  | @stepL C₁ m C₂ _ _ htr _ ih =>
    by_cases hv₂ : v ∈ C₂.black
    · cases htr.1 with
      | @placeBlack w _ =>
        rcases Finset.mem_insert.1 hv₂ with rfl | hw
        · exact List.mem_cons_self
        · exact absurd hw hvC
      | removeBlack => exact absurd (Finset.mem_of_mem_erase hv₂) hvC
      | placeWhite => exact absurd hv₂ hvC
      | removeWhite => exact absurd hv₂ hvC
    · exact List.mem_cons_of_mem _ (ih hv₂ hvD)

private theorem removeWhite_of_mem_white {V : Type*} [DecidableEq V] {G : Digraph V}
    {K : ℕ} {C D : BWConfig V} {ms : List (BWMove V)} {v : V}
    (h : (blackWhitePebbleGame G K).MTr C ms D) (hvC : v ∈ C.white) (hvD : v ∉ D.white) :
    BWMove.removeWhite v ∈ ms := by
  induction h with
  | refl => exact absurd hvC hvD
  | @stepL C₁ m C₂ _ _ htr _ ih =>
    by_cases hv₂ : v ∈ C₂.white
    · exact List.mem_cons_of_mem _ (ih hv₂ hvD)
    · cases htr.1 with
      | placeBlack => exact absurd hvC hv₂
      | removeBlack => exact absurd hvC hv₂
      | placeWhite => exact absurd (Finset.mem_insert_of_mem hvC) hv₂
      | @removeWhite w _ =>
        by_cases hvw : v = w
        · subst hvw
          exact List.mem_cons_self
        · exact absurd (Finset.mem_erase.2 ⟨hvw, hvC⟩) hv₂

private theorem active_of_visited {V : Type*} [DecidableEq V] {G : Digraph V} {K : ℕ}
    {C D E : BWConfig V} {ms₁ ms₂ : List (BWMove V)} {v : V}
    (h₁ : (blackWhitePebbleGame G K).MTr C ms₁ D)
    (h₂ : (blackWhitePebbleGame G K).MTr D ms₂ E)
    (hvD : v ∈ D.pebbles) (hvC : v ∉ C.pebbles) (hvE : v ∉ E.pebbles) :
    BWMove.placeBlack v ∈ ms₁ ++ ms₂ ∨ BWMove.removeWhite v ∈ ms₁ ++ ms₂ := by
  rcases Finset.mem_union.1 hvD with hDb | hDw
  · have hnotC : v ∉ C.black := fun hc => hvC (Finset.mem_union_left _ hc)
    exact Or.inl (List.mem_append_left _ (mem_pebbles_of_placeBlack_or_white h₁ hnotC hDb))
  · have hnotE : v ∉ E.white := fun he => hvE (Finset.mem_union_right _ he)
    exact Or.inr (List.mem_append_right _ (removeWhite_of_mem_white h₂ hDw hnotE))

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
  · rintro ⟨m, ⟨hm, ha⟩, rfl⟩
    cases m with
    | placeBlack _ => exact Or.inl hm
    | removeWhite _ => exact Or.inr hm
    | _ => cases ha
  · rintro (h | h)
    · exact ⟨.placeBlack v, ⟨h, rfl⟩, rfl⟩
    · exact ⟨.removeWhite v, ⟨h, rfl⟩, rfl⟩

private theorem activeVerts_append {V : Type*} [DecidableEq V] (ms₁ ms₂ : List (BWMove V)) :
    activeVerts (ms₁ ++ ms₂) = activeVerts ms₁ ∪ activeVerts ms₂ := by
  ext v; simp only [Finset.mem_union, mem_activeVerts, List.mem_append]; tauto

private theorem card_activeVerts_append_inter {V : Type*} [DecidableEq V]
    (ms₁ ms₂ : List (BWMove V)) (A : Finset V) :
    (activeVerts (ms₁ ++ ms₂) ∩ A).card =
      (activeVerts ms₁ ∩ A).card + (activeVerts ms₂ ∩ (A \ activeVerts ms₁)).card := by
  have heq : activeVerts (ms₁ ++ ms₂) ∩ A =
      (activeVerts ms₁ ∩ A) ∪ (activeVerts ms₂ ∩ (A \ activeVerts ms₁)) := by
    ext v
    simp only [activeVerts_append, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (activeVerts ms₁ ∩ A) (activeVerts ms₂ ∩ (A \ activeVerts ms₁)) :=
    Finset.disjoint_left.2 fun _ h1 h2 =>
      (Finset.mem_sdiff.1 (Finset.mem_inter.1 h2).2).2 (Finset.mem_inter.1 h1).1
  rw [heq, Finset.card_union_of_disjoint hdisj]

private theorem activeVerts_subset_of_support {V : Type*} [DecidableEq V] {ms : List (BWMove V)}
    {S : Finset V} (h : ∀ m ∈ ms, m.vertex ∈ S) : activeVerts ms ⊆ S := fun v hv => by
  rcases mem_activeVerts.1 hv with hm | hm
  · exact h (.placeBlack v) hm
  · exact h (.removeWhite v) hm

private theorem visited_pred_of_active {V : Type*} [DecidableEq V] {G : Digraph V} {K : ℕ}
    {C₀ C₁ : BWConfig V} {ms : List (BWMove V)} (h : (blackWhitePebbleGame G K).MTr C₀ ms C₁)
    {v u : V} (hv : v ∈ activeVerts ms) (huv : G.Adj u v) :
    ∃ ms₁ ms₂ D, ms₁ ++ ms₂ = ms ∧
      (blackWhitePebbleGame G K).MTr C₀ ms₁ D ∧
      (blackWhitePebbleGame G K).MTr D ms₂ C₁ ∧
      u ∈ D.pebbles := by
  have hmem : BWMove.placeBlack v ∈ ms ∨ BWMove.removeWhite v ∈ ms := mem_activeVerts.1 hv
  clear hv
  induction h with
  | refl => simp only [List.not_mem_nil, or_self] at hmem
  | @stepL Ca m Cb ms' Cc htr hrest ih =>
    by_cases hhead : m = .placeBlack v ∨ m = .removeWhite v
    · have hu_peb : u ∈ Ca.pebbles := by
        rcases hhead with rfl | rfl
        · cases htr.1 with
          | placeBlack hpred => exact hpred u huv
        · cases htr.1 with
          | removeWhite hpred => exact hpred u huv
      exact ⟨[], m :: ms', Ca, rfl, .refl, .stepL htr hrest, hu_peb⟩
    · have htail : BWMove.placeBlack v ∈ ms' ∨ BWMove.removeWhite v ∈ ms' := by
        rcases hmem with hm | hm
        · rcases List.mem_cons.1 hm with rfl | hm'
          · exact absurd (Or.inl rfl) hhead
          · exact Or.inl hm'
        · rcases List.mem_cons.1 hm with rfl | hm'
          · exact absurd (Or.inr rfl) hhead
          · exact Or.inr hm'
      obtain ⟨ms₁', ms₂, D, hflat, h1, h2, huD⟩ := ih htail
      exact ⟨m :: ms₁', ms₂, D, by simp only [List.cons_append, hflat], .stepL htr h1, h2, huD⟩

private theorem active_pred_of_active {V : Type*} [DecidableEq V] {G : Digraph V} {K : ℕ}
    {C₀ C₁ : BWConfig V} {ms : List (BWMove V)} (h : (blackWhitePebbleGame G K).MTr C₀ ms C₁)
    {v u : V} (hv : v ∈ activeVerts ms) (huv : G.Adj u v)
    (hnot : u ∉ C₀.pebbles ∪ C₁.pebbles) : u ∈ activeVerts ms := by
  obtain ⟨ms₁, ms₂, D, rfl, h1, h2, huD⟩ := visited_pred_of_active h hv huv
  have h0 : u ∉ C₀.pebbles := fun h' => hnot (Finset.mem_union_left _ h')
  have h1' : u ∉ C₁.pebbles := fun h' => hnot (Finset.mem_union_right _ h')
  exact mem_activeVerts.2 (active_of_visited h1 h2 huD h0 h1')

/-- Generic binary-heap active-vertex descent: if `node 1` is active and every `2 ≤ x < hi` is
an unpebbled predecessor of `node (x / 2)`, then every `node x` (`1 ≤ x < hi`) is active. -/
private theorem heap_active_of_root {V : Type*} [DecidableEq V] {G : Digraph V} {K hi : ℕ}
    {C₀ C₁ : BWConfig V} {ms : List (BWMove V)}
    (hrun : (blackWhitePebbleGame G K).MTr C₀ ms C₁) (node : ℕ → V)
    (hroot : node 1 ∈ activeVerts ms)
    (hadj : ∀ x, 2 ≤ x → x < hi → G.Adj (node x) (node (x / 2)))
    (hnot : ∀ x, 2 ≤ x → x < hi → node x ∉ C₀.pebbles ∪ C₁.pebbles) :
    ∀ x, 1 ≤ x → x < hi → node x ∈ activeVerts ms := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx1 hxhi
    by_cases hx1' : x = 1
    · exact hx1' ▸ hroot
    · exact active_pred_of_active hrun (ih (x / 2) (by omega) (by omega) (by omega))
        (hadj x (by omega) hxhi) (hnot x (by omega) hxhi)

private theorem topNode_adj {k m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {x : ℕ} (hx2 : 2 ≤ x) (hx2m : x < 2 * m) :
    (layeredExpanderDAG k m hm f).Adj (topNode hm x) (topNode hm (x / 2)) := by
  have hp : 1 ≤ x / 2 ∧ x / 2 < m := by omega
  change topNode hm x ∈ layeredExpanderChildren hm f (topNode hm (x / 2))
  rw [topNode, dite_eq_left hp]
  dsimp only [layeredExpanderChildren]
  rcases (show 2 * (x / 2) = x ∨ 2 * (x / 2) + 1 = x by omega) with hc | hc <;> simp [hc]

private theorem topNode_active_of_sink {k m K : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr .empty ms .empty)
    (hsink : layeredExpanderDAGSink k m hm ∈ activeVerts ms) :
    ∀ u : Fin m, LayeredVertex.primary ⟨k, Nat.lt_succ_self k⟩ u ∈ activeVerts ms := by
  have hall := heap_active_of_root hrun (topNode (k := k) hm) hsink
    (fun _ hx2 hx2m => topNode_adj hm f hx2 hx2m)
    (fun _ _ _ => by simp [BWConfig.pebbles, BWConfig.empty])
  intro u
  have hnode : topNode (k := k) hm (m + u.val) = .primary ⟨k, Nat.lt_succ_self k⟩ u := by
    rw [topNode, dite_eq_right (by omega)]
    congr 1; ext; simp [Nat.mod_eq_of_lt u.isLt]
  exact hnode ▸ hall (m + u.val) (by omega) (by have := u.isLt; omega)

private def inGadgetScope {k m : ℕ} (i : Fin k) (u : Fin m) : LayeredVertex k m 20 → Bool
  | .primary i' u' => decide (i' = i.succ ∧ u' = u)
  | .gadget i' u' _ _ => decide (i' = i ∧ u' = u)
  | .topTree _ _ => false

private def gadgetScope {k m : ℕ} (i : Fin k) (u : Fin m) : Finset (LayeredVertex k m 20) :=
  Finset.univ.filter (fun x => inGadgetScope i u x = true)

private theorem mem_gadgetScope {k m : ℕ} {i : Fin k} {u : Fin m} {x : LayeredVertex k m 20} :
    x ∈ gadgetScope i u ↔
      match x with
      | .primary i' u' => i' = i.succ ∧ u' = u
      | .gadget i' u' _ _ => i' = i ∧ u' = u
      | .topTree _ _ => False := by
  simp only [gadgetScope, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x <;> simp only [inGadgetScope, decide_eq_true_eq, Bool.false_eq_true]

private theorem gadgetScope_disjoint {k m : ℕ} {i : Fin k} {u u' : Fin m} (hne : u ≠ u') :
    Disjoint (gadgetScope i u) (gadgetScope i u') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  rw [mem_gadgetScope] at hx hx'
  cases x with
  | primary _ _ => exact hne (hx.2.symm.trans hx'.2)
  | gadget _ _ _ _ => exact hne (hx.2.symm.trans hx'.2)
  | topTree _ _ => exact hx

private theorem gadgetScope_disjoint_prev {k m : ℕ} (i : Fin k) (u : Fin m) :
    Disjoint (gadgetScope i u) (Finset.univ.image (LayeredVertex.primary i.castSucc)) := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hx'
  rw [mem_gadgetScope] at hx
  exact absurd (congrArg Fin.val hx.1) (by simp)

private theorem gadgetNode_adj {k m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 20 → Fin m)
    (i : Fin k) (u : Fin m) {x : ℕ} (hx2 : 2 ≤ x) (hx40 : x < 40) :
    (layeredExpanderDAG k m hm f).Adj (gadgetNode f i u x) (gadgetNode f i u (x / 2)) := by
  change gadgetNode f i u x ∈ layeredExpanderChildren hm f (gadgetNode f i u (x / 2))
  by_cases hp1 : x / 2 = 1
  · rw [gadgetNode, dite_eq_left (by omega)]
    dsimp only [layeredExpanderChildren]
    simp only [Fin.val_succ, Nat.add_sub_cancel]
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
      LayeredVertex.primary i.castSucc (f u j) ∈ activeVerts ms := by
  have hall := heap_active_of_root (hi := 20) hrun (gadgetNode f i u)
    (by simpa [gadgetNode] using hu)
    (fun _ hx2 hx20 => gadgetNode_adj hm f i u hx2 (by omega))
    (fun x _ hx20 => Finset.disjoint_right.1 hdisj <| by
      rw [mem_gadgetScope]; dsimp only [gadgetNode]; split_ifs <;> exact ⟨rfl, rfl⟩)
  intro j hnot
  have hleaf : gadgetNode f i u (20 + j.val) = .primary i.castSucc (f u j) := by
    rw [gadgetNode, dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 2; ext; simp [Nat.mod_eq_of_lt j.isLt]
  exact hleaf ▸ active_pred_of_active hrun
    (hall ((20 + j.val) / 2) (by omega) (by omega))
    (gadgetNode_adj hm f i u (by omega) (by have := j.isLt; omega))
    (hleaf.symm ▸ hnot)

private theorem primary_injective {k m c : ℕ} (i : Fin (k + 1)) :
    Function.Injective (LayeredVertex.primary (k := k) (m := m) (c := c) i) :=
  fun _ _ h => by cases h; rfl

private def layerSet (k m : ℕ) (i : Fin (k + 1)) : Finset (LayeredVertex k m 20) :=
  Finset.univ.image (LayeredVertex.primary i)

private theorem card_dirty_le_bdy_g {k m : ℕ} (i : Fin k) (S : Finset (Fin m))
    (Bdy : Finset (LayeredVertex k m 20)) :
    (S \ S.filter (fun u => Disjoint Bdy (gadgetScope i u))).card ≤
      (Bdy.filter fun x => ∃ u : Fin m, x ∈ gadgetScope i u).card := by
  let S_dirty := S \ S.filter (fun u => Disjoint Bdy (gadgetScope i u))
  let Bdy_g := Bdy.filter fun x => ∃ u : Fin m, x ∈ gadgetScope i u
  have hmap : ∀ u ∈ S_dirty, ∃ x ∈ Bdy_g, x ∈ gadgetScope i u := fun u hu => by
    have hnd := Finset.mem_sdiff.1 hu
    have hndisj : ¬ Disjoint Bdy (gadgetScope i u) := fun h =>
      hnd.2 (Finset.mem_filter.2 ⟨hnd.1, h⟩)
    obtain ⟨x, hxB, hxg⟩ := Finset.not_disjoint_iff.1 hndisj
    exact ⟨x, Finset.mem_filter.2 ⟨hxB, u, hxg⟩, hxg⟩
  choose gx hgx_in hgx_sc using fun u : { u // u ∈ S_dirty } => hmap u.val u.property
  have hinj : Function.Injective gx := fun a b hab => by
    by_contra hne
    have hd := gadgetScope_disjoint (i := i) (fun e => hne (Subtype.ext e))
    exact Finset.disjoint_left.1 hd (hgx_sc a) (hab ▸ hgx_sc b)
  calc S_dirty.card = S_dirty.attach.card := Finset.card_attach.symm
    _ = (S_dirty.attach.image gx).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ Bdy_g.card := Finset.card_le_card (Finset.image_subset_iff.2 fun u _ => hgx_in u)

private theorem clean_neighbors_subset_active {k m K : ℕ} (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    {C₀ C₁ : BWConfig (LayeredVertex k m 20)} {ms : List (BWMove (LayeredVertex k m 20))}
    (hrun : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ ms C₁)
    (i : Fin k) {S : Finset (Fin m)}
    (hS_act : ∀ u ∈ S, LayeredVertex.primary i.succ u ∈ activeVerts ms) :
    let Bdy := C₀.pebbles ∪ C₁.pebbles
    let S_clean := S.filter fun u => Disjoint Bdy (gadgetScope i u)
    let N_prim := (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).image
      (LayeredVertex.primary (k := k) (m := m) (c := 20) i.castSucc)
    N_prim \ (Bdy ∩ layerSet k m i.castSucc) ⊆ activeVerts ms ∩ layerSet k m i.castSucc := by
  intro Bdy S_clean N_prim x hx
  obtain ⟨hxN, hxB⟩ := Finset.mem_sdiff.1 hx
  obtain ⟨w, hwN, rfl⟩ := Finset.mem_image.1 hxN
  dsimp only [Cslib.Bipartite.neighbors] at hwN
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwN
  obtain ⟨u, huS, j, rfl⟩ := hwN
  have huSc := Finset.mem_filter.1 huS
  have hnot : LayeredVertex.primary i.castSucc (f u j) ∉ Bdy := fun hmB =>
    hxB (Finset.mem_inter.2 ⟨hmB, Finset.mem_image.2 ⟨f u j, Finset.mem_univ _, rfl⟩⟩)
  exact Finset.mem_inter.2 ⟨gadget_pred_active hm f hrun huSc.2 (hS_act u huSc.1) j hnot,
    Finset.mem_image.2 ⟨f u j, Finset.mem_univ _, rfl⟩⟩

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
    simp only [BWConfig.card] at hC₀ hC₁
    dsimp only [Bdy]
    finset_card [BWConfig.pebbles, hC₀, hC₁]
  let actNext := Finset.univ.filter fun u : Fin m =>
    LayeredVertex.primary i.succ u ∈ activeVerts ms
  have hactNext_card : 8 * K ≤ actNext.card := by
    have heq :
        actNext.image (LayeredVertex.primary i.succ) = activeVerts ms ∩ layerSet k m i.succ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        actNext, layerSet]
      exact ⟨fun ⟨u, hu, hx⟩ => hx ▸ ⟨hu, u, rfl⟩, fun ⟨hx, u, h⟩ => ⟨u, h ▸ hx, h⟩⟩
    rwa [← heq, Finset.card_image_of_injective _ (primary_injective i.succ)] at hact
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hactNext_card
  let Bdy_g := Bdy.filter fun x => ∃ u : Fin m, x ∈ gadgetScope i u
  let Bdy_p := Bdy ∩ layerSet k m i.castSucc
  have hgp_disj : Disjoint Bdy_g Bdy_p := Finset.disjoint_left.2 fun x hg hp => by
    obtain ⟨u, hxu⟩ := (Finset.mem_filter.1 hg).2
    exact Finset.disjoint_left.1 (gadgetScope_disjoint_prev i u) hxu (Finset.mem_inter.1 hp).2
  have hgp_card : Bdy_g.card + Bdy_p.card ≤ 2 * K := by
    have hsub : Bdy_g ∪ Bdy_p ⊆ Bdy :=
      Finset.union_subset (Finset.filter_subset _ _) Finset.inter_subset_left
    finset_card [hgp_disj, hsub, hBdy_card]
  let S_clean := S.filter fun u => Disjoint Bdy (gadgetScope i u)
  have hdirty_le : (S \ S_clean).card ≤ Bdy_g.card := card_dirty_le_bdy_g i S Bdy
  have hS_split : S_clean.card + (S \ S_clean).card = S.card := by
    finset_card [Finset.filter_subset (fun u => Disjoint Bdy (gadgetScope i u)) S]
  have hexp_nat : 6 * S_clean.card ≤
      (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).card := by
    exact_mod_cast hexp S_clean (by omega)
  let N_prim := (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).image
    (LayeredVertex.primary (k := k) (m := m) (c := 20) i.castSucc)
  have hNprim_card : N_prim.card =
      (Cslib.Bipartite.neighbors (fun u v => ∃ j, f u j = v) S_clean).card :=
    Finset.card_image_of_injective _ (primary_injective i.castSucc)
  have hsub_act : N_prim \ Bdy_p ⊆ activeVerts ms ∩ layerSet k m i.castSucc :=
    clean_neighbors_subset_active hm hrun i fun u hu => (Finset.mem_filter.1 (hS_sub hu)).2
  have hfinal : N_prim.card ≤ (activeVerts ms ∩ layerSet k m i.castSucc).card + Bdy_p.card := by
    finset_card [hsub_act]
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
        pre ≠ [] ∧
        (blackWhitePebbleGame G K).MTr C₀ pre.flatten C_mid ∧
        (blackWhitePebbleGame G K).MTr C_mid suf.flatten C₁ ∧
        T ≤ (activeVerts pre.flatten ∩ A).card ∧
        (activeVerts pre.flatten ∩ A).card ≤ T + K
  | [], _, _, _, T, hT, _, _, hle => by
    simp only [List.flatten_nil, activeVerts_nil, Finset.empty_inter, Finset.card_empty] at hle
    omega
  | ch :: rest, C₀, C₁, A, T, hT, hrun, hsupp, hle => by
    obtain ⟨S_ch, hS_card, hS_mv⟩ := hsupp ch List.mem_cons_self
    have hch_card : (activeVerts ch ∩ A).card ≤ K :=
      (Finset.card_le_card (Finset.inter_subset_left.trans
        (activeVerts_subset_of_support hS_mv))).trans (hS_card.trans hKK)
    rw [List.flatten_cons] at hrun hle
    obtain ⟨C_step, h1, h2⟩ := (LTS.MTr.append_iff _).1 hrun
    by_cases hch_ge : T ≤ (activeVerts ch ∩ A).card
    · exact ⟨[ch], rest, C_step, rfl, by simp, by simpa using h1, h2, by simpa using hch_ge,
        by simpa using hch_card.trans (Nat.le_add_left K T)⟩
    · rw [card_activeVerts_append_inter] at hle
      obtain ⟨pre', suf, C_mid, hps, _, h1', h2', hlow', hhigh'⟩ :=
        peel_active_prefix hKK rest C_step C₁ (A \ activeVerts ch) (T - (activeVerts ch ∩ A).card)
          (by omega) h2 (fun x hx => hsupp x (List.mem_cons_of_mem _ hx)) (by omega)
      have hcard_pre := card_activeVerts_append_inter ch pre'.flatten A
      refine ⟨ch :: pre', suf, C_mid, by rw [← hps]; rfl, by simp,
        by rw [List.flatten_cons]; exact LTS.MTr.comp _ h1 h1', h2',
        by rw [List.flatten_cons]; omega, by rw [List.flatten_cons]; omega⟩

private theorem peel_layer_step {k m K K' r : ℕ} (hm : 1 ≤ m) {f : Fin m → Fin 20 → Fin m}
    (hK1 : 1 ≤ K) (hKK : K' ≤ K) {j : Fin (k + 1)}
    (ih : ∀ (sub : List (List (BWMove (LayeredVertex k m 20))))
      (C₀ C₁ : BWConfig (LayeredVertex k m 20)),
      (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr C₀ sub.flatten C₁ →
      C₀.card ≤ K → C₁.card ≤ K →
      (∀ ch ∈ sub, ∃ S : Finset (LayeredVertex k m 20), S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S) →
      8 * K ≤ (activeVerts sub.flatten ∩ layerSet k m j).card → 4 ^ r ≤ sub.length)
    {full : List (List (BWMove (LayeredVertex k m 20)))}
    {Cs C₁ : BWConfig (LayeredVertex k m 20)} (d : ℕ)
    (hrun_f : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr Cs full.flatten C₁)
    (hCs : Cs.card ≤ K)
    (hfsupp : ∀ ch ∈ full, ∃ S : Finset (LayeredVertex k m 20),
      S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S)
    (hfcard : (d + 9) * K ≤ (activeVerts full.flatten ∩ layerSet k m j).card) :
    ∃ (suf : List (List (BWMove (LayeredVertex k m 20))))
      (Cm : BWConfig (LayeredVertex k m 20)),
      4 ^ r + suf.length ≤ full.length ∧ Cm.card ≤ K ∧
      (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr Cm suf.flatten C₁ ∧
      (∀ ch ∈ suf, ∃ S : Finset (LayeredVertex k m 20), S.card ≤ K' ∧ ∀ mv ∈ ch, mv.vertex ∈ S) ∧
      d * K ≤ (activeVerts suf.flatten ∩ layerSet k m j).card := by
  obtain ⟨c, suf, Cm, hsp, _, hrun_c, hrun_s, hlow, hhigh⟩ :=
    peel_active_prefix hKK full Cs C₁ (layerSet k m j) (8 * K) (by omega) hrun_f hfsupp
      (by nlinarith)
  have hCm : Cm.card ≤ K := card_le_of_blackWhitePebbleGame_mTr hrun_c hCs
  have hlen_c := ih c Cs Cm hrun_c hCs hCm
    (fun ch hch => hfsupp ch (hsp ▸ List.mem_append_left suf hch)) hlow
  have hsplit : activeVerts full.flatten ∩ layerSet k m j =
      (activeVerts c.flatten ∩ layerSet k m j) ∪ (activeVerts suf.flatten ∩ layerSet k m j) := by
    rw [← hsp, List.flatten_append, activeVerts_append, Finset.union_inter_distrib_right]
  refine ⟨suf, Cm, by rw [← hsp, List.length_append]; omega, hCm, hrun_s,
    fun ch hch => hfsupp ch (hsp ▸ List.mem_append_right c hch), ?_⟩
  have hmul : (d + 9) * K = d * K + 9 * K := by ring
  finset_card [hsplit, hhigh, hfcard, hmul]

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
  | 0, _, _, sub, _, _, _, _, _, _, hcard => by
    by_cases hsub0 : sub = []
    · subst hsub0
      simp only [List.flatten_nil, activeVerts_nil, Finset.empty_inter, Finset.card_empty] at hcard
      omega
    · rw [pow_zero]
      exact List.length_pos_of_ne_nil hsub0
  | r + 1, i, hr, sub, C₀, C₁, hrun, hC₀, hC₁, hsub_supp, hcard => by
    let i' : Fin k := ⟨i.val - 1, by omega⟩
    have hi_eq : i = i'.succ := by
      ext
      simp only [i', Fin.val_succ]
      omega
    rw [hi_eq] at hcard
    have hri' : r ≤ i'.castSucc.val := by
      have h := hi_eq ▸ hr
      simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
      omega
    have hexp_next := expand_active_layer hm hexp hmK hrun hC₀ hC₁ i' hcard
    have ih := fun sub' C₀' C₁' =>
      layer_active_length_ge hm hexp hK1 hKK hmK r i'.castSucc hri' sub' C₀' C₁'
    obtain ⟨s₁, Cm₁, hl₁, hm₁, hrun_s₁, hs₁_supp, hs₁_card⟩ :=
      peel_layer_step hm hK1 hKK ih 27 hrun hC₀ hsub_supp
        (by simpa only [show 27 + 9 = 36 by rfl] using hexp_next)
    obtain ⟨s₂, Cm₂, hl₂, hm₂, hrun_s₂, hs₂_supp, hs₂_card⟩ :=
      peel_layer_step hm hK1 hKK ih 18 hrun_s₁ hm₁ hs₁_supp
        (by simpa only [show 18 + 9 = 27 by rfl] using hs₁_card)
    obtain ⟨c₄, Cm₃, hl₃, hm₃, hrun_c₄, hc₄_supp, hc₄_card⟩ :=
      peel_layer_step hm hK1 hKK ih 9 hrun_s₂ hm₂ hs₂_supp
        (by simpa only [show 9 + 9 = 18 by rfl] using hs₂_card)
    have h4_4 := ih c₄ Cm₃ C₁ hrun_c₄ hm₃ hC₁ hc₄_supp (by omega)
    rw [pow_succ']
    omega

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
  obtain ⟨chunks, hlen, hsupp, ms₁, ms₂, C_vis, hflat, h1, htC, h2⟩ := hchunk
  have hrun_full : (blackWhitePebbleGame (layeredExpanderDAG k m hm f) K).MTr
      .empty chunks.flatten .empty := by
    rw [← hflat]
    exact LTS.MTr.comp _ h1 h2
  have hsink_act : layeredExpanderDAGSink k m hm ∈ activeVerts chunks.flatten := by
    rw [← hflat, mem_activeVerts]
    exact active_of_visited h1 h2 htC (by simp [BWConfig.pebbles, BWConfig.empty])
      (by simp [BWConfig.pebbles, BWConfig.empty])
  have htop_act : ∀ u : Fin m,
      LayeredVertex.primary ⟨k, Nat.lt_succ_self k⟩ u ∈ activeVerts chunks.flatten :=
    topNode_active_of_sink hm f hrun_full hsink_act
  have hlayer_top :
      8 * K ≤ (activeVerts chunks.flatten ∩ layerSet k m ⟨k, Nat.lt_succ_self k⟩).card := by
    have hsub : layerSet k m ⟨k, Nat.lt_succ_self k⟩ ⊆
        activeVerts chunks.flatten ∩ layerSet k m ⟨k, Nat.lt_succ_self k⟩ := fun x hx => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_inter.2 ⟨htop_act u, hx⟩
    have hcard_top : (layerSet k m ⟨k, Nat.lt_succ_self k⟩).card = m := by
      rw [layerSet, Finset.card_image_of_injective _ (primary_injective _),
        Finset.card_univ, Fintype.card_fin]
    exact (hmK.trans (Nat.div_le_self m 100)).trans (hcard_top.ge.trans (Finset.card_le_card hsub))
  exact (layer_active_length_ge hm hexp hK1 hKK hmK k ⟨k, Nat.lt_succ_self k⟩ le_rfl chunks
    .empty .empty hrun_full (by simp) (by simp) hsupp hlayer_top).trans hlen

/-- **Resolution proof-length lower bound** on `xorPebbling (layeredExpanderDAG k m hm f) sink`:
whenever `f` defines a `(m / 100, 6)`-vertex expander and clause space `s` satisfies
`8 * (2 * s + 4) ≤ m / 100`, every space-`s` length-`L` Resolution refutation satisfies
`4 ^ k ≤ L + 1`. -/
theorem length_lowerBound_xorPebbling_layeredExpanderDAG {k m s L : ℕ} (hm : 1 ≤ m)
    {f : Fin m → Fin 20 → Fin m}
    (hexp : Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) (m / 100) 6)
    (h : (xorPebbling (layeredExpanderDAG k m hm f)
      (layeredExpanderDAGSink k m hm)).RefutableInSpaceAndTime s L)
    (hmK : 8 * (2 * s + 4) ≤ m / 100) : 4 ^ k ≤ L + 1 := by
  have hchunk := chunkedBWPebbling_of_refutableInSpaceAndTime_xorPebbling
    (layeredExpanderDAG_irrefl k m hm f) (layeredExpanderDAG_inDeg_le_two k m hm f) h
  exact le_length_of_chunkedBWPebbling_layeredExpanderDAG hm hexp (by omega) (by omega) hmK hchunk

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
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, card_layeredVertex, Fintype.card_bool]
    have hm1 : m - 1 ≤ m := Nat.sub_le m 1
    calc ((k + 1) * m + k * m * (20 - 2) + (m - 1)) * 2
        ≤ ((k + 1) * m + k * m * 18 + m) * 2 := by omega
      _ ≤ 20 * (k + 1) * m * 2 := by nlinarith
      _ = 40 * (k + 1) * m := by ring
  · intro c hc
    exact width_le_of_mem_xorPebbling (layeredExpanderDAG_inDeg_le_two k m hm f) _ hc
  · obtain ⟨ls, hls, hnil, hlen, hw⟩ :=
      exists_refutation_xorPebbling (layeredExpanderDAG_wellFounded k m hm f)
        (layeredExpanderDAG_inDeg_le_two k m hm f) (layeredExpanderDAGSink k m hm)
    refine ⟨ls, hls, hnil, ?_, hw⟩
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  · have hbp := blackPebblable_layeredExpanderDAG k m hm f
    have hsp := refutableInSpace_xorPebbling_of_blackPebblable
      (layeredExpanderDAG_irrefl k m hm f) (layeredExpanderDAG_inDeg_le_two k m hm f) hbp
    simpa only [show 2 * (5 * k + Nat.clog 2 m + 2) + 6 =
      10 * k + 2 * Nat.clog 2 m + 10 by omega] using hsp
  · intro s L hst hmK
    exact length_lowerBound_xorPebbling_layeredExpanderDAG hm hexp hst hmK

private theorem clog_two_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  calc a * b ≤ 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b :=
        Nat.mul_le_mul (Nat.le_pow_clog (by decide) a) (Nat.le_pow_clog (by decide) b)
    _ = 2 ^ (Nat.clog 2 a + Nat.clog 2 b) := (pow_add 2 _ _).symm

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
  refine ⟨f, ?_, hw, href, ?_, ?_⟩
  · calc Fintype.card (LayeredVertex n m 20 × Bool)
        ≤ 40 * (n + 1) * (131072 * n ^ 2) := hN
      _ = 5242880 * n ^ 2 * (n + 1) := by ring
  · have hclog_m : Nat.clog 2 m ≤ 17 + 2 * n := by
      have h131 : Nat.clog 2 131072 = 17 := by decide
      have hle_self : Nat.clog 2 n ≤ n :=
        (Nat.clog_le_iff_le_pow (by decide)).2 Nat.lt_two_pow_self.le
      have hsq : Nat.clog 2 (n ^ 2) ≤ 2 * n := by
        rw [sq]
        exact (clog_two_mul_le n n).trans (by omega)
      calc Nat.clog 2 (131072 * n ^ 2)
          ≤ Nat.clog 2 131072 + Nat.clog 2 (n ^ 2) := clog_two_mul_le _ _
        _ ≤ 17 + 2 * n := by omega
    obtain ⟨ms, M, hrun, hnil⟩ := hsp
    refine ⟨ms, M, ?_, hnil⟩
    exact CNF.configLTS_mTr_mono (by omega) hrun
  · intro s L hst hs
    have hmK : 8 * (2 * s + 4) ≤ m / 100 := by
      have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
      dsimp only [m]
      omega
    exact hlb s L hst hmK

end ActiveLowerBound

end Cslib.Logic.PL.CNF.PebblingSpace
