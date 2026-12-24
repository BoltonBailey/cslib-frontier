/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Expander.Multigraph
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.Separator
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.WalkTransport
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Sum
import CslibFrontier.Foundations.Data.ZMod.Neighbors
import CslibFrontier.Logics.FirstOrder.FiniteVariable.ColorRefinement
import CslibFrontier.Logics.FirstOrder.FiniteVariable.WeisfeilerLeman
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Linear-width and `Ω(√N)`-width Cai–Fürer–Immerman lower bounds

Applying the haven-driven finite-variable indistinguishability theorem of
`CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.Separator` to two base-graph families yields
both a concrete `Ω(√N)`-width family over `4`-regular discrete tori and the `Ω(N)` linear-width
lower bound of Cai, Fürer, and Immerman ([CaiFurerImmerman1992], Section 6):

* **Discrete `n × n` torus (`Ω(√N)` width).** `SimpleGraph.torusGraph n` on `ZMod n × ZMod n`
  (`3 ≤ n`) is `4`-regular (`torusGraph_isRegularOfDegree`) and connected (`torusGraph_connected`),
  so its CFI graphs have exactly `14 * n ^ 2` vertices (`card_cfiVertexOn_torusGraph`: `8` gadget
  vertices per base vertex and `3` vertices per edge). Any separator `S` of size at most `n - 1`
  leaves an untouched row and an untouched column whose union lies in a canonical connected
  component of `torusGraph n - S`, giving a Seymour–Thomas haven of order `n - 1`
  (`SimpleGraph.torusHaven`) and separating `d`-WL and `C^{d+1}` from graph isomorphism on
  `14 * n ^ 2` vertices for every `2 * d + 3 ≤ n` (`Cslib.Logic.FO.exists_nonisomorphic_torus`).
* **Balanced cuts to havens.** For any finite multigraph `ends : Fin m → Sym2 V` with maximum
  non-loop incidence degree at most `Δ` and Ben-Sasson–Wigderson balanced cut expansion
  `Multigraph.minBalancedCut ends > Δ * t` (with `3 * t < |V|`), deleting any separator `S` of size
  at most `t` from `Multigraph.toSimpleGraph ends` leaves a unique giant connected component
  containing more than `2 |V| / 3` vertices (`SimpleGraph.havenOfMinBalancedCut`, characterized by
  `SimpleGraph.mem_havenOfMinBalancedCut_β` with giant-component size bound
  `SimpleGraph.two_mul_card_lt_three_mul_ncard_havenOfMinBalancedCut_β`).
* **Constant-degree expanders (`Ω(N)` linear width).** Instantiating `havenOfMinBalancedCut` on the
  `120`-regular expander multigraphs of `Cslib.Multigraph.exists_expander` for `n ≥ 30000000`
  produces CFI graphs of size `M` satisfying `n ≤ M ≤ (2 ^ 119 + 360) * n`, maximum degree at most
  `2 ^ 120 + 2` (`Cslib.ForMathlib.SimpleGraph.degree_cfiGraphOn_le`), and haven order
  `t = ⌊n / 2200000⌋`. Padding by `N - M` isolated vertices via `SimpleGraph.sum`
  (`Cslib.Logic.FO.bijPebbleWinsForever_sum_right`) proves the linear-width Cai–Fürer–Immerman
  theorem (`Cslib.Logic.FO.exists_nonisomorphic_linear_width`): there exist universal constants
  `c > 0`, `N₀`, and `Δ` such that for every `N ≥ N₀`, there exist non-isomorphic `N`-vertex graphs
  of maximum degree at most `Δ` that are indistinguishable by `(⌊c * N⌋₊ + 1)`-pebble bijective
  games, `⌊c * N⌋₊`-WL in every round, and all `C^{⌊c * N⌋₊ + 1}` sentences.

## Main definitions

* `SimpleGraph.torusGraph`: the `n × n` discrete torus graph on `ZMod n × ZMod n`.
* `SimpleGraph.torusHaven`: Seymour–Thomas haven of order `n - 1` on `torusGraph n`.
* `SimpleGraph.havenOfMinBalancedCut`: Seymour–Thomas haven of order `t` from a multigraph balanced
  cut lower bound `Δ * t < Multigraph.minBalancedCut ends`.

## Main results

* `SimpleGraph.torusGraph_connected`, `SimpleGraph.torusGraph_isRegularOfDegree`,
  `SimpleGraph.card_cfiVertexOn_torusGraph`: structural and size properties of `torusGraph n`.
* `SimpleGraph.two_mul_card_lt_three_mul_ncard_havenOfMinBalancedCut_β`: every separator `S` of
  size at most `t` leaves a haven component of size strictly greater than `2 |V| / 3`.
* `SimpleGraph.exists_expander_haven`: connected `120`-degree-bounded expander base graphs on
  `Fin m₀` (`m₀ ≥ 30000000`) with a haven of order `m₀ / 2200000` and CFI size
  `m₀ ≤ N ≤ (2 ^ 119 + 360) * m₀`.
* `Cslib.Logic.FO.exists_nonisomorphic_torus`: `Ω(√N)`-width CFI separation on `14 * n ^ 2`
  vertices for every `2 * d + 3 ≤ n`.
* `Cslib.Logic.FO.exists_nonisomorphic_linear_width`: **Cai–Fürer–Immerman linear-width lower
  bound** ([CaiFurerImmerman1992], Section 6): `∃ c > 0, N₀, Δ` such that for every `N ≥ N₀`,
  there exist non-isomorphic `N`-vertex graphs of maximum degree at most `Δ` indistinguishable by
  `⌊c * N⌋₊`-WL and `C^{⌊c * N⌋₊ + 1}`.

## References

* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992], Section 6.
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow—resolution made
  simple*][BenSassonWigderson2001].
-/

public section

open FirstOrder Language Structure SimpleGraph
open Cslib.ForMathlib.SimpleGraph.Reachable (imp_of_adj)
open Cslib.ForMathlib.ZMod (add_one_ne_self sub_one_ne_self add_one_ne_sub_one)

namespace SimpleGraph

/-! ### Discrete `n × n` torus and its order-`(n - 1)` haven -/

section Torus

/-- The `n × n` discrete torus graph on `ZMod n × ZMod n`, where `(r, c)` is adjacent to
`(r, c ± 1)` and `(r ± 1, c)` (with self-loops excluded so the definition is a `SimpleGraph` for
all `n`). For `3 ≤ n`, it is `4`-regular and connected. -/
def torusGraph (n : ℕ) : SimpleGraph (ZMod n × ZMod n) where
  Adj p q := p ≠ q ∧
    ((p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨
     (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)))
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp (fun ⟨hr, hc⟩ => ⟨hr.symm, hc.symm⟩)
    (fun ⟨hc, hr⟩ => ⟨hc.symm, hr.symm⟩)⟩
  loopless.irrefl _ h := h.1 rfl

instance {n : ℕ} : DecidableRel (torusGraph n).Adj :=
  fun p q => inferInstanceAs (Decidable (p ≠ q ∧
    ((p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨
     (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)))))

theorem torusGraph_adj_iff {n : ℕ} {p q : ZMod n × ZMod n} :
    (torusGraph n).Adj p q ↔ p ≠ q ∧
      ((p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨
       (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1))) :=
  Iff.rfl

private theorem torusGraph_adj_col_succ {n : ℕ} (hn : 2 ≤ n) (r c : ZMod n) :
    (torusGraph n).Adj (r, c) (r, c + 1) := by
  refine ⟨fun h => add_one_ne_self hn c (congrArg Prod.snd h).symm, Or.inl ⟨rfl, Or.inl rfl⟩⟩

private theorem torusGraph_adj_row_succ {n : ℕ} (hn : 2 ≤ n) (r c : ZMod n) :
    (torusGraph n).Adj (r, c) (r + 1, c) := by
  refine ⟨fun h => add_one_ne_self hn r (congrArg Prod.fst h).symm, Or.inr ⟨rfl, Or.inl rfl⟩⟩

private theorem torus_walk_row_nat {n : ℕ} (hn : 2 ≤ n) (r c : ZMod n) :
    ∀ k : ℕ, ∃ p : (torusGraph n).Walk (r, c) (r, c + k), ∀ x ∈ p.support, x.1 = r
  | 0 => ⟨Walk.nil.copy rfl (by simp), fun x hx => by
      rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hx
      rw [hx]⟩
  | k + 1 => by
    obtain ⟨p, hp⟩ := torus_walk_row_nat hn r c k
    have hstep : (torusGraph n).Adj (r, c + k) (r, c + (k + 1 : ℕ)) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        torusGraph_adj_col_succ hn r (c + k)
    refine ⟨p.concat hstep, fun x hx => ?_⟩
    rw [Walk.support_concat] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hp x hx
    · rw [List.mem_singleton.1 hx]

private theorem torus_walk_row {n : ℕ} [NeZero n] (hn : 2 ≤ n) (r c₁ c₂ : ZMod n) :
    ∃ p : (torusGraph n).Walk (r, c₁) (r, c₂), ∀ x ∈ p.support, x.1 = r := by
  obtain ⟨p, hp⟩ := torus_walk_row_nat hn r c₁ (c₂ - c₁).val
  have heq : (r, c₁ + ((c₂ - c₁).val : ZMod n)) = (r, c₂) := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  exact ⟨p.copy rfl heq, fun x hx => hp x (by rwa [Walk.support_copy] at hx)⟩

private theorem torus_walk_col_nat {n : ℕ} (hn : 2 ≤ n) (r c : ZMod n) :
    ∀ k : ℕ, ∃ p : (torusGraph n).Walk (r, c) (r + k, c), ∀ x ∈ p.support, x.2 = c
  | 0 => ⟨Walk.nil.copy rfl (by simp), fun x hx => by
      rw [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hx
      rw [hx]⟩
  | k + 1 => by
    obtain ⟨p, hp⟩ := torus_walk_col_nat hn r c k
    have hstep : (torusGraph n).Adj (r + k, c) (r + (k + 1 : ℕ), c) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
        torusGraph_adj_row_succ hn (r + k) c
    refine ⟨p.concat hstep, fun x hx => ?_⟩
    rw [Walk.support_concat] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hp x hx
    · rw [List.mem_singleton.1 hx]

private theorem torus_walk_col {n : ℕ} [NeZero n] (hn : 2 ≤ n) (r₁ r₂ c : ZMod n) :
    ∃ p : (torusGraph n).Walk (r₁, c) (r₂, c), ∀ x ∈ p.support, x.2 = c := by
  obtain ⟨p, hp⟩ := torus_walk_col_nat hn r₁ c (r₂ - r₁).val
  have heq : (r₁ + ((r₂ - r₁).val : ZMod n), c) = (r₂, c) := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  exact ⟨p.copy rfl heq, fun x hx => hp x (by rwa [Walk.support_copy] at hx)⟩

/-- For `2 ≤ n`, the `n × n` torus graph is connected. -/
theorem torusGraph_connected {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (torusGraph n).Connected := by
  refine Connected.mk fun p q => ?_
  obtain ⟨p₁, -⟩ := torus_walk_row hn p.1 p.2 q.2
  obtain ⟨p₂, -⟩ := torus_walk_col hn p.1 q.1 q.2
  exact ⟨p₁.append p₂⟩

/-- For `3 ≤ n`, the `n × n` torus graph is `4`-regular. -/
theorem torusGraph_isRegularOfDegree {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (torusGraph n).IsRegularOfDegree 4 := by
  intro ⟨r, c⟩
  have hnf : (torusGraph n).neighborFinset (r, c) =
      {(r, c + 1), (r, c - 1), (r + 1, c), (r - 1, c)} := by
    ext ⟨r', c'⟩
    simp only [mem_neighborFinset, torusGraph_adj_iff, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, ne_eq]
    constructor
    · rintro ⟨-, ⟨rfl, rfl | hc⟩ | ⟨rfl, rfl | hr⟩⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, by rw [hc, add_sub_cancel_right]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [hr, add_sub_cancel_right], rfl⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨fun h => add_one_ne_self (by omega) c h.2.symm, Or.inl ⟨rfl, Or.inl rfl⟩⟩
      · exact ⟨fun h => sub_one_ne_self (by omega) c h.2.symm,
          Or.inl ⟨rfl, Or.inr (by ring)⟩⟩
      · exact ⟨fun h => add_one_ne_self (by omega) r h.1.symm, Or.inr ⟨rfl, Or.inl rfl⟩⟩
      · exact ⟨fun h => sub_one_ne_self (by omega) r h.1.symm,
          Or.inr ⟨rfl, Or.inr (by ring)⟩⟩
  rw [← card_neighborFinset_eq_degree, hnf]
  have h12 : ((r, c + 1) : ZMod n × ZMod n) ≠ (r, c - 1) :=
    fun h => add_one_ne_sub_one hn c (congrArg Prod.snd h)
  have h13 : ((r, c + 1) : ZMod n × ZMod n) ≠ (r + 1, c) :=
    fun h => add_one_ne_self (by omega) r (congrArg Prod.fst h).symm
  have h14 : ((r, c + 1) : ZMod n × ZMod n) ≠ (r - 1, c) :=
    fun h => sub_one_ne_self (by omega) r (congrArg Prod.fst h).symm
  have h23 : ((r, c - 1) : ZMod n × ZMod n) ≠ (r + 1, c) :=
    fun h => add_one_ne_self (by omega) r (congrArg Prod.fst h).symm
  have h24 : ((r, c - 1) : ZMod n × ZMod n) ≠ (r - 1, c) :=
    fun h => sub_one_ne_self (by omega) r (congrArg Prod.fst h).symm
  have h34 : ((r + 1, c) : ZMod n × ZMod n) ≠ (r - 1, c) :=
    fun h => add_one_ne_sub_one hn r (congrArg Prod.fst h)
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]),
    Finset.card_singleton]

/-- For `3 ≤ n`, the `n × n` torus has `2 * n ^ 2` edges. -/
theorem card_edgeFinset_torusGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (torusGraph n).edgeFinset.card = 2 * n ^ 2 := by
  have hsum := (torusGraph n).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : ZMod n × ZMod n, (torusGraph n).degree v = 4 * n ^ 2 := by
    simp only [(torusGraph_isRegularOfDegree hn).degree_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, smul_eq_mul]
    ring
  rw [hdeg] at hsum
  omega

/-- Exact vertex count of any CFI graph over `torusGraph n` (`3 ≤ n`): `8 * n ^ 2` gadget vertices
plus `3 * (2 * n ^ 2) = 6 * n ^ 2` edge and apex vertices, totaling `14 * n ^ 2`. -/
theorem card_cfiVertexOn_torusGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (f : ZMod n × ZMod n → ZMod 2) :
    Fintype.card (CFIVertexOn (torusGraph n) f) = 14 * n ^ 2 := by
  rw [card_cfiVertexOn_eq (torusGraph n)
      (fun v => ⟨(v.1, v.2 + 1), torusGraph_adj_col_succ (by omega) v.1 v.2⟩),
    card_edgeFinset_torusGraph hn]
  have hsum : ∑ v : ZMod n × ZMod n, 2 ^ ((torusGraph n).degree v - 1) = 8 * n ^ 2 := by
    simp only [(torusGraph_isRegularOfDegree hn).degree_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, smul_eq_mul]
    ring
  rw [hsum]
  ring

private abbrev torusHavenβ (n : ℕ) (S : Finset (ZMod n × ZMod n)) : Set (ZMod n × ZMod n) :=
  {v : ZMod n × ZMod n |
    ∃ r₀ c₀ : ZMod n, (∀ c, (r₀, c) ∉ S) ∧ (∀ r, (r, c₀) ∉ S) ∧
      ∃ p : (torusGraph n).Walk (r₀, c₀) v, ∀ x ∈ p.support, x ∉ S}

private theorem torusHaven_nonempty (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    {S : Finset (ZMod n × ZMod n)} (hS : S.card ≤ n - 1) : (torusHavenβ n S).Nonempty := by
  have hrow_lt : (S.image Prod.fst).card < (Finset.univ : Finset (ZMod n)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact (Finset.card_image_le.trans hS).trans_lt (by omega)
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hrow_lt
  have hcol_lt : (S.image Prod.snd).card < (Finset.univ : Finset (ZMod n)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact (Finset.card_image_le.trans hS).trans_lt (by omega)
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcol_lt
  have hr₀' : ∀ c, (r₀, c) ∉ S := fun c hc => hr₀ (Finset.mem_image.2 ⟨(r₀, c), hc, rfl⟩)
  have hc₀' : ∀ r, (r, c₀) ∉ S := fun r hr => hc₀ (Finset.mem_image.2 ⟨(r, c₀), hr, rfl⟩)
  exact ⟨(r₀, c₀), r₀, c₀, hr₀', hc₀', Walk.nil, fun x hx => by
    rw [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact hr₀' c₀⟩

private theorem torusHaven_connected (n : ℕ) [NeZero n] (hn : 2 ≤ n)
    {S : Finset (ZMod n × ZMod n)} {u v : ZMod n × ZMod n}
    (hu : u ∈ torusHavenβ n S) (hv : v ∈ torusHavenβ n S) :
    ∃ p : (torusGraph n).Walk u v, ∀ x ∈ p.support, x ∉ S := by
  obtain ⟨r₁, c₁, hr₁, _, p₁, hp₁⟩ := hu
  obtain ⟨r₂, c₂, _, hc₂, p₂, hp₂⟩ := hv
  obtain ⟨qrow, hqrow⟩ := torus_walk_row hn r₁ c₁ c₂
  obtain ⟨qcol, hqcol⟩ := torus_walk_col hn r₁ r₂ c₂
  refine ⟨p₁.reverse.append (qrow.append (qcol.append p₂)), fun x hx => ?_⟩
  rcases (Walk.mem_support_append_iff _ _).1 hx with hx | hx
  · rw [Walk.support_reverse, List.mem_reverse] at hx
    exact hp₁ x hx
  · rcases (Walk.mem_support_append_iff _ _).1 hx with hx | hx
    · have hx' : x = (r₁, x.2) := Prod.ext (hqrow x hx) rfl
      rw [hx']
      exact hr₁ x.2
    · rcases (Walk.mem_support_append_iff _ _).1 hx with hx | hx
      · have hx' : x = (x.1, c₂) := Prod.ext rfl (hqcol x hx)
        rw [hx']
        exact hc₂ x.1
      · exact hp₂ x hx

private theorem torusHaven_closed (n : ℕ) {S : Finset (ZMod n × ZMod n)}
    {u v : ZMod n × ZMod n} (hu : u ∈ torusHavenβ n S) (hv : v ∉ S)
    (hadj : (torusGraph n).Adj u v) : v ∈ torusHavenβ n S := by
  obtain ⟨r₀, c₀, hr₀, hc₀, p, hp⟩ := hu
  refine ⟨r₀, c₀, hr₀, hc₀, p.concat hadj, fun x hx => ?_⟩
  rw [Walk.support_concat] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hp x hx
  · exact List.mem_singleton.1 hx ▸ hv

/-- **Torus haven of order `n - 1`**: for any separator `S` of at most `n - 1` vertices in the
`n × n` torus (`2 ≤ n`), the component containing every untouched row and every untouched column
forms a Seymour–Thomas haven of order `n - 1`. -/
def torusHaven (n : ℕ) [NeZero n] (hn : 2 ≤ n) : (torusGraph n).Haven (n - 1) where
  β := torusHavenβ n
  disjoint _ v := fun ⟨_, _, _, _, p, hp⟩ => hp v p.end_mem_support
  nonempty hS := torusHaven_nonempty n hn hS
  connected _ _ hu _ hv := torusHaven_connected n hn hu hv
  closed {_} _ {_ _} hu hv hadj := torusHaven_closed n hu hv hadj
  anti hsub _ _ := fun ⟨r₀, c₀, hr₀, hc₀, p, hp⟩ =>
    ⟨r₀, c₀, fun c hc => hr₀ c (hsub hc), fun r hr => hc₀ r (hsub hr),
      p, fun x hx hS => hp x hx (hsub hS)⟩

/-- Characterization of membership in `(torusHaven n hn).β S`. -/
theorem mem_torusHaven_β {n : ℕ} [NeZero n] (hn : 2 ≤ n) (S : Finset (ZMod n × ZMod n))
    (v : ZMod n × ZMod n) :
    v ∈ (torusHaven n hn).β S ↔
      ∃ r₀ c₀ : ZMod n, (∀ c, (r₀, c) ∉ S) ∧ (∀ r, (r, c₀) ∉ S) ∧
        ∃ p : (torusGraph n).Walk (r₀, c₀) v, ∀ x ∈ p.support, x ∉ S :=
  Iff.rfl

end Torus

/-! ### Havens from Ben-Sasson–Wigderson balanced cut expansion -/

section BalancedCutHaven

open Cslib

variable {V : Type*} [Fintype V]

open Classical in
private noncomputable def reachComp (B : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  Finset.univ.filter fun w => ∃ p : B.Walk v w, ∀ x ∈ p.support, x ∉ S

private theorem mem_reachComp_iff {B : SimpleGraph V} {S : Finset V} {v w : V} :
    w ∈ reachComp B S v ↔ ∃ p : B.Walk v w, ∀ x ∈ p.support, x ∉ S := by
  classical
  simp [reachComp]

private theorem mem_reachComp_self {B : SimpleGraph V} {S : Finset V} {v : V} (hv : v ∉ S) :
    v ∈ reachComp B S v :=
  mem_reachComp_iff.2 ⟨Walk.nil, fun x hx => by
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ hv⟩

private theorem reachComp_eq_of_mem {B : SimpleGraph V} {S : Finset V} {v u : V}
    (hu : u ∈ reachComp B S v) : reachComp B S u = reachComp B S v := by
  obtain ⟨p, hp⟩ := mem_reachComp_iff.1 hu
  ext w
  simp only [mem_reachComp_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨p.append q, fun x hx => ?_⟩
    rcases (Walk.mem_support_append_iff _ _).1 hx with hx | hx
    · exact hp x hx
    · exact hq x hx
  · rintro ⟨q, hq⟩
    refine ⟨p.reverse.append q, fun x hx => ?_⟩
    rcases (Walk.mem_support_append_iff _ _).1 hx with hx | hx
    · rw [Walk.support_reverse, List.mem_reverse] at hx
      exact hp x hx
    · exact hq x hx

private theorem reachComp_disjoint_of_notMem {B : SimpleGraph V} {S : Finset V} {u v : V}
    (h : v ∉ reachComp B S u) : Disjoint (reachComp B S u) (reachComp B S v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have h1 := reachComp_eq_of_mem hwu
  have h2 := reachComp_eq_of_mem hwv
  have hv : v ∉ S := by
    obtain ⟨p, hp⟩ := mem_reachComp_iff.1 hwv
    exact hp v p.start_mem_support
  exact h (h1 ▸ h2 ▸ mem_reachComp_self hv)

private theorem reachComp_subset_compl [DecidableEq V] {B : SimpleGraph V} {S : Finset V} {v : V} :
    reachComp B S v ⊆ Sᶜ := fun w hw => by
  obtain ⟨p, hp⟩ := mem_reachComp_iff.1 hw
  exact Finset.mem_compl.2 (hp w p.end_mem_support)

private theorem reachComp_closed {B : SimpleGraph V} {S : Finset V} {v x y : V}
    (hx : x ∈ reachComp B S v) (hy : y ∉ S) (hxy : B.Adj x y) :
    y ∈ reachComp B S v := by
  obtain ⟨p, hp⟩ := mem_reachComp_iff.1 hx
  refine mem_reachComp_iff.2 ⟨p.concat hxy, fun z hz => ?_⟩
  rw [Walk.support_concat] at hz
  rcases List.mem_append.1 hz with hz | hz
  · exact hp z hz
  · exact List.mem_singleton.1 hz ▸ hy

private theorem reachComp_anti {B : SimpleGraph V} {S S' : Finset V} (hsub : S ⊆ S') (v : V) :
    reachComp B S' v ⊆ reachComp B S v := fun w hw => by
  obtain ⟨p, hp⟩ := mem_reachComp_iff.1 hw
  exact mem_reachComp_iff.2 ⟨p, fun x hx hS => hp x hx (hsub hS)⟩

private theorem card_edgeCut_le_of_closed [DecidableEq V] {m Δ : ℕ} (ends : Fin m → Sym2 V)
    (hdeg : ∀ v, (Multigraph.incidence ends v).card ≤ Δ)
    {S A : Finset V}
    (hclosed : ∀ x ∈ A, ∀ y ∉ S, (Multigraph.toSimpleGraph ends).Adj x y → y ∈ A) :
    (Multigraph.edgeCut ends A).card ≤ Δ * S.card := by
  have hsub : Multigraph.edgeCut ends A ⊆ S.biUnion (Multigraph.incidence ends) := by
    intro e he
    obtain ⟨x, hxA, y, hyAc, hxy⟩ := Multigraph.mem_edgeCut.1 he
    have hne : x ≠ y := fun h => Finset.mem_compl.1 hyAc (h ▸ hxA)
    have hadj : (Multigraph.toSimpleGraph ends).Adj x y :=
      Multigraph.toSimpleGraph_adj.2 ⟨hne, e, hxy⟩
    have hyS : y ∈ S := by
      by_contra hy
      exact Finset.mem_compl.1 hyAc (hclosed x hxA y hy hadj)
    refine Finset.mem_biUnion.2 ⟨y, hyS, Multigraph.mem_incidence.2 ⟨?_, ?_⟩⟩
    · rw [hxy]
      exact Sym2.mem_mk_right x y
    · rw [hxy, Sym2.mk_isDiag_iff]
      exact hne
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ Δ fun v _ => hdeg v).trans ?_
  rw [smul_eq_mul, Nat.mul_comm]

private theorem havenOfMinBalancedCut_nonempty [DecidableEq V] {m Δ t : ℕ} (ends : Fin m → Sym2 V)
    (hdeg : ∀ v, (Multigraph.incidence ends v).card ≤ Δ)
    (ht_cut : (Δ * t : ℕ∞) < Multigraph.minBalancedCut ends)
    (ht_card : 3 * t < Fintype.card V) {S : Finset V} (hS : S.card ≤ t) :
    {v : V | v ∉ S ∧ 2 * Fintype.card V <
      3 * (reachComp (Multigraph.toSimpleGraph ends) S v).card}.Nonempty := by
  set B := Multigraph.toSimpleGraph ends
  have hno_bal : ∀ A : Finset V,
      (∀ x ∈ A, ∀ y ∉ S, B.Adj x y → y ∈ A) →
      Fintype.card V ≤ 3 * A.card → 3 * A.card ≤ 2 * Fintype.card V → False := by
    intro A hclosed h1 h2
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    have hcut := Multigraph.minBalancedCut_le_card_edgeCut ends hAne h1 h2
    have hle := card_edgeCut_le_of_closed ends hdeg hclosed
    have hmul : Δ * S.card ≤ Δ * t := Nat.mul_le_mul_left Δ hS
    have hle' : (((Multigraph.edgeCut ends A).card : ℕ) : ℕ∞) ≤ (Δ * t : ℕ∞) := by
      exact_mod_cast hle.trans hmul
    exact not_le_of_gt ht_cut (hcut.trans hle')
  by_contra hnone
  have hnone' : ∀ v ∉ S, 3 * (reachComp B S v).card ≤ 2 * Fintype.card V :=
    fun v hv => le_of_not_gt fun hgt => hnone ⟨v, hv, hgt⟩
  have hsmall : ∀ v ∉ S, 3 * (reachComp B S v).card < Fintype.card V := by
    intro v hv
    have hle2 : 3 * (reachComp B S v).card ≤ 2 * Fintype.card V := hnone' v hv
    by_contra hge
    push Not at hge
    exact hno_bal (reachComp B S v) (fun x hx y hy hadj => reachComp_closed hx hy hadj) hge hle2
  classical
  let F : Finset (Finset V) := Finset.univ.filter fun A =>
    A ⊆ Sᶜ ∧ (∀ x ∈ A, ∀ y ∉ S, B.Adj x y → y ∈ A) ∧ 3 * A.card < Fintype.card V
  have hF_ne : F.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.empty_subset _,
    fun _ hx => False.elim (Finset.notMem_empty _ hx), by simp; omega⟩⟩
  obtain ⟨A, hAF, hA_max⟩ := F.exists_max_image Finset.card hF_ne
  obtain ⟨hAS, hA_closed, hA_lt⟩ := (Finset.mem_filter.1 hAF).2
  have hcard_union : (S ∪ A).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    have := Finset.card_union_le S A
    omega
  obtain ⟨v, -, hvSA⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_union
  have hvS : v ∉ S := fun h => hvSA (Finset.mem_union_left A h)
  have hvA : v ∉ A := fun h => hvSA (Finset.mem_union_right S h)
  set C := reachComp B S v
  have hdisj : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro w hwA hwC
    obtain ⟨p, hp⟩ := mem_reachComp_iff.1 hwC
    have hp_rev : ∀ x ∈ p.reverse.support, x ∉ S := fun x hx => by
      rw [Walk.support_reverse, List.mem_reverse] at hx
      exact hp x hx
    have hv_in_A : v ∈ A :=
      imp_of_adj (p.reverse.induce Sᶜ hp_rev).reachable (P := fun x => x.val ∈ A)
        (fun a b hab ha => hA_closed a.val ha b.val b.property hab) hwA
    exact hvA hv_in_A
  let A' := A ∪ C
  have hA'_sub : A' ⊆ Sᶜ := Finset.union_subset hAS reachComp_subset_compl
  have hA'_closed : ∀ x ∈ A', ∀ y ∉ S, B.Adj x y → y ∈ A' := fun x hx y hy hadj => by
    rcases Finset.mem_union.1 hx with hxA | hxC
    · exact Finset.mem_union_left C (hA_closed x hxA y hy hadj)
    · exact Finset.mem_union_right A (reachComp_closed hxC hy hadj)
  have hC_pos : 0 < C.card := Finset.card_pos.2 ⟨v, mem_reachComp_self hvS⟩
  have hA'_card : A'.card = A.card + C.card := Finset.card_union_of_disjoint hdisj
  have hA'_ge : Fintype.card V ≤ 3 * A'.card := by
    by_contra hlt
    push Not at hlt
    have hA'F : A' ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hA'_sub, hA'_closed, hlt⟩
    have hle := hA_max A' hA'F
    omega
  have hA'_le : 3 * A'.card ≤ 2 * Fintype.card V := by
    have hC_lt : 3 * C.card < Fintype.card V := hsmall v hvS
    omega
  exact hno_bal A' hA'_closed hA'_ge hA'_le

private theorem havenOfMinBalancedCut_connected {m : ℕ} (ends : Fin m → Sym2 V)
    {S : Finset V} {u v : V}
    (hu : u ∉ S ∧ 2 * Fintype.card V < 3 * (reachComp (Multigraph.toSimpleGraph ends) S u).card)
    (hv : v ∉ S ∧ 2 * Fintype.card V < 3 * (reachComp (Multigraph.toSimpleGraph ends) S v).card) :
    ∃ p : (Multigraph.toSimpleGraph ends).Walk u v, ∀ x ∈ p.support, x ∉ S := by
  classical
  by_contra hno
  have hnotMem : v ∉ reachComp (Multigraph.toSimpleGraph ends) S u := fun hm =>
    hno (mem_reachComp_iff.1 hm)
  have hdisj := reachComp_disjoint_of_notMem hnotMem
  have hsum : (reachComp (Multigraph.toSimpleGraph ends) S u).card +
      (reachComp (Multigraph.toSimpleGraph ends) S v).card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hu2 := hu.2
  have hv2 := hv.2
  omega

/-- **Haven from balanced cut expansion**: if every vertex of a finite multigraph
`ends : Fin m → Sym2 V` is incident to at most `Δ` non-loop edges, `Δ * t < minBalancedCut ends`,
and `3 * t < |V|`, then deleting any separator `S` of size at most `t` from
`Multigraph.toSimpleGraph ends` leaves a unique connected component containing more than
`2 |V| / 3` vertices, yielding a Seymour–Thomas haven of order `t`. -/
noncomputable def havenOfMinBalancedCut [DecidableEq V] {m Δ t : ℕ} (ends : Fin m → Sym2 V)
    (hdeg : ∀ v, (Multigraph.incidence ends v).card ≤ Δ)
    (ht_cut : (Δ * t : ℕ∞) < Multigraph.minBalancedCut ends)
    (ht_card : 3 * t < Fintype.card V) :
    (Multigraph.toSimpleGraph ends).Haven t where
  β S := {v : V |
    v ∉ S ∧ 2 * Fintype.card V < 3 * (reachComp (Multigraph.toSimpleGraph ends) S v).card}
  disjoint _ _ hv := hv.1
  nonempty hS := havenOfMinBalancedCut_nonempty ends hdeg ht_cut ht_card hS
  connected _ _ hu _ hv := havenOfMinBalancedCut_connected ends hu hv
  closed {_} _ {_ _} hu hv hadj :=
    ⟨hv, (reachComp_eq_of_mem (reachComp_closed (mem_reachComp_self hu.1) hv hadj)) ▸ hu.2⟩
  anti hsub _ v hv :=
    ⟨fun hS => hv.1 (hsub hS),
      lt_of_lt_of_le hv.2 (Nat.mul_le_mul_left 3 (Finset.card_le_card (reachComp_anti hsub v)))⟩

/-- Characterization of membership in `(havenOfMinBalancedCut ends hdeg ht_cut ht_card).β S`:
a vertex `v` belongs to the haven component iff `v ∉ S` and the set of vertices reachable from `v`
by walks avoiding `S` in `Multigraph.toSimpleGraph ends` has strictly more than `2 * |V| / 3`
elements. -/
theorem mem_havenOfMinBalancedCut_β [DecidableEq V] {m Δ t : ℕ} (ends : Fin m → Sym2 V)
    (hdeg : ∀ v, (Multigraph.incidence ends v).card ≤ Δ)
    (ht_cut : (Δ * t : ℕ∞) < Multigraph.minBalancedCut ends)
    (ht_card : 3 * t < Fintype.card V) (S : Finset V) (v : V) :
    v ∈ (havenOfMinBalancedCut ends hdeg ht_cut ht_card).β S ↔
      v ∉ S ∧ 2 * Fintype.card V <
        3 * {w : V | ∃ p : (Multigraph.toSimpleGraph ends).Walk v w,
          ∀ x ∈ p.support, x ∉ S}.ncard := by
  have hcoe : ({w : V | ∃ p : (Multigraph.toSimpleGraph ends).Walk v w,
      ∀ x ∈ p.support, x ∉ S} : Set V) =
      (reachComp (Multigraph.toSimpleGraph ends) S v : Set V) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_reachComp_iff]
  rw [hcoe, Set.ncard_coe_finset]
  rfl

/-- For every separator `S` of size at most `t`, the haven component
`(havenOfMinBalancedCut ends hdeg ht_cut ht_card).β S` contains strictly more than
`2 * Fintype.card V / 3` vertices. -/
theorem two_mul_card_lt_three_mul_ncard_havenOfMinBalancedCut_β [DecidableEq V] {m Δ t : ℕ}
    (ends : Fin m → Sym2 V)
    (hdeg : ∀ v, (Multigraph.incidence ends v).card ≤ Δ)
    (ht_cut : (Δ * t : ℕ∞) < Multigraph.minBalancedCut ends)
    (ht_card : 3 * t < Fintype.card V) {S : Finset V} (hS : S.card ≤ t) :
    2 * Fintype.card V <
      3 * ((havenOfMinBalancedCut ends hdeg ht_cut ht_card).β S).ncard := by
  let H := havenOfMinBalancedCut ends hdeg ht_cut ht_card
  obtain ⟨u, hu⟩ := H.nonempty hS
  have hEq : H.β S = (reachComp (Multigraph.toSimpleGraph ends) S u : Set V) := by
    ext w
    simp only [Finset.mem_coe, mem_reachComp_iff]
    refine ⟨fun hw => havenOfMinBalancedCut_connected ends hu hw, fun ⟨p, hp⟩ => ?_⟩
    have hw : w ∈ reachComp (Multigraph.toSimpleGraph ends) S u := mem_reachComp_iff.2 ⟨p, hp⟩
    refine ⟨hp w p.end_mem_support, ?_⟩
    rw [reachComp_eq_of_mem hw]
    exact hu.2
  rw [hEq, Set.ncard_coe_finset]
  exact hu.2

/-- Every vertex degree in `Multigraph.toSimpleGraph ends` is bounded by its multigraph non-loop
incidence count. -/
private theorem degree_toSimpleGraph_le_card_incidence [DecidableEq V] {m : ℕ}
    (ends : Fin m → Sym2 V) [DecidableRel (Multigraph.toSimpleGraph ends).Adj] (v : V) :
    (Multigraph.toSimpleGraph ends).degree v ≤ (Multigraph.incidence ends v).card := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hdeg0 : (Multigraph.toSimpleGraph ends).degree v = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨-, e, -⟩ := Multigraph.toSimpleGraph_adj.1 ((mem_neighborFinset _ _ _).1 hw)
      exact Fin.elim0 e
    rw [hdeg0]
    exact Nat.zero_le _
  · rw [← card_neighborFinset_eq_degree]
    have hex : ∀ w ∈ (Multigraph.toSimpleGraph ends).neighborFinset v,
        ∃ e : Fin m, ends e = s(v, w) := fun w hw =>
      (Multigraph.toSimpleGraph_adj.1 ((mem_neighborFinset _ _ _).1 hw)).2
    let f : V → Fin m := fun w =>
      if hw : w ∈ (Multigraph.toSimpleGraph ends).neighborFinset v then (hex w hw).choose
      else ⟨0, hm⟩
    refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ heq => ?_)
    · have hvw : (Multigraph.toSimpleGraph ends).Adj v w := (mem_neighborFinset _ _ _).1 hw
      have hne : v ≠ w := (Multigraph.toSimpleGraph_adj.1 hvw).1
      have hf : ends (f w) = s(v, w) := by
        have hfw : f w = (hex w hw).choose := dite_eq_left hw
        rw [hfw]
        exact (hex w hw).choose_spec
      exact Multigraph.mem_incidence.2 ⟨by rw [hf]; exact Sym2.mem_mk_left v w,
        by rw [hf, Sym2.mk_isDiag_iff]; exact hne⟩
    · have hf₁ : ends (f w₁) = s(v, w₁) := by
        have hfw : f w₁ = (hex w₁ hw₁).choose := dite_eq_left hw₁
        rw [hfw]
        exact (hex w₁ hw₁).choose_spec
      have hf₂ : ends (f w₂) = s(v, w₂) := by
        have hfw : f w₂ = (hex w₂ hw₂).choose := dite_eq_left hw₂
        rw [hfw]
        exact (hex w₂ hw₂).choose_spec
      have hs : (s(v, w₁) : Sym2 V) = s(v, w₂) := by rw [← hf₁, ← hf₂, heq]
      exact Sym2.congr_right.1 hs

/-- The number of edges of `Multigraph.toSimpleGraph ends` is at most the number of multigraph
edges `m`. -/
private theorem card_edgeFinset_toSimpleGraph_le {m : ℕ} (ends : Fin m → Sym2 V)
    [DecidableRel (Multigraph.toSimpleGraph ends).Adj] :
    (Multigraph.toSimpleGraph ends).edgeFinset.card ≤ m := by
  classical
  have hsub : (Multigraph.toSimpleGraph ends).edgeFinset ⊆ Finset.univ.image ends := by
    intro e he
    have he' : e ∈ (Multigraph.toSimpleGraph ends).edgeSet := mem_edgeFinset.1 he
    rw [Multigraph.edgeSet_toSimpleGraph] at he'
    obtain ⟨i, hi⟩ := he'.1
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

end BalancedCutHaven

/-- For every `m₀ ≥ 30000000`, there exists a connected simple graph `B` on `Fin m₀` of maximum
degree at most `120` admitting a Seymour–Thomas haven of order `m₀ / 2200000` whose CFI graphs
have vertex count `N` satisfying `m₀ ≤ N ≤ (2 ^ 119 + 360) * m₀`. -/
theorem exists_expander_haven {m₀ : ℕ} (hm₀ : 30000000 ≤ m₀) :
    ∃ (B : SimpleGraph (Fin m₀)) (_ : DecidableRel B.Adj),
      B.Connected ∧
        (∀ v : Fin m₀, B.degree v ≤ 120) ∧
        Nonempty (B.Haven (m₀ / 2200000)) ∧
        m₀ ≤ Fintype.card (CFIVertexOn B 0) ∧
        Fintype.card (CFIVertexOn B 0) ≤ (2 ^ 119 + 360) * m₀ := by
  obtain ⟨eCount, heCount, ends, hdeg, hconn, hcut⟩ :=
    Cslib.Multigraph.exists_expander m₀ (by omega)
  classical
  let B : SimpleGraph (Fin m₀) := Cslib.Multigraph.toSimpleGraph ends
  have hB_card : 2 ≤ Fintype.card (Fin m₀) := by rw [Fintype.card_fin]; omega
  have hB_deg : ∀ v : Fin m₀, B.degree v ≤ 120 := fun v =>
    (degree_toSimpleGraph_le_card_incidence ends v).trans (hdeg v)
  have hN_eq : Fintype.card (CFIVertexOn B 0) =
      (∑ v : Fin m₀, 2 ^ (B.degree v - 1)) + 3 * B.edgeFinset.card :=
    card_cfiVertexOn_eq B fun v =>
      have : Nontrivial (Fin m₀) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      B.mem_support.1 (hconn.preconnected.support_eq_univ.symm ▸ Set.mem_univ v)
  have hN_ge : m₀ ≤ Fintype.card (CFIVertexOn B 0) := by
    rw [hN_eq]
    have hsum_ge : m₀ ≤ ∑ v : Fin m₀, 2 ^ (B.degree v - 1) := by
      calc m₀ = ∑ _v : Fin m₀, 1 := by simp
        _ ≤ ∑ v : Fin m₀, 2 ^ (B.degree v - 1) := Finset.sum_le_sum fun _ _ => Nat.one_le_two_pow
    omega
  have hN_le : Fintype.card (CFIVertexOn B 0) ≤ (2 ^ 119 + 360) * m₀ := by
    rw [hN_eq]
    have hsum_le : ∑ v : Fin m₀, 2 ^ (B.degree v - 1) ≤ m₀ * 2 ^ 119 := by
      calc ∑ v : Fin m₀, 2 ^ (B.degree v - 1)
          ≤ ∑ _v : Fin m₀, 2 ^ 119 := by
            refine Finset.sum_le_sum fun v _ => Nat.pow_le_pow_right (by omega) ?_
            have hd := hB_deg v
            omega
        _ = m₀ * 2 ^ 119 := by simp
    have hedge_le : B.edgeFinset.card ≤ 120 * m₀ :=
      (card_edgeFinset_toSimpleGraph_le ends).trans heCount
    nlinarith
  let t : ℕ := m₀ / 2200000
  have ht_cut : (120 * t : ℕ∞) < Cslib.Multigraph.minBalancedCut ends := by
    obtain ⟨S, -, -, hS⟩ := Cslib.Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hB_card
    have hnat : m₀ ≤ 18000 * (Cslib.Multigraph.edgeCut ends S).card := by
      rw [← hS] at hcut
      exact_mod_cast hcut
    have h1 : 2200000 * t ≤ m₀ := Nat.mul_div_le m₀ 2200000
    have ht_pos : 1 ≤ t := by
      dsimp only [t]
      omega
    have hlt : 120 * t < (Cslib.Multigraph.edgeCut ends S).card := by omega
    rw [← hS]
    exact_mod_cast hlt
  have ht_card : 3 * t < Fintype.card (Fin m₀) := by
    rw [Fintype.card_fin]
    dsimp only [t]
    omega
  exact ⟨B, inferInstance, hconn, hB_deg, ⟨havenOfMinBalancedCut ends hdeg ht_cut ht_card⟩,
    hN_ge, hN_le⟩

end SimpleGraph

namespace Cslib.Logic.FO

/-! ### `Ω(√N)`-width torus separation and `Ω(N)` linear-width CFI lower bound -/

/-- **Torus `Ω(√N)`-width CFI separation**: for every `n` and `d` with `2 * d + 3 ≤ n`, there
exist two non-isomorphic simple graphs on `Fin (14 * n ^ 2)` that are indistinguishable by the
infinite `(d + 1)`-pebble bijective game, `d`-WL in every round, and all `C^{d+1}` sentences. -/
theorem exists_nonisomorphic_torus {n d : ℕ} (hd : 2 * d + 3 ≤ n) :
    ∃ (G G' : SimpleGraph (Fin (14 * n ^ 2))),
      IsEmpty (G ≃g G') ∧
        (∀ a b : Fin (d + 1) → Fin (14 * n ^ 2),
          @BijPebbleWinsForever Language.graph _ _ G.structure G'.structure (d + 1) ∅ a b) ∧
        (∀ r, G.wlHistogram d r = G'.wlHistogram d r) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph (d + 1),
          φ.freeVars = ∅ →
            ∀ a b : Fin (d + 1) → Fin (14 * n ^ 2),
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  have : NeZero n := ⟨by omega⟩
  have hcard : Fintype.card (CFIVertexOn (torusGraph n) 0) = 14 * n ^ 2 :=
    card_cfiVertexOn_torusGraph (by omega) 0
  obtain ⟨G₀, G₁, hnoniso, hgame, hwl, hC⟩ := exists_nonisomorphic_cfiGraphOn_of_haven
    (B := torusGraph n) (d := d) (torusGraph_connected (by omega))
    (torusHaven n (by omega)) (by omega)
  let e : Fin (14 * n ^ 2) ≃ Fin (Fintype.card (CFIVertexOn (torusGraph n) 0)) :=
    Fin.castOrderIso hcard.symm |>.toEquiv
  let G : SimpleGraph (Fin (14 * n ^ 2)) := G₀.comap e
  let G' : SimpleGraph (Fin (14 * n ^ 2)) := G₁.comap e
  let φ₀ : G ≃g G₀ := { toEquiv := e, map_rel_iff' := Iff.rfl }
  let φ₁ : G' ≃g G₁ := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hwl' : ∀ r, G.wlHistogram d r = G'.wlHistogram d r := fun r =>
    (φ₀.wlHistogram_eq d r).symm.trans ((hwl r).trans (φ₁.wlHistogram_eq d r))
  have : Nonempty (Fin (14 * n ^ 2)) := ⟨⟨0, by nlinarith⟩⟩
  refine ⟨G, G', ⟨fun ψ => hnoniso.false ((φ₀.symm.trans ψ).trans φ₁)⟩,
    fun a b => (@bijPebbleWinsForever_graph_empty_iff_wlHistogram_eq _ _ _ _ G G' d a b).2 hwl',
    hwl', forall_realize_countingFormula_empty_iff_wlHistogram_eq.2 hwl'⟩

/-- Width arithmetic for `SimpleGraph.exists_expander_haven`: whenever `N ≤ K * m₀` with `K > 0`
and `30000000 ≤ m₀`, the linear-width parameter `⌊N / (6000000 * K)⌋₊` fits inside the haven order
`m₀ / 2200000`. -/
theorem two_mul_floor_expander_le {K N m₀ : ℕ} (hK : 0 < K) (hN : N ≤ K * m₀)
    (hm₀ : 30000000 ≤ m₀) :
    2 * ⌊(1 / (6000000 * (K : ℝ))) * (N : ℝ)⌋₊ + 2 ≤ m₀ / 2200000 := by
  have hcN : (1 / (6000000 * (K : ℝ))) * (N : ℝ) ≤ (m₀ : ℝ) / 6000000 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    cast_nlinarith [hN]
  have hd_real : ((⌊(1 / (6000000 * (K : ℝ))) * (N : ℝ)⌋₊ : ℕ) : ℝ) ≤ (m₀ : ℝ) / 6000000 :=
    (Nat.floor_le (by positivity)).trans hcN
  have hd_nat : 6000000 * ⌊(1 / (6000000 * (K : ℝ))) * (N : ℝ)⌋₊ ≤ m₀ := by
    have : (6000000 : ℝ) * (⌊(1 / (6000000 * (K : ℝ))) * (N : ℝ)⌋₊ : ℝ) ≤ (m₀ : ℝ) := by linarith
    exact_mod_cast this
  omega

/-- **Cai–Fürer–Immerman linear-width lower bound** ([CaiFurerImmerman1992], Section 6):
there exist universal constants `c > 0`, `N₀`, and `Δ` such that for every `N ≥ N₀`, there exist
two non-isomorphic simple graphs `G, H : SimpleGraph (Fin N)` of maximum degree at most `Δ` that
are indistinguishable by the infinite `(⌊c * N⌋₊ + 1)`-pebble bijective game, `⌊c * N⌋₊`-dimensional
Weisfeiler–Leman in every round, and all `(⌊c * N⌋₊ + 1)`-variable counting logic sentences
`C^{⌊c * N⌋₊ + 1}`. -/
theorem exists_nonisomorphic_linear_width :
    ∃ (c : ℝ) (N₀ Δ : ℕ), 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ (G H : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
        IsEmpty (G ≃g H) ∧
          (∀ v : Fin N, G.degree v ≤ Δ) ∧
          (∀ v : Fin N, H.degree v ≤ Δ) ∧
          (∀ a b : Fin (⌊c * (N : ℝ)⌋₊ + 1) → Fin N,
            @BijPebbleWinsForever Language.graph _ _ G.structure H.structure
              (⌊c * (N : ℝ)⌋₊ + 1) ∅ a b) ∧
          (∀ r, G.wlHistogram ⌊c * (N : ℝ)⌋₊ r = H.wlHistogram ⌊c * (N : ℝ)⌋₊ r) ∧
          ∀ φ : FiniteVariable.CountingFormula Language.graph (⌊c * (N : ℝ)⌋₊ + 1),
            φ.freeVars = ∅ →
              ∀ a b : Fin (⌊c * (N : ℝ)⌋₊ + 1) → Fin N,
                ((letI := G.structure; φ.Realize a) ↔ (letI := H.structure; φ.Realize b)) := by
  let K : ℕ := 2 ^ 119 + 360
  let c : ℝ := 1 / (6000000 * ((2 * K : ℕ) : ℝ))
  refine ⟨c, 30000000 * K, 2 * 2 ^ (120 - 1) + 2, by positivity, fun N hN => ?_⟩
  let m₀ : ℕ := N / K
  have hK_pos : 0 < K := Nat.add_pos_right _ (by decide)
  have hm₀ : 30000000 ≤ m₀ := (Nat.le_div_iff_mul_le hK_pos).2 hN
  obtain ⟨B, hdecB, hconn, hB_deg, ⟨H_haven⟩, _, hM_le⟩ := SimpleGraph.exists_expander_haven hm₀
  let := hdecB
  let M : ℕ := Fintype.card (CFIVertexOn B 0)
  have hMN : M ≤ N := hM_le.trans (Nat.mul_div_le N K)
  have hN_le : N ≤ (2 * K) * m₀ := by
    have h1 : N < K * (m₀ + 1) := by
      have hdiv : K * m₀ + N % K = N := Nat.div_add_mod N K
      have hmod : N % K < K := Nat.mod_lt N hK_pos
      rw [mul_add, mul_one]
      omega
    have h2 : K * (m₀ + 1) ≤ (2 * K) * m₀ := by
      rw [mul_comm 2 K, mul_assoc]
      exact Nat.mul_le_mul_left K (by omega)
    exact (Nat.le_of_lt h1).trans h2
  let d : ℕ := ⌊c * (N : ℝ)⌋₊
  have hd_le : 2 * d + 2 ≤ m₀ / 2200000 :=
    two_mul_floor_expander_le (Nat.mul_pos (by decide) hK_pos) hN_le hm₀
  have hB_pos : ∀ v : Fin m₀, ∃ w : Fin m₀, B.Adj v w := fun v =>
    have : Nontrivial (Fin m₀) := Fin.nontrivial_iff_two_le.2 (by omega)
    B.mem_support.1 (hconn.preconnected.support_eq_univ.symm ▸ Set.mem_univ v)
  obtain ⟨u₀, _⟩ := H_haven.exists_mem_empty
  have hcard_eq :
      Fintype.card (CFIVertexOn B 0) = Fintype.card (CFIVertexOn B (Pi.single u₀ 1)) := by
    rw [card_cfiVertexOn_eq B hB_pos, card_cfiVertexOn_eq B hB_pos]
  let r : ℕ := N - M
  have hcard₀ : Fintype.card (CFIVertexOn B 0 ⊕ Fin r) = N := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hcard₁ : Fintype.card (CFIVertexOn B (Pi.single u₀ 1) ⊕ Fin r) = N := by
    rw [Fintype.card_sum, Fintype.card_fin, ← hcard_eq]
    omega
  let P₀ := cfiGraphOn B 0 ⊕g (⊥ : SimpleGraph (Fin r))
  let P₁ := cfiGraphOn B (Pi.single u₀ 1) ⊕g (⊥ : SimpleGraph (Fin r))
  let e₀ : Fin N ≃ CFIVertexOn B 0 ⊕ Fin r := (Fintype.equivFinOfCardEq hcard₀).symm
  let e₁ : Fin N ≃ CFIVertexOn B (Pi.single u₀ 1) ⊕ Fin r := (Fintype.equivFinOfCardEq hcard₁).symm
  let G : SimpleGraph (Fin N) := P₀.comap e₀
  let H : SimpleGraph (Fin N) := P₁.comap e₁
  let φ₀ : G ≃g P₀ := { toEquiv := e₀, map_rel_iff' := Iff.rfl }
  let φ₁ : H ≃g P₁ := { toEquiv := e₁, map_rel_iff' := Iff.rfl }
  classical
  have hnoniso_pad : IsEmpty (P₀ ≃g P₁) :=
    ⟨fun ψ => (isEmpty_iso_cfiGraphOn_of_sum_ne hconn (by simp)).false
      (Cslib.ForMathlib.SimpleGraph.isoOfSumBot
        (Cslib.ForMathlib.SimpleGraph.exists_adj_cfiGraphOn hB_pos 0)
        (Cslib.ForMathlib.SimpleGraph.exists_adj_cfiGraphOn hB_pos (Pi.single u₀ 1)) ψ)⟩
  have hm₀_card : 2 ≤ Fintype.card (Fin m₀) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨x₀⟩ := CFIVertexOn.nonempty_of_connected hconn hm₀_card (0 : Fin m₀ → ZMod 2)
  obtain ⟨x₁⟩ := CFIVertexOn.nonempty_of_connected hconn hm₀_card (Pi.single u₀ 1)
  have hwl_pad : ∀ t, P₀.wlHistogram d t = P₁.wlHistogram d t :=
    (@bijPebbleWinsForever_graph_empty_iff_wlHistogram_eq _ _ _ _ P₀ P₁ d
      (fun _ => Sum.inl x₀) (fun _ => Sum.inl x₁)).1
      (bijPebbleWinsForever_sum_right (⊥ : SimpleGraph (Fin r))
        (bijPebbleWinsForever_cfiGraphOn_empty hconn H_haven hd_le (fun _ => x₀) (fun _ => x₁))
        _ _)
  have hwl : ∀ t, G.wlHistogram d t = H.wlHistogram d t := fun t =>
    (φ₀.wlHistogram_eq d t).symm.trans ((hwl_pad t).trans (φ₁.wlHistogram_eq d t))
  have hdeg_pad (f : Fin m₀ → ZMod 2) (x : CFIVertexOn B f ⊕ Fin r) :
      (cfiGraphOn B f ⊕g (⊥ : SimpleGraph (Fin r))).degree x ≤ 2 * 2 ^ (120 - 1) + 2 := by
    cases x with
    | inl y => simpa using Cslib.ForMathlib.SimpleGraph.degree_cfiGraphOn_le hB_deg f y
    | inr _ => simp
  have : Nonempty (Fin N) := ⟨⟨0, lt_of_lt_of_le (Nat.mul_pos (by decide) hK_pos) hN⟩⟩
  refine ⟨G, H, inferInstance, inferInstance,
    ⟨fun ψ => hnoniso_pad.false ((φ₀.symm.trans ψ).trans φ₁)⟩,
    fun v => (φ₀.degree_eq v).symm.trans_le (hdeg_pad 0 _),
    fun v => (φ₁.degree_eq v).symm.trans_le (hdeg_pad (Pi.single u₀ 1) _),
    fun a b => (@bijPebbleWinsForever_graph_empty_iff_wlHistogram_eq _ _ _ _ G H d a b).2 hwl,
    hwl, forall_realize_countingFormula_empty_iff_wlHistogram_eq.2 hwl⟩

end Cslib.Logic.FO
