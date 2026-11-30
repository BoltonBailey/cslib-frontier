/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
public import CslibFrontier.GameTheory.Strategic.Potential
public import CslibFrontier.GameTheory.Strategic.Smooth
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sink equilibria and smoothness bounds for best-response dynamics

When a finite strategic game lacks pure Nash equilibria (such as weighted nonlinear atomic
congestion games, [Roughgarden2007Routing], Example 18.7, p. 467), Goemans, Mirrokni, and Vetta
[GoemansMirrokniVetta2005] (surveyed in [Roughgarden2007Routing], §18.4.2 Remark 18.26, p. 477, and
§18.6.2, p. 482) introduced **sink equilibria**: terminal strongly connected components (sink SCCs)
of the unilateral best-response dynamics graph.

Unlike pure Nash equilibria, sink equilibria exist in every finite nonempty game and are reachable
from every starting strategy profile. Under a lazy random-player best-response Markov chain
(picking a player uniformly at random and moving it to a best response, staying put when already at
a best response), every sink equilibrium `Q` is closed under transitions and therefore supports a
stationary distribution `π` (via `Matrix.exists_vecMul_eq_self_of_mem_rowStochastic`). When the
game combines `(λ, μ)`-smoothness with a bounded unilateral externality constant `α`
(`socialCost (update s i a) - socialCost s ≤ α * cost i (update s i a) - cost i s`) satisfying
`α * μ < 1`, every stationary distribution `π` of best-response dynamics has expected social cost
at most `(α * λ) / (1 - α * μ)` times the social cost of every benchmark profile `s'`.

## Main definitions

* `Cslib.GameTheory.IsSinkComponent`: a nonempty, closed, strongly connected subset (terminal SCC)
  of a directed relation `R`.
* `Cslib.GameTheory.CostGame.IsBestResponse`, `Cslib.GameTheory.CostGame.BestResponseStep`,
  `Cslib.GameTheory.CostGame.IsSinkEquilibrium`: player best responses, strict best-response
  transitions, and sink equilibria on a `CostGame`.
* `Cslib.GameTheory.CostGame.BestResponsePolicy`: a lazy best-response selection rule.
* `Cslib.GameTheory.CostGame.bestResponseMatrix`,
  `Cslib.GameTheory.CostGame.IsBestResponseStationary`: the uniform random-player best-response
  transition matrix and its stationary probability distributions.
* `Cslib.GameTheory.CostGame.HasBoundedUnilateralExternality`: unilateral social-cost externality
  bound `socialCost (update s i a) - socialCost s ≤ α * cost i (update s i a) - cost i s`.

## Main results

* `Cslib.GameTheory.exists_isSinkComponent_reachable`: every finite directed graph has a terminal
  SCC reachable from any starting vertex.
* `Cslib.GameTheory.CostGame.exists_isSinkEquilibrium_reachable`,
  `Cslib.GameTheory.CostGame.exists_isSinkEquilibrium`: every finite nonempty `CostGame` has a
  sink equilibrium reachable from every profile.
* `Cslib.GameTheory.CostGame.isPureNash_iff_isSinkEquilibrium_singleton`,
  `Cslib.GameTheory.CostGame.isSinkEquilibrium_singleton_of_hasFIP`: singleton sink equilibria
  coincide with pure Nash equilibria, and under the FIP every sink equilibrium is a pure Nash
  singleton.
* `Cslib.GameTheory.CostGame.exists_isBestResponseStationary_supported`: every sink equilibrium of
  a finite `CostGame` supports a stationary distribution of any lazy best-response Markov chain.
* `Cslib.GameTheory.CostGame.IsSmooth.expected_socialCost_le_of_isBestResponseStationary`:
  `(α * λ) / (1 - α * μ)` expected social-cost bound for any stationary distribution of
  best-response dynamics in a `(λ, μ)`-smooth game with bounded unilateral externality `α`.

## References

* [M. X. Goemans, V. S. Mirrokni, and A. Vetta, *Sink Equilibria and
  Convergence*][GoemansMirrokniVetta2005]
* [T. Roughgarden, *Routing Games*][Roughgarden2007Routing], Remark 18.26, p. 477, and §18.6.2,
  p. 482
* [T. Roughgarden, *Intrinsic Robustness of the Price of Anarchy*][Roughgarden2015]
-/

public noncomputable section

open Finset Function
open scoped Matrix

namespace Cslib.GameTheory

/-! ### Terminal strongly connected components of finite directed graphs -/

/-- A subset `Q` of vertices is a **terminal strongly connected component** (sink SCC) of a
directed relation `R` if it is nonempty, closed under outgoing `R`-edges, and every pair of
vertices in `Q` is mutually reachable via `Relation.ReflTransGen R`. -/
structure IsSinkComponent {α : Type*} (R : α → α → Prop) (Q : Set α) : Prop where
  /-- A sink component contains at least one vertex. -/
  nonempty : Q.Nonempty
  /-- No outgoing `R`-edge leaves `Q`. -/
  closed : ∀ ⦃u v⦄, u ∈ Q → R u v → v ∈ Q
  /-- Every two vertices in `Q` are mutually reachable via `R`-paths. -/
  stronglyConnected : ∀ ⦃u v⦄, u ∈ Q → v ∈ Q → Relation.ReflTransGen R u v

/-- **Existence of a reachable terminal SCC in every finite directed graph**: starting from any
vertex `x₀` in a finite type `α`, there is a sink component `Q` containing a vertex reachable from
`x₀`. -/
theorem exists_isSinkComponent_reachable {α : Type*} [Finite α] (R : α → α → Prop) (x₀ : α) :
    ∃ Q : Set α, IsSinkComponent R Q ∧ ∃ s ∈ Q, Relation.ReflTransGen R x₀ s := by
  classical
  let := Fintype.ofFinite α
  let reach (x : α) : Finset α := univ.filter fun y => Relation.ReflTransGen R x y
  have hmem_reach : ∀ x, x ∈ reach x := fun x =>
    mem_filter.2 ⟨mem_univ x, .refl⟩
  have hne : (reach x₀).Nonempty := ⟨x₀, hmem_reach x₀⟩
  obtain ⟨u, hu_mem, hu_min⟩ := (reach x₀).exists_min_image (fun x => (reach x).card) hne
  have hreach_sub : ∀ {x y}, Relation.ReflTransGen R x y → reach y ⊆ reach x := by
    intro x y hxy z hz
    exact mem_filter.2 ⟨mem_univ z, hxy.trans (mem_filter.1 hz).2⟩
  refine ⟨{y | Relation.ReflTransGen R u y}, ⟨⟨u, .refl⟩, ?_, ?_⟩, u, .refl,
    (mem_filter.1 hu_mem).2⟩
  · intro x y hux hxy
    exact hux.tail hxy
  · intro x y hux huy
    have hx_mem_r0 : x ∈ reach x₀ :=
      mem_filter.2 ⟨mem_univ x, (mem_filter.1 hu_mem).2.trans hux⟩
    have hsub : reach x ⊆ reach u := hreach_sub hux
    have hcard_le : (reach u).card ≤ (reach x).card := hu_min x hx_mem_r0
    have heq : reach x = reach u := eq_of_subset_of_card_le hsub hcard_le
    have hxu : Relation.ReflTransGen R x u :=
      (mem_filter.1 (heq.symm ▸ hmem_reach u)).2
    exact hxu.trans huy

namespace CostGame

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι] (G : CostGame ι S)

/-! ### Best-response transitions and sink equilibria -/

/-- Strategy `a : S i` is a **best response** for player `i` at profile `s` if it minimizes `i`'s
cost among all unilateral deviations from `s`. -/
@[expose] def IsBestResponse (i : ι) (s : ∀ j, S j) (a : S i) : Prop :=
  ∀ b : S i, G.cost i (update s i a) ≤ G.cost i (update s i b)

/-- A **strict best-response transition** `s → t`: some player `i` switches to a best response
`a : S i` that strictly lowers `i`'s cost (`G.cost i t < G.cost i s`). -/
@[expose] def BestResponseStep (s t : ∀ i, S i) : Prop :=
  ∃ i, ∃ a : S i, t = update s i a ∧ G.IsBestResponse i s a ∧ G.cost i t < G.cost i s

/-- A **sink equilibrium** of `G` ([GoemansMirrokniVetta2005]; [Roughgarden2007Routing], Remark
18.26, p. 477): a terminal strongly connected component of the best-response graph
`G.BestResponseStep`. -/
@[expose] def IsSinkEquilibrium (Q : Set (∀ i, S i)) : Prop :=
  IsSinkComponent G.BestResponseStep Q

variable {G}

/-- Every strict best-response transition is a unilateral improvement step (`G.Improves t s`). -/
theorem BestResponseStep.improves {s t : ∀ i, S i} (h : G.BestResponseStep s t) :
    G.Improves t s := by
  obtain ⟨i, a, rfl, _, hlt⟩ := h
  exact ⟨i, a, rfl, hlt⟩

/-- **Existence of a reachable sink equilibrium**: from every starting profile `s₀` of a finite
`CostGame`, there exists a sink equilibrium reachable by best-response steps. -/
theorem exists_isSinkEquilibrium_reachable [Finite (∀ i, S i)] (G : CostGame ι S)
    (s₀ : ∀ i, S i) :
    ∃ Q : Set (∀ i, S i), G.IsSinkEquilibrium Q ∧
      ∃ s ∈ Q, Relation.ReflTransGen G.BestResponseStep s₀ s :=
  exists_isSinkComponent_reachable G.BestResponseStep s₀

/-- **Unconditional existence of sink equilibria** ([GoemansMirrokniVetta2005];
[Roughgarden2007Routing], Remark 18.26, p. 477): every finite nonempty `CostGame` admits at least
one sink equilibrium. -/
theorem exists_isSinkEquilibrium [Finite (∀ i, S i)] [Nonempty (∀ i, S i)] (G : CostGame ι S) :
    ∃ Q : Set (∀ i, S i), G.IsSinkEquilibrium Q := by
  obtain ⟨s₀⟩ := ‹Nonempty (∀ i, S i)›
  obtain ⟨Q, hQ, _⟩ := G.exists_isSinkEquilibrium_reachable s₀
  exact ⟨Q, hQ⟩

/-- **Singleton sink equilibria coincide with pure Nash equilibria**: on a game with finite nonempty
strategy sets, `s` is a pure Nash equilibrium if and only if `{s}` is a sink equilibrium. -/
theorem isPureNash_iff_isSinkEquilibrium_singleton [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    (G : CostGame ι S) (s : ∀ i, S i) :
    G.IsPureNash s ↔ G.IsSinkEquilibrium {s} := by
  constructor
  · intro hs
    refine ⟨⟨s, rfl⟩, fun u v hu hstep => ?_, fun u v hu hv => ?_⟩
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      obtain ⟨i, a, rfl, _, hlt⟩ := hstep
      exact ((hs i a).not_gt hlt).elim
    · rw [Set.mem_singleton_iff] at hu hv
      subst hu; subst hv
      exact .refl
  · intro hQ i b
    by_contra hlt
    push Not at hlt
    let := Fintype.ofFinite (S i)
    obtain ⟨a, -, ha_min⟩ := univ.exists_min_image (fun c : S i => G.cost i (update s i c))
      univ_nonempty
    have hbr : G.IsBestResponse i s a := fun c => ha_min c (mem_univ c)
    have hstrict : G.cost i (update s i a) < G.cost i s := (hbr b).trans_lt hlt
    have hmem : update s i a ∈ ({s} : Set (∀ j, S j)) :=
      hQ.closed rfl ⟨i, a, rfl, hbr, hstrict⟩
    rw [Set.mem_singleton_iff] at hmem
    rw [hmem] at hstrict
    exact lt_irrefl _ hstrict

/-- **Under the finite improvement property, every sink equilibrium is a pure Nash singleton**:
a non-singleton sink equilibrium would contain a nontrivial best-response cycle, contradicting
`HasFIP`. -/
theorem isSinkEquilibrium_singleton_of_hasFIP [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    {G : CostGame ι S} (hFIP : G.HasFIP) {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q) :
    ∃ s, Q = {s} ∧ G.IsPureNash s := by
  obtain ⟨s, hs⟩ := hQ.nonempty
  have hsingle : Q = {s} := by
    ext t
    refine ⟨fun ht => ?_, fun ht => ht ▸ hs⟩
    by_contra hne
    have hne' : s ≠ t := fun heq => hne (by simp [heq])
    have hst : Relation.ReflTransGen G.BestResponseStep s t := hQ.stronglyConnected hs ht
    have hts : Relation.ReflTransGen G.BestResponseStep t s := hQ.stronglyConnected ht hs
    have hlift : ∀ {u v}, Relation.ReflTransGen G.BestResponseStep u v →
        Relation.ReflTransGen (flip G.Improves) u v := by
      intro u v h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail hstep.improves
    have htrans_st : Relation.TransGen (flip G.Improves) s t :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 (hlift hst)).resolve_left hne'.symm
    have htrans_ts : Relation.TransGen (flip G.Improves) t s :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 (hlift hts)).resolve_left hne'
    have hcycle : Relation.TransGen G.Improves s s :=
      Relation.transGen_swap.1 (htrans_st.trans htrans_ts)
    have hwf := (hasFIP_iff_wellFounded.1 hFIP).transGen
    exact @WellFounded.asymmetric _ _ hwf _ _ hcycle hcycle
  exact ⟨s, hsingle, (G.isPureNash_iff_isSinkEquilibrium_singleton s).2 (hsingle ▸ hQ)⟩

/-! ### Lazy best-response Markov chain and stationary distributions -/

/-- A **lazy best-response policy** selects, for each profile `s` and player `i`, a best response
`choose s i : S i`, staying at `s i` whenever `s i` is already a best response. -/
structure BestResponsePolicy (G : CostGame ι S) where
  /-- Best-response choice for player `i` at profile `s`. -/
  choose : (∀ j, S j) → ∀ i, S i
  /-- `choose s i` minimizes player `i`'s cost against `s`. -/
  isBestResponse : ∀ s i, G.IsBestResponse i s (choose s i)
  /-- If `s i` is already a best response, player `i` does not switch. -/
  lazy : ∀ s i, G.IsBestResponse i s (s i) → choose s i = s i

/-- Every game with finite nonempty strategy sets admits a lazy best-response policy. -/
theorem exists_bestResponsePolicy [∀ i, Finite (S i)] [∀ i, Nonempty (S i)] (G : CostGame ι S) :
    Nonempty G.BestResponsePolicy := by
  classical
  have hchoice : ∀ (s : ∀ j, S j) (i : ι),
      ∃ a : S i, G.IsBestResponse i s a ∧ (G.IsBestResponse i s (s i) → a = s i) := by
    intro s i
    by_cases hbr : G.IsBestResponse i s (s i)
    · exact ⟨s i, hbr, fun _ => rfl⟩
    · let := Fintype.ofFinite (S i)
      obtain ⟨a, -, ha⟩ := univ.exists_min_image (fun c : S i => G.cost i (update s i c))
        univ_nonempty
      exact ⟨a, fun c => ha c (mem_univ c), fun h => (hbr h).elim⟩
  exact ⟨{
    choose := fun s i => Classical.choose (hchoice s i)
    isBestResponse := fun s i => (Classical.choose_spec (hchoice s i)).1
    lazy := fun s i => (Classical.choose_spec (hchoice s i)).2
  }⟩

/-- Any lazy best-response policy preserves membership in every sink equilibrium `Q`. -/
theorem BestResponsePolicy.update_mem_of_isSinkEquilibrium {G : CostGame ι S}
    (pol : G.BestResponsePolicy) {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q)
    {s : ∀ i, S i} (hs : s ∈ Q) (i : ι) :
    update s i (pol.choose s i) ∈ Q := by
  by_cases hbr : G.IsBestResponse i s (s i)
  · rwa [pol.lazy s i hbr, update_eq_self]
  · have hlt : G.cost i (update s i (pol.choose s i)) < G.cost i s := by
      simp only [IsBestResponse, not_forall, not_le] at hbr
      obtain ⟨b, hb⟩ := hbr
      rw [update_eq_self] at hb
      exact (pol.isBestResponse s i b).trans_lt hb
    exact hQ.closed hs ⟨i, pol.choose s i, rfl, pol.isBestResponse s i, hlt⟩

section MarkovChain

variable [Fintype ι] [∀ i, Fintype (S i)]

open Classical in
/-- **Random-player best-response transition matrix**: from profile `s`, a player `i : ι` is drawn
uniformly at random (`1 / |ι|`) and updates its coordinate to `br s i`. -/
@[expose] def bestResponseMatrix (br : (∀ j, S j) → ∀ i, S i) :
    Matrix (∀ i, S i) (∀ i, S i) ℝ :=
  fun s t =>
    ((univ.filter fun i : ι => update s i (br s i) = t).card : ℝ) / (Fintype.card ι : ℝ)

/-- Every row of `bestResponseMatrix br` is a probability distribution when `ι` is nonempty. -/
theorem bestResponseMatrix_mem_rowStochastic [Nonempty ι] [DecidableEq (∀ i, S i)]
    (br : (∀ j, S j) → ∀ i, S i) :
    bestResponseMatrix br ∈ Matrix.rowStochastic ℝ (∀ i, S i) := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨fun s t => by simp only [bestResponseMatrix]; positivity, funext fun s => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, bestResponseMatrix, ← sum_div]
  have hpart : ∑ t : ∀ i, S i,
      (univ.filter fun i : ι => update s i (br s i) = t).card = Fintype.card ι := by
    simpa only [card_univ] using
      (Finset.sum_card_fiberwise_eq_card_filter (s := (univ : Finset ι))
        (t := (univ : Finset (∀ i, S i))) (g := fun i => update s i (br s i))).trans (by simp)
  rw [← Nat.cast_sum, div_eq_one_iff_eq hcard_pos.ne']
  exact_mod_cast (sum_congr rfl fun t _ => congrArg Finset.card
    (by ext i; simp)).trans hpart

/-- A probability vector `π` on profiles is **stationary** for the random-player best-response
Markov chain induced by `br` if `π ≥ 0`, `∑ s, π s = 1`, and `π ᵥ* bestResponseMatrix br = π`. -/
structure IsBestResponseStationary (br : (∀ j, S j) → ∀ i, S i)
    (π : (∀ i, S i) → ℝ) : Prop where
  /-- Every profile has nonnegative stationary probability. -/
  nonneg : ∀ s, 0 ≤ π s
  /-- Stationary probabilities sum to `1`. -/
  sum_eq_one : ∑ s, π s = 1
  /-- Balance equation `π ᵥ* P = π`. -/
  stationary : π ᵥ* bestResponseMatrix br = π

/-- **Existence of a stationary distribution supported on every sink equilibrium**
([GoemansMirrokniVetta2005]): for any sink equilibrium `Q` and lazy best-response policy `pol` on a
finite game with `[Nonempty ι]`, there exists a stationary distribution `π` of
`bestResponseMatrix pol.choose` with `∀ s, s ∉ Q → π s = 0`. -/
theorem exists_isBestResponseStationary_supported [Nonempty ι] (G : CostGame ι S)
    (pol : G.BestResponsePolicy) {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q) :
    ∃ π : (∀ i, S i) → ℝ, IsBestResponseStationary pol.choose π ∧ ∀ s, s ∉ Q → π s = 0 := by
  classical
  let : Nonempty Q := hQ.nonempty.to_subtype
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let M : Matrix Q Q ℝ := fun s t => bestResponseMatrix pol.choose s.val t.val
  have hM : M ∈ Matrix.rowStochastic ℝ Q := by
    refine ⟨fun s t => by simp only [M, bestResponseMatrix]; positivity, funext fun s => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, M, bestResponseMatrix, ← sum_div]
    have hpart : ∑ t : Q,
        (univ.filter fun i : ι => update s.val i (pol.choose s.val i) = t.val).card =
        Fintype.card ι := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := (univ : Finset ι))
        (t := (univ : Finset Q))
        (g := fun i => (⟨update s.val i (pol.choose s.val i),
          pol.update_mem_of_isSinkEquilibrium hQ s.property i⟩ : Q))
      have hcongr : ∀ t : Q,
          (univ.filter fun i : ι =>
            (⟨update s.val i (pol.choose s.val i),
              pol.update_mem_of_isSinkEquilibrium hQ s.property i⟩ : Q) = t).card =
          (univ.filter fun i : ι => update s.val i (pol.choose s.val i) = t.val).card :=
        fun t => by congr 1; ext i; simp [Subtype.ext_iff]
      simp_rw [hcongr] at hfib
      rw [hfib]
      simp [card_univ]
    rw [← Nat.cast_sum, hpart, div_self hcard_pos.ne']
  obtain ⟨pQ, hpQ_nn, hpQ_sum, hpQ_stat⟩ := Matrix.exists_vecMul_eq_self_of_mem_rowStochastic hM
  let π : (∀ i, S i) → ℝ := fun s => if hs : s ∈ Q then pQ ⟨s, hs⟩ else 0
  have hsum_eq : ∀ f : (∀ i, S i) → ℝ, ∑ s : ∀ i, S i, π s * f s = ∑ s : Q, pQ s * f s.val := by
    intro f
    have hfilt : (∑ s : ∀ i, S i, π s * f s) =
        ∑ s ∈ univ.filter (· ∈ Q), π s * f s := by
      symm
      refine sum_subset (subset_univ _) fun s _ hs => ?_
      have hns : s ∉ Q := by simpa only [mem_filter, mem_univ, true_and] using hs
      simp [π, hns]
    rw [hfilt]
    exact sum_bij (fun s hs => ⟨s, (mem_filter.1 hs).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun s _ => ⟨s.val, mem_filter.2 ⟨mem_univ _, s.property⟩, rfl⟩)
      (fun s hs => by simp [π, (mem_filter.1 hs).2])
  refine ⟨π, ⟨fun s => ?_, ?_, ?_⟩, fun s hs => by simp [π, hs]⟩
  · dsimp only [π]; split_ifs with hs; exacts [hpQ_nn ⟨s, hs⟩, le_rfl]
  · simpa only [mul_one] using (hsum_eq fun _ => 1).trans (by simpa only [mul_one] using hpQ_sum)
  · funext t
    simp only [Matrix.vecMul, dotProduct]
    rw [hsum_eq (fun s => bestResponseMatrix pol.choose s t)]
    by_cases ht : t ∈ Q
    · have hstat := congrFun hpQ_stat ⟨t, ht⟩
      simpa only [Matrix.vecMul, dotProduct, M, π, ht, dite_true] using hstat
    · simp only [π, ht, dite_false]
      refine sum_eq_zero fun s _ => ?_
      have hzero : bestResponseMatrix pol.choose s.val t = 0 := by
        simp only [bestResponseMatrix, div_eq_zero_iff]
        left
        rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        intro i _ heq
        exact ht (heq ▸ pol.update_mem_of_isSinkEquilibrium hQ s.property i)
      rw [hzero, mul_zero]

/-! ### Bounded unilateral externality and sink-equilibrium price of anarchy -/

/-- `G` has **bounded unilateral externality `α`** if whenever a single player `i` switches from
`s i` to `a`, total social cost increases by at most `α * cost i (update s i a) - cost i s`. -/
@[expose] def HasBoundedUnilateralExternality (G : CostGame ι S) (α : ℝ) : Prop :=
  ∀ (s : ∀ i, S i) (i : ι) (a : S i),
    G.socialCost (update s i a) - G.socialCost s ≤ α * G.cost i (update s i a) - G.cost i s

/-- Stationarity balance for an arbitrary test function `f`: under any stationary distribution `π`
of `bestResponseMatrix br`, the expected average one-step drift
`∑ s, π s * ∑ i, (f (update s i (br s i)) - f s)` is zero. -/
theorem IsBestResponseStationary.sum_drift_eq_zero [Nonempty ι]
    {br : (∀ j, S j) → ∀ i, S i} {π : (∀ i, S i) → ℝ}
    (hπ : IsBestResponseStationary br π) (f : (∀ i, S i) → ℝ) :
    ∑ s, π s * ∑ i, (f (update s i (br s i)) - f s) = 0 := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hrow : ∀ s : ∀ i, S i,
      ∑ t : ∀ i, S i, bestResponseMatrix br s t * f t =
        (∑ i : ι, f (update s i (br s i))) / (Fintype.card ι : ℝ) := by
    intro s
    have hsplit : ∀ t : ∀ i, S i, bestResponseMatrix br s t * f t =
        (∑ i : ι, if update s i (br s i) = t then f t else 0) / (Fintype.card ι : ℝ) := by
      intro t
      simp only [bestResponseMatrix, sum_ite, sum_const, nsmul_eq_mul, mul_zero, add_zero,
        div_mul_eq_mul_div]
    simp_rw [hsplit, ← sum_div]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq]
    simp only [mem_univ, ↓reduceIte]
  have hexp : ∑ s, π s * f s =
      (∑ s, π s * ∑ i, f (update s i (br s i))) / (Fintype.card ι : ℝ) := by
    calc ∑ s, π s * f s
        = ∑ t, (π ᵥ* bestResponseMatrix br) t * f t := by rw [hπ.stationary]
      _ = ∑ s, π s * ∑ t, bestResponseMatrix br s t * f t := by
          simp only [Matrix.vecMul, dotProduct, sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
      _ = ∑ s, π s * ((∑ i, f (update s i (br s i))) / (Fintype.card ι : ℝ)) := by
          simp_rw [hrow]
      _ = (∑ s, π s * ∑ i, f (update s i (br s i))) / (Fintype.card ι : ℝ) := by
          simp_rw [← mul_div_assoc, ← sum_div]
  have hmul : (Fintype.card ι : ℝ) * ∑ s, π s * f s =
      ∑ s, π s * ∑ i, f (update s i (br s i)) := by
    rw [hexp, mul_div_cancel₀ _ hcard_pos.ne']
  have hconst : ∑ s, π s * ∑ _i : ι, f s = (Fintype.card ι : ℝ) * ∑ s, π s * f s := by
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  simp only [sum_sub_distrib, mul_sub]
  linarith

/-- **Price of anarchy for sink equilibria via smoothness and bounded unilateral externalities**
(after [GoemansMirrokniVetta2005]; [Roughgarden2007Routing], Remark 18.26, p. 477): if `G` is
`(λ, μ)`-smooth and has bounded unilateral externality `α ≥ 0` with `α * μ < 1`, then every
stationary distribution `π` of a best-response Markov chain has expected social cost at most
`(α * λ) / (1 - α * μ)` times the social cost of every benchmark profile `s'`. -/
theorem IsSmooth.expected_socialCost_le_of_isBestResponseStationary [Nonempty ι]
    {G : CostGame ι S} {lam μ α : ℝ} (hSmooth : G.IsSmooth lam μ)
    (hExt : G.HasBoundedUnilateralExternality α) (hα : 0 ≤ α) (hαμ : α * μ < 1)
    {br : (∀ j, S j) → ∀ i, S i} (hbr : ∀ s i, G.IsBestResponse i s (br s i))
    {π : (∀ i, S i) → ℝ} (hπ : IsBestResponseStationary br π) (s' : ∀ i, S i) :
    ∑ s, π s * G.socialCost s ≤ (α * lam) / (1 - α * μ) * G.socialCost s' := by
  have hdrift := hπ.sum_drift_eq_zero G.socialCost
  have hstep1 : 0 ≤ ∑ s, π s * ∑ i, (α * G.cost i (update s i (br s i)) - G.cost i s) := by
    rw [← hdrift]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => hExt s i (br s i)) (hπ.nonneg s)
  have hstep2 : ∑ s, π s * G.socialCost s ≤
      α * ∑ s, π s * ∑ i, G.cost i (update s i (br s i)) := by
    have hsplit : ∑ s, π s * ∑ i, (α * G.cost i (update s i (br s i)) - G.cost i s) =
        α * (∑ s, π s * ∑ i, G.cost i (update s i (br s i))) -
          ∑ s, π s * G.socialCost s := by
      simp only [sum_sub_distrib, ← mul_sum, mul_sub, socialCost]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun s _ => by ring
    linarith
  have hstep3 : ∑ s, π s * ∑ i, G.cost i (update s i (br s i)) ≤
      ∑ s, π s * ∑ i, G.cost i (update s i (s' i)) :=
    sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => hbr s i (s' i)) (hπ.nonneg s)
  have hstep4 : ∑ s, π s * ∑ i, G.cost i (update s i (s' i)) ≤
      lam * G.socialCost s' + μ * ∑ s, π s * G.socialCost s := by
    calc ∑ s, π s * ∑ i, G.cost i (update s i (s' i))
        ≤ ∑ s, π s * (lam * G.socialCost s' + μ * G.socialCost s) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hSmooth s s') (hπ.nonneg s)
      _ = (∑ s, π s) * (lam * G.socialCost s') + μ * ∑ s, π s * G.socialCost s := by
          simp only [mul_add, sum_add_distrib, sum_mul, mul_sum]
          congr 1
          exact sum_congr rfl fun s _ => by ring
      _ = lam * G.socialCost s' + μ * ∑ s, π s * G.socialCost s := by
          rw [hπ.sum_eq_one, one_mul]
  have hcomb : (1 - α * μ) * ∑ s, π s * G.socialCost s ≤ (α * lam) * G.socialCost s' := by
    have h34 := mul_le_mul_of_nonneg_left (hstep3.trans hstep4) hα
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hαμ)]
  linarith

end MarkovChain

end CostGame

end Cslib.GameTheory
