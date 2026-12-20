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
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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
  obtain ⟨u, hu_mem, hu_min⟩ := (reach x₀).exists_min_image (fun x => (reach x).card)
    ⟨x₀, mem_filter.2 ⟨mem_univ _, .refl⟩⟩
  refine ⟨{y | Relation.ReflTransGen R u y}, ⟨⟨u, .refl⟩, fun _ _ hux hxy => hux.tail hxy,
    fun x y hux huy => ?_⟩, u, .refl, (mem_filter.1 hu_mem).2⟩
  have heq : reach x = reach u := eq_of_subset_of_card_le
    (fun z hz => mem_filter.2 ⟨mem_univ _, hux.trans (mem_filter.1 hz).2⟩)
    (hu_min x (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu_mem).2.trans hux⟩))
  have hu_in : u ∈ reach x := heq ▸ mem_filter.2 ⟨mem_univ u, .refl⟩
  exact (mem_filter.1 hu_in).2.trans huy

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
    ∃ Q : Set (∀ i, S i), G.IsSinkEquilibrium Q :=
  let ⟨s₀⟩ := ‹Nonempty (∀ i, S i)›
  let ⟨Q, hQ, _⟩ := G.exists_isSinkEquilibrium_reachable s₀
  ⟨Q, hQ⟩

/-- **Singleton sink equilibria coincide with pure Nash equilibria**: on a game with finite nonempty
strategy sets, `s` is a pure Nash equilibrium if and only if `{s}` is a sink equilibrium. -/
theorem isPureNash_iff_isSinkEquilibrium_singleton [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    (G : CostGame ι S) (s : ∀ i, S i) :
    G.IsPureNash s ↔ G.IsSinkEquilibrium {s} := by
  refine ⟨fun hs => ⟨⟨s, rfl⟩, fun _ _ hu ⟨i, a, h, _, hlt⟩ =>
      ((hs i a).not_gt (Set.mem_singleton_iff.1 hu ▸ h ▸ hlt)).elim,
    fun _ _ hu hv => (Set.mem_singleton_iff.1 hu).trans (Set.mem_singleton_iff.1 hv).symm ▸ .refl⟩,
    fun hQ i b => by_contra fun hlt => ?_⟩
  let := Fintype.ofFinite (S i)
  obtain ⟨a, -, ha_min⟩ := univ.exists_min_image (fun c : S i => G.cost i (update s i c))
    univ_nonempty
  have hstrict : G.cost i (update s i a) < G.cost i s :=
    (ha_min b (mem_univ b)).trans_lt (not_le.1 hlt)
  have hmem : update s i a = s :=
    hQ.closed rfl ⟨i, a, rfl, fun c => ha_min c (mem_univ c), hstrict⟩
  exact lt_irrefl _ (hmem ▸ hstrict)

/-- **Under the finite improvement property, every sink equilibrium is a pure Nash singleton**:
a non-singleton sink equilibrium would contain a nontrivial best-response cycle, contradicting
`HasFIP`. -/
theorem isSinkEquilibrium_singleton_of_hasFIP [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    {G : CostGame ι S} (hFIP : G.HasFIP) {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q) :
    ∃ s, Q = {s} ∧ G.IsPureNash s := by
  obtain ⟨s, hs⟩ := hQ.nonempty
  have hsingle : Q = {s} := Set.ext fun t => ⟨fun ht => by_contra fun hne => by
    have hne' : t ≠ s := Set.mem_singleton_iff.not.1 hne
    have hlift : ∀ {u v}, Relation.ReflTransGen G.BestResponseStep u v →
        Relation.ReflTransGen (flip G.Improves) u v :=
      fun h => Relation.ReflTransGen.mono (fun _ _ hstep => hstep.improves) _ _ h
    have hst : Relation.TransGen (flip G.Improves) s t :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 (hlift (hQ.stronglyConnected hs ht))).resolve_left
        hne'
    have hts : Relation.TransGen (flip G.Improves) t s :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 (hlift (hQ.stronglyConnected ht hs))).resolve_left
        hne'.symm
    have hcycle : Relation.TransGen G.Improves s s :=
      Relation.transGen_swap.1 (hst.trans hts)
    exact @WellFounded.asymmetric _ _ (hasFIP_iff_wellFounded.1 hFIP).transGen _ _ hcycle hcycle,
    fun ht => ht ▸ hs⟩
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
  have hchoice (s : ∀ j, S j) (i : ι) :
      ∃ a : S i, G.IsBestResponse i s a ∧ (G.IsBestResponse i s (s i) → a = s i) := by
    by_cases hbr : G.IsBestResponse i s (s i)
    · exact ⟨s i, hbr, fun _ => rfl⟩
    · let := Fintype.ofFinite (S i)
      obtain ⟨a, -, ha⟩ := univ.exists_min_image (fun c : S i => G.cost i (update s i c))
        univ_nonempty
      exact ⟨a, fun c => ha c (mem_univ c), fun h => (hbr h).elim⟩
  exact ⟨⟨fun s i => (hchoice s i).choose, fun s i => (hchoice s i).choose_spec.1,
    fun s i => (hchoice s i).choose_spec.2⟩⟩

/-- Any lazy best-response policy preserves membership in every sink equilibrium `Q`. -/
theorem BestResponsePolicy.update_mem_of_isSinkEquilibrium {G : CostGame ι S}
    (pol : G.BestResponsePolicy) {Q : Set (∀ i, S i)} (hQ : G.IsSinkEquilibrium Q)
    {s : ∀ i, S i} (hs : s ∈ Q) (i : ι) :
    update s i (pol.choose s i) ∈ Q := by
  by_cases hbr : G.IsBestResponse i s (s i)
  · rwa [pol.lazy s i hbr, update_eq_self]
  · obtain ⟨b, hb⟩ : ∃ b, G.cost i (update s i b) < G.cost i s := by
      simpa only [IsBestResponse, not_forall, not_le, update_eq_self] using hbr
    exact hQ.closed hs
      ⟨i, pol.choose s i, rfl, pol.isBestResponse s i, (pol.isBestResponse s i b).trans_lt hb⟩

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
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, bestResponseMatrix, ← sum_div,
    ← Nat.cast_sum, div_eq_one_iff_eq hcard_pos.ne']
  have hpart : ∑ t : ∀ i, S i,
      (univ.filter fun i : ι => update s i (br s i) = t).card = Fintype.card ι := by
    simpa only [mem_univ, filter_true, card_univ] using
      Finset.sum_card_fiberwise_eq_card_filter (s := (univ : Finset ι))
        (t := (univ : Finset (∀ i, S i))) (g := fun i => update s i (br s i))
  exact_mod_cast (sum_congr rfl fun t _ => congrArg Finset.card (by ext i; simp)).trans hpart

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
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, M, bestResponseMatrix, ← sum_div,
      ← Nat.cast_sum, div_eq_one_iff_eq hcard_pos.ne']
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := (univ : Finset ι))
      (t := (univ : Finset Q)) (g := fun i => (⟨update s.val i (pol.choose s.val i),
        pol.update_mem_of_isSinkEquilibrium hQ s.property i⟩ : Q))
    exact_mod_cast (sum_congr rfl fun t _ => congrArg Finset.card <|
      by ext i; simp [Subtype.ext_iff]).symm.trans (hfib.trans (by simp))
  obtain ⟨pQ, hpQ_nn, hpQ_sum, hpQ_stat⟩ := Matrix.exists_vecMul_eq_self_of_mem_rowStochastic hM
  let π : (∀ i, S i) → ℝ := fun s => if hs : s ∈ Q then pQ ⟨s, hs⟩ else 0
  have hsum_eq (f : (∀ i, S i) → ℝ) : ∑ s : ∀ i, S i, π s * f s = ∑ s : Q, pQ s * f s.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ Q),
      sum_eq_zero (s := (univ : Finset {s // s ∉ Q})) fun s _ => by simp [π, s.property], add_zero]
    exact sum_congr rfl fun s _ => by simp [π, s.property]
  refine ⟨π, ⟨fun s => ?_, ?_, funext fun t => ?_⟩, fun s hs => by simp [π, hs]⟩
  · dsimp only [π]
    split_ifs with hs
    exacts [hpQ_nn ⟨s, hs⟩, le_rfl]
  · simpa only [mul_one] using (hsum_eq fun _ => 1).trans (by simpa only [mul_one] using hpQ_sum)
  · simp only [Matrix.vecMul, dotProduct]
    rw [hsum_eq (fun s => bestResponseMatrix pol.choose s t)]
    by_cases ht : t ∈ Q
    · simpa only [Matrix.vecMul, dotProduct, M, π, ht, dite_true] using congrFun hpQ_stat ⟨t, ht⟩
    · simp only [π, ht, dite_false]
      refine sum_eq_zero fun s _ => mul_eq_zero_of_right _ ?_
      simp only [bestResponseMatrix, div_eq_zero_iff, Nat.cast_eq_zero, card_eq_zero,
        filter_eq_empty_iff]
      exact Or.inl fun i _ heq => ht (heq ▸ pol.update_mem_of_isSinkEquilibrium hQ s.property i)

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
  have hrow (s : ∀ i, S i) : ∑ t, bestResponseMatrix br s t * f t =
      (∑ i : ι, f (update s i (br s i))) / (Fintype.card ι : ℝ) := by
    simp only [bestResponseMatrix, div_mul_eq_mul_div, ← sum_div]
    refine congrArg (· / _) ?_
    have hsplit (t : ∀ i, S i) : ((univ.filter fun i : ι => update s i (br s i) = t).card : ℝ) *
        f t = ∑ i : ι, if update s i (br s i) = t then f t else 0 := by
      simp [sum_ite]
    simp_rw [hsplit]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by simp
  have hexp : ∑ s, π s * f s =
      (∑ s, π s * ∑ i, f (update s i (br s i))) / (Fintype.card ι : ℝ) := by
    calc ∑ s, π s * f s
        = ∑ t, (π ᵥ* bestResponseMatrix br) t * f t := by rw [hπ.stationary]
      _ = ∑ s, π s * ∑ t, bestResponseMatrix br s t * f t := by sum_ring [Matrix.vecMul, dotProduct]
      _ = (∑ s, π s * ∑ i, f (update s i (br s i))) / (Fintype.card ι : ℝ) := by sum_ring [hrow]
  have hmul := (eq_div_iff hcard_pos.ne').1 hexp
  have hconst : ∑ s, π s * ∑ _i : ι, f s = (Fintype.card ι : ℝ) * ∑ s, π s * f s := by sum_ring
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
  have hstep1 : 0 ≤ α * (∑ s, π s * ∑ i, G.cost i (update s i (br s i))) -
      ∑ s, π s * G.socialCost s := by
    rw [← show ∑ s, π s * ∑ i, (α * G.cost i (update s i (br s i)) - G.cost i s) =
        α * (∑ s, π s * ∑ i, G.cost i (update s i (br s i))) - ∑ s, π s * G.socialCost s by
      sum_ring [socialCost], ← hπ.sum_drift_eq_zero G.socialCost]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => hExt s i (br s i)) (hπ.nonneg s)
  have hstep34 : ∑ s, π s * ∑ i, G.cost i (update s i (br s i)) ≤
      lam * G.socialCost s' + μ * ∑ s, π s * G.socialCost s := by
    calc ∑ s, π s * ∑ i, G.cost i (update s i (br s i))
        ≤ ∑ s, π s * (lam * G.socialCost s' + μ * G.socialCost s) :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
            ((sum_le_sum fun i _ => hbr s i (s' i)).trans (hSmooth s s')) (hπ.nonneg s)
      _ = lam * G.socialCost s' + μ * ∑ s, π s * G.socialCost s := by
          have : ∑ s, π s * (lam * G.socialCost s' + μ * G.socialCost s) =
              (∑ s, π s) * (lam * G.socialCost s') + μ * ∑ s, π s * G.socialCost s := by sum_ring
          rw [this, hπ.sum_eq_one, one_mul]
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 hαμ)]
  nlinarith [mul_le_mul_of_nonneg_left hstep34 hα]

end MarkovChain

end CostGame

end Cslib.GameTheory
