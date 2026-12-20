/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.CostSharing
public import CslibFrontier.GameTheory.Strategic.StrongNash
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strong Nash equilibria of fair cost-sharing games

Every strong Nash equilibrium of a `k`-player fair cost-sharing game costs at most `H k` times
the optimum (Epstein, Feldman and Mansour [EpsteinFeldmanMansour2009]; [Roughgarden2013CS364A],
Lecture #15, Theorem 3.2). Unlike the price-of-stability bound
`exists_isPureNash_fairCostSharing_socialCost_le_harmonic_mul`, this bounds *every* strong Nash
equilibrium, but it does not assert that one exists, and in general none need exist
([Roughgarden2013CS364A], Lecture #15, Section 4 and Figure 4, pp. 9–10).

The proof uses only that no nonempty coalition has a joint deviation from which *every* member
strictly gains. We therefore prove the bound for strong equilibria (`CostGame.IsStrongEquilibrium`)
and obtain the Lecture #15 statement for strong Nash equilibria (`CostGame.IsStrongNash`, where a
deviation counts if no member loses and some member gains) through
`CostGame.IsStrongNash.isStrongEquilibrium`.

The proof ([Roughgarden2013CS364A], Lecture #15, proof of Theorem 3.2) peels players off the grand
coalition. Fix a strong equilibrium `s` and any profile `t`. A nonempty coalition `A` does not all
gain by jointly switching to `t`, so some member `i ∈ A` has
`cost i s ≤ cost i (A.piecewise t s)` (display (5)). When latencies are nonincreasing in the load,
the players outside `A` only help `i`, so `cost i (A.piecewise t s)` is at most the cost of `i` at
`t` with only the members of `A` present (display (7)). That cost is exactly the drop of the
coalition's Rosenthal potential when `i` leaves the coalition (display (8)). Removing `i` and
repeating telescopes to `socialCost s ≤ Φ t`, Rosenthal's potential of `t`. The argument uses only
that latencies are nonincreasing in the load, so we state it for every atomic congestion game with
that property and specialize it to fair cost sharing, where `Φ t ≤ H k * socialCost t`.

The opt-out game shows that `H k` is tight: for `ε > 0`, everyone opting out is a strong Nash
equilibrium ([Roughgarden2013CS364A], Lecture #15, Section 3), and it is the only strong
equilibrium.

When all players share one strategy set `P` and one resource map `R` (in a network, a common
source and a common sink), strong Nash equilibria exist and are optimal ([Roughgarden2013CS364A],
Exercise Set #8, Exercise 67): everyone playing a cheapest strategy is a strong Nash equilibrium,
and at a costlier profile the grand coalition gains by switching to a cheapest strategy played in
it or in the optimum. This uses the Pareto optimality of strong Nash equilibria, so it is stated
for `IsStrongNash`. Conversely, a minimum-cost profile is a strong Nash equilibrium: everyone always
pays at least `OPT / k`, and at an optimum nobody pays more. Together these give the exercise's
one-to-one correspondence between strong Nash equilibria and minimum-cost outcomes.

We also establish both sides of the existence question for fair cost-sharing games:

* **Non-existence in general networks (`noStrongNashGame`)** ([Roughgarden2013CS364A], Lecture #15,
  Section 4, Figure 4, p. 10): the two-player, six-arc directed network of Figure 4 has a unique
  pure Nash equilibrium (cost `(5, 5)`), from which the grand coalition strictly improves both
  players to `(4, 4)`. Hence it admits neither a strong equilibrium (`IsStrongEquilibrium`) nor a
  strong Nash equilibrium (`IsStrongNash`).
* **Existence on asymmetric parallel links
  (`exists_isStrongEquilibrium_fairCostSharing_singleton`)**
  (after [EpsteinFeldmanMansour2009]; primary text not inspected, so no internal locator is cited):
  when every strategy chooses a single resource `{link i a}` from player `i`'s allowed links,
  iteratively peeling a link minimizing the average cost share `c e / |avail U e|` produces a
  strong equilibrium (`IsStrongEquilibrium`).
* **Separation of `IsStrongNash` on asymmetric parallel links (`parallelNoStrongNashGame`)**:
  three players on two cost-`2` parallel links (where players `0` and `2` are restricted to
  distinct links and player `1` may use either) admit a strong equilibrium (`IsStrongEquilibrium`)
  but no strong Nash equilibrium (`IsStrongNash`), showing that the strict-deviation notion
  `IsStrongEquilibrium` cannot be strengthened to `IsStrongNash` in the asymmetric singleton
  existence theorem.

## Main definitions

* `Cslib.GameTheory.CongestionGame.noStrongNashResources`,
  `Cslib.GameTheory.CongestionGame.noStrongNashCost`,
  `Cslib.GameTheory.CongestionGame.noStrongNashGame`: the two-player, six-edge fair cost-sharing
  game of [Roughgarden2013CS364A], Lecture #15, Figure 4.
* `Cslib.GameTheory.CongestionGame.parallelNoStrongNashLink`,
  `Cslib.GameTheory.CongestionGame.parallelNoStrongNashGame`: three-player, two-link asymmetric
  parallel-link fair cost-sharing game separating `IsStrongEquilibrium` from `IsStrongNash`.

## Main results

* `Cslib.GameTheory.CongestionGame.socialCost_le_rosenthalPotential_of_isStrongEquilibrium`: in
  an atomic congestion game whose latencies are nonincreasing in the load (on loads `≥ 1`), every
  strong equilibrium costs at most Rosenthal's potential of every profile.
* `Cslib.GameTheory.CongestionGame.socialCost_fairCostSharing_le_harmonic_mul_of_isStrongNash`
  ([EpsteinFeldmanMansour2009]; [Roughgarden2013CS364A], Lecture #15, Theorem 3.2): **every strong
  Nash equilibrium of a `k`-player fair cost-sharing game costs at most `H k` times the optimum**.
  The same bound for every strong equilibrium is
  `socialCost_fairCostSharing_le_harmonic_mul_of_isStrongEquilibrium`.
* `Cslib.GameTheory.CongestionGame.isStrongNash_fairCostSharing_iff`,
  `Cslib.GameTheory.CongestionGame.exists_isStrongNash_fairCostSharing_const`
  ([Roughgarden2013CS364A], Exercise Set #8, Exercise 67): with a common strategy set and resource
  map, the strong Nash equilibria are exactly the minimum-cost profiles, and everyone playing a
  cheapest strategy is one (`isStrongNash_fairCostSharing_const`).
* `Cslib.GameTheory.CongestionGame.isStrongNash_optOut_true`,
  `Cslib.GameTheory.CongestionGame.isStrongNash_optOut_iff`,
  `Cslib.GameTheory.CongestionGame.isStrongEquilibrium_optOut_iff`: for `ε > 0`, the unique strong
  Nash equilibrium, and the unique strong equilibrium, of the opt-out game is that every player opts
  out.
* `Cslib.GameTheory.CongestionGame.exists_isStrongNash_optOut_mul_lt` ([Roughgarden2013CS364A],
  Lecture #15, Section 3): **`H k` cannot be lowered**: for every `r < H k` some opt-out game has a
  strong Nash equilibrium, and every strong equilibrium costs more than `r` times the optimum.
* `Cslib.GameTheory.CongestionGame.noStrongNashGame_def`,
  `Cslib.GameTheory.CongestionGame.noStrongNashCost_nonneg`,
  `Cslib.GameTheory.CongestionGame.isPureNash_noStrongNashGame_iff`,
  `Cslib.GameTheory.CongestionGame.not_isStrongEquilibrium_noStrongNashGame`,
  `Cslib.GameTheory.CongestionGame.not_isStrongNash_noStrongNashGame` ([Roughgarden2013CS364A],
  Lecture #15, Section 4, Figure 4): **a fair cost-sharing game with no strong equilibrium and no
  strong Nash equilibrium**.
* `Cslib.GameTheory.CongestionGame.exists_isStrongEquilibrium_fairCostSharing_singleton`
  (after [EpsteinFeldmanMansour2009]): **every (possibly asymmetric) parallel-link / singleton fair
  cost-sharing game has a strong equilibrium**.
* `Cslib.GameTheory.CongestionGame.parallelNoStrongNashGame_def`,
  `Cslib.GameTheory.CongestionGame.not_isStrongNash_parallelNoStrongNashGame`,
  `Cslib.GameTheory.CongestionGame.isStrongEquilibrium_parallelNoStrongNashGame`: asymmetric
  parallel-link fair cost-sharing games can lack a strong Nash equilibrium (`IsStrongNash`) while
  admitting a strong equilibrium (`IsStrongEquilibrium`).

## References

* [EpsteinFeldmanMansour2009]
* [Roughgarden2013CS364A]
-/

public section

namespace Cslib.GameTheory.CongestionGame

variable {ι : Type*} {S : ι → Type*} {E : Type*} [DecidableEq E] (C : CongestionGame ι S E)

/-- The number of members of the coalition `A` that use the resource `e` at the profile `t`. -/
private def coalitionLoad (A : Finset ι) (t : ∀ i, S i) (e : E) : ℕ :=
  (A.filter fun i => e ∈ C.resources i (t i)).card

/-- Rosenthal's potential of the profile `t` restricted to the members of the coalition `A`. -/
private def coalitionPotential [Fintype ι] (A : Finset ι) (t : ∀ i, S i) : ℝ :=
  ∑ e ∈ Finset.univ.biUnion (fun i => C.resources i (t i)),
    ∑ n ∈ Finset.range (C.coalitionLoad A t e), C.latency e (n + 1)

variable [DecidableEq ι]

/-- The coalition's load splits off the contribution of a member `i ∈ A`. -/
private theorem coalitionLoad_eq {A : Finset ι} {i : ι} (hi : i ∈ A) (t : ∀ i, S i) (e : E) :
    C.coalitionLoad A t e
      = C.coalitionLoad (A.erase i) t e + if e ∈ C.resources i (t i) then 1 else 0 := by
  unfold coalitionLoad
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_erase_add _ _ hi]

variable [Fintype ι]

/-- **The potential drop when a player leaves the coalition is its cost** ([Roughgarden2013CS364A],
Lecture #15, (8)): removing a member `i ∈ A` lowers the coalition's potential by
`∑ e ∈ resources i (t i), latency e (coalitionLoad A t e)`, the cost of `i` at `t` when only the
members of `A` are present. -/
private theorem coalitionPotential_eq {A : Finset ι} {i : ι} (hi : i ∈ A) (t : ∀ i, S i) :
    C.coalitionPotential A t = C.coalitionPotential (A.erase i) t
      + ∑ e ∈ C.resources i (t i), C.latency e (C.coalitionLoad A t e) := by
  unfold coalitionPotential
  have hsub : C.resources i (t i) ⊆ Finset.univ.biUnion (fun j => C.resources j (t j)) :=
    Finset.subset_biUnion_of_mem (fun j => C.resources j (t j)) (Finset.mem_univ i)
  rw [← Finset.inter_eq_right.2 hsub, ← Finset.sum_ite_mem, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [C.coalitionLoad_eq hi t e]
  split_ifs <;> simp [Finset.sum_range_succ]

/-- Only the members of `A` that use `e` at `t` are counted, so the coalition's load is at most the
load at the profile in which `A` plays `t` and the other players play `s`. -/
private theorem coalitionLoad_le_load (A : Finset ι) (t s : ∀ i, S i) (e : E) :
    C.coalitionLoad A t e ≤ C.load (A.piecewise t s) e :=
  Finset.card_le_card fun i hi =>
    let ⟨hiA, hie⟩ := Finset.mem_filter.1 hi
    Finset.mem_filter.2 ⟨Finset.mem_univ i, by rwa [Finset.piecewise_eq_of_mem _ _ _ hiA]⟩

omit [DecidableEq ι] in
/-- The potential of the grand coalition is Rosenthal's potential. -/
private theorem coalitionPotential_univ [Fintype E] (t : ∀ i, S i) :
    C.coalitionPotential Finset.univ t = C.rosenthalPotential t := by
  rw [coalitionPotential, rosenthalPotential_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
  have h0 : C.coalitionLoad Finset.univ t e = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i hi hei =>
      he (Finset.mem_biUnion.2 ⟨i, hi, hei⟩))
  simp [h0]

/-- **Positive externalities** ([Roughgarden2013CS364A], Lecture #15, (7)): with latencies
nonincreasing on loads `≥ 1`, a member `i ∈ A` pays at most as much at `A.piecewise t s` as at `t`
with only the members of `A` present. -/
private theorem cost_piecewise_le (hC : ∀ e, AntitoneOn (C.latency e) (Set.Ici 1))
    {A : Finset ι} {i : ι} (hi : i ∈ A) (t s : ∀ i, S i) :
    C.toCostGame.cost i (A.piecewise t s)
      ≤ ∑ e ∈ C.resources i (t i), C.latency e (C.coalitionLoad A t e) := by
  rw [toCostGame_cost, Finset.piecewise_eq_of_mem _ _ _ hi]
  refine Finset.sum_le_sum fun e he => ?_
  have hpos : 1 ≤ C.coalitionLoad A t e :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, he⟩⟩
  have hle := C.coalitionLoad_le_load A t s e
  exact hC e (Set.mem_Ici.2 hpos) (Set.mem_Ici.2 (hpos.trans hle)) hle

variable {C}

/-- The telescoping step of the proof of [Roughgarden2013CS364A], Lecture #15, Theorem 3.2: the
total cost of the members of any coalition `A` at a strong equilibrium `s` is at most the
coalition's potential at `t`. -/
private theorem sum_cost_le_coalitionPotential_of_isStrongEquilibrium
    (hC : ∀ e, AntitoneOn (C.latency e) (Set.Ici 1)) {s : ∀ i, S i}
    (hs : C.toCostGame.IsStrongEquilibrium s) (t : ∀ i, S i) (A : Finset ι) :
    ∑ i ∈ A, C.toCostGame.cost i s ≤ C.coalitionPotential A t := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp [coalitionPotential, coalitionLoad]
    · obtain ⟨i, hi, hle⟩ := hs.exists_cost_le hA t
      rw [← Finset.sum_erase_add _ _ hi, C.coalitionPotential_eq hi t]
      linarith [ih (A.erase i) (Finset.erase_ssubset hi), C.cost_piecewise_le hC hi t s]

/-- **Strong equilibria cost at most Rosenthal's potential** in congestion games with
nonincreasing latencies ([Roughgarden2013CS364A], Lecture #15, proof of Theorem 3.2, displays
(5)–(8), there for strong Nash equilibria of fair cost-sharing games): if every latency is
nonincreasing on loads `≥ 1`, then every strong equilibrium `s` (no nonempty coalition has a joint
deviation from which every member strictly gains) has `socialCost s ≤ Φ t` for every profile `t`,
where `Φ` is Rosenthal's potential. Every strong Nash equilibrium is a strong equilibrium
(`CostGame.IsStrongNash.isStrongEquilibrium`). -/
theorem socialCost_le_rosenthalPotential_of_isStrongEquilibrium [Fintype E]
    (hC : ∀ e, AntitoneOn (C.latency e) (Set.Ici 1)) {s : ∀ i, S i}
    (hs : C.toCostGame.IsStrongEquilibrium s) (t : ∀ i, S i) :
    C.toCostGame.socialCost s ≤ C.rosenthalPotential t := by
  rw [← coalitionPotential_univ]
  exact sum_cost_le_coalitionPotential_of_isStrongEquilibrium hC hs t Finset.univ

/-- **The price of anarchy of strong equilibria in fair cost-sharing games is at most `H k`**
([Roughgarden2013CS364A], Lecture #15, proof of Theorem 3.2): in a fair cost-sharing game with
`k = Fintype.card ι` players and nonnegative resource costs, every strong equilibrium `s` (no
nonempty coalition has a joint deviation from which every member strictly gains) has
`socialCost s ≤ H k * socialCost t` for every profile `t`. The Lecture #15 statement for strong
Nash equilibria is `socialCost_fairCostSharing_le_harmonic_mul_of_isStrongNash`. -/
theorem socialCost_fairCostSharing_le_harmonic_mul_of_isStrongEquilibrium
    {resources : ∀ i, S i → Finset E} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {s : ∀ i, S i}
    (hs : (fairCostSharing resources c).toCostGame.IsStrongEquilibrium s) (t : ∀ i, S i) :
    (fairCostSharing resources c).toCostGame.socialCost s
      ≤ harmonic (Fintype.card ι) * (fairCostSharing resources c).toCostGame.socialCost t := by
  refine (sum_cost_le_coalitionPotential_of_isStrongEquilibrium
    (fun e => antitoneOn_latency_fairCostSharing resources (hc e)) hs t Finset.univ).trans ?_
  rw [coalitionPotential, socialCost_fairCostSharing_biUnion, Finset.mul_sum]
  simp only [fairCostSharing_resources]
  refine Finset.sum_le_sum fun e _ => ?_
  simp only [fairCostSharing_latency, div_eq_mul_inv, ← Finset.mul_sum, Nat.cast_add,
    Nat.cast_one, ← cast_harmonic]
  rw [mul_comm]
  have := hc e
  gcongr
  exact_mod_cast harmonic_mono ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

/-- **The price of anarchy of strong Nash equilibria in fair cost-sharing games is at most `H k`**
[EpsteinFeldmanMansour2009] ([Roughgarden2013CS364A], Lecture #15, Theorem 3.2): in a fair
cost-sharing game with `k = Fintype.card ι` players and nonnegative resource costs, every strong
Nash equilibrium `s` has `socialCost s ≤ H k * socialCost t` for every profile `t`. The bound
holds for every strong Nash equilibrium, but strong Nash equilibria need not exist. It holds more
generally for strong equilibria
(`socialCost_fairCostSharing_le_harmonic_mul_of_isStrongEquilibrium`), and
`exists_isStrongNash_optOut_mul_lt` shows that `H k` cannot be lowered. -/
theorem socialCost_fairCostSharing_le_harmonic_mul_of_isStrongNash
    {resources : ∀ i, S i → Finset E} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {s : ∀ i, S i}
    (hs : (fairCostSharing resources c).toCostGame.IsStrongNash s) (t : ∀ i, S i) :
    (fairCostSharing resources c).toCostGame.socialCost s
      ≤ harmonic (Fintype.card ι) * (fairCostSharing resources c).toCostGame.socialCost t :=
  socialCost_fairCostSharing_le_harmonic_mul_of_isStrongEquilibrium hc
    (CostGame.IsStrongNash.isStrongEquilibrium hs) t

end Cslib.GameTheory.CongestionGame

/-! ### Common strategy sets: strong Nash equilibria are optimal -/

namespace Cslib.GameTheory.CongestionGame

variable {ι : Type*} {E : Type*} [Fintype ι] [DecidableEq E] {c : E → ℝ} {P : Type*}
  {R : P → Finset E}

/-- **Everyone playing a cheapest strategy is a strong Nash equilibrium** when all players share
the strategy set `P` and the resource map `R` ([Roughgarden2013CS364A], Exercise Set #8,
Exercise 67, the network case of a common source and a common sink): each player pays
`c(R p) / k`, and no player can pay less at any profile. -/
theorem isStrongNash_fairCostSharing_const [DecidableEq ι] (hc : ∀ e, 0 ≤ c e) {p : P}
    (hp : ∀ q, ∑ e ∈ R p, c e ≤ ∑ e ∈ R q, c e) :
    (fairCostSharing (fun (_ : ι) => R) c).toCostGame.IsStrongNash fun _ => p := by
  rintro A t ⟨-, i, -, hlt⟩
  rw [cost_fairCostSharing_const c] at hlt
  linarith [sum_div_card_le_cost_fairCostSharing (fun (_ : ι) => R) c hc
      (A.piecewise t fun _ => p) i,
    div_le_div_of_nonneg_right (hp (A.piecewise t (fun _ => p) i))
      (Nat.cast_nonneg (Fintype.card ι))]

/-- **Strong Nash equilibria are optimal when all players share the strategy set**
([Roughgarden2013CS364A], Exercise Set #8, Exercise 67, the network case of a common source and a
common sink): in a fair cost-sharing game with nonnegative costs in which every player has the
strategy set `P` and the resource map `R`, every strong Nash equilibrium `s` has
`socialCost s ≤ socialCost t` for every profile `t`. If `t` were cheaper, a strategy `q` of least
cost among those played in `s` or `t` would cost less than `socialCost s`, and the grand coalition
would gain by switching to `q`. -/
theorem socialCost_fairCostSharing_le_of_isStrongNash [DecidableEq ι]
    (hc : ∀ e, 0 ≤ c e) {s : ι → P}
    (hs : (fairCostSharing (fun (_ : ι) => R) c).toCostGame.IsStrongNash s) (t : ι → P) :
    (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost s
      ≤ (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost t := by
  by_contra! hlt
  have ⟨j₀⟩ : Nonempty ι := by_contra fun h => by
    simp [not_nonempty_iff.mp h, CostGame.socialCost] at hlt
  have : Nonempty ι := ⟨j₀⟩
  classical
  obtain ⟨q, -, hq⟩ := (Finset.univ.image s ∪ Finset.univ.image t).exists_min_image
    (fun q => ∑ e ∈ R q, c e) ⟨s j₀, by simp⟩
  have hlow (i : ι) : (fairCostSharing (fun (_ : ι) => R) c).toCostGame.cost i (fun _ => q) ≤
      (fairCostSharing (fun (_ : ι) => R) c).toCostGame.cost i s := by
    rw [cost_fairCostSharing_const c]
    exact (div_le_div_of_nonneg_right (hq _ (by simp)) (Nat.cast_nonneg _)).trans
      (sum_div_card_le_cost_fairCostSharing (fun (_ : ι) => R) c hc s i)
  refine hs.not_pareto (fun _ => q) ⟨hlow, ?_⟩
  by_contra! hno
  have heq : (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost (fun _ => q) =
      (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost s :=
    Finset.sum_congr rfl fun i _ => le_antisymm (hlow i) (hno i)
  linarith [socialCost_fairCostSharing_const (ι := ι) (R := R) c q,
    hq (t j₀) (by simp), sum_le_socialCost_fairCostSharing (fun (_ : ι) => R) c hc t j₀]

/-- **Minimum-cost profiles are strong Nash equilibria when all players share the strategy set**
([Roughgarden2013CS364A], Exercise Set #8, Exercise 67, the network case of a common source and a
common sink): in a fair cost-sharing game with nonnegative costs in which every player has the
strategy set `P` and the resource map `R`, a profile `s` of minimum social cost is a strong Nash
equilibrium. At every profile a player with strategy `p` pays at least `c(R p) / k`, and
everyone playing `p` costs `c(R p)`, so every player always pays at least `socialCost s / k`.
The costs at `s` sum to `socialCost s`, so at `s` every player pays at most `socialCost s / k`, and
no player can pay less at any profile. -/
theorem isStrongNash_fairCostSharing_of_le [DecidableEq ι] (hc : ∀ e, 0 ≤ c e) {s : ι → P}
    (hs : ∀ t, (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost s
      ≤ (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost t) :
    (fairCostSharing (fun (_ : ι) => R) c).toCostGame.IsStrongNash s := by
  rintro A t ⟨-, i, -, hlt⟩
  have : Nonempty ι := ⟨i⟩
  have hlow (u : ι → P) (j : ι) :
      (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost s / Fintype.card ι ≤
        (fairCostSharing (fun (_ : ι) => R) c).toCostGame.cost j u :=
    (div_le_div_of_nonneg_right
      (by simpa only [socialCost_fairCostSharing_const] using hs fun _ => u j)
      (Nat.cast_nonneg _)).trans
      (sum_div_card_le_cost_fairCostSharing (fun (_ : ι) => R) c hc u j)
  have hsum_lt : ∑ _j : ι,
      (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost s / Fintype.card ι <
      (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost s :=
    Finset.sum_lt_sum (fun j _ => hlow s j)
      ⟨i, Finset.mem_univ i, (hlow (A.piecewise t s) i).trans_lt hlt⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- **Strong Nash equilibria are exactly the minimum-cost profiles when all players share the
strategy set** ([Roughgarden2013CS364A], Exercise Set #8, Exercise 67, the network case of a
common source and a common sink): in a fair cost-sharing game with nonnegative costs in which every
player has the strategy set `P` and the resource map `R`, a profile is a strong Nash equilibrium if
and only if it has minimum social cost. -/
theorem isStrongNash_fairCostSharing_iff [DecidableEq ι] (hc : ∀ e, 0 ≤ c e) (s : ι → P) :
    (fairCostSharing (fun (_ : ι) => R) c).toCostGame.IsStrongNash s ↔
      ∀ t, (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost s
        ≤ (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost t :=
  ⟨fun hs t => socialCost_fairCostSharing_le_of_isStrongNash hc hs t,
    isStrongNash_fairCostSharing_of_le hc⟩

/-- **Strong Nash equilibria exist and are optimal when all players share the strategy set**
([Roughgarden2013CS364A], Exercise Set #8, Exercise 67): a fair cost-sharing game with
nonnegative costs, a common nonempty finite strategy set `P` and a common resource map `R` has a
strong Nash equilibrium (everyone plays a cheapest strategy), and every strong Nash equilibrium is a
social optimum, so the price of anarchy of strong Nash equilibria is `1`. These are the
consequences the exercise draws from the correspondence `isStrongNash_fairCostSharing_iff`. -/
theorem exists_isStrongNash_fairCostSharing_const [DecidableEq ι] [Finite P]
    [Nonempty P] (hc : ∀ e, 0 ≤ c e) :
    ∃ p, (fairCostSharing (fun (_ : ι) => R) c).toCostGame.IsStrongNash (fun _ => p) ∧
      ∀ s t, (fairCostSharing (fun (_ : ι) => R) c).toCostGame.IsStrongNash s →
        (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost s
          ≤ (fairCostSharing (fun (_ : ι) => R) c).toCostGame.socialCost t := by
  obtain ⟨p, hp⟩ := Finite.exists_min fun q => ∑ e ∈ R q, c e
  exact ⟨p, isStrongNash_fairCostSharing_const hc hp,
    fun s t hs => socialCost_fairCostSharing_le_of_isStrongNash hc hs t⟩

end Cslib.GameTheory.CongestionGame

namespace Cslib.GameTheory.CongestionGame

variable {k : ℕ} {ε : ℝ}

/-- **Everyone opting out is a strong Nash equilibrium** of the opt-out game for `ε > 0`
([Roughgarden2013CS364A], Lecture #15, Section 3): after any joint deviation that leaves some
player sharing, the sharing player `j` with the largest index pays more than its private cost
`1 / (j + 1)` (`exists_one_div_lt_cost_optOut`), and `j` belongs to the deviating coalition. -/
theorem isStrongNash_optOut_true (hε : 0 < ε) :
    (optOut k ε).toCostGame.IsStrongNash fun _ => true := by
  rintro A t ⟨hle, i, -, hlt⟩
  by_cases hu : A.piecewise t (fun _ => true) = fun _ => true
  · exact lt_irrefl _ (hu ▸ hlt)
  · obtain ⟨j, hj, hjlt⟩ := exists_one_div_lt_cost_optOut hε hu
    have hjA : j ∈ A := by_contra fun hjA => by
      simp [Finset.piecewise_eq_of_notMem _ _ _ hjA] at hj
    have hcost : (optOut k ε).toCostGame.cost j (fun _ => true) = 1 / ((j : ℕ) + 1 : ℝ) := by
      simp [optOut_cost]
    linarith [hle j hjA]

/-- **The opt-out game has a unique strong Nash equilibrium** for `ε > 0`: every player opts out.
A strong Nash equilibrium is a pure Nash equilibrium, and the pure Nash equilibrium is unique
(`isPureNash_optOut_iff`). -/
theorem isStrongNash_optOut_iff (hε : 0 < ε) (s : Fin k → Bool) :
    (optOut k ε).toCostGame.IsStrongNash s ↔ s = fun _ => true :=
  ⟨fun hs => (isPureNash_optOut_iff hε s).1 hs.isPureNash, fun h => h ▸ isStrongNash_optOut_true hε⟩

/-- **The opt-out game has a unique strong equilibrium** for `ε > 0`: every player opts out. A
strong equilibrium is a pure Nash equilibrium, and the pure Nash equilibrium is unique
(`isPureNash_optOut_iff`). -/
theorem isStrongEquilibrium_optOut_iff (hε : 0 < ε) (s : Fin k → Bool) :
    (optOut k ε).toCostGame.IsStrongEquilibrium s ↔ s = fun _ => true :=
  ⟨fun hs => (isPureNash_optOut_iff hε s).1 hs.isPureNash,
    fun h => h ▸ (isStrongNash_optOut_true hε).isStrongEquilibrium⟩

/-- **The bound `H k` is tight for strong Nash equilibria** ([Roughgarden2013CS364A], Lecture #15,
Section 3: the opt-out game has a strong Nash equilibrium of cost `H k` times the optimum): for
`k ≥ 1` players and every `r < H k` there is `ε > 0` such that the opt-out game `optOut k ε` has a
strong Nash equilibrium (everyone opting out), and every strong equilibrium `s`, in particular every
strong Nash equilibrium, has `socialCost s > r * socialCost s'` for the profile `s'` in which every
player shares. So neither `socialCost_fairCostSharing_le_harmonic_mul_of_isStrongNash` nor
`socialCost_fairCostSharing_le_harmonic_mul_of_isStrongEquilibrium` holds with `r` in place of
`H k`. -/
theorem exists_isStrongNash_optOut_mul_lt (hk : k ≠ 0) {r : ℝ} (hr : r < harmonic k) :
    ∃ ε > 0, (optOut k ε).toCostGame.IsStrongNash (fun _ => true) ∧
      ∀ s, (optOut k ε).toCostGame.IsStrongEquilibrium s →
        r * (optOut k ε).toCostGame.socialCost (fun _ => false)
          < (optOut k ε).toCostGame.socialCost s := by
  obtain ⟨ε, hε, h⟩ := exists_forall_isPureNash_optOut_mul_lt hk hr
  exact ⟨ε, hε, isStrongNash_optOut_true hε, fun s hs => h s hs.isPureNash⟩

end Cslib.GameTheory.CongestionGame

/-! ### Non-existence in general fair cost-sharing networks (Lecture #15, Figure 4) -/

namespace Cslib.GameTheory.CongestionGame

/-- Resource sets of the two-player, six-arc fair cost-sharing network of [Roughgarden2013CS364A],
Lecture #15, Section 4, Figure 4 (p. 10), on vertices `s₁, s₂, v, t₁, t₂` with arcs
`0 = (s₁, s₂)` (cost `1`), `1 = (s₁, v)` (cost `2`), `2 = (s₂, v)` (cost `3`),
`3 = (v, t₁)` (cost `3`), `4 = (v, t₂)` (cost `2`), and `5 = (t₁, t₂)` (cost `1`):
* Player `0` (`s₁ → t₁`): `false ↦ {1, 3}` (`s₁ → v → t₁`), `true ↦ {0, 2, 3}` (`s₁ → s₂ → v → t₁`).
* Player `1` (`s₂ → t₂`): `false ↦ {2, 4}` (`s₂ → v → t₂`),
  `true ↦ {2, 3, 5}` (`s₂ → v → t₁ → t₂`). -/
def noStrongNashResources : Fin 2 → Bool → Finset (Fin 6)
  | 0, false => {1, 3}
  | 0, true => {0, 2, 3}
  | 1, false => {2, 4}
  | 1, true => {2, 3, 5}

/-- Fixed arc costs `![1, 2, 3, 3, 2, 1]` for the network of [Roughgarden2013CS364A], Lecture #15,
Figure 4 (p. 10). -/
def noStrongNashCost : Fin 6 → ℝ := ![1, 2, 3, 3, 2, 1]

/-- The **two-player fair cost-sharing game with no strong Nash equilibrium**
([Roughgarden2013CS364A], Lecture #15, Section 4, Figure 4, p. 10). -/
noncomputable def noStrongNashGame : CongestionGame (Fin 2) (fun _ => Bool) (Fin 6) :=
  fairCostSharing noStrongNashResources noStrongNashCost

/-- `noStrongNashGame` is the fair cost-sharing game with resources `noStrongNashResources` and
costs `noStrongNashCost`. -/
theorem noStrongNashGame_def :
    noStrongNashGame = fairCostSharing noStrongNashResources noStrongNashCost := by
  rw [noStrongNashGame]

/-- All arc costs of `noStrongNashGame` are nonnegative. -/
theorem noStrongNashCost_nonneg (e : Fin 6) : 0 ≤ noStrongNashCost e := by
  fin_cases e <;> norm_num [noStrongNashCost]

/-- Explicit player costs in `noStrongNashGame` across all four strategy profiles. -/
private theorem noStrongNashGame_cost (i : Fin 2) (s : Fin 2 → Bool) :
    noStrongNashGame.toCostGame.cost i s =
      match i, s 0, s 1 with
      | 0, false, false => 5
      | 0, false, true => 7 / 2
      | 0, true, false => 11 / 2
      | 0, true, true => 4
      | 1, false, false => 5
      | 1, false, true => 11 / 2
      | 1, true, false => 7 / 2
      | 1, true, true => 4 := by
  have hs : s = ![s 0, s 1] := by
    ext j
    fin_cases j <;> rfl
  rw [hs]
  generalize s 0 = a
  generalize s 1 = b
  fin_cases i <;> cases a <;> cases b <;>
    · simp only [noStrongNashGame, toCostGame_cost, fairCostSharing_resources,
        fairCostSharing_latency, noStrongNashResources, load, noStrongNashCost,
        Finset.mem_insert, Finset.mem_singleton, Finset.card_filter, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num

/-- **Unique pure Nash equilibrium of Figure 4** ([Roughgarden2013CS364A], Lecture #15, Section 4,
Figure 4, p. 10): `(false, false)` (each player taking its two-arc path through `v`, costs `(5, 5)`)
is the unique pure Nash equilibrium of `noStrongNashGame`. -/
theorem isPureNash_noStrongNashGame_iff (s : Fin 2 → Bool) :
    noStrongNashGame.toCostGame.IsPureNash s ↔ s = fun _ => false := by
  refine ⟨fun hs => ?_, ?_⟩
  · have h0 := hs 0 false
    have h1 := hs 1 false
    simp only [noStrongNashGame_cost, Function.update_apply, Fin.reduceEq, ↓reduceIte] at h0 h1
    cases ha : s 0 <;> cases hb : s 1 <;> simp only [ha, hb] at h0 h1
    · exact funext fun i => by fin_cases i <;> assumption
    · norm_num at h1
    · norm_num at h0
    · norm_num at h0
  · rintro rfl i a
    fin_cases i <;> cases a <;>
      simp only [noStrongNashGame_cost, Function.update_apply] <;> norm_num

/-- **Non-existence of strong equilibria in fair cost-sharing games** ([Roughgarden2013CS364A],
Lecture #15, Section 4, Figure 4, p. 10): `noStrongNashGame` admits no strong equilibrium
(`IsStrongEquilibrium`). Its unique pure Nash equilibrium `(false, false)` has costs `(5, 5)`,
while the grand coalition deviating to `(true, true)` lowers both players' costs to `(4, 4)`. -/
theorem not_isStrongEquilibrium_noStrongNashGame (s : Fin 2 → Bool) :
    ¬ noStrongNashGame.toCostGame.IsStrongEquilibrium s := by
  intro hs
  have hff : s = fun _ => false := (isPureNash_noStrongNashGame_iff s).1 hs.isPureNash
  subst hff
  refine hs Finset.univ (fun _ => true) ⟨⟨0, Finset.mem_univ 0⟩, fun i _ => ?_⟩
  rw [Finset.piecewise_univ]
  fin_cases i <;> simp only [noStrongNashGame_cost] <;> norm_num

/-- **Non-existence of strong Nash equilibria in fair cost-sharing games**
([Roughgarden2013CS364A], Lecture #15, Section 4, Figure 4, p. 10): `noStrongNashGame` admits no
strong Nash equilibrium (`IsStrongNash`). -/
theorem not_isStrongNash_noStrongNashGame (s : Fin 2 → Bool) :
    ¬ noStrongNashGame.toCostGame.IsStrongNash s :=
  fun hs => not_isStrongEquilibrium_noStrongNashGame s hs.isStrongEquilibrium

/-! ### Existence of strong equilibria on asymmetric parallel links (singleton resources) -/

/-- When every player in `S₁ ⊆ U` uses `e*` under `u` and `u, v` agree on `U \ S₁`, removing `S₁`
from `U` preserves the coalition load on every other link `e ≠ e*`. -/
private theorem coalitionLoad_singleton_sdiff {ι : Type*} {S : ι → Type*} {E : Type*}
    [DecidableEq ι] [DecidableEq E] (link : ∀ i, S i → E) (c : E → ℝ)
    {U S₁ : Finset ι} {e_star e : E} (hene : e ≠ e_star) {u v : ∀ i, S i}
    (huS₁ : ∀ j ∈ S₁, link j (u j) = e_star) (huv : ∀ j ∈ U \ S₁, u j = v j) :
    (fairCostSharing (fun i a => {link i a}) c).coalitionLoad U u e =
      (fairCostSharing (fun i a => {link i a}) c).coalitionLoad (U \ S₁) v e := by
  refine congrArg Finset.card (Finset.ext fun j => ?_)
  simp only [Finset.mem_filter, Finset.mem_sdiff, fairCostSharing_resources, Finset.mem_singleton]
  by_cases hj : j ∈ S₁
  · simp [hj, huS₁ j hj, hene]
  · exact ⟨fun ⟨hjU, hje⟩ => ⟨⟨hjU, hj⟩, huv j (Finset.mem_sdiff.2 ⟨hjU, hj⟩) ▸ hje⟩,
      fun ⟨⟨hjU, _⟩, hje⟩ => ⟨hjU, (huv j (Finset.mem_sdiff.2 ⟨hjU, hj⟩)).symm ▸ hje⟩⟩

/-- Greedy minimum-average-cost peeling step on a subset `U` of players: iteratively assigning all
remaining players that can use a link `e*` minimizing `c e / |avail U e|` yields a profile `s`
that admits no strictly beneficial deviation within `U`. -/
private theorem exists_peeled_singleton_strongEquilibrium
    {ι : Type*} {S : ι → Type*} {E : Type*}
    [DecidableEq ι] [DecidableEq E] [Finite E] [∀ i, Nonempty (S i)]
    (link : ∀ i, S i → E) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) (U : Finset ι) :
    let G := fairCostSharing (fun i a => {link i a}) c
    ∃ s : ∀ i, S i, ∀ A : Finset ι, A.Nonempty → A ⊆ U → ∀ u : ∀ i, S i,
      (∀ j ∈ U \ A, u j = s j) →
      ∃ i ∈ A, c (link i (s i)) / (G.coalitionLoad U s (link i (s i)) : ℝ) ≤
        c (link i (u i)) / (G.coalitionLoad U u (link i (u i)) : ℝ) := by
  intro G
  have := Fintype.ofFinite E
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · exact ⟨fun i => Classical.arbitrary (S i), fun A ⟨a, ha⟩ hAU =>
        absurd (hAU ha) (Finset.notMem_empty a)⟩
    · let avail : E → Finset ι := fun e => U.filter fun i => ∃ a : S i, link i a = e
      obtain ⟨e_star, he_star_mem, he_star_min⟩ :=
        (Finset.univ.filter fun e => (avail e).Nonempty).exists_min_image
          (fun e => c e / ((avail e).card : ℝ))
          ⟨link i₀ (Classical.arbitrary _), Finset.mem_filter.2 ⟨Finset.mem_univ _,
            i₀, Finset.mem_filter.2 ⟨hi₀, Classical.arbitrary _, rfl⟩⟩⟩
      set S₁ : Finset ι := avail e_star
      have hS₁_sub : S₁ ⊆ U := Finset.filter_subset _ U
      set U' : Finset ι := U \ S₁
      obtain ⟨s', hs'⟩ := ih U' (Finset.sdiff_ssubset hS₁_sub (Finset.mem_filter.1 he_star_mem).2)
      let s : ∀ i, S i := fun i =>
        if hi : i ∈ S₁ then Classical.choose (Finset.mem_filter.1 hi).2 else s' i
      have hs_S₁ : ∀ i ∈ S₁, link i (s i) = e_star := fun i hi => by
        simpa only [s, hi, ↓reduceDIte] using Classical.choose_spec (Finset.mem_filter.1 hi).2
      have hs_U' : ∀ i ∈ U', s i = s' i := fun i hi => by
        simp only [s, (Finset.mem_sdiff.1 hi).2, ↓reduceDIte]
      have hload_S₁ : G.coalitionLoad U s e_star = S₁.card :=
        congrArg Finset.card (Finset.ext fun j => by
          simp only [Finset.mem_filter, G, fairCostSharing_resources, Finset.mem_singleton]
          exact ⟨fun ⟨hjU, hje⟩ => Finset.mem_filter.2 ⟨hjU, s j, hje.symm⟩,
            fun hjS₁ => ⟨hS₁_sub hjS₁, (hs_S₁ j hjS₁).symm⟩⟩)
      refine ⟨s, fun A hAne hAU u hu => ?_⟩
      by_cases hinter : (A ∩ S₁).Nonempty
      · obtain ⟨i, hi⟩ := hinter
        obtain ⟨hiA, hiS₁⟩ := Finset.mem_inter.1 hi
        set e := link i (u i)
        refine ⟨i, hiA, ?_⟩
        rw [hs_S₁ i hiS₁, hload_S₁]
        refine (he_star_min e (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          i, Finset.mem_filter.2 ⟨hAU hiA, u i, rfl⟩⟩)).trans
          (div_le_div_of_nonneg_left (hc e) ?_ ?_)
        · exact_mod_cast Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hAU hiA, by simp [G]⟩⟩
        · exact_mod_cast Finset.card_le_card fun j hj => by
            obtain ⟨hjU, hje⟩ := Finset.mem_filter.1 hj
            exact Finset.mem_filter.2 ⟨hjU, u j, Eq.symm (by simpa [G] using hje)⟩
      · have hdisj : Disjoint A S₁ :=
          Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hinter)
        have hAU' : A ⊆ U' := Finset.subset_sdiff.2 ⟨hAU, hdisj⟩
        obtain ⟨i, hiA, hle⟩ := hs' A hAne hAU' u fun j hj => by
          obtain ⟨hjU', hjnotA⟩ := Finset.mem_sdiff.1 hj
          rw [hu j (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hjU').1, hjnotA⟩), hs_U' j hjU']
        have hiU' : i ∈ U' := hAU' hiA
        have hne_e (a : S i) : link i a ≠ e_star := fun heq =>
          (Finset.mem_sdiff.1 hiU').2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hiU').1, a, heq⟩)
        have hS₁_u : ∀ j ∈ S₁, link j (u j) = e_star := fun j hjS₁ =>
          (hu j (Finset.mem_sdiff.2 ⟨hS₁_sub hjS₁, Finset.disjoint_right.1 hdisj hjS₁⟩)).symm ▸
            hs_S₁ j hjS₁
        exact ⟨i, hiA, by
          rwa [coalitionLoad_singleton_sdiff link c (hne_e (s i)) hs_S₁ hs_U',
            coalitionLoad_singleton_sdiff link c (hne_e (u i)) hS₁_u (fun _ _ => rfl),
            hs_U' i hiU']⟩

/-- **Existence of strong equilibria in asymmetric parallel-link (singleton) fair cost-sharing
games** (after [EpsteinFeldmanMansour2009]): if every strategy of every player chooses a single
resource `{link i a}` from player `i`'s allowed set of resources and all resource costs are
nonnegative, then a strong equilibrium (`IsStrongEquilibrium`) exists.

This cannot be strengthened to `IsStrongNash` in general; see
`not_isStrongNash_parallelNoStrongNashGame`. -/
theorem exists_isStrongEquilibrium_fairCostSharing_singleton
    {ι : Type*} {S : ι → Type*} {E : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq E] [Finite E] [∀ i, Nonempty (S i)]
    {link : ∀ i, S i → E} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) :
    ∃ s, (fairCostSharing (fun i a => {link i a}) c).toCostGame.IsStrongEquilibrium s := by
  obtain ⟨s, hs⟩ := exists_peeled_singleton_strongEquilibrium link hc Finset.univ
  refine ⟨s, CostGame.isStrongEquilibrium_iff.2 fun A hA t => ?_⟩
  obtain ⟨i, hiA, hle⟩ := hs A hA (Finset.subset_univ A) (A.piecewise t s)
    fun j hj => Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_sdiff.1 hj).2
  exact ⟨i, hiA, by simpa [toCostGame_cost, load, coalitionLoad] using hle⟩

/-! ### Asymmetric parallel links separating `IsStrongEquilibrium` from `IsStrongNash` -/

/-- Link choice map of the three-player, two-link asymmetric parallel-link separation game:
player `0` is restricted to link `false`, player `1` may choose either `false` or `true`, and
player `2` is restricted to link `true`. -/
def parallelNoStrongNashLink : Fin 3 → Bool → Bool
  | 0, _ => false
  | 1, b => b
  | 2, _ => true

/-- **Three-player, two-link asymmetric parallel-link fair cost-sharing game** where both links
have cost `2`: player `0` can only use `false`, player `1` can use either link, and player `2` can
only use `true`. Every profile is a strong equilibrium (`IsStrongEquilibrium`), yet no profile is
a strong Nash equilibrium (`IsStrongNash`). -/
noncomputable def parallelNoStrongNashGame : CongestionGame (Fin 3) (fun _ => Bool) Bool :=
  fairCostSharing (fun i b => {parallelNoStrongNashLink i b}) (fun _ => 2)

/-- `parallelNoStrongNashGame` is the fair cost-sharing game with singleton resources
`fun i b => {parallelNoStrongNashLink i b}` and constant link cost `2`. -/
theorem parallelNoStrongNashGame_def :
    parallelNoStrongNashGame =
      fairCostSharing (fun i b => {parallelNoStrongNashLink i b}) (fun _ => 2) := by
  rw [parallelNoStrongNashGame]

/-- Player costs in `parallelNoStrongNashGame` depend only on player `1`'s choice `s 1`. -/
private theorem parallelNoStrongNashGame_cost (i : Fin 3) (s : Fin 3 → Bool) :
    parallelNoStrongNashGame.toCostGame.cost i s =
      match i with
      | 0 => if s 1 then 2 else 1
      | 1 => 1
      | 2 => if s 1 then 1 else 2 := by
  fin_cases i <;> cases h1 : s 1 <;>
    · simp only [parallelNoStrongNashGame, toCostGame_cost, fairCostSharing_resources,
        fairCostSharing_latency, parallelNoStrongNashLink, load, Finset.sum_singleton,
        Finset.card_filter, Fin.sum_univ_three, Finset.mem_singleton]
      norm_num [h1]

/-- **No strong Nash equilibrium exists in `parallelNoStrongNashGame`**: whichever link player `1`
chooses, player `1` and the unshared player can form a coalition switching player `1` to the other
link, keeping player `1`'s cost at `1` while dropping the other player's cost from `2` to `1`. -/
theorem not_isStrongNash_parallelNoStrongNashGame (s : Fin 3 → Bool) :
    ¬ parallelNoStrongNashGame.toCostGame.IsStrongNash s := by
  intro hs
  cases h1 : s 1
  · refine hs {1, 2} (fun _ => true) ⟨fun i hi => ?_, 2, by decide, ?_⟩
    · fin_cases i <;> simp [parallelNoStrongNashGame_cost, h1, Finset.piecewise] at hi ⊢
    · simp [parallelNoStrongNashGame_cost, h1, Finset.piecewise]
  · refine hs {0, 1} (fun _ => false) ⟨fun i hi => ?_, 0, by decide, ?_⟩
    · fin_cases i <;> simp [parallelNoStrongNashGame_cost, h1, Finset.piecewise] at hi ⊢
    · simp [parallelNoStrongNashGame_cost, h1, Finset.piecewise]

/-- Every profile of `parallelNoStrongNashGame` is a strong equilibrium (`IsStrongEquilibrium`):
player `1` always pays `1` (and can never strictly gain), and without player `1` switching,
neither player `0` nor player `2` can change its cost. -/
theorem isStrongEquilibrium_parallelNoStrongNashGame (s : Fin 3 → Bool) :
    parallelNoStrongNashGame.toCostGame.IsStrongEquilibrium s := by
  rw [CostGame.isStrongEquilibrium_iff]
  intro A ⟨i, hiA⟩ t
  by_cases h1 : (1 : Fin 3) ∈ A
  · exact ⟨1, h1, by simp [parallelNoStrongNashGame_cost]⟩
  · exact ⟨i, hiA, by
      fin_cases i <;> simp [parallelNoStrongNashGame_cost, Finset.piecewise_eq_of_notMem _ _ _ h1]⟩

end Cslib.GameTheory.CongestionGame
