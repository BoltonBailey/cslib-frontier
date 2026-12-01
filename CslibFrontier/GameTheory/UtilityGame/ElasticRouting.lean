/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.UtilityGame.Basic
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elastic atomic selfish routing as a non-monotone valid utility game

Formalizes [TardosWexler2007], Exercise 19.18 (pp. 515–516): an atomic selfish routing game with
player delay tolerances `tolerance i : ℝ` (`d_i`), where each player `i : ι` either routes one unit
of traffic along a path `p : P i` (using resources `resources i p : Finset E`) or opts out (`none`)
to receive utility `0`. A routed player earns surplus `d_i - ∑ e ∈ resources i p, delay e k_e`, and
social welfare is the sum of player surpluses.

We prove all three parts of Exercise 19.18:

1. **Pure Nash equilibrium existence (Exercise 19.18(a), p. 515):** Rosenthal's congestion
   potential shifted by `-∑_{i routed} d_i` is an exact potential of `toCostGame`
   (`isExactPotential_potential`), yielding the finite improvement property (`hasFIP`) and pure
   Nash equilibrium existence (`exists_isPureNash`) for every finite instance, with every player
   receiving nonnegative surplus at equilibrium (`utility_nonneg_of_isPureNash`).
2. **Valid utility game structure (Exercise 19.18(b), p. 516):** when each edge delay `delay e` is
   nondecreasing and discrete-convex on `ℕ_{≥ 1}`, the total edge latency `k ↦ k * delay e k` is
   discrete-convex on `ℕ`, making `socialValue` submodular and `toUtilityGame` a Vetta valid
   utility game (`isValid_toUtilityGame`).
3. **Failure of monotonicity (Exercise 19.18(c), p. 516):** adding a player's routing choice
   increases congestion on shared edges and can strictly reduce total social welfare even when
   every routed player retains nonnegative utility (`not_monotone_nonMonotoneWitness`,
   `exists_isValid_not_monotone`).

## Main definitions

* `Cslib.GameTheory.UtilityGame.ElasticRoutingGame`: atomic routing game with opt-out delay
  tolerances `tolerance` and edge delays `delay`.
* `ElasticRoutingGame.setLoad`, `ElasticRoutingGame.profileLoad`: edge loads on sets of
  player-tagged choices and on strategy profiles.
* `ElasticRoutingGame.socialValue`, `ElasticRoutingGame.utility`,
  `ElasticRoutingGame.toUtilityGame`, `ElasticRoutingGame.toCostGame`: set-level surplus, player
  payoffs, and `UtilityGame` / `CostGame` projections.
* `ElasticRoutingGame.potential`: shifted Rosenthal exact potential.

## Main results

* `ElasticRoutingGame.isExactPotential_potential`, `ElasticRoutingGame.hasFIP`,
  `ElasticRoutingGame.exists_isPureNash`, `ElasticRoutingGame.utility_nonneg_of_isPureNash`
  ([TardosWexler2007], Exercise 19.18(a), p. 515).
* `ElasticRoutingGame.isValid_toUtilityGame` ([TardosWexler2007], Exercise 19.18(b), p. 516).
* `ElasticRoutingGame.exists_isValid_not_monotone` ([TardosWexler2007], Exercise 19.18(c), p. 516).

## References

* [TardosWexler2007]
* [Vetta2002]
-/

public section

namespace Cslib.GameTheory.UtilityGame

open Cslib.Algorithms.Lean
open Finset

/-- An **atomic selfish routing game with delay tolerances** ([TardosWexler2007], Exercise 19.18,
pp. 515–516): player `i` may either opt out (`none`, utility `0`) or route unit traffic on a path
`p : P i` using resources `resources i p : Finset E`, earning surplus
`tolerance i - ∑ e ∈ resources i p, delay e k_e`. -/
structure ElasticRoutingGame (ι : Type*) (P : ι → Type*) (E : Type*) where
  /-- Resources (edges) traversed by player `i`'s path `p`. -/
  resources : ∀ i, P i → Finset E
  /-- Per-unit edge delay `ℓ_e(k)` when `k` players use edge `e`. -/
  delay : E → ℕ → ℝ
  /-- Maximum delay tolerance `d_i` of player `i`. -/
  tolerance : ι → ℝ

namespace ElasticRoutingGame

section Model

variable {ι : Type*} {P : ι → Type*} {E : Type*} (G : ElasticRoutingGame ι P E)

/-- Whether a player-tagged choice `x : Σ i, Option (P i)` routes on edge `e`. -/
@[expose] def usesEdge (e : E) (x : Σ i, Option (P i)) : Prop :=
  match x.2 with
  | none => False
  | some p => e ∈ G.resources x.1 p

instance instDecidableUsesEdge [DecidableEq E] (e : E) : DecidablePred (G.usesEdge e) := by
  intro ⟨i, a⟩
  cases a with
  | none => exact isFalse id
  | some p => exact inferInstanceAs (Decidable (e ∈ G.resources i p))

private lemma sum_ite_usesEdge [DecidableEq E] [Fintype E] (i : ι) (p : P i) (f : E → ℝ) :
    (∑ e : E, if G.usesEdge e ⟨i, some p⟩ then f e else 0) = ∑ e ∈ G.resources i p, f e := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext e
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, usesEdge]

/-- Number of routed choices in `T : Finset (Σ i, Option (P i))` using edge `e`. -/
def setLoad [DecidableEq E] (T : Finset (Σ i, Option (P i))) (e : E) : ℕ :=
  (T.filter fun x => G.usesEdge e x).card

/-- Number of players routing on edge `e` at strategy profile `s`. -/
def profileLoad [Fintype ι] [DecidableEq E] (s : ∀ i, Option (P i)) (e : E) : ℕ :=
  (Finset.univ.filter fun i => G.usesEdge e ⟨i, s i⟩).card

theorem setLoad_profileSet [Fintype ι] [DecidableEq E] (s : ∀ i, Option (P i)) (e : E) :
    G.setLoad (profileSet s) e = G.profileLoad s e := by
  unfold setLoad profileLoad
  rw [Finset.card_filter, Finset.card_filter, sum_profileSet]

/-- Set-level social welfare `V(T)`: sum of tolerances of routed choices in `T`, minus total edge
latency `∑ e, setLoad T e * delay e (setLoad T e)`. -/
def socialValue [DecidableEq E] [Fintype E] (T : Finset (Σ i, Option (P i))) : ℝ :=
  (∑ x ∈ T, Option.elim x.2 (0 : ℝ) fun _ => G.tolerance x.1) -
    ∑ e : E, (G.setLoad T e : ℝ) * G.delay e (G.setLoad T e)

/-- Utility `α_i(s)` of player `i` at profile `s`: `0` if opting out (`none`), and
`tolerance i - ∑ e ∈ resources i p, delay e (profileLoad s e)` if routing on `some p`. -/
def utility [Fintype ι] [DecidableEq E] (i : ι) (s : ∀ j, Option (P j)) : ℝ :=
  match s i with
  | none => 0
  | some p => G.tolerance i - ∑ e ∈ G.resources i p, G.delay e (G.profileLoad s e)

/-- Projection of `G` as a `UtilityGame` on opt-out strategies `Option (P i)`. -/
def toUtilityGame [Fintype ι] [DecidableEq E] [Fintype E] :
    UtilityGame ι (fun i => Option (P i)) where
  socialValue := G.socialValue
  utility := G.utility

/-- Cost-minimization strategic game `cost = -utility` associated to `G`. -/
def toCostGame [Fintype ι] [DecidableEq E] [Fintype E] :
    CostGame ι (fun i => Option (P i)) :=
  G.toUtilityGame.toCostGame

@[simp]
theorem toUtilityGame_socialValue [Fintype ι] [DecidableEq E] [Fintype E]
    (T : Finset (Σ i, Option (P i))) :
    G.toUtilityGame.socialValue T = G.socialValue T := by
  unfold toUtilityGame; rfl

@[simp]
theorem toUtilityGame_utility [Fintype ι] [DecidableEq E] [Fintype E]
    (i : ι) (s : ∀ j, Option (P j)) :
    G.toUtilityGame.utility i s = G.utility i s := by
  unfold toUtilityGame; rfl

@[simp]
theorem toCostGame_cost [Fintype ι] [DecidableEq E] [Fintype E]
    (i : ι) (s : ∀ j, Option (P j)) :
    G.toCostGame.cost i s = -G.utility i s := by
  unfold toCostGame
  rw [UtilityGame.toCostGame_cost, toUtilityGame_utility]

/-- Shifted Rosenthal potential for `G.toCostGame`:
`Φ(s) = ∑ e, ∑_{m=1}^{k_e(s)} delay e m - ∑_{i routed} tolerance i`. -/
def potential [Fintype ι] [DecidableEq E] [Fintype E] (s : ∀ i, Option (P i)) : ℝ :=
  (∑ e : E, ∑ m ∈ Finset.range (G.profileLoad s e), G.delay e (m + 1)) -
    ∑ i : ι, Option.elim (s i) (0 : ℝ) fun _ => G.tolerance i

end Model

/-! ### Part (a): Exact potential, FIP, and pure Nash equilibrium existence -/

section PartA

variable {ι : Type*} {P : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]
  (G : ElasticRoutingGame ι P E)

private theorem profileLoad_update (s : ∀ j, Option (P j)) (i : ι) (a : Option (P i)) (e : E) :
    G.profileLoad (Function.update s i a) e + (if G.usesEdge e ⟨i, s i⟩ then 1 else 0) =
      G.profileLoad s e + (if G.usesEdge e ⟨i, a⟩ then 1 else 0) := by
  have hcard : ∀ t : ∀ j, Option (P j),
      G.profileLoad t e = ∑ j : ι, if G.usesEdge e ⟨j, t j⟩ then 1 else 0 := fun t => by
    rw [profileLoad, Finset.card_filter]
  rw [hcard, hcard, Finset.sum_apply_update_of_mem (Finset.mem_univ i)
    (fun j b => if G.usesEdge e ⟨j, b⟩ then 1 else 0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  omega

/-- **Exercise 19.18(a) (exact potential)** ([TardosWexler2007], p. 515): `G.potential` is an exact
potential for `G.toCostGame`. -/
theorem isExactPotential_potential [Fintype E] :
    G.toCostGame.IsExactPotential G.potential := by
  intro s i a
  set s' := Function.update s i a with hs'_def
  have htol :
      (∑ j : ι, Option.elim (s' j) (0 : ℝ) fun _ => G.tolerance j) -
        (∑ j : ι, Option.elim (s j) (0 : ℝ) fun _ => G.tolerance j) =
      (Option.elim a (0 : ℝ) fun _ => G.tolerance i) -
        (Option.elim (s i) (0 : ℝ) fun _ => G.tolerance i) := by
    rw [hs'_def, Finset.sum_apply_update_of_mem (Finset.mem_univ i)
      (fun j b => Option.elim b (0 : ℝ) fun _ => G.tolerance j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  have hedge : ∀ e : E,
      (∑ m ∈ Finset.range (G.profileLoad s' e), G.delay e (m + 1)) -
        (∑ m ∈ Finset.range (G.profileLoad s e), G.delay e (m + 1)) =
      (if G.usesEdge e ⟨i, a⟩ then G.delay e (G.profileLoad s' e) else 0) -
        (if G.usesEdge e ⟨i, s i⟩ then G.delay e (G.profileLoad s e) else 0) := by
    intro e
    have hload := G.profileLoad_update s i a e
    rw [← hs'_def] at hload
    by_cases h1 : G.usesEdge e ⟨i, s i⟩ <;> by_cases h2 : G.usesEdge e ⟨i, a⟩
    · have heq : G.profileLoad s' e = G.profileLoad s e := by
        simp only [h1, h2, ↓reduceIte] at hload; omega
      simp only [h1, h2, ↓reduceIte, heq, sub_self]
    · have hlt : G.profileLoad s e = G.profileLoad s' e + 1 := by
        simp only [h1, h2, ↓reduceIte] at hload; omega
      simp only [h1, h2, ↓reduceIte, hlt, Finset.sum_range_succ]
      ring
    · have hgt : G.profileLoad s' e = G.profileLoad s e + 1 := by
        simp only [h1, h2, ↓reduceIte] at hload; omega
      simp only [h1, h2, ↓reduceIte, hgt, Finset.sum_range_succ]
      ring
    · have heq : G.profileLoad s' e = G.profileLoad s e := by
        simp only [h1, h2, ↓reduceIte] at hload; omega
      simp only [h1, h2, ↓reduceIte, heq, sub_self]
  have hutil_eq : ∀ (b : Option (P i)) (t : ∀ j, Option (P j)), t i = b →
      -G.utility i t =
        (∑ e : E, if G.usesEdge e ⟨i, b⟩ then G.delay e (G.profileLoad t e) else 0) -
          (Option.elim b (0 : ℝ) fun _ => G.tolerance i) := by
    intro b t hti
    cases b with
    | none =>
      simp [utility, hti, usesEdge]
    | some p =>
      simp only [utility, hti, Option.elim_some, G.sum_ite_usesEdge]
      ring
  have hpot_diff : G.potential s' - G.potential s =
      (∑ e : E, ((if G.usesEdge e ⟨i, a⟩ then G.delay e (G.profileLoad s' e) else 0) -
        (if G.usesEdge e ⟨i, s i⟩ then G.delay e (G.profileLoad s e) else 0))) -
      ((Option.elim a (0 : ℝ) fun _ => G.tolerance i) -
        (Option.elim (s i) (0 : ℝ) fun _ => G.tolerance i)) := by
    unfold potential
    rw [← htol]
    have hsum : (∑ e : E, ∑ m ∈ Finset.range (G.profileLoad s' e), G.delay e (m + 1)) -
        (∑ e : E, ∑ m ∈ Finset.range (G.profileLoad s e), G.delay e (m + 1)) =
        ∑ e : E, ((if G.usesEdge e ⟨i, a⟩ then G.delay e (G.profileLoad s' e) else 0) -
          (if G.usesEdge e ⟨i, s i⟩ then G.delay e (G.profileLoad s e) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => hedge e
    linarith
  rw [Finset.sum_sub_distrib] at hpot_diff
  rw [toCostGame_cost, toCostGame_cost,
    hutil_eq a s' (by rw [hs'_def, Function.update_self]), hutil_eq (s i) s rfl]
  linarith

/-- Finite elastic routing games have the finite improvement property. -/
theorem hasFIP [Fintype E] [∀ i, Finite (P i)] : G.toCostGame.HasFIP :=
  G.isExactPotential_potential.isGeneralizedOrdinalPotential.hasFIP

/-- **Exercise 19.18(a)** ([TardosWexler2007], p. 515): every finite elastic routing game admits a
pure Nash equilibrium (even when some players have empty path sets, since `none` is always
available). -/
theorem exists_isPureNash [Fintype E] [∀ i, Finite (P i)] :
    ∃ s, G.toCostGame.IsPureNash s :=
  G.isExactPotential_potential.isGeneralizedOrdinalPotential.exists_isPureNash

/-- At any pure Nash equilibrium, every player obtains nonnegative surplus (since opting out yields
`0`). -/
theorem utility_nonneg_of_isPureNash [Fintype E] {s : ∀ i, Option (P i)}
    (hs : G.toCostGame.IsPureNash s) (i : ι) :
    0 ≤ G.utility i s := by
  have hdev := (isPureNash_toCostGame_iff G.toUtilityGame).mp hs i none
  simpa only [toUtilityGame_utility, utility, Function.update_self] using hdev

end PartA

/-! ### Part (b): Valid utility game structure -/

section PartB

variable {ι : Type*} {P : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, DecidableEq (P i)] [DecidableEq E] [Fintype E] (G : ElasticRoutingGame ι P E)

/-- For a nondecreasing discrete-convex function `ℓ` on `ℕ_{≥ 1}`, the total latency `k ↦ k * ℓ(k)`
has nondecreasing first differences on all of `ℕ`. -/
private theorem mul_delay_second_diff_nonneg {ℓ : ℕ → ℝ}
    (hmono : MonotoneOn ℓ (Set.Ici 1))
    (hconv : ∀ k ≥ 1, ℓ (k + 1) - ℓ k ≤ ℓ (k + 2) - ℓ (k + 1)) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ℓ (k + 1) - (k : ℝ) * ℓ k ≤
      ((k + 2 : ℕ) : ℝ) * ℓ (k + 2) - ((k + 1 : ℕ) : ℝ) * ℓ (k + 1) := by
  have hm12 : ℓ (k + 1) ≤ ℓ (k + 2) :=
    hmono (by simp : (1 : ℕ) ≤ k + 1) (by simp : (1 : ℕ) ≤ k + 2) (by omega)
  cases k with
  | zero =>
    push_cast
    linarith
  | succ k' =>
    have hc := hconv (k' + 1) (by omega)
    have hnn : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hc ⊢
    nlinarith

/-- Monotonicity of first differences `g(a + 1) - g(a) ≤ g(b + 1) - g(b)` for `a ≤ b`. -/
private theorem first_diff_mono {g : ℕ → ℝ}
    (hstep : ∀ k : ℕ, g (k + 1) - g k ≤ g (k + 2) - g (k + 1)) :
    ∀ {a b : ℕ}, a ≤ b → g (a + 1) - g a ≤ g (b + 1) - g b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (P i)] [Fintype E] in
private theorem setLoad_insert [DecidableEq (Σ i, Option (P i))]
    {T : Finset (Σ i, Option (P i))} {x : Σ i, Option (P i)} (hx : x ∉ T) (e : E) :
    G.setLoad (insert x T) e = G.setLoad T e + if G.usesEdge e x then 1 else 0 := by
  unfold setLoad
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => hx (Finset.mem_filter.mp hm).1)]
  · rw [add_zero]

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (P i)] [Fintype E] in
private theorem setLoad_mono {A B : Finset (Σ i, Option (P i))} (hAB : A ⊆ B) (e : E) :
    G.setLoad A e ≤ G.setLoad B e :=
  Finset.card_le_card (Finset.filter_subset_filter _ hAB)

/-- **Exercise 19.18(b)** ([TardosWexler2007], p. 516): if every edge delay `delay e` is
nondecreasing and discrete-convex on `ℕ_{≥ 1}`, then the elastic routing surplus game is a Vetta
valid utility game. -/
theorem isValid_toUtilityGame
    (hmono : ∀ e, MonotoneOn (G.delay e) (Set.Ici 1))
    (hconv : ∀ e, ∀ k ≥ 1,
      G.delay e (k + 1) - G.delay e k ≤ G.delay e (k + 2) - G.delay e (k + 1)) :
    G.toUtilityGame.IsValid where
  isSubmodular := by
    -- `socialValue T = modularSum - ∑ e, g_e(setLoad T e)`; each `-g_e(setLoad T e)` is submodular.
    have hneg_edge : ∀ e : E, Submodular.IsSubmodular
        fun T : Finset (Σ i, Option (P i)) =>
          -((G.setLoad T e : ℝ) * G.delay e (G.setLoad T e)) := by
      intro e
      refine Submodular.isSubmodular_of_insert_add_le fun A B x hAB hx => ?_
      have hxA : x ∉ A := fun h => hx (hAB h)
      rw [G.setLoad_insert hx, G.setLoad_insert hxA]
      by_cases hu : G.usesEdge e x
      · simp only [hu, ↓reduceIte]
        have hdiff := first_diff_mono (g := fun k => (k : ℝ) * G.delay e k)
          (mul_delay_second_diff_nonneg (hmono e) (hconv e)) (G.setLoad_mono hAB e)
        linarith
      · simp only [hu, ↓reduceIte, add_zero, le_refl]
    have hsum_neg : Submodular.IsSubmodular
        fun T : Finset (Σ i, Option (P i)) =>
          ∑ e : E, -((G.setLoad T e : ℝ) * G.delay e (G.setLoad T e)) :=
      Submodular.isSubmodular_sum Finset.univ fun e _ => hneg_edge e
    convert (Submodular.isSubmodular_modularSum
      (fun x : Σ i, Option (P i) => Option.elim x.2 (0 : ℝ) fun _ => G.tolerance x.1)).add
      hsum_neg using 1
    ext T
    simp only [toUtilityGame_socialValue, socialValue, Submodular.modularSum,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  sum_utility_le s := by
    -- Holds with exact equality: summing player surpluses rearranges edge delays by edge load.
    refine le_of_eq ?_
    simp only [toUtilityGame_utility, profileValue_def, toUtilityGame_socialValue, socialValue,
      sum_profileSet, G.setLoad_profileSet]
    have hutil_split : ∀ i : ι, G.utility i s =
        (Option.elim (s i) (0 : ℝ) fun _ => G.tolerance i) -
          ∑ e : E, if G.usesEdge e ⟨i, s i⟩ then G.delay e (G.profileLoad s e) else 0 := by
      intro i
      cases hi : s i with
      | none => simp [utility, hi, usesEdge]
      | some p =>
        simp only [utility, hi, Option.elim_some, G.sum_ite_usesEdge]
    simp only [hutil_split, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, profileLoad]
  marginal_le_utility i s := by
    simp only [profileValue_def, toUtilityGame_socialValue, toUtilityGame_utility, socialValue,
      sum_profileSet, sum_profileWithout, G.setLoad_profileSet]
    have htol_sub :
        (∑ j : ι, Option.elim (s j) (0 : ℝ) fun _ => G.tolerance j) -
          (∑ j ∈ Finset.univ.erase i, Option.elim (s j) (0 : ℝ) fun _ => G.tolerance j) =
        Option.elim (s i) (0 : ℝ) fun _ => G.tolerance i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hload_rel : ∀ e : E,
        G.profileLoad s e = G.setLoad (profileWithout s i) e +
          if G.usesEdge e ⟨i, s i⟩ then 1 else 0 := by
      intro e
      rw [← G.setLoad_profileSet, ← insert_self_profileWithout s i]
      have hnot : (⟨i, s i⟩ : Σ j, Option (P j)) ∉ profileWithout s i := by simp
      exact G.setLoad_insert hnot e
    have hedge_ge : ∀ e : E,
        (if G.usesEdge e ⟨i, s i⟩ then G.delay e (G.profileLoad s e) else 0) ≤
          (G.profileLoad s e : ℝ) * G.delay e (G.profileLoad s e) -
            (G.setLoad (profileWithout s i) e : ℝ) *
              G.delay e (G.setLoad (profileWithout s i) e) := by
      intro e
      have hr := hload_rel e
      by_cases hu : G.usesEdge e ⟨i, s i⟩
      · simp only [hu, ↓reduceIte] at hr ⊢
        set m := G.setLoad (profileWithout s i) e
        rw [hr]
        cases m with
        | zero => simp
        | succ m' =>
          have hle := hmono e (by simp : (1 : ℕ) ≤ m' + 1) (by simp : (1 : ℕ) ≤ m' + 1 + 1)
            (by omega)
          have hnn : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          push_cast
          nlinarith
      · simp only [hu, ↓reduceIte, add_zero] at hr ⊢
        rw [hr, sub_self]
    have hsum_ge : (∑ e : E, if G.usesEdge e ⟨i, s i⟩ then G.delay e (G.profileLoad s e) else 0) ≤
        (∑ e : E, (G.profileLoad s e : ℝ) * G.delay e (G.profileLoad s e)) -
          ∑ e : E, (G.setLoad (profileWithout s i) e : ℝ) *
            G.delay e (G.setLoad (profileWithout s i) e) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun e _ => hedge_ge e
    have hutil : G.utility i s =
        (Option.elim (s i) (0 : ℝ) fun _ => G.tolerance i) -
          ∑ e : E, if G.usesEdge e ⟨i, s i⟩ then G.delay e (G.profileLoad s e) else 0 := by
      cases hi : s i with
      | none => simp [utility, hi, usesEdge]
      | some p =>
        simp only [utility, hi, Option.elim_some, G.sum_ite_usesEdge]
    linarith

end PartB

/-! ### Part (c): Non-monotonicity counterexample -/

section PartC

/-- Two-player, single-edge linear-delay elastic routing game (`delay () k = k`, `tolerance = 2`)
witnessing that elastic routing is not a monotone utility game ([TardosWexler2007],
Exercise 19.18(c), p. 516). -/
@[expose] def nonMonotoneWitness : ElasticRoutingGame (Fin 2) (fun _ => Unit) Unit where
  resources _ _ := {()}
  delay _ k := (k : ℝ)
  tolerance _ := 2

theorem nonMonotoneWitness_isValid : nonMonotoneWitness.toUtilityGame.IsValid :=
  nonMonotoneWitness.isValid_toUtilityGame
    (fun _ a _ b _ hab => Nat.cast_le.mpr hab)
    (fun _ k _ => by push_cast [nonMonotoneWitness]; linarith)

/-- **Exercise 19.18(c)** ([TardosWexler2007], p. 516): `nonMonotoneWitness` is not a monotone
utility game — routing a second player on the shared edge reduces social welfare from `1` to `0`
even though both players retain nonnegative utility (`2 - 2 = 0`). -/
theorem not_monotone_nonMonotoneWitness :
    ¬ Monotone nonMonotoneWitness.toUtilityGame.socialValue := by
  intro hmono
  let T₁ : Finset (Σ _ : Fin 2, Option Unit) := {⟨0, some ()⟩}
  let T₂ : Finset (Σ _ : Fin 2, Option Unit) := {⟨0, some ()⟩, ⟨1, some ()⟩}
  have hsub : T₁ ⊆ T₂ := by
    intro x hx
    simp only [T₁, T₂, mem_singleton, mem_insert] at hx ⊢
    exact Or.inl hx
  have hle := hmono hsub
  have h1 : nonMonotoneWitness.toUtilityGame.socialValue T₁ = 1 := by
    have hfilt1 : T₁.filter (fun x => nonMonotoneWitness.usesEdge () x) = T₁ :=
      Finset.filter_true_of_mem fun x hx => by
        rw [Finset.mem_singleton.mp hx]; simp [nonMonotoneWitness, usesEdge]
    simp only [toUtilityGame_socialValue, socialValue, Fintype.sum_unique, setLoad, hfilt1]
    simp only [T₁, Finset.sum_singleton, Finset.card_singleton, Option.elim_some,
      nonMonotoneWitness, Nat.cast_one]
    norm_num
  have h2 : nonMonotoneWitness.toUtilityGame.socialValue T₂ = 0 := by
    have hne : (⟨0, some ()⟩ : Σ _ : Fin 2, Option Unit) ≠ ⟨1, some ()⟩ := by decide
    have hfilt : T₂.filter (fun x => nonMonotoneWitness.usesEdge () x) = T₂ :=
      Finset.filter_true_of_mem fun x hx => by
        simp only [T₂, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [nonMonotoneWitness, usesEdge]
    simp only [toUtilityGame_socialValue, socialValue, Fintype.sum_unique, setLoad, hfilt]
    rw [Finset.sum_pair hne, Finset.card_pair hne]
    simp only [Option.elim_some, nonMonotoneWitness, Nat.cast_ofNat]
    norm_num
  linarith

/-- **Exercise 19.18(c) (existential form)** ([TardosWexler2007], p. 516): there exists a finite
elastic routing game with nondecreasing discrete-convex delays that is a valid utility game yet
fails monotonicity. -/
theorem exists_isValid_not_monotone :
    ∃ G : ElasticRoutingGame (Fin 2) (fun _ => Unit) Unit,
      (∀ e, MonotoneOn (G.delay e) (Set.Ici 1)) ∧
      (∀ e, ∀ k ≥ 1, G.delay e (k + 1) - G.delay e k ≤ G.delay e (k + 2) - G.delay e (k + 1)) ∧
      G.toUtilityGame.IsValid ∧
      ¬ Monotone G.toUtilityGame.socialValue :=
  ⟨nonMonotoneWitness,
    fun _ a _ b _ hab => Nat.cast_le.mpr hab,
    fun _ k _ => by push_cast [nonMonotoneWitness]; linarith,
    nonMonotoneWitness_isValid,
    not_monotone_nonMonotoneWitness⟩

end PartC

end ElasticRoutingGame

end Cslib.GameTheory.UtilityGame
