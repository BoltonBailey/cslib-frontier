/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.UtilityGame.Basic
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.LinarithCast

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
   every routed player retains nonnegative utility and every choice set has nonnegative social
   welfare (`utility_nonneg_nonMonotoneWitness_allRouted`,
   `socialValue_nonneg_nonMonotoneWitness`, `profileValue_lt_profileWithout_nonMonotoneWitness`,
   `not_monotone_nonMonotoneWitness`, `exists_isValid_not_monotone`).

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
* `ElasticRoutingGame.exists_isValid_not_monotone`,
  `ElasticRoutingGame.utility_nonneg_nonMonotoneWitness_allRouted`,
  `ElasticRoutingGame.socialValue_nonneg_nonMonotoneWitness`,
  `ElasticRoutingGame.profileValue_lt_profileWithout_nonMonotoneWitness`
  ([TardosWexler2007], Exercise 19.18(c), p. 516).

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

instance instDecidableUsesEdge [DecidableEq E] (e : E) :
    DecidablePred (G.usesEdge e)
  | ⟨_, none⟩ => isFalse id
  | ⟨i, some p⟩ => inferInstanceAs (Decidable (e ∈ G.resources i p))

@[simp]
theorem usesEdge_none (e : E) (i : ι) : G.usesEdge e ⟨i, none⟩ ↔ False := by
  rfl

@[simp]
theorem usesEdge_some (e : E) (i : ι) (p : P i) :
    G.usesEdge e ⟨i, some p⟩ ↔ e ∈ G.resources i p := by
  rfl

/-- Summing an edge-indexed function filtered by `G.usesEdge e ⟨i, some p⟩` reduces to summing
over `G.resources i p`. -/
theorem sum_ite_usesEdge [DecidableEq E] [Fintype E] {M : Type*} [AddCommMonoid M]
    (i : ι) (p : P i) (f : E → M) :
    (∑ e : E, if G.usesEdge e ⟨i, some p⟩ then f e else 0) = ∑ e ∈ G.resources i p, f e := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, usesEdge_some]

/-- Number of routed choices in `T : Finset (Σ i, Option (P i))` using edge `e`. -/
def setLoad [DecidableEq E] (T : Finset (Σ i, Option (P i))) (e : E) : ℕ :=
  (T.filter fun x => G.usesEdge e x).card

theorem setLoad_def [DecidableEq E] (T : Finset (Σ i, Option (P i))) (e : E) :
    G.setLoad T e = (T.filter fun x => G.usesEdge e x).card := by
  rfl

@[simp]
theorem setLoad_empty [DecidableEq E] (e : E) : G.setLoad ∅ e = 0 := by
  simp only [setLoad, Finset.filter_empty, Finset.card_empty]

@[simp]
theorem setLoad_singleton [DecidableEq E] (x : Σ i, Option (P i)) (e : E) :
    G.setLoad {x} e = if G.usesEdge e x then 1 else 0 := by
  simp only [setLoad, Finset.card_filter, Finset.sum_singleton]

/-- Inserting a new player-tagged choice `x ∉ T` increments `setLoad T e` by `1` iff `x` uses
edge `e`. -/
theorem setLoad_insert [DecidableEq E] [DecidableEq (Σ i, Option (P i))]
    {T : Finset (Σ i, Option (P i))} {x : Σ i, Option (P i)} (hx : x ∉ T) (e : E) :
    G.setLoad (insert x T) e = G.setLoad T e + if G.usesEdge e x then 1 else 0 := by
  unfold setLoad
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => hx (Finset.mem_filter.mp hm).1)]
  · rw [add_zero]

/-- Edge load is monotone with respect to subset inclusion on player-tagged choices. -/
theorem setLoad_mono [DecidableEq E] {A B : Finset (Σ i, Option (P i))} (hAB : A ⊆ B) (e : E) :
    G.setLoad A e ≤ G.setLoad B e :=
  Finset.card_le_card (Finset.filter_subset_filter _ hAB)

/-- Number of players routing on edge `e` at strategy profile `s`. -/
def profileLoad [Fintype ι] [DecidableEq E] (s : ∀ i, Option (P i)) (e : E) : ℕ :=
  (Finset.univ.filter fun i => G.usesEdge e ⟨i, s i⟩).card

theorem profileLoad_def [Fintype ι] [DecidableEq E] (s : ∀ i, Option (P i)) (e : E) :
    G.profileLoad s e = (Finset.univ.filter fun i => G.usesEdge e ⟨i, s i⟩).card := by
  rfl

@[simp]
theorem setLoad_profileSet [Fintype ι] [DecidableEq E] (s : ∀ i, Option (P i)) (e : E) :
    G.setLoad (profileSet s) e = G.profileLoad s e := by
  unfold setLoad profileLoad
  rw [Finset.card_filter, Finset.card_filter, sum_profileSet]

/-- Updating player `i`'s choice to `a` preserves `profileLoad` up to the indicator difference
between `a` and `s i` using edge `e`. -/
theorem profileLoad_update [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (s : ∀ j, Option (P j)) (i : ι) (a : Option (P i)) (e : E) :
    G.profileLoad (Function.update s i a) e + (if G.usesEdge e ⟨i, s i⟩ then 1 else 0) =
      G.profileLoad s e + (if G.usesEdge e ⟨i, a⟩ then 1 else 0) := by
  simp only [profileLoad, Finset.card_filter]
  exact Finset.sum_apply_update_add_of_mem (Finset.mem_univ i)
    (fun j b => if G.usesEdge e ⟨j, b⟩ then 1 else 0) s a

/-- Set-level social welfare `V(T)`: sum of tolerances of routed choices in `T`, minus total edge
latency `∑ e, setLoad T e * delay e (setLoad T e)`. -/
def socialValue [DecidableEq E] [Fintype E] (T : Finset (Σ i, Option (P i))) : ℝ :=
  (∑ x ∈ T, Option.elim x.2 (0 : ℝ) fun _ => G.tolerance x.1) -
    ∑ e : E, (G.setLoad T e : ℝ) * G.delay e (G.setLoad T e)

theorem socialValue_def [DecidableEq E] [Fintype E] (T : Finset (Σ i, Option (P i))) :
    G.socialValue T =
      (∑ x ∈ T, Option.elim x.2 (0 : ℝ) fun _ => G.tolerance x.1) -
        ∑ e : E, (G.setLoad T e : ℝ) * G.delay e (G.setLoad T e) := by
  rfl

@[simp]
theorem socialValue_empty [DecidableEq E] [Fintype E] : G.socialValue ∅ = 0 := by
  simp only [socialValue, Finset.sum_empty, setLoad_empty, Nat.cast_zero, zero_mul,
    Finset.sum_const_zero, sub_self]

/-- Utility `α_i(s)` of player `i` at profile `s`: `0` if opting out (`none`), and
`tolerance i - ∑ e ∈ resources i p, delay e (profileLoad s e)` if routing on `some p`. -/
def utility [Fintype ι] [DecidableEq E] (i : ι) (s : ∀ j, Option (P j)) : ℝ :=
  match s i with
  | none => 0
  | some p => G.tolerance i - ∑ e ∈ G.resources i p, G.delay e (G.profileLoad s e)

theorem utility_def [Fintype ι] [DecidableEq E] (i : ι) (s : ∀ j, Option (P j)) :
    G.utility i s =
      Option.elim (s i) (0 : ℝ) fun p =>
        G.tolerance i - ∑ e ∈ G.resources i p, G.delay e (G.profileLoad s e) := by
  cases h : s i with
  | none => simp only [utility, h, Option.elim_none]
  | some p => simp only [utility, h, Option.elim_some]

@[simp]
theorem utility_of_eq_none [Fintype ι] [DecidableEq E] {i : ι} {s : ∀ j, Option (P j)}
    (h : s i = none) :
    G.utility i s = 0 := by
  simp only [utility, h]

theorem utility_of_eq_some [Fintype ι] [DecidableEq E] {i : ι} {s : ∀ j, Option (P j)} {p : P i}
    (h : s i = some p) :
    G.utility i s = G.tolerance i - ∑ e ∈ G.resources i p, G.delay e (G.profileLoad s e) := by
  simp only [utility, h]

private theorem utility_eq_sub_sum_ite [Fintype ι] [DecidableEq E] [Fintype E]
    (i : ι) (s : ∀ j, Option (P j)) :
    G.utility i s =
      (Option.elim (s i) (0 : ℝ) fun _ => G.tolerance i) -
        ∑ e : E, if G.usesEdge e ⟨i, s i⟩ then G.delay e (G.profileLoad s e) else 0 := by
  cases hi : s i with
  | none =>
    simp only [G.utility_of_eq_none hi, Option.elim_none, usesEdge_none, ↓reduceIte,
      Finset.sum_const_zero, sub_self]
  | some p =>
    simp only [G.utility_of_eq_some hi, Option.elim_some, G.sum_ite_usesEdge]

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
  rfl

@[simp]
theorem toUtilityGame_profileValue [Fintype ι] [DecidableEq E] [Fintype E]
    (s : ∀ i, Option (P i)) :
    G.toUtilityGame.profileValue s = G.socialValue (profileSet s) := by
  rw [profileValue_def, toUtilityGame_socialValue]

@[simp]
theorem toUtilityGame_utility [Fintype ι] [DecidableEq E] [Fintype E]
    (i : ι) (s : ∀ j, Option (P j)) :
    G.toUtilityGame.utility i s = G.utility i s := by
  rfl

theorem toCostGame_eq [Fintype ι] [DecidableEq E] [Fintype E] :
    G.toCostGame = G.toUtilityGame.toCostGame := by
  rfl

@[simp]
theorem toCostGame_cost [Fintype ι] [DecidableEq E] [Fintype E]
    (i : ι) (s : ∀ j, Option (P j)) :
    G.toCostGame.cost i s = -G.utility i s := by
  rw [toCostGame_eq, UtilityGame.toCostGame_cost, toUtilityGame_utility]

/-- Shifted Rosenthal potential for `G.toCostGame`:
`Φ(s) = ∑ e, ∑_{m=1}^{k_e(s)} delay e m - ∑_{i routed} tolerance i`. -/
def potential [Fintype ι] [DecidableEq E] [Fintype E] (s : ∀ i, Option (P i)) : ℝ :=
  (∑ e : E, ∑ m ∈ Finset.range (G.profileLoad s e), G.delay e (m + 1)) -
    ∑ i : ι, Option.elim (s i) (0 : ℝ) fun _ => G.tolerance i

theorem potential_def [Fintype ι] [DecidableEq E] [Fintype E] (s : ∀ i, Option (P i)) :
    G.potential s =
      (∑ e : E, ∑ m ∈ Finset.range (G.profileLoad s e), G.delay e (m + 1)) -
        ∑ i : ι, Option.elim (s i) (0 : ℝ) fun _ => G.tolerance i := by
  rfl

end Model

/-! ### Part (a): Exact potential, FIP, and pure Nash equilibrium existence -/

section PartA

variable {ι : Type*} {P : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]
  (G : ElasticRoutingGame ι P E)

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
    rw [hs'_def, Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ i)
      (fun j b => Option.elim b (0 : ℝ) fun _ => G.tolerance j), add_sub_cancel_left]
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
  have hsi' : s' i = a := by rw [hs'_def, Function.update_self]
  rw [Finset.sum_sub_distrib] at hpot_diff
  rw [toCostGame_cost, toCostGame_cost, G.utility_eq_sub_sum_ite i s',
    G.utility_eq_sub_sum_ite i s, hsi']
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
    cast_linarith
  | succ k' =>
    have hc := hconv (k' + 1) (by omega)
    cast_nlinarith

/-- Monotonicity of first differences `g(a + 1) - g(a) ≤ g(b + 1) - g(b)` for `a ≤ b`. -/
private theorem first_diff_mono {g : ℕ → ℝ}
    (hstep : ∀ k : ℕ, g (k + 1) - g k ≤ g (k + 2) - g (k + 1)) :
    ∀ {a b : ℕ}, a ≤ b → g (a + 1) - g a ≤ g (b + 1) - g b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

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
      sum_profileSet, G.setLoad_profileSet, G.utility_eq_sub_sum_ite, Finset.sum_sub_distrib]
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
          cast_nlinarith
      · simp only [hu, ↓reduceIte, add_zero] at hr ⊢
        rw [hr, sub_self]
    have hsum_ge : (∑ e : E, if G.usesEdge e ⟨i, s i⟩ then G.delay e (G.profileLoad s e) else 0) ≤
        (∑ e : E, (G.profileLoad s e : ℝ) * G.delay e (G.profileLoad s e)) -
          ∑ e : E, (G.setLoad (profileWithout s i) e : ℝ) *
            G.delay e (G.setLoad (profileWithout s i) e) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun e _ => hedge_ge e
    have hutil := G.utility_eq_sub_sum_ite i s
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

/-- Every player retains nonnegative utility (`2 - 2 = 0`) in `nonMonotoneWitness` when both
players route on the shared edge. -/
theorem utility_nonneg_nonMonotoneWitness_allRouted (j : Fin 2) :
    0 ≤ nonMonotoneWitness.utility j ![some (), some ()] := by
  have hload : nonMonotoneWitness.profileLoad ![some (), some ()] () = 2 := by
    rw [profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
    rfl
  have hj : (![some (), some ()] : Fin 2 → Option Unit) j = some () := by
    fin_cases j <;> rfl
  rw [nonMonotoneWitness.utility_of_eq_some hj,
    show nonMonotoneWitness.resources j () = {()} from rfl, Finset.sum_singleton, hload]
  norm_num [nonMonotoneWitness]

/-- Every subset of player-tagged choices has nonnegative social welfare in `nonMonotoneWitness`
(`V(T) = k * (2 - k) ≥ 0` since at most two choices route on the edge). -/
theorem socialValue_nonneg_nonMonotoneWitness (T : Finset (Σ _ : Fin 2, Option Unit)) :
    0 ≤ nonMonotoneWitness.socialValue T := by
  have hsum :
      (∑ x ∈ T, Option.elim x.2 (0 : ℝ) fun _ => nonMonotoneWitness.tolerance x.1) =
        (nonMonotoneWitness.setLoad T () : ℝ) * 2 := by
    rw [setLoad_def, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with ⟨i, a⟩
    cases a with
    | none => simp only [Option.elim_none, usesEdge_none, ↓reduceIte, Nat.cast_zero, zero_mul]
    | some u =>
      cases u
      simp only [Option.elim_some, usesEdge_some, nonMonotoneWitness, Finset.mem_singleton,
        ↓reduceIte, Nat.cast_one, one_mul]
  have hle : nonMonotoneWitness.setLoad T () ≤ 2 := by
    have hsub : T.filter (fun x => nonMonotoneWitness.usesEdge () x) ⊆
        ({⟨0, some ()⟩, ⟨1, some ()⟩} : Finset (Σ _ : Fin 2, Option Unit)) := by
      intro x hx
      rcases x with ⟨i, a⟩
      have hu := (Finset.mem_filter.mp hx).2
      cases a with
      | none => exact False.elim hu
      | some u =>
        cases u
        fin_cases i <;> decide
    exact (Finset.card_le_card hsub).trans (by decide)
  have hleR : (nonMonotoneWitness.setLoad T () : ℝ) ≤ 2 := by exact_mod_cast hle
  rw [socialValue_def, hsum, Fintype.sum_unique]
  change 0 ≤ (nonMonotoneWitness.setLoad T () : ℝ) * 2 -
    (nonMonotoneWitness.setLoad T () : ℝ) * (nonMonotoneWitness.setLoad T () : ℝ)
  nlinarith [Nat.cast_nonneg (α := ℝ) (nonMonotoneWitness.setLoad T ())]

/-- Routing the second player in `nonMonotoneWitness` strictly lowers total social welfare from `1`
to `0` (`profileValue ![some (), some ()] < socialValue (profileWithout ![some (), some ()] 1)`). -/
theorem profileValue_lt_profileWithout_nonMonotoneWitness :
    nonMonotoneWitness.toUtilityGame.profileValue ![some (), some ()] <
      nonMonotoneWitness.socialValue (profileWithout ![some (), some ()] 1) := by
  have hload2 : nonMonotoneWitness.profileLoad ![some (), some ()] () = 2 := by
    rw [profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
    rfl
  have hprof : nonMonotoneWitness.toUtilityGame.profileValue ![some (), some ()] = 0 := by
    rw [toUtilityGame_profileValue, socialValue_def, sum_profileSet, Fin.sum_univ_two,
      Fintype.sum_unique, setLoad_profileSet]
    change (2 : ℝ) + 2 - (nonMonotoneWitness.profileLoad ![some (), some ()] () : ℝ) *
      (nonMonotoneWitness.profileLoad ![some (), some ()] () : ℝ) = 0
    rw [hload2]
    norm_num
  have hwo : profileWithout (![some (), some ()] : Fin 2 → Option Unit) 1 = {⟨0, some ()⟩} := by
    ext ⟨j, a⟩
    fin_cases j <;> cases a <;> simp [mem_profileWithout]
  have h1 : nonMonotoneWitness.socialValue (profileWithout ![some (), some ()] 1) = 1 := by
    rw [hwo, socialValue_def, Finset.sum_singleton, Fintype.sum_unique, setLoad_singleton]
    simp only [Option.elim_some, usesEdge_some, nonMonotoneWitness, Finset.mem_singleton,
      ↓reduceIte, Nat.cast_one]
    norm_num
  linarith

/-- **Exercise 19.18(c)** ([TardosWexler2007], p. 516): `nonMonotoneWitness` is not a monotone
utility game: routing a second player on the shared edge reduces social welfare from `1` to `0`
even though both players retain nonnegative utility (`2 - 2 = 0`). -/
theorem not_monotone_nonMonotoneWitness :
    ¬ Monotone nonMonotoneWitness.toUtilityGame.socialValue := by
  intro hmono
  have hlt := profileValue_lt_profileWithout_nonMonotoneWitness
  rw [toUtilityGame_profileValue] at hlt
  exact not_le_of_gt hlt (hmono (profileWithout_subset_profileSet ![some (), some ()] 1))

/-- **Exercise 19.18(c) (existential form)** ([TardosWexler2007], p. 516): there exists a finite
elastic routing game with nonnegative, nondecreasing, discrete-convex delays and strictly positive
tolerances that is a valid utility game with nonnegative social welfare on all choice sets, yet
exhibits a strictly welfare-reducing routing addition at which every player retains nonnegative
utility (and hence fails monotonicity). -/
theorem exists_isValid_not_monotone :
    ∃ G : ElasticRoutingGame (Fin 2) (fun _ => Unit) Unit,
      (∀ e k, 0 ≤ G.delay e k) ∧
      (∀ i, 0 < G.tolerance i) ∧
      (∀ e, MonotoneOn (G.delay e) (Set.Ici 1)) ∧
      (∀ e, ∀ k ≥ 1, G.delay e (k + 1) - G.delay e k ≤ G.delay e (k + 2) - G.delay e (k + 1)) ∧
      G.toUtilityGame.IsValid ∧
      (∀ T, 0 ≤ G.socialValue T) ∧
      (∃ s i, (∀ j, 0 ≤ G.utility j s) ∧
        G.toUtilityGame.profileValue s < G.socialValue (profileWithout s i)) ∧
      ¬ Monotone G.toUtilityGame.socialValue :=
  ⟨nonMonotoneWitness,
    fun _ k => Nat.cast_nonneg k,
    fun _ => by norm_num [nonMonotoneWitness],
    fun _ a _ b _ hab => Nat.cast_le.mpr hab,
    fun _ k _ => by push_cast [nonMonotoneWitness]; linarith,
    nonMonotoneWitness_isValid,
    socialValue_nonneg_nonMonotoneWitness,
    ⟨![some (), some ()], 1, utility_nonneg_nonMonotoneWitness_allRouted,
      profileValue_lt_profileWithout_nonMonotoneWitness⟩,
    not_monotone_nonMonotoneWitness⟩

end PartC

end ElasticRoutingGame

end Cslib.GameTheory.UtilityGame
