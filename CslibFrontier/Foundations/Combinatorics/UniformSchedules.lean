/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.BalancedSchedules
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite uniform averages and existence of balanced label schedules

This module develops the finite-average step and schedule-existence proof of Lemma 4.5,
printed pp. 30–31 of `[OpenAI2026ETH]`:

1. **Schedule marginals and expected potentials:**
   - A sampled schedule is a single function: repeated access to one variable reads the same
     coordinate (`expect_schedule_apply`, `expect_schedule_apply_apply`,
     `expect_schedule_collision`).
   - Exact finite-uniform occupancy variance `expect_potential` and expected total group potential
     `expect_group_potential` ($\mathbb{E}\Xi = Q n (1 - 1 / r) \le Q n$,
     `expect_group_potential_le`).
   - Product formula `expect_incidence_collision` for incidence-label collisions and the upper
     bound `expect_incidence_potential_le` ($\mathbb{E}\Phi \le M (b + w)$) when each variable
     belongs to at most `b` incidences and each factor contains at most `w` incidences.

2. **Finite-average selection and conditional expectation step:**
   - `exists_le_expect` and `exists_coord_expect_le` (fixing one schedule coordinate at a time
     without increasing the conditional expectation over the remaining coordinates).
   - `normalizeEmptyFactors`: setting $d_f(t) = g_0$ on factors with no incidences in `A` leaves
     all incidence labels `(a (varOf e), d (factorOf e))` unchanged
     (`incidenceLabel_normalizeEmptyFactors`).
   - `exists_balanced_schedules` and `exists_balanced_schedules_of_scopes`: full existence
     statement of Lemma 4.5 from the size hypotheses (4.13).

Finite averages are mathematical sums, not runtime certificates.

## References

* [OpenAI2026ETH]
-/

public section

namespace Cslib.BalancedSchedules

open Finset
open scoped BigOperators

variable {A L : Type*} [Fintype A] [DecidableEq A] [Fintype L] [Nonempty L]

/-- A uniform average over a product is the iterated finite average. -/
private theorem expect_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℚ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x, y) := by
  simpa only [univ_product_univ] using expect_product univ univ f

/-- Accessing one coordinate of a uniformly enumerated function gives a uniform label. -/
theorem expect_schedule_apply (i : A) (f : L → ℚ) :
    (𝔼 a : A → L, f (a i)) = 𝔼 x, f x := by
  simpa only [Fintype.expect_const] using
    (Fintype.expect_equiv (Equiv.funSplitAt i L) (fun a => f (a i)) (fun p => f p.1)
      fun _ => rfl).trans (expect_prod _)

/-- Distinct coordinates of a uniformly enumerated function give two independent uniform
labels. The distinctness hypothesis is essential: a repeated coordinate is not resampled. -/
theorem expect_schedule_apply_apply (i j : A) (hji : j ≠ i) (f : L → L → ℚ) :
    (𝔼 a : A → L, f (a i) (a j)) = 𝔼 x, 𝔼 y, f x y := by
  rw [Fintype.expect_equiv (Equiv.funSplitAt i L) (fun a => f (a i) (a j))
      (fun p => f p.1 (p.2 ⟨j, hji⟩)) fun _ => rfl,
    expect_prod]
  exact Finset.expect_congr rfl fun x _ =>
    expect_schedule_apply (A := {k : A // k ≠ i}) (L := L) ⟨j, hji⟩ (f x)

/-- Exact collision average, retaining the diagonal case separately. -/
theorem expect_schedule_collision [DecidableEq L] (i j : A) :
    (𝔼 a : A → L, if a i = a j then (1 : ℚ) else 0) =
      if i = j then 1 else 1 / (Fintype.card L : ℚ) := by
  split_ifs with hij
  · simp [hij]
  · rw [expect_schedule_apply_apply i j (Ne.symm hij) (fun x y : L => if x = y then (1 : ℚ) else 0)]
    simp [NNRat.smul_def]

/-- Exact finite-uniform occupancy variance. No independence is asserted for a repeated
source coordinate; its diagonal collision contributes one. -/
theorem expect_potential [DecidableEq L] :
    (𝔼 a : A → L, potential a) =
      (Fintype.card A : ℚ) * (1 - 1 / (Fintype.card L : ℚ)) := by
  have hite (i j : A) : (if i = j then (1 : ℚ) else 1 / (Fintype.card L : ℚ)) =
      1 / (Fintype.card L : ℚ) + if i = j then 1 - 1 / (Fintype.card L : ℚ) else 0 := by
    split_ifs <;> ring
  simp_rw [potential_eq_collisions_sub, Finset.expect_sub_distrib, Fintype.expect_const,
    Finset.expect_sum_comm, expect_schedule_collision, hite]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- The expected total group potential for a schedule family. Every variable has one whole
schedule, reused at all points; swapping the two function indices just enumerates that same data. -/
theorem expect_group_potential {T V G : Type*} [Fintype T] [DecidableEq T]
    [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Nonempty G] :
    (𝔼 a : V → T → G, ∑ t, potential (fun v => a v t)) =
      (Fintype.card T : ℚ) * Fintype.card V * (1 - 1 / (Fintype.card G : ℚ)) := by
  rw [Fintype.expect_equiv (Equiv.piComm fun _ _ => G) (fun a => ∑ t, potential fun v => a v t)
      (fun a => ∑ t, potential (a t)) fun _ => rfl, Finset.expect_sum_comm]
  simp only [expect_schedule_apply _ potential, expect_potential, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Exact average collision probability for two incidence labels. Only variable labels and
factor labels are independently enumerated; incidences sharing either endpoint stay correlated. -/
theorem expect_incidence_collision {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] [DecidableEq L] (v v' : V) (f f' : F) :
    (𝔼 a : V → L, 𝔼 d : F → L,
      if (a v, d f) = (a v', d f') then (1 : ℚ) else 0) =
      (if v = v' then 1 else 1 / (Fintype.card L : ℚ)) *
        (if f = f' then 1 else 1 / (Fintype.card L : ℚ)) := by
  have hmul (a : V → L) (d : F → L) :
      (if (a v, d f) = (a v', d f') then (1 : ℚ) else 0) =
        (if a v = a v' then 1 else 0) * (if d f = d f' then 1 else 0) := by
    split_ifs <;> simp_all
  simp_rw [hmul, ← Finset.mul_expect, ← Finset.expect_mul, expect_schedule_collision]

/-- Upper bound `𝔼 Ξ ≤ |T| * |V|` on the expected total group potential (Lemma 4.5, p. 31). -/
theorem expect_group_potential_le {T V G : Type*} [Fintype T] [DecidableEq T]
    [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Nonempty G] :
    (𝔼 a : V → T → G, ∑ t, potential (fun v => a v t)) ≤
      (Fintype.card T : ℚ) * Fintype.card V := by
  rw [expect_group_potential]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))

/-- The incidence label map `u_e = (a (varOf e), d (factorOf e))` assigning each incidence `e : A`
the pair of schedules of its variable `varOf e` and its factor `factorOf e` (Section 4.4, p. 30). -/
@[expose] def incidenceLabel {A V F L : Type*} (varOf : A → V) (factorOf : A → F)
    (a : V → L) (d : F → L) (e : A) : L × L :=
  (a (varOf e), d (factorOf e))

/-- Expected collision probability of `incidenceLabel varOf factorOf a d` at two incidences
`e, e' : A`. -/
theorem expect_incidenceLabel_collision {A V F L : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] [Nonempty L]
    (varOf : A → V) (factorOf : A → F) (e e' : A) :
    (𝔼 a : V → L, 𝔼 d : F → L,
      if incidenceLabel varOf factorOf a d e = incidenceLabel varOf factorOf a d e' then
        (1 : ℚ) else 0) =
      (if varOf e = varOf e' then 1 else 1 / (Fintype.card L : ℚ)) *
        (if factorOf e = factorOf e' then 1 else 1 / (Fintype.card L : ℚ)) :=
  expect_incidence_collision (varOf e) (varOf e') (factorOf e) (factorOf e')

omit [DecidableEq A] in
/-- **Lemma 4.5 expected incidence potential bound (p. 31)**: when each variable occurs in at
most `b` incidences and each factor contains at most `w` incidences,
`𝔼 a, 𝔼 d, potential (incidenceLabel varOf factorOf a d) ≤ |A| * (b + w)`. -/
theorem expect_incidence_potential_le {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [DecidableEq F] [DecidableEq L]
    (varOf : A → V) (factorOf : A → F) {b w : ℕ}
    (hb : ∀ e : A, #{e' : A | varOf e' = varOf e} ≤ b)
    (hw : ∀ e : A, #{e' : A | factorOf e' = factorOf e} ≤ w) :
    (𝔼 a : V → L, 𝔼 d : F → L, potential (incidenceLabel varOf factorOf a d)) ≤
      (Fintype.card A : ℚ) * (b + w) := by
  have hp : 1 / (Fintype.card L : ℚ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos) (by positivity)
  have hconst : (Fintype.card A : ℚ) ^ 2 / Fintype.card (L × L) =
      ∑ _ : A, ∑ _ : A, 1 / (Fintype.card L : ℚ) * (1 / Fintype.card L) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
    ring
  simp_rw [potential_eq_collisions_sub, Finset.expect_sub_distrib, Fintype.expect_const,
    Finset.expect_sum_comm, expect_incidenceLabel_collision, hconst, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_sum (g := fun _ => (b : ℚ) + w) fun e _ =>
    (Finset.sum_le_sum fun e' _ => ?_).trans (show (∑ e' : A,
      ((if varOf e' = varOf e then (1 : ℚ) else 0) +
        if factorOf e' = factorOf e then 1 else 0)) ≤ (b : ℚ) + w by
      simp only [Finset.sum_add_distrib, Finset.sum_boole]
      exact add_le_add (by exact_mod_cast hb e) (by exact_mod_cast hw e))).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  simp only [@eq_comm V (varOf e), @eq_comm F (factorOf e)]
  split_ifs <;> nlinarith [show (0 : ℚ) ≤ 1 / (Fintype.card L : ℚ) by positivity]

/-- Any rational function on a nonempty finite type attains a value at most its uniform average. -/
theorem exists_le_expect {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℚ) :
    ∃ ω : Ω, f ω ≤ 𝔼 ω', f ω' := by
  simpa using exists_le_of_expect_le univ_nonempty (f := f) le_rfl

/-- Fixing one coordinate `i : A` of a schedule `a : A → L` can be done without increasing the
conditional expectation over the remaining coordinates `{j : A // j ≠ i} → L` (Lemma 4.5, p. 31). -/
theorem exists_coord_expect_le (i : A) (f : (A → L) → ℚ) :
    ∃ x : L,
      (𝔼 a' : ({j : A // j ≠ i} → L), f ((Equiv.funSplitAt i L).symm (x, a'))) ≤
        𝔼 a : A → L, f a := by
  rw [Fintype.expect_equiv (Equiv.funSplitAt i L) f (fun p => f ((Equiv.funSplitAt i L).symm p))
      fun a => congrArg f ((Equiv.funSplitAt i L).symm_apply_apply a).symm,
    expect_prod]
  exact exists_le_expect _

omit [DecidableEq A] in
/-- Replace `d f` by the constant schedule `fun _ => g₀` on every factor `f : F` that has no
incidences in `A` (Lemma 4.5, p. 30: "with `d_f(t) = 1` for factors of empty scope"). -/
def normalizeEmptyFactors {F T G : Type*} [DecidableEq F]
    (factorOf : A → F) (g₀ : G) (d : F → T → G) (f : F) : T → G :=
  if ∃ e : A, factorOf e = f then d f else fun _ => g₀

omit [DecidableEq A] in
theorem normalizeEmptyFactors_of_not_exists {F T G : Type*} [DecidableEq F]
    (factorOf : A → F) (g₀ : G) (d : F → T → G) {f : F} (hf : ¬ ∃ e : A, factorOf e = f) :
    normalizeEmptyFactors factorOf g₀ d f = fun _ => g₀ := by
  simp only [normalizeEmptyFactors, hf, ↓reduceIte]

omit [DecidableEq A] in
@[simp]
theorem normalizeEmptyFactors_factorOf {F T G : Type*} [DecidableEq F]
    (factorOf : A → F) (g₀ : G) (d : F → T → G) (e : A) :
    normalizeEmptyFactors factorOf g₀ d (factorOf e) = d (factorOf e) :=
  ite_eq_left_iff.mpr fun h => (h ⟨e, rfl⟩).elim

omit [DecidableEq A] in
@[simp]
theorem incidenceLabel_normalizeEmptyFactors {V F T G : Type*} [DecidableEq F]
    (varOf : A → V) (factorOf : A → F) (g₀ : G) (a : V → T → G) (d : F → T → G) :
    incidenceLabel varOf factorOf a (normalizeEmptyFactors factorOf g₀ d) =
      incidenceLabel varOf factorOf a d := by
  ext e : 1
  simp [incidenceLabel]

omit [DecidableEq A] in
/-- **Lemma 4.5 (balanced variable and factor schedules, pp. 30–31)**:
Suppose each variable in `V` occurs in at most `b` incidences of `A`, each factor in `F`
contains at most `w` incidences of `A`, and the size hypotheses (4.13) hold:
`2 * (b + w) * Fintype.card ((T → G) × (T → G)) ^ 2 ≤ Fintype.card A` and
`2 * Fintype.card T * Fintype.card G ^ 2 ≤ Fintype.card V`.
Then for any default group `g₀ : G`, there exist schedules `a : V → T → G` and `d : F → T → G`
such that:
1. `d f = fun _ => g₀` for every factor `f : F` with no incidences in `A`;
2. Every label pair `u : (T → G) × (T → G)` has incidence occupancy satisfying
   `occupancy (incidenceLabel varOf factorOf a d) u * Fintype.card ((T → G) × (T → G)) ≤
     2 * Fintype.card A`;
3. Every step `t : T` and group `g : G` has variable group size satisfying
   `occupancy (fun v => a v t) g * Fintype.card G ≤ 2 * Fintype.card V`. -/
theorem exists_balanced_schedules {T V F G : Type*}
    [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Finite F] [DecidableEq F]
    [Fintype G] [DecidableEq G] [Nonempty G]
    (varOf : A → V) (factorOf : A → F) {b w : ℕ}
    (hb : ∀ e : A, #{e' : A | varOf e' = varOf e} ≤ b)
    (hw : ∀ e : A, #{e' : A | factorOf e' = factorOf e} ≤ w)
    (hincidenceSize :
      2 * (b + w) * Fintype.card ((T → G) × (T → G)) ^ 2 ≤ Fintype.card A)
    (hgroupSize : 2 * Fintype.card T * Fintype.card G ^ 2 ≤ Fintype.card V)
    (g₀ : G) :
    ∃ (a : V → T → G) (d : F → T → G),
      (∀ f : F, (¬ ∃ e : A, factorOf e = f) → d f = fun _ => g₀) ∧
      (∀ u : (T → G) × (T → G),
        occupancy (incidenceLabel varOf factorOf a d) u *
          Fintype.card ((T → G) × (T → G)) ≤ 2 * Fintype.card A) ∧
      (∀ t : T, ∀ g : G,
        occupancy (fun v => a v t) g * Fintype.card G ≤ 2 * Fintype.card V) := by
  cases nonempty_fintype F
  rcases Nat.eq_zero_or_pos (b + w) with hbw0 | hbw
  · have : IsEmpty A := ⟨fun e => by
      linarith [hb e, (Finset.card_pos (s := {e' : A | varOf e' = varOf e})).mpr
        ⟨e, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩]⟩
    obtain ⟨a, ha⟩ := exists_le_expect (fun a : V → T → G => ∑ t : T, potential (fun v => a v t))
    refine ⟨a, fun _ _ => g₀, fun _ _ => rfl, fun _ => by simp [occupancy], fun t g =>
      occupancy_mul_card_le_of_variance_bound (fun v => a v t) (Fintype.card T) ?_ hgroupSize g⟩
    linarith [Finset.single_le_sum (fun t' _ => potential_nonneg (fun v => a v t')) (mem_univ t),
      ha.trans expect_group_potential_le,
      show (0 : ℚ) ≤ (Fintype.card T : ℚ) * Fintype.card V by positivity]
  · have hA : 0 < Fintype.card A := lt_of_lt_of_le (by positivity) hincidenceSize
    obtain ⟨⟨a, d₀⟩, hle⟩ := exists_le_expect fun p : (V → T → G) × (F → T → G) =>
      potential (incidenceLabel varOf factorOf p.1 p.2) / ((Fintype.card A : ℚ) * (b + w : ℕ)) +
        (∑ t : T, potential (fun v => p.1 v t)) / ((Fintype.card T : ℚ) * Fintype.card V)
    have hpot := hle.trans (show _ ≤ (2 : ℚ) by
      rw [expect_prod]
      simp only [Finset.expect_add_distrib, Fintype.expect_const]
      simp_rw [div_eq_mul_inv, ← Finset.expect_mul, ← div_eq_mul_inv]
      refine (add_le_add
        ((div_le_one (by positivity)).mpr <| by
          simpa only [Nat.cast_add] using expect_incidence_potential_le varOf factorOf hb hw)
        ((div_le_one (by positivity)).mpr expect_group_potential_le)).trans_eq (by norm_num))
    have hbounds := incidence_and_group_bounds
      (incidenceLabel varOf factorOf a d₀) (fun t v => a v t) (b + w)
      hA hbw Fintype.card_pos Fintype.card_pos hincidenceSize hgroupSize hpot
    exact ⟨a, normalizeEmptyFactors factorOf g₀ d₀,
      fun _ => normalizeEmptyFactors_of_not_exists factorOf g₀ d₀,
      by simpa only [incidenceLabel_normalizeEmptyFactors] using hbounds.1, hbounds.2⟩

/-! ### Explicit factor-scope incidence type `A = {(f, v) : f ∈ F, v ∈ I_f}` (eq. 4.1, p. 26) -/

/-- An incidence `(f, v)` with `v ∈ scope f` of a family of factor scopes
`scope : F → Finset V` (eq. 4.1, p. 26). -/
@[ext]
structure ScopeIncidence {F V : Type*} (scope : F → Finset V) where
  /-- The factor containing `var`. -/
  factor : F
  /-- The variable belonging to `scope factor`. -/
  var : V
  /-- Membership proof witnessing `var ∈ scope factor`. -/
  mem : var ∈ scope factor

instance {F V : Type*} [DecidableEq F] [DecidableEq V] {scope : F → Finset V} :
    DecidableEq (ScopeIncidence scope) := fun a b =>
  decidable_of_iff (a.factor = b.factor ∧ a.var = b.var)
    ⟨fun ⟨hf, hv⟩ => ScopeIncidence.ext hf hv, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- Equivalence between `ScopeIncidence scope` and the dependent sigma
`(f : F) × {v : V // v ∈ scope f}`. -/
@[expose] def ScopeIncidence.equivSigma {F V : Type*} (scope : F → Finset V) :
    ScopeIncidence scope ≃ (f : F) × {v : V // v ∈ scope f} where
  toFun e := ⟨e.factor, ⟨e.var, e.mem⟩⟩
  invFun := fun ⟨f, ⟨v, hv⟩⟩ => ⟨f, v, hv⟩
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl

instance {F V : Type*} [Fintype F] {scope : F → Finset V} :
    Fintype (ScopeIncidence scope) :=
  Fintype.ofEquiv _ (ScopeIncidence.equivSigma scope).symm

/-- Total incidence count `M = |A| = ∑ f, #(scope f)` (eq. 4.1, p. 26). -/
theorem card_scopeIncidence {F V : Type*} [Fintype F]
    (scope : F → Finset V) :
    Fintype.card (ScopeIncidence scope) = ∑ f : F, #(scope f) := by
  simp only [Fintype.card_congr (ScopeIncidence.equivSigma scope), Fintype.card_sigma,
    Fintype.card_coe]

/-- For each `e : ScopeIncidence scope`, the number of incidences sharing factor `e.factor`
equals `#(scope e.factor)`. -/
theorem ScopeIncidence.card_filter_factor_eq {F V : Type*} [Fintype F] [DecidableEq F]
    {scope : F → Finset V} (e : ScopeIncidence scope) :
    #{e' : ScopeIncidence scope | e'.factor = e.factor} = #(scope e.factor) :=
  Finset.card_bij (fun e' _ => e'.var)
    (fun e' he' => (mem_filter.1 he').2 ▸ e'.mem)
    (fun _ h₁ _ h₂ h => ScopeIncidence.ext ((mem_filter.1 h₁).2.trans (mem_filter.1 h₂).2.symm) h)
    fun v hv => ⟨⟨e.factor, v, hv⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩

/-- For each `e : ScopeIncidence scope`, the number of incidences sharing variable `e.var`
equals `#{f : F | e.var ∈ scope f}`. -/
theorem ScopeIncidence.card_filter_var_eq {F V : Type*} [Fintype F] [DecidableEq V]
    {scope : F → Finset V} (e : ScopeIncidence scope) :
    #{e' : ScopeIncidence scope | e'.var = e.var} = #{f : F | e.var ∈ scope f} :=
  Finset.card_bij (fun e' _ => e'.factor)
    (fun e' he' => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he').2 ▸ e'.mem⟩)
    (fun _ h₁ _ h₂ h => ScopeIncidence.ext h ((mem_filter.1 h₁).2.trans (mem_filter.1 h₂).2.symm))
    fun f hf => ⟨⟨f, e.var, (mem_filter.1 hf).2⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩

/-- A factor `f : F` has an incidence in `ScopeIncidence scope` iff `scope f` is nonempty. -/
theorem ScopeIncidence.exists_factor_eq_iff {F V : Type*} (scope : F → Finset V) (f : F) :
    (∃ e : ScopeIncidence scope, e.factor = f) ↔ (scope f).Nonempty :=
  ⟨fun ⟨e, he⟩ => ⟨e.var, he ▸ e.mem⟩, fun ⟨v, hv⟩ => ⟨⟨f, v, hv⟩, rfl⟩⟩

/-- **Lemma 4.5 for explicit factor scopes `scope : F → Finset V` (pp. 30–31)**:
When `∀ f, #(scope f) ≤ w`, `∀ v, #{f | v ∈ scope f} ≤ b`, and the size bounds
(4.13) hold for `M = Fintype.card (ScopeIncidence scope) = ∑ f, #(scope f)`, there exist
schedules `a : V → T → G` and `d : F → T → G` such that `d f = fun _ => g₀` whenever
`scope f = ∅`, every label pair `u` has incidence occupancy at most `2 * M / D`, and every
variable group has size at most `2 * |V| / |G|`. -/
theorem exists_balanced_schedules_of_scopes {T V F G : Type*}
    [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype F]
    [Fintype G] [DecidableEq G] [Nonempty G]
    (scope : F → Finset V) {b w : ℕ}
    (hb : ∀ v : V, #{f : F | v ∈ scope f} ≤ b)
    (hw : ∀ f : F, #(scope f) ≤ w)
    (hincidenceSize :
      2 * (b + w) * Fintype.card ((T → G) × (T → G)) ^ 2 ≤
        Fintype.card (ScopeIncidence scope))
    (hgroupSize : 2 * Fintype.card T * Fintype.card G ^ 2 ≤ Fintype.card V)
    (g₀ : G) :
    ∃ (a : V → T → G) (d : F → T → G),
      (∀ f : F, scope f = ∅ → d f = fun _ => g₀) ∧
      (∀ u : (T → G) × (T → G),
        occupancy
          (incidenceLabel (ScopeIncidence.var (scope := scope)) ScopeIncidence.factor a d) u *
          Fintype.card ((T → G) × (T → G)) ≤ 2 * Fintype.card (ScopeIncidence scope)) ∧
      (∀ t : T, ∀ g : G,
        occupancy (fun v => a v t) g * Fintype.card G ≤ 2 * Fintype.card V) := by
  classical
  obtain ⟨a, d, hempty, hinc, hgrp⟩ :=
    exists_balanced_schedules ScopeIncidence.var ScopeIncidence.factor
      (fun e => e.card_filter_var_eq.le.trans (hb e.var))
      (fun e => e.card_filter_factor_eq.le.trans (hw e.factor))
      hincidenceSize hgroupSize g₀
  exact ⟨a, d, fun f hf => hempty f (by simp [ScopeIncidence.exists_factor_eq_iff, hf]), hinc, hgrp⟩

end Cslib.BalancedSchedules
