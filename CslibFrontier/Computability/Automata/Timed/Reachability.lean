/-
Copyright (c) 2026 Sparsa Roychowdhury. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sparsa Roychowdhury
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Reachability.WorklistBFS
public import CslibFrontier.Computability.Automata.Timed.Region
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators

/-! # Finite region automaton and decidability of reachability

This module constructs the finite Alur–Dill region automaton (`TimedAutomaton.regionLTS`) for
any timed safety automaton with finite clocks and locations, proves exact finite-run location
reachability equivalence with the concrete continuous-time transition system
(`reachableLoc_iff_regionReachable`), and implements a computable worklist reachability decision
procedure (`TimedAutomaton.decideReachable`) via `Cslib.Reachability.worklistBFS`. This gives a
computable `Decidable` instance for finite-run location reachability, following the finite region
construction of [AlurDill1994] (Section 4) and [Alur1999] (Section 3) (without Büchi acceptance,
non-Zeno progress conditions, or PSPACE complexity bounds).

## Main definitions

- `TimedAutomaton.maxConst`: computable clock ceiling bounding all invariants and edge guards.
- `RegionConfig`: a control location paired with a `RegionState M`.
- `TimedAutomaton.regionLTS`: the finite-state region transition system as a `Cslib.LTS`.
- `TimedAutomaton.RegionReachable`: location reachability in the finite region automaton.
- `TimedAutomaton.regionNext`: computable successor list in the region graph.
- `TimedAutomaton.regionConfigBound`: closed-form upper bound on
  `Fintype.card (RegionConfig Loc M)`.
- `TimedAutomaton.decideReachable`: computable worklist BFS reachability decider.

## Main results

- `TimedAutomaton.boundedBy_maxConst`: `A.maxConst` bounds every invariant and guard of `A`.
- `TimedAutomaton.reachableLoc_iff_regionReachable`: finite-run location reachability in `A`
  is equivalent to reachability in the finite region automaton `A.regionLTS M`.
- `TimedAutomaton.card_regionConfig_le`:
  `Fintype.card (RegionConfig Loc M) ≤ regionConfigBound Loc M`.
- `TimedAutomaton.decideReachable_eq_true_iff`:
  `A.decideReachable target = true ↔ A.ReachableLoc target`.
- `TimedAutomaton.instDecidableReachableLoc`: computable `Decidable (A.ReachableLoc target)`
  instance.

## References

* [R. Alur and D. L. Dill, *A theory of timed automata*][AlurDill1994]
* [R. Alur, *Timed Automata*][Alur1999]
-/

public section

namespace Cslib.Automata

/-- A state of the finite region automaton: a control location paired with a canonical clock
region. -/
@[ext]
structure RegionConfig (Loc : Type*) {Clock : Type*} (M : Clock → ℕ) where
  /-- Current control location. -/
  loc : Loc
  /-- Current canonical clock region. -/
  reg : RegionState M

namespace RegionConfig

variable {Loc Clock : Type*} {M : Clock → ℕ}

/-- Equivalence between `RegionConfig Loc M` and `Loc × RegionState M`. -/
@[expose] def equivProd (Loc : Type*) (M : Clock → ℕ) :
    RegionConfig Loc M ≃ Loc × RegionState M where
  toFun rc := (rc.loc, rc.reg)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype Loc] [Fintype Clock] [DecidableEq Clock] :
    Fintype (RegionConfig Loc M) :=
  Fintype.ofEquiv _ (equivProd Loc M).symm

instance [DecidableEq Loc] [Fintype Clock] :
    DecidableEq (RegionConfig Loc M) :=
  (equivProd Loc M).decidableEq

end RegionConfig

namespace TimedAutomaton

variable {Loc Act Clock : Type*}

/-! ### Automaton clock ceilings -/

/-- The maximum natural-number constant compared against clock `c` across all location invariants
and edge guards of `A`. -/
@[expose] def maxConst [Fintype Loc] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (c : Clock) : ℕ :=
  max (Finset.univ.sup fun ℓ : Loc => (A.inv ℓ).maxBound c)
    (A.edges.foldr (fun e acc => max (e.guard.maxBound c) acc) 0)

/-- Every location invariant and every edge guard of `A` is bounded by `A.maxConst`. -/
theorem boundedBy_maxConst [Fintype Loc] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) : A.BoundedBy A.maxConst :=
  ⟨fun ℓ => (ClockConstraint.boundedBy_maxBound _).mono fun c => le_max_of_le_left <|
      Finset.le_sup (f := fun ℓ' : Loc => (A.inv ℓ').maxBound c) (Finset.mem_univ ℓ),
    fun e he => (ClockConstraint.boundedBy_maxBound _).mono fun c => le_max_of_le_right <| by
      generalize A.edges = es at he ⊢
      induction es with
      | nil => cases he
      | cons _ _ ih =>
        exact (List.mem_cons.mp he).elim (fun h => h ▸ le_max_left _ _)
          fun h => le_max_of_le_right (ih h)⟩

/-! ### Finite region automaton -/

/-- The finite-state Alur–Dill region automaton as a `Cslib.LTS` over `RegionConfig Loc M`:
- A delay transition moves `(ℓ, r)` to `(ℓ, r.timeSucc)` when `A.inv ℓ` holds in both `r` and
  `r.timeSucc`.
- An action transition fires an edge `e ∈ A.edges` when `A.inv ℓ`, `e.guard`, and the post-reset
  invariant `A.inv e.dst` hold on the respective region states. -/
@[expose] def regionLTS [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (M : Clock → ℕ) :
    LTS (RegionConfig Loc M) (AbstractLabel Act) where
  Tr rc μ rc' :=
    match μ with
    | .delay =>
        rc'.loc = rc.loc ∧
        rc'.reg = rc.reg.timeSucc ∧
        rc.reg.satConstraint (A.inv rc.loc) = true ∧
        rc'.reg.satConstraint (A.inv rc.loc) = true
    | .action a =>
        ∃ e ∈ A.edges,
          e.src = rc.loc ∧
          e.act = a ∧
          e.dst = rc'.loc ∧
          rc.reg.satConstraint (A.inv rc.loc) = true ∧
          rc.reg.satConstraint e.guard = true ∧
          rc'.reg = rc.reg.reset e.resets ∧
          rc'.reg.satConstraint (A.inv rc'.loc) = true

/-- Location reachability in the finite region automaton `A.regionLTS M`. -/
@[expose] def RegionReachable [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (M : Clock → ℕ) (target : Loc) : Prop :=
  ∃ ℓ₀ ∈ A.init, (RegionState.zero M).satConstraint (A.inv ℓ₀) = true ∧
    ∃ r w, (A.regionLTS M).MTr ⟨ℓ₀, RegionState.zero M⟩ w ⟨target, r⟩

/-- Soundness of the region automaton: every multi-step run in `A.regionLTS M` starting from a
realizable region `(ℓ₁, ofVal M v₁)` lifts to a concrete timed run in `A.toLTS` from `(ℓ₁, v₁)`. -/
theorem regionLTS_sound [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) {M : Clock → ℕ} (hM : A.BoundedBy M)
    {rc₁ rc₂ : RegionConfig Loc M} {w : List (AbstractLabel Act)}
    (hm : (A.regionLTS M).MTr rc₁ w rc₂) :
    ∀ v₁ : Valuation Clock, RegionState.ofVal M v₁ = rc₁.reg →
      ∃ v₂ : Valuation Clock, RegionState.ofVal M v₂ = rc₂.reg ∧
        ∃ w', A.toLTS.MTr ⟨rc₁.loc, v₁⟩ w' ⟨rc₂.loc, v₂⟩ := by
  induction hm with
  | refl => exact fun v₁ hv₁ => ⟨v₁, hv₁, [], .refl⟩
  | @stepL rc₁ μ rcmid _ rc₂ htr _ ih =>
    intro v₁ hv₁
    cases μ with
    | delay =>
      rcases htr with ⟨hloc, hreg, hsat₁, hsat₂⟩
      obtain ⟨δ, hδ_end, hδ_mid⟩ := RegionState.exists_delay_timeSucc (M := M) v₁
      obtain ⟨v₂, hv₂, w', hm'⟩ := ih (v₁.delay δ) (by rw [hδ_end, hv₁, ← hreg])
      refine ⟨v₂, hv₂, .delay δ :: w', .stepL ⟨hloc, rfl, fun t ht => ?_⟩ hm'⟩
      rw [← RegionState.satConstraint_ofVal_iff _ (hM.1 rc₁.loc)]
      rcases hδ_mid t ht with h | h <;> simp [h, hv₁, ← hreg, hsat₁, hsat₂]
    | action a =>
      rcases htr with ⟨e, he, hsrc, hact, hdst, hinv₁, hguard, hreg, hinv₂⟩
      have hvmid : RegionState.ofVal M (v₁.reset e.resets) = rcmid.reg :=
        by rw [RegionState.ofVal_reset, hv₁, ← hreg]
      obtain ⟨v₂, hv₂, w', hm'⟩ := ih (v₁.reset e.resets) hvmid
      exact ⟨v₂, hv₂, .action a :: w', .stepL ⟨e, he, hsrc, hact, hdst,
        (RegionState.satConstraint_ofVal_iff v₁ (hM.1 rc₁.loc)).mp (hv₁.symm ▸ hinv₁),
        (RegionState.satConstraint_ofVal_iff v₁ (hM.2 e he)).mp (hv₁.symm ▸ hguard), rfl,
        (RegionState.satConstraint_ofVal_iff _ (hM.1 rcmid.loc)).mp (hvmid.symm ▸ hinv₂)⟩ hm'⟩

/-- Completeness of the region automaton: every concrete timed run in `A.toLTS` projects to a
multi-step run in `A.regionLTS M`. -/
theorem regionLTS_complete [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) {M : Clock → ℕ} (hM : A.BoundedBy M)
    {c₁ c₂ : Config Loc Clock} {w : List (StepLabel Act)}
    (hm : A.toLTS.MTr c₁ w c₂) :
    ∃ w', (A.regionLTS M).MTr
      ⟨c₁.loc, RegionState.ofVal M c₁.val⟩ w' ⟨c₂.loc, RegionState.ofVal M c₂.val⟩ := by
  induction hm with
  | refl => exact ⟨[], .refl⟩
  | @stepL c₁ μ cmid _ c₂ htr _ ih =>
    obtain ⟨w_tail, hm_tail⟩ := ih
    cases μ with
    | delay d =>
      rcases htr with ⟨hloc, hval, hinv⟩
      rw [hloc, hval] at hm_tail
      have hch := RegionState.delay_to_timeSucc_chain (hM.1 c₁.loc) c₁.val d hinv
      generalize RegionState.ofVal M (c₁.val.delay d) = r₂ at hch hm_tail
      induction hch generalizing w_tail with
      | refl => exact ⟨w_tail, hm_tail⟩
      | @tail rmid _ _ hstep ihch =>
        rcases hstep with ⟨rfl, hs1, hs2⟩
        exact ihch _ (LTS.MTr.stepL (lts := A.regionLTS M) (μ := .delay)
          (s2 := ⟨c₁.loc, rmid.timeSucc⟩) ⟨rfl, rfl, hs1, hs2⟩ hm_tail)
    | action a =>
      rcases htr with ⟨e, he, hsrc, hact, hdst, hinv₁, hguard, hval, hinv₂⟩
      exact ⟨.action a :: w_tail, .stepL ⟨e, he, hsrc, hact, hdst,
        (RegionState.satConstraint_ofVal_iff _ (hM.1 c₁.loc)).mpr hinv₁,
        (RegionState.satConstraint_ofVal_iff _ (hM.2 e he)).mpr hguard,
        by rw [hval, RegionState.ofVal_reset],
        (RegionState.satConstraint_ofVal_iff _ (hM.1 cmid.loc)).mpr hinv₂⟩ hm_tail⟩

/-- Finite-run location reachability in a timed automaton coincides with location reachability in
its finite region automaton ([AlurDill1994], Section 4; [Alur1999], Section 3). -/
theorem reachableLoc_iff_regionReachable [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) {M : Clock → ℕ} (hM : A.BoundedBy M) (target : Loc) :
    A.ReachableLoc target ↔ A.RegionReachable M target := by
  refine ⟨fun ⟨v, ℓ₀, hinit, hinv₀, w, hm⟩ => ?_, fun ⟨ℓ₀, hinit, hsat₀, r, w, hm⟩ => ?_⟩
  · obtain ⟨w', hm'⟩ := A.regionLTS_complete hM hm
    exact ⟨ℓ₀, hinit, by simpa using (RegionState.satConstraint_ofVal_iff _ (hM.1 ℓ₀)).mpr hinv₀,
      _, w', by simpa using hm'⟩
  · obtain ⟨v, _, w', hm'⟩ := A.regionLTS_sound hM hm Valuation.zero RegionState.ofVal_zero
    exact ⟨v, ℓ₀, hinit,
      (RegionState.satConstraint_ofVal_iff _ (hM.1 ℓ₀)).mp (by simpa using hsat₀), w', hm'⟩

/-! ### Computable worklist reachability decision procedure -/

/-- Computable successor list of a state `rc` in the region graph of `A`. -/
@[expose] def regionNext [Fintype Clock] [DecidableEq Loc] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (M : Clock → ℕ) (rc : RegionConfig Loc M) :
    List (RegionConfig Loc M) :=
  if rc.reg.satConstraint (A.inv rc.loc) then
    let delaySucc :=
      if rc.reg.timeSucc.satConstraint (A.inv rc.loc) then
        [⟨rc.loc, rc.reg.timeSucc⟩]
      else []
    let edgeSuccs := A.edges.filterMap fun e =>
      if e.src = rc.loc ∧ rc.reg.satConstraint e.guard = true ∧
          (rc.reg.reset e.resets).satConstraint (A.inv e.dst) = true then
        some ⟨e.dst, rc.reg.reset e.resets⟩
      else none
    delaySucc ++ edgeSuccs
  else []

theorem mem_regionNext_iff [Fintype Clock] [DecidableEq Loc] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (M : Clock → ℕ)
    (rc rc' : RegionConfig Loc M) :
    rc' ∈ A.regionNext M rc ↔ ∃ μ, (A.regionLTS M).Tr rc μ rc' := by
  rcases rc' with ⟨ℓ', r'⟩
  simp only [regionNext, List.mem_ite_nil_right, List.mem_append, List.mem_singleton,
    List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
    RegionConfig.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨hinv, ⟨hts, rfl, rfl⟩ | ⟨e, he, ⟨hsrc, hguard, hinv'⟩, rfl, rfl⟩⟩
    · exact ⟨.delay, rfl, rfl, hinv, hts⟩
    · exact ⟨.action e.act, e, he, hsrc, rfl, rfl, hinv, hguard, rfl, hinv'⟩
  · rintro ⟨_ | a, htr⟩
    · rcases htr with ⟨rfl, rfl, hinv, hinv'⟩
      exact ⟨hinv, Or.inl ⟨hinv', rfl, rfl⟩⟩
    · rcases htr with ⟨e, he, hsrc, _, rfl, hinv, hguard, rfl, hinv'⟩
      exact ⟨hinv, Or.inr ⟨e, he, ⟨hsrc, hguard, hinv'⟩, rfl, rfl⟩⟩

/-- Closed-form arithmetic upper bound on the number of states in `RegionConfig Loc M`. -/
@[expose] def regionConfigBound (Loc : Type*) {Clock : Type*}
    [Fintype Loc] [Fintype Clock] (M : Clock → ℕ) : ℕ :=
  Fintype.card Loc * (∏ c : Clock, (M c + 2)) *
    2 ^ Fintype.card Clock * 2 ^ (Fintype.card Clock * Fintype.card Clock)

/-- The cardinality of `RegionConfig Loc M` is at most `regionConfigBound Loc M`. -/
theorem card_regionConfig_le [Fintype Loc] [Fintype Clock] [DecidableEq Clock]
    (M : Clock → ℕ) :
    Fintype.card (RegionConfig Loc M) ≤ regionConfigBound Loc M := by
  rw [Fintype.card_congr (RegionConfig.equivProd Loc M), Fintype.card_prod,
    Fintype.card_congr (RegionState.equivProd M), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_pi, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    regionConfigBound]
  simp only [Fintype.card_fin, ← pow_mul, mul_comm (Fintype.card Clock)]
  exact le_of_eq (by ring)

/-- Computable decision procedure for finite-run location reachability in a finite timed safety
automaton, exploring reachable states of the Alur–Dill region automaton via
`Cslib.Reachability.worklistBFS`. -/
@[expose] def decideReachable [Fintype Loc] [DecidableEq Loc] [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (target : Loc) : Bool :=
  let M := A.maxConst
  let starts : List (RegionConfig Loc M) := (A.init.filterMap fun ℓ₀ =>
    if (RegionState.zero M).satConstraint (A.inv ℓ₀) then
      some ⟨ℓ₀, RegionState.zero M⟩
    else none).dedup
  (Cslib.Reachability.worklistBFS (A.regionNext M) (regionConfigBound Loc M) starts starts).any
    fun rc => decide (rc.loc = target)

/-- Soundness and completeness of `decideReachable` against continuous-time finite-run location
reachability ([AlurDill1994], Section 4; [Alur1999], Section 3). -/
theorem decideReachable_eq_true_iff [Fintype Loc] [DecidableEq Loc]
    [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (target : Loc) :
    A.decideReachable target = true ↔ A.ReachableLoc target := by
  have hrel : (fun a b => b ∈ A.regionNext A.maxConst a) = (A.regionLTS A.maxConst).UnlabelledTr :=
    funext fun a => funext fun b => propext (A.mem_regionNext_iff A.maxConst a b)
  rw [A.reachableLoc_iff_regionReachable A.boundedBy_maxConst target]
  simp only [decideReachable, RegionReachable, List.any_eq_true, decide_eq_true_eq,
    Cslib.Reachability.mem_worklistBFS_iff _ _ (card_regionConfig_le A.maxConst),
    List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, hrel,
    LTS.reflTransGen_unlabelledTr_iff]
  exact ⟨fun ⟨⟨_, r⟩, ⟨_, ⟨ℓ₀, hinit, hsat, rfl⟩, w, hm⟩, rfl⟩ => ⟨ℓ₀, hinit, hsat, r, w, hm⟩,
    fun ⟨ℓ₀, hinit, hsat, r, w, hm⟩ => ⟨⟨target, r⟩, ⟨_, ⟨ℓ₀, hinit, hsat, rfl⟩, w, hm⟩, rfl⟩⟩

/-- Computable `Decidable` instance for location reachability in finite timed safety automata. -/
instance instDecidableReachableLoc [Fintype Loc] [DecidableEq Loc]
    [Fintype Clock] [DecidableEq Clock]
    (A : TimedAutomaton Loc Act Clock) (target : Loc) :
    Decidable (A.ReachableLoc target) :=
  decidable_of_iff (A.decideReachable target = true) (A.decideReachable_eq_true_iff target)

end TimedAutomaton

end Cslib.Automata
