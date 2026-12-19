/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy.Arena
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Data.Fintype.EquivFin

/-!
# McNaughton–Zielonka Recursive Solver and Uniform Positional Determinacy

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of finite attractors, the executable McNaughton–Zielonka recursive solver, and
Emerson–Jutla / McNaughton–Zielonka uniform positional determinacy for finite parity games
([EmersonJutla1991], [Mostowski1991], [McNaughton1993], [Zielonka1998]).

## Main definitions

* `Cslib.Automata.Omega.ParityGame.finAttrStep`,
  `Cslib.Automata.Omega.ParityGame.finAttractor`: controllable predecessor step and computable
  finite-subarena attractor.
* `Cslib.Automata.Omega.ParityGame.zielonkaOn`,
  `Cslib.Automata.Omega.ParityGame.zielonkaEven`: computable McNaughton–Zielonka recursive
  attractor solver.

## Main results

* `Cslib.Automata.Omega.ParityGame.positional_determinacy`: Emerson–Jutla / McNaughton–Zielonka
  uniform positional determinacy against arbitrary history-dependent opponent strategies.
* `Cslib.Automata.Omega.ParityGame.mem_zielonkaEven_iff`: exact soundness and completeness of
  the executable Zielonka solver.

## References

* [EmersonJutla1991]
* [Mostowski1991]
* [McNaughton1993]
* [Zielonka1998]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Automata.Omega

open Finset

namespace ParityGame

/-- Single-step controllable predecessor expansion inside subarena `U` for player `plr`. -/
@[expose] def finAttrStep {V : Type*} [DecidableEq V] (G : ParityGame V) [DecidableRel G.adj]
    (U : Finset V) (plr : Bool) (X : Finset V) : Finset V :=
  X ∪ (U \ X).filter fun u =>
    if G.owner u = plr then decide (∃ v ∈ X, G.adj u v)
    else decide (∀ v ∈ U, G.adj u v → v ∈ X)

/-- Computable `U.card`-step attractor of `X` for player `plr` inside finite subarena `U`. -/
@[expose] def finAttractor {V : Type*} [DecidableEq V] (G : ParityGame V) [DecidableRel G.adj]
    (U : Finset V) (plr : Bool) (X : Finset V) : Finset V :=
  (G.finAttrStep U plr)^[U.card] X

private theorem finAttrStep_subset {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) (hXU : X ⊆ U) :
    G.finAttrStep U plr X ⊆ U :=
  union_subset hXU (Subset.trans (filter_subset _ _) sdiff_subset)

private theorem subset_finAttractor {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] (U : Finset V) (plr : Bool) (X : Finset V) :
    X ⊆ G.finAttractor U plr X :=
  monotone_nat_of_le_succ (f := fun k => (G.finAttrStep U plr)^[k] X)
    (fun n => (Function.iterate_succ_apply' _ n X).symm ▸ subset_union_left)
    (Nat.zero_le _)

private theorem finAttractor_subset {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) (hXU : X ⊆ U) :
    G.finAttractor U plr X ⊆ U := by
  suffices ∀ k : ℕ, (G.finAttrStep U plr)^[k] X ⊆ U from this U.card
  intro k
  induction k with
  | zero => exact hXU
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact G.finAttrStep_subset plr ih

private theorem card_sdiff_finAttractor_lt {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) (hXU : X ⊆ U) (hX : X.Nonempty) :
    (U \ G.finAttractor U plr X).card < U.card := by
  obtain ⟨v, hv⟩ := hX
  exact card_lt_card
    (sdiff_ssubset (G.finAttractor_subset plr hXU) ⟨v, G.subset_finAttractor U plr X hv⟩)

/-- Computable McNaughton–Zielonka recursive attractor algorithm returning `(W_Even, W_Odd)` on
a finite subarena `U` (terminating strictly by `U.card`) ([McNaughton1993], [Zielonka1998]). -/
@[expose] def zielonkaOn {V : Type*} [DecidableEq V] (G : ParityGame V) [DecidableRel G.adj]
    (U : Finset V) : Finset V × Finset V :=
  if U.Nonempty then
    let d := U.sup G.prio
    let plr := decide (d % 2 = 0)
    let Pd := U.filter fun u => G.prio u = d
    let A := G.finAttractor U plr Pd
    let res₁ := G.zielonkaOn (U \ A)
    let W₁opp := (if plr = true then res₁.2 else res₁.1) ∩ U
    if W₁opp.Nonempty then
      let B := G.finAttractor U (!plr) W₁opp
      let res₂ := G.zielonkaOn (U \ B)
      if plr = true then (res₂.1, B ∪ res₂.2) else (B ∪ res₂.1, res₂.2)
    else
      if plr = true then (U, ∅) else (∅, U)
  else (∅, ∅)
termination_by U.card
decreasing_by
  · obtain ⟨v, hv, hvd⟩ := exists_mem_eq_sup U ‹U.Nonempty› G.prio
    exact G.card_sdiff_finAttractor_lt _ (filter_subset _ U) ⟨v, mem_filter.mpr ⟨hv, hvd.symm⟩⟩
  · exact G.card_sdiff_finAttractor_lt _ inter_subset_right ‹_›

/-- Computable Zielonka winning set for Player Even on the full finite arena `G`. -/
@[expose] def zielonkaEven {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] : Finset V :=
  (G.zielonkaOn univ).1

private def IsSubarena {V : Type*} (G : ParityGame V) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∃ v ∈ U, G.adj u v

private structure SubWin {V : Type*} (G : ParityGame V) (U : Finset V) (plr : Bool)
    (σ : PosStrategy V) (W : Finset V) : Prop where
  subset : W ⊆ U
  closed_own : ∀ u ∈ W, G.owner u = plr → G.adj u (σ u) ∧ σ u ∈ W
  closed_opp : ∀ u ∈ W, G.owner u ≠ plr → ∀ v ∈ U, G.adj u v → v ∈ W
  wins : ∀ v₀ ∈ W, ∀ π : ℕ → V,
    π 0 = v₀ →
    (∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1))) →
    (∀ k : ℕ, G.owner (π k) = plr → π (k + 1) = σ (π k)) →
    G.WinsPlay plr π

private theorem stay_of_closed {V : Type*} {G : ParityGame V} {U W : Finset V} {plr : Bool}
    {σ : PosStrategy V}
    (hown : ∀ u ∈ W, G.owner u = plr → σ u ∈ W)
    (hopp : ∀ u ∈ W, G.owner u ≠ plr → ∀ v ∈ U, G.adj u v → v ∈ W)
    {π : ℕ → V} (h0 : π 0 ∈ W)
    (hUπ : ∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1)))
    (hσπ : ∀ k : ℕ, π k ∈ W → G.owner (π k) = plr → π (k + 1) = σ (π k)) :
    ∀ k : ℕ, π k ∈ W
  | 0 => h0
  | k + 1 => by
    have ih := stay_of_closed hown hopp h0 hUπ hσπ k
    by_cases ho : G.owner (π k) = plr
    · rw [hσπ k ih ho]
      exact hown (π k) ih ho
    · exact hopp (π k) ih ho (π (k + 1)) (hUπ (k + 1)).1 (hUπ k).2

private theorem SubWin.stay {V : Type*} {G : ParityGame V} {U W : Finset V} {plr : Bool}
    {σ : PosStrategy V} (hW : G.SubWin U plr σ W) {π : ℕ → V} (h0 : π 0 ∈ W)
    (hUπ : ∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1)))
    (hσπ : ∀ k : ℕ, π k ∈ W → G.owner (π k) = plr → π (k + 1) = σ (π k)) :
    ∀ k : ℕ, π k ∈ W :=
  stay_of_closed (fun u hu ho => (hW.closed_own u hu ho).2) hW.closed_opp h0 hUπ hσπ

private theorem subWin_empty {V : Type*} (G : ParityGame V) (U : Finset V) (q : Bool) :
    G.SubWin U q id ∅ where
  subset := empty_subset U
  closed_own := fun _ h => absurd h (notMem_empty _)
  closed_opp := fun _ h => absurd h (notMem_empty _)
  wins := fun _ h => absurd h (notMem_empty _)

private theorem sdiff_finAttractor_subarena {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (hU : G.IsSubarena U) (hXU : X ⊆ U) (plr : Bool) :
    G.IsSubarena (U \ G.finAttractor U plr X) ∧
    (∀ u ∈ U \ G.finAttractor U plr X, G.owner u = plr →
      ∀ v ∈ U, G.adj u v → v ∈ U \ G.finAttractor U plr X) := by
  let A := G.finAttractor U plr X
  have hfix : G.finAttrStep U plr A = A :=
    Finset.iterate_fixed_of_subset (fun _ => subset_union_left)
      (fun _ h => G.finAttrStep_subset plr h) hXU
  have hstep : ∀ u ∈ U \ A,
      (G.owner u = plr → ∀ v ∈ A, ¬ G.adj u v) ∧
      (G.owner u ≠ plr → ∃ v ∈ U, G.adj u v ∧ v ∉ A) := fun u hu => by
    have hnot : u ∉ G.finAttrStep U plr A := hfix.symm ▸ (mem_sdiff.mp hu).2
    simp only [finAttrStep, mem_union, mem_filter, hu, true_and, not_or] at hnot
    have hf := hnot.2
    refine ⟨fun ho v hv hadj => ?_, fun ho => ?_⟩
    · simp only [ho, ↓reduceIte, decide_eq_true_eq] at hf
      exact hf ⟨v, hv, hadj⟩
    · simp only [ho, ↓reduceIte, decide_eq_true_eq] at hf
      push Not at hf
      exact hf
  refine ⟨fun u hu => ?_, fun u hu ho v hv hadj =>
    mem_sdiff.mpr ⟨hv, fun hvA => (hstep u hu).1 ho v hvA hadj⟩⟩
  by_cases ho : G.owner u = plr
  · obtain ⟨v, hvU, hadj⟩ := hU u (mem_sdiff.mp hu).1
    exact ⟨v, mem_sdiff.mpr ⟨hvU, fun hvA => (hstep u hu).1 ho v hvA hadj⟩, hadj⟩
  · obtain ⟨v, hvU, hadj, hvA⟩ := (hstep u hu).2 ho
    exact ⟨v, mem_sdiff.mpr ⟨hvU, hvA⟩, hadj⟩

private theorem exists_attractor_strategy {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U X : Finset V} (plr : Bool) :
    ∃ σ : PosStrategy V,
      (∀ u ∈ G.finAttractor U plr X \ X, G.owner u = plr →
        G.adj u (σ u) ∧ σ u ∈ G.finAttractor U plr X) ∧
      (∀ u ∈ G.finAttractor U plr X \ X, G.owner u ≠ plr →
        ∀ v ∈ U, G.adj u v → v ∈ G.finAttractor U plr X) ∧
      ∀ (π : ℕ → V),
        (∀ k : ℕ, π k ∈ U ∧ G.adj (π k) (π (k + 1))) →
        (∀ k : ℕ, π k ∈ G.finAttractor U plr X \ X → G.owner (π k) = plr → π (k + 1) = σ (π k)) →
        ∀ k₀ : ℕ, π k₀ ∈ G.finAttractor U plr X → ∃ k ≥ k₀, π k ∈ X := by
  classical
  let f := G.finAttrStep U plr
  let A := G.finAttractor U plr X
  have hmono : Monotone fun k => f^[k] X :=
    monotone_nat_of_le_succ fun n => (Function.iterate_succ_apply' f n X).symm ▸ subset_union_left
  let rank (u : V) : ℕ := if h : ∃ k, u ∈ f^[k] X then Nat.find h else 0
  have hrank_le : ∀ {k v}, v ∈ f^[k] X → rank v ≤ k := fun {k v} hv => by
    simp only [rank, show ∃ m, v ∈ f^[m] X from ⟨k, hv⟩, ↓reduceDIte]
    exact Nat.find_min' _ hv
  have hrank_spec : ∀ {u}, u ∈ A \ X →
      ∃ k < U.card, rank u = k + 1 ∧ u ∈ f (f^[k] X) ∧ u ∉ f^[k] X := fun {u} hu => by
    obtain ⟨huA, huX⟩ := mem_sdiff.mp hu
    have hex : ∃ k, u ∈ f^[k] X := ⟨U.card, huA⟩
    have hm : u ∈ f^[Nat.find hex] X := Nat.find_spec hex
    have hle : Nat.find hex ≤ U.card := Nat.find_min' hex huA
    cases hfind : Nat.find hex with
    | zero => exact absurd (by rwa [hfind] at hm) huX
    | succ k =>
      refine ⟨k, by omega, by simp [rank, hex, hfind], ?_, Nat.find_min hex (by omega)⟩
      simpa only [hfind, Function.iterate_succ_apply'] using hm
  have hex : ∀ u : V, ∃ v : V, u ∈ A \ X → G.owner u = plr →
      G.adj u v ∧ v ∈ A ∧ rank v < rank u := fun u => by
    by_cases hu : u ∈ A \ X ∧ G.owner u = plr
    · obtain ⟨k, hk, hru, huf, hunot⟩ := hrank_spec hu.1
      simp only [f, finAttrStep, mem_union, mem_filter, hunot, false_or, hu.2, ↓reduceIte,
        decide_eq_true_eq] at huf
      obtain ⟨v, hv, hadj⟩ := huf.2
      exact ⟨v, fun _ _ =>
        ⟨hadj, hmono (Nat.le_of_lt hk) hv, lt_of_le_of_lt (hrank_le hv) (by omega)⟩⟩
    · exact ⟨u, fun huAX ho => absurd ⟨huAX, ho⟩ hu⟩
  choose σ hσ using hex
  have hopp : ∀ u ∈ A \ X, G.owner u ≠ plr → ∀ v ∈ U, G.adj u v → v ∈ A ∧ rank v < rank u :=
    fun u hu ho v hvU hadj => by
      obtain ⟨k, hk, hru, huf, hunot⟩ := hrank_spec hu
      simp only [f, finAttrStep, mem_union, mem_filter, hunot, false_or, ho, ↓reduceIte,
        decide_eq_true_eq] at huf
      have hv : v ∈ f^[k] X := huf.2 v hvU hadj
      exact ⟨hmono (Nat.le_of_lt hk) hv, lt_of_le_of_lt (hrank_le hv) (by omega)⟩
  refine ⟨σ, fun u hu ho => ⟨(hσ u hu ho).1, (hσ u hu ho).2.1⟩,
    fun u hu ho v hv hadj => (hopp u hu ho v hv hadj).1, fun π hU hπ => ?_⟩
  have hreach : ∀ r k₀, π k₀ ∈ A → rank (π k₀) ≤ r → ∃ k ≥ k₀, π k ∈ X := fun r =>
    Nat.strongRecOn r fun r ih k₀ hk₀ hr => by
      by_cases hX : π k₀ ∈ X
      · exact ⟨k₀, le_rfl, hX⟩
      · have hu : π k₀ ∈ A \ X := mem_sdiff.mpr ⟨hk₀, hX⟩
        have hnxt : π (k₀ + 1) ∈ A ∧ rank (π (k₀ + 1)) < rank (π k₀) :=
          if ho : G.owner (π k₀) = plr then hπ k₀ hu ho ▸ (hσ _ hu ho).2
          else hopp _ hu ho _ (hU (k₀ + 1)).1 (hU k₀).2
        obtain ⟨k, hk, hkX⟩ := ih (rank (π (k₀ + 1))) (by omega) (k₀ + 1) hnxt.1 le_rfl
        exact ⟨k, by omega, hkX⟩
  exact fun k₀ hk₀ => hreach (rank (π k₀)) k₀ hk₀ le_rfl

private theorem subWin_lift_of_trap {V : Type*} [DecidableEq V] (G : ParityGame V)
    {U B W : Finset V} {plr : Bool} {σ : PosStrategy V}
    (hUB_trap : ∀ u ∈ U \ B, G.owner u = !plr → ∀ v ∈ U, G.adj u v → v ∈ U \ B)
    (hσ : G.SubWin (U \ B) plr σ W) :
    G.SubWin U plr σ W := by
  have hclosed_opp : ∀ u ∈ W, G.owner u ≠ plr → ∀ v ∈ U, G.adj u v → v ∈ W :=
    fun u hu ho v hvU hadj =>
      hσ.closed_opp u hu ho v (hUB_trap u (hσ.subset hu) (Bool.eq_not_of_ne ho) v hvU hadj) hadj
  refine ⟨Subset.trans hσ.subset sdiff_subset, hσ.closed_own, hclosed_opp,
    fun v₀ hv₀ π h0 hUπ hσπ => ?_⟩
  have hstay := stay_of_closed (fun u hu ho => (hσ.closed_own u hu ho).2) hclosed_opp
    (h0 ▸ hv₀) hUπ fun k _ ho => hσπ k ho
  exact hσ.wins v₀ hv₀ π h0 (fun k => ⟨hσ.subset (hstay k), (hUπ k).2⟩) hσπ

private theorem subWin_combine_attractor {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U A W₁ W₂ : Finset V} {plr : Bool} {τ₁ τ₂ : PosStrategy V}
    (hUA_trap : ∀ u ∈ U \ A, G.owner u = plr → ∀ v ∈ U, G.adj u v → v ∈ U \ A)
    (hτ₁ : G.SubWin (U \ A) (!plr) τ₁ W₁)
    (hτ₂ : G.SubWin (U \ G.finAttractor U (!plr) W₁) (!plr) τ₂ W₂) :
    ∃ τ : PosStrategy V, G.SubWin U (!plr) τ (G.finAttractor U (!plr) W₁ ∪ W₂) := by
  set B := G.finAttractor U (!plr) W₁
  have hW₁_subB : W₁ ⊆ B := G.subset_finAttractor U (!plr) W₁
  have hB_sub : B ⊆ U := G.finAttractor_subset (!plr) (Subset.trans hτ₁.subset sdiff_subset)
  obtain ⟨σB, hσB_own, hσB_opp, hσB_reach⟩ :=
    G.exists_attractor_strategy (U := U) (X := W₁) (!plr)
  have hτ₁U : G.SubWin U (!plr) τ₁ W₁ :=
    G.subWin_lift_of_trap (by simpa only [Bool.not_not] using hUA_trap) hτ₁
  let τ : PosStrategy V := fun u => if u ∈ W₁ then τ₁ u else if u ∈ B then σB u else τ₂ u
  refine ⟨τ, union_subset hB_sub (Subset.trans hτ₂.subset sdiff_subset), ?_, ?_, ?_⟩
  · intro u hu ho
    by_cases hu1 : u ∈ W₁
    · simp only [τ, hu1, ↓reduceIte]
      exact ⟨(hτ₁U.closed_own u hu1 ho).1, mem_union_left _ (hW₁_subB (hτ₁U.closed_own u hu1 ho).2)⟩
    · by_cases huB : u ∈ B
      · simp only [τ, hu1, huB, ↓reduceIte]
        exact ⟨(hσB_own u (mem_sdiff.mpr ⟨huB, hu1⟩) ho).1,
          mem_union_left _ (hσB_own u (mem_sdiff.mpr ⟨huB, hu1⟩) ho).2⟩
      · simp only [τ, hu1, huB, ↓reduceIte]
        have hu2 := (mem_union.mp hu).resolve_left huB
        exact ⟨(hτ₂.closed_own u hu2 ho).1, mem_union_right _ (hτ₂.closed_own u hu2 ho).2⟩
  · intro u hu ho v hvU hadj
    by_cases hu1 : u ∈ W₁
    · exact mem_union_left _ (hW₁_subB (hτ₁U.closed_opp u hu1 ho v hvU hadj))
    · by_cases huB : u ∈ B
      · exact mem_union_left _ (hσB_opp u (mem_sdiff.mpr ⟨huB, hu1⟩) ho v hvU hadj)
      · by_cases hvB : v ∈ B
        · exact mem_union_left _ hvB
        · exact mem_union_right _ (hτ₂.closed_opp u ((mem_union.mp hu).resolve_left huB) ho v
            (mem_sdiff.mpr ⟨hvU, hvB⟩) hadj)
  · intro v₀ hv₀ π h0 hUπ hτπ
    by_cases hevB : ∃ k : ℕ, π k ∈ B
    · obtain ⟨k₀, hk₀⟩ := hevB
      obtain ⟨k₁, _, hk₁⟩ := hσB_reach π hUπ (fun k hk ho => by
        obtain ⟨hkB, hk1⟩ := mem_sdiff.mp hk
        rw [hτπ k ho]
        simp only [τ, B, hk1, hkB, ↓reduceIte]) k₀ hk₀
      have hUπ' : ∀ j : ℕ, π (k₁ + j) ∈ U ∧ G.adj (π (k₁ + j)) (π (k₁ + (j + 1))) := fun j => by
        simpa only [Nat.add_assoc] using hUπ (k₁ + j)
      have hstep1 : ∀ j, π (k₁ + j) ∈ W₁ → G.owner (π (k₁ + j)) = !plr →
          π (k₁ + (j + 1)) = τ₁ (π (k₁ + j)) := fun j hj ho => by
        rw [← Nat.add_assoc, hτπ (k₁ + j) ho]
        simp only [τ, hj, ↓reduceIte]
      have hstay1 := hτ₁U.stay (by simpa only [Nat.add_zero] using hk₁) hUπ' hstep1
      rw [← G.winsPlay_shift_iff (!plr) π k₁]
      exact hτ₁U.wins (π k₁) hk₁ (fun j => π (k₁ + j)) rfl hUπ' fun j ho => hstep1 j (hstay1 j) ho
    · push Not at hevB
      refine hτ₂.wins v₀ ((mem_union.mp hv₀).resolve_left (h0 ▸ hevB 0)) π h0
        (fun k => ⟨mem_sdiff.mpr ⟨(hUπ k).1, hevB k⟩, (hUπ k).2⟩) (fun k ho => ?_)
      have hk1 : π k ∉ W₁ := fun h => hevB k (hW₁_subB h)
      simpa only [τ, hk1, hevB k, ↓reduceIte] using hτπ k ho

private theorem subWin_full_of_empty_opp {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U : Finset V} (hU_sub : G.IsSubarena U) {σ₁ : PosStrategy V}
    (hσ₁ : G.SubWin (U \ G.finAttractor U (decide (U.sup G.prio % 2 = 0))
        (U.filter fun u => G.prio u = U.sup G.prio))
      (decide (U.sup G.prio % 2 = 0)) σ₁
      (U \ G.finAttractor U (decide (U.sup G.prio % 2 = 0))
        (U.filter fun u => G.prio u = U.sup G.prio))) :
    ∃ σ : PosStrategy V, G.SubWin U (decide (U.sup G.prio % 2 = 0)) σ U := by
  classical
  set d := U.sup G.prio
  set plr := decide (d % 2 = 0)
  set Pd := U.filter fun u => G.prio u = d
  set A := G.finAttractor U plr Pd
  have hA_sub : A ⊆ U := G.finAttractor_subset plr (filter_subset _ U)
  obtain ⟨σA, hσA_own, _, hσA_reach⟩ := G.exists_attractor_strategy (U := U) (X := Pd) plr
  have hex_U : ∀ u : V, ∃ v : V, u ∈ U → v ∈ U ∧ G.adj u v := fun u =>
    if hu : u ∈ U then
      let ⟨v, hv, hadj⟩ := hU_sub u hu
      ⟨v, fun _ => ⟨hv, hadj⟩⟩
    else ⟨u, fun h => absurd h hu⟩
  choose fU hfU using hex_U
  let σ : PosStrategy V := fun u => if u ∈ U \ A then σ₁ u else if u ∈ A \ Pd then σA u else fU u
  refine ⟨σ, Subset.rfl, fun u hu ho => ?_, fun _ _ _ v hv _ => hv, fun _ _ π _ hUπ hσπ => ?_⟩
  · by_cases huUA : u ∈ U \ A
    · simp only [σ, huUA, ↓reduceIte]
      exact ⟨(hσ₁.closed_own u huUA ho).1, sdiff_subset (hσ₁.closed_own u huUA ho).2⟩
    · by_cases huAPd : u ∈ A \ Pd
      · simp only [σ, huUA, huAPd, ↓reduceIte]
        exact ⟨(hσA_own u huAPd ho).1, hA_sub (hσA_own u huAPd ho).2⟩
      · simp only [σ, huUA, huAPd, ↓reduceIte]
        exact ⟨(hfU u hu).2, (hfU u hu).1⟩
  · by_cases hinf : ∀ N : ℕ, ∃ k ≥ N, π k ∈ Pd
    · exact G.winsPlay_of_inf_and_le
        (fun N => (hinf N).imp fun _ ⟨hkN, hkPd⟩ => ⟨hkN, (mem_filter.mp hkPd).2⟩)
        ⟨0, fun k _ => le_sup (f := G.prio) (hUπ k).1⟩
    · push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      have hstayUA : ∀ k ≥ N, π k ∈ U \ A := fun k hk =>
        mem_sdiff.mpr ⟨(hUπ k).1, fun hkA => by
          obtain ⟨j, hj, hjPd⟩ := hσA_reach π hUπ (fun j hj ho => by
            have hj_not : π j ∉ U \ A := fun h => (mem_sdiff.mp h).2 (mem_sdiff.mp hj).1
            rw [hσπ j ho]
            simp only [σ, A, hj_not, hj, ↓reduceIte]) k hkA
          exact hN j (le_trans hk hj) hjPd⟩
      rw [← G.winsPlay_shift_iff plr π N]
      refine hσ₁.wins (π N) (hstayUA N le_rfl) (fun j => π (N + j)) rfl
        (fun j => ⟨hstayUA (N + j) (Nat.le_add_right N j), (hUπ (N + j)).2⟩) (fun j ho => ?_)
      rw [← Nat.add_assoc, hσπ (N + j) ho]
      simp only [σ, hstayUA (N + j) (Nat.le_add_right N j), ↓reduceIte]

private def pickSide {α : Type*} (plr : Bool) (p : α × α) : α :=
  if plr = true then p.1 else p.2

private theorem zielonka_step_nonempty {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U A B W₁ : Finset V} {plr : Bool} {res₂ : Finset V × Finset V}
    (hB : B = G.finAttractor U (!plr) W₁)
    (hUA_trap : ∀ u ∈ U \ A, G.owner u = plr → ∀ v ∈ U, G.adj u v → v ∈ U \ A)
    (hUB_trap : ∀ u ∈ U \ B, G.owner u = !plr → ∀ v ∈ U, G.adj u v → v ∈ U \ B)
    (hW₁_win : ∃ τ₁ : PosStrategy V, G.SubWin (U \ A) (!plr) τ₁ W₁)
    (hdisj₂ : Disjoint res₂.1 res₂.2) (hunion₂ : res₂.1 ∪ res₂.2 = U \ B)
    (hwin₂ : ∀ q : Bool, ∃ σ : PosStrategy V, G.SubWin (U \ B) q σ (pickSide q res₂)) :
    let out := if plr = true then (res₂.1, B ∪ res₂.2) else (B ∪ res₂.1, res₂.2)
    Disjoint out.1 out.2 ∧ out.1 ∪ out.2 = U ∧
      ∀ q : Bool, ∃ σ : PosStrategy V, G.SubWin U q σ (pickSide q out) := by
  subst hB
  obtain ⟨τ₁, hτ₁⟩ := hW₁_win
  obtain ⟨σ_p, hσ_p⟩ := hwin₂ plr
  obtain ⟨σ_o, hσ_o⟩ := hwin₂ (!plr)
  have hB_sub := G.finAttractor_subset (!plr) (Subset.trans hτ₁.subset sdiff_subset)
  have hwin_p : ∃ σ, G.SubWin U plr σ (pickSide plr res₂) :=
    ⟨σ_p, G.subWin_lift_of_trap hUB_trap hσ_p⟩
  have hwin_o := G.subWin_combine_attractor hUA_trap hτ₁ hσ_o
  cases plr <;> simp only [pickSide, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at hunion₂ hB_sub hσ_p hwin_p hwin_o ⊢
  · exact ⟨disjoint_union_left.mpr
        ⟨disjoint_of_subset_right hσ_p.subset disjoint_sdiff_self_right, hdisj₂⟩,
      by rw [union_assoc, hunion₂, union_sdiff_of_subset hB_sub],
      fun q => by cases q <;> assumption⟩
  · exact ⟨disjoint_union_right.mpr
        ⟨disjoint_of_subset_left hσ_p.subset disjoint_sdiff_self_left, hdisj₂⟩,
      by rw [union_left_comm, hunion₂, union_sdiff_of_subset hB_sub],
      fun q => by cases q <;> assumption⟩

private theorem zielonka_step_empty {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] {U : Finset V} (hU_sub : G.IsSubarena U)
    {res₁ : Finset V × Finset V}
    (hunion₁ : res₁.1 ∪ res₁.2 =
      U \ G.finAttractor U (decide (U.sup G.prio % 2 = 0))
        (U.filter fun u => G.prio u = U.sup G.prio))
    (hwin₁ : ∀ q : Bool, ∃ σ : PosStrategy V,
      G.SubWin (U \ G.finAttractor U (decide (U.sup G.prio % 2 = 0))
        (U.filter fun u => G.prio u = U.sup G.prio)) q σ (pickSide q res₁))
    (hW₁opp_empty : pickSide (!decide (U.sup G.prio % 2 = 0)) res₁ = ∅) :
    let out := if decide (U.sup G.prio % 2 = 0) = true then (U, ∅) else (∅, U)
    Disjoint out.1 out.2 ∧ out.1 ∪ out.2 = U ∧
      ∀ q : Bool, ∃ σ : PosStrategy V, G.SubWin U q σ (pickSide q out) := by
  set plr := decide (U.sup G.prio % 2 = 0)
  set A := G.finAttractor U plr (U.filter fun u => G.prio u = U.sup G.prio)
  obtain ⟨σ₁, hσ₁⟩ := hwin₁ plr
  have heq : pickSide plr res₁ = U \ A := by
    cases hplr : plr <;>
      simp_all only [pickSide, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        empty_union, union_empty]
  obtain ⟨σ, hwin_U⟩ := G.subWin_full_of_empty_opp hU_sub (heq ▸ hσ₁)
  change G.SubWin U plr σ U at hwin_U
  have hwin_all : ∀ q : Bool, ∃ σ', G.SubWin U q σ' (if q = plr then U else ∅) := fun q =>
    if hq : q = plr then ⟨σ, by
      subst hq
      simpa only [↓reduceIte] using hwin_U⟩
    else ⟨id, by simpa only [hq, ↓reduceIte] using G.subWin_empty U q⟩
  cases hplr : plr <;> simp only [hplr, pickSide, Bool.false_eq_true, ↓reduceIte] at hwin_all ⊢
  · exact ⟨disjoint_empty_left U, empty_union U, fun q => by
      have hq := hwin_all q
      cases q <;> simpa using hq⟩
  · exact ⟨disjoint_empty_right U, union_empty U, fun q => by
      have hq := hwin_all q
      cases q <;> simpa using hq⟩

private theorem zielonkaOn_spec {V : Type*} [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] (U : Finset V) (hU_sub : G.IsSubarena U) :
    Disjoint (G.zielonkaOn U).1 (G.zielonkaOn U).2 ∧
    (G.zielonkaOn U).1 ∪ (G.zielonkaOn U).2 = U ∧
    ∀ q : Bool, ∃ σ : PosStrategy V, G.SubWin U q σ (pickSide q (G.zielonkaOn U)) := by
  have hopp {U A : Finset V} {plr : Bool} {res₁ : Finset V × Finset V}
      (hwin₁ : ∀ q : Bool, ∃ σ, G.SubWin (U \ A) q σ (pickSide q res₁)) :
      let W := (if plr = true then res₁.2 else res₁.1) ∩ U
      W = pickSide (!plr) res₁ ∧ ∃ τ₁ : PosStrategy V, G.SubWin (U \ A) (!plr) τ₁ W := by
    obtain ⟨τ₁, hτ₁⟩ := hwin₁ (!plr)
    have hside : (if plr = true then res₁.2 else res₁.1) = pickSide (!plr) res₁ := by
      cases plr <;> rfl
    have heq : pickSide (!plr) res₁ ∩ U = pickSide (!plr) res₁ :=
      inter_eq_left.mpr (Subset.trans hτ₁.subset sdiff_subset)
    dsimp only
    rw [hside, heq]
    exact ⟨rfl, τ₁, hτ₁⟩
  fun_induction G.zielonkaOn U with
  | case1 U hU_ne d plr Pd A res₁ W₁opp hW_ne B res₂ hplr ih₁ _ _ _ ih₂
  | case2 U hU_ne d plr Pd A res₁ W₁opp hW_ne B res₂ hplr ih₁ _ _ _ ih₂ =>
    obtain ⟨hUA_sub, hUA_trap⟩ :=
      G.sdiff_finAttractor_subarena hU_sub (filter_subset (fun u => G.prio u = d) U) plr
    obtain ⟨_, _, hwin₁⟩ := ih₁ hUA_sub
    obtain ⟨_, τ₁, (hτ₁ : G.SubWin (U \ A) (!plr) τ₁ W₁opp)⟩ := hopp hwin₁
    obtain ⟨hUB_sub, hUB_trap⟩ :=
      G.sdiff_finAttractor_subarena hU_sub (Subset.trans hτ₁.subset sdiff_subset) (!plr)
    obtain ⟨hdisj₂, hunion₂, hwin₂⟩ := ih₂ hUB_sub
    simpa only [hplr, Bool.false_eq_true, ↓reduceIte, B, res₂] using
      G.zielonka_step_nonempty rfl hUA_trap hUB_trap ⟨τ₁, hτ₁⟩ hdisj₂ hunion₂ hwin₂
  | case3 U hU_ne d plr Pd A res₁ W₁opp hW_ne hplr ih₁
  | case4 U hU_ne d plr Pd A res₁ W₁opp hW_ne hplr ih₁ =>
    obtain ⟨hUA_sub, _⟩ :=
      G.sdiff_finAttractor_subarena hU_sub (filter_subset (fun u => G.prio u = d) U) plr
    obtain ⟨_, hunion₁, hwin₁⟩ := ih₁ hUA_sub
    dsimp only [plr, d] at hplr
    simpa only [hplr, Bool.false_eq_true, ↓reduceIte] using
      G.zielonka_step_empty hU_sub hunion₁ hwin₁
        ((hopp hwin₁).1 ▸ not_nonempty_iff_eq_empty.mp hW_ne)
  | case5 U hU_ne =>
    have hU_empty : U = ∅ := not_nonempty_iff_eq_empty.mp hU_ne
    subst hU_empty
    exact ⟨disjoint_empty_left ∅, empty_union ∅,
      fun q => ⟨id, by cases q <;> exact G.subWin_empty ∅ _⟩⟩

private theorem extend_subWin_strategy {V : Type*} [Fintype V] (G : ParityGame V)
    {plr : Bool} {σ : PosStrategy V} {W : Finset V} (hW : G.SubWin univ plr σ W) :
    ∃ σ' : PosStrategy V, G.IsLegalPos plr σ' ∧
      ∀ v₀ ∈ W, ∀ π : ℕ → V,
        π 0 = v₀ →
        (∀ k : ℕ, G.adj (π k) (π (k + 1))) →
        (∀ k : ℕ, G.owner (π k) = plr → π (k + 1) = σ' (π k)) →
        G.WinsPlay plr π := by
  classical
  choose f_any hf_any using G.sinkFree
  let σ' : PosStrategy V := fun u => if u ∈ W then σ u else f_any u
  have hleg : G.IsLegalPos plr σ' := fun u ho => by
    by_cases hu : u ∈ W
    · simpa only [σ', hu, ↓reduceIte] using (hW.closed_own u hu ho).1
    · simpa only [σ', hu, ↓reduceIte] using hf_any u
  refine ⟨σ', hleg, fun v₀ hv₀ π h0 hadj hπ => ?_⟩
  have hUπ : ∀ k : ℕ, π k ∈ (univ : Finset V) ∧ G.adj (π k) (π (k + 1)) :=
    fun k => ⟨mem_univ _, hadj k⟩
  have hstay : ∀ k : ℕ, π k ∈ W := hW.stay (h0 ▸ hv₀) hUπ fun k hk ho => by
    simpa only [σ', hk, ↓reduceIte] using hπ k ho
  exact hW.wins v₀ hv₀ π h0 hUπ fun k ho => by
    simpa only [σ', hstay k, ↓reduceIte] using hπ k ho

private theorem zielonkaOn_univ_char {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] :
    Disjoint G.winEven G.winOdd ∧
    (G.zielonkaOn univ).1 ∪ (G.zielonkaOn univ).2 = univ ∧
    (∀ v : V, v ∈ (G.zielonkaOn univ).1 ↔ v ∈ G.winEven) ∧
    (∀ v : V, v ∈ (G.zielonkaOn univ).2 ↔ v ∈ G.winOdd) ∧
    (∃ σ_E : PosStrategy V, ∀ v ∈ G.winEven, G.PosWinsEvenFrom σ_E v) ∧
    (∃ τ_O : PosStrategy V, ∀ v ∈ G.winOdd, G.PosWinsOddFrom τ_O v) := by
  have huniv_sub : G.IsSubarena (univ : Finset V) := fun u _ =>
    let ⟨v, hadj⟩ := G.sinkFree u
    ⟨v, mem_univ v, hadj⟩
  obtain ⟨_, hunion, hwin⟩ := G.zielonkaOn_spec univ huniv_sub
  obtain ⟨σ, hσ⟩ := hwin true
  obtain ⟨τ, hτ⟩ := hwin false
  obtain ⟨σ_E, hlegE, hwinE⟩ := G.extend_subWin_strategy hσ
  obtain ⟨τ_O, hlegO, hwinO⟩ := G.extend_subWin_strategy hτ
  have hσE : ∀ v ∈ (G.zielonkaOn univ).1, G.PosWinsEvenFrom σ_E v := fun v₀ hv₀ =>
    ⟨hlegE, fun τ' hτ' => hwinE v₀ hv₀ (G.playOf σ_E.toHist τ' v₀) rfl
      (G.playOf_adj hlegE.toHist hτ' v₀) (G.playOf_posEven_succ σ_E τ' v₀)⟩
  have hτO : ∀ v ∈ (G.zielonkaOn univ).2, G.PosWinsOddFrom τ_O v := fun v₀ hv₀ =>
    ⟨hlegO, fun σ' hσ' => hwinO v₀ hv₀ (G.playOf σ' τ_O.toHist v₀) rfl
      (G.playOf_adj hσ' hlegO.toHist v₀) (G.playOf_posOdd_succ σ' τ_O v₀)⟩
  have hdisj : Disjoint G.winEven G.winOdd := Set.disjoint_left.mpr fun v₀ ⟨σ', hσ', hE⟩
      ⟨τ', hτ', hO⟩ =>
    (G.evenWinsPlay_iff_limSup_and_not_odd (G.playOf σ' τ' v₀)).2.2.mp (hE τ' hτ') (hO σ' hσ')
  have hpart {A B : Finset V} {S T : Set V} (hu : A ∪ B = univ) (hA : ∀ v ∈ A, v ∈ S)
      (hB : ∀ v ∈ B, v ∈ T) (hd : Disjoint S T) (v : V) : v ∈ A ↔ v ∈ S :=
    ⟨hA v, fun hv => (mem_union.mp (hu.symm ▸ mem_univ v)).resolve_right fun hb =>
      Set.disjoint_left.mp hd hv (hB v hb)⟩
  have hE_eq : ∀ v : V, v ∈ (G.zielonkaOn univ).1 ↔ v ∈ G.winEven :=
    hpart hunion (fun v hv => (hσE v hv).mem_winEven) (fun v hv => (hτO v hv).mem_winOdd) hdisj
  have hO_eq : ∀ v : V, v ∈ (G.zielonkaOn univ).2 ↔ v ∈ G.winOdd :=
    hpart (union_comm (G.zielonkaOn univ).1 (G.zielonkaOn univ).2 ▸ hunion)
      (fun v hv => (hτO v hv).mem_winOdd) (fun v hv => (hσE v hv).mem_winEven) hdisj.symm
  exact ⟨hdisj, hunion, hE_eq, hO_eq,
    ⟨σ_E, fun v hv => hσE v ((hE_eq v).mpr hv)⟩, ⟨τ_O, fun v hv => hτO v ((hO_eq v).mpr hv)⟩⟩

/-- Uniform positional determinacy of finite parity games ([EmersonJutla1991], [Mostowski1991],
[McNaughton1993], [Zielonka1998]). -/
theorem positional_determinacy {V : Type*} [Finite V] (G : ParityGame V) :
    Disjoint G.winEven G.winOdd ∧
    G.winEven ∪ G.winOdd = Set.univ ∧
    (∃ σ_E : PosStrategy V, ∀ v ∈ G.winEven, G.PosWinsEvenFrom σ_E v) ∧
    (∃ τ_O : PosStrategy V, ∀ v ∈ G.winOdd, G.PosWinsOddFrom τ_O v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hdisj, hunion, hE_eq, hO_eq, hσE, hτO⟩ := G.zielonkaOn_univ_char
  refine ⟨hdisj, ?_, hσE, hτO⟩
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  exact (mem_union.mp (hunion.symm ▸ mem_univ v)).imp (hE_eq v).mp (hO_eq v).mp

/-- Exact soundness and completeness of the executable Zielonka solver `zielonkaEven`
([Zielonka1998]). -/
theorem mem_zielonkaEven_iff {V : Type*} [Fintype V] [DecidableEq V] (G : ParityGame V)
    [DecidableRel G.adj] (v : V) :
    (v ∈ G.zielonkaEven ↔ v ∈ G.winEven) ∧
    (v ∈ (G.zielonkaOn univ).2 ↔ v ∈ G.winOdd) := by
  obtain ⟨_, _, hE_eq, hO_eq, _, _⟩ := G.zielonkaOn_univ_char
  exact ⟨hE_eq v, hO_eq v⟩

end ParityGame

end Cslib.Automata.Omega
