/-
Copyright (c) 2026 Abdulrahman Diaa, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.RealizePPT

/-!
# Parallel `OracleComp.pi` Hybrid Steps

Shared concrete-security helpers for multi-coordinate (`OracleComp.pi`) hybrid arguments and
their strict-PPT certification.

## Main definitions

* `Cslib.Crypto.Game.piSlotDistinguisher`: single-slot distinguisher embedding a challenge draw at
  coordinate `j : Fin m` inside `Game.hybridFamily real ideal j.val`.

## Main results

* `Cslib.Crypto.Game.eval_piSlotDistinguisher`,
  `Cslib.Crypto.Game.eval_piSlotDistinguisher_real`,
  `Cslib.Crypto.Game.eval_piSlotDistinguisher_ideal`: evaluation laws connecting
  `piSlotDistinguisher` to `OracleComp.pi` of `Function.update` and `Game.hybridFamily`.
* `Cslib.Crypto.Game.advantage_pi_le_sum`: concrete `m`-slot parallel hybrid inequality bounding
  `Game.advantage` between `OracleComp.pi real >>= D` and `OracleComp.pi ideal >>= D` by the sum
  of single-slot advantages against `piSlotDistinguisher`.
* `Cslib.Crypto.Game.isPPTOn_piSlotDistinguisher`: strict-PPT efficiency certificate for
  `piSlotDistinguisher` on fixed-length `Fin m → β` tuples under `encFinFn`.
* `Cslib.Crypto.Game.eval_mapM_range_eq_pi_map`,
  `Cslib.Crypto.Game.eval_mapM_range_hybrid_eq_pi_update`: distributional bridges relating
  `(List.range d).mapM` traversals and 3-way hybrid loops to `OracleComp.pi` and
  `Game.hybridFamily`.
-/

public section

namespace Cslib.Crypto.Game

open Cslib Probability
open scoped BigOperators ENNReal NNReal

/-- Single-slot distinguisher for coordinate `j : Fin m`: samples the `j`-th hybrid tuple via
`Game.hybridFamily real ideal j.val`, replaces coordinate `j` with `x`, and runs `D`. -/
@[expose] def piSlotDistinguisher {m : ℕ} {α : Fin m → Type}
    (real ideal : (j : Fin m) → ProbComp (α j))
    (D : ((j : Fin m) → α j) → ProbComp Bool) (j : Fin m) (x : α j) : ProbComp Bool := do
  let xs ← OracleComp.pi (Game.hybridFamily real ideal j.val)
  D (Function.update xs j x)

/-- Feeding a coordinate program `p'` into `piSlotDistinguisher` evaluates identically to updating
slot `j` of `OracleComp.pi (Game.hybridFamily real ideal j.val)` to `p'` before running `D`. -/
theorem eval_piSlotDistinguisher {m : ℕ} {α : Fin m → Type}
    (real ideal : (j : Fin m) → ProbComp (α j))
    (D : ((j : Fin m) → α j) → ProbComp Bool) (j : Fin m) (p' : ProbComp (α j)) :
    ProbComp.eval (p' >>= piSlotDistinguisher real ideal D j) =
      ProbComp.eval (OracleComp.pi
        (Function.update (Game.hybridFamily real ideal j.val) j p') >>= D) := by
  rw [ProbComp.eval_bind, ProbComp.eval_bind, ← ProbComp.eval_bind_pi_update_of]
  simp only [piSlotDistinguisher, pmf_norm]

/-- Feeding the real coordinate `real j` into `piSlotDistinguisher` produces the `j`-th hybrid. -/
theorem eval_piSlotDistinguisher_real {m : ℕ} {α : Fin m → Type}
    (real ideal : (j : Fin m) → ProbComp (α j))
    (D : ((j : Fin m) → α j) → ProbComp Bool) (j : Fin m) :
    ProbComp.eval (real j >>= piSlotDistinguisher real ideal D j) =
      ProbComp.eval (OracleComp.pi (Game.hybridFamily real ideal j.val) >>= D) := by
  rw [eval_piSlotDistinguisher, Game.update_hybridFamily_real]

/-- Feeding the ideal coordinate `ideal j` into `piSlotDistinguisher` produces the `(j + 1)`-th
hybrid. -/
theorem eval_piSlotDistinguisher_ideal {m : ℕ} {α : Fin m → Type}
    (real ideal : (j : Fin m) → ProbComp (α j))
    (D : ((j : Fin m) → α j) → ProbComp Bool) (j : Fin m) :
    ProbComp.eval (ideal j >>= piSlotDistinguisher real ideal D j) =
      ProbComp.eval (OracleComp.pi (Game.hybridFamily real ideal (j.val + 1)) >>= D) := by
  rw [eval_piSlotDistinguisher, Game.update_hybridFamily_ideal]

/-- **Parallel `OracleComp.pi` hybrid inequality:** the distinguishing advantage between
`OracleComp.pi real >>= D` and `OracleComp.pi ideal >>= D` is at most the sum over `j : Fin m` of
the single-slot advantages against `piSlotDistinguisher real ideal D j`. -/
theorem advantage_pi_le_sum {m : ℕ} {α : Fin m → Type}
    (real ideal : (j : Fin m) → ProbComp (α j))
    (D : ((j : Fin m) → α j) → ProbComp Bool) :
    Game.advantage (ProbComp.eval (OracleComp.pi real >>= D))
        (ProbComp.eval (OracleComp.pi ideal >>= D)) ≤
      ∑ j : Fin m,
        Game.advantage
          (ProbComp.eval (real j >>= piSlotDistinguisher real ideal D j))
          (ProbComp.eval (ideal j >>= piSlotDistinguisher real ideal D j)) := by
  rw [show OracleComp.pi real = OracleComp.pi (Game.hybridFamily real ideal 0) by
      rw [Game.hybridFamily_zero],
    show OracleComp.pi ideal = OracleComp.pi (Game.hybridFamily real ideal m) by
      rw [Game.hybridFamily_self]]
  hybrid_step
  intro j
  rw [eval_piSlotDistinguisher_real, eval_piSlotDistinguisher_ideal]

/-- Strict-PPT efficiency certificate for `piSlotDistinguisher` on fixed-length `Fin m → β`
tuples under `encFinFn m encB`. -/
theorem isPPTOn_piSlotDistinguisher {γ β : Type} {m : ℕ}
    {encIn : γ ↪ List Bool} {encB : β ↪ List Bool}
    {real ideal : Fin m → γ → ProbComp β}
    {D : γ × (Fin m → β) → ProbComp Bool}
    {x : γ → β}
    (hreal : ∀ i, IsPPTOn encIn encB (real i))
    (hideal : ∀ i, IsPPTOn encIn encB (ideal i))
    (hD : IsPPTOn (Turing.MultiTapeTM.encProd encIn (Turing.MultiTapeTM.encFinFn m encB))
      Turing.MultiTapeTM.encBool D)
    (hx : Turing.MultiTapeTM.ComputableInPolyTime x encIn encB) (j : Fin m) :
    IsPPTOn encIn Turing.MultiTapeTM.encBool fun a =>
      piSlotDistinguisher (fun i => real i a) (fun i => ideal i a)
        (fun xs => D (a, xs)) j (x a) := by
  let f : Fin m → γ → ProbComp β := fun i a =>
    if i.val < j.val then ideal i a else real i a
  have hf : ∀ i, IsPPTOn encIn encB (f i) := fun i => by
    dsimp only [f]
    split_ifs
    · exact hideal i
    · exact hreal i
  have hpi := IsPPTOn.pi hf
  have hupd : Turing.MultiTapeTM.ComputableInPolyTime
      (fun p : γ × (Fin m → β) => (p.1, Function.update p.2 j (x p.1)))
      (Turing.MultiTapeTM.encProd encIn (Turing.MultiTapeTM.encFinFn m encB))
      (Turing.MultiTapeTM.encProd encIn (Turing.MultiTapeTM.encFinFn m encB)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.pair (by realize_ppt)
      (Turing.MultiTapeTM.ComputableInPolyTime.finFn fun i => by
        by_cases h : i = j
        · subst h
          simpa only [Function.update_self, Function.comp_def] using hx.comp (by realize_ppt)
        · simpa only [Function.update_of_ne h, Function.comp_def] using
            (Turing.MultiTapeTM.ComputableInPolyTime.finFn_apply encB i).comp (by realize_ppt))
  exact hpi.bind_pair (hD.preprocess hupd)

/-- Distributional equality relating `(List.range d).mapM` to `OracleComp.pi` composed with
`List.ofFn`. -/
theorem eval_mapM_range_eq_pi_map {d : ℕ} {α β : Type}
    (w : ℕ → ProbComp β) (t : Fin d → ProbComp α) (enc : α → β)
    (hslot : ∀ i : Fin d, ProbComp.eval (w i.val) = (ProbComp.eval (t i)).map enc) :
    ProbComp.eval ((List.range d).mapM w) =
      (ProbComp.eval (OracleComp.pi t)).map fun f => List.ofFn fun i => enc (f i) := by
  rw [ProbComp.eval_mapM_range, ProbComp.eval_pi_eq_piFin]
  have hpi : (PMF.piFin fun i : Fin d => ProbComp.eval (w i.val)) =
      (PMF.piFin fun i : Fin d => ProbComp.eval (t i)).map fun f i => enc (f i) := by
    rw [← PMF.piFin_map]
    exact congrArg PMF.piFin (funext hslot)
  rw [hpi, PMF.map_comp]
  rfl

/-- Hybrid slot-update bridge relating a 3-way `i < j / i = j / i > j` `List.mapM` loop to
`OracleComp.pi (Function.update (Game.hybridFamily tReal tSim j) ⟨j, hj⟩ tChal)`. -/
theorem eval_mapM_range_hybrid_eq_pi_update {d j : ℕ} (hj : j < d) {α β : Type}
    (wSim wChal wReal : ℕ → ProbComp β)
    (tReal tSim : Fin d → ProbComp α) (tChal : ProbComp α) (enc : α → β)
    (hSim : ∀ i : Fin d, i.val < j →
      ProbComp.eval (wSim i.val) = (ProbComp.eval (tSim i)).map enc)
    (hChal : ProbComp.eval (wChal j) = (ProbComp.eval tChal).map enc)
    (hReal : ∀ i : Fin d, j < i.val →
      ProbComp.eval (wReal i.val) = (ProbComp.eval (tReal i)).map enc) :
    ProbComp.eval ((List.range d).mapM fun i =>
        if i < j then wSim i else if i = j then wChal i else wReal i) =
      (ProbComp.eval (OracleComp.pi
        (Function.update (Game.hybridFamily tReal tSim j) ⟨j, hj⟩ tChal))).map
          fun f => List.ofFn fun i => enc (f i) := by
  refine eval_mapM_range_eq_pi_map _ _ enc fun i => ?_
  by_cases hlt : i.val < j
  · have hne : i ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    simp [hlt, hne, Game.hybridFamily, hSim i hlt]
  · by_cases heq : i.val = j
    · have hi : i = ⟨j, hj⟩ := Fin.ext heq
      subst hi
      simp [hChal]
    · have hne : i ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      simp [hlt, heq, Game.hybridFamily, hReal i (by omega)]

end Cslib.Crypto.Game
