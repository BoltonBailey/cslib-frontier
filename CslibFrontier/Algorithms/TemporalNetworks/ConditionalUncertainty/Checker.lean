/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Checker
public import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Basic
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Reduction
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# A checker for conditional temporal networks with uncertain durations

`CSTNU.isControllable` decides whether a conditional network with uncertain durations, and integers
as bounds, has a viable dynamic strategy. It turns the durations into observations
(`CSTNU.toConditional`) and runs the checker for conditional networks (`CSTN.isConsistent`).

This is Algorithm 1 of [HunsbergerPosenato2018Complete][HunsbergerPosenato2018Complete] (Section 5),
with the differences described in `ConditionalUncertainty.Reduction` and `Conditional.Checker`. The
program takes numbered time-points, propositions and links. The source has real numbers as bounds.
Here the answer also holds for integer multiples of one positive number, and for real times.
There is no claim about the running time.

## Main results

* `CSTNU.isControllable_iff_scale`, `CSTNU.isControllable_iff`: the program is correct.

## References

* [Hunsberger and Posenato, *Sound-and-Complete Algorithms for Checking the Dynamic Controllability
  of Conditional Simple Temporal Networks with Uncertainty*][HunsbergerPosenato2018Complete]
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

namespace CSTNU

variable {V P K G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

section Relabel
variable {V' P' : Type*}

/-- The same network with other names for the time-points and the propositions. -/
private def relabel (M : CSTN V P G) (e : V ≃ V') (f : P ≃ P') : CSTN V' P' G where
  zero := e M.zero
  obs p := e (M.obs (f.symm p))
  con x y l := M.con (e.symm x) (e.symm y) (l ∘ f)

omit [IsOrderedAddMonoid G] in
private theorem relabel_of {M : CSTN V P G} {e : V ≃ V'} {f : P ≃ P'} {h : G}
    (hc : M.IsDynamicallyConsistent h) : (relabel M e f).IsDynamicallyConsistent h := by
  obtain ⟨σ, hv, hd⟩ := hc
  let σ' : CSTN.Strategy V' P' G :=
    ⟨fun s x => σ.time (s ∘ f) (e.symm x), fun s p => σ.order (s ∘ f) (f.symm p)⟩
  have hpos : ∀ s x, (relabel M e f).pos σ' s x = M.pos σ (s ∘ f) (e.symm x) := fun s x => by
    refine f.symm.iInf_congr fun p => ?_
    simp [relabel, σ', Equiv.eq_symm_apply]
  have hist : ∀ t d s p b, (p, b) ∈ (relabel M e f).history σ' t d s ↔
      (f.symm p, b) ∈ M.history σ t d (s ∘ f) := fun t d s p b => by
    simp [CSTN.history, CSTN.Before, relabel, σ']
  refine ⟨σ', ⟨fun s => ?_, fun s x => hv.nonneg _ _, fun s x => hv.le _ _, fun s x y l hl => ?_⟩,
    ⟨fun s => (hd.injective _).comp f.symm.injective, fun s p q hpq => ?_, fun s₁ s₂ x hx => ?_⟩⟩
  · simpa [relabel, σ'] using hv.zero (s ∘ f)
  · exact hv.meets _ _ _ _ fun p b hb => hl (f p) b hb
  · exact hd.coherent _ _ _ (by simpa [relabel, σ'] using hpq)
  · rw [hpos, hpos]
    rw [hpos] at hx
    refine hd.dynamic _ _ _ (Set.ext fun ⟨p, b⟩ => ?_)
    have := Set.ext_iff.mp hx (f p, b)
    rwa [hist, hist, f.symm_apply_apply] at this

omit [IsOrderedAddMonoid G] in
private theorem relabel_iff {M : CSTN V P G} {e : V ≃ V'} {f : P ≃ P'} {h : G} :
    (relabel M e f).IsDynamicallyConsistent h ↔ M.IsDynamicallyConsistent h := by
  refine ⟨fun hc => ?_, relabel_of⟩
  have := relabel_of (e := e.symm) (f := f.symm) hc
  convert this using 1
  simp [relabel, Function.comp_def]

end Relabel

/-- The network with the bounds of `N` as multiples of `g`. -/
@[expose] def scale (N : CSTNU V P K ℤ) (g : G) : CSTNU V P K G where
  toCSTN := N.toCSTN.scale g
  act := N.act
  tgt := N.tgt
  lower k := N.lower k • g
  upper k := N.upper k • g

private theorem WellFormed.scale {N : CSTNU V P K ℤ} (hN : N.WellFormed) {g : G} (hg : 0 < g) :
    (N.scale g).WellFormed where
  obs_injective := hN.obs_injective
  tgt_injective := hN.tgt_injective
  obs_ne_tgt := hN.obs_ne_tgt
  lower_pos k := by
    change 0 < N.lower k • g
    simpa using zsmul_left_strictMono hg (hN.lower_pos k)
  lower_le_upper k := zsmul_le_zsmul_left hg.le (hN.lower_le_upper k)

/-- The conversion does not depend on the unit of time. -/
private theorem toConditional_scale [DecidableEq V] [DecidableEq K] [Fintype P]
    [Fintype K] {N : CSTNU V P K ℤ} {g : G} (hg : 0 < g) :
    (N.scale g).toConditional = N.toConditional.scale g := by
  have hm : Monotone (WithTop.map fun z : ℤ => z • g) :=
    WithTop.monotone_map_iff.mpr (zsmul_left_strictMono hg).monotone
  simp only [toConditional, scale, CSTN.scale, CSTN.mk.injEq, true_and]
  funext x y l
  rcases x with i | k <;> rcases y with j | k' <;>
    simp only [apply_ite (WithTop.map fun z : ℤ => z • g), hm.map_inf, sub_smul, neg_smul,
      ← WithTop.coe_zero, WithTop.map_coe, WithTop.map_top, zero_smul] <;>
    congr!

variable {n k m : ℕ}

/-- Does a network with whole numbers as bounds have a viable dynamic strategy? -/
def isControllable (N : CSTNU (Fin n) (Fin k) (Fin m) ℤ) : Bool :=
  (relabel N.toConditional finSumFinEquiv finSumFinEquiv).isConsistent

/-- **The program is correct** for times in any linearly ordered commutative group, and bounds that
are multiples of one positive `g`: it answers `true` exactly when there is a viable dynamic
strategy. -/
theorem isControllable_iff_scale {N : CSTNU (Fin n) (Fin k) (Fin m) ℤ} {g : G} (hN : N.WellFormed)
    (hg : 0 < g) : N.isControllable = true ↔ ∃ h, (N.scale g).IsDynamicallyControllable h := by
  have ho : Function.Injective (relabel N.toConditional finSumFinEquiv finSumFinEquiv).obs :=
    finSumFinEquiv.injective.comp
      ((hN.obs_injective.sumMap Function.injective_id).comp finSumFinEquiv.symm.injective)
  rw [isControllable, CSTN.isConsistent_iff_scale ho hg]
  refine exists_congr fun h => ?_
  rw [← toConditional_iff (hN.scale hg), toConditional_scale hg]
  exact relabel_iff (M := N.toConditional.scale g)

/-- **The program is correct** for whole numbers. -/
theorem isControllable_iff {N : CSTNU (Fin n) (Fin k) (Fin m) ℤ} (hN : N.WellFormed) :
    N.isControllable = true ↔ ∃ h, N.IsDynamicallyControllable h := by
  have h₁ : N.scale (1 : ℤ) = N := by
    obtain ⟨⟨z, o, c⟩, a, t, l, u⟩ := N
    simp only [scale, CSTN.scale, smul_eq_mul, mul_one]
    congr
    funext x y l
    exact congrFun WithTop.map_id _
  simpa only [h₁] using isControllable_iff_scale (g := (1 : ℤ)) hN one_pos

/-! ### Examples -/

/-- `1` is the end of a link of duration 1 to 3 from `0`. The observation `2` is made exactly `d`
after the end. -/
private def report (d : ℤ) : CSTNU (Fin 3) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![2]
  con x y l :=
    if x = 1 ∧ y = 2 ∧ l 0 = none then (d : WithTop ℤ)
    else if x = 2 ∧ y = 1 ∧ l 0 = none then ((-d : ℤ) : WithTop ℤ) else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![3]

private theorem report_wellFormed (d : ℤ) : (report d).WellFormed :=
  ⟨⟨fun _ => by simp [report], fun _ => by simp [report], fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ => by simp [report]⟩

/-- The end can be reported when it happens. -/
private example : (report 0).isControllable = true := by
  refine (isControllable_iff (report_wellFormed 0)).mpr ⟨3,
    fun ω => ⟨fun _ => ![0, ω 0, ω 0], fun _ _ => 0⟩, ⟨fun ω hω => ⟨fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩,
    ⟨fun _ _ _ _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩⟩
  · have := (hω 0).1
    intro _ x
    fin_cases x <;> simp_all [report] <;> lia
  · have := (hω 0).2
    intro _ x
    fin_cases x <;> simp_all [report]
  · intro s x y l _
    fin_cases x <;> fin_cases y <;> by_cases h : l 0 = none <;> simp [report, h]
  · intro ω _ _ k
    fin_cases k
    simp [report]
  · intro ω _ s p q h
    rw [Subsingleton.elim p q] at h
    exact absurd h (lt_irrefl _)
  · intro s₁ s₂ ω₁ _ ω₂ _ x hx _ hD
    fin_cases x
    · exact ⟨rfl, rfl⟩
    · exact absurd ⟨0, rfl⟩ hx
    · have := ((Set.ext_iff.mp hD (0, ω₁ 0)).mp (by simp [STNU.history, report])).2
      exact ⟨by simpa [report] using this, rfl⟩

/-- It cannot be announced: with the durations 1 and 3, nothing is known at the time `0`. -/
private example : (report (-1)).isControllable = false := by
  rw [Bool.eq_false_iff, ne_eq, isControllable_iff (report_wellFormed _)]
  rintro ⟨h, σ, hv, hd⟩
  have mem : ∀ d : ℤ, 1 ≤ d → d ≤ 3 → (fun _ => d) ∈ {ω | (report (-1)).links.IsSituation ω} :=
    fun d h₁ h₂ k => by fin_cases k; exact ⟨h₁, h₂⟩
  have t : ∀ d : ℤ, 1 ≤ d → d ≤ 3 → (σ fun _ => d).time (fun _ => true) 0 = 0 ∧
      (σ fun _ => d).time (fun _ => true) 1 = d ∧ (σ fun _ => d).time (fun _ => true) 2 = d - 1 :=
    fun d h₁ h₂ => by
      have hω := mem d h₁ h₂
      have z : (σ fun _ => d).time (fun _ => true) 0 = 0 := (hv.viable _ hω).zero _
      have e : (σ fun _ => d).time (fun _ => true) 1 = (σ fun _ => d).time (fun _ => true) 0 + d :=
        hv.follows _ hω _ 0
      have a : (σ fun _ => d).time (fun _ => true) 2 ≤ (σ fun _ => d).time (fun _ => true) 1 + -1 :=
        WithTop.coe_le_coe.mp
          ((hv.viable _ hω).meets (fun _ => true) 1 2 (fun _ => none) (by simp [CSTN.Sat]))
      have b : (σ fun _ => d).time (fun _ => true) 1 ≤ (σ fun _ => d).time (fun _ => true) 2 + 1 :=
        WithTop.coe_le_coe.mp
          ((hv.viable _ hω).meets (fun _ => true) 2 1 (fun _ => none) (by simp [CSTN.Sat]))
      lia
  have t₁ := t 1 le_rfl (by lia)
  have t₃ := t 3 (by lia) le_rfl
  have := (hd.dynamic (fun _ => true) (fun _ => true) _ (mem 1 le_rfl (by lia)) _
    (mem 3 (by lia) le_rfl) 2 (by simp [STNU.IsContingent, report]) ?_ ?_).1
  · lia
  · ext ⟨p, b⟩
    rw [Subsingleton.elim p 0]
    constructor
    · rintro ⟨_, _, hlt⟩
      exact absurd hlt
        (CSTN.pos_obs (report_wellFormed (-1)).obs_injective _ 0 ▸ lt_irrefl _)
    · rintro ⟨_, hle, _⟩
      exact absurd (t₃.2.2.symm.trans_le (hle.trans t₁.2.2.le)) (by decide)
  · ext ⟨k, d⟩
    fin_cases k
    simp [STNU.history, report, t₁, t₃]

/-- `1` is the end of a link of duration 1 to 3 from `0`, where `p` is observed. If `p` is true, `2`
comes with the end, and otherwise at `0`. -/
private def follow : CSTNU (Fin 3) (Fin 1) (Fin 1) ℤ where
  zero := 0
  obs := ![0]
  con x y l :=
    if (x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1) ∧ l 0 = some true then 0
    else if x = 0 ∧ y = 2 ∧ l 0 = some false then 0 else ⊤
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![3]

/-- The strategy uses the observation and the duration. -/
private example : follow.isControllable = true := by
  have hw : follow.WellFormed := ⟨⟨fun _ => by simp [follow], fun _ => by simp [follow],
    fun _ _ _ => Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ => by simp [follow]⟩
  refine (isControllable_iff hw).mpr ⟨3,
    fun ω => ⟨fun s => ![0, ω 0, if s 0 then ω 0 else 0], fun _ _ => 0⟩,
    ⟨fun ω hω => ⟨fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩,
    ⟨fun _ _ _ _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩⟩
  · have := (hω 0).1
    intro s x
    fin_cases x <;> cases h : s 0 <;> simp_all [follow] <;> lia
  · have := (hω 0).2
    intro s x
    fin_cases x <;> cases h : s 0 <;> simp_all [follow]
  · intro s x y l hl
    have := hl 0
    fin_cases x <;> fin_cases y <;> rcases h : l 0 with _ | _ | _ <;> simp_all [follow]
  · intro ω _ _ k
    fin_cases k
    simp [follow]
  · intro ω _ s p q h
    rw [Subsingleton.elim p q] at h
    exact absurd h (lt_irrefl _)
  · intro s₁ s₂ ω₁ h₁ ω₂ _ x hx hH hD
    have h0 : 1 ≤ ω₁ 0 := (h₁ 0).1
    fin_cases x
    · exact ⟨rfl, rfl⟩
    · exact absurd ⟨0, rfl⟩ hx
    · have hs : s₁ 0 = s₂ 0 := ((Set.ext_iff.mp hH (0, s₁ 0)).mp ⟨rfl, by
        cases h : s₁ 0 <;> simp [follow, h]; lia, by simp [CSTN.pos, follow]⟩).1
      cases h : s₁ 0 with
      | false => simp [h, ← hs, CSTN.pos, follow]
      | true =>
        have := ((Set.ext_iff.mp hD (0, ω₁ 0)).mp (by simp [STNU.history, follow, h])).2
        exact ⟨by simpa [follow, h, ← hs] using this, by simp [CSTN.pos, follow]⟩

end CSTNU

end Cslib.Algorithms.TemporalNetworks
