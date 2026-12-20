/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Relation.Termination
public import Cslib.Foundations.Relation.Confluence

/-!
# Strong One-Step Sub-Diamond Reduction Relations

This module defines the strong one-step sub-diamond property
(`Cslib.ForMathlib.Relation.SubDiamond`) for abstract binary reduction relations `r : α → α → Prop`,
asserting that any two distinct one-step successors of a common state are joinable in a single
reduction step on each side (`b = c ∨ ∃ d, r b d ∧ r c d`).

Under `SubDiamond r`, we establish:

* `Cslib.ForMathlib.Relation.SubDiamond.step_normalizing`: stepping from a state with an `m`-step
  normalizing derivation leaves a state with an `(m - 1)`-step derivation to the same normal form.
* `Cslib.ForMathlib.Relation.SubDiamond.normalizing_eq_and_length_eq`: any two normalizing
  derivations from a common start state reach the exact same normal form in the exact same number
  of steps.
* `Cslib.ForMathlib.Relation.SubDiamond.le_and_suffix_of_normalizing`: every `k`-step derivation
  from a state admitting an `m`-step normalizing derivation satisfies `k ≤ m` and extends to the
  normal form in `m - k` steps.
* `Cslib.ForMathlib.Relation.SubDiamond.sn_of_normalizing`: every state admitting at least one
  normalizing derivation is strongly normalizing (`SN r`).
* `Cslib.ForMathlib.Relation.SubDiamond.confluent`: every `SubDiamond` relation is confluent
  (`Confluent r`).
-/

public section

open Relation

namespace Cslib.ForMathlib.Relation

variable {α : Type*} {r : α → α → Prop}

/-- Strong one-step sub-diamond property: any two one-step successors of `a` are either equal or
joinable in a single `r`-step on each side. -/
@[expose]
def SubDiamond (r : α → α → Prop) : Prop :=
  ∀ ⦃a b c : α⦄, r a b → r a c → b = c ∨ ∃ d : α, r b d ∧ r c d

/-- Under `SubDiamond r`, if `a` reaches a normal form `u` in `m` steps and `r a b`, then `1 ≤ m`
and `b` reaches `u` in `m - 1` steps. -/
theorem SubDiamond.step_normalizing (hd : SubDiamond r) {a b u : α} {m : ℕ}
    (hnorm : RelatesInSteps r a u m) (hu : Normal r u) (hab : r a b) :
    1 ≤ m ∧ RelatesInSteps r b u (m - 1) := by
  induction m generalizing a b with
  | zero =>
    have hau : a = u := hnorm.zero
    subst hau
    exact (hu ⟨b, hab⟩).elim
  | succ k ihk =>
    rcases hnorm.succ' with ⟨c, hac, hcu⟩
    rcases hd hab hac with rfl | ⟨d, hbd, hcd⟩
    · exact ⟨by omega, hcu⟩
    · rcases ihk hcu hcd with ⟨_, hdu⟩
      have hbu : RelatesInSteps r b u ((k - 1) + 1) :=
        RelatesInSteps.head b d u (k - 1) hbd hdu
      have heq : (k - 1) + 1 = k := by omega
      exact ⟨by omega, heq ▸ hbu⟩

/-- Under `SubDiamond r`, any two normalizing derivations from `a` reach the exact same normal form
in the exact same number of steps. -/
theorem SubDiamond.normalizing_eq_and_length_eq (hd : SubDiamond r) {a u₁ u₂ : α} {m n : ℕ}
    (hm : RelatesInSteps r a u₁ m) (hn : RelatesInSteps r a u₂ n)
    (hu₁ : Normal r u₁) (hu₂ : Normal r u₂) :
    u₁ = u₂ ∧ m = n := by
  induction m generalizing a n with
  | zero =>
    have ha₁ : a = u₁ := hm.zero
    subst ha₁
    cases n with
    | zero => exact ⟨hn.zero, rfl⟩
    | succ k =>
      rcases hn.succ' with ⟨b, hab, _⟩
      exact (hu₁ ⟨b, hab⟩).elim
  | succ m ihm =>
    rcases hm.succ' with ⟨b, hab, hbu₁⟩
    rcases hd.step_normalizing hn hu₂ hab with ⟨_, hbu₂⟩
    rcases ihm hbu₁ hbu₂ with ⟨hu, _⟩
    exact ⟨hu, by omega⟩

/-- Under `SubDiamond r`, every `k`-step derivation `a →^k b` from a state `a` that normalizes to
`u` in `m` steps satisfies `k ≤ m` and extends to `b →^{m - k} u`. -/
theorem SubDiamond.le_and_suffix_of_normalizing (hd : SubDiamond r) {a b u : α} {k m : ℕ}
    (hk : RelatesInSteps r a b k) (hm : RelatesInSteps r a u m) (hu : Normal r u) :
    k ≤ m ∧ RelatesInSteps r b u (m - k) := by
  induction k generalizing a m with
  | zero =>
    have hab : a = b := hk.zero
    subst hab
    exact ⟨Nat.zero_le m, hm⟩
  | succ k ihk =>
    rcases hk.succ' with ⟨c, hac, hcb⟩
    rcases hd.step_normalizing hm hu hac with ⟨_, hcu⟩
    rcases ihk hcb hcu with ⟨_, hbu⟩
    have hsub : m - 1 - k = m - (k + 1) := by omega
    exact ⟨by omega, hsub ▸ hbu⟩

/-- Under `SubDiamond r`, every state admitting a normalizing derivation is strongly normalizing. -/
theorem SubDiamond.sn_of_normalizing (hd : SubDiamond r) {a u : α} {m : ℕ}
    (hm : RelatesInSteps r a u m) (hu : Normal r u) : SN r a := by
  refine SN.intro fun b hab ↦ ?_
  rcases hd.step_normalizing hm hu hab with ⟨hm_pos, hbu⟩
  exact hd.sn_of_normalizing hbu hu
termination_by m
decreasing_by exact Nat.sub_lt hm_pos Nat.one_pos

/-- Every `SubDiamond` relation is strongly confluent (`StronglyConfluent`). -/
theorem SubDiamond.stronglyConfluent (hd : SubDiamond r) : StronglyConfluent r := by
  intro a b c hab hac
  rcases hd hab hac with rfl | ⟨d, hbd, hcd⟩
  · exact ⟨b, .refl, .refl⟩
  · exact ⟨d, .single hbd, .single hcd⟩

/-- Every `SubDiamond` relation is confluent. -/
theorem SubDiamond.confluent (hd : SubDiamond r) : Confluent r :=
  StronglyConfluent.to_confluent hd.stronglyConfluent

end Cslib.ForMathlib.Relation
