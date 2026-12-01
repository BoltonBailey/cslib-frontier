/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Complexity.Classes.Time

import CslibFrontier.Computability.Complexity.Classes.Padding.Translation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Translation of Bounded-Error Probabilistic Time Collapses

Proves native translational padding for bounded-error probabilistic time (`BPTIME`): if
`BPTIME encBits f₁ ⊆ BPTIME encBits f₂`, then `BPTIME encBits (f₁ ∘ G) ⊆ BPTIME encBits (f₂ ∘ G)`
for every polynomial-time binary-computable padding function `G : ℕ → ℕ` with `n < G n`, whenever
`f₁` is monotone and `n ≤ f₁ n`, `n ≤ f₂ n`.

The ones/zero prefix padding, inverse law, linear-time unpadding transducer, and length guard are
shared with deterministic translation in
`CslibFrontier.Computability.Complexity.Classes.Padding.Translation`; this module supplies the
probabilistic preimage composition and bounded-error transfer.

## Main results

* `Cslib.Complexity.BPTIME_comp_subset_of_subset`: a bounded-error probabilistic time
  inclusion transfers along any polynomial-time binary-computable padding function `G` with
  `n < G n`.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Complexity Cslib.Probability Turing Turing.MultiTapeTM

private theorem preimage_mem_BPTIME {f : List Bool → List Bool} {T S t₁ t₂ : ℕ → ℕ}
    {A : Set (List Bool)} (hA : A ∈ BPTIME encBits t₁)
    (hf : ComputableInO f encBits encBits (fun x => T x.length) (fun x => S x.length))
    {C : ℕ} (hbound : ∀ x : List Bool, T x.length + t₁ (f x).length ≤ C * t₂ x.length + C) :
    f ⁻¹' A ∈ BPTIME encBits t₂ := by
  obtain ⟨c₁, c₂, k₂, State₂, hfin₂, m₂, hm₂⟩ := hA
  obtain ⟨c_f, k₁, State₁, hfin₁, tm₁, htm₁⟩ := hf.computableInBigO
  let m₁ : MultiTapePTM k₁ Bool State₁ := MultiTapePTM.ofDeterministic tm₁
  let m := m₂.comp m₁ true
  have h1 (x : List Bool) :
      let t_f := c_f * (T x.length + 1)
      (∀ final ∈ (ProbComp.eval (m₁.runClosedConfigFrom t_f (m₁.initialConfig x))).support,
        final.tapes.state = none) ∧
      ProbComp.eval (m₁.runClosed t_f x) = PMF.pure (f x) := by
    obtain ⟨hhalt, hout⟩ := (htm₁ x).runFrom_of_le le_rfl
    simp only [encBits_apply] at hhalt hout
    constructor
    · intro final hfinal
      rw [MultiTapePTM.eval_runClosedConfigFrom_ofDeterministic, PMF.support_pure,
        Set.mem_singleton_iff] at hfinal
      subst hfinal
      exact hhalt
    · rw [MultiTapePTM.eval_runClosed_ofDeterministic, hout]
  refine ⟨(2 * c_f + c₁) * C + 1, (2 * c_f + c₁) * C + 2 * c_f + c₂ + 4, _, _, inferInstance, m,
    fun x => ?_⟩
  set t_f := c_f * (T x.length + 1)
  set t_s := c₁ * t₁ (f x).length + c₂
  have h1_halt :
      ∀ final ∈ (ProbComp.eval (m₁.runClosedConfigFrom t_f (m₁.initialConfig x))).support,
        final.tapes.state = none := (h1 x).1
  have h1_out : ProbComp.eval (m₁.runClosed t_f x) = PMF.pure (f x) := (h1 x).2
  have h2_halt : ∀ word ∈ (ProbComp.eval (m₁.runClosed t_f x)).support,
      ∀ final ∈ (ProbComp.eval (m₂.runClosedConfigFrom t_s (m₂.initialConfig word))).support,
        final.tapes.state = none := by
    intro word hword
    rw [h1_out, PMF.support_pure, Set.mem_singleton_iff] at hword
    subst hword
    exact (hm₂ (f x)).1
  have hcomb_halt := MultiTapePTM.comp_halted m₁ m₂ true x t_f t_s h1_halt h2_halt
  have hcomb_eval := MultiTapePTM.eval_comp m₁ m₂ true x t_f t_s h1_halt h2_halt
  rw [h1_out, Probability.PMF.monad_bind_eq_bind, PMF.pure_bind] at hcomb_eval
  have htime_le : t_f + (t_f + 4 + t_s) ≤
      ((2 * c_f + c₁) * C + 1) * t₂ x.length + ((2 * c_f + c₁) * C + 2 * c_f + c₂ + 4) := by
    have hb := hbound x
    have hmul : (2 * c_f + c₁) * (T x.length + t₁ (f x).length) ≤
        (2 * c_f + c₁) * (C * t₂ x.length + C) := Nat.mul_le_mul_left _ hb
    have hexp : t_f + (t_f + 4 + t_s) = 2 * c_f * T x.length + c₁ * t₁ (f x).length +
        2 * c_f + c₂ + 4 := by
      dsimp only [t_f, t_s]; ring
    have hexp2 : (2 * c_f + c₁) * (C * t₂ x.length + C) =
        (2 * c_f + c₁) * C * t₂ x.length + (2 * c_f + c₁) * C := by ring
    have hsub : 2 * c_f * T x.length + c₁ * t₁ (f x).length ≤
        (2 * c_f + c₁) * (T x.length + t₁ (f x).length) := by nlinarith
    nlinarith
  simp only [encBits_apply]
  rw [m.eval_runClosedConfigFrom_eq_of_halted _ htime_le hcomb_halt,
    m.eval_runClosed_eq_of_halted _ htime_le hcomb_halt, hcomb_eval]
  refine ⟨hcomb_halt, ?_⟩
  have hind : MultiTapeTM.indicator (f ⁻¹' A) x = MultiTapeTM.indicator A (f x) := rfl
  rw [hind]
  exact (hm₂ (f x)).2

/-- **Translational padding for `BPTIME`**: if `BPTIME encBits f₁ ⊆ BPTIME encBits f₂`, then the
collapse transfers along every polynomial-time binary-computable padding function `G` with
`n < G n`: `BPTIME encBits (f₁ ∘ G) ⊆ BPTIME encBits (f₂ ∘ G)`. -/
theorem BPTIME_comp_subset_of_subset {G f₁ f₂ : ℕ → ℕ} (hf₁ : Monotone f₁)
    (hf₁n : ∀ n, n ≤ f₁ n) (hf₂n : ∀ n, n ≤ f₂ n)
    (hG : ComputableInPolyTime G encNat encNat) (hlt : ∀ n, n < G n)
    (h : BPTIME encBits f₁ ⊆ BPTIME encBits f₂) :
    BPTIME encBits (f₁ ∘ G) ⊆ BPTIME encBits (f₂ ∘ G) := by
  intro A hA
  let guard (y : List Bool) : Bool := decide (G (Translation.unpad y).length ≤ y.length)
  let prep (y : List Bool) : List Bool := if guard y then Translation.unpad y else []
  have hguard : ComputableInO guard encBits encBool (fun y => y.length) fun y => y.length :=
    Translation.computableInO_guard hG
  have hprep : ComputableInO prep encBits encBits (fun y => y.length) (fun y => y.length) := by
    have hite := hguard.ite Translation.computableInO_unpad
      (ComputableInO.const (encMid := encBits) [])
    refine hite.mono 4 (fun y => ?_) fun y => ?_
    all_goals
      simp only [encBits_apply]
      split_ifs <;> omega
  let B : Set (List Bool) := prep ⁻¹' A
  have hB_mem : B ∈ BPTIME encBits f₁ := by
    refine preimage_mem_BPTIME (f := prep) (T := fun n => n)
      (S := fun n => n) (t₁ := f₁ ∘ G) (t₂ := f₁)
      (C := 2 + f₁ (G 0)) hA hprep fun y => ?_
    simp only [Function.comp_apply, prep]
    have hy := hf₁n y.length
    split_ifs with hg
    · have hmono := hf₁ (of_decide_eq_true hg)
      nlinarith
    · simp only [List.length_nil]
      nlinarith
  have hB_f₂ : B ∈ BPTIME encBits f₂ := h hB_mem
  have hpre : A = (fun x => Translation.pad (G x.length) x) ⁻¹' B := by
    ext x
    simp only [Set.mem_preimage, B, prep, guard, Translation.unpad_pad,
      Translation.length_pad (hlt x.length), le_refl, decide_true, ↓reduceIte]
  rw [hpre]
  exact preimage_mem_BPTIME (f := fun x => Translation.pad (G x.length) x)
    (T := fun n => G n) (S := fun n => G n) (t₁ := f₂) (t₂ := f₂ ∘ G) (C := 2) hB_f₂
    (Translation.computableInO_pad hG hlt) fun x => by
      have h1 := hf₂n (G x.length)
      simp only [Function.comp_apply, Translation.length_pad (hlt x.length)]
      omega

end Cslib.Complexity
