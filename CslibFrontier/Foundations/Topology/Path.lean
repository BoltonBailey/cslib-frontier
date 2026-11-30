/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Path
import Mathlib.Tactic.Linarith

/-!
# Injectivity of concatenated paths

Two injective paths joined at a common endpoint form an injective path
when their ranges meet only at that endpoint.
-/

public section

/-- Concatenating injective paths whose ranges meet only at the common endpoint
gives an injective path. -/
theorem Path.trans_injective_of_contact {X : Type*} [TopologicalSpace X] {x y z : X}
    {p : Path x y} {q : Path y z} (hp : Function.Injective p) (hq : Function.Injective q)
    (hcontact : ∀ w ∈ Set.range p, w ∈ Set.range q → w = y) :
    Function.Injective (p.trans q) := by
  have ordered (s t : unitInterval) (hst : (s : ℝ) ≤ t) (he : (p.trans q) s = (p.trans q) t) :
      s = t := by
    rw [Path.trans_apply, Path.trans_apply] at he
    split_ifs at he with hs ht ht
    · have ht' := congrArg Subtype.val (hp he)
      apply Subtype.ext
      change 2 * (s : ℝ) = 2 * (t : ℝ) at ht'
      linarith
    · have hw := hcontact _ ⟨_, he⟩ ⟨_, rfl⟩
      have ht' := congrArg Subtype.val (hq (hw.trans q.source.symm))
      change 2 * (t : ℝ) - 1 = 0 at ht'
      linarith [not_le.mp ht]
    · exact (hs (hst.trans ht)).elim
    · have ht' := congrArg Subtype.val (hq he)
      apply Subtype.ext
      change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at ht'
      linarith
  intro s t he
  exact (le_total (s : ℝ) t).elim (fun hst => ordered s t hst he)
    (fun hts => (ordered t s hts he.symm).symm)
