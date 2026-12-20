/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.CombinatoryLogic.KleeneFirstModel
import CslibFrontier.Languages.CombinatoryLogic.KleeneFirstModelRelative
import CslibFrontier.Languages.CombinatoryLogic.KleeneSecondModel

/-! Concrete and boundary checks for Kleene's partial combinatory algebras `K₁`, `K₁ᶠ`, and `K₂`:
partiality (`s ⬝ loop ⬝ k` defined yet diverging on application), bracket-abstraction evaluation,
oracle-independent combinators, shift continuity, and discontinuity of the indicator of `0` in
`K₂`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.KleeneFirstModel

open Encodable Denumerable Nat.RecursiveIn Nat.RecursiveIn.Code Cslib
  Cslib.PartialCombinatoryAlgebra
open Cslib.ForMathlib.Nat.RecursiveIn.Code
  (joinRight eval_joinRight continuous_iff_forall_exists_cylinder)

/-! ### Kleene's first model `K₁` -/

private theorem app_succ : kleeneOne.app (encode Nat.Partrec.Code.succ) 4 = Part.some 5 := by
  simp [Nat.Partrec.Code.eval]

private def loop : ℕ := encode (Nat.Partrec.Code.rfind' Nat.Partrec.Code.succ)

private theorem app_loop (n : ℕ) : kleeneOne.app loop n = Part.none := by
  refine Part.eq_none_iff.2 fun x hx => ?_
  simp only [loop, kleeneOne_app, ofNat_encode, Nat.Partrec.Code.eval, Nat.unpaired,
    Part.mem_map_iff] at hx
  obtain ⟨m, hm, -⟩ := hx
  have := Nat.rfind_spec hm
  simp at this

/-- `s ⬝ loop ⬝ k` is defined, but applying it to `0` diverges, since `loop ⬝ 0` does. -/
example :
    (ap kleeneOne.app (kleeneOne.app kleeneOne.s loop) (Part.some kleeneOne.k)).Dom ∧
      ap kleeneOne.app (ap kleeneOne.app (kleeneOne.app kleeneOne.s loop)
        (Part.some kleeneOne.k)) (Part.some 0) = Part.none := by
  refine ⟨kleeneOne.dom_ap_s _ _, ?_⟩
  rw [kleeneOne.ap_ap_ap_s, app_loop]
  simp [ap]

/-- Combinatory completeness on a concrete term: `(λ x₀. x₀ ⬝ 4) ⬝ succ = 5`. -/
example :
    ap kleeneOne.app
      (kleeneOne.eval (kleeneOne.abs (.app (.var 0) (.const 4))) Fin.elim0)
      (Part.some (encode Nat.Partrec.Code.succ)) = Part.some 5 := by
  rw [ap_eval_abs]
  simp [PartialCombinatoryAlgebra.eval, Fin.snoc, Nat.Partrec.Code.eval]

/-! ### Kleene's first model relative to an oracle `K₁ᶠ` -/

private theorem app_oracle (f : ℕ → ℕ) (n : ℕ) :
    (kleeneOneRel f).app (encode Nat.RecursiveIn.Code.oracle) n = Part.some (f n) := by
  simp [Nat.RecursiveIn.Code.eval]

/-- The realizer `s ⬝ (k ⬝ oracle) ⬝ i` built from `K₁^id`'s combinators computes every oracle `f`.
-/
example (f : ℕ → ℕ) (n : ℕ) :
    ap (kleeneOneRel f).app (ap (kleeneOneRel f).app ((kleeneOneRel f).app (kleeneOneRel id).s
      (((kleeneOneRel f).app (kleeneOneRel id).k (encode Nat.RecursiveIn.Code.oracle)).get
        (by rw [kleeneOneRel_k id f]; exact (kleeneOneRel f).dom_app_k _)))
      (Part.some (kleeneOneRel f).i)) (Part.some n) = Part.some (f n) := by
  rw [kleeneOneRel_s id f, (kleeneOneRel f).ap_ap_ap_s, app_get_eq_ap (kleeneOneRel f).app]
  simp only [kleeneOneRel_k id f, (kleeneOneRel f).ap_ap_k, app_i, ap_some_some, app_oracle]

example (f : ℕ → ℕ) (n : ℕ) :
    (kleeneOneRel f).app (encode (Nat.RecursiveIn.Code.ofPartrec (.rfind' .succ))) n =
      Part.none := by
  refine Part.eq_none_iff.2 fun x hx => ?_
  simp only [kleeneOneRel_app, ofNat_encode, eval_ofPartrec,
    Nat.Partrec.Code.eval, Nat.unpaired, Part.mem_map_iff] at hx
  obtain ⟨m, hm, -⟩ := hx
  have := Nat.rfind_spec hm
  simp at this

/-! ### Kleene's second model `K₂` -/

private theorem app_kleeneTwoCode_joinRight (p x : ℕ → ℕ) :
    kleeneTwo.app (kleeneTwoCode joinRight p) x = Part.some x :=
  kleeneTwo_app_eq_some_iff.2 (by rw [kleeneTwoEval_kleeneTwoCode, eval_joinRight])

private theorem app_shift (x : ℕ → ℕ) :
    kleeneTwo.app (kleeneTwoCode (.comp joinRight .succ) fun _ => 0) x =
      Part.some fun n => x (n + 1) := by
  refine kleeneTwo_app_eq_some_iff.2 ?_
  rw [kleeneTwoEval_kleeneTwoCode]
  funext n
  change (Nat.succ : ℕ →. ℕ) n >>= Nat.RecursiveIn.Code.eval _ joinRight = _
  rw [eval_joinRight]
  exact Part.bind_some _ _

example : Continuous fun (x : ℕ → ℕ) (n : ℕ) => x (n + 1) :=
  continuous_iff_exists_kleeneTwo_app.2 ⟨_, app_shift⟩

open Classical in
/-- The indicator of `x = 0` is discontinuous: no element of `K₂` represents it. -/
example : ¬ ∃ a, ∀ x, kleeneTwo.app a x = Part.some fun _ => if x = 0 then 1 else 0 := by
  rw [← continuous_iff_exists_kleeneTwo_app, continuous_iff_forall_exists_cylinder]
  intro h
  obtain ⟨k, hk⟩ := h 0 0
  have := hk (Function.update 0 k 1) (PiNat.update_mem_cylinder _ _ _)
  simp at this

/-- The identity element lies in `K₂^rec`. -/
example (x : {a : ℕ → ℕ // Computable a}) :
    (kleeneTwoRec.app ⟨kleeneTwoCode joinRight fun _ => 0,
      computable_kleeneTwoCode _ (Computable.const 0)⟩ x).map Subtype.val = Part.some x.val := by
  rw [map_val_kleeneTwoRec_app, app_kleeneTwoCode_joinRight]

end CslibFrontierTests.KleeneFirstModel
