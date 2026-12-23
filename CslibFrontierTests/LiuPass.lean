/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Crypto.Computational.OneWay.LiuPass

/-! Concrete regularity-bucket and converse-preimage witnesses for Liu–Pass. -/

set_option linter.privateModule false

namespace Cslib.Crypto.LiuPassTests

open Cslib Cslib.Kolmogorov Cslib.Crypto

/-- On the constant map `BitString 3 → Bool`, every input has `fiberLogIndex = 3` and bucket `3`
is all `8` strings. -/
example (x : BitString 3) :
    (fiberLogIndex (fun _ : BitString 3 => false) x).val = 3 ∧
    (regularityBucket (fun _ : BitString 3 => false) ⟨3, by omega⟩).card = 8 := by
  have huniv : regularityBucket (fun _ : BitString 3 => false) ⟨3, by omega⟩ = Finset.univ := by
    ext y
    simp only [mem_regularityBucket, Finset.mem_univ, iff_true, Fin.ext_iff, fiberLogIndex]
    have hcard : Nat.card {x' : BitString 3 // True} = 8 := by simp [Nat.card_eq_fintype_card]
    rw [hcard]; rfl
  refine ⟨congrArg Fin.val ((mem_regularityBucket _ _ _).mp (huniv.symm ▸ Finset.mem_univ x)), ?_⟩
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl

/-- Non-vacuous converse preimage witness on `[true, false, true]` with `t(n) = n + 1`. -/
example :
    ∃ x : List Bool,
      x.length = LiuPassConverse.inputSchedule 3 ∧
      LiuPassConverse.liuPassCore (fun n => n + 1) 3 x =
        LiuPassConverse.targetImage
          (timeBoundedNat (fun n => n + 1) [true, false, true] (timeBounded_ne_top le_rfl))
          [true, false, true] :=
  LiuPassConverse.exists_liuPassCore_eq_targetImage_timeBoundedNat
    (t := fun n => n + 1) (fun _ => le_rfl) (y := [true, false, true]) rfl

/-- Infeasible step budget boundary witness: at `t = 0`, `timeBounded (fun _ => 0) x = ⊤` for every
string `x`, so `timeBoundedNat` cannot be invoked at `t = 0`. -/
example (x : List Bool) : timeBounded (fun _ => 0) x = ⊤ := by
  simp [timeBounded_eq_timeBoundedAt]

end Cslib.Crypto.LiuPassTests
