/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-projecting random restriction space and switching-lemma depth bounds

Defines the finite per-block sample space `BlockSample k` (cardinality `(k + 1) * 2 ^ (k + 1)`,
`card_blockSample`), the induced block-projecting partial assignment `blockRestrict`, the uniform
probability `blockProb` on `V → BlockSample k`, and the switching-lemma decision-tree depth
bounds `xorHeight` / `xorHeightConst` (`xorHeight_le`).

## Main definitions

* `Cslib.Logic.PL.ResKHierarchy.BlockSample`, `Cslib.Logic.PL.ResKHierarchy.blockRestrict`,
  `Cslib.Logic.PL.ResKHierarchy.blockProb`: block-projecting random restriction space and uniform
  probability measure.
* `Cslib.Logic.PL.ResKHierarchy.xorHeight`, `Cslib.Logic.PL.ResKHierarchy.xorHeightConst`: depth
  bounds for the block-projecting covering-number switching lemma.

## Main results

* `Cslib.Logic.PL.ResKHierarchy.card_blockSample`: exact cardinality of `BlockSample k`.
* `Cslib.Logic.PL.ResKHierarchy.xorHeight_le`: linear-in-`b` bound
  `xorHeight k k b ≤ b * xorHeightConst k`.
-/

public section

namespace Cslib.Logic.PL

namespace ResKHierarchy

open Cslib.BitString

/-- One block's sample in the block-projecting restriction distribution: a free coordinate
`freeCoord : Fin (k + 1)` and random bits `bits : Fin (k + 1) → Bool` for all fixed coordinates. -/
@[ext]
structure BlockSample (k : ℕ) where
  /-- The unique coordinate left free in the block. -/
  freeCoord : Fin (k + 1)
  /-- Random bit values for the remaining `k` fixed coordinates in the block. -/
  bits : Fin (k + 1) → Bool

instance (k : ℕ) : Fintype (BlockSample k) :=
  Fintype.ofEquiv (Fin (k + 1) × (Fin (k + 1) → Bool))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.freeCoord, s.bits)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance (k : ℕ) : Nonempty (BlockSample k) :=
  ⟨⟨⟨0, Nat.succ_pos k⟩, fun _ => false⟩⟩

/-- Cardinality of the block-sample space `BlockSample k`. -/
theorem card_blockSample (k : ℕ) :
    Fintype.card (BlockSample k) = (k + 1) * 2 ^ (k + 1) := by
  have heq : Fintype.card (BlockSample k) = Fintype.card (Fin (k + 1) × (Fin (k + 1) → Bool)) :=
    Fintype.card_congr
      { toFun := fun s => (s.freeCoord, s.bits)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simp [heq]

/-- The block-projecting partial assignment induced by `ω : V → BlockSample k`: in each block `v`,
coordinate `(ω v).freeCoord` stays free (`none`) and every other coordinate `r ≠ (ω v).freeCoord`
is fixed to `some ((ω v).bits r)`. -/
@[expose] def blockRestrict {V : Type*} {k : ℕ} (ω : V → BlockSample k) :
    PartialAssignment (V × Fin (k + 1)) :=
  fun p => if p.2 = (ω p.1).freeCoord then none else some ((ω p.1).bits p.2)

/-- Uniform probability over the finite product space `V → BlockSample k`. -/
@[expose] noncomputable def blockProb {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : (V → BlockSample k) → Prop) : ℝ :=
  ((Probability.PMF.uniformOfFintype (V → BlockSample k)).toOuterMeasure {ω | P ω}).toReal

/-- Decision-tree depth bound in the block-projecting covering-number switching lemma. -/
@[expose] def xorHeight (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, b =>
    let c := (j + 1) * b * (2 * (k + 1)) ^ (j + 1)
    c + xorHeight k j (b + (k + 1) * c)

/-- Explicit constant factor `C_k` such that `xorHeight k k b ≤ b * xorHeightConst k`. -/
@[expose] def xorHeightConst (k : ℕ) : ℕ :=
  (k + 2) ^ (2 * k) * (2 * (k + 1)) ^ (k * (k + 1) / 2)

private lemma add_xorHeight_le (k : ℕ) :
    ∀ j ≤ k, ∀ b : ℕ,
      b + xorHeight k j b ≤ b * (k + 2) ^ (2 * j) * (2 * (k + 1)) ^ (j * (j + 1) / 2)
  | 0, _, b => by simp [xorHeight]
  | j + 1, hj, b => by
    simp only [xorHeight]
    let c := (j + 1) * b * (2 * (k + 1)) ^ (j + 1)
    have hstep : b + (k + 1) * c ≤ b * (k + 2) ^ 2 * (2 * (k + 1)) ^ (j + 1) := by
      have hb := Nat.le_mul_of_pos_right b (Nat.one_le_pow (j + 1) (2 * (k + 1)) (by omega))
      have hcoef : 1 + (k + 1) * (j + 1) ≤ (k + 2) ^ 2 := by nlinarith
      simp only [c]
      calc b + (k + 1) * ((j + 1) * b * (2 * (k + 1)) ^ (j + 1))
          ≤ (1 + (k + 1) * (j + 1)) * (b * (2 * (k + 1)) ^ (j + 1)) := by linarith
        _ ≤ (k + 2) ^ 2 * (b * (2 * (k + 1)) ^ (j + 1)) := Nat.mul_le_mul_right _ hcoef
        _ = b * (k + 2) ^ 2 * (2 * (k + 1)) ^ (j + 1) := by ring
    have htri : j * (j + 1) / 2 + (j + 1) = (j + 1) * (j + 2) / 2 := by
      rw [← Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      congr 1
      ring
    calc b + (c + xorHeight k j (b + (k + 1) * c))
        ≤ (b + (k + 1) * c) + xorHeight k j (b + (k + 1) * c) := by
          nlinarith [Nat.le_mul_of_pos_left c (Nat.succ_pos k)]
      _ ≤ (b + (k + 1) * c) * (k + 2) ^ (2 * j) * (2 * (k + 1)) ^ (j * (j + 1) / 2) :=
          add_xorHeight_le k j (by omega) (b + (k + 1) * c)
      _ ≤ (b * (k + 2) ^ 2 * (2 * (k + 1)) ^ (j + 1)) * (k + 2) ^ (2 * j) *
            (2 * (k + 1)) ^ (j * (j + 1) / 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstep)
      _ = b * (k + 2) ^ (2 * (j + 1)) * (2 * (k + 1)) ^ ((j + 1) * (j + 2) / 2) := by
          rw [← htri, show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, pow_add]
          ring

/-- Explicit linear-in-`b` upper bound on `xorHeight k k b`. -/
theorem xorHeight_le (k b : ℕ) : xorHeight k k b ≤ b * xorHeightConst k := by
  have h := (Nat.le_add_left _ _).trans (add_xorHeight_le k k le_rfl b)
  simpa [xorHeightConst, mul_assoc] using h

end ResKHierarchy

end Cslib.Logic.PL
