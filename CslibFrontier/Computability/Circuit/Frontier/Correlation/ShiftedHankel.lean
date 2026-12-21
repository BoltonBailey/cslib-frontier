/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.HankelCut
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ShiftedBlocks
import CslibFrontier.Computability.Circuit.Frontier.Correlation.Circuit
import Mathlib.Tactic.Positivity

/-!
# Correlation with shifted copies of a seeded Hankel form

Group `m * 2 ^ b` data bits into rows of length `2 ^ b`. XOR-shift the columns of
each row by its own `b` visible bits. Compute one Hankel form per column and XOR
the results. All columns use the **same** visible Hankel seed. The suffix has
`m * b + (m + m - 1)` bits for `m * 2 ^ b` data bits, followed by `u` optional padding bits.
The target ignores padding. The circuit can use all of it.

## Main definitions

* `Cslib.Circuits.Frontier.shiftedHankelGrid` indexes the `m * 2 ^ b` data coordinates as a grid.
* `Cslib.Circuits.Frontier.shiftedHankelSeed` splits the visible suffix into row shifts and seed.
* `Cslib.Circuits.Frontier.shiftedHankelMatrix` is the shifted-block quadratic matrix for a suffix.
* `Cslib.Circuits.Frontier.shiftedHankelTarget` is the resulting Boolean target set.

## Main results

* `Cslib.Circuits.Frontier.ncard_bad_shiftedHankel_seeds_le` bounds the loss of rank
  at a fixed cut of the data coordinates.
* `Cslib.Circuits.Frontier.ncard_bad_shiftedHankel_seeds_mul_le` improves the
  row-shift loss for sparse cuts by using a multiplicative tail.
* `Cslib.Circuits.Frontier.abs_correlation_shiftedHankelTarget_le` applies the result
  to circuits, counting the layout width on all coordinates including the suffix.
* `Cslib.Circuits.Frontier.abs_correlation_shiftedHankelTarget_le_of_unread` handles
  circuits ignoring many data positions.
* `Cslib.Circuits.Frontier.abs_correlation_shiftedHankelTarget_le_of_unread_mul` gives
  the multiplicative sparse-cut unread-coordinate bound.
-/

public section
namespace Cslib.Circuits.Frontier
open Matrix Cslib.ForMathlib.Matrix Set

/-- View the data positions as a grid. Columns are little-endian bit strings. -/
@[expose] def shiftedHankelGrid (m b : ℕ) :
    Fin (m * 2 ^ b) ≃ Fin m × BitString b :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (BitString.equivFin b).symm)

/-- Split the visible suffix into one shift per row and a single Hankel seed. -/
@[expose] def shiftedHankelSeed (m b u : ℕ) :
    BitString (m * b + (m + m - 1 + u)) ≃ (Fin m → BitString b) × BitString (m + m - 1 + u) :=
  (Fin.appendEquiv _ _).symm.trans (Equiv.prodCongr
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry _ _ _)) (Equiv.refl _))

/-- The quadratic matrix for one visible suffix. -/
@[expose] def shiftedHankelMatrix (m b u : ℕ) (z : BitString (m * b + (m + m - 1 + u))) :
    Matrix (Fin (m * 2 ^ b)) (Fin (m * 2 ^ b)) (ZMod 2) :=
  let w := shiftedHankelSeed m b u z
  let p := fun a : BitString b => (Equiv.addLeft a).symm
  let M := shiftedBlocks (hankelFormMatrix m (w.2 ∘ Fin.castAdd u)) (p ∘ w.1)
  M.submatrix (shiftedHankelGrid m b) (shiftedHankelGrid m b)

/-- The parity of the column forms after shifting the data rows. -/
@[expose] def shiftedHankelTarget (m b u : ℕ) :
    Set (BitString (m * 2 ^ b + (m * b + (m + m - 1 + u)))) :=
  {v | BitString.quadForm (shiftedHankelMatrix m b u (v ∘ Fin.natAdd (m * 2 ^ b)))
    (v ∘ Fin.castAdd (m * b + (m + m - 1 + u)))}

variable {m b u : ℕ}

private theorem cutRank_relabel {ι κ K : Type*} [Field K]
    (M : Matrix κ κ K) (e : ι ≃ κ) (X : Set ι) :
    (M.submatrix e e + (M.submatrix e e)ᵀ).cutRank X = (M + Mᵀ).cutRank (e '' X) := by
  change ((M + Mᵀ).submatrix e e).cutRank X = _
  rw [cutRank, blockRank_submatrix _ e.injective e.injective, Equiv.image_compl, cutRank]

private theorem ncard_bad_shiftedHankel_of_product (X : Set (Fin (m * 2 ^ b))) (r : ℕ)
    {R : ℝ}
    (hh : ({w : (Fin m → BitString b) × BitString (m + m - 1 + u) |
      let p (a : BitString b) := (Equiv.addLeft a).symm
      let A := shiftedBlocks (hankelFormMatrix m (w.2 ∘ Fin.castAdd u)) (p ∘ w.1)
      (A + Aᵀ).cutRank (shiftedHankelGrid m b '' X) < 2 ^ b * r}.ncard : ℝ) ≤
        Fintype.card ((Fin m → BitString b) × BitString (m + m - 1 + u)) * R) :
    ({z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank X <
      2 ^ b * r}.ncard : ℝ) ≤ (2 : ℝ) ^ (m * b + (m + m - 1 + u)) * R := by
  let e := shiftedHankelGrid m b
  let f := shiftedHankelSeed m b u
  let p (a : BitString b) := (Equiv.addLeft a).symm
  have hi :
      ({z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank X <
        2 ^ b * r}.ncard : ℝ) ≤
        ({w : (Fin m → BitString b) × BitString (m + m - 1 + u) |
          let A := shiftedBlocks (hankelFormMatrix m (w.2 ∘ Fin.castAdd u)) (p ∘ w.1)
          (A + Aᵀ).cutRank (e '' X) < 2 ^ b * r}.ncard : ℝ) := by
    norm_cast
    refine Set.ncard_le_ncard_of_injOn f ?_ f.injective.injOn
    intro z hz
    exact lt_of_eq_of_lt (cutRank_relabel
      (shiftedBlocks (hankelFormMatrix m ((f z).2 ∘ Fin.castAdd u)) (p ∘ (f z).1))
      e X).symm hz
  have hcard : Fintype.card ((Fin m → BitString b) × BitString (m + m - 1 + u)) =
      2 ^ (m * b + (m + m - 1 + u)) := (Fintype.card_congr f).symm.trans BitString.card
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hh
  exact hi.trans hh

private theorem ncard_bad_hankel_ratio_le (u r t : ℕ) (Y : Set (Fin m))
    (hl : r + t ≤ Y.ncard) (hr : Y.ncard ≤ m / 2) :
    let H := fun z : BitString (m + m - 1 + u) => hankelFormMatrix m (z ∘ Fin.castAdd u)
    ({z | (H z + (H z)ᵀ).cutRank Y < r}.ncard : ℝ) ≤
      Fintype.card (BitString (m + m - 1 + u)) * (2 ^ t : ℝ)⁻¹ := by
  intro H
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), BitString.card]
  let B := {z | (hankelFormMatrix m z + (hankelFormMatrix m z)ᵀ).cutRank Y < Y.ncard - t}
  let e := (Fin.appendEquiv (α := Bool) (m + m - 1) u).symm
  have hb : {z | (H z + (H z)ᵀ).cutRank Y < r}.ncard ≤
      (B ×ˢ (univ : Set (BitString u))).ncard := by
    refine ncard_le_ncard_of_injOn e ?_ e.injective.injOn
    intro z hz
    exact ⟨lt_of_lt_of_le hz (Nat.le_sub_of_add_le hl), mem_univ _⟩
  rw [ncard_prod, ncard_univ, Nat.card_eq_fintype_card, BitString.card] at hb
  norm_cast
  refine (Nat.mul_le_mul_right _ hb).trans ?_
  rw [mul_right_comm, pow_add]
  exact Nat.mul_le_mul_right _ (ncard_bad_hankel_seeds_le Y hr t)

/-- Given any cut with both sides of size at least `(r + t + m γ) * 2 ^ b`, bound the
number of seeds giving polar rank below `r * 2 ^ b`. The same seed is reused across
the column forms. -/
theorem ncard_bad_shiftedHankel_seeds_le (X : Set (Fin (m * 2 ^ b))) {γ : ℝ}
    (hγ : 0 ≤ γ) (r t : ℕ)
    (hX : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ X.ncard)
    (hY : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ Xᶜ.ncard) :
    ({z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank X <
      2 ^ b * r}.ncard : ℝ) ≤ (2 : ℝ) ^ (m * b + (m + m - 1 + u)) *
        (2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹)) :=
  ncard_bad_shiftedHankel_of_product X r <| by
    simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      ncard_bad_shiftedBlocks_le
        (fun z : BitString (m + m - 1 + u) => hankelFormMatrix m (z ∘ Fin.castAdd u))
        (fun a : BitString b => (Equiv.addLeft a).symm)
        (fun a => (Equiv.addRight a).bijective) (shiftedHankelGrid m b '' X) hγ r (r + t)
        (by simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat,
          ncard_image_of_injective _ (shiftedHankelGrid m b).injective] using hX)
        (by simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, ← Equiv.image_compl,
          ncard_image_of_injective _ (shiftedHankelGrid m b).injective] using hY)
        (ncard_bad_hankel_ratio_le (m := m) u r t)

/-- Sparse-cut variant of `ncard_bad_shiftedHankel_seeds_le`. If each side has
expected shifted intersection at least twice the `r + t` rows needed by the
Hankel estimate, the row-shift error decays as `exp (-(r + t) / 4)`. -/
theorem ncard_bad_shiftedHankel_seeds_mul_le (X : Set (Fin (m * 2 ^ b))) (r t : ℕ)
    (hX : 2 * (r + t) * 2 ^ b ≤ X.ncard)
    (hY : 2 * (r + t) * 2 ^ b ≤ Xᶜ.ncard) :
    ({z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank X <
      2 ^ b * r}.ncard : ℝ) ≤ (2 : ℝ) ^ (m * b + (m + m - 1 + u)) *
        (2 ^ b * (2 * Real.exp (-(↑(r + t) : ℝ) / 4) + (2 ^ t)⁻¹)) :=
  ncard_bad_shiftedHankel_of_product X r <| by
    simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      ncard_bad_shiftedBlocks_mul_le
        (fun z : BitString (m + m - 1 + u) => hankelFormMatrix m (z ∘ Fin.castAdd u))
        (fun a : BitString b => (Equiv.addLeft a).symm)
        (fun a => (Equiv.addRight a).bijective) (shiftedHankelGrid m b '' X) r (r + t)
        (by simpa only [BitString.card,
          ncard_image_of_injective _ (shiftedHankelGrid m b).injective] using hX)
        (by simpa only [BitString.card, ← Equiv.image_compl,
          ncard_image_of_injective _ (shiftedHankelGrid m b).injective] using hY)
        (ncard_bad_hankel_ratio_le (m := m) u r t)

/-- Membership in the shifted-Hankel target after splitting the data prefix from the visible
seed suffix is the quadratic form selected by that suffix. -/
theorem mem_shiftedHankelTarget_append_iff (x : BitString (m * 2 ^ b))
    (z : BitString (m * b + (m + m - 1 + u))) :
    Fin.append x z ∈ shiftedHankelTarget m b u ↔
      BitString.quadForm (shiftedHankelMatrix m b u z) x :=
    by simp [shiftedHankelTarget, Function.comp_def]

private theorem abs_correlation_shiftedHankelTarget_le_of_dependsOn_unread_aux
    {T : Set (BitString (m * 2 ^ b + (m * b + (m + m - 1 + u))))}
    {R : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))))}
    (hdep : DependsOn (· ∈ T) R)
    {ε E : ℝ} (hε : 0 ≤ ε) (r d : ℕ)
    (hd : d ≤ m * 2 ^ b / 2)
    (hunread : d ≤ (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹'
      R)ᶜ.ncard)
    (hgap : 2 ≤ ε ^ 2 * 2 ^ (2 ^ b * r))
    (hb : ∀ X : Set (Fin (m * 2 ^ b)), X.ncard = d → d ≤ Xᶜ.ncard →
      ({z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank X <
        2 ^ b * r}.ncard : ℝ) ≤ (2 : ℝ) ^ (m * b + (m + m - 1 + u)) * E) :
    |correlation (shiftedHankelTarget m b u) T| ≤ ε + E := by
  obtain ⟨X, hx, he⟩ := exists_subset_card_eq hunread
  have hc : X.ncard + Xᶜ.ncard = m * 2 ^ b := (ncard_add_ncard_compl X).trans (Nat.card_fin _)
  let Q := shiftedHankelMatrix m b u
  let B := {z | (Q z + (Q z)ᵀ).cutRank X < 2 ^ b * r}
  refine (abs_correlation_le_of_append_of_average (shiftedHankelTarget m b u) T B
    (fun _ => 0) (ε := 0) (fun _ => le_rfl) hε (by simp) ?_).trans ?_
  · intro z hz
    simp only [zero_add, mem_shiftedHankelTarget_append_iff]
    apply abs_le_of_sq_le_sq _ hε
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ (Q z + (Q z)ᵀ).cutRank X)
    refine (sq_correlation_quadForm_mul_le_of_dependsOn (Q z) _ (D := X) ?_).trans
      (hgap.trans ?_)
    · intro x y hxy
      exact hdep (eqOn_append_right_of_eqOn_preimage z
        (fun i hi => hxy i (fun hiX => hx hiX hi)))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hz))
        (sq_nonneg _)
  · rw [zero_add]
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity),
      mul_comm (_ : ℝ) ((2 : ℝ) ^ (m * b + (m + m - 1 + u)))]
    simpa [B, Q] using hb X he (by omega)

/-- Multiplicative sparse-cut shifted-Hankel bound for an arbitrary predicate depending
only on `R`. This is the reusable form underlying the circuit-specific unread bound. -/
theorem abs_correlation_shiftedHankelTarget_le_of_dependsOn_unread_mul
    {T : Set (BitString (m * 2 ^ b + (m * b + (m + m - 1 + u))))}
    {R : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))))}
    (hdep : DependsOn (· ∈ T) R) {ε : ℝ} (hε : 0 ≤ ε) (r t d : ℕ)
    (hd : d ≤ m * 2 ^ b / 2)
    (hunread : d ≤ (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹' R)ᶜ.ncard)
    (hsize : (2 * (r + t) : ℝ) * (2 : ℝ) ^ b ≤ d)
    (hgap : 2 ≤ ε ^ 2 * 2 ^ (2 ^ b * r)) :
    |correlation (shiftedHankelTarget m b u) T| ≤
      ε + 2 ^ b * (2 * Real.exp (-(↑(r + t) : ℝ) / 4) + (2 ^ t)⁻¹) :=
  abs_correlation_shiftedHankelTarget_le_of_dependsOn_unread_aux hdep hε r d hd hunread hgap
    fun X he hXc => ncard_bad_shiftedHankel_seeds_mul_le (u := u) X r t
      (by exact_mod_cast he.symm ▸ hsize) (by exact_mod_cast hsize.trans (Nat.cast_le.mpr hXc))

/-- Shifted-Hankel unread-coordinate bound for an arbitrary predicate depending only
on `R`. This separates the analytic estimate from any particular circuit compiler. -/
theorem abs_correlation_shiftedHankelTarget_le_of_dependsOn_unread
    {T : Set (BitString (m * 2 ^ b + (m * b + (m + m - 1 + u))))}
    {R : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))))}
    (hdep : DependsOn (· ∈ T) R)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (r t d : ℕ)
    (hd : d ≤ m * 2 ^ b / 2)
    (hunread : d ≤ (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹' R)ᶜ.ncard)
    (hsize : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ d)
    (hgap : 2 ≤ ε ^ 2 * 2 ^ (2 ^ b * r)) :
    |correlation (shiftedHankelTarget m b u) T| ≤
      ε + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) :=
  abs_correlation_shiftedHankelTarget_le_of_dependsOn_unread_aux hdep hε r d hd hunread hgap
    fun X he hXc => ncard_bad_shiftedHankel_seeds_le (u := u) X hγ r t
      (he.symm ▸ hsize) (hsize.trans (Nat.cast_le.mpr hXc))

/-- Multiplicative sparse-cut version of
`abs_correlation_shiftedHankelTarget_le_of_unread`. If the circuit leaves at least
`2 * (r + t) * 2 ^ b` data positions unread (at most half the data grid), the
row-shift error is exponential in that sparse row count. -/
theorem abs_correlation_shiftedHankelTarget_le_of_unread_mul {σ : Signature}
    (c : Circuit σ (m * 2 ^ b + (m * b + (m + m - 1 + u))) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool)
    {ε : ℝ} (hε : 0 ≤ ε) (r t : ℕ)
    (hsize : 2 * (r + t) * 2 ^ b ≤ m * 2 ^ b / 2)
    (hunread : 2 * (r + t) * 2 ^ b ≤ (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹'
      (Compiler.network c I fun _ => Acc).read)ᶜ.ncard)
    (hgap : 2 ≤ ε ^ 2 * 2 ^ (2 ^ b * r)) :
    |correlation (shiftedHankelTarget m b u) {x | c.eval I x 0 ∈ Acc}| ≤
      ε + 2 ^ b * (2 * Real.exp (-(↑(r + t) : ℝ) / 4) + (2 ^ t)⁻¹) :=
  by
    simpa only [accepted_network_eq_eval] using
      abs_correlation_shiftedHankelTarget_le_of_dependsOn_unread_mul
        (Compiler.network c I fun _ => Acc).dependsOn_read hε r t (2 * (r + t) * 2 ^ b)
          hsize hunread (by exact_mod_cast le_rfl :
            (2 * (r + t) : ℝ) * (2 : ℝ) ^ b ≤ (2 * (r + t) * 2 ^ b : ℕ)) hgap

/-- If the circuit leaves enough data positions unread, use them as one side of
the cut. This needs no bound on the circuit's layout width. -/
theorem abs_correlation_shiftedHankelTarget_le_of_unread {σ : Signature}
    (c : Circuit σ (m * 2 ^ b + (m * b + (m + m - 1 + u))) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (r t d : ℕ)
    (hd : d ≤ m * 2 ^ b / 2)
    (hunread : d ≤ (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹'
      (Compiler.network c I fun _ => Acc).read)ᶜ.ncard)
    (hsize : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ d)
    (hgap : 2 ≤ ε ^ 2 * 2 ^ (2 ^ b * r)) :
    |correlation (shiftedHankelTarget m b u) {x | c.eval I x 0 ∈ Acc}| ≤
      ε + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) :=
  by
    simpa only [accepted_network_eq_eval] using
      abs_correlation_shiftedHankelTarget_le_of_dependsOn_unread
        (Compiler.network c I fun _ => Acc).dependsOn_read hγ hε r t d hd hunread hsize hgap

/-- A layout bound with `m * b + (m + m - 1 + u)` visible suffix bits.
The layout of the full circuit is chosen before the seed is fixed. -/
theorem abs_correlation_shiftedHankelTarget_le {σ : Signature}
    (c : Circuit σ (m * 2 ^ b + (m * b + (m + m - 1 + u))) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool) (π : Layout (Compiler.Vertex c))
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (r t : ℕ)
    (hsize : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ (↑(m * 2 ^ b / 2 : ℕ) : ℝ))
    (hgap : 2 * (2 : ℝ) ^ (Compiler.graph c).width π ≤ ε ^ 2 * 2 ^ (2 ^ b * r)) :
    |correlation (shiftedHankelTarget m b u) {x | c.eval I x 0 ∈ Acc}| ≤
      ε + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) := by
  let k := m * b + (m + m - 1 + u)
  let D : ℝ := 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹)
  have hb (X : Set (Fin (m * 2 ^ b))) (hx : X.ncard = m * 2 ^ b / 2) :
      {z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank X <
        2 ^ b * r}.ncard ≤ ⌊(2 : ℝ) ^ k * D⌋₊ := by
    have hc : X.ncard + Xᶜ.ncard = m * 2 ^ b :=
      (ncard_add_ncard_compl X).trans (Nat.card_fin _)
    apply Nat.le_floor
    exact ncard_bad_shiftedHankel_seeds_le (u := u) X hγ r t (hx.symm ▸ hsize)
      (hsize.trans (Nat.cast_le.mpr (by omega)))
  refine (abs_correlation_le_of_seededLayout c I Acc π _ _ mem_shiftedHankelTarget_append_iff
    (Nat.div_le_self _ _) hb hε hgap).trans (add_le_add le_rfl ?_)
  change _ / (2 : ℝ) ^ k ≤ D
  rw [div_le_iff₀ (by positivity), mul_comm D]
  exact Nat.floor_le (by unfold D; positivity)

end Cslib.Circuits.Frontier
