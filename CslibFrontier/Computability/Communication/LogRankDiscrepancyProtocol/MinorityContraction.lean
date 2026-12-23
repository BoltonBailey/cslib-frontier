/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.LogRankUpperBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.BasisZeroing
import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.GaussianRounding
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minority-Density Contraction, Lovett-Style Compilation, and `ZMod 2` Refutation

This module formalizes the combinatorial minority-density contraction framework over any field `K`
and its asymptotic refutation in positive characteristic (`ZMod 2`):

1. **Minority count and contraction predicate** (`minorityCount`, `SubmatrixMinorityContraction`):
   records submatrix-hereditary `(c - 1) / c` minority-density contraction at density loss
   `2 ^ (-ψ r)` above the `1 / (4 * (r + 1))` basis-zeroing threshold.
2. **Iterated contraction to monochromatic rectangles and protocols**
   (`submatrixMonoDensity_of_minorityContraction`,
   `ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction`): iterates
   `(c - 1) * ⌈log₂(2 (r + 1))⌉` contraction steps using the pure-`ℕ` Bernoulli inequality
   `2 * k ^ k ≤ (k + 1) ^ k`, applies basis-zeroing to reach `SubmatrixMonoDensity`, and compiles
   `ψ r = C * √r` via Nisan–Wigderson rank-halving (after [Lovett2016, §2]).
3. **Positive-characteristic refutation** (`rank_communicationMatrix_zmod_two_dotProduct_le`,
   `not_forall_submatrixMinorityContraction_zmod_two`): shows that `IP_n` on `BitString n` has
   `𝔽₂`-rank at most `n` yet requires `Ω(n)` communication, refuting universal `O(√r)` minority
   contraction over `ZMod 2`.

## Implementation notes

* All contraction inequalities in `SubmatrixMinorityContraction` and the Bernoulli iteration are
  stated division-free in `ℕ` so zero-rank and degenerate submatrices need no special-casing.
* `submatrixMonoDensity_of_minorityContraction` delegates the final almost-monochromatic rectangle
  extraction to `exists_monochromatic_subrectangle_of_almost_monochromatic` in `BasisZeroing`.
* The unconditional real discharge `SubmatrixMinorityContraction ℝ f 2 (fun r => 117 * √r)` lives
  in `CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.GaussianRounding`.

## Main definitions

* `Cslib.Communication.minorityCount`: minimum of `false`- and `true`-entry counts on `S × T`.
* `Cslib.Communication.SubmatrixMinorityContraction`: submatrix-hereditary `(c - 1) / c`
  minority-density contraction over a field `K`.

## Main results

* `Cslib.Communication.submatrixMonoDensity_of_minorityContraction`
* `Cslib.Communication.ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction`
* `Cslib.Communication.rank_communicationMatrix_zmod_two_dotProduct_le`
* `Cslib.Communication.not_forall_submatrixMinorityContraction_zmod_two`
* `Cslib.Communication.submatrixMinorityContraction_real`

## References

* [S. Lovett, *Communication is Bounded by Root of Rank*][Lovett2016]
* [B. Sudakov and I. Tomon, *Matrix Discrepancy and the Log-Rank Conjecture*][SudakovTomon2025]
-/

public section

namespace Cslib.Communication

open Finset BitString
open scoped Matrix

/-! ### Minority counts and submatrix contraction -/

section MinorityContraction

/-- The minority-color count of `f` on a rectangle `S × T`: the smaller of the number of `false`
entries and the number of `true` entries in `S × T`. -/
@[expose] def minorityCount {X Y : Type*} (f : X → Y → Bool)
    (S : Finset X) (T : Finset Y) : ℕ :=
  min #((S ×ˢ T).filter fun q => f q.1 q.2 = false)
      #((S ×ˢ T).filter fun q => f q.1 q.2 = true)

/-- Submatrix-hereditary `(c - 1) / c` minority-density contraction over a field `K`: every
nonempty submatrix `S × T` above the `1 / (4 * (r + 1))` basis-zeroing threshold admits a
nonempty subrectangle `A × B ⊆ S × T` of density at least `2 ^ (-ψ r)` whose minority density
contracts by at least `(c - 1) / c` (expressed division-free in `ℕ`). -/
@[expose] def SubmatrixMinorityContraction (K : Type*) [Field K] {X Y : Type*}
    (f : X → Y → Bool) (c : ℕ) (ψ : ℕ → ℕ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
    #S * #T <
        4 * ((communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank + 1) *
          minorityCount f S T →
    ∃ (A : Finset X) (B : Finset Y),
      A ⊆ S ∧ B ⊆ T ∧ A.Nonempty ∧ B.Nonempty ∧
      #S * #T ≤
        #A * #B * 2 ^ ψ (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank ∧
      c * minorityCount f A B * (#S * #T) ≤ (c - 1) * minorityCount f S T * (#A * #B)

/-- The minority count on `S × T` is at most half the area `#S * #T`. -/
private theorem two_mul_minorityCount_le {X Y : Type*} (f : X → Y → Bool)
    (S : Finset X) (T : Finset Y) :
    2 * minorityCount f S T ≤ #S * #T := by
  have hsum := card_filter_false_add_card_filter_true f S T
  unfold minorityCount
  omega

/-- Iterated minority-density contraction on submatrices of `S₀ × T₀`. -/
private theorem exists_iter_minorityContraction (K : Type*) [Field K] {X Y : Type*}
    (f : X → Y → Bool) {c : ℕ} (ψ : ℕ → ℕ) (hψ : Monotone ψ)
    (hcon : SubmatrixMinorityContraction K f c ψ)
    (S₀ : Finset X) (T₀ : Finset Y) :
    ∀ (t : ℕ) (S : Finset X) (T : Finset Y),
      S ⊆ S₀ → T ⊆ T₀ → S.Nonempty → T.Nonempty →
      ∃ (A : Finset X) (B : Finset Y),
        A ⊆ S ∧ B ⊆ T ∧ A.Nonempty ∧ B.Nonempty ∧
        #S * #T ≤
          #A * #B *
            2 ^ (t * ψ (communicationMatrix K fun (x : S₀) (y : T₀) => f x.val y.val).rank) ∧
        (4 * ((communicationMatrix K fun (x : A) (y : B) => f x.val y.val).rank + 1) *
            minorityCount f A B ≤ #A * #B ∨
          c ^ t * minorityCount f A B * (#S * #T) ≤
            (c - 1) ^ t * minorityCount f S T * (#A * #B)) := by
  set R := (communicationMatrix K fun (x : S₀) (y : T₀) => f x.val y.val).rank
  intro t
  induction t with
  | zero =>
    intro S T _ _ hSne hTne
    exact ⟨S, T, Subset.rfl, Subset.rfl, hSne, hTne, by simp, Or.inr (by simp)⟩
  | succ t ih =>
    intro S T hSS₀ hTT₀ hSne hTne
    set r := (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank
    by_cases hlow : 4 * (r + 1) * minorityCount f S T ≤ #S * #T
    · refine ⟨S, T, Subset.rfl, Subset.rfl, hSne, hTne, ?_, Or.inl hlow⟩
      exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num))
    · have hgt : #S * #T < 4 * (r + 1) * minorityCount f S T := not_le.mp hlow
      obtain ⟨A₁, B₁, hA₁S, hB₁T, hA₁ne, hB₁ne, harea₁, hdec₁⟩ := hcon S T hSne hTne hgt
      have hr_le_R : r ≤ R := by
        have hsub : (communicationMatrix K fun (x : S) (y : T) => f x.val y.val) =
            (communicationMatrix K fun (x : S₀) (y : T₀) => f x.val y.val).submatrix
              (fun x => ⟨x.val, hSS₀ x.property⟩) (fun y => ⟨y.val, hTT₀ y.property⟩) := rfl
        change (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank ≤ R
        rw [hsub]
        exact Matrix.rank_submatrix_le_of_finite_width _ _ _
      have harea₁' : #S * #T ≤ #A₁ * #B₁ * 2 ^ ψ R :=
        harea₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hψ hr_le_R)))
      obtain ⟨A, B, hAA₁, hBB₁, hAne, hBne, harea₂, hor⟩ :=
        ih A₁ B₁ (hA₁S.trans hSS₀) (hB₁T.trans hTT₀) hA₁ne hB₁ne
      refine ⟨A, B, hAA₁.trans hA₁S, hBB₁.trans hB₁T, hAne, hBne, ?_, ?_⟩
      · calc
          #S * #T ≤ #A₁ * #B₁ * 2 ^ ψ R := harea₁'
          _ ≤ (#A * #B * 2 ^ (t * ψ R)) * 2 ^ ψ R := Nat.mul_le_mul_right _ harea₂
          _ = #A * #B * (2 ^ (t * ψ R) * 2 ^ ψ R) := by ring
          _ = #A * #B * 2 ^ ((t + 1) * ψ R) := by rw [← pow_add, ← Nat.succ_mul]
      · rcases hor with hbase | hdec₂
        · exact Or.inl hbase
        · right
          have hA₁B₁_pos : 0 < #A₁ * #B₁ :=
            Nat.mul_pos (Finset.card_pos.mpr hA₁ne) (Finset.card_pos.mpr hB₁ne)
          have hprod : c ^ (t + 1) * minorityCount f A B * (#S * #T) * (#A₁ * #B₁) ≤
              (c - 1) ^ (t + 1) * minorityCount f S T * (#A * #B) * (#A₁ * #B₁) := by
            calc
              c ^ (t + 1) * minorityCount f A B * (#S * #T) * (#A₁ * #B₁)
                  = (c ^ t * minorityCount f A B * (#A₁ * #B₁)) * (c * (#S * #T)) := by
                      rw [pow_succ]
                      ring
              _ ≤ ((c - 1) ^ t * minorityCount f A₁ B₁ * (#A * #B)) * (c * (#S * #T)) :=
                    Nat.mul_le_mul_right _ hdec₂
              _ = (c - 1) ^ t * (c * minorityCount f A₁ B₁ * (#S * #T)) * (#A * #B) := by ring
              _ ≤ (c - 1) ^ t * ((c - 1) * minorityCount f S T * (#A₁ * #B₁)) * (#A * #B) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdec₁)
              _ = (c - 1) ^ (t + 1) * minorityCount f S T * (#A * #B) * (#A₁ * #B₁) := by
                    rw [pow_succ]
                    ring
          exact Nat.le_of_mul_le_mul_right hprod hA₁B₁_pos

variable (K : Type*) [Field K] {X Y : Type*}

/-- **Iterated minority-density contraction to monochromatic rectangles** over any field `K`:
for any `c ≥ 2` and monotone `ψ`, iterating `SubmatrixMinorityContraction K f c ψ` at most
`(c - 1) * ⌈log₂(2 (r + 1))⌉` times reaches the basis-zeroing threshold and produces
`SubmatrixMonoDensity K f (fun r => (c - 1) * Nat.clog 2 (2 * (r + 1)) * ψ r + 2)`. -/
theorem submatrixMonoDensity_of_minorityContraction
    (f : X → Y → Bool) {c : ℕ} (hc : 2 ≤ c)
    (ψ : ℕ → ℕ) (hψ : Monotone ψ)
    (hcon : SubmatrixMinorityContraction K f c ψ) :
    SubmatrixMonoDensity K f
      (fun r => (c - 1) * Nat.clog 2 (2 * (r + 1)) * ψ r + 2) := by
  classical
  intro S₀ T₀ hS₀ hT₀
  set R := (communicationMatrix K fun (x : S₀) (y : T₀) => f x.val y.val).rank
  set m := Nat.clog 2 (2 * (R + 1))
  set t := (c - 1) * m
  -- Phase 1: Iterate contraction `t = (c - 1) * ⌈log₂(2 (R + 1))⌉` times to reach the
  -- `1 / (4 * (r + 1))` basis-zeroing threshold.
  obtain ⟨A, B, hAS₀, hBT₀, _, _, harea, hor⟩ :=
    exists_iter_minorityContraction K f ψ hψ hcon S₀ T₀ t S₀ T₀ Subset.rfl Subset.rfl hS₀ hT₀
  have hlow : 4 * ((communicationMatrix K fun (x : A) (y : B) => f x.val y.val).rank + 1) *
      minorityCount f A B ≤ #A * #B := by
    rcases hor with hbase | hdec
    · exact hbase
    · have hr_le_R : (communicationMatrix K fun (x : A) (y : B) => f x.val y.val).rank ≤ R := by
        have hsub : (communicationMatrix K fun (x : A) (y : B) => f x.val y.val) =
            (communicationMatrix K fun (x : S₀) (y : T₀) => f x.val y.val).submatrix
              (fun x => ⟨x.val, hAS₀ x.property⟩) (fun y => ⟨y.val, hBT₀ y.property⟩) := rfl
        exact hsub ▸ Matrix.rank_submatrix_le_of_finite_width _ _ _
      have hpow_step : 2 * (c - 1) ^ (c - 1) ≤ c ^ (c - 1) := by
        have hbern := pow_add_mul_le_add_pow (a := c - 1) (b := 1) (Nat.zero_le _) (Nat.zero_le _)
          (c - 1)
        have hpow_eq : (c - 1) * (c - 1) ^ (c - 1 - 1) = (c - 1) ^ (c - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ c - 1)]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ c), mul_one, Nat.cast_id, hpow_eq] at hbern
        omega
      have hpow_m : 2 ^ m * (c - 1) ^ t ≤ c ^ t := by
        calc
          2 ^ m * (c - 1) ^ t = (2 * (c - 1) ^ (c - 1)) ^ m := by rw [mul_pow, ← pow_mul]
          _ ≤ (c ^ (c - 1)) ^ m := Nat.pow_le_pow_left hpow_step m
          _ = c ^ t := by rw [← pow_mul]
      have h2m : 2 * (R + 1) ≤ 2 ^ m := Nat.le_pow_clog one_lt_two (2 * (R + 1))
      have hhalf := two_mul_minorityCount_le f S₀ T₀
      have hpos : 0 < (c - 1) ^ t * (#S₀ * #T₀) :=
        Nat.mul_pos (Nat.pow_pos (by omega))
          (Nat.mul_pos (Finset.card_pos.mpr hS₀) (Finset.card_pos.mpr hT₀))
      have hmul : 4 * (R + 1) * minorityCount f A B * ((c - 1) ^ t * (#S₀ * #T₀)) ≤
          (#A * #B) * ((c - 1) ^ t * (#S₀ * #T₀)) := by
        calc
          4 * (R + 1) * minorityCount f A B * ((c - 1) ^ t * (#S₀ * #T₀))
              = 2 * (2 * (R + 1)) * (c - 1) ^ t * (minorityCount f A B * (#S₀ * #T₀)) := by ring
          _ ≤ 2 * 2 ^ m * (c - 1) ^ t * (minorityCount f A B * (#S₀ * #T₀)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2m))
          _ = 2 * (2 ^ m * (c - 1) ^ t) * (minorityCount f A B * (#S₀ * #T₀)) := by ring
          _ ≤ 2 * c ^ t * (minorityCount f A B * (#S₀ * #T₀)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpow_m)
          _ = 2 * (c ^ t * minorityCount f A B * (#S₀ * #T₀)) := by ring
          _ ≤ 2 * ((c - 1) ^ t * minorityCount f S₀ T₀ * (#A * #B)) :=
              Nat.mul_le_mul_left 2 hdec
          _ = (2 * minorityCount f S₀ T₀) * ((c - 1) ^ t * (#A * #B)) := by ring
          _ ≤ (#S₀ * #T₀) * ((c - 1) ^ t * (#A * #B)) := Nat.mul_le_mul_right _ hhalf
          _ = (#A * #B) * ((c - 1) ^ t * (#S₀ * #T₀)) := by ring
      have hR_bound : 4 * (R + 1) * minorityCount f A B ≤ #A * #B :=
        Nat.le_of_mul_le_mul_right hmul hpos
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hr_le_R 1))).trans
        hR_bound
  -- Phase 2: Pick the majority color `b` on `A × B` and apply subrectangle basis-zeroing.
  let nF := #((A ×ˢ B).filter fun q => f q.1 q.2 = false)
  let nT := #((A ×ˢ B).filter fun q => f q.1 q.2 = true)
  let b : Bool := decide (nF ≤ nT)
  have herr_eq : #((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) = minorityCount f A B := by
    by_cases hle : nF ≤ nT
    · have hb : b = true := by simp [b, hle]
      have hfilt : (A ×ˢ B).filter (fun q => f q.1 q.2 ≠ b) =
          (A ×ˢ B).filter fun q => f q.1 q.2 = false := by
        ext q
        simp only [Finset.mem_filter, hb]
        cases f q.1 q.2 <;> simp
      rw [hfilt, minorityCount, min_eq_left hle]
    · have hb : b = false := by simp [b, hle]
      have hfilt : (A ×ˢ B).filter (fun q => f q.1 q.2 ≠ b) =
          (A ×ˢ B).filter fun q => f q.1 q.2 = true := by
        ext q
        simp only [Finset.mem_filter, hb]
        cases f q.1 q.2 <;> simp
      rw [hfilt, minorityCount, min_eq_right (le_of_not_ge hle)]
  have herr : 4 * ((communicationMatrix K fun (x : A) (y : B) => f x.val y.val).rank + 1) *
      #((A ×ˢ B).filter fun q => f q.1 q.2 ≠ b) ≤ #A * #B := by
    rw [herr_eq]
    exact hlow
  obtain ⟨A_out, B_out, hA_sub, hB_sub, hmono', hA_card, hB_card⟩ :=
    exists_monochromatic_subrectangle_of_almost_monochromatic K f A B b herr
  refine ⟨A_out, B_out, b, hA_sub.trans hAS₀, hB_sub.trans hBT₀, hmono', ?_⟩
  rw [pow_add]
  have hAB_le : #A * #B ≤ #A_out * #B_out * 2 ^ 2 := by
    calc
      #A * #B ≤ (2 * #A_out) * (2 * #B_out) := Nat.mul_le_mul hA_card hB_card
      _ = #A_out * #B_out * 2 ^ 2 := by ring
  calc
    #S₀ * #T₀ ≤ #A * #B * 2 ^ (t * ψ R) := harea
    _ ≤ (#A_out * #B_out * 2 ^ 2) * 2 ^ (t * ψ R) := Nat.mul_le_mul_right _ hAB_le
    _ = #A_out * #B_out * (2 ^ (t * ψ R) * 2 ^ 2) := by ring

/-- **Combinatorial outer-loop and Nisan–Wigderson compilation step for `√r`-cost minority
contraction** (a step after [Lovett2016, §2], not an unconditional all-field `O(√r · log r)`
bound): over any field `K`, if a caller supplies `SubmatrixMinorityContraction K f c (fun r =>
C * Nat.sqrt r)` (`c ≥ 2`), iterating `(c - 1) * ⌈log₂(2 (r + 1))⌉` contractions followed by
basis-zeroing and geometric rank-halving yields
`D(f) ≤ 24 * ((c - 1) * C + 3) * Nat.sqrt r * (Nat.clog 2 (2 * (r + 1)) + 1)`.
Note that [Lovett2016, Theorem 1.1] holds strictly over `ℝ` (where
`submatrixMinorityContraction_real` discharges the premise non-circularly from a single Sheppard
Gaussian hyperplane-rounding step, while `LogRankUpperBound.ecomplexityFun_le_sqrt_rank` already
proves the stronger unconditional `8000 * √r` bound of [SudakovTomon2025]); over positive
characteristic (`ZMod 2`), this hypothesis is asymptotically false on `IP_n`
(`not_forall_submatrixMinorityContraction_zmod_two`). -/
theorem ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction
    [Finite X] [Finite Y] (f : X → Y → Bool)
    {c : ℕ} (hc : 2 ≤ c) (C : ℕ)
    (hcon : SubmatrixMinorityContraction K f c (fun r => C * Nat.sqrt r)) :
    Protocol.ecomplexityFun f ≤
      ((24 * ((c - 1) * C + 3) * Nat.sqrt (communicationMatrix K f).rank *
        (Nat.clog 2 (2 * ((communicationMatrix K f).rank + 1)) + 1) : ℕ) : ℕ∞) := by
  let ψ : ℕ → ℕ := fun r => C * Nat.sqrt r
  have hψ : Monotone ψ := fun _ _ h => Nat.mul_le_mul_left C (Nat.sqrt_le_sqrt h)
  have hmono := submatrixMonoDensity_of_minorityContraction K f hc ψ hψ hcon
  let Φ : ℕ → ℕ := fun r => (c - 1) * Nat.clog 2 (2 * (r + 1)) * ψ r + 2
  have hΦ : Monotone Φ := fun _ _ hr =>
    Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))) (hψ hr)) 2
  let M : ℕ := (c - 1) * C + 3
  let L : ℕ → ℕ := fun r => Nat.clog 2 (2 * (r + 1)) + 1
  have hL_mono : Monotone L := fun _ _ h =>
    Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
  let d : ℕ → ℕ := fun r => Nat.floor (12 * (M : ℝ) * √(r : ℝ) * (L r : ℝ))
  -- Phase 1: Verify base case `2 ≤ d 1` and the rank-halving recurrence for `d`.
  have hd1 : 2 ≤ d 1 := by
    refine Nat.le_floor ?_
    have hM3 : 3 ≤ M := Nat.le_add_left 3 ((c - 1) * C)
    have hL1 : 1 ≤ L 1 := Nat.le_add_left 1 (Nat.clog 2 (2 * (1 + 1)))
    rw [Nat.cast_one, Real.sqrt_one]
    cast_nlinarith
  have hd : ∀ r ≥ 2, 2 * (Φ r + Nat.clog 2 r + 2) + d ((r + 1) / 2) ≤ d r := by
    intro r hr
    refine Nat.le_floor ?_
    have hsqrt_le : (Nat.sqrt r : ℝ) ≤ √(r : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact_mod_cast Nat.sqrt_le r
    have h1_le_sqrt : (1 : ℝ) ≤ √(r : ℝ) :=
      Real.le_sqrt_of_sq_le (by simpa using (Nat.cast_le (α := ℝ)).mpr (by omega : 1 ≤ r))
    have hclog_le_L : (Nat.clog 2 r : ℝ) ≤ (L r : ℝ) :=
      Nat.cast_le.mpr ((Nat.clog_mono_right 2 (by omega)).trans (Nat.le_succ _))
    have hclog2_le_L : (Nat.clog 2 (2 * (r + 1)) : ℝ) ≤ (L r : ℝ) :=
      Nat.cast_le.mpr (Nat.le_succ _)
    have hL_ge3 : (3 : ℝ) ≤ (L r : ℝ) := by
      have h4 : 2 ≤ Nat.clog 2 (2 * (r + 1)) :=
        (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega : 2 ^ 1 < 2 * (r + 1))
      exact_mod_cast Nat.add_le_add_right h4 1
    have hΦ_le : ((Φ r + Nat.clog 2 r + 2 : ℕ) : ℝ) ≤ (M : ℝ) * √(r : ℝ) * (L r : ℝ) := by
      have hprod : (Nat.clog 2 (2 * (r + 1)) : ℝ) * (Nat.sqrt r : ℝ) ≤ √(r : ℝ) * (L r : ℝ) := by
        have hm := mul_le_mul hclog2_le_L hsqrt_le (Nat.cast_nonneg _) (by positivity)
        linarith
      have h1 : (((c - 1) * Nat.clog 2 (2 * (r + 1)) * (C * Nat.sqrt r) : ℕ) : ℝ) ≤
          (((c - 1) * C : ℕ) : ℝ) * √(r : ℝ) * (L r : ℝ) := by
        push_cast
        have hcC : (0 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) * (C : ℝ) := by positivity
        nlinarith
      have h2 : (Nat.clog 2 r : ℝ) ≤ √(r : ℝ) * (L r : ℝ) := by nlinarith
      have h3 : (4 : ℝ) ≤ 2 * √(r : ℝ) * (L r : ℝ) := by nlinarith
      have hM_eq : (M : ℝ) = (((c - 1) * C : ℕ) : ℝ) + 3 := by
        simp only [M]
        push_cast
        ring
      have hΦ_eq : ((Φ r + Nat.clog 2 r + 2 : ℕ) : ℝ) =
          (((c - 1) * Nat.clog 2 (2 * (r + 1)) * (C * Nat.sqrt r) : ℕ) : ℝ) +
            (Nat.clog 2 r : ℝ) + 4 := by
        simp only [Φ, ψ]
        push_cast
        ring
      rw [hΦ_eq, hM_eq]
      nlinarith
    have hhalf : √((((r + 1) / 2 : ℕ) : ℝ)) ≤ (5 / 6 : ℝ) * √(r : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hnat : 36 * ((r + 1) / 2) ≤ 25 * r := by omega
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
      cast_linarith
    have hL_half : (L ((r + 1) / 2) : ℝ) ≤ (L r : ℝ) := Nat.cast_le.mpr (hL_mono (by omega))
    have hfloor : (d ((r + 1) / 2) : ℝ) ≤
        12 * (M : ℝ) * √((((r + 1) / 2 : ℕ) : ℝ)) * (L ((r + 1) / 2) : ℝ) :=
      Nat.floor_le (by positivity)
    have hd_half : (d ((r + 1) / 2) : ℝ) ≤ 10 * (M : ℝ) * √(r : ℝ) * (L r : ℝ) := by
      have h1 : √((((r + 1) / 2 : ℕ) : ℝ)) * (L ((r + 1) / 2) : ℝ) ≤
          (5 / 6 : ℝ) * √(r : ℝ) * (L r : ℝ) :=
        mul_le_mul hhalf hL_half (Nat.cast_nonneg _) (by positivity)
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      nlinarith
    cast_linarith
  -- Phase 2: Compile via the NW recurrence and round `√r ≤ 2 * Nat.sqrt r`.
  have hmain := ecomplexityFun_le_of_submatrixMonoDensity_rec K f Φ hΦ d hd1 hd hmono
    (communicationMatrix K f).rank le_rfl
  refine hmain.trans ?_
  set r := (communicationMatrix K f).rank
  have hle : d r ≤ 24 * M * Nat.sqrt r * L r := by
    by_cases hr0 : r = 0
    · simp [d, hr0]
    · have hs1 : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hr0)
      have hsqrt_le : √(r : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := by
        have h1 : r ≤ 4 * (Nat.sqrt r) ^ 2 := by nlinarith [Nat.lt_succ_sqrt' r]
        have hreal : (r : ℝ) ≤ (2 * (Nat.sqrt r : ℝ)) ^ 2 := by
          cast_linarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩
      have hfloor : (d r : ℝ) ≤ 12 * (M : ℝ) * √(r : ℝ) * (L r : ℝ) :=
        Nat.floor_le (by positivity)
      have hreal : (d r : ℝ) ≤ ((24 * M * Nat.sqrt r * L r : ℕ) : ℝ) := by
        push_cast
        have hML : (0 : ℝ) ≤ (M : ℝ) * (L r : ℝ) := by positivity
        nlinarith
      exact_mod_cast hreal
  exact_mod_cast hle

end MinorityContraction

/-! ### Positive-characteristic (`ZMod 2`) refutation on inner product -/

section ZModTwoRefutation

/-- Over `ZMod 2`, the communication matrix of the inner-product function `IP_n` on `BitString n`
factors through `Fin n` and therefore has `𝔽₂`-rank at most `n`. -/
theorem rank_communicationMatrix_zmod_two_dotProduct_le (n : ℕ) :
    (communicationMatrix (ZMod 2) fun x y : BitString n => x ⬝ᵥ y).rank ≤ n := by
  let P : Matrix (BitString n) (Fin n) (ZMod 2) :=
    Matrix.of fun x i => if x i then 1 else 0
  have hbool_add : ∀ a b : Bool,
      (if a + b then (1 : ZMod 2) else 0) =
        (if a then 1 else 0) + (if b then 1 else 0) := by
    intro a b
    cases a <;> cases b <;> decide
  have hbool_mul : ∀ a b : Bool,
      (if a * b then (1 : ZMod 2) else 0) =
        (if a then 1 else 0) * (if b then 1 else 0) := by
    intro a b
    cases a <;> cases b <;> decide
  have hsum_map : ∀ (s : Finset (Fin n)) (x y : BitString n),
      (if (∑ i ∈ s, x i * y i) then (1 : ZMod 2) else 0) =
        ∑ i ∈ s, (if x i then 1 else 0) * (if y i then 1 else 0) := by
    intro s x y
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hbool_add, hbool_mul, ih]
  have hfac : (communicationMatrix (ZMod 2) fun x y : BitString n => x ⬝ᵥ y) = P * Pᵀ := by
    ext x y
    simp only [communicationMatrix_apply, dotProduct, P, Matrix.mul_apply, Matrix.transpose_apply]
    simp only [Matrix.of_apply, hsum_map]
  rw [hfac]
  exact (Matrix.rank_mul_le_right P Pᵀ).trans
    (Pᵀ.rank_le_card_height.trans_eq (Fintype.card_fin n))

/-- Fixed-scale refutation helper at dimension `2 ^ (4 * s)`. -/
private theorem not_submatrixMinorityContraction_zmod_two_at {c C s : ℕ} (hc : 2 ≤ c)
    (hs : 2 * (24 * ((c - 1) * C + 3)) * (4 * s + 3) + 4 ≤ (s + 1) * (s + 1)) :
    ¬ SubmatrixMinorityContraction (ZMod 2)
      (fun x y : BitString (2 ^ (4 * s)) => x ⬝ᵥ y) c (fun r => C * Nat.sqrt r) := by
  intro hcon
  have hdet := ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction (ZMod 2)
    (fun x y : BitString (2 ^ (4 * s)) => x ⬝ᵥ y) hc C hcon
  set r := (communicationMatrix (ZMod 2) fun x y : BitString (2 ^ (4 * s)) => x ⬝ᵥ y).rank
  have hr_le : r ≤ 2 ^ (4 * s) := rank_communicationMatrix_zmod_two_dotProduct_le (2 ^ (4 * s))
  have hpow_split : 2 ^ (4 * s) = 2 ^ (2 * s) * 2 ^ (2 * s) := by
    calc
      2 ^ (4 * s) = 2 ^ (2 * s + 2 * s) := by ring_nf
      _ = 2 ^ (2 * s) * 2 ^ (2 * s) := pow_add 2 (2 * s) (2 * s)
  have hsqrt_le : Nat.sqrt r ≤ 2 ^ (2 * s) :=
    (Nat.sqrt_le_sqrt (hr_le.trans_eq hpow_split)).trans_eq (Nat.sqrt_eq (2 ^ (2 * s)))
  have hclog_le : Nat.clog 2 (2 * (r + 1)) + 1 ≤ 4 * s + 3 := by
    have h1 : Nat.clog 2 (2 * (r + 1)) ≤ 4 * s + 2 := by
      refine Nat.clog_le_of_le_pow ?_
      have hpow_pos : 1 ≤ 2 ^ (4 * s) := Nat.one_le_pow _ _ (by norm_num)
      have hpow_add : 2 ^ (4 * s + 2) = 2 ^ (4 * s) * 4 := pow_add 2 (4 * s) 2
      rw [hpow_add]
      omega
    omega
  set K : ℕ := 24 * ((c - 1) * C + 3)
  have hub_nat : K * Nat.sqrt r * (Nat.clog 2 (2 * (r + 1)) + 1) ≤
      K * 2 ^ (2 * s) * (4 * s + 3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left K hsqrt_le) hclog_le
  have hpub_le : PublicCoin.ecomplexityFun (1 / 3) (fun x y : BitString (2 ^ (4 * s)) => x ⬝ᵥ y) ≤
      ((K * 2 ^ (2 * s) * (4 * s + 3) : ℕ) : ℕ∞) :=
    (PublicCoin.ecomplexityFun_le_protocol (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
      (hdet.trans (by exact_mod_cast hub_nat))
  have hlb : ((2 ^ (4 * s) : ℕ) : ℕ∞) ≤ 2 * ((K * 2 ^ (2 * s) * (4 * s + 3) : ℕ) : ℕ∞) + 3 :=
    (PublicCoin.le_two_mul_ecomplexityFun_dotProduct_add_three (2 ^ (4 * s))).trans (by gcongr)
  have hn_le : 2 ^ (4 * s) ≤ 2 * (K * 2 ^ (2 * s) * (4 * s + 3)) + 3 := by
    exact_mod_cast hlb
  have hs_pow : (s + 1) * (s + 1) ≤ 2 ^ (2 * s) := by
    have hlt : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
    calc
      (s + 1) * (s + 1) ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul hlt hlt
      _ = 2 ^ (2 * s) := by rw [two_mul, pow_add]
  have hcoef_2m : 2 * K * (4 * s + 3) + 4 ≤ 2 ^ (2 * s) := hs.trans hs_pow
  have h2m_pos : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow _ _ (by norm_num)
  have hstrict : 2 * (K * 2 ^ (2 * s) * (4 * s + 3)) + 3 < 2 ^ (4 * s) := by
    have hmul : (2 * K * (4 * s + 3) + 4) * 2 ^ (2 * s) ≤ 2 ^ (2 * s) * 2 ^ (2 * s) :=
      Nat.mul_le_mul_right (2 ^ (2 * s)) hcoef_2m
    rw [hpow_split]
    nlinarith
  omega

/-- **Asymptotic refutation of `O(√r)` minority contraction over `ZMod 2`**: for every contraction
denominator `c ≥ 2` and constant `C`, there exists a dimension `n` at which the inner-product
function `IP_n` on `BitString n` does NOT satisfy
`SubmatrixMinorityContraction (ZMod 2) (fun x y : BitString n => x ⬝ᵥ y) c (fun r => C * √r)`,
showing that [Lovett2016, Theorem 1.1] fails in positive characteristic. -/
theorem not_forall_submatrixMinorityContraction_zmod_two {c : ℕ} (hc : 2 ≤ c) (C : ℕ) :
    ∃ n : ℕ, ¬ SubmatrixMinorityContraction (ZMod 2)
      (fun x y : BitString n => x ⬝ᵥ y) c (fun r => C * Nat.sqrt r) := by
  let K : ℕ := 24 * ((c - 1) * C + 3)
  let s : ℕ := 10 * K + 10
  refine ⟨2 ^ (4 * s), not_submatrixMinorityContraction_zmod_two_at hc ?_⟩
  dsimp only [K, s]
  nlinarith

end ZModTwoRefutation

/-! ### Non-circular real Gaussian hyperplane-rounding discharge -/

section RealGaussianDischarge

/-- Single density-halving step for `true` entries via `exists_subrectangle_density_halved`,
bounding `2 * T + 5 ≤ 117 * Nat.sqrt r`. -/
private theorem exists_subrectangle_true_halved_of_rank {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (g : X → Y → Bool) {r : ℕ}
    (hr1 : 1 ≤ r) (hrank : (communicationMatrix ℝ g).rank ≤ r + 1)
    (hgt : Fintype.card X * Fintype.card Y < 4 * (r + 1) * #{q : X × Y | g q.1 q.2 = true})
    (hhalf : 2 * #{q : X × Y | g q.1 q.2 = true} ≤ Fintype.card X * Fintype.card Y) :
    ∃ (A : Finset X) (B : Finset Y),
      A.Nonempty ∧ B.Nonempty ∧
      Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ (117 * Nat.sqrt r) ∧
      2 * #((A ×ˢ B).filter fun q => g q.1 q.2 = true) * (Fintype.card X * Fintype.card Y) ≤
        #{q : X × Y | g q.1 q.2 = true} * (#A * #B) := by
  classical
  set nx : ℝ := (Fintype.card X : ℝ)
  set ny : ℝ := (Fintype.card Y : ℝ)
  have hxy_pos : 0 < nx * ny := mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr Fintype.card_pos)
  have hN1_nat : 0 < #{q : X × Y | g q.1 q.2 = true} := by
    have hcard_pos : 0 < Fintype.card X * Fintype.card Y :=
      Nat.mul_pos Fintype.card_pos Fintype.card_pos
    nlinarith
  have hp0 : (0 : ℝ) < (#{q : X × Y | g q.1 q.2 = true} : ℝ) := Nat.cast_pos.mpr hN1_nat
  set p : ℝ := (#{q : X × Y | g q.1 q.2 = true} : ℝ) / (nx * ny)
  have hp_half : p ≤ 1 / 2 := by
    rw [div_le_iff₀ hxy_pos]
    have hreal : 2 * (#{q : X × Y | g q.1 q.2 = true} : ℝ) ≤ nx * ny := by
      dsimp only [nx, ny]
      exact_mod_cast hhalf
    linarith
  -- Phase 1: Invoke the shared Lovett–Sheppard hyperplane-rounding step.
  set L2 : ℝ := 4 * √(p * ((r + 1 : ℕ) : ℝ))
  have hL2 : 1 ≤ L2 := by
    have hgt_real : nx * ny < 4 * ((r + 1 : ℕ) : ℝ) * (#{q : X × Y | g q.1 q.2 = true} : ℝ) := by
      dsimp only [nx, ny]
      exact_mod_cast hgt
    have hpR : (1 / 4 : ℝ) < p * ((r + 1 : ℕ) : ℝ) := by
      dsimp only [p]
      rw [div_mul_eq_mul_div, lt_div_iff₀ hxy_pos]
      linarith
    have hsq : (1 : ℝ) ^ 2 ≤ L2 ^ 2 := by
      dsimp only [L2]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hL2_nn : 0 ≤ L2 := by positivity
    nlinarith
  obtain ⟨A, B, hAne, hBne, harea, hdens⟩ :=
    exists_subrectangle_density_halved g (r + 1) rfl hrank hp0 hp_half hL2
  -- Phase 2: Bound `2 * ⌈3 π (ln 2) L2⌉ + 5 ≤ 117 * Nat.sqrt r` and clear denominators.
  set T : ℕ := Nat.ceil (3 * Real.pi * Real.log 2 * L2)
  have hT_le : 2 * T + 5 ≤ 117 * Nat.sqrt r := by
    have hs1 : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr hr1
    have hr_sq : r + 1 ≤ 4 * (Nat.sqrt r) ^ 2 := by
      have hlt : r < (Nat.sqrt r + 1) ^ 2 := Nat.lt_succ_sqrt' r
      nlinarith
    have hpR_le : p * ((r + 1 : ℕ) : ℝ) ≤ ((3 / 2 : ℝ) * (Nat.sqrt r : ℝ)) ^ 2 := by
      have hrr : ((r + 1 : ℕ) : ℝ) ≤ 4 * (Nat.sqrt r : ℝ) ^ 2 := by exact_mod_cast hr_sq
      have h1 : p * ((r + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (4 * (Nat.sqrt r : ℝ) ^ 2) :=
        mul_le_mul hp_half hrr (Nat.cast_nonneg _) (by norm_num)
      nlinarith
    have hsqrt_le : √(p * ((r + 1 : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * (Nat.sqrt r : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hpR_le⟩
    have hconst : 3 * Real.pi * Real.log 2 < 7 := by
      have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
      have hlog : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      nlinarith [Real.pi_pos, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have hT_nat : T ≤ 42 * Nat.sqrt r := by
      refine Nat.ceil_le.mpr ?_
      have hL2_le : L2 ≤ 6 * (Nat.sqrt r : ℝ) := by
        dsimp only [L2]
        linarith
      have hL2_nn : 0 ≤ L2 := by positivity
      have hprod : 3 * Real.pi * Real.log 2 * L2 ≤ 7 * (6 * (Nat.sqrt r : ℝ)) :=
        mul_le_mul hconst.le hL2_le hL2_nn (by norm_num)
      cast_linarith
    omega
  refine ⟨A, B, hAne, hBne, ?_, ?_⟩
  · have harea_nat : Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ (2 * T + 5) := by
      exact_mod_cast harea
    exact harea_nat.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hT_le))
  · have hreal :
        ((2 * #((A ×ˢ B).filter fun q => g q.1 q.2 = true) *
            (Fintype.card X * Fintype.card Y) : ℕ) : ℝ) ≤
          ((#{q : X × Y | g q.1 q.2 = true} * (#A * #B) : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hdens.le (show 0 ≤ 2 * (nx * ny) by positivity)
      have hrhs : (p / 2) * ((#A : ℝ) * (#B : ℝ)) * (2 * (nx * ny)) =
          (#{q : X × Y | g q.1 q.2 = true} : ℝ) * ((#A : ℝ) * (#B : ℝ)) := by
        dsimp only [p]
        have hnx_ne : nx ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
        have hny_ne : ny ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
        field_simp [hnx_ne, hny_ne]
      rw [hrhs] at hmul
      push_cast
      dsimp only [nx, ny] at hmul
      linarith
    exact_mod_cast hreal

/-- Single-step Sheppard Gaussian hyperplane rounding for real minority contraction: whenever
`|X| * |Y| < 4 * (rank_ℝ M_f + 1) * minority(f)`, there is a nonempty subrectangle `A × B` of
density at least `2 ^ (-(117 * √rank_ℝ M_f))` whose minority density is at most half that of `f`. -/
private theorem exists_subrectangle_minority_halved_of_rank {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hgt : Fintype.card X * Fintype.card Y <
      4 * ((communicationMatrix ℝ f).rank + 1) *
        min #{q : X × Y | f q.1 q.2 = false} #{q : X × Y | f q.1 q.2 = true}) :
    ∃ (A : Finset X) (B : Finset Y),
      A.Nonempty ∧ B.Nonempty ∧
      Fintype.card X * Fintype.card Y ≤
        #A * #B * 2 ^ (117 * Nat.sqrt (communicationMatrix ℝ f).rank) ∧
      2 * min #((A ×ˢ B).filter fun q => f q.1 q.2 = false)
              #((A ×ˢ B).filter fun q => f q.1 q.2 = true) *
          (Fintype.card X * Fintype.card Y) ≤
        min #{q : X × Y | f q.1 q.2 = false} #{q : X × Y | f q.1 q.2 = true} * (#A * #B) := by
  classical
  set r := (communicationMatrix ℝ f).rank
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hM0 : communicationMatrix ℝ f = 0 := Matrix.rank_eq_zero_iff.mp (by omega)
    have hT0 : #{q : X × Y | f q.1 q.2 = true} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _
      have hxy := congrFun (congrFun hM0 q.1) q.2
      simp only [communicationMatrix_apply, Matrix.zero_apply] at hxy
      cases hf : f q.1 q.2 <;> simp [hf] at hxy ⊢
    rw [hT0, Nat.min_zero, mul_zero] at hgt
    omega
  have hsum : #{q : X × Y | f q.1 q.2 = false} + #{q : X × Y | f q.1 q.2 = true} =
      Fintype.card X * Fintype.card Y := by
    have h := card_filter_false_add_card_filter_true f (Finset.univ : Finset X)
      (Finset.univ : Finset Y)
    simpa only [Finset.univ_product_univ, Finset.card_univ] using h
  by_cases hle : #{q : X × Y | f q.1 q.2 = true} ≤ #{q : X × Y | f q.1 q.2 = false}
  · have hmin : min #{q : X × Y | f q.1 q.2 = false} #{q : X × Y | f q.1 q.2 = true} =
        #{q : X × Y | f q.1 q.2 = true} := min_eq_right hle
    rw [hmin] at hgt ⊢
    obtain ⟨A, B, hAne, hBne, harea, hdec⟩ :=
      exists_subrectangle_true_halved_of_rank f hr1 (Nat.le_succ r) hgt (by omega)
    exact ⟨A, B, hAne, hBne, harea,
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _))).trans hdec⟩
  · have hmin : min #{q : X × Y | f q.1 q.2 = false} #{q : X × Y | f q.1 q.2 = true} =
        #{q : X × Y | f q.1 q.2 = false} := min_eq_left (le_of_not_ge hle)
    rw [hmin] at hgt ⊢
    let g : X → Y → Bool := fun x y => !f x y
    have hgrank : (communicationMatrix ℝ g).rank ≤ r + 1 := rank_communicationMatrix_not_le ℝ f
    have hcnt : #{q : X × Y | g q.1 q.2 = true} = #{q : X × Y | f q.1 q.2 = false} := by
      refine congrArg Finset.card (Finset.ext fun q => ?_)
      simp only [g, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true']
    obtain ⟨A, B, hAne, hBne, harea, hdec⟩ :=
      exists_subrectangle_true_halved_of_rank g hr1 hgrank (hcnt.symm ▸ hgt) (by omega)
    have hcntAB : #((A ×ˢ B).filter fun q => g q.1 q.2 = true) =
        #((A ×ˢ B).filter fun q => f q.1 q.2 = false) := by
      refine congrArg Finset.card (Finset.ext fun q => ?_)
      simp only [g, Finset.mem_filter, Bool.not_eq_true']
    rw [hcnt, hcntAB] at hdec
    exact ⟨A, B, hAne, hBne, harea,
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.min_le_left _ _))).trans hdec⟩

/-- **Non-circular single-step real Gaussian hyperplane-rounding discharge for minority
contraction**: every Boolean function `f` satisfies
`SubmatrixMinorityContraction ℝ f 2 (fun r => 117 * Nat.sqrt r)` directly from a single Sheppard
Gaussian hyperplane-rounding step (`exists_subrectangle_minority_halved_of_rank`), without
appealing to `exists_monochromatic_rectangle_of_rank`. -/
theorem submatrixMinorityContraction_real {X Y : Type*} (f : X → Y → Bool) :
    SubmatrixMinorityContraction ℝ f 2 (fun r => 117 * Nat.sqrt r) := by
  classical
  intro S T hS hT hgt
  have : Nonempty S := hS.to_subtype
  have : Nonempty T := hT.to_subtype
  let g : S → T → Bool := fun x y => f x.val y.val
  have hmin_ST : min #{q : S × T | g q.1 q.2 = false} #{q : S × T | g q.1 q.2 = true} =
      minorityCount f S T := by
    rw [card_subtype_prod_filter_eq S T (fun x y => f x y = false),
      card_subtype_prod_filter_eq S T (fun x y => f x y = true), minorityCount]
  have hgt_g : Fintype.card S * Fintype.card T <
      4 * ((communicationMatrix ℝ g).rank + 1) *
        min #{q : S × T | g q.1 q.2 = false} #{q : S × T | g q.1 q.2 = true} := by
    rwa [Fintype.card_coe, Fintype.card_coe, hmin_ST]
  obtain ⟨A₀, B₀, hA₀ne, hB₀ne, harea, hdec⟩ :=
    exists_subrectangle_minority_halved_of_rank g hgt_g
  rw [Fintype.card_coe, Fintype.card_coe] at harea hdec
  rw [hmin_ST] at hdec
  let A : Finset X := A₀.image Subtype.val
  let B : Finset Y := B₀.image Subtype.val
  have hAS : A ⊆ S := Finset.image_subset_iff.mpr fun x _ => x.property
  have hBT : B ⊆ T := Finset.image_subset_iff.mpr fun y _ => y.property
  have hAc : #A = #A₀ := Finset.card_image_of_injective _ Subtype.val_injective
  have hBc : #B = #B₀ := Finset.card_image_of_injective _ Subtype.val_injective
  have hfilt_eq : ∀ val : Bool,
      #((A ×ˢ B).filter fun q => f q.1 q.2 = val) =
        #((A₀ ×ˢ B₀).filter fun q => g q.1 q.2 = val) := by
    intro val
    have himg : (A ×ˢ B).filter (fun q => f q.1 q.2 = val) =
        ((A₀ ×ˢ B₀).filter fun q => g q.1 q.2 = val).image (fun q => (q.1.val, q.2.val)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists, A, B, g]
      constructor
      · rintro ⟨⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩, hval⟩
        exact ⟨x', y', ⟨⟨hx', hy'⟩, hval⟩, rfl⟩
      · rintro ⟨x', y', ⟨⟨hx', hy'⟩, hval⟩, hxy⟩
        cases hxy
        exact ⟨⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩, hval⟩
    rw [himg]
    exact Finset.card_image_of_injective _ fun _ _ h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hmin_AB : minorityCount f A B =
      min #((A₀ ×ˢ B₀).filter fun q => g q.1 q.2 = false)
          #((A₀ ×ˢ B₀).filter fun q => g q.1 q.2 = true) := by
    rw [minorityCount, hfilt_eq false, hfilt_eq true]
  refine ⟨A, B, hAS, hBT, hA₀ne.image Subtype.val, hB₀ne.image Subtype.val, ?_, ?_⟩
  · rw [hAc, hBc]
    exact harea
  · rw [hmin_AB, hAc, hBc]
    simpa using hdec

end RealGaussianDischarge

end Cslib.Communication
