/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.LogRankUpperBound
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Communication.Rank
import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Computability.Communication.DistinctRows
import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.BasisZeroing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gavinsky–Lovett Randomized-vs-Rank Bridge and Log-Rank Equivalences

This module establishes the randomized-to-deterministic rank bridge of [GavinskyLovett2014] over
any field `K` together with two exact equivalences for the Log-Rank Conjecture:

1. **Public-coin protocol to submatrix monochromatic rectangles**
   (`submatrixMonoDensity_of_publicCoin_ecomplexityFun_le`): amplifies a `1 / 3`-error public-coin
   protocol of cost `c` to uniform error `≤ (8 * (r + 1))⁻¹`, extracts a heavy low-error leaf
   rectangle by averaging (`exists_heavy_low_error_index`), and applies subrectangle basis-zeroing
   (`BasisZeroing.lean`) to produce `SubmatrixMonoDensity`.
2. **Deterministic-vs-randomized rank bridges**
   (`ecomplexityFun_le_of_publicCoin_ecomplexityFun_le`, `ecomplexityFun_le_publicCoin_mul_clog_sq`,
   `ecomplexityFun_le_privateCoin_mul_clog_sq`): compiles `SubmatrixMonoDensity` via
   `ecomplexityFun_le_of_submatrixMonoDensity` to bound deterministic complexity in terms of public-
   and private-coin complexity and `⌈log₂ r⌉²`.
3. **Exact Log-Rank Conjecture equivalences**
   (`logRankConjecture_iff_randomizedLogRankConjecture`,
   `logRankConjecture_iff_polylogMonochromaticDensity`): proves
   `LogRankConjecture ↔ RandomizedLogRankConjecture` ([GavinskyLovett2014]) and
   `LogRankConjecture ↔ PolylogMonochromaticDensity` ([NisanWigderson1995, Theorem 2]).

## Implementation notes

* The leaf-partition averaging step is isolated in `exists_heavy_low_error_index` as a pure-`ℕ`
  double-counting inequality independent of communication protocols.
* The final monochromatic extraction reuses
  `exists_monochromatic_subrectangle_of_almost_monochromatic` from `BasisZeroing`.
* `ecomplexityFun_le_publicCoin_mul_clog_sq` and `ecomplexityFun_le_privateCoin_mul_clog_sq` state
  their `ℕ∞` bounds directly in terms of `(communicationMatrix K f).rank` without `let` bindings
  in the theorem statements.

## Main definitions

* `Cslib.Communication.RandomizedLogRankConjecture`
* `Cslib.Communication.PolylogMonochromaticDensity`

## Main results

* `Cslib.Communication.submatrixMonoDensity_of_publicCoin_ecomplexityFun_le`
* `Cslib.Communication.ecomplexityFun_le_of_publicCoin_ecomplexityFun_le`
* `Cslib.Communication.ecomplexityFun_le_publicCoin_mul_clog_sq`
* `Cslib.Communication.ecomplexityFun_le_privateCoin_mul_clog_sq`
* `Cslib.Communication.logRankConjecture_iff_randomizedLogRankConjecture`
* `Cslib.Communication.logRankConjecture_iff_polylogMonochromaticDensity`

## References

* [D. Gavinsky and S. Lovett, *En Route to the Log-Rank Conjecture: New Reductions and Equivalent
  Formulations*][GavinskyLovett2014]
* [N. Nisan and A. Wigderson, *On Rank vs. Communication Complexity*][NisanWigderson1995]
-/

public section

namespace Cslib.Communication

open Finset Probability

section GavinskyLovett

/-- **Randomized log-rank conjecture**: for some constant `c`, every finite Boolean function `f`
has `1 / 3`-error public-coin communication complexity at most `c * (⌊log₂ r⌋ + 1) ^ c`, where
`r = rank_ℝ (communicationMatrix ℝ f)`. -/
@[expose] def RandomizedLogRankConjecture : Prop :=
  ∃ c : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    PublicCoin.ecomplexityFun (1 / 3) f ≤
      ((c * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) ^ c : ℕ) : ℕ∞)

/-- **Polylogarithmic monochromatic rectangle density conjecture** ([NisanWigderson1995]):
for some constant `c`, every finite Boolean function `f` contains a monochromatic rectangle of
density at least `2 ^ (-(c * (⌊log₂ r⌋ + 1) ^ c))`, where `r = rank_ℝ (communicationMatrix ℝ f)`. -/
@[expose] def PolylogMonochromaticDensity : Prop :=
  ∃ c : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      Fintype.card X * Fintype.card Y ≤
        #A * #B * 2 ^ (c * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) ^ c)

/-- Numeric helper: `(8 / 9) ^ (6 * k) ≤ (1 / 2) ^ k` for all `k : ℕ`. -/
private theorem eight_ninths_pow_six_mul_le (k : ℕ) :
    ((8 / 9 : ℝ) ^ (6 * k)) ≤ (1 / 2 : ℝ) ^ k := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) k

/-- Averaging over a finite partition: if total area `N > 0` is partitioned into `L` pieces with
total error at most `N / (8 * (r + 1))`, then some index `i` simultaneously satisfies
`N ≤ 2 * L * area i` and `4 * (r + 1) * err i ≤ area i`. -/
private theorem exists_heavy_low_error_index {L r N : ℕ} (hN : 0 < N)
    (area err : Fin L → ℕ)
    (hsum_area : ∑ i : Fin L, area i = N)
    (herr_tot : 8 * (r + 1) * ∑ i : Fin L, err i ≤ N) :
    ∃ i : Fin L, N ≤ 2 * L * area i ∧ 4 * (r + 1) * err i ≤ area i := by
  by_contra hnone
  push Not at hnone
  let Small : Finset (Fin L) := Finset.univ.filter fun i => 2 * L * area i < N
  let Bad : Finset (Fin L) := Finset.univ.filter fun i => area i < 4 * (r + 1) * err i
  have hcov : ∀ i : Fin L, i ∈ Small ∨ i ∈ Bad := fun i => by
    by_cases hs : 2 * L * area i < N
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnone i (not_lt.mp hs)⟩)
  have hSmall_sum : 2 * ∑ i ∈ Small, area i < N := by
    by_cases hSne : Small.Nonempty
    · have hlt : ∑ i ∈ Small, 2 * L * area i < ∑ _i ∈ Small, N :=
        Finset.sum_lt_sum_of_nonempty hSne fun i hi => (Finset.mem_filter.mp hi).2
      have h1 : L * (2 * ∑ i ∈ Small, area i) < L * N := by
        calc
          L * (2 * ∑ i ∈ Small, area i) = ∑ i ∈ Small, 2 * L * area i := by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ < ∑ _i ∈ Small, N := hlt
          _ = #Small * N := by simp
          _ ≤ L * N := Nat.mul_le_mul_right _
              ((Finset.card_le_univ Small).trans_eq (Fintype.card_fin L))
      exact Nat.lt_of_mul_lt_mul_left h1
    · have h0 : Small = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      rw [h0]
      simpa using hN
  have hBad_sum : 2 * ∑ i ∈ Bad, area i ≤ N := by
    calc
      2 * ∑ i ∈ Bad, area i ≤ 2 * ∑ i ∈ Bad, 4 * (r + 1) * err i :=
            Nat.mul_le_mul_left 2
              (Finset.sum_le_sum fun i hi => le_of_lt (Finset.mem_filter.mp hi).2)
      _ ≤ 2 * ∑ i : Fin L, 4 * (r + 1) * err i :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      _ = 8 * (r + 1) * ∑ i : Fin L, err i := by
            rw [← Finset.mul_sum]
            ring
      _ ≤ N := herr_tot
  have htot : ∑ i : Fin L, area i ≤ (∑ i ∈ Small, area i) + (∑ i ∈ Bad, area i) := by
    have hunion : ∑ i : Fin L, area i = ∑ i ∈ Small ∪ Bad, area i := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp [hcov i]
    rw [hunion]
    have hadd := Finset.sum_union_inter (s₁ := Small) (s₂ := Bad) (f := area)
    omega
  rw [hsum_area] at htot
  omega

variable (K : Type*) [Field K] {X Y : Type*}

/-- **Public-coin protocol to submatrix monochromatic rectangles** (after [GavinskyLovett2014]) over
any field `K`: if `PublicCoin.ecomplexityFun (1 / 3) f ≤ c`, then every nonempty submatrix of `f`
of `K`-rank `r` contains a monochromatic rectangle of density at least
`2 ^ (-(12 * c * (⌈log₂(r + 1)⌉ + 3) + 3))`. -/
theorem submatrixMonoDensity_of_publicCoin_ecomplexityFun_le
    (f : X → Y → Bool) {c : ℕ}
    (hpub : PublicCoin.ecomplexityFun (1 / 3) f ≤ (c : ℕ∞)) :
    SubmatrixMonoDensity K f (fun r => 12 * c * (Nat.clog 2 (r + 1) + 3) + 3) := by
  classical
  intro S T hS hT
  have : Nonempty S := hS.to_subtype
  have : Nonempty T := hT.to_subtype
  let g : S → T → Bool := fun x y => f x.val y.val
  set r := (communicationMatrix K g).rank
  -- Phase 1: Amplify the public-coin protocol on `g` to uniform error `≤ (8 * (r + 1))⁻¹` and
  -- fix a deterministic protocol `p` attaining that error under the uniform distribution.
  have hg_pub : PublicCoin.ecomplexityFun (1 / 3) g ≤ (c : ℕ∞) :=
    (PublicCoin.ecomplexityFun_comap_le f (Subtype.val : S → X) (Subtype.val : T → Y)).trans hpub
  set k := Nat.clog 2 (r + 1) + 3
  set t := 6 * k
  have hamp : PublicCoin.ecomplexityFun ((8 / 9 : ℝ) ^ t) g ≤ ((12 * c * k : ℕ) : ℕ∞) := by
    have h1 := PublicCoin.ecomplexityFun_le_two_mul_mul_one_third (f := g) t
    have h2 : (2 : ℕ∞) * (t : ℕ∞) * PublicCoin.ecomplexityFun (1 / 3) g ≤
        (2 : ℕ∞) * (t : ℕ∞) * (c : ℕ∞) := by gcongr
    have hnat : 2 * t * c = 12 * c * k := by
      dsimp only [t]
      ring
    refine (h1.trans h2).trans_eq ?_
    exact_mod_cast hnat
  obtain ⟨μ, hμ_solves, hμ_dep⟩ := PublicCoin.ecomplexity_le_iff.mp hamp
  let ν : PMF (S × T) := PMF.uniformOfFintype (S × T)
  obtain ⟨p, hp_supp, hp_err⟩ :=
    hμ_solves.exists_distributionalError_le ν fun _ _ => ⟨trivial, trivial⟩
  have hp_dep : p.depth ≤ 12 * c * k := by
    exact_mod_cast (PublicCoin.depth_le_depth hp_supp).trans hμ_dep
  have herr_inv : (8 / 9 : ℝ) ^ t ≤ ((8 * (r + 1) : ℕ) : ℝ)⁻¹ := by
    have hpow : 8 * (r + 1) ≤ 2 ^ k := by
      have hclog : r + 1 ≤ 2 ^ Nat.clog 2 (r + 1) := Nat.le_pow_clog one_lt_two (r + 1)
      calc
        8 * (r + 1) ≤ 8 * 2 ^ Nat.clog 2 (r + 1) := Nat.mul_le_mul_left 8 hclog
        _ = 2 ^ k := by
            dsimp only [k]
            rw [pow_add]
            ring
    have h1 : (1 / 2 : ℝ) ^ k ≤ ((8 * (r + 1) : ℕ) : ℝ)⁻¹ := by
      rw [one_div_pow, one_div]
      exact inv_anti₀ (by positivity) (by exact_mod_cast hpow)
    exact (eight_ninths_pow_six_mul_le k).trans h1
  have herr_le : p.distributionalError ν (fun x y b => g x y = b) ≤ ((8 * (r + 1) : ℕ) : ℝ)⁻¹ :=
    hp_err.trans herr_inv
  have hNpos : 0 < #S * #T :=
    Nat.mul_pos (Finset.card_pos.mpr hS) (Finset.card_pos.mpr hT)
  have herr_nat : 8 * (r + 1) * #{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} ≤ #S * #T := by
    have hsum_err : p.distributionalError ν (fun x y b => g x y = b) =
        ((#{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} : ℕ) : ℝ) / ((#S * #T : ℕ) : ℝ) := by
      rw [Protocol.distributionalError, PMF.errorProb_eq_sum]
      simp only [ν, PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_coe]
      rw [Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h : g q.1 q.2 = p.run q.1 q.2 <;> simp [h]
    rw [hsum_err] at herr_le
    have hNreal : (0 : ℝ) < ((#S * #T : ℕ) : ℝ) := by exact_mod_cast hNpos
    have h8pos : (0 : ℝ) < ((8 * (r + 1) : ℕ) : ℝ) := by positivity
    have hreal : ((8 * (r + 1) * #{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} : ℕ) : ℝ) ≤
        ((#S * #T : ℕ) : ℝ) := by
      have h1 := (div_le_iff₀ hNreal).mp herr_le
      have h2 := mul_le_mul_of_nonneg_left h1 h8pos.le
      rw [mul_inv_cancel_left₀ h8pos.ne'] at h2
      simpa only [Nat.cast_mul, mul_comm] using h2
    exact_mod_cast hreal
  -- Phase 2: Average over the `L ≤ 2 ^ (12 * c * k)` leaf rectangles of `p` to find a heavy,
  -- almost-monochromatic leaf `i`.
  set L := p.leafCount
  have hL_le : L ≤ 2 ^ (12 * c * k) :=
    p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by norm_num) hp_dep)
  let A_leaf : Fin L → Finset S := fun i => Finset.univ.filter fun x : S => x ∈ p.leafAlice i
  let B_leaf : Fin L → Finset T := fun i => Finset.univ.filter fun y : T => y ∈ p.leafBob i
  let area : Fin L → ℕ := fun i => #(A_leaf i) * #(B_leaf i)
  let err : Fin L → ℕ := fun i =>
    #((A_leaf i ×ˢ B_leaf i).filter fun q => g q.1 q.2 ≠ p.leafOutput i)
  have hsum_area : ∑ i : Fin L, area i = #S * #T := by
    have h := p.sum_eq_sum_leaves (fun (_ : S) (_ : T) => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at h
    simpa only [area, A_leaf, B_leaf] using h.symm
  have hsum_err : ∑ i : Fin L, err i = #{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} := by
    have h := p.sum_eq_sum_leaves (fun (x : S) (y : T) => if g x y ≠ p.run x y then (1 : ℕ) else 0)
    have hlhs : ∑ x : S, ∑ y : T, (if g x y ≠ p.run x y then (1 : ℕ) else 0) =
        #{q : S × T | g q.1 q.2 ≠ p.run q.1 q.2} := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [← hlhs, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [err, A_leaf, B_leaf, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [Protocol.run_eq_leafOutput (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2]
  obtain ⟨i, hi_area, hi_err⟩ :=
    exists_heavy_low_error_index hNpos area err hsum_area (hsum_err.symm ▸ herr_nat)
  -- Phase 3: Apply subrectangle basis-zeroing on leaf `i` and lift back to `S × T`.
  have hgi_rank : (communicationMatrix K fun (x : A_leaf i) (y : B_leaf i) => g x.val y.val).rank ≤
      r := by
    have hsub : (communicationMatrix K fun (x : A_leaf i) (y : B_leaf i) => g x.val y.val) =
        (communicationMatrix K g).submatrix Subtype.val Subtype.val := rfl
    exact hsub ▸ Matrix.rank_submatrix_le_of_finite_width _ _ _
  have hgi_err : 4 * ((communicationMatrix K fun (x : A_leaf i) (y : B_leaf i) =>
        g x.val y.val).rank + 1) *
      #((A_leaf i ×ˢ B_leaf i).filter fun q => g q.1 q.2 ≠ p.leafOutput i) ≤
      #(A_leaf i) * #(B_leaf i) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hgi_rank 1))).trans hi_err
  obtain ⟨A', B', _, _, hmono', hA'c, hB'c⟩ :=
    exists_monochromatic_subrectangle_of_almost_monochromatic K g (A_leaf i) (B_leaf i)
      (p.leafOutput i) hgi_err
  let A_out : Finset X := A'.image Subtype.val
  let B_out : Finset Y := B'.image Subtype.val
  refine ⟨A_out, B_out, p.leafOutput i,
    Finset.image_subset_iff.mpr fun x _ => x.property,
    Finset.image_subset_iff.mpr fun y _ => y.property, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hmono' x' hx' y' hy'
  · rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]
    have harea_le : area i ≤ #A' * #B' * 4 := by
      calc
        area i = #(A_leaf i) * #(B_leaf i) := rfl
        _ ≤ (2 * #A') * (2 * #B') := Nat.mul_le_mul hA'c hB'c
        _ = #A' * #B' * 4 := by ring
    calc
      #S * #T ≤ 2 * L * area i := hi_area
      _ ≤ 2 * 2 ^ (12 * c * k) * (#A' * #B' * 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL_le) harea_le
      _ = #A' * #B' * 2 ^ (12 * c * k + 3) := by
          rw [pow_add]
          ring

/-- **Gavinsky–Lovett deterministic-vs-randomized rank bridge** (after [GavinskyLovett2014]) over
any field `K`: if `PublicCoin.ecomplexityFun (1 / 3) f ≤ c`, then
`D(f) ≤ 2 * ⌈log₂ r⌉ * (12 * c * (⌈log₂(r + 1)⌉ + 3) + ⌈log₂ r⌉ + 5) + 2` for
`r = rank_K (communicationMatrix K f)`. -/
theorem ecomplexityFun_le_of_publicCoin_ecomplexityFun_le
    [Finite X] [Finite Y] (f : X → Y → Bool) {c : ℕ}
    (hpub : PublicCoin.ecomplexityFun (1 / 3) f ≤ (c : ℕ∞)) :
    Protocol.ecomplexityFun f ≤
      ((2 * Nat.clog 2 (communicationMatrix K f).rank *
        (12 * c * (Nat.clog 2 ((communicationMatrix K f).rank + 1) + 3) +
          Nat.clog 2 (communicationMatrix K f).rank + 5) + 2 : ℕ) : ℕ∞) := by
  let Φ : ℕ → ℕ := fun r => 12 * c * (Nat.clog 2 (r + 1) + 3) + 3
  have hΦ : Monotone Φ := fun _ _ h =>
    Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 3)) 3
  have h := ecomplexityFun_le_of_submatrixMonoDensity K f Φ hΦ
    (submatrixMonoDensity_of_publicCoin_ecomplexityFun_le K f hpub)
  refine h.trans_eq ?_
  congr 1
  simp only [Φ]
  ring

/-- **Gavinsky–Lovett public-coin bridge (`ℕ∞` form)** over any field `K`: for every finite
Boolean function `f` of `K`-rank `r`,
`D(f) ≤ 2 ⌈log₂ r⌉ (12 R^{pub}_{1/3}(f) (⌈log₂(r + 1)⌉ + 3) + ⌈log₂ r⌉ + 5) + 2`. -/
theorem ecomplexityFun_le_publicCoin_mul_clog_sq
    [Finite X] [Finite Y] (f : X → Y → Bool) :
    Protocol.ecomplexityFun f ≤
      2 * (Nat.clog 2 (communicationMatrix K f).rank : ℕ∞) *
        (12 * PublicCoin.ecomplexityFun (1 / 3) f *
            ((Nat.clog 2 ((communicationMatrix K f).rank + 1) + 3 : ℕ) : ℕ∞) +
          ((Nat.clog 2 (communicationMatrix K f).rank + 5 : ℕ) : ℕ∞)) + 2 := by
  set r := (communicationMatrix K f).rank
  cases h : PublicCoin.ecomplexityFun (1 / 3) f using ENat.recTopCoe with
  | top =>
    by_cases hr : r ≤ 1
    · calc
        Protocol.ecomplexityFun f ≤ (r + 1 : ℕ∞) := ecomplexityFun_le_rank_add_one K f
        _ ≤ 2 := by exact_mod_cast (by omega : r + 1 ≤ 2)
        _ ≤ _ := le_add_self
    · have hclog_pos : 0 < Nat.clog 2 r :=
        (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega : 2 ^ 0 < r)
      have hne1 : (2 : ℕ∞) * (Nat.clog 2 r : ℕ∞) ≠ 0 := by
        have hpos : 0 < 2 * Nat.clog 2 r := by omega
        exact_mod_cast hpos.ne'
      have hne2 : ((Nat.clog 2 (r + 1) + 3 : ℕ) : ℕ∞) ≠ 0 := by
        exact_mod_cast (by omega : Nat.clog 2 (r + 1) + 3 ≠ 0)
      have htop : 2 * (Nat.clog 2 r : ℕ∞) *
          (12 * (⊤ : ℕ∞) * ((Nat.clog 2 (r + 1) + 3 : ℕ) : ℕ∞) +
            ((Nat.clog 2 r + 5 : ℕ) : ℕ∞)) + 2 = ⊤ := by
        rw [ENat.mul_top (by decide : (12 : ℕ∞) ≠ 0), ENat.top_mul hne2, top_add,
          ENat.mul_top hne1, top_add]
      rw [htop]
      exact le_top
  | coe c =>
    have hbound := ecomplexityFun_le_of_publicCoin_ecomplexityFun_le K f h.le
    refine hbound.trans_eq ?_
    push_cast
    ring

/-- **Gavinsky–Lovett private-coin bridge (`ℕ∞` form)** over any field `K`: for every finite
Boolean function `f` of `K`-rank `r`,
`D(f) ≤ 2 ⌈log₂ r⌉ (12 R^{priv}_{1/3}(f) (⌈log₂(r + 1)⌉ + 3) + ⌈log₂ r⌉ + 5) + 2`. -/
theorem ecomplexityFun_le_privateCoin_mul_clog_sq
    [Finite X] [Finite Y] (f : X → Y → Bool) :
    Protocol.ecomplexityFun f ≤
      2 * (Nat.clog 2 (communicationMatrix K f).rank : ℕ∞) *
        (12 * PrivateCoin.ecomplexityFun (1 / 3) f *
            ((Nat.clog 2 ((communicationMatrix K f).rank + 1) + 3 : ℕ) : ℕ∞) +
          ((Nat.clog 2 (communicationMatrix K f).rank + 5 : ℕ) : ℕ∞)) + 2 := by
  refine (ecomplexityFun_le_publicCoin_mul_clog_sq K f).trans ?_
  have hle : PublicCoin.ecomplexityFun (1 / 3) f ≤ PrivateCoin.ecomplexityFun (1 / 3) f :=
    PublicCoin.ecomplexityFun_le_privateCoin
  gcongr

/-- **Gavinsky–Lovett equivalence**: the Log-Rank Conjecture holds if and only if the Randomized
Log-Rank Conjecture holds (`1 / 3`-error public-coin complexity is `polylog rank`). -/
theorem logRankConjecture_iff_randomizedLogRankConjecture :
    LogRankConjecture ↔ RandomizedLogRankConjecture := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun X Y _ _ f => ?_⟩
    exact (PublicCoin.ecomplexityFun_le_protocol (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans
      (hc X Y f)
  · rintro ⟨c, hc⟩
    refine ⟨120 * c + 14, fun X Y _ _ f => ?_⟩
    set r := (communicationMatrix ℝ f).rank
    set L := Nat.log 2 r + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hdet := ecomplexityFun_le_of_publicCoin_ecomplexityFun_le ℝ f (hc X Y f)
    refine hdet.trans ?_
    have hclog_r : Nat.clog 2 r ≤ L :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two r).le
    have hclog_r1 : Nat.clog 2 (r + 1) + 3 ≤ 5 * L := by
      have h1 : Nat.clog 2 (r + 1) ≤ L + 1 := by
        refine Nat.clog_le_of_le_pow ?_
        calc
          r + 1 ≤ 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two r
          _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)
      omega
    have hpow_le : L ^ (c + 2) ≤ L ^ (120 * c + 14) :=
      Nat.pow_le_pow_right hL1 (by omega)
    have hbound : 2 * Nat.clog 2 r *
        (12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) + Nat.clog 2 r + 5) + 2 ≤
        (120 * c + 14) * L ^ (120 * c + 14) := by
      have hinner : 12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) + Nat.clog 2 r + 5 ≤
          (60 * c + 6) * L ^ (c + 1) := by
        have h1 : 12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) ≤ 60 * c * L ^ (c + 1) := by
          calc
            12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3)
                ≤ 12 * (c * L ^ c) * (5 * L) := Nat.mul_le_mul_left _ hclog_r1
            _ = 60 * c * L ^ (c + 1) := by
                rw [pow_succ]
                ring
        have h2 : Nat.clog 2 r + 5 ≤ 6 * L := by omega
        have hL_pow : L ≤ L ^ (c + 1) := by
          have hc1 : 1 ≤ c + 1 := by omega
          simpa using Nat.pow_le_pow_right hL1 hc1
        calc
          12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) + Nat.clog 2 r + 5
              ≤ 60 * c * L ^ (c + 1) + 6 * L := by omega
          _ ≤ 60 * c * L ^ (c + 1) + 6 * L ^ (c + 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left 6 hL_pow) _
          _ = (60 * c + 6) * L ^ (c + 1) := by ring
      have h1_le_pow : 1 ≤ L ^ (c + 2) := Nat.one_le_pow _ _ hL1
      calc
        2 * Nat.clog 2 r *
            (12 * (c * L ^ c) * (Nat.clog 2 (r + 1) + 3) + Nat.clog 2 r + 5) + 2
            ≤ 2 * L * ((60 * c + 6) * L ^ (c + 1)) + 2 :=
              Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hclog_r) hinner) 2
        _ = (120 * c + 12) * L ^ (c + 2) + 2 := by
              rw [pow_succ]
              ring
        _ ≤ (120 * c + 14) * L ^ (c + 2) := by nlinarith
        _ ≤ (120 * c + 14) * L ^ (120 * c + 14) := Nat.mul_le_mul_left _ hpow_le
    exact_mod_cast hbound

/-- **Nisan–Wigderson equivalence** ([NisanWigderson1995, Theorem 2]): the Log-Rank Conjecture
holds if and only if every finite Boolean function of real rank `r` contains a monochromatic
rectangle of density at least `2 ^ (-polylog r)`. -/
theorem logRankConjecture_iff_polylogMonochromaticDensity :
    LogRankConjecture ↔ PolylogMonochromaticDensity := by
  constructor
  -- Forward direction: pick the largest monochromatic leaf rectangle of a polylog-depth protocol.
  · rintro ⟨c, hc⟩
    refine ⟨c, fun X Y _ _ f => ?_⟩
    classical
    obtain ⟨p, hp_run, hp_dep⟩ := Protocol.ecomplexityFun_le_iff.mp (hc X Y f)
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨∅, ∅, false, fun x hx => (Finset.notMem_empty x hx).elim, by simp⟩
    rcases isEmpty_or_nonempty Y with hY | hY
    · exact ⟨∅, ∅, false, fun x hx => (Finset.notMem_empty x hx).elim, by simp⟩
    set L := p.leafCount
    have hL_pos : 0 < L := p.leafCount_pos
    have hL_le : L ≤ 2 ^ (c * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) ^ c) :=
      p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right (by norm_num) hp_dep)
    let A_leaf : Fin L → Finset X := fun i => Finset.univ.filter fun x : X => x ∈ p.leafAlice i
    let B_leaf : Fin L → Finset Y := fun i => Finset.univ.filter fun y : Y => y ∈ p.leafBob i
    have hsum : ∑ i : Fin L, #(A_leaf i) * #(B_leaf i) = Fintype.card X * Fintype.card Y := by
      have h := p.sum_eq_sum_leaves (fun (_ : X) (_ : Y) => (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
      simpa only [A_leaf, B_leaf] using h.symm
    have hmax : ∃ i : Fin L, Fintype.card X * Fintype.card Y ≤ L * (#(A_leaf i) * #(B_leaf i)) := by
      by_contra hnone
      push Not at hnone
      have hne : (Finset.univ : Finset (Fin L)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hL_pos⟩⟩
      have hlt : ∑ i : Fin L, L * (#(A_leaf i) * #(B_leaf i)) <
          ∑ _i : Fin L, Fintype.card X * Fintype.card Y :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ => hnone i
      rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨i, hi⟩ := hmax
    refine ⟨A_leaf i, B_leaf i, p.leafOutput i, fun x hx y hy => ?_, ?_⟩
    · rw [← hp_run]
      exact Protocol.run_eq_leafOutput (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    · calc
        Fintype.card X * Fintype.card Y ≤ L * (#(A_leaf i) * #(B_leaf i)) := hi
        _ = #(A_leaf i) * #(B_leaf i) * L := by ring
        _ ≤ #(A_leaf i) * #(B_leaf i) *
              2 ^ (c * (Nat.log 2 (communicationMatrix ℝ f).rank + 1) ^ c) :=
            Nat.mul_le_mul_left _ hL_le
  -- Converse: compile `PolylogMonochromaticDensity` on submatrices via Nisan–Wigderson.
  · rintro ⟨c, hc⟩
    refine ⟨2 * c + 8, fun X Y _ _ f => ?_⟩
    set r := (communicationMatrix ℝ f).rank
    set L := Nat.log 2 r + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    let Φ : ℕ → ℕ := fun r' => c * (Nat.log 2 r' + 1) ^ c
    have hΦ : Monotone Φ := fun _ _ h =>
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right h) 1) c)
    have hsub : SubmatrixMonoDensity ℝ f Φ := by
      classical
      intro S T _ _
      obtain ⟨A₀, B₀, b, hmono, hdens⟩ := hc S T (fun (x : S) (y : T) => f x.val y.val)
      rw [Fintype.card_coe, Fintype.card_coe] at hdens
      refine ⟨A₀.image Subtype.val, B₀.image Subtype.val, b,
        Finset.image_subset_iff.mpr fun x _ => x.property,
        Finset.image_subset_iff.mpr fun y _ => y.property, ?_, ?_⟩
      · intro x hx y hy
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
        exact hmono x' hx' y' hy'
      · rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injective _ Subtype.val_injective]
        exact hdens
    have hdet := ecomplexityFun_le_of_submatrixMonoDensity ℝ f Φ hΦ hsub
    refine hdet.trans ?_
    have hclog_r : Nat.clog 2 r ≤ L :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two r).le
    have hbound : 2 * Nat.clog 2 r * (Φ r + Nat.clog 2 r + 2) + 2 ≤
        (2 * c + 8) * L ^ (2 * c + 8) := by
      have hΦ_eq : Φ r = c * L ^ c := rfl
      rw [hΦ_eq]
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · have h1 : Nat.clog 2 r + 2 ≤ 3 * L := by omega
        have h2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
        have hpow8 : L ^ 2 ≤ L ^ 8 := Nat.pow_le_pow_right hL1 (by omega)
        calc
          2 * Nat.clog 2 r * (0 * L ^ 0 + Nat.clog 2 r + 2) + 2
              ≤ 2 * L * (3 * L) + 2 := by
                have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hclog_r) h1
                simpa only [zero_mul, zero_add] using Nat.add_le_add_right hm 2
          _ = 6 * L ^ 2 + 2 := by ring
          _ ≤ 8 * L ^ 2 := by nlinarith
          _ ≤ 8 * L ^ 8 := Nat.mul_le_mul_left 8 hpow8
          _ = (2 * 0 + 8) * L ^ (2 * 0 + 8) := by simp
      · have h1 : Nat.clog 2 r + 2 ≤ 3 * L := by omega
        have hLc : L ≤ L ^ c := by simpa using Nat.pow_le_pow_right hL1 hcpos
        have hinner : c * L ^ c + Nat.clog 2 r + 2 ≤ (c + 3) * L ^ c := by nlinarith
        have h1_pow : 1 ≤ L ^ (c + 1) := Nat.one_le_pow _ _ hL1
        have hpow_le : L ^ (c + 1) ≤ L ^ (2 * c + 8) := Nat.pow_le_pow_right hL1 (by omega)
        have hstep : 2 * Nat.clog 2 r * (c * L ^ c + Nat.clog 2 r + 2) + 2 ≤
            (2 * c + 8) * L ^ (c + 1) := by
          have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hclog_r) hinner
          have heq : 2 * L * ((c + 3) * L ^ c) = (2 * c + 6) * L ^ (c + 1) := by
            rw [pow_succ]
            ring
          rw [heq] at hm
          nlinarith
        exact hstep.trans (Nat.mul_le_mul_left _ hpow_le)
    exact_mod_cast hbound

end GavinskyLovett

end Cslib.Communication
