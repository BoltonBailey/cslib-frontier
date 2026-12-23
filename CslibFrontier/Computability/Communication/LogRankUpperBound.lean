/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.Communication.DistinctRows
import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.GaussianRounding
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Root-of-rank upper bound for deterministic communication complexity

This file establishes the square-root-of-rank upper bound on deterministic two-party communication
complexity, advancing the log-rank conjecture interface in
`CslibFrontier.Computability.Communication.Rank`.

The proof combines two independent components:

1. **Nisan–Wigderson rank-halving compiler over any field** [NisanWigderson1995, Theorem 2]:
   By `Matrix.rank_submatrix_add_le_of_eq_const`
   (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank`), if a matrix `M` over a field `K` is
   constant on a rectangle `A × B`, then restricting `M` to the horizontal strip `A × Y` and the
   vertical strip `X × B` yields ranks summing to at most `rank M + 1`, so at least one strip has
   rank at most `(rank M + 1) / 2`. `SubmatrixMonoDensity K f Φ` records the single-function
   submatrix-hereditary property that every nonempty submatrix `S × T` of `f` admits a
   monochromatic rectangle of density at least `2 ^ (-Φ r)` for `r = rank_K (M_f|_{S × T})`.
   Deduplicating rows and columns via injective representatives reduces the matrix size to at most
   `2 ^ r × 2 ^ r` while preserving `SubmatrixMonoDensity`, so greedily peeling strips exhausts
   the matrix in at most `2 * r * 2 ^ (Φ r)` steps and compiles `SubmatrixMonoDensity K f Φ` into
   a deterministic protocol via the rank-halving recurrence
   (`ecomplexityFun_le_of_submatrixMonoDensity_rec`) or its flat `⌈log₂ r⌉` corollary
   (`ecomplexityFun_le_of_submatrixMonoDensity`).

2. **Large monochromatic rectangles via SVD and Gaussian hyperplane rounding**:
   For a `{0, 1}` matrix of rank `r` and `1`-density `p ≤ 1 / 2`, the singular value decomposition
   obtained from the spectral theorem on `M * Mᵀ` yields a balanced vector factorization
   `M x y = ⟪a x, b y⟫` with average squared norm at most `√(p * r)`. Discarding the heavy quarter
   of rows and columns by Markov's inequality either forces `M = 0` immediately (when
   `4 √(p * r) < 1`) or embeds the remaining vectors onto the sphere of radius `L = √(4 √(p * r))`.
   Drawing `T = ⌈3 π (ln 2) L²⌉` independent standard Gaussian hyperplanes and applying Sheppard's
   exact formula (`ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_arccos`
   [Sheppard1899]) cuts the `1`-density below `p / 2` while retaining density at least
   `2 ^ (-(2 * T + 5))`. Iterating until termination gives a geometric sum of exponents bounded by
   `323 * Nat.sqrt r` (`exists_monochromatic_rectangle_of_rank`), matching the `2 ^ (-O(√r))`
   density bound of [SudakovTomon2025, Theorem 1.1] and strengthening the `2 ^ (-O(√r log r))`
   bound of [Lovett2016] via a self-contained SVD and Sheppard Gaussian hyperplane rounding proof
   (rather than Sudakov–Tomon's SDP discrepancy proof).

Combining the geometric `O(√r)` monochromatic rectangle density with the Nisan–Wigderson
rank-halving recurrence (`ecomplexityFun_le_of_submatrixMonoDensity_rec`) yields an unconditional
deterministic communication protocol of depth at most `8000 * Nat.sqrt r`
(`ecomplexityFun_le_sqrt_rank`), matching the `O(√r)` bound of [SudakovTomon2025, Theorem 1.1 and
§1] and strengthening the `O(√r log r)` upper bound of [Lovett2016, Theorem 1.1].

## Scope

* Deterministic two-party communication complexity `Protocol.ecomplexityFun` of total Boolean
  functions on finite domains with respect to real rank `(communicationMatrix ℝ f).rank`.
* Explicit, unoptimized constants (`323` for monochromatic rectangle log-density, `8000` for
  protocol depth) chosen for clean algebraic verification rather than tightness.
* Section `LovettSheppard` proves the `2 ^ (-O(√r))` monochromatic rectangle bound by a
  self-contained SVD and Sheppard Gaussian hyperplane rounding argument, rather than the matrix
  discrepancy SDP bound of [SudakovTomon2025, Theorem 1.2].

## Main definitions

* `Cslib.Communication.SubmatrixMonoDensity`: submatrix-hereditary monochromatic rectangle density
  over a field `K`.

## Main results

* `Cslib.Communication.ecomplexityFun_le_of_submatrixMonoDensity_rec`,
  `Cslib.Communication.ecomplexityFun_le_of_submatrixMonoDensity`: submatrix-hereditary
  Nisan–Wigderson rank-halving compilers over any field `K` [NisanWigderson1995, Theorem 2].
* `Cslib.Communication.exists_monochromatic_rectangle_of_rank`: every Boolean function of real
  rank `r` has a monochromatic rectangle of density at least `2 ^ (-(323 * Nat.sqrt r))`
  [SudakovTomon2025, Theorem 1.1].
* `Cslib.Communication.ecomplexityFun_le_sqrt_rank`: every Boolean function of real rank `r` has
  deterministic communication complexity at most `8000 * Nat.sqrt r`
  [SudakovTomon2025, Theorem 1.1][Lovett2016, Theorem 1.1].

## References

* [N. Nisan and A. Wigderson, *On Rank vs. Communication Complexity*][NisanWigderson1995]
* [S. Lovett, *Communication is Bounded by Root of Rank*][Lovett2016]
* [B. Sudakov and I. Tomon, *Matrix Discrepancy and the Log-Rank Conjecture*][SudakovTomon2025]
* [W. F. Sheppard, *On the application of the theory of error to cases of normal distribution
  and normal correlation*][Sheppard1899]
* [L. Lovász and M. Saks, *Communication complexity and combinatorial lattice
  theory*][LovaszSaks1993]
-/

public section

namespace Cslib.Communication

open Finset
open scoped Matrix

/-! ### Nisan–Wigderson rank-halving compiler -/

section NisanWigderson

/-- A Boolean function `f : X → Y → Bool` satisfies `SubmatrixMonoDensity K f Φ` when every
nonempty submatrix `S × T` admits a monochromatic subrectangle `A × B ⊆ S × T` of density at least
`2 ^ (-Φ r)`, where `r` is the rank over `K` of `f` restricted to `S × T`. -/
@[expose] def SubmatrixMonoDensity (K : Type*) [Field K] {X Y : Type*}
    (f : X → Y → Bool) (Φ : ℕ → ℕ) : Prop :=
  ∀ (S : Finset X) (T : Finset Y), S.Nonempty → T.Nonempty →
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      A ⊆ S ∧ B ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      #S * #T ≤
        #A * #B * 2 ^ Φ (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank

/-- Injectively pulling back a submatrix along row and column embeddings preserves `K`-rank. -/
private theorem rank_submatrix_image_eq {K : Type*} [Field K] {X Y X' Y' : Type*}
    {f : X → Y → Bool} {g : X' → Y' → Bool} {repX : X' → X} {repY : Y' → Y}
    (hfg : ∀ x' y', g x' y' = f (repX x') (repY y'))
    (S' : Finset X') (T' : Finset Y') [DecidableEq X] [DecidableEq Y] :
    (communicationMatrix K fun (x : S'.image repX) (y : T'.image repY) => f x.val y.val).rank =
      (communicationMatrix K fun (x' : S') (y' : T') => g x'.val y'.val).rank :=
  le_antisymm
    ((show (communicationMatrix K fun (x : S'.image repX) (y : T'.image repY) => f x.val y.val) =
        (communicationMatrix K fun (x' : S') (y' : T') => g x'.val y'.val).submatrix
          (fun x => ⟨(Finset.mem_image.mp x.property).choose,
            (Finset.mem_image.mp x.property).choose_spec.1⟩)
          (fun y => ⟨(Finset.mem_image.mp y.property).choose,
            (Finset.mem_image.mp y.property).choose_spec.1⟩) from
        Matrix.ext fun x y => by
          simp only [communicationMatrix_apply, Matrix.submatrix_apply, hfg,
            (Finset.mem_image.mp x.property).choose_spec.2,
            (Finset.mem_image.mp y.property).choose_spec.2]) ▸
      Matrix.rank_submatrix_le_of_finite_width _ _ _)
    ((show (communicationMatrix K fun (x' : S') (y' : T') => g x'.val y'.val) =
        (communicationMatrix K fun (x : S'.image repX) (y : T'.image repY) =>
          f x.val y.val).submatrix
            (fun x' => ⟨repX x'.val, Finset.mem_image_of_mem repX x'.property⟩)
            (fun y' => ⟨repY y'.val, Finset.mem_image_of_mem repY y'.property⟩) from
        Matrix.ext fun _ _ => by simp only [communicationMatrix_apply, Matrix.submatrix_apply,
          hfg]) ▸ Matrix.rank_submatrix_le_of_finite_width _ _ _)

private theorem card_filter_mem_image_eq {X X' : Type*} [DecidableEq X] {rep : X' → X}
    (hrep : Function.Injective rep) {S' : Finset X'} {A : Finset X} (hA : A ⊆ S'.image rep) :
    #(S'.filter fun x' => rep x' ∈ A) = #A := by
  rw [← Finset.card_image_of_injective _ hrep]
  exact congrArg Finset.card <| Finset.ext fun x => by
    simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hxA⟩, h⟩ => h ▸ hxA, fun hxA =>
      let ⟨x', hx'S', hx'⟩ := Finset.mem_image.mp (hA hxA)
      ⟨x', ⟨hx'S', hx' ▸ hxA⟩, hx'⟩⟩

/-- Pulling back a Boolean function along injective row and column maps preserves
`SubmatrixMonoDensity`. -/
private theorem SubmatrixMonoDensity.comap_injective {K : Type*} [Field K]
    {X Y X' Y' : Type*} {f : X → Y → Bool} {g : X' → Y' → Bool} {Φ : ℕ → ℕ}
    (hmono : SubmatrixMonoDensity K f Φ) {repX : X' → X} {repY : Y' → Y}
    (hrepX : Function.Injective repX) (hrepY : Function.Injective repY)
    (hfg : ∀ x' y', g x' y' = f (repX x') (repY y')) :
    SubmatrixMonoDensity K g Φ := by
  classical
  intro S' T' hS' hT'
  obtain ⟨A, B, b, hAS, hBT, hconst, hdens⟩ :=
    hmono (S'.image repX) (T'.image repY) (hS'.image repX) (hT'.image repY)
  refine ⟨S'.filter fun x' => repX x' ∈ A, T'.filter fun y' => repY y' ∈ B, b,
    Finset.filter_subset _ _, Finset.filter_subset _ _,
    fun x' hx' y' hy' => hfg x' y' ▸
      hconst _ (Finset.mem_filter.mp hx').2 _ (Finset.mem_filter.mp hy').2, ?_⟩
  rwa [card_filter_mem_image_eq hrepX hAS, card_filter_mem_image_eq hrepY hBT,
    ← Finset.card_image_of_injective S' hrepX, ← Finset.card_image_of_injective T' hrepY,
    ← rank_submatrix_image_eq hfg S' T']

/-- Deduplicating rows and columns of a Boolean function of `K`-rank `r` produces an injective
submatrix on `Fin m × Fin n` with `m, n ≤ 2 ^ r` and `K`-rank at most `r`. -/
private theorem exists_dedup_injective_field (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) :
    ∃ (m n : ℕ) (a : X → Fin m) (b : Y → Fin n) (repX : Fin m → X) (repY : Fin n → Y)
      (g : Fin m → Fin n → Bool),
      m ≤ 2 ^ (communicationMatrix K f).rank ∧
      n ≤ 2 ^ (communicationMatrix K f).rank ∧
      (communicationMatrix K g).rank ≤ (communicationMatrix K f).rank ∧
      Function.Injective repX ∧ Function.Injective repY ∧
      (∀ x y, f x y = g (a x) (b y)) ∧
      (∀ i j, g i j = f (repX i) (repY j)) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let Rset : Finset (Y → Bool) := Finset.univ.image f
  let repR (u : Rset) : X := (Finset.mem_image.mp u.property).choose
  have hrepR (u : Rset) : f (repR u) = u.val := (Finset.mem_image.mp u.property).choose_spec.2
  let f₁T : Y → Rset → Bool := fun y u => u.val y
  let Cset : Finset (Rset → Bool) := Finset.univ.image f₁T
  let repC (v : Cset) : Y := (Finset.mem_image.mp v.property).choose
  have hrepC (v : Cset) : f₁T (repC v) = v.val := (Finset.mem_image.mp v.property).choose_spec.2
  let eX : Rset ≃ Fin #Rset := Fintype.equivFinOfCardEq (Fintype.card_coe Rset)
  let eY : Cset ≃ Fin #Cset := Fintype.equivFinOfCardEq (Fintype.card_coe Cset)
  let repX (i : Fin #Rset) : X := repR (eX.symm i)
  let repY (j : Fin #Cset) : Y := repC (eY.symm j)
  let g (i : Fin #Rset) (j : Fin #Cset) : Bool := (eY.symm j).val (eX.symm i)
  have hfg_rep (i : Fin #Rset) (j : Fin #Cset) : g i j = f (repX i) (repY j) := by
    simpa only [g, repX, repY, f₁T, hrepR] using congrFun (hrepC (eY.symm j)).symm (eX.symm i)
  refine ⟨#Rset, #Cset,
    fun x => eX ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩,
    fun y => eY ⟨f₁T y, Finset.mem_image_of_mem f₁T (Finset.mem_univ y)⟩,
    repX, repY, g, card_image_le_two_pow_rank K f,
    (card_image_le_two_pow_rank K f₁T).trans <| Nat.pow_le_pow_right (by norm_num) <| by
      rw [show communicationMatrix K f₁T = ((communicationMatrix K f).submatrix repR id)ᵀ from
        Matrix.ext fun _ _ => by simp [f₁T, hrepR], Matrix.rank_transpose]
      exact Matrix.rank_submatrix_le_of_finite_width _ _ _,
    (show communicationMatrix K g = (communicationMatrix K f).submatrix repX repY from
      Matrix.ext fun _ _ => by simp [hfg_rep]) ▸ Matrix.rank_submatrix_le_of_finite_width _ _ _,
    fun i₁ i₂ h => eX.symm.injective (Subtype.ext (by simpa only [repX, hrepR] using congrArg f h)),
    fun j₁ j₂ h => eY.symm.injective
      (Subtype.ext (by simpa only [repY, hrepC] using congrArg f₁T h)),
    fun x y => by simp only [g, Equiv.symm_apply_apply, f₁T], hfg_rep⟩

/-- Constant-block strip rank split specialized to `communicationMatrix K` on `S × T`. -/
private theorem strip_rank_split_comm {K : Type*} [Field K] {m n r : ℕ}
    (f : Fin m → Fin n → Bool) {S A : Finset (Fin m)} {T B : Finset (Fin n)} {b : Bool}
    (hAS : A ⊆ S) (hBT : B ⊆ T) (hconst : ∀ x ∈ A, ∀ y ∈ B, f x y = b)
    (hrank : (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank ≤ r) :
    (communicationMatrix K fun (x : A) (y : T) => f x.val y.val).rank +
      (communicationMatrix K fun (x : S) (y : B) => f x.val y.val).rank ≤ r + 1 :=
  (Nat.add_le_add
    (Matrix.rank_submatrix_le_of_finite_width
      ((communicationMatrix K fun (x : S) (y : T) => f x.val y.val).submatrix
        (Subtype.val : {x : S | x.val ∈ A} → S) id)
      (fun x : A => (⟨⟨x.val, hAS x.property⟩, x.property⟩ : {x : S | x.val ∈ A})) id)
    (Matrix.rank_submatrix_le_of_finite_width
      ((communicationMatrix K fun (x : S) (y : T) => f x.val y.val).submatrix
        id (Subtype.val : {y : T | y.val ∈ B} → T))
      id (fun y : B => (⟨⟨y.val, hBT y.property⟩, y.property⟩ : {y : T | y.val ∈ B})))).trans <|
  (Matrix.rank_submatrix_add_le_of_eq_const _ {x : S | x.val ∈ A} {y : T | y.val ∈ B}
    (if b then 1 else 0) fun x hx y hy => by
      simp only [communicationMatrix_apply, hconst x.val hx y.val hy]).trans
    (Nat.add_le_add_right hrank 1)

/-- Peeling a subset `A ⊆ S` from a dense rectangle `A × B ⊆ S × T` shrinks the peeling potential
by `(invD - 1) / invD`. -/
private theorem peel_pot_sdiff_lt_one {α β : Type*} [DecidableEq α] {A S : Finset α}
    {B T : Finset β} {invD k : ℕ} (hinv : 1 ≤ invD) (hA_sub : A ⊆ S) (hB_sub : B ⊆ T)
    (hTne : T.Nonempty) (hdens : #S * #T ≤ #A * #B * invD)
    (hpot : ((#S * #T : ℕ) : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ (k + 1) < 1) :
    ((#(S \ A) * #T : ℕ) : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ k < 1 := by
  have hA_ge : #S ≤ #A * invD := Nat.le_of_mul_le_mul_right
    (hdens.trans <| by nlinarith [Nat.mul_le_mul_left #A (Finset.card_le_card hB_sub)])
    (Finset.card_pos.mpr hTne)
  have hstep : ((#(S \ A) * #T : ℕ) : ℝ) ≤
      ((#S * #T : ℕ) : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    cast_linarith [show #(S \ A) * #T * invD ≤ #S * #T * (invD - 1) by
      simpa [mul_right_comm] using Nat.mul_le_mul_right #T
        (show #(S \ A) * invD ≤ #S * (invD - 1) by
          nlinarith [Finset.card_sdiff_add_card_eq_card hA_sub, Nat.sub_add_cancel hinv])]
  exact (mul_le_mul_of_nonneg_right hstep (by positivity)).trans_lt
    (by rwa [mul_assoc, ← pow_succ'])

/-- Greedy strip-peeling decomposition over any field `K` for a single function `f` whose
submatrices of `K`-rank at most `r` admit monochromatic rectangles of inverse density `≤ invD`. -/
private theorem exists_strip_peeling_field (K : Type*) [Field K] {m n r invD : ℕ}
    (hinv : 1 ≤ invD) (f : Fin m → Fin n → Bool)
    (hmono : ∀ (S : Finset (Fin m)) (T : Finset (Fin n)), S.Nonempty → T.Nonempty →
      (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank ≤ r →
      ∃ (A : Finset (Fin m)) (B : Finset (Fin n)) (b : Bool),
        A ⊆ S ∧ B ⊆ T ∧ (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧ #S * #T ≤ #A * #B * invD) :
    ∀ (k : ℕ) (S : Finset (Fin m)) (T : Finset (Fin n)),
      (communicationMatrix K fun (x : S) (y : T) => f x.val y.val).rank ≤ r →
      ((#S * #T : ℕ) : ℝ) * (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ k < 1 →
      ∃ (idxA : Fin m → ℕ) (idxB : Fin n → ℕ)
        (stripA : ℕ → Finset (Fin m)) (stripB : ℕ → Finset (Fin n)),
        (∀ x, idxA x ≤ k) ∧ (∀ y, idxB y ≤ k) ∧
        (∀ i < k,
          (communicationMatrix K fun (x : stripA i) (y : stripB i) => f x.val y.val).rank ≤
            (r + 1) / 2) ∧
        ∀ x ∈ S, ∀ y ∈ T,
          min (idxA x) (idxB y) < k ∧
          x ∈ stripA (min (idxA x) (idxB y)) ∧
          y ∈ stripB (min (idxA x) (idxB y))
  | 0, S, T, _, hpot => by
    rw [pow_zero, mul_one] at hpot
    have hlt : #S * #T < 1 := by exact_mod_cast hpot
    refine ⟨fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => ∅, fun _ => le_rfl, fun _ => le_rfl,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun x hx y hy => ?_⟩
    have := Nat.mul_pos (Finset.card_pos.mpr ⟨x, hx⟩) (Finset.card_pos.mpr ⟨y, hy⟩)
    omega
  | k + 1, S, T, hrank, hpot => by
    classical
    by_cases hST : S.Nonempty ∧ T.Nonempty
    · obtain ⟨hSne, hTne⟩ := hST
      obtain ⟨A, B, b, hA_sub, hB_sub, hconst, hdens⟩ := hmono S T hSne hTne hrank
      have hsplit := strip_rank_split_comm (K := K) f hA_sub hB_sub hconst hrank
      rcases le_or_gt (communicationMatrix K fun (x : A) (y : T) => f x.val y.val).rank
          ((r + 1) / 2) with hrow | hcol
      · obtain ⟨idxA', idxB', stripA', stripB', hleA, hleB, hstrip_r, hcov⟩ :=
          exists_strip_peeling_field K hinv f hmono k (S \ A) T
            ((Matrix.rank_submatrix_le_of_finite_width
              (communicationMatrix K fun (x : S) (y : T) => f x.val y.val)
              (fun x : (S \ A : Finset (Fin m)) => ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)
              id).trans hrank)
            (peel_pot_sdiff_lt_one hinv hA_sub hB_sub hTne hdens hpot)
        refine ⟨fun x => if x ∈ A then 0 else idxA' x + 1, fun y => idxB' y + 1,
          fun | 0 => A | i + 1 => stripA' i, fun | 0 => T | i + 1 => stripB' i,
          fun x => by by_cases hx : x ∈ A <;> simp [hx, hleA x],
          fun y => Nat.succ_le_succ (hleB y),
          fun | 0, _ => hrow | i + 1, hi => hstrip_r i (Nat.lt_of_succ_lt_succ hi),
          fun x hx y hy => ?_⟩
        by_cases hxA : x ∈ A
        · simp [hxA, hy]
        · simpa [hxA, min_add_add_right] using hcov x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩) y hy
      · obtain ⟨idxA', idxB', stripA', stripB', hleA, hleB, hstrip_r, hcov⟩ :=
          exists_strip_peeling_field K hinv f hmono k S (T \ B)
            ((Matrix.rank_submatrix_le_of_finite_width
              (communicationMatrix K fun (x : S) (y : T) => f x.val y.val)
              id (fun y : (T \ B : Finset (Fin n)) =>
                ⟨y.val, (Finset.mem_sdiff.mp y.property).1⟩)).trans hrank)
            (by
              rw [mul_comm #S #(T \ B)]
              exact peel_pot_sdiff_lt_one hinv hB_sub hA_sub hSne
                (by simpa [mul_comm #T #S, mul_comm #B #A] using hdens)
                (by simpa [mul_comm #T #S] using hpot))
        refine ⟨fun x => idxA' x + 1, fun y => if y ∈ B then 0 else idxB' y + 1,
          fun | 0 => S | i + 1 => stripA' i, fun | 0 => B | i + 1 => stripB' i,
          fun x => Nat.succ_le_succ (hleA x),
          fun y => by by_cases hy : y ∈ B <;> simp [hy, hleB y],
          fun | 0, _ => (show (communicationMatrix K fun (x : S) (y : B) => f x.val y.val).rank ≤
              (r + 1) / 2 by omega) | i + 1, hi => hstrip_r i (Nat.lt_of_succ_lt_succ hi),
          fun x hx y hy => ?_⟩
        by_cases hyB : y ∈ B
        · simp [hyB, hx]
        · simpa [hyB, min_add_add_right] using hcov x hx y (Finset.mem_sdiff.mpr ⟨hy, hyB⟩)
    · refine ⟨fun _ => 0, fun _ => 0, fun _ => ∅, fun _ => ∅, fun _ => Nat.zero_le _,
        fun _ => Nat.zero_le _, fun _ _ => ?_, fun x hx y hy => (hST ⟨⟨x, hx⟩, ⟨y, hy⟩⟩).elim⟩
      simp [show (communicationMatrix K fun (x : (∅ : Finset (Fin m)))
        (y : (∅ : Finset (Fin n))) => f x.val y.val) = 0 from
          Matrix.ext fun x => (Finset.notMem_empty x.val x.property).elim]

/-- Initial potential bound for `k = 2 * r * invD` greedy peeling steps on a `≤ 2^r × 2^r` grid. -/
private theorem peel_pot_univ_lt_one {m n r invD : ℕ} (hr : 1 ≤ r) (hinv : 1 ≤ invD)
    (hm : m ≤ 2 ^ r) (hn : n ≤ 2 ^ r) :
    ((#(Finset.univ : Finset (Fin m)) * #(Finset.univ : Finset (Fin n)) : ℕ) : ℝ) *
      (((invD - 1 : ℕ) : ℝ) / (invD : ℝ)) ^ (2 * r * invD) < 1 := by
  simp only [Finset.card_univ, Fintype.card_fin]
  have hmn : ((m * n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
    exact_mod_cast (Nat.mul_le_mul hm hn).trans (by rw [← pow_add, two_mul])
  have hle : ((invD - 1 : ℕ) : ℝ) / (invD : ℝ) ≤ Real.exp (-(invD : ℝ)⁻¹) := by
    rw [Nat.cast_sub hinv, Nat.cast_one, sub_div, div_self (by positivity), one_div,
      sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp _
  refine (mul_le_mul hmn (pow_le_pow_left₀ (by positivity) hle _) (by positivity)
    (by positivity)).trans_lt ?_
  rw [show 2 * r * invD = invD * (2 * r) by ring, pow_mul (Real.exp _), ← mul_pow]
  exact (pow_lt_pow_left₀
    (by real_log [show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9]])
    (by positivity) (by omega)).trans_eq (one_pow _)

/-- Compiling a `k`-strip peeling and per-strip protocols of depth `≤ dSub` into a protocol of
depth at most `2 * Nat.clog 2 (k + 1) + dSub`. -/
private theorem ecomplexityFun_le_of_strip_peeling {m n k dSub : ℕ} {g : Fin m → Fin n → Bool}
    (idxA : Fin m → ℕ) (idxB : Fin n → ℕ)
    (stripA : ℕ → Finset (Fin m)) (stripB : ℕ → Finset (Fin n))
    (hleA : ∀ x, idxA x ≤ k) (hleB : ∀ y, idxB y ≤ k)
    (hcov : ∀ x ∈ (Finset.univ : Finset (Fin m)), ∀ y ∈ (Finset.univ : Finset (Fin n)),
      min (idxA x) (idxB y) < k ∧
        x ∈ stripA (min (idxA x) (idxB y)) ∧ y ∈ stripB (min (idxA x) (idxB y)))
    (hstrip_prot : ∀ i < k, ∃ p : Protocol (Fin m) (Fin n) Bool,
      (∀ x ∈ stripA i, ∀ y ∈ stripB i, p.run x y = g x y) ∧ p.depth ≤ dSub) :
    Protocol.ecomplexityFun g ≤ ((2 * Nat.clog 2 (k + 1) + dSub : ℕ) : ℕ∞) := by
  classical
  let stripP (i : ℕ) : Protocol (Fin m) (Fin n) Bool :=
    if h : i < k then (hstrip_prot i h).choose else Protocol.output false
  let bits := Nat.clog 2 (k + 1)
  obtain ⟨enc⟩ : Nonempty (Fin (k + 1) ↪ BitString bits) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, BitString.card]
      exact Nat.le_pow_clog one_lt_two _)
  let dec : BitString bits → Fin (k + 1) := Function.invFun enc
  have hdec : ∀ j, dec (enc j) = j := Function.leftInverse_invFun enc.injective
  let proto : Protocol (Fin m) (Fin n) Bool :=
    Protocol.aliceSend bits (fun x => enc ⟨idxA x, Nat.lt_succ_of_le (hleA x)⟩) fun mA =>
      Protocol.bobSend bits (fun y => enc ⟨idxB y, Nat.lt_succ_of_le (hleB y)⟩) fun mB =>
        stripP (min (dec mA).val (dec mB).val)
  have hdep : proto.depth ≤ 2 * bits + dSub :=
    (Protocol.depth_aliceSend_le (d := bits + dSub) fun _ =>
      Protocol.depth_bobSend_le (d := dSub) fun _ => by
        dsimp only [stripP]
        split_ifs with h
        · exact (hstrip_prot _ h).choose_spec.2
        · simp).trans (by omega)
  refine (Protocol.ecomplexityFun_le_depth (p := proto) (funext₂ fun x y => ?_)).trans
    (by exact_mod_cast hdep)
  obtain ⟨h, h1, h2⟩ := hcov x (Finset.mem_univ x) y (Finset.mem_univ y)
  simp only [proto, Protocol.run_aliceSend, Protocol.run_bobSend, hdec, stripP, h, ↓reduceDIte]
  exact (hstrip_prot _ h).choose_spec.1 x h1 y h2

/-- Strong-induction core on `Type 0` domains for the submatrix-hereditary Nisan–Wigderson
rank-halving compiler over any field `K`. -/
private theorem ecomplexityFun_le_of_submatrixMonoDensity_rec_type0 (K : Type*) [Field K]
    (Φ : ℕ → ℕ) (hΦ : Monotone Φ) (d : ℕ → ℕ) (hd1 : 2 ≤ d 1)
    (hd : ∀ r ≥ 2, 2 * (Φ r + Nat.clog 2 r + 2) + d ((r + 1) / 2) ≤ d r) :
    ∀ (r : ℕ) {X Y : Type} [Finite X] [Finite Y] (f : X → Y → Bool),
      SubmatrixMonoDensity K f Φ →
      (communicationMatrix K f).rank ≤ r →
      Protocol.ecomplexityFun f ≤ (d r : ℕ∞) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro X Y _ _ f hmono hrank
    have := Fintype.ofFinite Y
    by_cases hr0 : r = 0
    · subst hr0
      refine (Protocol.ecomplexityFun_le_depth (p := Protocol.output false)
        (funext₂ fun x y => ?_)).trans (by simp)
      have h := congrFun (congrFun (Matrix.rank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hrank)) x) y
      cases hfx : f x y <;> simp [hfx] at h ⊢
    · by_cases hr1 : r = 1
      · subst hr1
        exact (ecomplexityFun_le_rank_add_one K f).trans
          (by exact_mod_cast (by omega : (communicationMatrix K f).rank + 1 ≤ d 1))
      · classical
        have := Fintype.ofFinite X
        obtain ⟨m, n, a, b, repX, repY, g, hm, hn, hgrank, hrepX, hrepY, hfg, hgrep⟩ :=
          exists_dedup_injective_field K f
        have hg_mono : SubmatrixMonoDensity K g Φ := hmono.comap_injective hrepX hrepY hgrep
        refine ((show f = fun x y => g (a x) (b y) from funext₂ hfg) ▸
          Protocol.ecomplexityFun_comap_le g a b).trans ?_
        set invD := 2 ^ Φ r
        have hinv : 1 ≤ invD := Nat.one_le_pow _ _ (by norm_num)
        obtain ⟨idxA, idxB, stripA, stripB, hleA, hleB, hstrip_r, hcov⟩ :=
          exists_strip_peeling_field K hinv g
            (fun S T hS hT hSr => by
              obtain ⟨A, B, c, hAS, hBT, hmc, hd'⟩ := hg_mono S T hS hT
              exact ⟨A, B, c, hAS, hBT, hmc,
                hd'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hΦ hSr)))⟩)
            (2 * r * invD) Finset.univ Finset.univ
            ((Matrix.rank_submatrix_le_of_finite_width (communicationMatrix K g)
              Subtype.val Subtype.val).trans
              (hgrank.trans hrank))
            (peel_pot_univ_lt_one (by omega) hinv
              (hm.trans (Nat.pow_le_pow_right (by norm_num) hrank))
              (hn.trans (Nat.pow_le_pow_right (by norm_num) hrank)))
        refine (ecomplexityFun_le_of_strip_peeling (dSub := d ((r + 1) / 2))
          idxA idxB stripA stripB hleA hleB hcov fun i hi => ?_).trans ?_
        · by_cases hne : (stripA i).Nonempty ∧ (stripB i).Nonempty
          · obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hne
            obtain ⟨q, hqrun, hqdep⟩ := Protocol.ecomplexityFun_le_iff.mp <|
              ih ((r + 1) / 2) (by omega) (fun (x : stripA i) (y : stripB i) => g x.val y.val)
                (hg_mono.comap_injective Subtype.val_injective Subtype.val_injective fun _ _ => rfl)
                (hstrip_r i hi)
            exact ⟨q.comap (fun x => if h : x ∈ stripA i then ⟨x, h⟩ else ⟨x₀, hx₀⟩)
              (fun y => if h : y ∈ stripB i then ⟨y, h⟩ else ⟨y₀, hy₀⟩),
              fun x hx y hy => by simpa [hx, hy] using congrFun (congrFun hqrun ⟨x, hx⟩) ⟨y, hy⟩,
              by simpa using hqdep⟩
          · exact ⟨Protocol.output false, fun x hx y hy => (hne ⟨⟨x, hx⟩, ⟨y, hy⟩⟩).elim, by simp⟩
        · have hbits : Nat.clog 2 (2 * r * invD + 1) ≤ Φ r + Nat.clog 2 r + 2 :=
            Nat.clog_le_of_le_pow <| by
              have hmul := Nat.mul_le_mul_right invD (Nat.le_pow_clog one_lt_two r)
              dsimp only [invD] at hinv hmul ⊢
              rw [pow_add, pow_add, mul_comm (2 ^ Φ r)]
              nlinarith [show 1 ≤ r by omega]
          have hstep := hd r (by omega)
          exact_mod_cast
            (by omega : 2 * Nat.clog 2 (2 * r * invD + 1) + d ((r + 1) / 2) ≤ d r)

/-- **Submatrix-hereditary Nisan–Wigderson rank-halving recurrence compiler** (after
[NisanWigderson1995, Theorem 2]) over any field `K`: if every nonempty submatrix of `f` of
`K`-rank `r'` contains a monochromatic rectangle of density at least `2 ^ (-Φ r')` for a monotone
`Φ`, and `d : ℕ → ℕ` satisfies `2 ≤ d 1` and
`2 * (Φ r' + ⌈log₂ r'⌉ + 2) + d ((r' + 1) / 2) ≤ d r'` for all `r' ≥ 2`, then
`Protocol.ecomplexityFun f ≤ d r` whenever `(communicationMatrix K f).rank ≤ r`. -/
theorem ecomplexityFun_le_of_submatrixMonoDensity_rec (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool)
    (Φ : ℕ → ℕ) (hΦ : Monotone Φ) (d : ℕ → ℕ) (hd1 : 2 ≤ d 1)
    (hd : ∀ r ≥ 2, 2 * (Φ r + Nat.clog 2 r + 2) + d ((r + 1) / 2) ≤ d r)
    (hmono : SubmatrixMonoDensity K f Φ)
    (r : ℕ) (hrank : (communicationMatrix K f).rank ≤ r) :
    Protocol.ecomplexityFun f ≤ (d r : ℕ∞) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  obtain ⟨m, n, a, b, repX, repY, g, _, _, hgrank, hrepX, hrepY, hfg, hgrep⟩ :=
    exists_dedup_injective_field K f
  exact ((show f = fun x y => g (a x) (b y) from funext₂ hfg) ▸
      Protocol.ecomplexityFun_comap_le g a b).trans
    (ecomplexityFun_le_of_submatrixMonoDensity_rec_type0 K Φ hΦ d hd1 hd r g
      (hmono.comap_injective hrepX hrepY hgrep) (hgrank.trans hrank))

/-- **Submatrix-hereditary Nisan–Wigderson protocol bound** (after [NisanWigderson1995, Theorem 2])
over any field `K`: if `f` satisfies `SubmatrixMonoDensity K f Φ` for a monotone `Φ`, then
`D(f) ≤ 2 * ⌈log₂ r⌉ * (Φ r + ⌈log₂ r⌉ + 2) + 2` for `r = rank_K (communicationMatrix K f)`. -/
theorem ecomplexityFun_le_of_submatrixMonoDensity (K : Type*) [Field K]
    {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool)
    (Φ : ℕ → ℕ) (hΦ : Monotone Φ) (hmono : SubmatrixMonoDensity K f Φ) :
    Protocol.ecomplexityFun f ≤
      ((2 * Nat.clog 2 (communicationMatrix K f).rank *
        (Φ (communicationMatrix K f).rank + Nat.clog 2 (communicationMatrix K f).rank + 2) + 2 :
        ℕ) : ℕ∞) := by
  let d : ℕ → ℕ := fun r => 2 * Nat.clog 2 r * (Φ r + Nat.clog 2 r + 2) + 2
  refine ecomplexityFun_le_of_submatrixMonoDensity_rec K f Φ hΦ d (by simp [d]) ?_ hmono
    (communicationMatrix K f).rank le_rfl
  intro r hr
  have hclog_half : Nat.clog 2 ((r + 1) / 2) + 1 ≤ Nat.clog 2 r := by
    conv_rhs => rw [Nat.clog_of_one_lt one_lt_two (by omega)]
    exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
  have hΦ_half : Φ ((r + 1) / 2) ≤ Φ r := hΦ (by omega)
  have hclog_le : Nat.clog 2 ((r + 1) / 2) ≤ Nat.clog 2 r := Nat.clog_mono_right 2 (by omega)
  dsimp only [d]
  nlinarith

end NisanWigderson

/-! ### Singular value decomposition and Sheppard hyperplane rounding -/

section LovettSheppard

/-- Immediate `0`-monochromatic termination when `4 √(p * R) < 1`. -/
private theorem exists_zero_rectangle_of_small_density {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (R : ℕ)
    (hR : (communicationMatrix ℝ f).rank ≤ R)
    (hp0 : 0 < (#{q : X × Y | f q.1 q.2 = true} : ℝ))
    (hsmall : 4 * √(((#{q : X × Y | f q.1 q.2 = true} : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) * R) < 1) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, f x y = false) ∧
      Fintype.card X * Fintype.card Y ≤ #A * #B * 2 := by
  classical
  obtain ⟨emb⟩ := exists_balanced_embedding f R rfl hR hp0
  refine ⟨emb.rows, emb.cols, fun x hx y hy => ?_, by
    exact_mod_cast (by
      nlinarith [mul_le_mul emb.card_rows emb.card_cols (by positivity) (by positivity)] :
        (Fintype.card X : ℝ) * Fintype.card Y ≤ (#emb.rows : ℝ) * #emb.cols * 2)⟩
  by_contra hne
  have hcs := emb.dot_eq x y ▸
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (emb.leftVec x) (emb.rightVec y)
  have hprod := mul_le_mul (emb.left_norm_le x hx) (emb.right_norm_le y hy)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  simp only [communicationMatrix_apply, Bool.eq_true_of_not_eq_false hne, ↓reduceIte,
    one_pow] at hcs
  nlinarith [Real.sqrt_nonneg (((#{q : X × Y | f q.1 q.2 = true} : ℝ) /
    ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) * R)]

/-- For every `r ≥ 1`, `√(r + 1) ≤ 2 * Nat.sqrt r`. -/
private theorem sqrt_succ_le_two_natSqrt {r : ℕ} (hr : 1 ≤ r) :
    √((r + 1 : ℕ) : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    have h1 : r + 1 ≤ 4 * (Nat.sqrt r) ^ 2 := by
      nlinarith [Nat.sqrt_pos.mpr hr, Nat.lt_succ_sqrt' r]
    have h2 : ((r + 1 : ℕ) : ℝ) ≤ 4 * (Nat.sqrt r : ℝ) ^ 2 := by cast_linarith [h1]
    linarith⟩

/-- Restricting `f` to `A × B` preserves the `1`-density halving bound on subtype domains. -/
private theorem submatrix_true_density_le {X Y : Type*} (f : X → Y → Bool)
    {A : Finset X} {B : Finset Y} (hAne : A.Nonempty) (hBne : B.Nonempty) {p : ℝ} {s : ℕ}
    (hdens : p ≤ (1 / 2 : ℝ) ^ (s + 1))
    (hdens1 : (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) < (p / 2) * (#A * #B : ℝ)) :
    (#{q : A × B | f q.1.val q.2.val = true} : ℝ) / (Fintype.card A * Fintype.card B : ℝ) ≤
      (1 / 2 : ℝ) ^ ((s + 1) + 1) := by
  classical
  have hcard_eq : #{q : A × B | f q.1.val q.2.val = true} =
      #((A ×ˢ B).filter fun q => f q.1 q.2 = true) := by
    rw [← Finset.card_image_of_injective _ (f := fun q : A × B => (q.1.val, q.2.val))
      fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))]
    exact congrArg Finset.card <| Finset.ext fun ⟨x, y⟩ => by simp [and_comm]
  rw [hcard_eq, Fintype.card_coe, Fintype.card_coe, div_le_iff₀ (by
    exact_mod_cast Nat.mul_pos (Finset.card_pos.mpr hAne) (Finset.card_pos.mpr hBne)), pow_succ]
  nlinarith [show (0 : ℝ) ≤ (#A : ℝ) * #B by positivity]

/-- Per-round hyperplane count bound: `⌈3 π (ln 2) * 4 √(p R)⌉ ≤ 28 √R (1 / √2)^{s+1} + 1`. -/
private theorem ceil_hyperplanes_le_geom {p : ℝ} {R s : ℕ}
    (hdens : p ≤ (1 / 2 : ℝ) ^ (s + 1)) :
    (Nat.ceil (3 * Real.pi * Real.log 2 * (4 * √(p * R))) : ℝ) ≤
      28 * √(R : ℝ) * (1 / √2) ^ (s + 1) + 1 := by
  have hpi : 3 * Real.pi * Real.log 2 < 7 := by
    nlinarith [Real.pi_lt_d2, Real.log_two_lt_d9, Real.pi_pos,
      Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hsqrt_le : √(p * R) ≤ √(R : ℝ) * (1 / √2) ^ (s + 1) :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hdens (Nat.cast_nonneg R))).trans_eq <| by
      rw [mul_comm, Real.sqrt_mul (Nat.cast_nonneg R),
        show √((1 / 2 : ℝ) ^ (s + 1)) = (1 / √2) ^ (s + 1) by real_log]
  nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.pi * Real.log 2 * (4 * √(p * R)) by positivity),
    Real.sqrt_nonneg (p * R)]

/-- Iterated density halving: if `f` has real rank at most `R ≥ 1` and `1`-density at most
`2 ^ (-(s + 1))`, then `f` contains a `false`-monochromatic rectangle of density at least
`2 ^ (-E)` where `E ≤ 1 + ∑ i ∈ Ico s (log₂ (16 R)), (56 √R (1 / √2) ^ (i + 1) + 7)`. -/
private theorem exists_zero_rectangle_iter (R : ℕ) (hR1 : 1 ≤ R) (fuel s : ℕ)
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hrank : (communicationMatrix ℝ f).rank ≤ R) (hs : s + fuel = Nat.log 2 (16 * R))
    (hdens : (#{q : X × Y | f q.1 q.2 = true} : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) ≤
      (1 / 2 : ℝ) ^ (s + 1)) :
    ∃ (A : Finset X) (B : Finset Y) (E : ℕ),
      (∀ x ∈ A, ∀ y ∈ B, f x y = false) ∧
      Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ E ∧
      (E : ℝ) ≤ 1 + ∑ i ∈ Finset.Ico s (Nat.log 2 (16 * R)),
        (56 * √(R : ℝ) * (1 / √2) ^ (i + 1) + 7) := by
  classical
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico s (Nat.log 2 (16 * R)),
      (56 * √(R : ℝ) * (1 / √2) ^ (i + 1) + 7) :=
    Finset.sum_nonneg fun _ _ => by positivity
  by_cases hp0 : #{q : X × Y | f q.1 q.2 = true} = 0
  · exact ⟨Finset.univ, Finset.univ, 0,
      fun x _ y _ => by simpa [← Finset.card_eq_zero.mp hp0] using Finset.notMem_empty (x, y),
      by simp, by simpa only [Nat.cast_zero] using add_nonneg zero_le_one hsum_nn⟩
  have hp_pos : (0 : ℝ) < #{q : X × Y | f q.1 q.2 = true} :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
  set p : ℝ := (#{q : X × Y | f q.1 q.2 = true} : ℝ) / (Fintype.card X * Fintype.card Y : ℝ)
  by_cases hL2 : 1 ≤ 4 * √(p * R)
  · cases fuel with
    | zero =>
      have hpow : (16 * R : ℝ) < (2 : ℝ) ^ (s + 1) := by
        exact_mod_cast ((by omega : s = Nat.log 2 (16 * R)) ▸
          Nat.lt_pow_succ_log_self one_lt_two (16 * R))
      have hp2 : p * (2 : ℝ) ^ (s + 1) ≤ 1 := by
        simpa [one_div_pow, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ (s + 1) ≠ 0)] using
          mul_le_mul_of_nonneg_right hdens (show (0 : ℝ) ≤ (2 : ℝ) ^ (s + 1) by positivity)
      have hp_gt : 0 < p := div_pos hp_pos
        (by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos)
      nlinarith [Real.sq_sqrt (show 0 ≤ p * R by positivity)]
    | succ fuel =>
      have hp_half : p ≤ 1 / 2 := hdens.trans <|
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ s + 1)).trans_eq
          (pow_one _)
      obtain ⟨A, B, hAne, hBne, harea1, hdens1⟩ :=
        exists_subrectangle_density_halved f R rfl hrank hp_pos hp_half hL2
      set T : ℕ := Nat.ceil (3 * Real.pi * Real.log 2 * (4 * √(p * R)))
      have : Nonempty A := hAne.to_subtype
      have : Nonempty B := hBne.to_subtype
      obtain ⟨A', B', E', hmono', harea', hE'⟩ :=
        exists_zero_rectangle_iter R hR1 fuel (s + 1) (fun (x : A) (y : B) => f x.val y.val)
          ((Matrix.rank_submatrix_le_of_finite_width (communicationMatrix ℝ f)
            Subtype.val Subtype.val).trans hrank)
          (by omega) (submatrix_true_density_le f hAne hBne hdens hdens1)
      refine ⟨A'.image Subtype.val, B'.image Subtype.val, (2 * T + 5) + E',
        by simpa only [Finset.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] using hmono', ?_, ?_⟩
      · rw [Fintype.card_coe, Fintype.card_coe] at harea'
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injective _ Subtype.val_injective, pow_add]
        exact (by exact_mod_cast harea1 :
          Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ (2 * T + 5)).trans <|
            (Nat.mul_le_mul_right _ harea').trans_eq (by ring)
      · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : s < Nat.log 2 (16 * R))]
        cast_linarith [ceil_hyperplanes_le_geom (R := R) (s := s) hdens, hE']
  · obtain ⟨A, B, hmono, harea⟩ :=
      exists_zero_rectangle_of_small_density f R hrank hp_pos (not_le.mp hL2)
    exact ⟨A, B, 1, hmono, by simpa using harea, by simpa using hsum_nn⟩
termination_by fuel

/-- Geometric series bound: `∑ i ∈ range m, (1 / √2) ^ (i + 1) < 5 / 2`. -/
private theorem sum_inv_sqrt_two_pow_lt (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / √2 : ℝ) ^ (i + 1) < 5 / 2 := by
  have hsqrt2 : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have htel : (√2 - 1) * ∑ i ∈ Finset.range m, (1 / √2 : ℝ) ^ (i + 1) = 1 - (1 / √2 : ℝ) ^ m := by
    rw [Finset.mul_sum, show (1 : ℝ) - (1 / √2 : ℝ) ^ m = (1 / √2 : ℝ) ^ 0 - (1 / √2 : ℝ) ^ m by
        rw [pow_zero],
      ← Finset.sum_range_sub' (fun i => (1 / √2 : ℝ) ^ i) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ', sub_mul, one_mul, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / √2) m]

/-- Elementary quadratic-vs-exponential bound: `(s + 1) ^ 2 ≤ 2 ^ (2 * s)` for every `s ≥ 1`. -/
private theorem sq_succ_le_two_pow_two_mul {s : ℕ} (hs : 1 ≤ s) : (s + 1) ^ 2 ≤ 2 ^ (2 * s) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s _ ih =>
    rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
    nlinarith

/-- For every `r ≥ 1`, `Nat.log 2 (r + 1) ≤ 2 * Nat.sqrt r`. -/
private theorem log_succ_le_two_natSqrt {r : ℕ} (hr : 1 ≤ r) :
    Nat.log 2 (r + 1) ≤ 2 * Nat.sqrt r :=
  Nat.lt_succ_iff.mp <| Nat.log_lt_of_lt_pow (by omega) <|
    lt_of_le_of_lt (Nat.lt_succ_sqrt' r) <|
      (sq_succ_le_two_pow_two_mul (Nat.sqrt_pos.mpr hr)).trans_lt
        (Nat.pow_lt_pow_right one_lt_two (by omega))

/-- Summing the geometric exponent series yields `E ≤ 323 * Nat.sqrt r`. -/
private theorem monochromatic_exponent_le {r E : ℕ} (hr1 : 1 ≤ r)
    (hE : (E : ℝ) ≤ 1 + ∑ i ∈ Finset.Ico 0 (Nat.log 2 (16 * (r + 1))),
      (56 * √((r + 1 : ℕ) : ℝ) * (1 / √2) ^ (i + 1) + 7)) :
    E ≤ 323 * Nat.sqrt r := by
  have hlog16 : Nat.log 2 (16 * (r + 1)) ≤ Nat.log 2 (r + 1) + 4 :=
    Nat.lt_succ_iff.mp <| Nat.log_lt_of_lt_pow (by omega) <| by
      have := Nat.lt_pow_succ_log_self one_lt_two (r + 1)
      rw [show (Nat.log 2 (r + 1) + 4).succ = (Nat.log 2 (r + 1)).succ + 4 by omega, pow_add]
      omega
  rw [Nat.Ico_zero_eq_range, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at hE
  have h1 := mul_le_mul_of_nonneg_left (sum_inv_sqrt_two_pow_lt (Nat.log 2 (16 * (r + 1)))).le
    (show 0 ≤ 56 * √((r + 1 : ℕ) : ℝ) by positivity)
  exact_mod_cast (by
    cast_linarith [hE, h1, hlog16, sqrt_succ_le_two_natSqrt hr1, log_succ_le_two_natSqrt hr1,
      Nat.sqrt_pos.mpr hr1] : (E : ℝ) ≤ (323 * Nat.sqrt r : ℕ))

/-- Complementing a Boolean matrix increases its real rank by at most `1` and complements its
`true`-density. -/
private theorem rank_and_density_not {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool)
    (hp : ¬(#{q : X × Y | f q.1 q.2 = true} : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) ≤ 1 / 2) :
    (communicationMatrix ℝ fun x y => !f x y).rank ≤ (communicationMatrix ℝ f).rank + 1 ∧
      (#{q : X × Y | (!f q.1 q.2) = true} : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) ≤ 1 / 2 := by
  classical
  refine ⟨(show (communicationMatrix ℝ fun x y => !f x y) =
      Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ)) - communicationMatrix ℝ f from
      Matrix.ext fun x y => by cases h : f x y <;> simp [h, Matrix.vecMulVec]) ▸
      (Matrix.rank_sub_le _ _).trans <| by
        have := Matrix.rank_vecMulVec_le (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))
        omega, ?_⟩
  have hcomp : #{q : X × Y | (!f q.1 q.2) = true} + #{q : X × Y | f q.1 q.2 = true} =
      Fintype.card X * Fintype.card Y := by
    simpa only [Bool.not_eq_true', Finset.univ_product_univ, Finset.card_univ] using
      card_filter_false_add_card_filter_true f Finset.univ Finset.univ
  have hNpos : (0 : ℝ) < Fintype.card X * Fintype.card Y := by
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  rw [div_le_iff₀ hNpos]
  cast_linarith [hcomp, (lt_div_iff₀ hNpos).mp (not_le.mp hp)]

/-- **Large monochromatic rectangles for low-rank Boolean matrices**
[SudakovTomon2025, Theorem 1.1]: every Boolean function `f : X → Y → Bool` on finite sets whose
real communication matrix has rank `r` contains a monochromatic rectangle `A × B` of density at
least `2 ^ (-(323 * Nat.sqrt r))`. This strengthens the `2 ^ (-O(√r log r))` bound of [Lovett2016]
via a self-contained SVD and Sheppard Gaussian hyperplane rounding proof. -/
theorem exists_monochromatic_rectangle_of_rank {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = b) ∧
      Fintype.card X * Fintype.card Y ≤
        #A * #B * 2 ^ (323 * Nat.sqrt (communicationMatrix ℝ f).rank) := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨∅, ∅, false, fun x hx => (Finset.notMem_empty x hx).elim, by simp⟩
  rcases isEmpty_or_nonempty Y with _ | _
  · exact ⟨∅, ∅, false, fun x hx => (Finset.notMem_empty x hx).elim, by simp⟩
  set r := (communicationMatrix ℝ f).rank
  by_cases hr0 : r = 0
  · refine ⟨Finset.univ, Finset.univ, false, fun x _ y _ => ?_, by simp [hr0]⟩
    have hxy := congrFun (congrFun (Matrix.rank_eq_zero_iff.mp hr0) x) y
    cases h : f x y <;> simp [h] at hxy ⊢
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hstep {g : X → Y → Bool} (hgr : (communicationMatrix ℝ g).rank ≤ r + 1)
      (hgd : (#{q : X × Y | g q.1 q.2 = true} : ℝ) / (Fintype.card X * Fintype.card Y : ℝ) ≤
        1 / 2) :
      ∃ (A : Finset X) (B : Finset Y), (∀ x ∈ A, ∀ y ∈ B, g x y = false) ∧
        Fintype.card X * Fintype.card Y ≤ #A * #B * 2 ^ (323 * Nat.sqrt r) := by
    obtain ⟨A, B, E, hmono, harea, hE⟩ := exists_zero_rectangle_iter (r + 1) (by omega)
      (Nat.log 2 (16 * (r + 1))) 0 g hgr (by omega) (by simpa using hgd)
    exact ⟨A, B, hmono, harea.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by norm_num) (monochromatic_exponent_le hr1 hE)))⟩
  by_cases hp : (#{q : X × Y | f q.1 q.2 = true} : ℝ) /
      (Fintype.card X * Fintype.card Y : ℝ) ≤ 1 / 2
  · obtain ⟨A, B, hmono, harea⟩ := hstep (by omega) hp
    exact ⟨A, B, false, hmono, harea⟩
  · obtain ⟨hgrank, hgdens⟩ := rank_and_density_not f hp
    obtain ⟨A, B, hmono, harea⟩ := hstep hgrank hgdens
    exact ⟨A, B, true, fun x hx y hy => by simpa using hmono x hx y hy, harea⟩

end LovettSheppard

/-! ### Main `O(√r)` communication complexity upper bound -/

section MainTheorem

/-- Every Boolean function satisfies `SubmatrixMonoDensity ℝ f (fun r => 323 * Nat.sqrt r)`. -/
private theorem submatrixMonoDensity_sqrt_rank {X Y : Type*} (f : X → Y → Bool) :
    SubmatrixMonoDensity ℝ f (fun r => 323 * Nat.sqrt r) := by
  classical
  intro S T _ _
  obtain ⟨A₀, B₀, b, hmono, hdens⟩ :=
    exists_monochromatic_rectangle_of_rank fun (x : S) (y : T) => f x.val y.val
  refine ⟨A₀.image Subtype.val, B₀.image Subtype.val, b,
    Finset.image_subset_iff.mpr fun x' _ => x'.property,
    Finset.image_subset_iff.mpr fun y' _ => y'.property,
    by simpa only [Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] using hmono,
    by simpa only [Finset.card_image_of_injective _ Subtype.val_injective,
      Fintype.card_coe] using hdens⟩

/-- **Root-of-rank upper bound on deterministic communication complexity**
[SudakovTomon2025, Theorem 1.1 and §1]: every Boolean function `f : X → Y → Bool` on finite sets
whose real communication matrix has rank `r` has deterministic communication complexity at most
`8000 * Nat.sqrt r`. This strengthens the `O(√r log r)` upper bound of [Lovett2016, Theorem 1.1]. -/
theorem ecomplexityFun_le_sqrt_rank {X Y : Type*} [Finite X] [Finite Y] (f : X → Y → Bool) :
    Protocol.ecomplexityFun f ≤
      ((8000 * Nat.sqrt (communicationMatrix ℝ f).rank : ℕ) : ℕ∞) := by
  let Φ : ℕ → ℕ := fun r => 323 * Nat.sqrt r
  let d : ℕ → ℕ := fun r => Nat.floor (4000 * √(r : ℝ))
  have hd : ∀ r ≥ 2, 2 * (Φ r + Nat.clog 2 r + 2) + d ((r + 1) / 2) ≤ d r := by
    intro r hr
    refine Nat.le_floor ?_
    have hsqrt_le : (Nat.sqrt r : ℝ) ≤ √(r : ℝ) := Real.le_sqrt_of_sq_le <| by
      simpa only [sq, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr (Nat.sqrt_le r)
    have hclog : Nat.clog 2 r ≤ 2 * Nat.sqrt r := Nat.clog_le_of_le_pow <|
      le_trans (Nat.lt_succ_sqrt' r).le (sq_succ_le_two_pow_two_mul (Nat.sqrt_pos.mpr (by omega)))
    have h1_le_sqrt : (1 : ℝ) ≤ √(r : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ≤ r by omega))
    have hhalf : √((((r + 1) / 2 : ℕ) : ℝ)) ≤ (5 / 6 : ℝ) * √(r : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 6), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by cast_linarith [show 3 * ((r + 1) / 2) ≤ 2 * r by omega])
    dsimp only [Φ]
    cast_linarith [hsqrt_le, hclog, h1_le_sqrt, hhalf,
      Nat.floor_le (show 0 ≤ 4000 * √((((r + 1) / 2 : ℕ) : ℝ)) by positivity)]
  refine (ecomplexityFun_le_of_submatrixMonoDensity_rec ℝ f Φ
    (fun _ _ h => Nat.mul_le_mul_left 323 (Nat.sqrt_le_sqrt h)) d (Nat.le_floor (by norm_num)) hd
    (submatrixMonoDensity_sqrt_rank f) (communicationMatrix ℝ f).rank le_rfl).trans ?_
  set r := (communicationMatrix ℝ f).rank
  suffices hle : d r ≤ 8000 * Nat.sqrt r by exact_mod_cast hle
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · simp [d, hr0]
  exact_mod_cast (by
    cast_linarith [(Real.sqrt_le_sqrt
        (show (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ r)).trans
        (sqrt_succ_le_two_natSqrt hr0),
      Nat.floor_le (show 0 ≤ 4000 * √(r : ℝ) by positivity)] :
      (d r : ℝ) ≤ (8000 * Nat.sqrt r : ℕ))

end MainTheorem

end Cslib.Communication
