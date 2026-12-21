/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Crypto.Primitives.PRG.Nisan
public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import Cslib.Crypto.Primitives.PRG.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import CslibFrontier.Crypto.Primitives.PRG.Deterministic
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Impagliazzo–Nisan–Wigderson expander-walk PRG for read-once branching programs

The Impagliazzo–Nisan–Wigderson (INW) generator [ImpagliazzoNisanWigderson1994] stretches a seed
through a `k`-level tower of regular expanders (`Cslib.Crypto.PRG.INW.Tower`) into `2 ^ k` symbols
of an alphabet `X`:

`INW₀(x) = [x]`, `INW_{j+1}(v, i) = INW_j(v) ++ INW_j(G_{j+1}.neighbor v i)`,

where `G_{j+1} : RotationMap V_j D_{j+1}` is a regular multigraph on the level-`j` seed space `V_j`
with edge-label set `D_{j+1}` and spectral expansion `λ_{j+1} = G_{j+1}.spectralExpansion`.
Unlike Nisan's hash generator [Nisan1992] (`CslibFrontier.Crypto.Primitives.PRG.Nisan`), where both
recursive halves reuse the same pairwise-independent hash seeds, the INW generator derives the right
half's seed by taking a single expander step from the left half's seed
[HatamiHoza2024, Section 3.2] [Vadhan2012, Section 8.2.1].

## Proof

1. **Single-step ROBP expander-mixing bound (`abs_sum_indicator_inwStep_sub_le`,
   `l1_inwStep_sub_le`):**
   Given a `D`-regular rotation map `G` on `V` with spectral expansion `λ` and any two families of
   row-stochastic transition matrices `A, B : V → S → S → ℝ` on `w = |S|` states, define the
   expander-coupled transition matrix
   `M_INW(s, t) = 𝔼_{v, i} ∑_m A(v, s, m) B(G.neighbor v i, m, t)`
   and the independent product `M_ind(s, t) = ∑_m (𝔼_v A(v, s, m)) (𝔼_u B(u, m, t))`. For any start
   distribution `π` and any test function `φ : S → [0, 1]`, writing `f_m(v) = ∑_s π(s) A(v, s, m)`
   and `g_m(u) = ∑_t B(u, m, t) φ(t)` expresses the error as
   `∑_m (𝔼_v [f_m(v) · (G.walk g_m)(v)] - (𝔼 f_m)(𝔼 g_m))`. Applying the bilinear expander mixing
   lemma (`Cslib.RotationMap.sq_expect_mul_walk_pow_sub_le`), the bounds `Var(g_m) ≤ 1 / 4` and
   `∑_m Var(f_m) ≤ 1`, and Cauchy–Schwarz yields
   `|π (M_INW - M_ind) φ| ≤ λ √w / 2` and `‖π (M_INW - M_ind)‖₁ ≤ λ √w`.
2. **Recursive `k`-level ROBP fooling bound (`l1_foldlIdx_blocks_sub_le`,
   `abs_dens_foldlIdx_blocks_sub_le`, `abs_dens_eval_blocks_sub_le`, `secure_generator`):**
   By induction on the tower `T : Tower X k V`, the `ℓ¹` error between the final-state distribution
   under `T.blocks` and under `2 ^ k` independent uniform letters is at most `√w · T.errSum`, where
   `T.errSum = ∑_{j=1}^k 2 ^ (k - j) λ_j` (at most `(2 ^ k - 1) λ` when every level satisfies
   `λ_j ≤ λ`), and the acceptance-probability error on any `ReadOnceProgram (2 ^ k) S X` is at most
   `√w · T.errSum / 2`.
3. **Seed length (`seedBits_eq_logb_card`):**
   `T.seedBits = log₂ |X| + ∑_{j=1}^k log₂ |D_j| = log₂ |V|`.

## Scope

All error bounds in this module are completely unconditional and apply to arbitrary finite
`Cslib.RotationMap` expanders and arbitrary time-dependent / standard-order read-once branching
programs (`Cslib.BranchingPrograms.ReadOnceProgram`, `Cslib.Crypto.PRG.IsReadOnceTest`). All
security theorems in this module are **distributional PRG security bounds** (`Generator.Secure`
against `IsReadOnceTest`) and do not certify uniform logspace or `MultiTapeTM` evaluation time or
space. Explicit construction of a poly-time expander family with degree `O(λ⁻²)` is orthogonal and
not repeated here; see `CslibFrontier.Foundations.Combinatorics.Expander.Family` for concrete
expander families.

## Main definitions

* `Cslib.Crypto.PRG.INW.Tower`: `k`-level tower of regular rotation-map expanders over `X`.
* `Cslib.Crypto.PRG.INW.Tower.blocks`, `Cslib.Crypto.PRG.INW.Tower.generator`: the `2 ^ k`-symbol
  INW generator.
* `Cslib.Crypto.PRG.INW.Tower.errSum`, `Cslib.Crypto.PRG.INW.Tower.seedBits`,
  `Cslib.Crypto.PRG.INW.Tower.AllSpectralLe`: weighted spectral error sum, seed bit count, and
  uniform spectral-expansion predicate.

## Main results

* `Cslib.Crypto.PRG.INW.abs_sum_indicator_inwStep_sub_le`,
  `Cslib.Crypto.PRG.INW.l1_inwStep_sub_le`: sharp single-step ROBP expander-mixing bounds
  (`≤ λ √w / 2` for `[0, 1]` tests, `≤ λ √w` in `ℓ¹`).
* `Cslib.Crypto.PRG.INW.l1_foldlIdx_blocks_sub_le`,
  `Cslib.Crypto.PRG.INW.abs_dens_foldlIdx_blocks_sub_le`,
  `Cslib.Crypto.PRG.INW.abs_dens_eval_blocks_sub_le`: `k`-level ROBP fooling bounds.
* `Cslib.Crypto.PRG.INW.secure_generator`: `Cslib.Crypto.PRG.Generator.Secure` against
  `IsReadOnceTest w`.
* `Cslib.Crypto.PRG.INW.Tower.seedBits_eq_logb_card`: exact additive seed-length formula.

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [P. Hatami, W. Hoza, *Paradigms for Unconditional Pseudorandom Generators*][HatamiHoza2024],
  Section 3.2
* [S. Vadhan, *Pseudorandomness*][Vadhan2012], Section 8.2.1
-/

public section

namespace Cslib.Crypto.PRG.INW

open Cslib Cslib.BranchingPrograms Cslib.RotationMap Finset
open scoped BigOperators NNReal

/-! ### Expander towers and the INW generator -/

/-- A `k`-level tower of regular expanders over alphabet `X`, indexed by its seed space `V`:
level `0` has seed space `X`; level `k + 1` extends a `k`-level tower of seed space `V` by a
`D`-regular rotation map `G : RotationMap V D`, yielding seed space `V × D`. -/
inductive Tower (X : Type) : ℕ → Type → Type 1
  | base : Tower X 0 X
  | step {k : ℕ} {V D : Type} [Fintype V] [Fintype D] [Nonempty D]
      (prev : Tower X k V) (G : RotationMap V D) : Tower X (k + 1) (V × D)

namespace Tower

variable {X : Type}

/-- The `2 ^ k` output symbols of the INW generator defined by expander tower `T`. -/
def blocks : {k : ℕ} → {V : Type} → Tower X k V → V → Fin (2 ^ k) → X
  | _, _, .base, x, _ => x
  | _, _, @Tower.step _ _ _ _ _ _ _ prev G, p, j =>
    Fin.append (prev.blocks p.1) (prev.blocks (G.neighbor p.1 p.2))
      (j.cast (by rw [pow_succ, mul_two]))

@[simp] theorem blocks_base (x : X) (j : Fin (2 ^ 0)) :
    (Tower.base : Tower X 0 X).blocks x j = x := by
  rfl

theorem blocks_step {k : ℕ} {V D : Type} [Fintype V] [Fintype D] [Nonempty D]
    (prev : Tower X k V) (G : RotationMap V D) (v : V) (i : D) (j : Fin (2 ^ (k + 1))) :
    (prev.step G).blocks (v, i) j =
      Fin.append (prev.blocks v) (prev.blocks (G.neighbor v i))
        (j.cast (by rw [pow_succ, mul_two])) := by
  rfl

/-- Splitting the output list of `prev.step G` at `(v, i)` into the left and right halves. -/
theorem ofFn_blocks_step {k : ℕ} {V D : Type} [Fintype V] [Fintype D] [Nonempty D]
    (prev : Tower X k V) (G : RotationMap V D) (v : V) (i : D) :
    List.ofFn ((prev.step G).blocks (v, i)) =
      List.ofFn (prev.blocks v) ++ List.ofFn (prev.blocks (G.neighbor v i)) := by
  rw [List.ofFn_congr (by rw [pow_succ, mul_two] : 2 ^ (k + 1) = 2 ^ k + 2 ^ k),
    ← List.ofFn_fin_append]
  simp only [blocks_step, Fin.cast_cast, Fin.cast_eq_self]

/-- The INW generator packaged as a `Cslib.Crypto.PRG.Generator`. -/
def generator {k : ℕ} {V : Type} (T : Tower X k V) : Generator V (Fin (2 ^ k) → X) :=
  ⟨T.blocks⟩

@[simp] theorem generator_apply {k : ℕ} {V : Type} (T : Tower X k V) (v : V) :
    T.generator v = T.blocks v := by
  rfl

/-- Weighted spectral error sum `∑_{j=1}^k 2 ^ (k - j) * λ_j` of the tower `T`. -/
noncomputable def errSum : {k : ℕ} → {V : Type} → Tower X k V → ℝ
  | _, _, .base => 0
  | _, _, @Tower.step _ _ _ _ _ _ _ prev G => 2 * prev.errSum + G.spectralExpansion

@[simp] theorem errSum_base : (Tower.base : Tower X 0 X).errSum = 0 := by
  rfl

@[simp] theorem errSum_step {k : ℕ} {V D : Type} [Fintype V] [Fintype D] [Nonempty D]
    (prev : Tower X k V) (G : RotationMap V D) :
    (prev.step G).errSum = 2 * prev.errSum + G.spectralExpansion := by
  rfl

/-- The weighted spectral error sum is nonnegative. -/
theorem errSum_nonneg {k : ℕ} {V : Type} (T : Tower X k V) : 0 ≤ T.errSum := by
  induction T with
  | base => exact le_rfl
  | step _ G ih =>
    rw [errSum_step]
    linarith [G.spectralExpansion_nonneg]

/-- Every expander in the tower `T` has spectral expansion at most `lam`. -/
def AllSpectralLe (lam : ℝ) : {k : ℕ} → {V : Type} → Tower X k V → Prop
  | _, _, .base => True
  | _, _, @Tower.step _ _ _ _ _ _ _ prev G => prev.AllSpectralLe lam ∧ G.spectralExpansion ≤ lam

theorem allSpectralLe_base (lam : ℝ) : (Tower.base : Tower X 0 X).AllSpectralLe lam :=
  trivial

theorem allSpectralLe_step_iff {k : ℕ} {V D : Type} [Fintype V] [Fintype D] [Nonempty D]
    {lam : ℝ} (prev : Tower X k V) (G : RotationMap V D) :
    (prev.step G).AllSpectralLe lam ↔ prev.AllSpectralLe lam ∧ G.spectralExpansion ≤ lam :=
  Iff.rfl

/-- Uniform spectral bound: if every level has expansion at most `lam`, then
`T.errSum ≤ (2 ^ k - 1) * lam`. -/
theorem errSum_le_of_allSpectralLe {k : ℕ} {V : Type} {lam : ℝ} (T : Tower X k V)
    (h : T.AllSpectralLe lam) : T.errSum ≤ ((2 ^ k : ℝ) - 1) * lam := by
  induction T with
  | base => simp
  | step prev G ih =>
    rw [errSum_step, pow_succ]
    linarith [ih h.1, h.2]

/-- Total seed length in bits: `log₂ |X| + ∑_{j=1}^k log₂ |D_j|`. -/
noncomputable def seedBits [Fintype X] [Nonempty X] : {k : ℕ} → {V : Type} → Tower X k V → ℝ
  | _, _, .base => Real.logb 2 (Fintype.card X)
  | _, _, @Tower.step _ _ _ D _ _ _ prev _ => prev.seedBits + Real.logb 2 (Fintype.card D)

@[simp] theorem seedBits_base [Fintype X] [Nonempty X] :
    (Tower.base : Tower X 0 X).seedBits = Real.logb 2 (Fintype.card X) := by
  rfl

@[simp] theorem seedBits_step [Fintype X] [Nonempty X] {k : ℕ} {V D : Type} [Fintype V] [Fintype D]
    [Nonempty D] (prev : Tower X k V) (G : RotationMap V D) :
    (prev.step G).seedBits = prev.seedBits + Real.logb 2 (Fintype.card D) := by
  rfl

/-- Nonemptiness of the seed space of an INW tower when the alphabet is nonempty. -/
theorem nonempty_seed [Nonempty X] : {k : ℕ} → {V : Type} → Tower X k V → Nonempty V
  | _, _, .base => inferInstance
  | _, _, @Tower.step _ _ _ _ _ _ _ prev _ => @instNonemptyProd _ _ prev.nonempty_seed inferInstance

/-- The additive seed bit formula `log₂ |X| + ∑_j log₂ |D_j|` equals `log₂ |V|`. -/
theorem seedBits_eq_logb_card [hFX₀ : Fintype X] [Nonempty X] {k : ℕ} {V : Type} [Fintype V]
    (T : Tower X k V) : T.seedBits = Real.logb 2 (Fintype.card V) := by
  revert ‹Fintype V›
  induction T with
  | base => intro hFX; obtain rfl := Subsingleton.elim hFX hFX₀; rfl
  | @step _ V D _ _ _ prev _ ih =>
    intro hFVD
    obtain rfl := Subsingleton.elim hFVD (instFintypeProd V D)
    have := prev.nonempty_seed
    rw [seedBits_step, ih, Fintype.card_prod, Nat.cast_mul,
      Real.logb_mul (by positivity) (by positivity)]

end Tower

/-! ### Single-step ROBP expander-mixing bound -/

section SingleStep

variable {V D S : Type*} [Fintype V] [Fintype D] [Nonempty D] [Fintype S]

/-- For `h : V → ℝ` with values in `[0, 1]`, the variance `𝔼 h² - (𝔼 h)²` is at most `1 / 4`. -/
private theorem variance_le_quarter {h : V → ℝ} (h0 : ∀ v, 0 ≤ h v) (h1 : ∀ v, h v ≤ 1) :
    𝔼 v, h v ^ 2 - (𝔼 v, h v) ^ 2 ≤ 1 / 4 := by
  nlinarith [expect_le_expect fun v (_ : v ∈ univ) => show h v ^ 2 ≤ h v by nlinarith [h0 v, h1 v],
    sq_nonneg (𝔼 v, h v - 1 / 2)]

omit [Nonempty D] in
/-- Rewrites the single-step INW vs. independent transition discrepancy as the sum over middle
states `m` of single-step expander-mixing covariances between `f_m(v) = ∑_s π(s) A(v, s, m)` and
`g_m(u) = ∑_t B(u, m, t) φ(t)`. -/
private theorem inwStep_sub_eq_sum_cov (G : RotationMap V D)
    (A B : V → S → S → ℝ) (π φ : S → ℝ) :
    (∑ s, π s * ∑ t,
        ((𝔼 v, 𝔼 i, ∑ m, A v s m * B (G.neighbor v i) m t) -
          ∑ m, (𝔼 v, A v s m) * (𝔼 u, B u m t)) * φ t) =
      ∑ m, (𝔼 v, (∑ s, π s * A v s m) * G.walk (fun u => ∑ t, B u m t * φ t) v -
        (𝔼 v, ∑ s, π s * A v s m) * (𝔼 u, ∑ t, B u m t * φ t)) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  · simp only [walk_apply, mul_sum, expect_mul, mul_expect, sum_mul, mul_assoc, ← expect_sum_comm]
    refine expect_congr rfl fun v _ => expect_congr rfl fun i _ => ?_
    exact (sum_congr rfl fun _ _ => sum_comm).trans <| sum_comm.trans <|
      sum_congr rfl fun _ _ => sum_comm
  · simp only [expect_sum_comm, mul_sum, sum_mul, ← mul_expect, ← expect_mul, mul_assoc]
    exact (sum_congr rfl fun _ _ => sum_comm).trans <| sum_comm.trans <|
      sum_congr rfl fun _ _ => sum_comm

/-- **Single-step ROBP expander-mixing bound for `[0, 1]`-valued tests**
[ImpagliazzoNisanWigderson1994]: for any `D`-regular rotation map `G` on `V`, any initial
probability vector `π` on `S`, any two families of row-stochastic transition matrices `A, B`, and
any test function `φ : S → [0, 1]`,
`|π (M_INW - M_ind) φ| ≤ G.spectralExpansion * √|S| / 2`. -/
theorem abs_sum_indicator_inwStep_sub_le (G : RotationMap V D)
    (A B : V → S → S → ℝ) (π : S → ℝ) (φ : S → ℝ)
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1)
    (hA0 : ∀ v s m, 0 ≤ A v s m) (hA1 : ∀ v s, ∑ m, A v s m = 1)
    (hB0 : ∀ u m t, 0 ≤ B u m t) (hB1 : ∀ u m, ∑ t, B u m t = 1)
    (hφ0 : ∀ t, 0 ≤ φ t) (hφ1 : ∀ t, φ t ≤ 1) :
    |∑ s, π s * ∑ t,
        ((𝔼 v, 𝔼 i, ∑ m, A v s m * B (G.neighbor v i) m t) -
          ∑ m, (𝔼 v, A v s m) * (𝔼 u, B u m t)) * φ t| ≤
      G.spectralExpansion * Real.sqrt (Fintype.card S) / 2 := by
  let f m v := ∑ s, π s * A v s m
  let g m u := ∑ t, B u m t * φ t
  let vf m := 𝔼 v, f m v ^ 2 - (𝔼 v, f m v) ^ 2
  let vg m := 𝔼 u, g m u ^ 2 - (𝔼 u, g m u) ^ 2
  have hf0 m v : 0 ≤ f m v := sum_nonneg fun s _ => mul_nonneg (hπ0 s) (hA0 v s m)
  have hf_sum v : ∑ m, f m v = 1 := by
    simp only [f]; rw [sum_comm]; simp only [← mul_sum, hA1, mul_one, hπ1]
  have hf1 m v : f m v ≤ 1 :=
    (single_le_sum (fun m' _ => hf0 m' v) (mem_univ m)).trans_eq (hf_sum v)
  have hg0 m u : 0 ≤ g m u := sum_nonneg fun t _ => mul_nonneg (hB0 u m t) (hφ0 t)
  have hg1 m u : g m u ≤ 1 :=
    (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hφ1 t) (hB0 u m t)).trans_eq (by simp [hB1])
  have hvf0 m : 0 ≤ vf m := sub_nonneg.2 (sq_expect_le_expect_sq univ (f m))
  have hvg0 m : 0 ≤ vg m := sub_nonneg.2 (sq_expect_le_expect_sq univ (g m))
  have hsum_vf : ∑ m, vf m ≤ 1 := by
    rcases isEmpty_or_nonempty V with hV | hV
    · simp [vf]
    · calc ∑ m, vf m ≤ ∑ m, 𝔼 v, f m v := sum_le_sum fun m _ => by
              linarith [expect_le_expect fun v (_ : v ∈ univ) =>
                show f m v ^ 2 ≤ f m v by nlinarith [hf0 m v, hf1 m v], sq_nonneg (𝔼 v, f m v)]
        _ = 1 := by rw [← expect_sum_comm]; simp [hf_sum]
  have hsum_vg : ∑ m, vg m ≤ (Fintype.card S : ℝ) / 4 :=
    (sum_le_sum fun m _ => variance_le_quarter (hg0 m) (hg1 m)).trans_eq <| by
      rw [sum_const, card_univ, nsmul_eq_mul]; ring
  rw [inwStep_sub_eq_sum_cov]
  calc |∑ m, (𝔼 v, f m v * G.walk (g m) v - (𝔼 v, f m v) * (𝔼 u, g m u))|
      ≤ ∑ m, |𝔼 v, f m v * G.walk (g m) v - (𝔼 v, f m v) * (𝔼 u, g m u)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m, G.spectralExpansion * (Real.sqrt (vf m) * Real.sqrt (vg m)) :=
        sum_le_sum fun m _ => abs_le_of_sq_le_sq (by
          rw [mul_pow, mul_pow, Real.sq_sqrt (hvf0 m), Real.sq_sqrt (hvg0 m), ← mul_assoc]
          simpa only [pow_one, mul_one] using G.sq_expect_mul_walk_pow_sub_le 1 (f m) (g m))
          (by positivity)
    _ ≤ G.spectralExpansion * (Real.sqrt (∑ m, vf m) * Real.sqrt (∑ m, vg m)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ hvf0 hvg0)
          G.spectralExpansion_nonneg
    _ ≤ G.spectralExpansion * (Real.sqrt 1 * Real.sqrt ((Fintype.card S : ℝ) / 4)) := by gcongr
    _ = G.spectralExpansion * Real.sqrt (Fintype.card S) / 2 := by
        rw [Real.sqrt_one, one_mul, Real.sqrt_div (Nat.cast_nonneg _),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring

/-- **Single-step ROBP `ℓ¹` expander-mixing bound** [ImpagliazzoNisanWigderson1994]:
`‖π (M_INW - M_ind)‖₁ ≤ G.spectralExpansion * √|S|`. -/
theorem l1_inwStep_sub_le (G : RotationMap V D)
    (A B : V → S → S → ℝ) (π : S → ℝ)
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1)
    (hA0 : ∀ v s m, 0 ≤ A v s m) (hA1 : ∀ v s, ∑ m, A v s m = 1)
    (hB0 : ∀ u m t, 0 ≤ B u m t) (hB1 : ∀ u m, ∑ t, B u m t = 1) :
    ∑ t, |∑ s, π s *
        ((𝔼 v, 𝔼 i, ∑ m, A v s m * B (G.neighbor v i) m t) -
          ∑ m, (𝔼 v, A v s m) * (𝔼 u, B u m t))| ≤
      G.spectralExpansion * Real.sqrt (Fintype.card S) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [univ_eq_empty, expect_empty, mul_zero, sum_const_zero, sub_self, abs_zero]
    positivity
  let d t := ∑ s, π s * ((𝔼 v, 𝔼 i, ∑ m, A v s m * B (G.neighbor v i) m t) -
    ∑ m, (𝔼 v, A v s m) * (𝔼 u, B u m t))
  have hd0 : ∑ t, d t = 0 := by
    simp only [d]; rw [sum_comm]
    refine sum_eq_zero fun s _ => ?_
    rw [← mul_sum, sum_sub_distrib]
    have h1 : ∑ t, 𝔼 v, 𝔼 i, ∑ m, A v s m * B (G.neighbor v i) m t = 1 := by
      simp_rw [← expect_sum_comm]
      have h (v : V) (i : D) : ∑ t, ∑ m, A v s m * B (G.neighbor v i) m t = 1 := by
        rw [sum_comm]; simp only [← mul_sum, hB1, mul_one, hA1]
      simp [h]
    have h2 : ∑ t, ∑ m, (𝔼 v, A v s m) * (𝔼 u, B u m t) = 1 := by
      rw [sum_comm]
      simp only [← mul_sum, ← expect_sum_comm, hB1, hA1, Fintype.expect_const, mul_one]
    rw [h1, h2, sub_self, mul_zero]
  let φ t : ℝ := if 0 ≤ d t then 1 else 0
  have hl1 : ∑ t, |d t| = 2 * ∑ t, d t * φ t := by
    have hterm t : |d t| = 2 * (d t * φ t) - d t := by
      dsimp only [φ]
      split_ifs with hdt
      · rw [abs_of_nonneg hdt]; ring
      · rw [abs_of_neg (not_le.mp hdt)]; ring
    simp_rw [hterm, sum_sub_distrib, ← mul_sum, hd0, sub_zero]
  have hbound := abs_sum_indicator_inwStep_sub_le G A B π φ hπ0 hπ1 hA0 hA1 hB0 hB1
    (fun t => by dsimp only [φ]; split_ifs <;> norm_num)
    (fun t => by dsimp only [φ]; split_ifs <;> norm_num)
  have hrew : ∑ t, d t * φ t = ∑ s, π s * ∑ t,
      ((𝔼 v, 𝔼 i, ∑ m, A v s m * B (G.neighbor v i) m t) -
        ∑ m, (𝔼 v, A v s m) * (𝔼 u, B u m t)) * φ t := by
    sum_ring [d]
  linarith [hl1, hrew, (le_abs_self _).trans hbound]

end SingleStep

/-! ### Recursive `k`-level ROBP fooling bounds -/

section MultiLevel

variable {X S : Type}

/-- Indicator transition matrix of running `δ` from time `t` on a list of symbols `l`. -/
private def runMat [DecidableEq S] (δ : ℕ → S → X → S) (t : ℕ) (l : List X) (s s' : S) : ℝ :=
  if l.foldlIdx δ s t = s' then 1 else 0

private theorem runMat_nonneg [DecidableEq S] (δ : ℕ → S → X → S) (t : ℕ) (l : List X)
    (s s' : S) : 0 ≤ runMat δ t l s s' := by
  dsimp only [runMat]; split_ifs <;> norm_num

private theorem sum_runMat [Fintype S] [DecidableEq S] (δ : ℕ → S → X → S) (t : ℕ) (l : List X)
    (s : S) : ∑ s', runMat δ t l s s' = 1 := by
  simp [runMat]

private theorem runMat_append [Fintype S] [DecidableEq S] (δ : ℕ → S → X → S) (t : ℕ)
    (l₁ l₂ : List X) (s s'' : S) :
    runMat δ t (l₁ ++ l₂) s s'' =
      ∑ s', runMat δ t l₁ s s' * runMat δ (t + l₁.length) l₂ s' s'' := by
  simp only [runMat, List.foldlIdx_append, boole_mul, sum_ite_eq, mem_univ, ↓reduceIte]

/-- Uniform transition matrix of `n` i.i.d. uniform letters from `X` starting at time `t`. -/
private noncomputable def uniMat [Fintype X] [DecidableEq S] (δ : ℕ → S → X → S) (t n : ℕ)
    (s s' : S) : ℝ :=
  𝔼 u : Fin n → X, runMat δ t (List.ofFn u) s s'

/-- Generator transition matrix of tower `T` starting at time `t`. -/
private noncomputable def genMat [DecidableEq S] {k : ℕ} {V : Type} [Fintype V] (T : Tower X k V)
    (δ : ℕ → S → X → S) (t : ℕ) (s s' : S) : ℝ :=
  𝔼 v : V, runMat δ t (List.ofFn (T.blocks v)) s s'

private theorem uniMat_nonneg [Fintype X] [DecidableEq S] (δ : ℕ → S → X → S) (t n : ℕ)
    (s s' : S) : 0 ≤ uniMat δ t n s s' :=
  expect_nonneg fun _ _ => runMat_nonneg _ _ _ _ _

private theorem sum_uniMat [Fintype X] [Nonempty X] [Fintype S] [DecidableEq S]
    (δ : ℕ → S → X → S) (t n : ℕ) (s : S) : ∑ s', uniMat δ t n s s' = 1 := by
  simp only [uniMat, ← expect_sum_comm, sum_runMat, Fintype.expect_const]

private theorem genMat_nonneg [DecidableEq S] {k : ℕ} {V : Type} [Fintype V] (T : Tower X k V)
    (δ : ℕ → S → X → S) (t : ℕ) (s s' : S) : 0 ≤ genMat T δ t s s' :=
  expect_nonneg fun _ _ => runMat_nonneg _ _ _ _ _

private theorem sum_genMat [Nonempty X] [Fintype S] [DecidableEq S] {k : ℕ} {V : Type} [Fintype V]
    (T : Tower X k V) (δ : ℕ → S → X → S) (t : ℕ) (s : S) : ∑ s', genMat T δ t s s' = 1 := by
  have : Nonempty V := T.nonempty_seed
  simp only [genMat, ← expect_sum_comm, sum_runMat, Fintype.expect_const]

private theorem uniMat_add [Fintype X] [Fintype S] [DecidableEq S] (δ : ℕ → S → X → S)
    (t a b : ℕ) (s s'' : S) :
    uniMat δ t (a + b) s s'' = ∑ s', uniMat δ t a s s' * uniMat δ (t + a) b s' s'' := by
  rw [uniMat, ← Fintype.expect_equiv (Fin.appendEquiv a b)
    (fun p => runMat δ t (List.ofFn (Fin.append p.1 p.2)) s s'') _ (fun _ => rfl),
    Fintype.expect_prod_type]
  simp_rw [List.ofFn_fin_append, runMat_append, List.length_ofFn, expect_sum_comm,
    ← mul_expect, ← expect_mul]
  rfl

private theorem genMat_base [Fintype X] [DecidableEq S] (δ : ℕ → S → X → S) (t : ℕ) (s s' : S) :
    genMat (Tower.base : Tower X 0 X) δ t s s' = uniMat δ t (2 ^ 0) s s' :=
  Fintype.expect_equiv (Equiv.funUnique (Fin 1) X).symm _ _ fun _ => rfl

/-- Right-multiplication by a row-stochastic matrix is `ℓ¹`-nonexpansive. -/
private theorem l1_mul_stochastic_le [Fintype S] (v : S → ℝ) (M : S → S → ℝ)
    (hM0 : ∀ s t, 0 ≤ M s t) (hM1 : ∀ s, ∑ t, M s t = 1) :
    ∑ t, |∑ s, v s * M s t| ≤ ∑ s, |v s| := by
  calc ∑ t, |∑ s, v s * M s t|
      ≤ ∑ t, ∑ s, |v s| * M s t := sum_le_sum fun t _ =>
        (abs_sum_le_sum_abs _ _).trans_eq <| sum_congr rfl fun s _ => by
          rw [abs_mul, abs_of_nonneg (hM0 s t)]
    _ = ∑ s, |v s| := by rw [sum_comm]; simp [← mul_sum, hM1]

/-- Algebraic triangle split for one INW induction step: decomposes `π (C - U₁ U₂)` into the
expander-mixing error `π (C - P₁ P₂)`, the first-half error `π (P₁ - U₁) P₂`, and the second-half
error `(π U₁) (P₂ - U₂)`. -/
private theorem l1_inw_step_split [Fintype S] (π : S → ℝ) (C P₁ P₂ U₁ U₂ : S → S → ℝ)
    (hP₂0 : ∀ m s'', 0 ≤ P₂ m s'') (hP₂1 : ∀ m, ∑ s'', P₂ m s'' = 1) :
    ∑ s'', |∑ s, π s * (C s s'' - ∑ m, U₁ s m * U₂ m s'')| ≤
      (∑ s'', |∑ s, π s * (C s s'' - ∑ m, P₁ s m * P₂ m s'')|) +
        (∑ m, |∑ s, π s * (P₁ s m - U₁ s m)|) +
        (∑ s'', |∑ m, (∑ s, π s * U₁ s m) * (P₂ m s'' - U₂ m s'')|) := by
  have hsplit (s'' : S) :
      ∑ s, π s * (C s s'' - ∑ m, U₁ s m * U₂ m s'') =
        (∑ s, π s * (C s s'' - ∑ m, P₁ s m * P₂ m s'')) +
        (∑ m, (∑ s, π s * (P₁ s m - U₁ s m)) * P₂ m s'') +
        (∑ m, (∑ s, π s * U₁ s m) * (P₂ m s'' - U₂ m s'')) := by
    simp only [sum_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun m s => π s * (P₁ s m - U₁ s m) * P₂ m s''),
      sum_comm (s := univ) (t := univ) (f := fun m s => π s * U₁ s m * (P₂ m s'' - U₂ m s''))]
    sum_ring
  calc _ ≤ ∑ s'', (|∑ s, π s * (C s s'' - ∑ m, P₁ s m * P₂ m s'')| +
          |∑ m, (∑ s, π s * (P₁ s m - U₁ s m)) * P₂ m s''| +
          |∑ m, (∑ s, π s * U₁ s m) * (P₂ m s'' - U₂ m s'')|) :=
        sum_le_sum fun s'' _ => by
          rw [hsplit s'']
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
        simp only [sum_add_distrib]
        exact add_le_add (add_le_add le_rfl (l1_mul_stochastic_le _ P₂ hP₂0 hP₂1)) le_rfl

/-- Inductive core of `l1_foldlIdx_blocks_sub_le` for nonempty alphabets `X`. -/
private theorem l1_genMat_sub_uniMat_le [hFX₀ : Fintype X] [Nonempty X] [Fintype S] [DecidableEq S]
    {k : ℕ} {V : Type} (T : Tower X k V) [Fintype V] (δ : ℕ → S → X → S) (t : ℕ) (π : S → ℝ)
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s, π s = 1) :
    ∑ s', |∑ s, π s * (genMat T δ t s s' - uniMat δ t (2 ^ k) s s')| ≤
      Real.sqrt (Fintype.card S) * T.errSum := by
  revert ‹Fintype V›
  induction T generalizing t π with
  | base =>
    intro hFX
    obtain rfl := Subsingleton.elim hFX hFX₀
    simp [genMat_base]
  | @step k V D _ _ _ prev G ih =>
    intro hFVD
    obtain rfl := Subsingleton.elim hFVD (instFintypeProd V D)
    let A v := runMat δ t (List.ofFn (prev.blocks v))
    let B u := runMat δ (t + 2 ^ k) (List.ofFn (prev.blocks u))
    set U₁ := uniMat δ t (2 ^ k)
    have hgen_step s s'' :
        genMat (prev.step G) δ t s s'' =
          𝔼 v : V, 𝔼 i : D, ∑ m, A v s m * B (G.neighbor v i) m s'' := by
      rw [genMat, Fintype.expect_prod_type]
      exact expect_congr rfl fun v _ => expect_congr rfl fun i _ => by
        rw [Tower.ofFn_blocks_step, runMat_append, List.length_ofFn]
    have huni_step s s'' :
        uniMat δ t (2 ^ (k + 1)) s s'' = ∑ m, U₁ s m * uniMat δ (t + 2 ^ k) (2 ^ k) m s'' := by
      rw [pow_succ, mul_two, uniMat_add]
    have hρ0 m : 0 ≤ ∑ s, π s * U₁ s m :=
      sum_nonneg fun s _ => mul_nonneg (hπ0 s) (uniMat_nonneg ..)
    have hρ1 : ∑ m, ∑ s, π s * U₁ s m = 1 := by
      rw [sum_comm]; simp only [← mul_sum, U₁, sum_uniMat, mul_one, hπ1]
    simp_rw [hgen_step, huni_step]
    calc _ ≤ (∑ s'', |∑ s, π s * ((𝔼 v, 𝔼 i, ∑ m, A v s m * B (G.neighbor v i) m s'') -
              ∑ m, genMat prev δ t s m * genMat prev δ (t + 2 ^ k) m s'')|) +
            (∑ m, |∑ s, π s * (genMat prev δ t s m - U₁ s m)|) +
            (∑ s'', |∑ m, (∑ s, π s * U₁ s m) *
              (genMat prev δ (t + 2 ^ k) m s'' - uniMat δ (t + 2 ^ k) (2 ^ k) m s'')|) :=
          l1_inw_step_split π _ _ _ _ _ (fun _ _ => genMat_nonneg ..) (fun _ => sum_genMat ..)
      _ ≤ G.spectralExpansion * Real.sqrt (Fintype.card S) +
            Real.sqrt (Fintype.card S) * prev.errSum +
            Real.sqrt (Fintype.card S) * prev.errSum := by
          gcongr
          · exact l1_inwStep_sub_le G A B π hπ0 hπ1 (fun _ _ _ => runMat_nonneg ..)
              (fun _ _ => sum_runMat ..) (fun _ _ _ => runMat_nonneg ..) (fun _ _ => sum_runMat ..)
          · exact ih t π hπ0 hπ1
          · exact ih (t + 2 ^ k) _ hρ0 hρ1
      _ = Real.sqrt (Fintype.card S) * (prev.step G).errSum := by rw [Tower.errSum_step]; ring

/-- **Recursive `k`-level `ℓ¹` fooling bound for the INW generator**
[ImpagliazzoNisanWigderson1994]: for every tower `T : Tower X k V` over a nonempty finite
alphabet `X`, time-dependent transition function `δ`, start time `t`, and initial distribution `π`
on `S`, the `ℓ¹` distance between the final-state distribution on `T.blocks` and on `2 ^ k` uniform
letters is at most `√|S| * T.errSum`. -/
theorem l1_foldlIdx_blocks_sub_le [Fintype X] [Nonempty X] [Fintype S] [DecidableEq S]
    {k : ℕ} {V : Type} [Fintype V] (T : Tower X k V) (δ : ℕ → S → X → S) :
    ∀ (t : ℕ) (π : S → ℝ), (∀ s, 0 ≤ π s) → ∑ s, π s = 1 →
      ∑ s', |∑ s, π s * ((dens {v : V | (List.ofFn (T.blocks v)).foldlIdx δ s t = s'} : ℝ) -
        dens {u : Fin (2 ^ k) → X | (List.ofFn u).foldlIdx δ s t = s'})| ≤
        Real.sqrt (Fintype.card S) * T.errSum := by
  intro t π hπ0 hπ1
  simpa only [genMat, uniMat, runMat, ← Fintype.expect_boole] using
    l1_genMat_sub_uniMat_le T δ t π hπ0 hπ1

/-- **The INW generator fools time-dependent transition functions** [ImpagliazzoNisanWigderson1994]:
acceptance probabilities on `T.blocks` and on `2 ^ k` uniform symbols over a nonempty finite
alphabet `X` differ by at most `√|S| * T.errSum / 2`. -/
theorem abs_dens_foldlIdx_blocks_sub_le [Fintype X] [Nonempty X] [Fintype S]
    {k : ℕ} {V : Type} [Fintype V] (T : Tower X k V) (δ : ℕ → S → X → S) (s₀ : S)
    (F : S → Bool) :
    |(dens {v : V | F ((List.ofFn (T.blocks v)).foldlIdx δ s₀) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | F ((List.ofFn u).foldlIdx δ s₀) = true}| ≤
      Real.sqrt (Fintype.card S) * T.errSum / 2 := by
  classical
  have : Nonempty V := T.nonempty_seed
  have hl1 := l1_foldlIdx_blocks_sub_le T δ 0 (fun s => if s₀ = s then 1 else 0)
    (fun _ => ite_nonneg zero_le_one le_rfl) (by simp)
  simp only [boole_mul, sum_ite_eq, mem_univ, ↓reduceIte] at hl1
  let d s' : ℝ := (dens {v : V | (List.ofFn (T.blocks v)).foldlIdx δ s₀ = s'} : ℝ) -
    dens {u : Fin (2 ^ k) → X | (List.ofFn u).foldlIdx δ s₀ = s'}
  have hd0 : ∑ s', d s' = 0 := by
    simp only [d, sum_sub_distrib, ← Fintype.expect_boole, ← expect_sum_comm, sum_ite_eq, mem_univ,
      ↓reduceIte, Fintype.expect_const, sub_self]
  have hacc : (dens {v : V | F ((List.ofFn (T.blocks v)).foldlIdx δ s₀) = true} : ℝ) -
      dens {u : Fin (2 ^ k) → X | F ((List.ofFn u).foldlIdx δ s₀) = true} =
      ∑ s' ∈ univ.filter (fun s' => F s' = true), d s' := by
    simp only [d, ← Fintype.expect_boole, sum_sub_distrib, ← expect_sum_comm]
    congr 1 <;> refine expect_congr rfl fun _ _ => ?_ <;> simp
  have habs : |2 * ∑ s' ∈ univ.filter (fun s' => F s' = true), d s'| ≤ ∑ s', |d s'| := by
    rw [show 2 * ∑ s' ∈ univ.filter (fun s' => F s' = true), d s' =
        ∑ s', (if F s' = true then (1 : ℝ) else -1) * d s' by
      simp_rw [show ∀ s', (if F s' = true then (1 : ℝ) else -1) * d s' =
          2 * (if F s' = true then d s' else 0) - d s' from fun _ => by split_ifs <;> ring,
        sum_sub_distrib, ← mul_sum, ← sum_filter, hd0, sub_zero]]
    exact (abs_sum_le_sum_abs _ _).trans_eq <| sum_congr rfl fun _ _ => by split_ifs <;> simp
  rw [abs_mul, abs_of_pos two_pos] at habs
  rw [hacc]
  linarith

/-- **The INW generator fools read-once branching programs** [ImpagliazzoNisanWigderson1994]:
for any `ReadOnceProgram (2 ^ k) S X` over a nonempty finite alphabet `X`, its acceptance
probabilities on `T.blocks` and on `2 ^ k` uniform letters differ by at most
`√|S| * T.errSum / 2`. -/
theorem abs_dens_eval_blocks_sub_le [Fintype X] [Nonempty X] [Fintype S]
    {k : ℕ} {V : Type} [Fintype V] (T : Tower X k V) (P : ReadOnceProgram (2 ^ k) S X) :
    |(dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true}| ≤
      Real.sqrt (Fintype.card S) * T.errSum / 2 := by
  simp only [ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]
  exact abs_dens_foldlIdx_blocks_sub_le T P.stepAt P.start P.accept

/-- Uniform-expansion corollary: if every level of `T` has spectral expansion at most `lam`, then
`T.blocks` fools every `ReadOnceProgram (2 ^ k) S X` over a nonempty finite alphabet `X` with
error at most `(2 ^ k - 1) * lam * √|S| / 2`. -/
theorem abs_dens_eval_blocks_sub_le_of_allSpectralLe [Fintype X] [Nonempty X] [Fintype S]
    {k : ℕ} {V : Type} [Fintype V] {lam : ℝ} (T : Tower X k V) (hT : T.AllSpectralLe lam)
    (P : ReadOnceProgram (2 ^ k) S X) :
    |(dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
        dens {u : Fin (2 ^ k) → X | P.eval u = true}| ≤
      ((2 ^ k : ℝ) - 1) * lam * Real.sqrt (Fintype.card S) / 2 := by
  nlinarith [abs_dens_eval_blocks_sub_le T P, T.errSum_le_of_allSpectralLe hT,
    Real.sqrt_nonneg (Fintype.card S)]

/-- **The INW generator is secure against read-once branching programs**
[ImpagliazzoNisanWigderson1994]: no read-once branching program of width `w` and length `2 ^ k`
distinguishes `T.generator` from uniform with advantage more than `√w * T.errSum / 2`. -/
theorem secure_generator [Fintype X] [Nonempty X] {k : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (T : Tower X k V) (w : ℕ) :
    T.generator.Secure (IsReadOnceTest w)
      (NNReal.sqrt w * Real.toNNReal T.errSum / 2) := by
  rintro _ ⟨P, rfl⟩
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure]
  simpa [Real.coe_toNNReal T.errSum T.errSum_nonneg] using abs_dens_eval_blocks_sub_le T P

end MultiLevel

end Cslib.Crypto.PRG.INW
