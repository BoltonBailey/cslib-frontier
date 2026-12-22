/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankGrid
public import CslibFrontier.Computability.LogSpaceDerandomization.DetectedHierarchy
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.PolynomialSwitch

/-!
# Dense sampling laws and finite hierarchy prefixes on H4 rank environments

On `Environment P J`, primitive frame marginals and mixed-rate pair counts construct
`DenseSamplingLaws` (`denseLaws`) and an explicit polynomial dense client (`explicitDense`,
`explicitDense_mean`, `explicitDense_nonzero`). Applying the general hierarchy invariant to the
independent-role channels of `HierarchyRankGrid` yields concrete finite-horizon prefix invariants
(`hierarchy_prefix_bound`, `hierarchy_radix_prefix`).

## Main definitions

* `denseLaws`: frame counterpart of `DenseSamplingLaws.ofAffine` on the full role product.
* `cutoff`, `gate`: explicit degree-4 polynomial cutoff and row gate.
* `explicitDense`: concrete rank-66 dense client with safe threshold 1.

## Main results

* `explicitDense_mean`, `explicitDense_nonzero`: true atom mean and nonvacuity witness.
* `hierarchy_prefix_bound`, `hierarchy_radix_prefix`: finite-horizon hierarchy invariants.
-/

public section
namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix
open Finset Cslib Cslib.Probability Matrix Cslib.LogSpaceDerandomization
  Cslib.LogSpaceDerandomization.HierarchyParams
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

/-- The frame counterpart of `DenseSamplingLaws.ofAffine`, on the actual entire
role product and with the correct cross-rate constant `32`. -/
@[expose] noncomputable def denseLaws (D : ZMod P) (hD : D ≠ 0) (role : Fin J)
    (suffix : List (ZMod P)) (H : Horizon P) (k : ℕ) (hk : k ≤ H.maxExponent)
    (Lt La : ℕ) (hLt0 : 0 < Lt) (hLtP : Lt ≤ P) (hLa : Lt ≤ La)
    (cutoff h gate : ℝ → ℝ) (K : ℕ) (M η : ℝ)
    (hsupport : ∀ d, cutoff d ≠ 0 → h d = 1)
    (hg0 : ∀ r, 0 ≤ gate r) (hg1 : ∀ r, gate r ≤ 1)
    (hη : 0 < η) (hone : ∀ r, r ≤ η → gate r = 1)
    (hK : 2 * (1 + 32 * M / η) ≤ K) :
    DenseSamplingLaws
      (fun (σ : Environment P J) v => frameRetains P 4 (side P k) (σ role)
        (CopyPadding.identifier D suffix v))
      (fun (σ : Environment P J) v => frameRetains P 4 La (σ role)
        (CopyPadding.identifier D suffix v))
      (fun (σ : Environment P J) v => frameRetains P 4 Lt (σ role)
        (CopyPadding.identifier D suffix v))
      cutoff (rate k) M where
  h := h
  ρ := gate
  K := K
  η := η
  c := 32
  usage_subset σ v hv := by
    apply mem_retentionBox.2
    exact fun i => ((mem_retentionBox.1 hv) i).trans_le hLa
  usage_nonempty v := by
    classical
    have hp : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
    have hlt : (0 : ℝ) < Lt := by exact_mod_cast hLt0
    have h : (0 : ℝ) < ((Lt : ℝ) / P) ^ 4 := by positivity
    rw [← density role Lt hLtP (CopyPadding.identifier D suffix v)] at h
    exact dens_pos.mp (by exact_mod_cast h)
  support := hsupport
  gate_nonneg := hg0
  gate_le_one := hg1
  η_pos := hη
  gate_one := hone
  c_nonneg := by norm_num
  rank_bound := hK
  pair _ _ hwy := mixed_pair_count (P := P) (J := J) role H hk Lt hLtP hD suffix hwy

/-- Explicit rational polynomial cutoff and row gate for an actual dense client.
These are fully exposed arithmetic formulas, not opaque functions from a witness. -/
@[expose] noncomputable def cutoff (d : ℝ) : ℝ := polynomialSwitch4 (1 / 2) 1 d

/-- The polynomial cutoff vanishes through one half. -/
theorem cutoff_of_le_half {d : ℝ} (hd : d ≤ 1 / 2) : cutoff d = 0 :=
  polynomialSwitch4_of_le (by norm_num) hd

/-- The polynomial cutoff is one from one on. -/
theorem cutoff_of_one_le {d : ℝ} (hd : 1 ≤ d) : cutoff d = 1 :=
  polynomialSwitch4_of_ge (by norm_num) hd

/-- Explicit polynomial row gate, full through rank one and closed from rank two. -/
@[expose] noncomputable def gate (r : ℝ) : ℝ := 1 - polynomialSwitch4 1 2 r

/-- The polynomial row gate is nonnegative. -/
theorem gate_nonneg (r : ℝ) : 0 ≤ gate r := sub_nonneg.2 (polynomialSwitch4_le_one _ _ _)

/-- The polynomial row gate is at most one. -/
theorem gate_le_one (r : ℝ) : gate r ≤ 1 := sub_le_self _ (polynomialSwitch4_nonneg _ _ _)

/-- The polynomial row gate is one below its safe threshold. -/
theorem gate_one {r : ℝ} (hr : r ≤ 1) : gate r = 1 := by
  rw [gate, polynomialSwitch4_of_le (by norm_num) hr, sub_zero]

/-- An explicit, nonvacuous dense client: rank 66, safe threshold 1, raw row
mass at most 1. This proves its true normalization through concrete frame laws.
It is not the hierarchy incoming / access-margin theorem. -/
@[expose] noncomputable def explicitDense (D : ZMod P) (hD : D ≠ 0) (role : Fin J)
    (suffix : List (ZMod P)) (H : Horizon P) (k : ℕ) (hk : k ≤ H.maxExponent)
    (Lt La : ℕ) (hLt0 : 0 < Lt) (hLtP : Lt ≤ P) (hLa : Lt ≤ La) :
    DenseSamplingLaws
      (fun (σ : Environment P J) v => frameRetains P 4 (side P k) (σ role)
        (CopyPadding.identifier D suffix v))
      (fun (σ : Environment P J) v => frameRetains P 4 La (σ role)
        (CopyPadding.identifier D suffix v))
      (fun (σ : Environment P J) v => frameRetains P 4 Lt (σ role)
        (CopyPadding.identifier D suffix v))
      cutoff (rate k) 1 :=
  denseLaws D hD role suffix H k hk Lt La hLt0 hLtP hLa cutoff (fun _ => 1) gate
    66 1 1 (fun _ _ => rfl) gate_nonneg gate_le_one (by norm_num)
    (fun _ hr => gate_one hr) (by norm_num)

/-- Primitive frame laws give a true atom's conditional mean; no mean certificate
is a field of the environment model. Arbitrary prime, mixed usage and inherited
suffixes are retained in the statement. -/
theorem explicitDense_mean (D : ZMod P) (hD : D ≠ 0) (role : Fin J)
    (suffix : List (ZMod P)) (H : Horizon P) (k : ℕ) (hk : k ≤ H.maxExponent)
    (Lt La : ℕ) (hLt0 : 0 < Lt) (hLtP : Lt ≤ P) (hLa : Lt ≤ La)
    (G : Matrix (ZMod P) (ZMod P) ℝ)
    (hG : ∀ x y, 0 ≤ G x y) (hG1 : ∀ x, ∑ y, G x y ≤ 1) (x y : ZMod P) :
    let A := explicitDense D hD role suffix H k hk Lt La hLt0 hLtP hLa
    (𝔼 σ ∈ ({σ : Environment P J | frameRetains P 4 La (σ role)
      (CopyPadding.identifier D suffix y)} : Finset _), A.direct G σ x y) =
        rate k * cutoff (G x y / rate k) :=
  (explicitDense D hD role suffix H k hk Lt La hLt0 hLtP hLa).expect_direct (rate_pos k) hG hG1 x y

/-- Identity-matrix rows witness a nonzero actual normalized dense sample,
for every supplied prime and horizon, rather than an empty conditioning model. -/
theorem explicitDense_nonzero (D : ZMod P) (hD : D ≠ 0) (role : Fin J)
    (suffix : List (ZMod P)) (H : Horizon P) (x : ZMod P) :
    let A := explicitDense D hD role suffix H 0 (Nat.zero_le _)
      P P (Fact.out : P.Prime).pos le_rfl le_rfl
    (𝔼 σ ∈ ({σ : Environment P J | frameRetains P 4 P (σ role)
      (CopyPadding.identifier D suffix x)} : Finset _), A.direct 1 σ x x) = 1 := by
  simpa only [rate, pow_zero, inv_one, one_pow, Matrix.one_apply_eq, div_one, one_mul,
    cutoff, polynomialSwitch4_of_ge (by norm_num : (1 : ℝ) / 2 < 1) le_rfl] using
    explicitDense_mean D hD role suffix H 0 (Nat.zero_le _) P P (Fact.out : P.Prime).pos
      le_rfl le_rfl 1 (fun a b => by by_cases h : a = b <;> simp [Matrix.one_apply, h])
      (fun a => by simp [Matrix.one_apply]) x x

/-- Concrete finite-horizon hierarchy entry bound with the frame constants.
It applies the general hierarchy theorem, never the unrestricted-affine corollary.
No admissibility is claimed beyond the stages strictly before `l`. -/
theorem hierarchy_prefix_bound (HP : HierarchyParams 16 1 16 32 8)
    {V : ℕ → Type*} [∀ i, Fintype (V i)] [∀ i, LinearOrder (V i)]
    (e : ∀ i, V (i + 1) ≃ Lex (V i × Fin (HP.m + 1)))
    (he : ∀ i a b, e i a < e i b → a < b)
    (R : RoleProfile J) (ids idt : ∀ i, V i → ZMod P)
    (H : Horizon P) (l : ℕ) (hl : l ≤ H.maxExponent + 1)
    (his : ∀ i < l, Function.Injective (ids i))
    (hit : ∀ i < l, Function.Injective (idt i))
    (S : Matrix (V 0) (V 0) ℝ) (hS : S.IsStrictUpperTriangular)
    (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : S *ᵥ 1 ≤ 1) :
    let X := fun i (σ : Environment P J) v => frameRetains P 4 (side P i) (σ R.source) (ids i v)
    let Y := fun i (σ : Environment P J) v => frameRetains P 4 (side P i) (σ R.terminal) (idt i v)
    (hierarchy HP e X Y S l).IsStrictUpperTriangular ∧
      (∀ x y, 0 ≤ hierarchy HP e X Y S l x y) ∧
      hierarchy HP e X Y S l *ᵥ 1 ≤ 1 ∧
      ∀ x y, hierarchy HP e X Y S l x y ≤ rate l := by
  classical
  simp only [rate_eq_source_grid]
  refine hierarchy_invariant he (π := fun i => ((side P i : ℝ) / P) ^ 4)
    (by norm_num) (by norm_num) hS hS0 hS1 l fun i hi => ?_
  simpa only [rate_eq_source_grid] using retention_environment_ident R.source R.terminal
    (ids i) (idt i) (his i hi) (hit i hi) H (by omega)

/-- A fully concrete radix hierarchy prefix under one global supplied prime.
Stage cardinalities and queried exponent horizon are explicit finite premises. -/
theorem hierarchy_radix_prefix (HP : HierarchyParams 16 1 16 32 8)
    (R : RoleProfile J) (H : Horizon P) (n l : ℕ) (hl : l ≤ H.maxExponent + 1)
    (ss st : ℕ → List (ZMod P)) (hD : (HP.m + 1 : ZMod P) ≠ 0)
    (hcard : ∀ i < l, n * (HP.m + 1) ^ i ≤ H.maxIdentifier + 1)
    (S : Matrix (Fin (n * (HP.m + 1) ^ 0)) (Fin (n * (HP.m + 1) ^ 0)) ℝ)
    (hS : S.IsStrictUpperTriangular) (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : S *ᵥ 1 ≤ 1) :
    let V := fun i => Fin (n * (HP.m + 1) ^ i)
    let ids := fun i (v : V i) => CopyPadding.identifier (HP.m + 1 : ZMod P) (ss i) (v : ZMod P)
    let idt := fun i (v : V i) => CopyPadding.identifier (HP.m + 1 : ZMod P) (st i) (v : ZMod P)
    let X := fun i (σ : Environment P J) v => frameRetains P 4 (side P i) (σ R.source) (ids i v)
    let Y := fun i (σ : Environment P J) v => frameRetains P 4 (side P i) (σ R.terminal) (idt i v)
    let C := hierarchy HP (radixCopyEquiv n HP.m) X Y S l
    C.IsStrictUpperTriangular ∧ (∀ x y, 0 ≤ C x y) ∧ C *ᵥ 1 ≤ 1 ∧
      ∀ x y, C x y ≤ rate l := by
  classical
  exact hierarchy_prefix_bound HP (radixCopyEquiv n HP.m) (fun _ _ _ => radixCopyEquiv_lt _ _ _)
    R _ _ H l hl
    (fun i hi => bounded_identifier_injective H (hcard i hi) hD (ss i))
    (fun i hi => bounded_identifier_injective H (hcard i hi) hD (st i)) S hS hS0 hS1

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
