/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.PredictionMarket.BooleanAggregation.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Internal equilibrium and convex-separation lemmas for Boolean prediction markets

Shared market-sum, scaling-invariance, affine-dimension, orthogonality, weighted-threshold
signed-measure, and Hahn–Banach separation building blocks imported privately by
`BooleanAggregation` and `Internal.CarryChain`.
-/

public section

open Finset

namespace Cslib.GameTheory.PredictionMarket.Internal

variable {n : ℕ}

private theorem sum_filter_bool {α : Type*} (S : Finset α) (p : α → Bool) (g : α → ℝ) :
    ∑ z ∈ S, g z =
      (∑ z ∈ S.filter (fun z => p z = true), g z) +
        ∑ z ∈ S.filter (fun z => p z = false), g z := by
  have hnot : (S.filter fun z => ¬ p z = true) = S.filter fun z => p z = false := by
    ext z
    simp
  rw [← sum_filter_add_sum_filter_not S (fun z => p z = true), hnot]

/-- Any nonempty subset of `priorSupport P` has strictly positive prior mass. -/
theorem sum_pos_of_subset_priorSupport {P : (Fin n → Bool) → ℝ}
    {A : Finset (Fin n → Bool)} (hA : A ⊆ priorSupport P) (hne : A.Nonempty) :
    0 < ∑ z ∈ A, P z :=
  sum_pos (fun _ hz => mem_priorSupport.mp (hA hz)) hne

/-- If `f` is constant `b` on a nonempty positive-mass set `A`, `condExpect f P A = b`. -/
theorem condExpect_eq_const {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {A : Finset (Fin n → Bool)} (hA : A ⊆ priorSupport P) (hne : A.Nonempty) {b : Bool}
    (hb : ∀ z ∈ A, f z = b) : condExpect f P A = if b then 1 else 0 := by
  have hpos := sum_pos_of_subset_priorSupport hA hne
  rw [condExpect_apply, sum_congr rfl fun z hz => by rw [hb z hz]]
  cases b
  · simp
  · simp [div_self hpos.ne']

/-- If every agent bids `c` at state `y` (`0 < n`), then the clearing price is `c`. -/
theorem roundPrice_eq_const (hn : 0 < n) {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {S : Finset (Fin n → Bool)} {y : Fin n → Bool} {c : ℝ}
    (hbid : ∀ i : Fin n, agentBid f P S i y = c) : roundPrice f P S y = c := by
  rw [roundPrice_apply, sum_congr rfl fun i _ => hbid i, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

/-- Scaling the prior by a nonzero constant leaves `condExpect` unchanged. -/
theorem condExpect_const_mul {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {A : Finset (Fin n → Bool)} {c : ℝ} (hc : c ≠ 0) :
    condExpect f (fun z => c * P z) A = condExpect f P A := by
  simp only [condExpect_apply, ← mul_sum, ← mul_ite_zero]
  exact mul_div_mul_left _ _ hc

/-- Scaling the prior by a nonzero constant leaves `roundPrice` unchanged. -/
theorem roundPrice_const_mul {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {S : Finset (Fin n → Bool)} {c : ℝ} (hc : c ≠ 0) (y : Fin n → Bool) :
    roundPrice f (fun z => c * P z) S y = roundPrice f P S y := by
  simp only [roundPrice_apply, agentBid_apply, condExpect_const_mul hc]

/-- Scaling the prior by a positive constant preserves `commonKnowledge` in every round. -/
theorem commonKnowledge_const_mul {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {c : ℝ} (hc : 0 < c) (x : Fin n → Bool) :
    ∀ r, commonKnowledge f (fun z => c * P z) x r = commonKnowledge f P x r
  | 0 => by
    ext z
    simp only [commonKnowledge_zero, mem_priorSupport, mul_pos_iff_of_pos_left hc]
  | r + 1 => by
    ext y
    simp only [mem_commonKnowledge_succ, commonKnowledge_const_mul hc x r,
      roundPrice_const_mul hc.ne']

/-- Embedding of Boolean states `{0, 1}ⁿ` into `ℝⁿ`. -/
def boolEmbed (y : Fin n → Bool) : Fin n → ℝ :=
  fun i => if y i then 1 else 0

/-- Strict refinement `S^{k+1} ⊂ S^k` strictly decreases affine dimension in `ℝⁿ`. -/
theorem finrank_vectorSpan_succ_lt {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {x : Fin n → Bool} {k : ℕ} (hx : x ∈ commonKnowledge f P x k)
    (hneq : commonKnowledge f P x (k + 1) ≠ commonKnowledge f P x k) :
    Module.finrank ℝ
        (vectorSpan ℝ (boolEmbed '' (commonKnowledge f P x (k + 1) : Set (Fin n → Bool)))) <
      Module.finrank ℝ
        (vectorSpan ℝ (boolEmbed '' (commonKnowledge f P x k : Set (Fin n → Bool)))) := by
  set S := commonKnowledge f P x k
  set S' := commonKnowledge f P x (k + 1)
  have hsub : S' ⊆ S := commonKnowledge_succ_subset f P x k
  obtain ⟨z, hzS, hzS'⟩ : ∃ z ∈ S, z ∉ S' := by
    by_contra! hall
    exact hneq (Subset.antisymm hsub hall)
  let c0 : Fin n → ℝ := fun i => condExpect f P (S.filter fun w => w i = false)
  let c1 : Fin n → ℝ := fun i => condExpect f P (S.filter fun w => w i = true)
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (n : ℝ)⁻¹ • ∑ i : Fin n, (c1 i - c0 i) • LinearMap.proj (R := ℝ) i
  have hL (y w : Fin n → Bool) :
      roundPrice f P S y - roundPrice f P S w = L (boolEmbed y - boolEmbed w) := by
    have hbid (i : Fin n) (u : Fin n → Bool) :
        agentBid f P S i u = c0 i + (c1 i - c0 i) * boolEmbed u i := by
      cases hu : u i <;> simp [agentBid_apply, agentKnowledge, c0, c1, boolEmbed, hu]
    simp only [L, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      smul_eq_mul, Pi.sub_apply]
    sum_ring [roundPrice_apply, div_eq_inv_mul, hbid]
  have hker : vectorSpan ℝ (boolEmbed '' (S' : Set (Fin n → Bool))) ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    dsimp only
    rw [vsub_eq_sub, ← hL u w, (mem_commonKnowledge_succ.mp hu).2,
      (mem_commonKnowledge_succ.mp hw).2, sub_self]
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
    (vectorSpan_mono ℝ (Set.image_mono (Finset.coe_subset.mpr hsub)))
    fun heq => hzS' (mem_commonKnowledge_succ.mpr ⟨hzS, sub_eq_zero.mp <| (hL z x).trans <|
      LinearMap.mem_ker.mp <| hker <| heq ▸
        (vsub_eq_sub (boolEmbed z) (boolEmbed x) ▸
          vsub_mem_vectorSpan ℝ ⟨z, hzS, rfl⟩ ⟨x, hx, rfl⟩)⟩))

private theorem sum_condExpect_orthog {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {A : Finset (Fin n → Bool)} (hA : A ⊆ priorSupport P) :
    ∑ z ∈ A, P z * ((if f z then (1 : ℝ) else 0) - condExpect f P A) = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h1 : (∑ z ∈ A, P z * (if f z then (1 : ℝ) else 0)) = ∑ z ∈ A, if f z then P z else 0 :=
      sum_congr rfl fun z _ => by split_ifs <;> ring
    simp only [mul_sub, sum_sub_distrib, h1, ← sum_mul, condExpect_apply,
      mul_div_cancel₀ _ (sum_pos_of_subset_priorSupport hA hne).ne', sub_self]

private theorem sum_filter_coord_eq_mul_of_agentBid_eq {f : (Fin n → Bool) → Bool}
    {P : (Fin n → Bool) → ℝ} {S : Finset (Fin n → Bool)} (hS : S ⊆ priorSupport P)
    {i : Fin n} {p : ℝ} (hbid : ∀ y ∈ S, agentBid f P S i y = p) (b : Bool) :
    (∑ z ∈ S.filter (fun w => w i = b), if f z then P z else 0) =
      p * ∑ z ∈ S.filter (fun w => w i = b), P z := by
  let Sb := S.filter fun w => w i = b
  rcases Sb.eq_empty_or_nonempty with hEmpty | ⟨y, hy⟩
  · simp [Sb, hEmpty]
  · have hpos := sum_pos_of_subset_priorSupport ((filter_subset _ _).trans hS) ⟨y, hy⟩
    have hbi := hbid y (mem_filter.mp hy).1
    simp only [agentBid_apply, agentKnowledge, (mem_filter.mp hy).2] at hbi
    rwa [condExpect_apply, div_eq_iff hpos.ne'] at hbi

/-- Orthogonality core of Theorem 26.9: constant `roundPrice = p` forces every `agentBid = p`. -/
theorem agentBid_eq_of_roundPrice_const {f : (Fin n → Bool) → Bool}
    {P : (Fin n → Bool) → ℝ} {S : Finset (Fin n → Bool)} (hS : S ⊆ priorSupport P) {p : ℝ}
    (hconst : ∀ y ∈ S, roundPrice f P S y = p) :
    ∀ i : Fin n, ∀ y ∈ S, agentBid f P S i y = p := by
  intro i y hy
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i.isLt).ne'
  let fv : (Fin n → Bool) → ℝ := fun z => if f z then 1 else 0
  have horth (j : Fin n) :
      ∑ z ∈ S, P z * (agentBid f P S j z - p) * (fv z - agentBid f P S j z) = 0 := by
    have hpart (b : Bool) :
        ∑ z ∈ S.filter (fun w => w j = b),
          P z * (agentBid f P S j z - p) * (fv z - agentBid f P S j z) = 0 := by
      let Sb := S.filter fun w => w j = b
      rw [show (∑ z ∈ Sb, P z * (agentBid f P S j z - p) * (fv z - agentBid f P S j z)) =
            (condExpect f P Sb - p) * ∑ z ∈ Sb, P z * (fv z - condExpect f P Sb) by
          rw [mul_sum]
          refine sum_congr rfl fun z hz => ?_
          simp only [agentBid_apply, agentKnowledge, Sb, (mem_filter.mp hz).2]
          ring,
        sum_condExpect_orthog ((filter_subset _ _).trans hS), mul_zero]
    rw [sum_filter_bool S (fun z => z j), hpart true, hpart false, add_zero]
  have hsum_zero : ∑ j : Fin n, ∑ z ∈ S, P z * (agentBid f P S j z - p) ^ 2 = 0 := by
    rw [show (∑ j : Fin n, ∑ z ∈ S, P z * (agentBid f P S j z - p) ^ 2) =
          (∑ z ∈ S, P z * (∑ j : Fin n, (agentBid f P S j z - p)) * (fv z - p)) -
            ∑ j : Fin n, ∑ z ∈ S, P z * (agentBid f P S j z - p) * (fv z - agentBid f P S j z) by
        sum_ring,
      sum_eq_zero fun z hz => by
        have hpz := (div_eq_iff hn').mp (roundPrice_apply f P S z ▸ hconst z hz)
        simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_comm (n : ℝ), ← hpz, sub_self, mul_zero, zero_mul],
      sum_eq_zero fun j _ => horth j, sub_zero]
  have hnn : ∀ j, ∀ z ∈ S, 0 ≤ P z * (agentBid f P S j z - p) ^ 2 := fun _ _ hz =>
    mul_nonneg (mem_priorSupport.mp (hS hz)).le (sq_nonneg _)
  have hy0 := (sum_eq_zero_iff_of_nonneg (hnn i)).mp
    ((sum_eq_zero_iff_of_nonneg fun j _ => sum_nonneg (hnn j)).mp hsum_zero i (mem_univ i)) y hy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy0).resolve_left
    (mem_priorSupport.mp (hS hy)).ne'))

/-- Law of total expectation (Theorem 26.9): constant `agentBid = p` implies `condExpect = p`. -/
theorem condExpect_eq_of_agentBid_const {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {S : Finset (Fin n → Bool)} (hS : S ⊆ priorSupport P) (hne : S.Nonempty)
    {i₀ : Fin n} {p : ℝ} (hbid : ∀ y ∈ S, agentBid f P S i₀ y = p) : condExpect f P S = p := by
  have htot : (∑ z ∈ S, if f z then P z else 0) = p * ∑ z ∈ S, P z := by
    rw [sum_filter_bool S (fun z => z i₀), sum_filter_bool S (fun z => z i₀) P,
      sum_filter_coord_eq_mul_of_agentBid_eq hS hbid true,
      sum_filter_coord_eq_mul_of_agentBid_eq hS hbid false, mul_add]
  rw [condExpect_apply, htot, mul_div_cancel_right₀ _ (sum_pos_of_subset_priorSupport hS hne).ne']

/-- Weighted-threshold sufficiency core (Theorem 26.12) via the signed residual measure
`q y = P y * ((if f y then 1 else 0) - p)`. -/
theorem not_exists_true_false_of_isWeightedThreshold_eq_bids {f : (Fin n → Bool) → Bool}
    (hf : IsWeightedThreshold f) {P : (Fin n → Bool) → ℝ} {S : Finset (Fin n → Bool)}
    (hS : S ⊆ priorSupport P) {p : ℝ}
    (hbid : ∀ i : Fin n, ∀ y ∈ S, agentBid f P S i y = p)
    {y₁ y₀ : Fin n → Bool} (hy₁ : y₁ ∈ S) (hy₀ : y₀ ∈ S)
    (hf₁ : f y₁ = true) (hf₀ : f y₀ = false) : False := by
  obtain ⟨w₀, w, hw⟩ := isWeightedThreshold_iff.mp hf
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp fun h : y₁ = y₀ => Bool.false_ne_true (hf₀ ▸ h ▸ hf₁)
  have hce : condExpect f P S = p := condExpect_eq_of_agentBid_const hS ⟨y₁, hy₁⟩ (hbid i₀)
  let q : (Fin n → Bool) → ℝ := fun y => P y * ((if f y then (1 : ℝ) else 0) - p)
  let L : (Fin n → Bool) → ℝ := fun y => w₀ + ∑ i : Fin n, w i * (if y i then 1 else 0)
  have hM_pos (b : Bool) {y : Fin n → Bool} (hy : y ∈ S) (hfy : f y = b) :
      0 < ∑ z ∈ S.filter (fun z => f z = b), P z :=
    sum_pos_of_subset_priorSupport ((filter_subset _ _).trans hS) ⟨y, mem_filter.mpr ⟨hy, hfy⟩⟩
  have hM₁_pos := hM_pos true hy₁ hf₁
  have hM₀_pos := hM_pos false hy₀ hf₀
  have hp_eq : (∑ y ∈ S.filter (fun y => f y = true), P y) =
      p * ((∑ y ∈ S.filter (fun y => f y = true), P y) +
        ∑ y ∈ S.filter (fun y => f y = false), P y) := by
    rw [← sum_filter_bool S f P, sum_filter]
    rwa [condExpect_apply, div_eq_iff (by linarith [sum_filter_bool S f P])] at hce
  have hp_pos : 0 < p := by nlinarith
  have h1mp_pos : 0 < 1 - p := by nlinarith
  have hq_sum : ∑ y ∈ S, q y = 0 := by simpa only [q, ← hce] using sum_condExpect_orthog hS
  have hq_coord (i : Fin n) : ∑ y ∈ S, q y * (if y i then 1 else 0) = 0 := by
    rw [show (∑ y ∈ S, q y * (if y i then 1 else 0)) =
          (∑ z ∈ S.filter (fun w => w i = true), if f z then P z else 0) -
            p * ∑ z ∈ S.filter (fun w => w i = true), P z by
        rw [mul_sum, sum_filter, sum_filter, ← sum_sub_distrib]
        exact sum_congr rfl fun y _ => by
          simp only [q]
          cases f y <;> cases y i <;> simp <;> ring,
      sum_filter_coord_eq_mul_of_agentBid_eq hS (hbid i) true, sub_self]
  have hzero : ∑ y ∈ S, q y * (L y - 1) = 0 := by
    rw [show ∑ y ∈ S, q y * (L y - 1) =
          (w₀ - 1) * (∑ y ∈ S, q y) + ∑ i : Fin n, w i * ∑ y ∈ S, q y * (if y i then 1 else 0) by
        sum_ring [L],
      hq_sum, mul_zero, zero_add, sum_eq_zero fun i _ => by rw [hq_coord i, mul_zero]]
  have hfalse_pos {y : Fin n → Bool} (hy : y ∈ S) (hfy : f y = false) : 0 < q y * (L y - 1) := by
    have hlt : L y < 1 := lt_of_not_ge fun h => Bool.false_ne_true (hfy ▸ (hw y).mpr h)
    have hrew : q y * (L y - 1) = P y * (p * (1 - L y)) := by
      simp only [q, hfy, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hrew]
    exact mul_pos (mem_priorSupport.mp (hS hy)) (mul_pos hp_pos (by linarith))
  have hpos : 0 < ∑ y ∈ S, q y * (L y - 1) := by
    refine sum_pos' (fun y hy => ?_) ⟨y₀, hy₀, hfalse_pos hy₀ hf₀⟩
    cases hfy : f y
    · exact (hfalse_pos hy hfy).le
    · simp only [q, hfy, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (mem_priorSupport.mp (hS hy)).le h1mp_pos.le)
        (sub_nonneg.mpr ((hw y).mp hfy))
  linarith

/-- Hahn–Banach separation core of Theorem 26.13: non-threshold `f` has `0 < n` and intersecting
convex hulls for its embedded `true` and `false` fibers. -/
theorem not_disjoint_convexHull_boolEmbed_of_not_isWeightedThreshold
    {f : (Fin n → Bool) → Bool} (hf : ¬ IsWeightedThreshold f) :
    0 < n ∧ ¬ Disjoint
      (convexHull ℝ (boolEmbed '' {y : Fin n → Bool | f y = true}))
      (convexHull ℝ (boolEmbed '' {y : Fin n → Bool | f y = false})) := by
  have hn : 0 < n := by
    by_contra hn0
    obtain rfl : n = 0 := by omega
    refine hf (isWeightedThreshold_iff.mpr ⟨if f Fin.elim0 then 1 else 0, 0, fun x => ?_⟩)
    obtain rfl : x = Fin.elim0 := funext fun i => i.elim0
    cases f Fin.elim0 <;> simp
  refine ⟨hn, fun hdisj => ?_⟩
  let A : Set (Fin n → ℝ) := boolEmbed '' {y : Fin n → Bool | f y = true}
  let B : Set (Fin n → ℝ) := boolEmbed '' {y : Fin n → Bool | f y = false}
  obtain ⟨φ, u, v, hA_lt, huv, hB_gt⟩ :=
    geometric_hahn_banach_compact_closed (convex_convexHull ℝ A)
      ((Set.toFinite A).isCompact_convexHull ℝ) (convex_convexHull ℝ B)
      ((Set.toFinite B).isClosed_convexHull ℝ) hdisj
  have hφ_eval (z : Fin n → ℝ) : φ z = ∑ i : Fin n, φ (Pi.single i 1) * z i := by
    have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine hf (isWeightedThreshold_iff.mpr ⟨1 + u, fun i => -φ (Pi.single i 1), fun x => ?_⟩)
  rw [show 1 + u + ∑ i : Fin n, (-φ (Pi.single i 1)) * (if x i then 1 else 0) =
      1 + u - φ (boolEmbed x) by
    rw [hφ_eval (boolEmbed x)]
    simp only [boolEmbed, neg_mul, sum_neg_distrib, sub_eq_add_neg, add_assoc]]
  refine ⟨fun hfx => by linarith [hA_lt (boolEmbed x) (subset_convexHull ℝ A ⟨x, hfx, rfl⟩)],
    fun hge => ?_⟩
  by_contra hfx
  linarith [hB_gt (boolEmbed x) (subset_convexHull ℝ B ⟨x, Bool.eq_false_iff.mpr hfx, rfl⟩)]

/-- Collapse a convex combination of embedded `{y | f y = b}` vectors into a mixed strategy. -/
theorem exists_mixedStrategy_of_mem_convexHull_boolEmbed
    {f : (Fin n → Bool) → Bool} {b : Bool} {u : Fin n → ℝ}
    (hu : u ∈ convexHull ℝ (boolEmbed '' {y : Fin n → Bool | f y = b})) :
    ∃ α : (Fin n → Bool) → ℝ, IsMixedStrategy α ∧ (∀ y, 0 < α y → f y = b) ∧
      ∀ i : Fin n, ∑ y : Fin n → Bool, α y * boolEmbed y i = u i := by
  classical
  obtain ⟨κ, _, c, z, hc0, hc1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hu
  choose y hy_f hy_eq using hz
  let α : (Fin n → Bool) → ℝ := fun w => ∑ k ∈ Finset.univ.filter fun k => y k = w, c k
  have hα_supp (w : Fin n → Bool) (hw : 0 < α w) : f w = b := by
    have hne : (Finset.univ.filter fun k => y k = w).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp fun h => by simp [α, h] at hw
    obtain ⟨k, hk⟩ := hne
    exact (mem_filter.mp hk).2 ▸ hy_f k
  refine ⟨α, isMixedStrategy_iff.mpr ⟨fun _ => sum_nonneg fun k _ => hc0 k, by
    simpa only [α] using (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) c).trans hc1⟩,
    hα_supp, fun i => ?_⟩
  rw [← hsum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ w : Fin n → Bool, α w * boolEmbed w i
      = ∑ w : Fin n → Bool, ∑ k ∈ Finset.univ.filter (fun k => y k = w), c k * z k i :=
        sum_congr rfl fun w _ => by
          simp only [α, sum_mul]
          exact sum_congr rfl fun k hk => by rw [← (mem_filter.mp hk).2, hy_eq k]
    _ = ∑ k : κ, c k * z k i := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

/-- A `50/50` mixture of distributions on `{f = true}` and `{f = false}` with matching
coordinate-`i` means yields round-1 bid `1 / 2` for agent `i`. -/
theorem agentBid_half_mixture_eq_half {f : (Fin n → Bool) → Bool}
    {α β : (Fin n → Bool) → ℝ} (hα : IsMixedStrategy α) (hβ : IsMixedStrategy β)
    (hα_supp : ∀ y, 0 < α y → f y = true) (hβ_supp : ∀ y, 0 < β y → f y = false)
    (i : Fin n)
    (hmean : ∑ y : Fin n → Bool, α y * boolEmbed y i = ∑ y : Fin n → Bool, β y * boolEmbed y i)
    {y : Fin n → Bool}
    (hy : y ∈ priorSupport fun z => (1 / 2 : ℝ) * α z + (1 / 2 : ℝ) * β z) :
    agentBid f (fun z => (1 / 2 : ℝ) * α z + (1 / 2 : ℝ) * β z)
      (priorSupport fun z => (1 / 2 : ℝ) * α z + (1 / 2 : ℝ) * β z) i y = 1 / 2 := by
  set P : (Fin n → Bool) → ℝ := fun z => (1 / 2) * α z + (1 / 2) * β z
  have hP_nn (z : Fin n → Bool) : 0 ≤ P z :=
    add_nonneg (mul_nonneg (by norm_num) (hα.nonneg z)) (mul_nonneg (by norm_num) (hβ.nonneg z))
  have hzero {μ : (Fin n → Bool) → ℝ} (hμ : IsMixedStrategy μ) {b : Bool}
      (hsupp : ∀ z, 0 < μ z → f z = b) {z : Fin n → Bool} (hz : f z ≠ b) : μ z = 0 :=
    (hμ.nonneg z).eq_or_lt.elim Eq.symm fun hp => absurd (hsupp z hp) hz
  set K := agentKnowledge (priorSupport P) i y
  have hK_pos : 0 < ∑ z ∈ K, P z :=
    sum_pos_of_subset_priorSupport (filter_subset _ _) ⟨y, mem_agentKnowledge.mpr ⟨hy, rfl⟩⟩
  have hsum_eq (g : (Fin n → Bool) → ℝ) (hg : ∀ z, P z = 0 → g z = 0) :
      ∑ z ∈ K, g z = ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = y i), g z :=
    sum_subset (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_agentKnowledge.mp hz).2⟩)
      fun z hz hzK => hg z (le_antisymm (le_of_not_gt fun hp =>
        hzK (mem_agentKnowledge.mpr ⟨mem_priorSupport.mpr hp, (mem_filter.mp hz).2⟩)) (hP_nn z))
  have htrue (μ : (Fin n → Bool) → ℝ) :
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z i = true), μ z =
        ∑ z : Fin n → Bool, μ z * boolEmbed z i := by
    simp only [boolEmbed, sum_filter]
    exact sum_congr rfl fun z _ => by cases z i <;> simp
  have hnum_eq : ∑ z ∈ K, (if f z then P z else 0) = ∑ z ∈ K, (if f z then 0 else P z) := by
    rw [hsum_eq _ (fun z hz => by simp [hz]), hsum_eq _ (fun z hz => by simp [hz]),
      sum_congr rfl fun z _ => show (if f z then P z else 0) = (1 / 2) * α z by
        cases hfz : f z <;> simp [P, hfz, hzero hα hα_supp, hzero hβ hβ_supp],
      sum_congr rfl fun z _ => show (if f z then 0 else P z) = (1 / 2) * β z by
        cases hfz : f z <;> simp [P, hfz, hzero hα hα_supp, hzero hβ hβ_supp],
      ← mul_sum, ← mul_sum]
    cases y i
    · have h1 := (sum_filter_bool Finset.univ (fun z : Fin n → Bool => z i) α).symm.trans
        hα.sum_eq_one
      have h2 := (sum_filter_bool Finset.univ (fun z : Fin n → Bool => z i) β).symm.trans
        hβ.sum_eq_one
      linarith [htrue α, htrue β, hmean]
    · rw [htrue α, htrue β, hmean]
  have hden_eq : ∑ z ∈ K, P z = (∑ z ∈ K, if f z then P z else 0) * 2 := by
    have hsplit : ∑ z ∈ K, P z =
        (∑ z ∈ K, if f z then P z else 0) + ∑ z ∈ K, if f z then 0 else P z := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun z _ => by cases f z <;> simp
    linarith
  have hnum_ne : (∑ z ∈ K, if f z then P z else 0) ≠ 0 := by linarith
  rw [agentBid_apply, condExpect_apply, hden_eq, ← div_div, div_self hnum_ne]

end Cslib.GameTheory.PredictionMarket.Internal
