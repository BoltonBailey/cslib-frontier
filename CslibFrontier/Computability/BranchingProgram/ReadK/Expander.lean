/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadK.QuadForm
public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RankSupport
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit computable Boolean read-`k` lower bounds via powered arithmetic expanders

Instantiates the quadratic-form read-`k` lower bound (`quadForm_readK_nbp_lower_bound`) with the
upper-triangular half of the adjacency matrix of the powered explicit arithmetic expander
`((RotationMap.arithmeticExpander m).pow (expanderWalkPower k)).toSimpleGraph`. Combining the
expander mixing lemma (`RotationMap.abs_card_interedges_sub_le_mul_sqrt`) with the sparse-row
rank bound (`Cslib.ForMathlib.Matrix.card_nonzero_columns_le_rank_mul`) yields `blockRank = Ω_k(m)`
across all balanced disjoint pairs (`blockRank_toSimpleGraph_pow_ge`), giving unconditional
`2 ^ Ω_k(m)`
size lower bounds and superpolynomial separations for syntactic read-`k`-times nondeterministic
and deterministic Boolean branching programs
[Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993],
[Okol'nishnikova][Okolnishnikova1993].

## Main definitions

* `Cslib.BranchingPrograms.upperHalfAdjMatrix`: strictly upper-triangular half of a simple graph's
  adjacency matrix over `ZMod 2`.
* `Cslib.BranchingPrograms.expanderWalkPower`,
  `Cslib.BranchingPrograms.expanderWalkQuadMatrix`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm`: explicit computable Boolean quadratic-form family
  built from powered arithmetic expanders.

## Main results

* `Cslib.BranchingPrograms.blockRank_toSimpleGraph_pow_ge`: linear `blockRank` lower bound for
  sufficiently high powers of any spectral expander rotation map.
* `Cslib.BranchingPrograms.expanderWalkQuadForm_readK_nbp_lower_bound`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm_readK_bp_lower_bound`: unconditional `2 ^ Ω_k(m)`
  read-`k` `NBP` and `BranchingProgram` lower bounds.
* `Cslib.BranchingPrograms.expanderWalkQuadForm_readK_nbp_not_poly`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm_readK_bp_not_poly`: superpolynomial separations.

## References

* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [E. A. Okol'nishnikova, *On Lower Bounds for Branching Programs*][Okolnishnikova1993]
-/

public section

open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)

namespace Cslib.BranchingPrograms

open Finset Matrix Cslib.BitString Cslib.RotationMap
open Cslib.ForMathlib.Matrix (card_nonzero_columns_le_rank_mul)

/-! ### Explicit computable Boolean function family via powered arithmetic expanders -/

/-- The strictly upper-triangular half of the adjacency matrix of a simple graph on `Fin m` over
`𝔽₂ = ZMod 2`. Its polar matrix `M + Mᵀ` equals the full adjacency matrix `H.adjMatrix (ZMod 2)`.
-/
@[expose]
def upperHalfAdjMatrix {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => if i < j ∧ H.Adj i j then 1 else 0

/-- The polar matrix `upperHalfAdjMatrix H + (upperHalfAdjMatrix H)ᵀ` is the full `𝔽₂`-adjacency
matrix of `H`. -/
theorem upperHalfAdjMatrix_add_transpose {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    upperHalfAdjMatrix H + (upperHalfAdjMatrix H)ᵀ = H.adjMatrix (ZMod 2) := by
  ext i j
  simp only [Matrix.add_apply, transpose_apply, upperHalfAdjMatrix, Matrix.of_apply,
    SimpleGraph.adjMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · by_cases hadj : H.Adj i j <;> simp [hij, not_lt.mpr hij.le, hadj]
  · simp
  · by_cases hadj : H.Adj i j <;> simp [not_lt.mpr hji.le, hji, hadj, H.adj_comm]

/-- **Block-rank lower bound for powered rotation maps**: for any regular rotation map `G` on
`Fin m`, power `t`, and disjoint sets `A, B` of size at least `s`, if
`G.spectralExpansion ^ (2 * t) * m ^ 2 ≤ s ^ 2 / 2`, then the `𝔽₂`-adjacency matrix of
`(G.pow t).toSimpleGraph` has `blockRank A B ≥ s / (2 * (Fintype.card D) ^ t)`. -/
theorem blockRank_toSimpleGraph_pow_ge {m t s : ℕ} {D : Type*} [Fintype D] [Nonempty D]
    (G : RotationMap (Fin m) D) (A B : Finset (Fin m)) (hAB : Disjoint A B)
    (hA : s ≤ #A) (hB : s ≤ #B)
    (hspec : G.spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 / 2) :
    s / (2 * (Fintype.card D) ^ t) ≤
      (((G.pow t).toSimpleGraph.adjMatrix (ZMod 2)).blockRank
        (↑A : Set (Fin m)) (↑B : Set (Fin m))) := by
  classical
  set Gt := G.pow t
  set Ht := Gt.toSimpleGraph
  set M : Matrix A B (ZMod 2) := (Ht.adjMatrix (ZMod 2)).submatrix Subtype.val Subtype.val
  have hM_ne (u : A) (v : B) : M u v ≠ 0 ↔ Ht.Adj u.val v.val := by
    simp [M, SimpleGraph.adjMatrix_apply]
  have hrow (u : A) : #{v : B | M u v ≠ 0} ≤ (Fintype.card D) ^ t :=
    (card_image_of_injective _ Subtype.val_injective).symm.trans_le <|
      (card_le_card fun w hw => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
        obtain ⟨_, d, hd⟩ := Gt.toSimpleGraph_adj.mp ((hM_ne u v).mp (mem_filter.mp hv).2)
        exact mem_image.mpr ⟨d, mem_univ d, hd⟩).trans
        (card_image_le.trans_eq (by simp))
  let B₀ : Finset (Fin m) := B.filter fun v => ∃ u ∈ A, Ht.Adj u v
  let B₁ : Finset (Fin m) := B \ B₀
  have hB₀_card : #B₀ ≤ M.rank * (Fintype.card D) ^ t := by
    have hB₀_eq : B₀ = (Finset.univ.filter fun v : B => ∃ u : A, M u v ≠ 0).image Subtype.val :=
      Finset.ext fun v => by simp [B₀, hM_ne, and_comm]
    rw [hB₀_eq, card_image_of_injective _ Subtype.val_injective]
    exact card_nonzero_columns_le_rank_mul M ((Fintype.card D) ^ t) hrow
  have hB_split : #B₁ + #B₀ = #B := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hinter : Gt.interedges A B₁ = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
    obtain ⟨hpA, hpB₁⟩ := Gt.mem_interedges.mp hp
    obtain ⟨hpB, hpNotB₀⟩ := mem_sdiff.mp hpB₁
    have hne : p.1 ≠ Gt.neighbor p.1 p.2 := fun h => disjoint_left.mp hAB hpA (h ▸ hpB)
    exact hpNotB₀ (mem_filter.mpr ⟨hpB, p.1, hpA, Gt.toSimpleGraph_adj.mpr ⟨hne, p.2, rfl⟩⟩)
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · simp
  have hA_pos : 0 < #A := lt_of_lt_of_le hs_pos hA
  have hm_pos : (0 : ℝ) < m :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hA_pos (by simpa using card_le_univ A))
  have hB₁_bound : (#A : ℝ) * #B₁ ≤ G.spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2 := by
    set P : ℝ := (#A : ℝ) * #B₁
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 (by exact_mod_cast hm_pos)
    have hmix := Gt.abs_card_interedges_sub_le_mul_sqrt A B₁
    rw [hinter, card_empty, Nat.cast_zero, zero_sub, abs_neg, Fintype.card_fin,
      abs_of_nonneg (by positivity)] at hmix
    have hP_le : P ≤ G.spectralExpansion ^ t * m * √P := le_of_mul_le_mul_left (by
      have hpow := G.spectralExpansion_pow_le t
      have h1 : (Fintype.card (Fin t → D) : ℝ) * #A * #B₁ ≤
          G.spectralExpansion ^ t * (Fintype.card (Fin t → D) : ℝ) * √P * m :=
        (div_le_iff₀ hm_pos).mp (hmix.trans (by gcongr))
      linarith [show (Fintype.card (Fin t → D) : ℝ) * P =
          (Fintype.card (Fin t → D) : ℝ) * #A * #B₁ by ring])
      (Nat.cast_pos.mpr (Fintype.card_pos (α := Fin t → D)))
    simpa only [mul_pow, ← pow_mul, mul_comm t 2] using
      (by nlinarith [Real.sq_sqrt (show 0 ≤ P by positivity),
        sq_nonneg (√P - G.spectralExpansion ^ t * m)] : P ≤ (G.spectralExpansion ^ t * m) ^ 2)
  have hB_le : #B ≤ 2 * #B₀ := by
    have hsplit : (#A : ℝ) * #B = (#A : ℝ) * #B₁ + (#A : ℝ) * #B₀ := by
      exact_mod_cast (show #A * #B = #A * #B₁ + #A * #B₀ by rw [← mul_add, hB_split])
    have hAB_ge : (s : ℝ) ^ 2 ≤ (#A : ℝ) * #B := sq (s : ℝ) ▸
      mul_le_mul (by exact_mod_cast hA) (by exact_mod_cast hB) (by positivity) (by positivity)
    exact_mod_cast le_of_mul_le_mul_left (by linarith : (#A : ℝ) * #B ≤ (#A : ℝ) * (2 * #B₀))
      (Nat.cast_pos.mpr hA_pos)
  rw [Matrix.blockRank_eq_rank]
  change s / (2 * (Fintype.card D) ^ t) ≤ M.rank
  exact Nat.div_le_of_le_mul (by nlinarith)

/-- Explicit walk length `t(k) = 64 * 4 ^ k * (400 * 257 ^ 16)` making the spectral expansion of
`(arithmeticExpander m).pow t(k)` at most `1 / (64 * 4 ^ k)`. -/
@[expose]
def expanderWalkPower (k : ℕ) : ℕ :=
  64 * 4 ^ k * (400 * 257 ^ 16)

/-- Explicit computable quadratic-form matrix over `𝔽₂` on `Fin m` built from the `t`-th power of
`RotationMap.arithmeticExpander m`. -/
@[expose]
def expanderWalkQuadMatrix (m t : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  upperHalfAdjMatrix ((RotationMap.arithmeticExpander m).pow t).toSimpleGraph

/-- Explicit computable Boolean function on `Fin m → Bool` given by the quadratic form of the
`t`-th power of `RotationMap.arithmeticExpander m`. -/
@[expose]
def expanderWalkQuadForm (m t : ℕ) (x : Fin m → Bool) : Bool :=
  BitString.quadForm (expanderWalkQuadMatrix m t) x

/-- Explicit spectral decay bound for `arithmeticExpander m` at power `expanderWalkPower k`. -/
private theorem arithmeticExpander_spectral_decay (m k : ℕ) :
    (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * expanderWalkPower k) *
      (64 * (4 : ℝ) ^ k) ^ 2 ≤ 1 := by
  set ε : ℝ := 9 / (400 * (257 : ℝ) ^ 16)
  set t := expanderWalkPower k
  have hspec : (RotationMap.arithmeticExpander m).spectralExpansion ≤ 1 - ε :=
    (RotationMap.spectralExpansion_arithmeticExpander_le m).trans (by norm_num [ε])
  have hprod : (1 - ε) ^ t * (1 + ε) ^ t ≤ 1 := mul_pow (1 - ε) (1 + ε) t ▸
    (pow_le_pow_left₀ (by norm_num [ε]) (by norm_num [ε] : (1 - ε) * (1 + ε) ≤ 1) t).trans
      (by simp)
  have hte : 64 * (4 : ℝ) ^ k ≤ (1 + ε) ^ t := le_trans (by
    have hcalc : (t : ℝ) * ε = 9 * (64 * (4 : ℝ) ^ k) := by
      simp only [t, expanderWalkPower, ε, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    linarith [show (0 : ℝ) ≤ 64 * (4 : ℝ) ^ k by positivity])
    (one_add_mul_le_pow (by norm_num [ε]) t)
  have hstep : (RotationMap.arithmeticExpander m).spectralExpansion ^ t * (64 * (4 : ℝ) ^ k) ≤ 1 :=
    (mul_le_mul
      (pow_le_pow_left₀ (RotationMap.arithmeticExpander m).spectralExpansion_nonneg hspec t)
      hte (by positivity) (pow_nonneg (by norm_num [ε]) t)).trans hprod
  simpa only [mul_pow, ← pow_mul, mul_comm t 2, one_pow] using
    pow_le_pow_left₀ (by positivity) hstep 2

/-- **Unconditional exponential read-`k` NBP lower bound for an explicit computable Boolean
function family** [Borodin, Razborov and Smolensky][BorodinRazborovSmolensky1993],
[Okol'nishnikova][Okolnishnikova1993]: for every `k ≥ 1`, setting `t = expanderWalkPower k` and
`D_k = 2 * (2 * 257 ^ 12) ^ t` (a constant depending only on `k`), every syntactic read-`k`-times
Boolean `NBP` computing `expanderWalkQuadForm m t` on
`m ≥ max (64 * k ^ 2 * 4 ^ k) (16 * 4 ^ k * D_k)` inputs satisfies
`2 ^ (m / (16 * 4 ^ k) / D_k) ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2)`. -/
theorem expanderWalkQuadForm_readK_nbp_lower_bound
    {m n k : ℕ} (P : NBP (Fin m) Bool n)
    (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hm_rank : 16 * 4 ^ k * (2 * (2 * 257 ^ 12) ^ expanderWalkPower k) ≤ m)
    (hcomp : ∀ x, P.Accepts x ↔ expanderWalkQuadForm m (expanderWalkPower k) x = true) :
    2 ^ (m / (16 * 4 ^ k) / (2 * (2 * 257 ^ 12) ^ expanderWalkPower k)) ≤
      4 * (P.wireCount + 1) ^ (4 * k ^ 2) := by
  set t := expanderWalkPower k
  set s := m / (16 * 4 ^ k)
  set Dk := 2 * (2 * 257 ^ 12) ^ t
  have hr_pos : 1 ≤ s / Dk :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr
      ((Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith))
  have hcardD : Fintype.card (AffinePlaneFamilyLabel (ZMod 257) 257) = 2 * 257 ^ 12 := by
    have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    exact RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  have hspec : (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2 ≤
      (s : ℝ) ^ 2 / 2 := by
    have hs_ge2 : 2 ≤ s := (Nat.le_div_iff_mul_le (by positivity)).mpr <| by
      have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
      exact (show 2 * (16 * 4 ^ k) ≤ 64 * k ^ 2 * 4 ^ k by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)).trans hm
    have hm_le_32s : (m : ℝ) ≤ 32 * (4 : ℝ) ^ k * s := by
      have h1 : m ≤ 16 * 4 ^ k * (s + 1) := le_of_lt (Nat.lt_mul_div_succ m (by positivity))
      have h3 : m ≤ 32 * 4 ^ k * s :=
        h1.trans ((Nat.mul_le_mul_left _ (by omega : s + 1 ≤ 2 * s)).trans_eq (by ring))
      exact_mod_cast h3
    have hsq_m : (m : ℝ) ^ 2 ≤ (64 * (4 : ℝ) ^ k) ^ 2 * ((s : ℝ) ^ 2 / 2) := by
      have h1 : (m : ℝ) ^ 2 ≤ (32 * (4 : ℝ) ^ k * s) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_32s 2
      have : (0 : ℝ) ≤ ((4 : ℝ) ^ k) ^ 2 * (s : ℝ) ^ 2 := by positivity
      linarith [show (64 * (4 : ℝ) ^ k) ^ 2 * ((s : ℝ) ^ 2 / 2) - (32 * (4 : ℝ) ^ k * s) ^ 2 =
        1024 * (((4 : ℝ) ^ k) ^ 2 * (s : ℝ) ^ 2) by ring]
    calc (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2
        ≤ (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) *
            ((64 * (4 : ℝ) ^ k) ^ 2 * ((s : ℝ) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hsq_m
            (pow_nonneg (RotationMap.arithmeticExpander m).spectralExpansion_nonneg _)
      _ = ((RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) *
            (64 * (4 : ℝ) ^ k) ^ 2) * ((s : ℝ) ^ 2 / 2) := by ring
      _ ≤ 1 * ((s : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (arithmeticExpander_spectral_decay m k) (by positivity)
      _ = (s : ℝ) ^ 2 / 2 := one_mul _
  refine quadForm_readK_nbp_lower_bound (expanderWalkQuadMatrix m t) P hk hread hm hr_pos ?_ hcomp
  intro A B hAB hA hB
  rw [expanderWalkQuadMatrix, upperHalfAdjMatrix_add_transpose]
  simpa only [hcardD] using
    blockRank_toSimpleGraph_pow_ge (RotationMap.arithmeticExpander m) A B hAB hA hB hspec

/-- **Unconditional exponential read-`k` deterministic branching program lower bound for an
explicit computable Boolean function family**: under the same thresholds, every syntactic
read-`k`-times deterministic Boolean `BranchingProgram` computing `expanderWalkQuadForm m t`
satisfies `2 ^ (m / (16 * 4 ^ k) / D_k) ≤ 4 * (3 * P.size + 2) ^ (4 * k ^ 2)`. -/
theorem expanderWalkQuadForm_readK_bp_lower_bound
    {m k : ℕ} (P : BranchingProgram (Fin m) Bool)
    (hk : 1 ≤ k) (hread : P.IsReadK k)
    (hm : 64 * k ^ 2 * 4 ^ k ≤ m)
    (hm_rank : 16 * 4 ^ k * (2 * (2 * 257 ^ 12) ^ expanderWalkPower k) ≤ m)
    (hcomp : ∀ x, P.eval x = expanderWalkQuadForm m (expanderWalkPower k) x) :
    2 ^ (m / (16 * 4 ^ k) / (2 * (2 * 257 ^ 12) ^ expanderWalkPower k)) ≤
      4 * (3 * P.size + 2) ^ (4 * k ^ 2) := by
  have hlb := expanderWalkQuadForm_readK_nbp_lower_bound P.toNBP hk hread.toNBP hm hm_rank
    fun x => by rw [P.accepts_toNBP_iff, hcomp x]
  have hwc : P.toNBP.wireCount + 1 ≤ 3 * P.size + 2 := by
    have := P.wireCount_toNBP_le_card_add_one
    simp only [Fintype.card_bool] at this
    omega
  exact hlb.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hwc _))

/-- Elementary exponential-beats-polynomial helper: for every `c ≥ 1`, `d`, `e`, there exists `M`
such that for all `m ≥ M`, `4 * (m ^ d + 1) ^ e < 2 ^ (m / c)`. -/
private theorem exists_exp_gt_poly_div (c d e : ℕ) (hc : 1 ≤ c) :
    ∃ M : ℕ, ∀ m ≥ M, 4 * (m ^ d + 1) ^ e < 2 ^ (m / c) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow ((4 * (2 * c ^ d) ^ e : ℕ) : ℝ) (d * e) one_lt_two)
  refine ⟨T * c, fun m hm => ?_⟩
  set t := m / c
  have ht_ge : T ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr hm
  have hpoly_le : 4 * (m ^ d + 1) ^ e ≤ 4 * (2 * c ^ d) ^ e * (t + 1) ^ (d * e) := by
    have hm_le : m ≤ c * (t + 1) := le_of_lt (Nat.lt_mul_div_succ m (by omega))
    have hmd : m ^ d + 1 ≤ 2 * c ^ d * (t + 1) ^ d := by
      have h1 : m ^ d ≤ c ^ d * (t + 1) ^ d := by
        simpa only [mul_pow] using Nat.pow_le_pow_left hm_le d
      have h2 : 1 ≤ c ^ d * (t + 1) ^ d := Nat.mul_pos (Nat.pow_pos hc) (Nat.pow_pos (by omega))
      linarith
    calc 4 * (m ^ d + 1) ^ e
        ≤ 4 * (2 * c ^ d * (t + 1) ^ d) ^ e := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hmd e)
      _ = 4 * (2 * c ^ d) ^ e * (t + 1) ^ (d * e) := by rw [mul_pow, ← pow_mul, mul_assoc]
  have hleR : ((4 * (m ^ d + 1) ^ e : ℕ) : ℝ) ≤
      ((4 * (2 * c ^ d) ^ e : ℕ) : ℝ) * ((t : ℝ) + 1) ^ (d * e) := by
    exact_mod_cast hpoly_le
  have hreal : ((4 * (m ^ d + 1) ^ e : ℕ) : ℝ) < ((2 ^ t : ℕ) : ℝ) :=
    hleR.trans_lt (by simpa using hT t ht_ge)
  exact_mod_cast hreal

/-- **Superpolynomial separation for syntactic read-`k`-times Boolean NBPs**: for every `k ≥ 1`
and every polynomial degree `d`, there exists `M` such that for all `m ≥ M`, no syntactic
read-`k`-times Boolean `NBP` of wire count at most `m ^ d` computes
`expanderWalkQuadForm m (expanderWalkPower k)`. -/
theorem expanderWalkQuadForm_readK_nbp_not_poly (k d : ℕ) (hk : 1 ≤ k) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ {n : ℕ} (P : NBP (Fin m) Bool n),
      P.IsReadK k →
      (∀ x, P.Accepts x ↔ expanderWalkQuadForm m (expanderWalkPower k) x = true) →
      m ^ d < P.wireCount := by
  set c := 16 * 4 ^ k * (2 * (2 * 257 ^ 12) ^ expanderWalkPower k)
  obtain ⟨M₀, hM₀⟩ := exists_exp_gt_poly_div c d (4 * k ^ 2) (Nat.pos_of_ne_zero (by positivity))
  refine ⟨max M₀ (max (64 * k ^ 2 * 4 ^ k) c), fun m hm n P hread hcomp => ?_⟩
  by_contra hle
  push Not at hle
  have hlb := expanderWalkQuadForm_readK_nbp_lower_bound P hk hread
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm)
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm) hcomp
  rw [Nat.div_div_eq_div_mul] at hlb
  change 2 ^ (m / c) ≤ 4 * (P.wireCount + 1) ^ (4 * k ^ 2) at hlb
  have hgt := hM₀ m (le_trans (le_max_left _ _) hm)
  have hmono : 4 * (P.wireCount + 1) ^ (4 * k ^ 2) ≤ 4 * (m ^ d + 1) ^ (4 * k ^ 2) :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) _)
  omega

/-- **Superpolynomial separation for syntactic read-`k`-times deterministic Boolean branching
programs**: for every `k ≥ 1` and every polynomial degree `d`, there exists `M` such that for all
`m ≥ M`, no syntactic read-`k`-times deterministic Boolean `BranchingProgram` of size at most
`m ^ d` computes `expanderWalkQuadForm m (expanderWalkPower k)`. -/
theorem expanderWalkQuadForm_readK_bp_not_poly (k d : ℕ) (hk : 1 ≤ k) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (P : BranchingProgram (Fin m) Bool),
      P.IsReadK k →
      (∀ x, P.eval x = expanderWalkQuadForm m (expanderWalkPower k) x) →
      m ^ d < P.size := by
  obtain ⟨M, hM⟩ := expanderWalkQuadForm_readK_nbp_not_poly k (d + 1) hk
  refine ⟨max M 4, fun m hm P hread hcomp => ?_⟩
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hm
  have hnbp := hM m (le_trans (le_max_left _ _) hm) P.toNBP hread.toNBP
    fun x => by rw [P.accepts_toNBP_iff, hcomp x]
  have hwc : P.toNBP.wireCount ≤ 3 * P.size + 1 := by
    simpa [Fintype.card_bool] using P.wireCount_toNBP_le_card_add_one
  by_contra hle
  push Not at hle
  have h2 : 3 * m ^ d + 1 ≤ m ^ (d + 1) := by
    rw [pow_succ]
    have hmd : 1 ≤ m ^ d := Nat.one_le_pow d m (by omega)
    exact (by omega : 3 * m ^ d + 1 ≤ m ^ d * 4).trans (Nat.mul_le_mul_left _ hm4)
  omega

end Cslib.BranchingPrograms
