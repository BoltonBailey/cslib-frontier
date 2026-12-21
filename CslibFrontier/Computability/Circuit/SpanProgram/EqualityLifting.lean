/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Computability.Circuit.SpanProgram.RankLowerBound
import CslibFrontier.Computability.Pebbling.Pyramid
import CslibFrontier.Computability.Pebbling.Reversible
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing

/-!
# Equality-Gadget Rank Lifting and Exponential Monotone Span Program Lower Bounds for `GEN_n`

This module proves an unconditional, characteristic-free, all-field exponential lower bound
`mSP_K(GEN_n) ≥ 2 ^ ((1 / 2) * n ^ (1 / 4))` for monotone span programs computing the monotone
generation problem `GEN_n` over every field `K` (including finite fields and characteristic `2`).

The proof follows the Nullstellensatz-to-monotone-span-program rank-lifting framework
(Robere–Pitassi–Rossman–Cook, FOCS 2016; Pitassi–Robere, STOC 2018, "Lifting Nullstellensatz to
Monotone Span Programs over Any Field"), combined with:

1. **Equality-gadget orthogonal-idempotent matrix lifting** (`eqProjOne`, `eqProjOrth`, `eqBlock`,
   `eqKronProj`, `eqLiftMatrix`, `mobiusWeight`, `rank_eqLiftMatrix_ge`, `rank_eqLiftMatrix_le`):
   Over any field `K` and gadget size `t ≥ 1` with `(t : K) ≠ 0`, `K^t = span(𝟏) ⊕ 𝟏^⊥` decomposes
   into orthogonal idempotents `eqProjOne K t` (rank `1`) and `eqProjOrth K t` (rank `t - 1`).
   Expanding the signed equality gadget block `eqBlock` in this basis gives an exact Kronecker
   spectral decomposition of `eqLiftMatrix w`, yielding:
   - a lower bound `(t - 1) ^ |V| ≤ (eqLiftMatrix w).rank` whenever `∑ z, w z ≠ 0`, and
   - an upper bound `∑ k ∈ Icc (r + 1) |V|, |V|.choose k * (t - 1) ^ (|V| - k)` whenever the
     superset sums `∑_{z ⊇ T} w z` vanish for all `|T| ≤ r`.
   Boolean Möbius inversion (`mobiusWeight`, `sum_mobiusWeight_superset`) converts any
   Nullstellensatz dual functional `L : Finset V → K` into weights `ψ = mobiusWeight L` with
   controlled superset sums. Choosing `t ∈ {4 * m + 1, 4 * m + 2}` so `(t : K) ≠ 0` (two
   consecutive natural numbers cannot both vanish in a field) makes the rank ratio exponential over
   every field `K`.
2. **Reversible-pebbling Nullstellensatz dual on the height-`h` pyramid `Π_h`**:
   The indicator `L(S) ∈ {0, 1}` of configurations `S ⊆ Π_h` reachable from `∅` in Bennett's
   reversible pebble game [Bennett1989] with budget `h + 1` satisfies `L ∅ = 1`, vanishes whenever
   `PyramidVertex.top h ∈ S` by Cook's pyramid black-pebbling lower bound [Cook1974],
   [Nordstrom2015Survey] (`Cslib.Pebbling.PyramidVertex.le_of_blackPebblable`), and is invariant
   under reversible pebbling steps at every source and internal vertex of `Π_h`.
3. **Embedding into `GEN_n` and Gál's Hadamard-rank criterion** ([Gal2001], [Jukna2012],
   Chapter 8):
   Embedding `Π_h × Fin t` into `Fin n` (with distinguished source `0` and target `n - 1`) maps
   every pair `(x, y)` of vertex labelings to a positive generation instance `aliceTriples x` and a
   negative generation instance `bobTriples y` whose positive witness slices are row-masked
   clause-weighted `eqLiftMatrix` matrices. Applying
   `Cslib.Circuits.MonotoneSpanProgram.rank_le_sum_rowDim_mul_rank_posWitnessSlice` yields
   `3 * 4 ^ (h - 1) ≤ 4 * P.size`, `2 ^ (2 * h - 3) ≤ P.size`, and for all `n ≥ 6561`
   `(2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)` over every field `K`.

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.reindex`: relabeling the parties of a monotone span program
  along an equivalence.
* `Cslib.Circuits.MonotoneSpanProgram.eqProjOne`, `Cslib.Circuits.MonotoneSpanProgram.eqProjOrth`,
  `Cslib.Circuits.MonotoneSpanProgram.eqBlock`: 1-coordinate projectors onto `span(𝟏)` and `𝟏^⊥`,
  and the signed equality gadget block.
* `Cslib.Circuits.MonotoneSpanProgram.eqKronProj`: Kronecker projector on `V → Fin t`.
* `Cslib.Circuits.MonotoneSpanProgram.eqSet`, `Cslib.Circuits.MonotoneSpanProgram.eqLiftMatrix`,
  `Cslib.Circuits.MonotoneSpanProgram.mobiusWeight`: agreement set, equality-lifted weight matrix,
  and Boolean Möbius inversion weights.
* `Cslib.Circuits.MonotoneSpanProgram.IsGenClosed`,
  `Cslib.Circuits.MonotoneSpanProgram.GenReachable`: closure relation and the monotone generation
  problem `GEN_n` on `Fin n × Fin n × Fin n`.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.size_reindex`,
  `Cslib.Circuits.MonotoneSpanProgram.accepts_reindex`: size and acceptance invariance under party
  reindexing.
* `Cslib.Circuits.MonotoneSpanProgram.sum_mobiusWeight_superset`: Boolean Möbius inversion
  over any commutative ring.
* `Cslib.Circuits.MonotoneSpanProgram.eqProjOne_mul_eqProjOne`,
  `Cslib.Circuits.MonotoneSpanProgram.eqProjOne_mul_eqProjOrth`,
  `Cslib.Circuits.MonotoneSpanProgram.eqProjOrth_mul_eqProjOne`,
  `Cslib.Circuits.MonotoneSpanProgram.eqProjOrth_mul_eqProjOrth`,
  `Cslib.Circuits.MonotoneSpanProgram.eqBlock_eq_add_smul`,
  `Cslib.Circuits.MonotoneSpanProgram.eqKronProj_mul`: orthogonal-idempotent algebra and spectral
  expansion of the equality gadget block.
* `Cslib.Circuits.MonotoneSpanProgram.rank_eqLiftMatrix_ge`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_eqLiftMatrix_le`: general rank lower and upper bounds
  for equality-lifted matrices over any field `K` with `(t : K) ≠ 0`.
* `Cslib.Circuits.MonotoneSpanProgram.three_mul_four_pow_le_four_mul_size_of_separates_gen`,
  `Cslib.Circuits.MonotoneSpanProgram.two_pow_two_mul_sub_three_le_size_gen`: discrete all-field
  exponential lower bounds for monotone span programs separating `GenReachable n`.
* `Cslib.Circuits.MonotoneSpanProgram.two_pow_half_rpow_quarter_le_size_gen`,
  `Cslib.Circuits.MonotoneSpanProgram.two_pow_half_rpow_quarter_le_size_gen_equiv`,
  `Cslib.Circuits.MonotoneSpanProgram.exists_exp_monotoneSpanProgram_lowerBound_gen`: explicit
  `2 ^ ((1 / 2) * n ^ (1 / 4))` monotone span program lower bound for `GEN_n` for all `n ≥ 6561`
  over every field `K`.

## References

* [Bennett1989] Charles H. Bennett, *Time/space trade-offs for reversible computation*,
  SIAM J. Comput. 18(4), 1989.
* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6.
* [Cook1974] Stephen A. Cook, *An observation on time-storage trade off*,
  J. Comput. System Sci. 9(3), 1974.
* [Gal2001] Anna Gál, *A Characterization of Span Program Size and Improved Lower Bounds for
  Monotone Span Programs*, Computational Complexity 10(4), 2001.
* [Jukna2012] Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*.
* [Nordstrom2015Survey] Jakob Nordström, *New wine into old wineskins: A survey of some pebbling
  classics with supplemental results*, 2015, Theorem 4.8.
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

universe u

/-! ### Section 0: Party reindexing for monotone span programs -/

section Reindex

/-- Relabel the party index type of a monotone span program along an equivalence `e`. -/
@[expose] def reindex {F Party Party' : Type*} (P : MonotoneSpanProgram F Party)
    (e : Party ≃ Party') : MonotoneSpanProgram F Party' where
  tailDim := P.tailDim
  rowDim j := P.rowDim (e.symm j)
  matrix j := P.matrix (e.symm j)

/-- Reindexing parties preserves the size of a monotone span program. -/
theorem size_reindex {F Party Party' : Type*} [Fintype Party] [Fintype Party']
    (P : MonotoneSpanProgram F Party) (e : Party ≃ Party') :
    (P.reindex e).size = P.size := by
  simpa only [size, reindex] using
    Fintype.sum_equiv e.symm (fun j => P.rowDim (e.symm j)) P.rowDim (fun _ => rfl)

/-- Reindexing parties preserves acceptance under `Finset.map e.symm.toEmbedding`. -/
theorem accepts_reindex {F Party Party' : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (e : Party ≃ Party') (s : Finset Party') :
    (P.reindex e).Accepts s ↔ P.Accepts (s.map e.symm.toEmbedding) := by
  constructor <;> intro hacc <;> by_contra hnot
  · obtain ⟨v, hv0, hnull⟩ := P.exists_nullVector_of_not_accepts hnot
    exact (P.reindex e).not_accepts_of_exists_nullVector v hv0
      (fun j hj => hnull (e.symm j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)) hacc
  · obtain ⟨v, hv0, hnull⟩ := (P.reindex e).exists_nullVector_of_not_accepts hnot
    exact P.not_accepts_of_exists_nullVector v hv0 (fun i hi => by
      rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      exact hnull j hj) hacc

end Reindex

/-! ### Section 1: Equality-gadget orthogonal-idempotent matrix lift -/

section EqLift

/-- 1-coordinate rank-`1` projector onto `span(𝟏) ⊆ K^t`, with all entries `(t : K)⁻¹`. -/
@[expose] noncomputable def eqProjOne (K : Type u) [Field K] (t : ℕ) :
    Matrix (Fin t) (Fin t) K :=
  Matrix.of fun _ _ => (t : K)⁻¹

/-- 1-coordinate rank-`(t - 1)` projector onto `𝟏^⊥ ⊆ K^t`: `I - eqProjOne K t`. -/
@[expose] noncomputable def eqProjOrth (K : Type u) [Field K] (t : ℕ) :
    Matrix (Fin t) (Fin t) K :=
  1 - eqProjOne K t

/-- Signed 1-coordinate equality gadget block: `I` when `b = true`, and `I - J` when `b = false`. -/
@[expose] def eqBlock (K : Type u) [Ring K] (t : ℕ) (b : Bool) :
    Matrix (Fin t) (Fin t) K :=
  Matrix.of fun i j => if b then (if i = j then 1 else 0) else (if i = j then 0 else -1)

/-- Kronecker product of 1-coordinate projectors on `V → Fin t`: `eqProjOne` on `S`,
`eqProjOrth` outside `S`. -/
@[expose] noncomputable def eqKronProj (K : Type u) [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] (t : ℕ) (S : Finset V) :
    Matrix (V → Fin t) (V → Fin t) K :=
  Matrix.of fun x y =>
    ∏ v : V, (if v ∈ S then eqProjOne K t else eqProjOrth K t) (x v) (y v)

/-- Agreement coordinate set `{v : V | x v = y v}` for `x, y : V → Fin t`. -/
@[expose] def eqSet {V : Type*} [Fintype V] {t : ℕ}
    (x y : V → Fin t) : Finset V :=
  Finset.univ.filter fun v => x v = y v

/-- Equality-lifted signed weight matrix on `V → Fin t`: entry `(x, y)` is
`w (eqSet x y) * (-1) ^ |V \ eqSet x y|`. -/
@[expose] def eqLiftMatrix {K : Type u} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (w : Finset V → K) : Matrix (V → Fin t) (V → Fin t) K :=
  Matrix.of fun x y => w (eqSet x y) * (-1 : K) ^ (Finset.univ \ eqSet x y).card

/-- Boolean Möbius inversion weights associated to a functional `L : Finset V → K`:
`mobiusWeight L z = ∑_{T ⊇ z} (-1) ^ (|T| - |z|) * L T`. -/
@[expose] def mobiusWeight {K : Type u} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
    (L : Finset V → K) (z : Finset V) : K :=
  ∑ T ∈ Finset.univ.filter (z ⊆ ·), (-1 : K) ^ (T.card - z.card) * L T

/-- Boolean Möbius inversion: summing `mobiusWeight L z` over all supersets `z ⊇ S` recovers `L S`,
over any commutative ring `K` (including characteristic `2`). -/
theorem sum_mobiusWeight_superset {K : Type u} [CommRing K] {V : Type*} [Fintype V]
    [DecidableEq V] (L : Finset V → K) (S : Finset V) :
    ∑ z ∈ Finset.univ.filter (S ⊆ ·), mobiusWeight L z = L S := by
  have hinner (T : Finset V) :
      (∑ z ∈ Finset.univ.filter (fun z : Finset V => S ⊆ z ∧ z ⊆ T),
        (-1 : K) ^ (T.card - z.card)) = if T = S then 1 else 0 := by
    by_cases hST : S ⊆ T
    · rw [Finset.sum_nbij' (g := fun D => (-1 : K) ^ D.card) (T \ ·) (T \ ·)
            (fun _ hz => Finset.mem_powerset.mpr
              (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.mem_filter.mp hz).2.1))
            (fun _ hD => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.subset_sdiff.mpr ⟨hST, disjoint_sdiff_self_right.mono_right
                (Finset.mem_powerset.mp hD)⟩, Finset.sdiff_subset⟩)
            (fun _ hz => Finset.sdiff_sdiff_eq_self (Finset.mem_filter.mp hz).2.2)
            (fun _ hD => Finset.sdiff_sdiff_eq_self
              ((Finset.mem_powerset.mp hD).trans Finset.sdiff_subset))
            (fun _ hz => by rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hz).2.2]),
          show ∑ D ∈ (T \ S).powerset, (-1 : K) ^ D.card = ∏ _ ∈ T \ S, ((-1 : K) + 1) by
            simpa using (Finset.prod_add (fun _ => (-1 : K)) (fun _ => (1 : K)) (T \ S)).symm,
          neg_add_cancel, Finset.prod_const, zero_pow_eq]
      simp [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset,
        show T ⊆ S ↔ T = S from ⟨fun h => h.antisymm hST, le_of_eq⟩]
    · simp [Finset.filter_eq_empty_iff.mpr fun _ _ (h : S ⊆ _ ∧ _ ⊆ T) => hST (h.1.trans h.2),
        show T ≠ S from fun h => hST (h ▸ Finset.Subset.rfl)]
  calc ∑ z ∈ Finset.univ.filter (S ⊆ ·), mobiusWeight L z
      = ∑ z : Finset V, ∑ T : Finset V,
          if S ⊆ z ∧ z ⊆ T then (-1 : K) ^ (T.card - z.card) * L T else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : S ⊆ z <;> simp [mobiusWeight, h, Finset.sum_filter]
    _ = ∑ T : Finset V, (∑ z ∈ Finset.univ.filter (fun z => S ⊆ z ∧ z ⊆ T),
          (-1 : K) ^ (T.card - z.card)) * L T := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun T _ => by simp [Finset.sum_mul, ite_mul, Finset.sum_filter]
    _ = L S := by simp [hinner]

/-- Idempotence of the rank-`1` projector `eqProjOne` when `(t : K) ≠ 0`. -/
theorem eqProjOne_mul_eqProjOne {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) :
    eqProjOne K t * eqProjOne K t = eqProjOne K t := by
  ext i j
  simp only [Matrix.mul_apply, eqProjOne, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

/-- Orthogonality `eqProjOne * eqProjOrth = 0`. -/
theorem eqProjOne_mul_eqProjOrth {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) :
    eqProjOne K t * eqProjOrth K t = 0 := by
  rw [eqProjOrth, Matrix.mul_sub, Matrix.mul_one, eqProjOne_mul_eqProjOne ht, sub_self]

/-- Orthogonality `eqProjOrth * eqProjOne = 0`. -/
theorem eqProjOrth_mul_eqProjOne {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) :
    eqProjOrth K t * eqProjOne K t = 0 := by
  rw [eqProjOrth, Matrix.sub_mul, Matrix.one_mul, eqProjOne_mul_eqProjOne ht, sub_self]

/-- Idempotence of `eqProjOrth` when `(t : K) ≠ 0`. -/
theorem eqProjOrth_mul_eqProjOrth {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) :
    eqProjOrth K t * eqProjOrth K t = eqProjOrth K t := by
  rw [eqProjOrth, Matrix.sub_mul, Matrix.one_mul, ← eqProjOrth, eqProjOne_mul_eqProjOrth ht,
    sub_zero]

/-- Spectral expansion of `eqBlock K t b` in the orthogonal-idempotent basis
`{eqProjOrth, eqProjOne}`. -/
theorem eqBlock_eq_add_smul {K : Type u} [Field K] {t : ℕ} (ht : (t : K) ≠ 0) (b : Bool) :
    eqBlock K t b = eqProjOrth K t + (if b then (1 : K) else 1 - (t : K)) • eqProjOne K t := by
  ext i j
  cases b
  · simp only [eqBlock, eqProjOrth, eqProjOne, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte, sub_mul,
      one_mul, mul_inv_cancel₀ ht]
    split_ifs <;> ring
  · simp [eqBlock, eqProjOrth, eqProjOne, Matrix.one_apply]

private def kronMat {K : Type u} [CommRing K] {V : Type*} [Fintype V] {t : ℕ}
    (A : V → Matrix (Fin t) (Fin t) K) : Matrix (V → Fin t) (V → Fin t) K :=
  Matrix.of fun x y => ∏ v : V, A v (x v) (y v)

private theorem kronMat_mul {K : Type u} [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (A B : V → Matrix (Fin t) (Fin t) K) :
    kronMat A * kronMat B = kronMat (fun v => A v * B v) := by
  ext x y
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v j => A v (x v) j * B v j (y v))]

/-- Mutual orthogonality and idempotence of the Kronecker projectors `eqKronProj`. -/
theorem eqKronProj_mul {K : Type u} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht : (t : K) ≠ 0) (S S' : Finset V) :
    eqKronProj K t S * eqKronProj K t S' = if S = S' then eqKronProj K t S else 0 := by
  change kronMat (fun v => if v ∈ S then eqProjOne K t else eqProjOrth K t) *
      kronMat (fun v => if v ∈ S' then eqProjOne K t else eqProjOrth K t) = _
  rw [kronMat_mul]
  ext x y
  by_cases hEq : S = S'
  · subst hEq
    simp only [↓reduceIte, kronMat, eqKronProj, Matrix.of_apply]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S <;> simp [hv, eqProjOne_mul_eqProjOne ht, eqProjOrth_mul_eqProjOrth ht]
  · obtain ⟨v₀, hv₀⟩ : ∃ v, (v ∈ S) ≠ (v ∈ S') := by
      by_contra h
      exact hEq (Finset.ext fun v => eq_iff_iff.mp (not_ne_iff.mp (not_exists.mp h v)))
    simp only [hEq, ↓reduceIte, kronMat, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    by_cases h1 : v₀ ∈ S <;> by_cases h2 : v₀ ∈ S' <;>
      simp_all [eqProjOne_mul_eqProjOrth ht, eqProjOrth_mul_eqProjOne ht]

private def eDiff {K : Type u} [Ring K] {q : ℕ} (a : Fin q) : Fin (q + 1) → K :=
  fun i => (if i = a.succ then 1 else 0) - (if i = 0 then 1 else 0)

private theorem eqProjOrth_mulVec_eDiff {K : Type u} [Field K] {q : ℕ} (a : Fin q) :
    eqProjOrth K (q + 1) *ᵥ eDiff a = eDiff a := by
  have h1 : eqProjOne K (q + 1) *ᵥ eDiff a = 0 := by
    ext i
    simp [Matrix.mulVec, dotProduct, eqProjOne, ← Finset.mul_sum, eDiff]
  rw [eqProjOrth, Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_zero]

private theorem eqProjOrth_eq_sum_eDiff {K : Type u} [Field K] {q : ℕ}
    (hq : ((q + 1 : ℕ) : K) ≠ 0) (i j : Fin (q + 1)) :
    eqProjOrth K (q + 1) i j =
      ∑ a : Fin q, eqProjOrth K (q + 1) i a.succ * eDiff a j := by
  refine Fin.cases ?_ (fun b => ?_) j
  · have hrow : ∑ k : Fin (q + 1), eqProjOrth K (q + 1) i k = 0 := by
      have hq' : (q : K) + 1 ≠ 0 := by exact_mod_cast hq
      simp [eqProjOrth, eqProjOne, Matrix.one_apply, hq']
    rw [Fin.sum_univ_succ] at hrow
    simp [eDiff, (Fin.succ_ne_zero _).symm, eq_neg_of_add_eq_zero_left hrow]
  · simp [eDiff, Fin.succ_ne_zero, Fin.succ_inj]

private theorem rank_eqKronProj_empty_ge {K : Type u} [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] {t : ℕ} (ht_pos : 1 ≤ t) :
    (t - 1) ^ Fintype.card V ≤ (eqKronProj K t (∅ : Finset V)).rank := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let B : Matrix (V → Fin (q + 1)) (V → Fin q) K := Matrix.of fun y a => ∏ v : V, eDiff (a v) (y v)
  have hsub : (eqKronProj K (q + 1) (∅ : Finset V) * B).submatrix
      (fun (a : V → Fin q) v => (a v).succ) id = 1 := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, eqKronProj, B, Matrix.of_apply,
      Finset.notMem_empty, ↓reduceIte, ← Finset.prod_mul_distrib, Matrix.one_apply]
    rw [← Fintype.prod_sum (fun v k => eqProjOrth K (q + 1) (a v).succ k * eDiff (b v) k),
      Finset.prod_congr rfl fun v _ => show
        (∑ j, eqProjOrth K (q + 1) (a v).succ j * eDiff (b v) j) = eDiff (b v) (a v).succ from
        congrFun (eqProjOrth_mulVec_eDiff (K := K) (b v)) (a v).succ]
    simp only [eDiff, Fin.succ_ne_zero, ↓reduceIte, sub_zero, Fin.succ_inj]
    by_cases h : a = b
    · simp [h]
    · obtain ⟨v, hv⟩ := Function.ne_iff.mp h
      simp only [h, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  have h1 : (q + 1 - 1) ^ Fintype.card V = (1 : Matrix (V → Fin q) (V → Fin q) K).rank := by
    simp [Matrix.rank_one]
  exact h1.trans_le <| hsub ▸ (Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_mul_le_left _ _)

private theorem rank_eqKronProj_le {K : Type u} [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] {t : ℕ} (ht_pos : 1 ≤ t) (ht_ne : (t : K) ≠ 0) (S : Finset V) :
    (eqKronProj K t S).rank ≤ (t - 1) ^ (Fintype.card V - S.card) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  let I := ↥Sᶜ → Fin q
  let L : Matrix (V → Fin (q + 1)) I K := Matrix.of fun x α =>
    ((q + 1 : ℕ) : K)⁻¹ ^ S.card * ∏ v : ↥Sᶜ, eqProjOrth K (q + 1) (x v.val) (α v).succ
  let R : Matrix I (V → Fin (q + 1)) K := Matrix.of fun α y =>
    ∏ v : ↥Sᶜ, eDiff (α v) (y v.val)
  have hfac : eqKronProj K (q + 1) S = L * R := by
    ext x y
    simp only [Matrix.mul_apply, L, R, Matrix.of_apply, eqKronProj, mul_assoc, ← Finset.mul_sum,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun (v : ↥Sᶜ) (a : Fin q) =>
      eqProjOrth K (q + 1) (x v.val) a.succ * eDiff a (y v.val)]
    simp_rw [← eqProjOrth_eq_sum_eDiff ht_ne]
    rw [Finset.prod_coe_sort Sᶜ (fun v => eqProjOrth K (q + 1) (x v) (y v)),
      ← Finset.prod_mul_prod_compl S (fun v =>
        (if v ∈ S then eqProjOne K (q + 1) else eqProjOrth K (q + 1)) (x v) (y v))]
    congr 1
    · rw [Finset.prod_congr rfl (g := fun _ => ((q + 1 : ℕ) : K)⁻¹)
        fun v hv => by simp [hv, eqProjOne], Finset.prod_const]
    · exact Finset.prod_congr rfl fun v hv => by simp [Finset.mem_compl.mp hv]
  rw [hfac]
  exact (L.rank_mul_le_left R).trans <| L.rank_le_card_width.trans_eq (by simp [I])

private def eqCoeff (K : Type u) [CommRing K] {V : Type*} [Fintype V] [DecidableEq V]
    (t : ℕ) (w : Finset V → K) (S : Finset V) : K :=
  ∑ z : Finset V, w z * ∏ v ∈ S, (if v ∈ z then (1 : K) else 1 - (t : K))

private theorem eqLiftMatrix_eq_sum_eqKronProj {K : Type u} [Field K] {V : Type*}
    [Fintype V] [DecidableEq V] {t : ℕ} (ht_ne : (t : K) ≠ 0) (w : Finset V → K) :
    eqLiftMatrix (t := t) w = ∑ S : Finset V, eqCoeff K t w S • eqKronProj K t S := by
  ext x y
  have hblock (z : Finset V) :
      (∏ v : V, eqBlock K t (decide (v ∈ z)) (x v) (y v)) =
        if z = eqSet x y then (-1 : K) ^ (Finset.univ \ eqSet x y).card else 0 := by
    by_cases hz : z = eqSet x y
    · subst hz
      rw [Finset.prod_congr rfl fun v _ => show eqBlock K t (decide (v ∈ eqSet x y)) (x v) (y v) =
          if v ∈ eqSet x y then (1 : K) else -1 by
          by_cases h : x v = y v <;> simp [eqBlock, eqSet, h]]
      simp [Finset.prod_ite, Finset.filter_notMem_eq_sdiff]
    · obtain ⟨v₀, hv₀⟩ : ∃ v, (v ∈ z) ≠ (x v = y v) := by
        by_contra h
        exact hz (Finset.ext fun v => by
          simpa [eqSet] using eq_iff_iff.mp (not_ne_iff.mp (not_exists.mp h v)))
      simp only [hz, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      by_cases h1 : v₀ ∈ z <;> by_cases h2 : x v₀ = y v₀ <;> simp_all [eqBlock]
  have hexpand (z : Finset V) :
      (∏ v : V, eqBlock K t (decide (v ∈ z)) (x v) (y v)) =
        ∑ S : Finset V,
          (∏ v ∈ S, (if v ∈ z then (1 : K) else 1 - (t : K))) * eqKronProj K t S x y := by
    rw [Finset.prod_congr rfl fun v _ => show eqBlock K t (decide (v ∈ z)) (x v) (y v) =
          (if v ∈ z then (1 : K) else 1 - (t : K)) * eqProjOne K t (x v) (y v) +
            eqProjOrth K t (x v) (y v) by
          rw [eqBlock_eq_add_smul ht_ne]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, decide_eq_true_eq]
          ring,
        Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc, ← Finset.compl_eq_univ_sdiff]
    congr 1
    rw [eqKronProj, Matrix.of_apply, ← Finset.prod_mul_prod_compl S]
    congr 1 <;> exact Finset.prod_congr rfl fun v hv => by simp_all
  rw [show eqLiftMatrix (t := t) w x y =
      ∑ z : Finset V, w z * ∏ v : V, eqBlock K t (decide (v ∈ z)) (x v) (y v) by
    simp [eqLiftMatrix, hblock]]
  sum_ring [hexpand, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, eqCoeff]

private theorem eqCoeff_eq_sum_superset {K : Type u} [CommRing K] {V : Type*}
    [Fintype V] [DecidableEq V] (t : ℕ) (w : Finset V → K) (S : Finset V) :
    eqCoeff K t w S =
      ∑ T ∈ S.powerset,
        (t : K) ^ T.card * (1 - (t : K)) ^ (S.card - T.card) *
          ∑ z ∈ Finset.univ.filter (T ⊆ ·), w z := by
  have hprod (z : Finset V) :
      (∏ v ∈ S, (if v ∈ z then (1 : K) else 1 - (t : K))) =
        ∑ T ∈ S.powerset,
          (t : K) ^ T.card * (1 - (t : K)) ^ (S.card - T.card) *
            (if T ⊆ z then (1 : K) else 0) := by
    rw [Finset.prod_congr rfl fun v _ => show (if v ∈ z then (1 : K) else 1 - (t : K)) =
          (if v ∈ z then (t : K) else 0) + (1 - (t : K)) by split_ifs <;> ring, Finset.prod_add]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
    by_cases hTz : T ⊆ z
    · rw [Finset.prod_congr rfl (g := fun _ => (t : K)) fun v hv => by simp [hTz hv],
        Finset.prod_const]
      simp [hTz]
    · obtain ⟨v₀, hv₀T, hv₀z⟩ := Finset.not_subset.mp hTz
      rw [Finset.prod_eq_zero hv₀T (by simp [hv₀z])]
      simp [hTz]
  have hif (T z : Finset V) := (mul_boole (T ⊆ z) (w z)).symm
  sum_ring [eqCoeff, hprod, Finset.sum_filter, hif]

/-- **General equality-lifting rank lower bound**: if `(t : K) ≠ 0` and the total weight
`∑ z, w z` is nonzero in `K`, then `(eqLiftMatrix w).rank ≥ (t - 1) ^ Fintype.card V`. -/
theorem rank_eqLiftMatrix_ge {K : Type u} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} (ht_ne : (t : K) ≠ 0) {w : Finset V → K}
    (hw : ∑ z : Finset V, w z ≠ 0) :
    (t - 1) ^ Fintype.card V ≤ (eqLiftMatrix (t := t) w).rank := by
  have ht_pos : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun h => ht_ne (by simp [h])
  have hmul : eqLiftMatrix (t := t) w * eqKronProj K t (∅ : Finset V) =
      (∑ z : Finset V, w z) • eqKronProj K t (∅ : Finset V) := by
    simp [eqLiftMatrix_eq_sum_eqKronProj ht_ne w, Finset.sum_mul, eqKronProj_mul ht_ne, eqCoeff]
  calc (t - 1) ^ Fintype.card V
      ≤ (eqKronProj K t (∅ : Finset V)).rank := rank_eqKronProj_empty_ge ht_pos
    _ = ((∑ z : Finset V, w z) • eqKronProj K t (∅ : Finset V)).rank :=
        (Matrix.rank_smul_of_mem_nonZeroDivisors _ (IsUnit.mk0 _ hw).mem_nonZeroDivisors).symm
    _ = (eqLiftMatrix (t := t) w * eqKronProj K t (∅ : Finset V)).rank := by rw [hmul]
    _ ≤ (eqLiftMatrix (t := t) w).rank := Matrix.rank_mul_le_left _ _

/-- **General equality-lifting rank upper bound**: if `(t : K) ≠ 0` and every superset
weight sum `∑_{z ⊇ T} w z` with `|T| ≤ r` vanishes in `K`, then
`(eqLiftMatrix w).rank ≤ ∑ k ∈ Icc (r + 1) |V|, |V|.choose k * (t - 1) ^ (|V| - k)`. -/
theorem rank_eqLiftMatrix_le {K : Type u} [Field K] {V : Type*} [Fintype V] [DecidableEq V]
    {t r : ℕ} (ht_ne : (t : K) ≠ 0) {w : Finset V → K}
    (hr : ∀ T : Finset V, T.card ≤ r → ∑ z ∈ Finset.univ.filter (T ⊆ ·), w z = 0) :
    (eqLiftMatrix (t := t) w).rank ≤
      ∑ k ∈ Finset.Icc (r + 1) (Fintype.card V),
        (Fintype.card V).choose k * (t - 1) ^ (Fintype.card V - k) := by
  have ht_pos : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun h => ht_ne (by simp [h])
  rw [eqLiftMatrix_eq_sum_eqKronProj ht_ne w,
    (Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun S : Finset V => r < S.card)))
      fun S _ hnot => by
        rw [eqCoeff_eq_sum_superset, Finset.sum_eq_zero fun T hT => by
          rw [hr T ((Finset.card_le_card (Finset.mem_powerset.mp hT)).trans (by simpa using hnot)),
            mul_zero], zero_smul]).symm]
  refine (Matrix.rank_finset_sum_le _ _).trans <| (Finset.sum_le_sum fun S _ =>
    (Matrix.rank_smul_le _ _).trans (rank_eqKronProj_le ht_pos ht_ne S)).trans_eq ?_
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun S : Finset V => r < S.card))
    (t := Finset.Icc (r + 1) (Fintype.card V)) (g := Finset.card) fun S hS =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hS).2, Finset.card_le_univ S⟩]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [show (Finset.univ.filter (fun S : Finset V => r < S.card)).filter (·.card = k) =
        Finset.powersetCard k Finset.univ from Finset.ext fun S => by
          have := (Finset.mem_Icc.mp hk).1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩,
      Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

private theorem geometric_tail_bound {m q a : ℕ} (hq : 4 * m ≤ q) (ha : a ≤ m) :
    3 * 4 ^ a * (∑ k ∈ Finset.Icc a m, m.choose k * q ^ (m - k)) ≤ 4 * q ^ m := by
  have hgeom : 3 * ∑ k ∈ Finset.Icc a m, 4 ^ (m - k) + 1 = 4 * 4 ^ (m - a) := by
    induction m, ha using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero,
        show ∑ k ∈ Finset.Icc a m, 4 ^ (m + 1 - k) = 4 * ∑ k ∈ Finset.Icc a m, 4 ^ (m - k) by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k hk => by
            rw [Nat.sub_add_comm (Finset.mem_Icc.mp hk).2, pow_succ'],
        Nat.succ_sub hm, pow_succ']
      omega
  have hsum : 4 ^ m * ∑ k ∈ Finset.Icc a m, m.choose k * q ^ (m - k) ≤
      (∑ k ∈ Finset.Icc a m, 4 ^ (m - k)) * q ^ m := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    calc 4 ^ m * (m.choose k * q ^ (m - k))
        ≤ 4 ^ m * (m ^ k * q ^ (m - k)) := by
          gcongr
          exact ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans_eq
            (Nat.descFactorial_eq_factorial_mul_choose m k).symm).trans
            (Nat.descFactorial_le_pow m k)
      _ = 4 ^ (m - k) * ((4 * m) ^ k * q ^ (m - k)) := by
          rw [show 4 ^ m = 4 ^ (m - k) * 4 ^ k by rw [← pow_add, Nat.sub_add_cancel hkm], mul_pow]
          ring
      _ ≤ 4 ^ (m - k) * (q ^ k * q ^ (m - k)) := by gcongr
      _ = 4 ^ (m - k) * q ^ m := by rw [← pow_add, Nat.add_sub_cancel' hkm]
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 ^ (m - a))
  calc 4 ^ (m - a) * (3 * 4 ^ a * ∑ k ∈ Finset.Icc a m, m.choose k * q ^ (m - k))
      = 3 * (4 ^ m * ∑ k ∈ Finset.Icc a m, m.choose k * q ^ (m - k)) := by
        rw [show 4 ^ m = 4 ^ (m - a) * 4 ^ a by rw [← pow_add, Nat.sub_add_cancel ha]]
        ring
    _ ≤ 3 * ((∑ k ∈ Finset.Icc a m, 4 ^ (m - k)) * q ^ m) := by gcongr
    _ ≤ (4 * 4 ^ (m - a)) * q ^ m := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = 4 ^ (m - a) * (4 * q ^ m) := by ring

private theorem rank_rowMask_le {K : Type u} [Field K] {U V : Type*} [Finite U] [Finite V]
    (p : U → Prop) [DecidablePred p] (A A' : Matrix U V K)
    (h : ∀ x y, A' x y = if p x then A x y else 0) :
    A'.rank ≤ A.rank := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have hfac : A' = Matrix.diagonal (fun x => if p x then (1 : K) else 0) * A := by
    ext x y
    rw [h x y, Matrix.diagonal_mul]
    split_ifs <;> simp
  rw [hfac]
  exact Matrix.rank_mul_le_right _ A

private theorem exists_gadget_size_ne_zero (K : Type u) [Field K] (m : ℕ) :
    ∃ t : ℕ, (t = 4 * m + 1 ∨ t = 4 * m + 2) ∧ (t : K) ≠ 0 := by
  by_cases h1 : ((4 * m + 1 : ℕ) : K) = 0
  · refine ⟨4 * m + 2, Or.inr rfl, ?_⟩
    rw [show 4 * m + 2 = (4 * m + 1) + 1 from rfl, Nat.cast_add, h1, zero_add, Nat.cast_one]
    exact one_ne_zero
  · exact ⟨4 * m + 1, Or.inl rfl, h1⟩

end EqLift

/-! ### Section 2: Reversible-pebbling Nullstellensatz dual on the pyramid `Π_h` -/

section PyramidDual

open Cslib.Pebbling

private def leftParent {h : ℕ} (w : PyramidVertex h) (hw : 1 ≤ w.level) : PyramidVertex h :=
  ⟨w.level - 1, w.pos, by have := w.le; omega⟩

private def rightParent {h : ℕ} (w : PyramidVertex h) (hw : 1 ≤ w.level) : PyramidVertex h :=
  ⟨w.level - 1, w.pos + 1, by have := w.le; omega⟩

private theorem pyramid_adj_iff_parents {h : ℕ} {w p : PyramidVertex h} (hw : 1 ≤ w.level) :
    (pyramid h).Adj p w ↔ p = leftParent w hw ∨ p = rightParent w hw := by
  simp only [pyramid_adj, PyramidVertex.ext_iff, leftParent, rightParent]
  omega

private def RevReachable (h : ℕ) (S : Finset (PyramidVertex h)) : Prop :=
  ∃ ms : List (Move (PyramidVertex h)), (reversiblePebbleGame (pyramid h) (h + 1)).MTr ∅ ms S

private theorem revReachable_empty (h : ℕ) : RevReachable h ∅ :=
  ⟨[], .refl⟩

private theorem not_revReachable_of_top_mem {h : ℕ} (hh : 1 ≤ h) {S : Finset (PyramidVertex h)}
    (htop : PyramidVertex.top h ∈ S) : ¬ RevReachable h S := by
  rintro ⟨ms, hms⟩
  have hrev : ReversiblePebblable (pyramid h) (h + 1) (PyramidVertex.top h) :=
    ⟨ms, S, hms, htop⟩
  have hle : (PyramidVertex.top h).level + 2 ≤ h + 1 :=
    PyramidVertex.le_of_blackPebblable (by simp only [PyramidVertex.top_level]; omega)
      hrev.blackPebblable
  simp only [PyramidVertex.top_level] at hle
  omega

private theorem revReachable_iff_of_revStep {h : ℕ} {C D : Finset (PyramidVertex h)}
    {m : Move (PyramidVertex h)} (hstep : RevStep (pyramid h) C m D)
    (hC : C.card ≤ h + 1) (hD : D.card ≤ h + 1) :
    RevReachable h C ↔ RevReachable h D :=
  ⟨fun ⟨ms, hms⟩ => ⟨ms ++ [m], LTS.MTr.stepR _ hms ⟨hstep, hD⟩⟩,
   fun ⟨ms, hms⟩ => ⟨ms ++ [m.swap], LTS.MTr.stepR _ hms
     ⟨hstep.swap fun v hv => by
        simp only [pyramid_adj] at hv
        omega, hC⟩⟩⟩

private theorem revReachable_source_iff {h : ℕ} {s : PyramidVertex h} (hs : s.level = 0)
    {T : Finset (PyramidVertex h)} (hcard : (insert s T).card ≤ h + 1) :
    RevReachable h T ↔ RevReachable h (insert s T) := by
  by_cases hmem : s ∈ T
  · rw [Finset.insert_eq_of_mem hmem]
  · exact revReachable_iff_of_revStep
      (.place hmem fun u hu => by
        simp only [pyramid_adj, hs] at hu
        omega)
      ((Finset.card_le_card (Finset.subset_insert s T)).trans hcard) hcard

private theorem revReachable_internal_iff {h : ℕ} {w : PyramidVertex h} (hw : 1 ≤ w.level)
    {T : Finset (PyramidVertex h)}
    (hcard : (insert w (insert (leftParent w hw) (insert (rightParent w hw) T))).card ≤ h + 1) :
    RevReachable h (insert (leftParent w hw) (insert (rightParent w hw) T)) ↔
      RevReachable h (insert w (insert (leftParent w hw) (insert (rightParent w hw) T))) := by
  set C := insert (leftParent w hw) (insert (rightParent w hw) T)
  by_cases hmem : w ∈ C
  · rw [Finset.insert_eq_of_mem hmem]
  · refine revReachable_iff_of_revStep (.place hmem fun p hp => ?_)
      ((Finset.card_le_card (Finset.subset_insert w C)).trans hcard) hcard
    rcases (pyramid_adj_iff_parents hw).mp hp with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

private theorem sum_mobiusWeight_not_mem {K : Type u} [CommRing K] {V : Type*}
    [Fintype V] [DecidableEq V] (L : Finset V → K) (a : V) (U : Finset V) :
    (∑ z ∈ Finset.univ.filter (U ⊆ ·), if a ∉ z then mobiusWeight L z else 0) =
      L U - L (insert a U) := by
  rw [← sum_mobiusWeight_superset L U, ← sum_mobiusWeight_superset L (insert a U)]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hUz : U ⊆ z <;> by_cases haz : a ∈ z <;> simp [hUz, haz, Finset.insert_subset_iff]

end PyramidDual

/-! ### Section 3: `GEN_n` embedding and all-field exponential lower bounds -/

section GenLowerBound

open Cslib.Pebbling

/-- A vertex subset `C ⊆ Fin n` is closed under a triple set `S ⊆ Fin n × Fin n × Fin n` if
whenever `(u, v, w) ∈ S` with `u ∈ C` and `v ∈ C`, also `w ∈ C`. -/
@[expose] def IsGenClosed {n : ℕ} (S : Finset (Fin n × Fin n × Fin n))
    (C : Finset (Fin n)) : Prop :=
  ∀ u v w : Fin n, (u, v, w) ∈ S → u ∈ C → v ∈ C → w ∈ C

/-- The monotone generation problem `GEN_n` on `n` vertices: `0 < n` and every `S`-closed subset of
`Fin n` containing `0` also contains `n - 1`. -/
@[expose] def GenReachable (n : ℕ) (S : Finset (Fin n × Fin n × Fin n)) : Prop :=
  ∃ h0 : 0 < n, ∀ C : Finset (Fin n), ⟨0, h0⟩ ∈ C → IsGenClosed S C → ⟨n - 1, by omega⟩ ∈ C

/-- `GenReachable n` is monotone under inclusion of triple sets. -/
theorem genReachable_mono (n : ℕ) : Monotone (GenReachable n) := by
  intro S T hST ⟨h0, hS⟩
  exact ⟨h0, fun C h0C hTC => hS C h0C fun u v w hm => hTC u v w (hST hm)⟩

/-- For `2 ≤ n`, the empty triple set is not `GenReachable n`. -/
theorem not_genReachable_empty {n : ℕ} (hn : 2 ≤ n) : ¬ GenReachable n ∅ := by
  rintro ⟨h0, hreach⟩
  have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ ({⟨0, h0⟩} : Finset (Fin n)) :=
    hreach {⟨0, h0⟩} (Finset.mem_singleton_self _)
      (fun _ _ _ hm => absurd hm (Finset.notMem_empty _))
  simp only [Finset.mem_singleton, Fin.ext_iff] at hmem
  omega

/-- Vertex encoding of `(PyramidVertex h) × Fin t` into `{1, ..., n - 2} ⊆ Fin n`, reserving `0`
for the `GEN_n` source and `n - 1` for the target. -/
private noncomputable def genPyramidVid {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n)
    (w : PyramidVertex h) (a : Fin t) : Fin n :=
  ⟨1 + (Fintype.equivFin (PyramidVertex h) w).val * t + a.val, by
    have hi : (Fintype.equivFin (PyramidVertex h) w).val + 1 ≤ Fintype.card (PyramidVertex h) :=
      (Fintype.equivFin (PyramidVertex h) w).isLt
    have ha : a.val < t := a.isLt
    have hprod : (Fintype.equivFin (PyramidVertex h) w).val * t + t ≤
        Fintype.card (PyramidVertex h) * t := by
      simpa only [Nat.add_mul, one_mul] using Nat.mul_le_mul_right t hi
    omega⟩

private theorem genPyramidVid_ne_src {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (w : PyramidVertex h) (a : Fin t) :
    genPyramidVid hn_mt w a ≠ ⟨0, by omega⟩ := fun heq => by
  have := congrArg Fin.val heq
  dsimp only [genPyramidVid] at this
  omega

private theorem genPyramidVid_ne_tgt {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (w : PyramidVertex h) (a : Fin t) :
    genPyramidVid hn_mt w a ≠ ⟨n - 1, by omega⟩ := fun heq => by
  have := congrArg Fin.val heq
  dsimp only [genPyramidVid] at this
  have hprod := Nat.mul_le_mul_right t (Fintype.equivFin (PyramidVertex h) w).isLt
  rw [Nat.succ_mul] at hprod
  have := a.isLt
  omega

private theorem genPyramidVid_eq_iff {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n)
    {w₁ w₂ : PyramidVertex h} {a₁ a₂ : Fin t} :
    genPyramidVid hn_mt w₁ a₁ = genPyramidVid hn_mt w₂ a₂ ↔ w₁ = w₂ ∧ a₁ = a₂ := by
  refine ⟨fun heq => ?_, fun ⟨hw, ha⟩ => hw ▸ ha ▸ rfl⟩
  have hv : a₁.val + (Fintype.equivFin (PyramidVertex h) w₁).val * t =
      a₂.val + (Fintype.equivFin (PyramidVertex h) w₂).val * t := by
    have := congrArg Fin.val heq
    dsimp only [genPyramidVid] at this
    omega
  have hi : (Fintype.equivFin (PyramidVertex h) w₁).val =
      (Fintype.equivFin (PyramidVertex h) w₂).val := by
    have hdiv := congrArg (· / t) hv
    simpa [Nat.add_mul_div_right _ _ (lt_of_le_of_lt (Nat.zero_le _) a₁.isLt),
      Nat.div_eq_of_lt a₁.isLt, Nat.div_eq_of_lt a₂.isLt] using hdiv
  exact ⟨(Fintype.equivFin (PyramidVertex h)).injective (Fin.ext hi), Fin.ext (by nlinarith)⟩

open scoped Classical in
/-- Positive `GEN_n` instance `alice x` in the Pitassi–Robere reduction from equality-lifted
pebbling on the height-`h` pyramid. -/
private noncomputable def genPyramidAlice {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (x : PyramidVertex h → Fin t) :
    Finset (Fin n × Fin n × Fin n) :=
  let srcV : Fin n := ⟨0, by omega⟩
  let tgtV : Fin n := ⟨n - 1, by omega⟩
  let vid := genPyramidVid hn_mt
  Finset.univ.filter fun e =>
    (∃ s : PyramidVertex h, s.level = 0 ∧ e = (srcV, srcV, vid s (x s))) ∨
    (∃ (w : PyramidVertex h) (hw : 1 ≤ w.level),
      e = (vid (leftParent w hw) (x (leftParent w hw)),
           vid (rightParent w hw) (x (rightParent w hw)),
           vid w (x w))) ∨
    e = (vid (PyramidVertex.top h) (x (PyramidVertex.top h)),
         vid (PyramidVertex.top h) (x (PyramidVertex.top h)),
         tgtV)

open scoped Classical in
/-- Negative `GEN_n` instance `bob y` in the Pitassi–Robere reduction from equality-lifted
pebbling on the height-`h` pyramid. -/
private noncomputable def genPyramidBob {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (y : PyramidVertex h → Fin t) :
    Finset (Fin n × Fin n × Fin n) :=
  let srcV : Fin n := ⟨0, by omega⟩
  let tgtV : Fin n := ⟨n - 1, by omega⟩
  let vid := genPyramidVid hn_mt
  Finset.univ.filter fun e =>
    (∃ s : PyramidVertex h, s.level = 0 ∧ e = (srcV, srcV, vid s (y s))) ∨
    (∃ (w : PyramidVertex h) (hw : 1 ≤ w.level) (a b c : Fin t),
      ¬ (a = y (leftParent w hw) ∧ b = y (rightParent w hw) ∧ c ≠ y w) ∧
      e = (vid (leftParent w hw) a, vid (rightParent w hw) b, vid w c)) ∨
    (∃ c : Fin t, c ≠ y (PyramidVertex.top h) ∧
      e = (vid (PyramidVertex.top h) c, vid (PyramidVertex.top h) c, tgtV))

private theorem genReachable_genPyramidAlice {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (x : PyramidVertex h → Fin t) :
    GenReachable n (genPyramidAlice hn_mt x) := by
  classical
  refine ⟨by omega, fun C h0C hclosed => ?_⟩
  have hlevel : ∀ k (w : PyramidVertex h), w.level = k → genPyramidVid hn_mt w (x w) ∈ C := by
    intro k
    induction k with
    | zero =>
      exact fun w hw =>
        hclosed _ _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨w, hw, rfl⟩⟩) h0C h0C
    | succ k ih =>
      exact fun w hw =>
        hclosed _ _ _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨w, by omega, rfl⟩)⟩)
          (ih _ (show w.level - 1 = k by omega)) (ih _ (show w.level - 1 = k by omega))
  exact hclosed _ _ ⟨n - 1, by omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr rfl)⟩)
    (hlevel h _ rfl) (hlevel h _ rfl)

private theorem not_genReachable_genPyramidBob {h t n : ℕ}
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (y : PyramidVertex h → Fin t) :
    ¬ GenReachable n (genPyramidBob hn_mt y) := by
  classical
  rintro ⟨_, hreach⟩
  let C : Finset (Fin n) :=
    insert ⟨0, by omega⟩ (Finset.univ.image fun w => genPyramidVid hn_mt w (y w))
  have hmem_vid {w : PyramidVertex h} {a : Fin t} (hm : genPyramidVid hn_mt w a ∈ C) : a = y w := by
    rcases Finset.mem_insert.mp hm with hsrc | himg
    · exact absurd hsrc (genPyramidVid_ne_src hn_mt _ _)
    · rcases Finset.mem_image.mp himg with ⟨_, _, hu⟩
      obtain ⟨rfl, hya⟩ := (genPyramidVid_eq_iff hn_mt).mp hu.symm
      exact hya
  have hclosed : IsGenClosed (genPyramidBob hn_mt y) C := by
    rintro p q r hmem hp hq
    rcases (Finset.mem_filter.mp hmem).2 with
      ⟨s, _, heq⟩ | ⟨w, hw, a, b, c, hcond, heq⟩ | ⟨c, hne, heq⟩ <;>
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩ <;>
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    · rw [show c = y w from by_contra fun hne => hcond ⟨hmem_vid hp, hmem_vid hq, hne⟩]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    · exact absurd (hmem_vid hp) hne
  rcases Finset.mem_insert.mp (hreach C (Finset.mem_insert_self _ _) hclosed) with heq | himg
  · exact Nat.sub_ne_zero_of_lt (by omega : 1 < n) (Fin.mk.inj heq)
  · rcases Finset.mem_image.mp himg with ⟨w, _, hw⟩
    exact genPyramidVid_ne_tgt hn_mt w (y w) hw

open scoped Classical in
/-- Common witness-slice rank-ceiling step for a masked triple of
`genPyramidAlice`/`genPyramidBob`. -/
private theorem rank_posWitnessSlice_genPyramid_of_mask {K : Type u} [Field K] {h t n : ℕ}
    (hh : 2 ≤ h) (ht_ne : (t : K) ≠ 0)
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n)
    (e : Fin n × Fin n × Fin n)
    (p : (PyramidVertex h → Fin t) → Prop) (q : Finset (PyramidVertex h) → Prop)
    [DecidablePred q]
    (ha : ∀ x, e ∈ genPyramidAlice hn_mt x ↔ p x)
    (hb : ∀ x y, p x → (e ∉ genPyramidBob hn_mt y ↔ q (eqSet x y)))
    (hvan : ∀ T : Finset (PyramidVertex h), T.card ≤ h - 2 →
      ∑ z ∈ Finset.univ.filter (T ⊆ ·),
        (if q z then
          mobiusWeight (fun S => if RevReachable h S then (1 : K) else 0) z else 0) = 0) :
    (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
      (eqLiftMatrix (t := t)
        (mobiusWeight (fun S => if RevReachable h S then (1 : K) else 0))) e).rank ≤
      ∑ k ∈ Finset.Icc (h - 1) (Fintype.card (PyramidVertex h)),
        (Fintype.card (PyramidVertex h)).choose k *
          (t - 1) ^ (Fintype.card (PyramidVertex h) - k) := by
  refine (rank_rowMask_le p (eqLiftMatrix (t := t) fun z =>
      if q z then mobiusWeight (fun S => if RevReachable h S then (1 : K) else 0) z else 0) _
      fun x y => ?_).trans <| by
    simpa only [show h - 2 + 1 = h - 1 by omega] using rank_eqLiftMatrix_le ht_ne hvan
  simp only [posWitnessSlice, witnessMatrix, Matrix.of_apply, decide_eq_true_eq,
    decide_eq_false_iff_not, ha, eqLiftMatrix]
  by_cases hpx : p x
  · simp only [hpx, true_and, ↓reduceIte, hb x y hpx]
    split_ifs <;> simp
  · simp [hpx]

open scoped Classical in
/-- Source-triple witness-slice rank ceiling for the reversible-pebbling dual on `Π_h`. -/
private theorem rank_posWitnessSlice_genPyramid_source_le {K : Type u} [Field K] {h t n : ℕ}
    (hh : 2 ≤ h) (ht_ne : (t : K) ≠ 0)
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n)
    (s : PyramidVertex h) (hs : s.level = 0) (c : Fin t) :
    let L : Finset (PyramidVertex h) → K := fun S => if RevReachable h S then 1 else 0
    (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
      (eqLiftMatrix (t := t) (mobiusWeight L))
      (⟨0, by omega⟩, ⟨0, by omega⟩, genPyramidVid hn_mt s c)).rank ≤
      ∑ k ∈ Finset.Icc (h - 1) (Fintype.card (PyramidVertex h)),
        (Fintype.card (PyramidVertex h)).choose k *
          (t - 1) ^ (Fintype.card (PyramidVertex h) - k) := by
  refine rank_posWitnessSlice_genPyramid_of_mask hh ht_ne hn_mt _ (· s = c) (s ∉ ·)
    (fun x => by simp [genPyramidAlice, genPyramidVid_eq_iff, genPyramidVid_ne_src, hs, eq_comm])
    (fun x y hxc => by
      simp [genPyramidBob, genPyramidVid_eq_iff, genPyramidVid_ne_src, hs, eqSet, hxc, eq_comm])
    (fun T hT => by
      rw [sum_mobiusWeight_not_mem _ s T]
      have hcard : (insert s T).card ≤ h + 1 := (Finset.card_insert_le s T).trans (by omega)
      simp only [revReachable_source_iff hs hcard, sub_self])

open scoped Classical in
/-- Internal-triple witness-slice rank ceiling for the reversible-pebbling dual on `Π_h`. -/
private theorem rank_posWitnessSlice_genPyramid_internal_le {K : Type u} [Field K] {h t n : ℕ}
    (hh : 2 ≤ h) (ht_ne : (t : K) ≠ 0)
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n)
    (w : PyramidVertex h) (hw : 1 ≤ w.level) (a b c : Fin t) :
    let L : Finset (PyramidVertex h) → K := fun S => if RevReachable h S then 1 else 0
    (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
      (eqLiftMatrix (t := t) (mobiusWeight L))
      (genPyramidVid hn_mt (leftParent w hw) a, genPyramidVid hn_mt (rightParent w hw) b,
        genPyramidVid hn_mt w c)).rank ≤
      ∑ k ∈ Finset.Icc (h - 1) (Fintype.card (PyramidVertex h)),
        (Fintype.card (PyramidVertex h)).choose k *
          (t - 1) ^ (Fintype.card (PyramidVertex h) - k) := by
  let u := leftParent w hw
  let v := rightParent w hw
  refine rank_posWitnessSlice_genPyramid_of_mask hh ht_ne hn_mt _
    (fun x => x u = a ∧ x v = b ∧ x w = c) (fun z => u ∈ z ∧ v ∈ z ∧ w ∉ z)
    (fun x => by
      simp only [genPyramidAlice, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        genPyramidVid_eq_iff, genPyramidVid_ne_src, genPyramidVid_ne_tgt, and_false, false_and,
        exists_false, or_false, false_or]
      exact ⟨fun ⟨_, _, h1, h2, rfl, h3⟩ => ⟨h1.2.symm, h2.2.symm, h3.symm⟩,
        fun ⟨h1, h2, h3⟩ => ⟨w, hw, ⟨rfl, h1.symm⟩, ⟨rfl, h2.symm⟩, rfl, h3.symm⟩⟩)
    (fun x y ⟨rfl, rfl, rfl⟩ => by
      simp only [genPyramidBob, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq,
        genPyramidVid_eq_iff, genPyramidVid_ne_src, genPyramidVid_ne_tgt, and_false, false_and,
        exists_false, or_false, false_or, eqSet]
      exact ⟨fun h => by_contra fun hn =>
          h ⟨w, hw, _, _, _, hn, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
        fun h ⟨_, _, _, _, _, hn, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨rfl, rfl⟩⟩ => hn h⟩)
    (fun T hT => by
      rw [← Finset.sum_filter, Finset.filter_filter,
        Finset.filter_congr (q := fun z => insert u (insert v T) ⊆ z ∧ w ∉ z) fun z _ => by
          simp only [Finset.insert_subset_iff]
          tauto,
        ← Finset.filter_filter, Finset.sum_filter, sum_mobiusWeight_not_mem]
      simp only [u, v, revReachable_internal_iff hw (by finset_card), sub_self])

open scoped Classical in
/-- Sink-triple witness-slice rank ceiling for the reversible-pebbling dual on `Π_h`. -/
private theorem rank_posWitnessSlice_genPyramid_sink_le {K : Type u} [Field K] {h t n : ℕ}
    (hh : 2 ≤ h) (ht_ne : (t : K) ≠ 0)
    (hn_mt : Fintype.card (PyramidVertex h) * t + 2 ≤ n) (c : Fin t) :
    let L : Finset (PyramidVertex h) → K := fun S => if RevReachable h S then 1 else 0
    (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
      (eqLiftMatrix (t := t) (mobiusWeight L))
      (genPyramidVid hn_mt (PyramidVertex.top h) c, genPyramidVid hn_mt (PyramidVertex.top h) c,
        ⟨n - 1, by omega⟩)).rank ≤
      ∑ k ∈ Finset.Icc (h - 1) (Fintype.card (PyramidVertex h)),
        (Fintype.card (PyramidVertex h)).choose k *
          (t - 1) ^ (Fintype.card (PyramidVertex h) - k) := by
  refine rank_posWitnessSlice_genPyramid_of_mask hh ht_ne hn_mt _
    (· (PyramidVertex.top h) = c) (PyramidVertex.top h ∈ ·)
    (fun x => by
      simp [genPyramidAlice, genPyramidVid_eq_iff, genPyramidVid_ne_src, genPyramidVid_ne_tgt,
        eq_comm])
    (fun x y hxc => by
      subst hxc
      simp [genPyramidBob, genPyramidVid_eq_iff, genPyramidVid_ne_src,
        fun w a => (genPyramidVid_ne_tgt hn_mt w a).symm, eqSet])
    (fun T _ => by
      rw [← Finset.sum_filter, Finset.filter_filter,
        Finset.filter_congr (q := (insert (PyramidVertex.top h) T ⊆ ·)) fun z _ => by
          simp only [Finset.insert_subset_iff]
          tauto,
        sum_mobiusWeight_superset]
      simp [not_revReachable_of_top_mem (by omega : 1 ≤ h) (Finset.mem_insert_self _ T)])

/-- **Discrete all-field exponential lower bound for `GEN_n`**: for every height `h ≥ 2`,
`m = (h + 1) * (h + 2) / 2`, `n ≥ m * (4 * m + 2) + 2`, every field `K`, and every monotone span
program `P` over `K` separating `GenReachable n`, `3 * 4 ^ (h - 1) ≤ 4 * P.size`. -/
theorem three_mul_four_pow_le_four_mul_size_of_separates_gen {K : Type u} [Field K] {h n : ℕ}
    (hh : 2 ≤ h)
    (hn : ((h + 1) * (h + 2) / 2) * (4 * ((h + 1) * (h + 2) / 2) + 2) + 2 ≤ n)
    (P : MonotoneSpanProgram K (Fin n × Fin n × Fin n))
    (hacc : ∀ S : Finset (Fin n × Fin n × Fin n), GenReachable n S → P.Accepts S)
    (hrej : ∀ S : Finset (Fin n × Fin n × Fin n), ¬ GenReachable n S → ¬ P.Accepts S) :
    3 * 4 ^ (h - 1) ≤ 4 * P.size := by
  classical
  have hm_card : Fintype.card (PyramidVertex h) = (h + 1) * (h + 2) / 2 := PyramidVertex.card h
  set m := Fintype.card (PyramidVertex h)
  have : 2 * h ≤ (h + 1) * (h + 2) := by nlinarith
  have hhm : h - 1 ≤ m := by omega
  obtain ⟨t, ht_cases, ht_ne⟩ := exists_gadget_size_ne_zero K m
  have ⟨h4m_le, ht_le⟩ : 4 * m ≤ t - 1 ∧ t ≤ 4 * m + 2 := by
    rcases ht_cases with rfl | rfl <;> omega
  have hn_mt : m * t + 2 ≤ n :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left m ht_le) 2).trans (hm_card ▸ hn)
  let L : Finset (PyramidVertex h) → K := fun S => if RevReachable h S then 1 else 0
  let ψ : Finset (PyramidVertex h) → K := mobiusWeight L
  have hsum_ψ : ∑ z : Finset (PyramidVertex h), ψ z ≠ 0 := by
    have h0 := sum_mobiusWeight_superset L ∅
    simp_all [ψ, L, revReachable_empty h]
  set B : ℕ := ∑ k ∈ Finset.Icc (h - 1) m, m.choose k * (t - 1) ^ (m - k)
  have hslice_le (e : Fin n × Fin n × Fin n) :
      (posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
        (eqLiftMatrix (t := t) ψ) e).rank ≤ B := by
    by_cases hex : ∃ x, e ∈ genPyramidAlice hn_mt x
    · obtain ⟨x₀, hx₀⟩ := hex
      rcases (Finset.mem_filter.mp hx₀).2 with ⟨s, hs, rfl⟩ | ⟨w, hw, rfl⟩ | rfl
      · exact rank_posWitnessSlice_genPyramid_source_le hh ht_ne hn_mt s hs (x₀ s)
      · exact rank_posWitnessSlice_genPyramid_internal_le hh ht_ne hn_mt w hw _ _ _
      · exact rank_posWitnessSlice_genPyramid_sink_le hh ht_ne hn_mt _
    · rw [show posWitnessSlice (genPyramidAlice hn_mt) (genPyramidBob hn_mt)
            (eqLiftMatrix (t := t) ψ) e = 0 from Matrix.ext fun x y => by
        simp [posWitnessSlice, witnessMatrix,
          show e ∉ genPyramidAlice hn_mt x from fun h => hex ⟨x, h⟩]]
      simp
  have hmain : (t - 1) ^ m ≤ P.size * B := by
    rw [size, Finset.sum_mul]
    exact (rank_eqLiftMatrix_ge ht_ne hsum_ψ).trans <|
      (P.rank_le_sum_rowDim_mul_rank_posWitnessSlice _ _
        (fun x => hacc _ (genReachable_genPyramidAlice hn_mt x))
        (fun y => hrej _ (not_genReachable_genPyramidBob hn_mt y)) _).trans <|
      Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ (hslice_le e)
  have htail : 3 * 4 ^ (h - 1) * B ≤ 4 * (t - 1) ^ m := geometric_tail_bound h4m_le hhm
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := m) (by omega : 0 < t - 1))
  calc 3 * 4 ^ (h - 1) * (t - 1) ^ m
      ≤ P.size * (3 * 4 ^ (h - 1) * B) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left (3 * 4 ^ (h - 1)) hmain
    _ ≤ 4 * P.size * (t - 1) ^ m := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left P.size htail

/-- Power-of-two corollary of `three_mul_four_pow_le_four_mul_size_of_separates_gen`:
`2 ^ (2 * h - 3) ≤ P.size` over every field `K`. -/
theorem two_pow_two_mul_sub_three_le_size_gen {K : Type u} [Field K] {h n : ℕ}
    (hh : 2 ≤ h)
    (hn : ((h + 1) * (h + 2) / 2) * (4 * ((h + 1) * (h + 2) / 2) + 2) + 2 ≤ n)
    (P : MonotoneSpanProgram K (Fin n × Fin n × Fin n))
    (hacc : ∀ S : Finset (Fin n × Fin n × Fin n), GenReachable n S → P.Accepts S)
    (hrej : ∀ S : Finset (Fin n × Fin n × Fin n), ¬ GenReachable n S → ¬ P.Accepts S) :
    2 ^ (2 * h - 3) ≤ P.size := by
  have hbound := three_mul_four_pow_le_four_mul_size_of_separates_gen hh hn P hacc hrej
  have h4eq : 4 ^ (h - 1) = 2 * 2 ^ (2 * h - 3) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    congr 1
    omega
  omega

private theorem pyramid_gadget_size_le_pow_four (h : ℕ) :
    ((h + 1) * (h + 2) / 2) * (4 * ((h + 1) * (h + 2) / 2) + 2) + 2 ≤ (h + 2) ^ 4 := by
  set m := (h + 1) * (h + 2) / 2
  have h2m : 2 * m = (h + 1) * (h + 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (h + 1)).two_dvd
  rw [show m * (4 * m + 2) + 2 = (2 * m) ^ 2 + 2 * m + 2 by ring, h2m]
  nlinarith [sq_nonneg (h + 1), sq_nonneg (h + 2)]

/-- **Explicit all-field exponential monotone span program lower bound for `GEN_n`**:
for every `n ≥ 6561` (`= 9 ^ 4`), every field `K`, and every monotone span program `P` over `K`
computing `GenReachable n`, `(2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ)`. -/
theorem two_pow_half_rpow_quarter_le_size_gen {K : Type u} [Field K] {n : ℕ} (hn : 6561 ≤ n)
    (P : MonotoneSpanProgram K (Fin n × Fin n × Fin n))
    (hP : ∀ S : Finset (Fin n × Fin n × Fin n), P.Accepts S ↔ GenReachable n S) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ) := by
  set y : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hy0 : 0 ≤ y := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hy4 : y ^ (4 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have h9 : 9 ≤ Nat.floor y := Nat.le_floor <| by
    exact_mod_cast (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 9) hy0 (by norm_num)).mp
      (hy4.symm ▸ (by exact_mod_cast hn : (9 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ)))
  set h : ℕ := Nat.floor y - 2
  have hh2 : h + 2 = Nat.floor y := by omega
  have hpow_le_n : (h + 2) ^ 4 ≤ n := by
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (hh2.symm ▸ Nat.floor_le hy0) 4).trans_eq hy4
  have hnat : 2 ^ (2 * h - 3) ≤ P.size :=
    two_pow_two_mul_sub_three_le_size_gen (by omega)
      ((pyramid_gadget_size_le_pow_four h).trans hpow_le_n) P
      (fun S => (hP S).mpr) (fun S hS hA => hS ((hP S).mp hA))
  have hexp : (1 / 2 : ℝ) * y ≤ ((2 * h - 3 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one y
    have hfl : (Nat.floor y : ℝ) = (h : ℝ) + 2 := by exact_mod_cast hh2.symm
    have hsub : ((2 * h - 3 : ℕ) : ℝ) = 2 * (h : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    have : (7 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 7 ≤ h by omega)
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans <| by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat

/-- Reindexed form of `two_pow_half_rpow_quarter_le_size_gen` for any party type `Party` equipped
with an equivalence `e : Party ≃ Fin n × Fin n × Fin n`. -/
theorem two_pow_half_rpow_quarter_le_size_gen_equiv {K : Type u} [Field K]
    {Party : Type*} [Fintype Party] {n : ℕ} (hn : 6561 ≤ n)
    (e : Party ≃ Fin n × Fin n × Fin n)
    (P : MonotoneSpanProgram K Party)
    (hP : ∀ s : Finset Party, P.Accepts s ↔ GenReachable n (s.map e.toEmbedding)) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) ≤ (P.size : ℝ) := by
  simpa only [P.size_reindex e] using two_pow_half_rpow_quarter_le_size_gen hn (P.reindex e)
    fun S => by
      rw [P.accepts_reindex e S, hP (S.map e.symm.toEmbedding),
        show (S.map e.symm.toEmbedding).map e.toEmbedding = S from Finset.ext fun _ => by simp]

/-- Existential form of the unconditional all-field exponential monotone span program lower bound
for `GEN_n` (with explicit constants `δ = 1 / 4`, `C = 1 / 2`, `n₀ = 6561`). -/
theorem exists_exp_monotoneSpanProgram_lowerBound_gen :
    ∃ (δ C : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 < C ∧
      ∀ (n : ℕ), n₀ ≤ n →
        ∀ (K : Type u) [Field K] (P : MonotoneSpanProgram K (Fin n × Fin n × Fin n)),
          (∀ S : Finset (Fin n × Fin n × Fin n), P.Accepts S ↔ GenReachable n S) →
          (2 : ℝ) ^ (C * (n : ℝ) ^ δ) ≤ (P.size : ℝ) :=
  ⟨1 / 4, 1 / 2, 6561, by norm_num, by norm_num,
    fun _ hn _ _ P hP => two_pow_half_rpow_quarter_le_size_gen hn P hP⟩

end GenLowerBound

end Cslib.Circuits.MonotoneSpanProgram
