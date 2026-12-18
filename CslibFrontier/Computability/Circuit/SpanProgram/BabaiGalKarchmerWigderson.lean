/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Foundations.Data.BitString.Graph
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation
import CslibFrontier.Computability.Circuit.SpanProgram.Composition
import CslibFrontier.Computability.Circuit.SpanProgram.Dual
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring

/-!
# Critical-Spread Rank, Self-Avoiding Families, MSP Dualization & Reed–Solomon Bounds

All-field monotone span-program theory over arbitrary fields `[Field F]` without intermediate real
or complex embeddings, formalizing self-contained theorems and intermediate steps after Karchmer
and Wigderson [KarchmerWigderson1993], Beimel, Gál, and Paterson (1997), Fehr (1998), Babai, Gál,
and Wigderson (1999), Gál [Gal2001], and [Jukna2012] Chapter 8, pending primary-source verification
and `CslibFrontierResults/` registration rather than claiming finished registered cited endpoints.

## Scope

* Critical-spread disjointness matrix rank bound (`rank_disjointnessMatrix_le_size`, after
  [Gal2001]) and unit-exact self-avoiding family lower bounds over every field including `ZMod 2`
  (`card_le_size_of_isSelfAvoidingFamily`, `card_le_size_of_computes_mintermAccessFn`, after
  Beimel, Gál, and Paterson, 1997).
* Row-dimension-preserving MSP dualization (`exists_dual_monotoneSpanProgram`, after
  [KarchmerWigderson1993] and Fehr, 1998) and the dual hitting-set lower bound
  (`card_le_size_of_computes_hittingAccessFn`).
* Bipartite `(k, k)`-shattering lower bound (`choose_le_size_of_isBipartiteShattering`) and
  explicit Reed–Solomon shattering over `ZMod p` for prime `p > k ^ 3` yielding exact
  `(p ^ (k + 1)).choose k ≤ P.size` (`rsShatteringGraph_and_msp_lowerBound`) and purely discrete
  field-uniform superpolynomial `N ^ d < P.size` for `k ≥ d + 1` (`pow_lt_size_rsNeighborhoodFn`,
  after Babai, Gál, and Wigderson, 1999 and [Gal2001]; choosing `p = Θ(k ^ 3)` corresponds to
  `N ^ (Ω(log N / log log N))` without `Real` logarithms).
* Linear-matroid full-column-span MSPs (`exists_linearMatroid_monotoneSpanProgram`) built by
  composing `MonotoneSpanProgram.and`, `(m - 1) * C(m, 2)` all-field graphic-matroid connectedness
  MSPs on `Cslib.BitString.Graph.Edge m` (`exists_graphConnected_monotoneSpanProgram`), and
  `2 ^ (m - 2)` minimal connected spanning trees (`exists_exp_minimal_connectedEdgeSets`).
* No primary-source theorem, section, or page locators are claimed here, and no endpoint is
  registered in `CslibFrontierResults/`.

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.familySpread`: critical spread
  `S_x(T) = (⋃_{u : x u ∩ T ≠ ∅} x u) \ T` (after Beimel, Gál, and Paterson, 1997).
* `Cslib.Circuits.MonotoneSpanProgram.disjointnessMatrix`: set-disjointness obstruction matrix
  `D_{x, φ}(u, v) = [Disjoint (x u) (φ v)]`.
* `Cslib.Circuits.MonotoneSpanProgram.IsSelfAvoidingFamily`: coalition family with unique cores
  whose subset spreads avoid containing any family member.
* `Cslib.Circuits.MonotoneSpanProgram.mintermAccessFn`,
  `Cslib.Circuits.MonotoneSpanProgram.hittingAccessFn`: primal minterm and dual hitting-set
  monotone Boolean access predicates.
* `Cslib.Circuits.MonotoneSpanProgram.IsBipartiteShattering`,
  `Cslib.Circuits.MonotoneSpanProgram.neighborhoodMinterm`: bipartite `(k, t)`-shattering and
  neighborhood minterms `Δ_G(A)`.
* `Cslib.Circuits.MonotoneSpanProgram.RSParty`,
  `Cslib.Circuits.MonotoneSpanProgram.rsShatteringGraph`,
  `Cslib.Circuits.MonotoneSpanProgram.rsNeighborhoodFn`: explicit Reed–Solomon bipartite shattering
  graph over `ZMod p` and its induced monotone function.
* `Cslib.Circuits.MonotoneSpanProgram.IsConnectedEdgeSet`: global undirected vertex reachability
  from vertex `0` on `Cslib.BitString.Graph.Edge m`.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.rank_disjointnessMatrix_le_size`: critical-spread
  disjointness matrix rank bound over every field `F`.
* `Cslib.Circuits.MonotoneSpanProgram.card_le_size_of_isSelfAvoidingFamily`,
  `Cslib.Circuits.MonotoneSpanProgram.card_le_size_of_computes_mintermAccessFn`: unit-exact
  all-field lower bound `|U| ≤ P.size` for self-avoiding coalition families.
* `Cslib.Circuits.MonotoneSpanProgram.exists_dual_monotoneSpanProgram`: row-dimension-preserving
  dualization of monotone span programs over any field.
* `Cslib.Circuits.MonotoneSpanProgram.card_le_size_of_computes_hittingAccessFn`: all-field dual
  hitting-set lower bound for self-avoiding families.
* `Cslib.Circuits.MonotoneSpanProgram.choose_le_size_of_isBipartiteShattering`: shattering-to-MSP
  `(Fintype.card L).choose k ≤ P.size` lower bound for primal and dual functions.
* `Cslib.Circuits.MonotoneSpanProgram.rsShatteringGraph_and_msp_lowerBound`,
  `Cslib.Circuits.MonotoneSpanProgram.pow_lt_size_rsNeighborhoodFn`: Reed–Solomon `(k, k)`
  shattering for prime `p > k ^ 3` and field-uniform superpolynomial `N ^ d < P.size` bounds.
* `Cslib.Circuits.MonotoneSpanProgram.exists_linearMatroid_monotoneSpanProgram`: exact
  `r * |Party|` monotone span program recognizing full-column-span subsets of an `r × |Party|`
  matrix.
* `Cslib.Circuits.MonotoneSpanProgram.exists_graphConnected_monotoneSpanProgram`,
  `Cslib.Circuits.MonotoneSpanProgram.exists_exp_minimal_connectedEdgeSets`: all-field
  `(m - 1) * m.choose 2` MSP for global connectedness of `K_m` alongside `2 ^ (m - 2)` minimal
  connected spanning trees.

## References

* [M. Karchmer and A. Wigderson, *On Span Programs*][KarchmerWigderson1993]
* A. Beimel, A. Gál, and M. Paterson, *Lower bounds for monotone span programs*, Computational
  Complexity 6(1):29–45, 1997.
* S. Fehr, *Span programs over rings and how to share a secret from a module*, Master's thesis,
  ETH Zurich, 1998.
* L. Babai, A. Gál, and A. Wigderson, *Superpolynomial lower bounds for monotone span programs*,
  Combinatorica 19(3):301–319, 1999.
* [A. Gál, *A Characterization of Span Program Size and Improved Lower Bounds for Monotone Span
  Programs*][Gal2001]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Circuits.MonotoneSpanProgram

open Finset
open scoped BigOperators Matrix

/-- Critical spread `S_x(T) = (⋃_{u : x u ∩ T ≠ ∅} x u) \ T` (after Beimel, Gál, and Paterson,
1997). -/
@[expose] def familySpread {Party U : Type*} [Fintype U] [DecidableEq Party]
    (x : U → Finset Party) (T : Finset Party) : Finset Party :=
  (univ.biUnion fun u : U => if Disjoint (x u) T then ∅ else x u) \ T

/-- Set-disjointness obstruction matrix `D_{x, φ}(u, v) = [Disjoint (x u) (φ v)]` over `F`. -/
@[expose] def disjointnessMatrix (F : Type*) {Party U V : Type*} [Zero F] [One F]
    [DecidableEq Party] (x : U → Finset Party) (φ : V → Finset Party) : Matrix U V F :=
  Matrix.of fun u v => if Disjoint (x u) (φ v) then 1 else 0

private theorem exists_extended_vecMul {F Party : Type*} [Field F] [Fintype Party]
    (P : MonotoneSpanProgram F Party) {s : Finset Party} (hs : P.Accepts s) :
    ∃ w : (i : Party) → Fin (P.rowDim i) → F,
      (∀ i ∉ s, w i = 0) ∧ ∑ i : Party, Matrix.vecMul (w i) (P.matrix i) = P.target := by
  classical
  obtain ⟨w₀, hw₀⟩ := (P.accepts_iff_exists_vecMul s).mp hs
  let w (i : Party) : Fin (P.rowDim i) → F := if hi : i ∈ s then w₀ ⟨i, hi⟩ else 0
  refine ⟨w, fun i hi => by simp only [w, hi, ↓reduceDIte], ?_⟩
  rw [← hw₀]
  have hattach : (∑ i : s, Matrix.vecMul (w₀ i) (P.matrix i.val)) =
      ∑ i ∈ s, Matrix.vecMul (w i) (P.matrix i) := by
    rw [← Finset.sum_attach s (fun i => Matrix.vecMul (w i) (P.matrix i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, i.property, ↓reduceDIte]
  rw [hattach]
  refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => ?_).symm
  simp only [w, hi, ↓reduceDIte, Matrix.zero_vecMul]

/-- Critical-spread disjointness matrix rank bound over every field `F` (after [Gal2001]). -/
theorem rank_disjointnessMatrix_le_size {F Party U V : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] [Fintype U] [Finite V]
    (P : MonotoneSpanProgram F Party) (x : U → Finset Party)
    (y φ : V → Finset Party) (hx : ∀ u, P.Accepts (x u)) (hy : ∀ v, ¬ P.Accepts (y v))
    (hspread : ∀ v, familySpread x (φ v) ⊆ y v) :
    (disjointnessMatrix F x φ).rank ≤ P.size := by
  classical
  let Idx := Σ i : Party, Fin (P.rowDim i)
  choose w hw_out hw_sum using fun u => exists_extended_vecMul P (hx u)
  choose z hz0 hz_null using fun v => P.exists_nullVector_of_not_accepts (hy v)
  let leftMat : Matrix U Idx F := Matrix.of fun u p => w u p.1 p.2
  let rightMat : Matrix Idx V F := Matrix.of fun p v =>
    if p.1 ∈ φ v then 0 else Matrix.mulVec (P.matrix p.1) (z v) p.2
  have hfac : disjointnessMatrix F x φ = leftMat * rightMat := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    simp only [disjointnessMatrix, leftMat, rightMat, Matrix.of_apply]
    by_cases hdisj : Disjoint (x u) (φ v)
    · simp only [hdisj, ↓reduceIte]
      have hterm : ∀ i : Party,
          (∑ r : Fin (P.rowDim i), w u i r *
            (if i ∈ φ v then 0 else Matrix.mulVec (P.matrix i) (z v) r)) =
            dotProduct (Matrix.vecMul (w u i) (P.matrix i)) (z v) := by
        intro i
        by_cases hi : i ∈ x u
        · have hiφ : i ∉ φ v := Finset.disjoint_left.mp hdisj hi
          simp only [hiφ, ↓reduceIte]
          change dotProduct (w u i) (Matrix.mulVec (P.matrix i) (z v)) = _
          rw [Matrix.dotProduct_mulVec]
        · rw [hw_out u i hi]
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Matrix.zero_vecMul,
            zero_dotProduct]
      simp_rw [hterm, ← sum_dotProduct, hw_sum u, target, single_one_dotProduct, hz0 v]
    · simp only [hdisj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases hi : i ∈ x u
      · by_cases hiφ : i ∈ φ v
        · simp only [hiφ, ↓reduceIte, mul_zero]
        · have hmem_spread : i ∈ familySpread x (φ v) := by
            rw [familySpread, Finset.mem_sdiff, Finset.mem_biUnion]
            refine ⟨⟨u, Finset.mem_univ u, ?_⟩, hiφ⟩
            simp only [hdisj, ↓reduceIte, hi]
          have hzero := hz_null v i (hspread v hmem_spread)
          simp only [hiφ, ↓reduceIte, hzero, Pi.zero_apply, mul_zero]
      · rw [hw_out u i hi]
        simp only [Pi.zero_apply, zero_mul]
  rw [hfac]
  calc (leftMat * rightMat).rank
      ≤ leftMat.rank := leftMat.rank_mul_le_left rightMat
    _ ≤ Fintype.card Idx := leftMat.rank_le_card_width
    _ = P.size := by simp only [Idx, Fintype.card_sigma, Fintype.card_fin, size]

/-- Self-avoiding coalition family with core assignment `core` (after Beimel, Gál, and Paterson,
1997). -/
structure IsSelfAvoidingFamily {Party U : Type*} [Fintype U] [DecidableEq Party]
    (x core : U → Finset Party) : Prop where
  /-- Every core lies in its member set. -/
  core_subset : ∀ u, core u ⊆ x u
  /-- Every core uniquely identifies its member set. -/
  core_unique : ∀ u u', core u ⊆ x u' → u' = u
  /-- Every spread of a core subset avoids containing any family member. -/
  spread_avoids : ∀ u, ∀ T ⊆ core u, ∀ w, ¬ (x w ⊆ familySpread x T)

/-- All-field unit-exact self-avoiding family lower bound (including `ZMod 2`; after Beimel, Gál,
and Paterson, 1997). -/
theorem card_le_size_of_isSelfAvoidingFamily {F Party U : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] [Fintype U]
    (P : MonotoneSpanProgram F Party) {x core : U → Finset Party}
    (hsa : IsSelfAvoidingFamily x core)
    (hacc : ∀ u, P.Accepts (x u))
    (hrej : ∀ u, ∀ T ⊆ core u, ¬ P.Accepts (familySpread x T)) :
    Fintype.card U ≤ P.size := by
  classical
  let V := Σ u : U, {T : Finset Party // T ∈ (core u).powerset}
  let φ : V → Finset Party := fun v => v.2.val
  let y : V → Finset Party := fun v => familySpread x v.2.val
  let invMat : Matrix V U F :=
    Matrix.of fun v a => if v.1 = a then (-1 : F) ^ v.2.val.card else 0
  have hmul : disjointnessMatrix F x φ * invMat = (1 : Matrix U U F) := by
    ext u a
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.one_apply]
    simp only [disjointnessMatrix, invMat, Matrix.of_apply]
    rw [Finset.sum_eq_single a (fun w _ hwa =>
        Finset.sum_eq_zero fun T _ => by simp only [hwa, ↓reduceIte, mul_zero])
      (fun ha => absurd (Finset.mem_univ a) ha)]
    simp only [↓reduceIte]
    have hsub_sum :
        (∑ T : {T : Finset Party // T ∈ (core a).powerset},
          (if Disjoint (x u) (φ ⟨a, T⟩) then (1 : F) else 0) * (-1 : F) ^ T.val.card) =
        ∑ T ∈ (core a \ x u).powerset, (-1 : F) ^ T.card := by
      have h1 :
          (∑ T : {T : Finset Party // T ∈ (core a).powerset},
            (if Disjoint (x u) (φ ⟨a, T⟩) then (1 : F) else 0) * (-1 : F) ^ T.val.card) =
          ∑ T ∈ (core a).powerset,
            if Disjoint (x u) T then (-1 : F) ^ T.card else 0 := by
        rw [← Finset.sum_attach (core a).powerset
          (fun T => if Disjoint (x u) T then (-1 : F) ^ T.card else 0)]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hd : Disjoint (x u) T.val <;> simp only [φ, hd, ↓reduceIte, one_mul, zero_mul]
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff, disjoint_comm]
    have hpow_sum : (∑ T ∈ (core a \ x u).powerset, (-1 : F) ^ T.card) =
        if core a \ x u = ∅ then 1 else 0 := by
      have hprod : (∑ T ∈ (core a \ x u).powerset, (-1 : F) ^ T.card) =
          ∏ _ ∈ core a \ x u, ((-1 : F) + 1) := by
        rw [Finset.prod_add]
        exact Finset.sum_congr rfl fun T _ => by simp
      rw [hprod, neg_add_cancel, Finset.prod_const, zero_pow_eq]
      simp [Finset.card_eq_zero]
    rw [hsub_sum, hpow_sum]
    simp only [Finset.sdiff_eq_empty_iff_subset]
    by_cases hua : u = a
    · subst hua
      simp only [hsa.core_subset u, ↓reduceIte]
    · have hnot : ¬ core a ⊆ x u := fun hsub => hua (hsa.core_unique a u hsub)
      simp only [hnot, hua, ↓reduceIte]
  have hrank_one : Fintype.card U ≤ (disjointnessMatrix F x φ).rank := by
    calc Fintype.card U
        = (1 : Matrix U U F).rank := Matrix.rank_one.symm
      _ = (disjointnessMatrix F x φ * invMat).rank := by rw [hmul]
      _ ≤ (disjointnessMatrix F x φ).rank := (disjointnessMatrix F x φ).rank_mul_le_left invMat
  exact hrank_one.trans (rank_disjointnessMatrix_le_size P x y φ hacc
    (fun v => hrej v.1 v.2.val (Finset.mem_powerset.mp v.2.property)) (fun _ => Subset.rfl))

/-- Canonical monotone access predicate accepting `s` iff `∃ u, x u ⊆ s`. -/
@[expose] def mintermAccessFn {Party U : Type*} [Fintype U] [DecidableEq Party]
    (x : U → Finset Party) (s : Finset Party) : Bool :=
  decide (∃ u : U, x u ⊆ s)

/-- Every monotone span program over any field `F` computing `mintermAccessFn x` for a
self-avoiding family has size `≥ Fintype.card U`. -/
theorem card_le_size_of_computes_mintermAccessFn {F Party U : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] [Fintype U]
    (P : MonotoneSpanProgram F Party) {x core : U → Finset Party}
    (hsa : IsSelfAvoidingFamily x core)
    (hcomp : ∀ s : Finset Party, P.Accepts s ↔ mintermAccessFn x s = true) :
    Fintype.card U ≤ P.size := by
  refine card_le_size_of_isSelfAvoidingFamily P hsa (fun u => ?_) (fun u T hT hacc => ?_)
  · exact (hcomp (x u)).mpr (decide_eq_true ⟨u, Subset.rfl⟩)
  · rcases of_decide_eq_true ((hcomp (familySpread x T)).mp hacc) with ⟨w, hw⟩
    exact hsa.spread_avoids u T hT w hw

/-- Row-dimension-preserving monotone span-program dualization (after [KarchmerWigderson1993] and
Fehr, 1998): preserves `rowDim` and `size` while computing `s ↦ ¬ P.Accepts (univ \ s)`. -/
theorem exists_dual_monotoneSpanProgram {F Party : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] (P : MonotoneSpanProgram F Party)
    (huniv : P.Accepts univ) :
    ∃ P_dual : MonotoneSpanProgram F Party,
      P_dual.rowDim = P.rowDim ∧ P_dual.size = P.size ∧
        ∀ s : Finset Party, P_dual.Accepts s ↔ ¬ P.Accepts (univ \ s) := by
  refine ⟨P.dual huniv, rfl, rfl, fun s => ?_⟩
  rw [dual_accepts_iff, ← Finset.compl_eq_univ_sdiff]

/-- Dual hitting-set (maxterm) monotone access predicate `s ↦ ∀ u, ¬ Disjoint s (x u)`. -/
@[expose] def hittingAccessFn {Party U : Type*} [Fintype U] [DecidableEq Party]
    (x : U → Finset Party) (s : Finset Party) : Bool :=
  decide (∀ u : U, ¬ Disjoint s (x u))

/-- All-field dual self-avoiding hitting-set lower bound via MSP dualization. -/
theorem card_le_size_of_computes_hittingAccessFn {F Party U : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] [Fintype U]
    (P : MonotoneSpanProgram F Party) {x core : U → Finset Party}
    (hsa : IsSelfAvoidingFamily x core)
    (hcomp : ∀ s : Finset Party, P.Accepts s ↔ hittingAccessFn x s = true) :
    Fintype.card U ≤ P.size := by
  have huniv : P.Accepts univ := by
    refine (hcomp univ).mpr (decide_eq_true fun u => ?_)
    have hne : (x u).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hsub : x u ⊆ familySpread x ∅ := by
        rw [hemp]
        exact Finset.empty_subset _
      exact hsa.spread_avoids u ∅ (Finset.empty_subset _) u hsub
    rcases hne with ⟨p, hp⟩
    exact Finset.not_disjoint_iff.mpr ⟨p, Finset.mem_univ p, hp⟩
  obtain ⟨P_dual, _, hsize, hdual⟩ := exists_dual_monotoneSpanProgram P huniv
  rw [← hsize]
  refine card_le_size_of_computes_mintermAccessFn P_dual hsa fun s => ?_
  rw [hdual s, hcomp (univ \ s), hittingAccessFn, mintermAccessFn, decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · intro hnot
    rcases Classical.not_forall.mp hnot with ⟨u, hu⟩
    refine ⟨u, fun p hp => ?_⟩
    by_contra hps
    exact (not_not.mp hu |> Finset.disjoint_left.mp) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hps⟩)
      hp
  · rintro ⟨u, hu⟩ hall
    refine hall u (Finset.disjoint_left.mpr fun p hps hpx => ?_)
    exact (Finset.mem_sdiff.mp hps).2 (hu hpx)

/-- Bipartite `(k, t)`-shattering: separates every `k`-set from every disjoint `≤ t`-set. -/
@[expose] def IsBipartiteShattering {L R : Type*}
    (G : L → R → Bool) (k t : ℕ) : Prop :=
  ∀ B T : Finset L, B.card = k → T.Nonempty → T.card ≤ t → Disjoint B T →
    ∃ r : R, (∀ b ∈ B, G b r = true) ∧ (∀ a ∈ T, G a r = false)

/-- Bipartite neighborhood minterm `Δ_G(A) = inl(A) ∪ inr(Γ_G(A)) ⊆ L ⊕ R`, where
`Γ_G(A) = {r : R | ∀ a ∈ A, G a r = true}` is the common neighborhood of `A` (after Babai, Gál, and
Wigderson, 1999). -/
@[expose] def neighborhoodMinterm {L R : Type*} [Fintype R] [DecidableEq L] [DecidableEq R]
    (G : L → R → Bool) (A : Finset L) : Finset (L ⊕ R) :=
  A.map Function.Embedding.inl ∪
    (univ.filter fun r : R => ∀ a ∈ A, G a r = true).map Function.Embedding.inr

private theorem mem_neighborhoodMinterm_inl {L R : Type*} [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : L → R → Bool) (A : Finset L) (a : L) :
    (Sum.inl a : L ⊕ R) ∈ neighborhoodMinterm G A ↔ a ∈ A := by
  simp [neighborhoodMinterm]

private theorem mem_neighborhoodMinterm_inr {L R : Type*} [Fintype R]
    [DecidableEq L] [DecidableEq R] (G : L → R → Bool) (A : Finset L) (r : R) :
    (Sum.inr r : L ⊕ R) ∈ neighborhoodMinterm G A ↔ ∀ a ∈ A, G a r = true := by
  simp [neighborhoodMinterm]

private theorem isSelfAvoidingFamily_neighborhoodMinterm {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G : L → R → Bool} {k : ℕ} (hk : 1 ≤ k)
    (hshat : IsBipartiteShattering G k k) :
    IsSelfAvoidingFamily
      (fun A : {S : Finset L // S.card = k} => neighborhoodMinterm G A.val)
      (fun A : {S : Finset L // S.card = k} => A.val.map Function.Embedding.inl) where
  core_subset _ := Finset.subset_union_left
  core_unique A A' hsub := Subtype.ext <|
    (Finset.eq_of_subset_of_card_le (fun a ha =>
      (mem_neighborhoodMinterm_inl G A'.val a).mp (hsub (Finset.mem_map.mpr ⟨a, ha, rfl⟩)))
      (by rw [A.property, A'.property])).symm
  spread_avoids A T hT B hB := by
    let T₀ : Finset L := univ.filter fun a : L => (Sum.inl a : L ⊕ R) ∈ T
    have hT_eq : T = T₀.map Function.Embedding.inl := by
      ext p
      rcases p with a | r
      · simp [T₀]
      · simp only [Finset.mem_map, Function.Embedding.inl_apply, reduceCtorEq, and_false,
          exists_false, iff_false]
        intro hr
        rcases Finset.mem_map.mp (hT hr) with ⟨_, _, hEq⟩
        exact nomatch hEq
    have hT₀_sub : T₀ ⊆ A.val := fun a ha => by
      simpa using hT (Finset.mem_filter.mp ha).2
    by_cases hT₀_emp : T₀ = ∅
    · have hT_emp : T = ∅ := by simp [hT_eq, hT₀_emp]
      rcases Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (B.property ▸ hk)) with ⟨b, hb⟩
      have hmem := hB ((mem_neighborhoodMinterm_inl G B.val b).mpr hb)
      simp [hT_emp, familySpread] at hmem
    · have hdisj_BT₀ : Disjoint B.val T₀ := Finset.disjoint_left.mpr fun b hb hbT₀ =>
        (Finset.mem_sdiff.mp (hB ((mem_neighborhoodMinterm_inl G B.val b).mpr hb))).2
          (Finset.mem_filter.mp hbT₀).2
      obtain ⟨r, hrB, hrT₀⟩ := hshat B.val T₀ B.property (Finset.ne_empty_iff_nonempty.mp hT₀_emp)
        ((Finset.card_le_card hT₀_sub).trans A.property.le) hdisj_BT₀
      have hinrS := hB ((mem_neighborhoodMinterm_inr G B.val r).mpr hrB)
      rw [familySpread, Finset.mem_sdiff, Finset.mem_biUnion] at hinrS
      rcases hinrS.1 with ⟨C, _, hC⟩
      by_cases hdC : Disjoint (neighborhoodMinterm G C.val) T
      · simp [hdC] at hC
      · simp only [hdC, ↓reduceIte] at hC
        rcases Finset.not_disjoint_iff.mp hdC with ⟨p, hpC, hpT⟩
        rw [hT_eq] at hpT
        rcases Finset.mem_map.mp hpT with ⟨a, haT₀, rfl⟩
        have haC : a ∈ C.val := (mem_neighborhoodMinterm_inl G C.val a).mp hpC
        have hrC : G a r = true := (mem_neighborhoodMinterm_inr G C.val r).mp hC a haC
        exact Bool.false_ne_true ((hrT₀ a haT₀).symm.trans hrC)

/-- Bipartite shattering-to-MSP lower bound (after Babai, Gál, and Wigderson, 1999): every
`(k, k)`-shattering graph (`k ≥ 1`) forces `(Fintype.card L).choose k ≤ P.size` over every field
for both primal and dual access functions. -/
theorem choose_le_size_of_isBipartiteShattering {F L R : Type*} [Field F]
    [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {G : L → R → Bool} {k : ℕ} (hk : 1 ≤ k) (hshat : IsBipartiteShattering G k k)
    (P : MonotoneSpanProgram F (L ⊕ R))
    (hcomp : (∀ s, P.Accepts s ↔
        mintermAccessFn (fun A : {S : Finset L // S.card = k} =>
          neighborhoodMinterm G A.val) s = true) ∨
      (∀ s, P.Accepts s ↔
        hittingAccessFn (fun A : {S : Finset L // S.card = k} =>
          neighborhoodMinterm G A.val) s = true)) :
    (Fintype.card L).choose k ≤ P.size := by
  have hsa := isSelfAvoidingFamily_neighborhoodMinterm hk hshat
  rw [← Fintype.card_finset_len]
  rcases hcomp with hmin | hhit
  · exact card_le_size_of_computes_mintermAccessFn P hsa hmin
  · exact card_le_size_of_computes_hittingAccessFn P hsa hhit

/-- Balanced bipartite variable universe of size `2 * p ^ (k + 1)` over `ZMod p`. -/
abbrev RSParty (p k : ℕ) : Type :=
  (Fin (k + 1) → ZMod p) ⊕ (ZMod p × (Fin k → ZMod p))

/-- Explicit Reed–Solomon shattering bipartite graph over `ZMod p`. -/
@[expose] def rsShatteringGraph (p k : ℕ) (g : Fin (k + 1) → ZMod p)
    (r : ZMod p × (Fin k → ZMod p)) : Bool :=
  let val : ZMod p := ∑ d : Fin (k + 1), g d * r.1 ^ d.val
  decide (∀ j : Fin k, val ≠ r.2 j)

/-- Explicit monotone Boolean access function induced by `rsShatteringGraph p k`. -/
@[expose] def rsNeighborhoodFn (p k : ℕ) [NeZero p] (s : Finset (RSParty p k)) : Bool :=
  mintermAccessFn (fun A : {S : Finset (Fin (k + 1) → ZMod p) // S.card = k} =>
    neighborhoodMinterm (rsShatteringGraph p k) A.val) s

/-- For any `k` and prime `p > k ^ 3`, `rsShatteringGraph p k` is `(k, k)`-shattering and forces
all-field MSP size `≥ (p ^ (k + 1)).choose k` over `2 * p ^ (k + 1)` variables. -/
theorem rsShatteringGraph_and_msp_lowerBound {p k : ℕ} [Fact p.Prime] (hp : k ^ 3 < p) :
    Fintype.card (RSParty p k) = 2 * p ^ (k + 1) ∧
      IsBipartiteShattering (rsShatteringGraph p k) k k ∧
      ∀ {F : Type*} [Field F] (P : MonotoneSpanProgram F (RSParty p k)),
        (∀ s, P.Accepts s ↔ rsNeighborhoodFn p k s = true) →
          (p ^ (k + 1)).choose k ≤ P.size := by
  have hcardL : Fintype.card (Fin (k + 1) → ZMod p) = p ^ (k + 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcard : Fintype.card (RSParty p k) = 2 * p ^ (k + 1) := by
    dsimp only [RSParty]
    rw [Fintype.card_sum, hcardL, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← pow_succ', two_mul]
  have hshat : IsBipartiteShattering (rsShatteringGraph p k) k k := by
    intro B T hB hT_ne hT_le hdisj
    let badPair (q : (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p)) : Finset (ZMod p) :=
      univ.filter fun x : ZMod p => (Polynomial.ofFn (k + 1) (q.1 - q.2)).eval x = 0
    have hbad_pair_le : ∀ q ∈ B ×ˢ T, (badPair q).card ≤ k := by
      rintro ⟨b, a⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨hb, ha⟩
      have hba_ne : b - a ≠ 0 :=
        sub_ne_zero.mpr fun hEq => Finset.disjoint_left.mp hdisj hb (hEq ▸ ha)
      have hpoly_ne : Polynomial.ofFn (k + 1) (b - a) ≠ 0 := fun h0 =>
        hba_ne (Polynomial.injective_ofFn (k + 1) (h0.trans (Polynomial.ofFn_zero (k + 1)).symm))
      exact (Polynomial.card_filter_eval_eq_zero_le hpoly_ne univ).trans
        (Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (Nat.succ_pos k) (b - a)))
    let badAll : Finset (ZMod p) := (B ×ˢ T).biUnion badPair
    have hbad_lt : badAll.card < (univ : Finset (ZMod p)).card := by
      have hbi : badAll.card ≤ (B ×ˢ T).card * k := by
        calc badAll.card
            ≤ ∑ q ∈ B ×ˢ T, (badPair q).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ B ×ˢ T, k := Finset.sum_le_sum hbad_pair_le
          _ = (B ×ˢ T).card * k := by rw [Finset.sum_const, smul_eq_mul]
      have hprod : (B ×ˢ T).card * k ≤ k ^ 3 := by
        rw [Finset.card_product, hB]
        calc k * T.card * k ≤ k * k * k :=
              Nat.mul_le_mul_right k (Nat.mul_le_mul_left k hT_le)
          _ = k ^ 3 := by ring
      rw [Finset.card_univ, ZMod.card]
      exact (hbi.trans hprod).trans_lt hp
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    have hx₀_sep : ∀ b ∈ B, ∀ a ∈ T,
        (Polynomial.ofFn (k + 1) b).eval x₀ ≠ (Polynomial.ofFn (k + 1) a).eval x₀ := by
      intro b hb a ha hEq
      refine hx₀ (Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, ?_⟩⟩)
      rw [map_sub, Polynomial.eval_sub, hEq, sub_self]
    have heval : ∀ g : Fin (k + 1) → ZMod p,
        (Polynomial.ofFn (k + 1) g).eval x₀ = ∑ d : Fin (k + 1), g d * x₀ ^ d.val := fun g => by
      simp only [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
        Polynomial.eval_monomial]
    let vals : Finset (ZMod p) := T.image fun a => (Polynomial.ofFn (k + 1) a).eval x₀
    rcases hT_ne with ⟨a₀, ha₀⟩
    let v₀ : ZMod p := (Polynomial.ofFn (k + 1) a₀).eval x₀
    have hv₀_mem : v₀ ∈ vals := Finset.mem_image_of_mem _ ha₀
    let valList : List (ZMod p) := vals.toList
    have hlen_le : valList.length ≤ k := by
      rw [Finset.length_toList]
      exact Finset.card_image_le.trans hT_le
    let y : Fin k → ZMod p := fun j =>
      if hj : j.val < valList.length then valList[j.val] else v₀
    refine ⟨(x₀, y), fun b hb => ?_, fun a ha => ?_⟩
    · rw [rsShatteringGraph, decide_eq_true_eq]
      intro j
      dsimp only
      rw [← heval b]
      have hy_mem : y j ∈ vals := by
        by_cases hj : j.val < valList.length
        · simp only [y, hj, ↓reduceDIte]
          exact Finset.mem_toList.mp (List.getElem_mem hj)
        · simp only [y, hj, ↓reduceDIte]
          exact hv₀_mem
      rcases Finset.mem_image.mp hy_mem with ⟨a, ha, hya⟩
      rw [← hya]
      exact hx₀_sep b hb a ha
    · rw [rsShatteringGraph, decide_eq_false_iff_not]
      intro hall
      have hmem_list : (Polynomial.ofFn (k + 1) a).eval x₀ ∈ valList :=
        Finset.mem_toList.mpr (Finset.mem_image_of_mem _ ha)
      rcases List.getElem_of_mem hmem_list with ⟨idx, hidx, hget⟩
      let j : Fin k := ⟨idx, Nat.lt_of_lt_of_le hidx hlen_le⟩
      have hyj : y j = (Polynomial.ofFn (k + 1) a).eval x₀ := by
        simp only [y, j, hidx, ↓reduceDIte, hget]
      refine hall j ?_
      dsimp only
      rw [← heval a, hyj]
  refine ⟨hcard, hshat, fun P hcomp => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.choose_zero_right]
    have huniv : P.Accepts univ :=
      (hcomp univ).mpr (decide_eq_true ⟨⟨∅, Finset.card_empty⟩, Finset.subset_univ _⟩)
    by_contra hlt
    have hrow0 : ∀ i : RSParty p 0, P.rowDim i = 0 := fun i =>
      (Finset.sum_eq_zero_iff.mp (by omega : P.size = 0)) i (Finset.mem_univ i)
    exact P.not_accepts_of_exists_nullVector P.target P.target_zero
      (fun i _ => funext fun r => Fin.elim0 (r.cast (hrow0 i))) huniv
  · rw [← hcardL]
    exact choose_le_size_of_isBipartiteShattering hk hshat P (Or.inl hcomp)

/-- Field-uniform superpolynomial all-field MSP lower bound (after Babai, Gál, and Wigderson, 1999;
[Gal2001]): for every degree `d`, every `k ≥ d + 1`, every prime `p > k ^ 3`, and every field `F`
of arbitrary characteristic, `(Fintype.card (RSParty p k)) ^ d < P.size`. Choosing `p = Θ(k ^ 3)`
(qualifying primes exist for every `k` by `Nat.exists_infinite_primes`) gives the
`N ^ (Ω(log N / log log N))` bound of the cited papers; this theorem states the purely discrete
superpolynomial form without `Real` logarithms. -/
theorem pow_lt_size_rsNeighborhoodFn {d k p : ℕ} [Fact p.Prime] (hdk : d + 1 ≤ k) (hp : k ^ 3 < p)
    {F : Type*} [Field F] (P : MonotoneSpanProgram F (RSParty p k))
    (hcomp : ∀ s, P.Accepts s ↔ rsNeighborhoodFn p k s = true) :
    (Fintype.card (RSParty p k)) ^ d < P.size := by
  obtain ⟨hcard, _, hmsp⟩ := rsShatteringGraph_and_msp_lowerBound (p := p) hp
  rw [hcard]
  have hk1 : 1 ≤ k := by omega
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let M : ℕ := p ^ (k + 1)
  have hM_pos : 0 < M := pow_pos (by omega) (k + 1)
  have hkM : k ≤ M :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) k).trans <| hp.le.trans <|
      by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ k + 1)
  have hkk_lt : k ^ k * 2 ^ d < M := by
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hd0 : d = 0 := by omega
      subst hd0
      calc 1 ^ 1 * 2 ^ 0 = 1 := by decide
        _ < p ^ 2 := by nlinarith
    · have h2d : 2 ^ d ≤ k ^ k :=
        (Nat.pow_le_pow_left hk2 d).trans (Nat.pow_le_pow_right (by omega) (by omega : d ≤ k))
      calc k ^ k * 2 ^ d
          ≤ k ^ k * k ^ k := Nat.mul_le_mul_left _ h2d
        _ = k ^ (2 * k) := by rw [← pow_add, two_mul]
        _ ≤ k ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = (k ^ 3) ^ k := by rw [← pow_mul]
        _ < p ^ k := Nat.pow_lt_pow_left hp (by omega)
        _ ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  have hM_pow : M ≤ M ^ (k - d) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hM_pos (by omega : 1 ≤ k - d)
  have hprod_lt : k ^ k * (2 * M) ^ d < k ^ k * M.choose k := by
    calc k ^ k * (2 * M) ^ d
        = (k ^ k * 2 ^ d) * M ^ d := by rw [mul_pow, mul_assoc]
      _ < M ^ (k - d) * M ^ d :=
          Nat.mul_lt_mul_of_lt_of_le (hkk_lt.trans_le hM_pow) le_rfl (pow_pos hM_pos d)
      _ = M ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega : d ≤ k)]
      _ ≤ k ^ k * M.choose k := by
          simpa [Nat.choose_self, Nat.mul_comm] using Nat.choose_mul_pow_le hkM k
  exact (Nat.lt_of_mul_lt_mul_left hprod_lt).trans_le (hmsp P hcomp)

private example (d : ℕ) : ∃ k p, p.Prime ∧ d + 1 ≤ k ∧ k ^ 3 < p := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((d + 1) ^ 3 + 1)
  exact ⟨d + 1, p, hp_prime, le_rfl, Nat.lt_of_succ_le hp_ge⟩

private def andFin {F Party : Type*} [Field F] :
    ∀ {r : ℕ}, 1 ≤ r → (Fin r → MonotoneSpanProgram F Party) → MonotoneSpanProgram F Party
  | 0, hr, _ => absurd hr (by decide)
  | 1, _, Ps => Ps 0
  | r + 2, _, Ps =>
    (andFin (Nat.succ_pos r) fun j => Ps j.castSucc).and (Ps (Fin.last (r + 1)))

private theorem andFin_rowDim {F Party : Type*} [Field F] :
    ∀ {r : ℕ} (hr : 1 ≤ r) (Ps : Fin r → MonotoneSpanProgram F Party) (i : Party),
      (andFin hr Ps).rowDim i = ∑ k : Fin r, (Ps k).rowDim i
  | 0, hr, _, _ => absurd hr (by decide)
  | 1, _, Ps, i => by simp [andFin]
  | r + 2, _, Ps, i => by
    rw [andFin, and_rowDim, andFin_rowDim (Nat.succ_pos r)]
    exact (Fin.sum_univ_castSucc fun k => (Ps k).rowDim i).symm

private theorem andFin_accepts_iff {F Party : Type*} [Field F] :
    ∀ {r : ℕ} (hr : 1 ≤ r) (Ps : Fin r → MonotoneSpanProgram F Party) (s : Finset Party),
      (andFin hr Ps).Accepts s ↔ ∀ k : Fin r, (Ps k).Accepts s
  | 0, hr, _, _ => absurd hr (by decide)
  | 1, _, Ps, s => by simp [andFin, Fin.forall_fin_one]
  | r + 2, _, Ps, s => by
    rw [andFin, and_accepts_iff, andFin_accepts_iff (Nat.succ_pos r)]
    exact ⟨fun ⟨h1, h2⟩ k => Fin.lastCases h2 h1 k, fun h => ⟨fun k => h k.castSucc, h _⟩⟩

/-- Linear-matroid full-column-span monotone span program of exact size `r * |Party|`, built by
AND-composing `r` single-row basis-vector span programs. -/
theorem exists_linearMatroid_monotoneSpanProgram {F Party : Type*} [Field F]
    [Fintype Party] {r : ℕ} (hr : 1 ≤ r) (A : Matrix (Fin r) Party F) :
    ∃ P : MonotoneSpanProgram F Party,
      (∀ i, P.rowDim i = r) ∧ P.size = r * Fintype.card Party ∧
        ∀ s : Finset Party, P.Accepts s ↔
          Submodule.span F (Set.range fun i : s => fun j : Fin r => A j i.val) = ⊤ := by
  let e : Fin ((r - 1) + 1) ≃ Fin r := finCongr (Nat.sub_add_cancel hr)
  let perm (k : Fin r) : Fin ((r - 1) + 1) ≃ Fin r := e.trans (Equiv.swap (e 0) k)
  let basisMSP (k : Fin r) : MonotoneSpanProgram F Party :=
    { tailDim := r - 1
      rowDim := fun _ => 1
      matrix := fun i => Matrix.of fun _ j => A (perm k j) i }
  let P := andFin hr basisMSP
  have hrow : ∀ i : Party, P.rowDim i = r := fun i => by simp [P, andFin_rowDim, basisMSP]
  have hsize : P.size = r * Fintype.card Party := by simp [size, hrow, mul_comm]
  refine ⟨P, hrow, hsize, fun s => ?_⟩
  rw [andFin_accepts_iff]
  have hbasis : ∀ k : Fin r, (basisMSP k).Accepts s ↔
      Pi.single k (1 : F) ∈
        Submodule.span F (Set.range fun i : s => fun j : Fin r => A j i.val) := by
    intro k
    have hperm0 : perm k 0 = k := Equiv.swap_apply_left (e 0) k
    rw [(basisMSP k).accepts_iff_exists_vecMul, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun i => w i 0, funext fun j => ?_⟩
      have h := congrFun hw ((perm k).symm j)
      simpa [basisMSP, target, Matrix.vecMul, dotProduct, Fin.sum_univ_one,
        Pi.single_apply, Equiv.symm_apply_eq, hperm0] using h
    · rintro ⟨c, hc⟩
      refine ⟨fun i _ => c i, funext fun j => ?_⟩
      have h := congrFun hc (perm k j)
      have hEq : perm k j = k ↔ j = 0 :=
        ⟨fun h' => (perm k).injective (h'.trans hperm0.symm), fun h' => h' ▸ hperm0⟩
      simpa [basisMSP, target, Matrix.vecMul, dotProduct, Fin.sum_univ_one,
        Pi.single_apply, hEq] using h
  simp_rw [hbasis]
  refine ⟨fun hall => eq_top_iff.mpr fun y _ => ?_, fun htop k => htop ▸ Submodule.mem_top⟩
  rw [pi_eq_sum_univ' y]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (y k) (hall k)

/-- Global undirected graph connectedness on `Fin m` using edge set `s`. -/
@[expose] def IsConnectedEdgeSet {m : ℕ} (hm : 2 ≤ m)
    (s : Finset (BitString.Graph.Edge m)) : Prop :=
  ∀ u : Fin m, Relation.ReflTransGen
    (fun a b : Fin m => ∃ e ∈ s, e.val = s(a, b))
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ u

private def reducedVertexVec (F : Type*) [Ring F] {m : ℕ} (u : Fin m) : Fin (m - 1) → F :=
  fun j => if u.val = j.val + 1 then 1 else 0

private theorem reducedVertexVec_zero (F : Type*) [Ring F] {m : ℕ} (hm : 2 ≤ m) :
    reducedVertexVec F (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ : Fin m) = 0 := by
  ext j
  have hne : (0 : ℕ) ≠ j.val + 1 := Nat.zero_ne_add_one j.val
  simp only [reducedVertexVec, hne, ↓reduceIte, Pi.zero_apply]

private theorem reducedVertexVec_succ (F : Type*) [Ring F] {m : ℕ} (j : Fin (m - 1)) :
    reducedVertexVec F (⟨j.val + 1, by omega⟩ : Fin m) = Pi.single j 1 := by
  ext j'
  by_cases hjj : j' = j
  · subst hjj
    simp only [reducedVertexVec, ↓reduceIte, Pi.single_eq_same]
  · have hne : j.val + 1 ≠ j'.val + 1 := fun h => hjj (Fin.ext (by omega)).symm
    simp only [reducedVertexVec, hne, ↓reduceIte, Pi.single_eq_of_ne hjj]

private noncomputable def graphIncMat (F : Type*) [Ring F] {m : ℕ} :
    Matrix (Fin (m - 1)) (BitString.Graph.Edge m) F :=
  Matrix.of fun j e =>
    reducedVertexVec F e.val.out.2 j - reducedVertexVec F e.val.out.1 j

private theorem colSpan_graphIncMat_eq_top_iff (F : Type*) [Field F] {m : ℕ} (hm : 2 ≤ m)
    (s : Finset (BitString.Graph.Edge m)) :
    Submodule.span F (Set.range fun e : s => fun j : Fin (m - 1) => graphIncMat F j e.val) = ⊤ ↔
      IsConnectedEdgeSet hm s := by
  classical
  let v0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let colSpan := Submodule.span F
    (Set.range fun e : s => fun j : Fin (m - 1) => graphIncMat F j e.val)
  let adj (a b : Fin m) : Prop := ∃ e ∈ s, e.val = s(a, b)
  constructor
  · intro htop u
    by_contra hnot
    change ¬ Relation.ReflTransGen adj v0 u at hnot
    have hu_pos : 1 ≤ u.val :=
      Nat.one_le_iff_ne_zero.mpr fun hz => hnot ((Fin.ext hz : u = v0) ▸ Relation.ReflTransGen.refl)
    let j₀ : Fin (m - 1) := ⟨u.val - 1, by omega⟩
    let cutVec : Fin (m - 1) → F := fun j =>
      if Relation.ReflTransGen adj v0 ⟨j.val + 1, by omega⟩ then 0 else 1
    have hdot_v : ∀ w : Fin m,
        dotProduct (reducedVertexVec F w) cutVec =
          if Relation.ReflTransGen adj v0 w then 0 else 1 := fun w => by
      by_cases hw0 : w.val = 0
      · rw [show w = v0 from Fin.ext hw0, reducedVertexVec_zero F hm, zero_dotProduct]
        simp [Relation.ReflTransGen.refl]
      · have hw_mk : (⟨(⟨w.val - 1, by omega⟩ : Fin (m - 1)).val + 1, by omega⟩ : Fin m) = w :=
          Fin.ext (by dsimp only; omega)
        rw [← hw_mk, reducedVertexVec_succ, single_one_dotProduct]
    have hdot : dotProduct (Pi.single j₀ (1 : F)) cutVec = 0 :=
      ForMathlib.dotProduct_eq_zero_of_mem_span_left (Set.forall_mem_range.2 fun e : s => by
        have hout : s(e.val.val.out.1, e.val.val.out.2) = e.val.val := Quot.out_eq e.val.val
        have hiff : Relation.ReflTransGen adj v0 e.val.val.out.2 ↔
            Relation.ReflTransGen adj v0 e.val.val.out.1 :=
          ⟨fun h2 => h2.tail ⟨e.val, e.property, hout.symm.trans Sym2.eq_swap⟩,
           fun h1 => h1.tail ⟨e.val, e.property, hout.symm⟩⟩
        change dotProduct (reducedVertexVec F e.val.val.out.2 -
            reducedVertexVec F e.val.val.out.1) cutVec = 0
        rw [sub_dotProduct, hdot_v, hdot_v, show (if Relation.ReflTransGen adj v0 e.val.val.out.2
            then (0 : F) else 1) = if Relation.ReflTransGen adj v0 e.val.val.out.1 then 0 else 1
            from by simp [hiff], sub_self])
        (htop ▸ (Submodule.mem_top : Pi.single j₀ (1 : F) ∈ ⊤))
    rw [single_one_dotProduct] at hdot
    have hu_mk : (⟨j₀.val + 1, by omega⟩ : Fin m) = u := Fin.ext (by dsimp only [j₀]; omega)
    dsimp only [cutVec] at hdot
    rw [hu_mk, ite_eq_right hnot] at hdot
    exact one_ne_zero hdot
  · intro hconn
    have hreach : ∀ u : Fin m, Relation.ReflTransGen adj v0 u → reducedVertexVec F u ∈ colSpan := by
      intro u hpath
      induction hpath with
      | refl => rw [reducedVertexVec_zero F hm]; exact Submodule.zero_mem _
      | tail _ hadj ih =>
        rename_i a b _
        rcases hadj with ⟨e, hes, he_eq⟩
        have hgen : (reducedVertexVec F e.val.out.2 - reducedVertexVec F e.val.out.1) ∈ colSpan :=
          Submodule.subset_span ⟨⟨e, hes⟩, rfl⟩
        have hout : s(e.val.out.1, e.val.out.2) = s(a, b) := (Quot.out_eq e.val).trans he_eq
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hgen
          simpa only [sub_add_cancel] using Submodule.add_mem colSpan hgen ih
        · rw [h1, h2] at hgen
          simpa only [sub_sub_cancel] using Submodule.sub_mem colSpan ih hgen
    rw [eq_top_iff]
    intro y _
    rw [pi_eq_sum_univ' y]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (y j) ?_
    rw [← reducedVertexVec_succ F j]
    exact hreach ⟨j.val + 1, by omega⟩ (hconn _)

/-- All-field `(m - 1) * C(m, 2)` MSP for global graph connectedness on `K_m` (`m ≥ 2`). -/
theorem exists_graphConnected_monotoneSpanProgram (F : Type*) [Field F] {m : ℕ} (hm : 2 ≤ m) :
    ∃ P : MonotoneSpanProgram F (BitString.Graph.Edge m),
      P.size = (m - 1) * m.choose 2 ∧
        ∀ s : Finset (BitString.Graph.Edge m), P.Accepts s ↔ IsConnectedEdgeSet hm s := by
  obtain ⟨P, _, hsize, hspan_iff⟩ :=
    exists_linearMatroid_monotoneSpanProgram (by omega : 1 ≤ m - 1) (graphIncMat F (m := m))
  rw [show Fintype.card (BitString.Graph.Edge m) = m.choose 2 from
    BitString.Graph.edgeCount_eq_choose m] at hsize
  exact ⟨P, hsize, fun s => (hspan_iff s).trans (colSpan_graphIncMat_eq_top_iff F hm s)⟩

private def doubleStarLeaf {m : ℕ} (i : Fin (m - 2)) : Fin m := ⟨i.val + 2, by omega⟩

private def doubleStarHub {m : ℕ} (hm : 2 ≤ m) (b : Bool) : Fin m :=
  if b then ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩
  else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩

private theorem doubleStarHub_ne_leaf {m : ℕ} (hm : 2 ≤ m) (b : Bool) (i : Fin (m - 2)) :
    doubleStarHub hm b ≠ doubleStarLeaf i := by
  intro hEq
  have hval := congrArg Fin.val hEq
  cases b
  · change 0 = i.val + 2 at hval; omega
  · change 1 = i.val + 2 at hval; omega

private def doubleStarRootEdge {m : ℕ} (hm : 2 ≤ m) : BitString.Graph.Edge m :=
  BitString.Graph.edge (u := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩)
    (v := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩)
    (fun h => by simpa using congrArg Fin.val h)

private def doubleStarLeafEdge {m : ℕ} (hm : 2 ≤ m) (b : Fin (m - 2) → Bool) (i : Fin (m - 2)) :
    BitString.Graph.Edge m :=
  BitString.Graph.edge (doubleStarHub_ne_leaf hm (b i) i)

private def doubleStarTree {m : ℕ} (hm : 2 ≤ m) (b : Fin (m - 2) → Bool) :
    Finset (BitString.Graph.Edge m) :=
  insert (doubleStarRootEdge hm) (univ.image (doubleStarLeafEdge hm b))

private theorem doubleStarTree_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (doubleStarTree hm) := by
  intro b₁ b₂ hEq
  let v0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let v1 : Fin m := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩
  have hv01 : v0 ≠ v1 := fun h => by simpa [v0, v1] using congrArg Fin.val h
  ext i
  let probe : BitString.Graph.Edge m := BitString.Graph.edge (doubleStarHub_ne_leaf hm true i)
  have hprobe_iff : ∀ b : Fin (m - 2) → Bool, probe ∈ doubleStarTree hm b ↔ b i = true := by
    intro b
    simp only [doubleStarTree, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (h01 | ⟨j, hj⟩)
      · have hs := congrArg Subtype.val h01
        dsimp only [probe, doubleStarRootEdge, BitString.Graph.edge, doubleStarHub] at hs
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 hv01.symm
        · exact absurd h2.symm (doubleStarHub_ne_leaf hm false i)
      · have hs := congrArg Subtype.val hj
        dsimp only [doubleStarLeafEdge, probe, BitString.Graph.edge] at hs
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨hhub, hleaf⟩ | ⟨_, hleaf_v1⟩
        · have hji : j = i := Fin.ext (by
            have hv := congrArg Fin.val hleaf; dsimp only [doubleStarLeaf] at hv; omega)
          subst hji
          cases hb : b j
          · rw [hb] at hhub; exact absurd hhub hv01
          · rfl
        · exact absurd hleaf_v1.symm (doubleStarHub_ne_leaf hm true j)
    · intro hbi
      refine Or.inr ⟨i, Subtype.ext ?_⟩
      dsimp only [doubleStarLeafEdge, probe, BitString.Graph.edge]
      rw [hbi]
  exact Bool.eq_iff_iff.mpr ((hprobe_iff b₁).symm.trans (by rw [hEq]; exact hprobe_iff b₂))

private theorem isConnectedEdgeSet_doubleStarTree {m : ℕ} (hm : 2 ≤ m)
    (b : Fin (m - 2) → Bool) : IsConnectedEdgeSet hm (doubleStarTree hm b) := by
  let v0 : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let v1 : Fin m := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩
  have h01_reach : Relation.ReflTransGen
      (fun x y : Fin m => ∃ e ∈ doubleStarTree hm b, e.val = s(x, y)) v0 v1 :=
    Relation.ReflTransGen.single ⟨doubleStarRootEdge hm, Finset.mem_insert_self _ _, rfl⟩
  intro u
  by_cases hu0 : u.val = 0
  · exact (Fin.ext hu0 : u = v0) ▸ Relation.ReflTransGen.refl
  · by_cases hu1 : u.val = 1
    · exact (Fin.ext hu1 : u = v1) ▸ h01_reach
    · let i : Fin (m - 2) := ⟨u.val - 2, by omega⟩
      have hui : doubleStarLeaf i = u := Fin.ext (by dsimp only [doubleStarLeaf, i]; omega)
      have hmem_leaf : doubleStarLeafEdge hm b i ∈ doubleStarTree hm b :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      cases hbi : b i
      · refine Relation.ReflTransGen.single ⟨doubleStarLeafEdge hm b i, hmem_leaf, ?_⟩
        dsimp only [doubleStarLeafEdge, BitString.Graph.edge, doubleStarHub, v0]
        rw [hbi, hui]; rfl
      · refine h01_reach.tail ⟨doubleStarLeafEdge hm b i, hmem_leaf, ?_⟩
        dsimp only [doubleStarLeafEdge, BitString.Graph.edge, doubleStarHub]
        rw [hbi, hui]; rfl

/-- `2 ^ (m - 2)` minimal connected spanning trees of `K_m` (`m ≥ 2`), separating exponential
minterm count from the polynomial `(m - 1) * C(m, 2)` MSP size of global connectedness
(`exists_graphConnected_monotoneSpanProgram`). -/
theorem exists_exp_minimal_connectedEdgeSets {m : ℕ} (hm : 2 ≤ m) :
    ∃ M : Finset (Finset (BitString.Graph.Edge m)),
      M.card = 2 ^ (m - 2) ∧
      ∀ s ∈ M, IsConnectedEdgeSet hm s ∧
        ∀ t : Finset (BitString.Graph.Edge m), t ⊂ s → ¬ IsConnectedEdgeSet hm t := by
  classical
  refine ⟨univ.image (doubleStarTree hm), ?_, fun s hs => ?_⟩
  · rw [Finset.card_image_of_injective univ (doubleStarTree_injective hm), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · rcases Finset.mem_image.mp hs with ⟨b, _, rfl⟩
    refine ⟨isConnectedEdgeSet_doubleStarTree hm b, fun t hts hconn_t => ?_⟩
    have htop := (colSpan_graphIncMat_eq_top_iff (ZMod 2) hm t).mpr hconn_t
    have hcard_ge : m - 1 ≤ t.card := by
      have h1 : Module.finrank (ZMod 2) (Fin (m - 1) → ZMod 2) ≤ t.card := by
        calc Module.finrank (ZMod 2) (Fin (m - 1) → ZMod 2)
            = Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin (m - 1) → ZMod 2)) :=
              (finrank_top (ZMod 2) (Fin (m - 1) → ZMod 2)).symm
          _ = Module.finrank (ZMod 2)
                (Submodule.span (ZMod 2)
                  (Set.range fun e : t => fun j : Fin (m - 1) => graphIncMat (ZMod 2) j e.val)) :=
              by rw [htop]
          _ ≤ (Set.range fun e : t =>
                fun j : Fin (m - 1) => graphIncMat (ZMod 2) j e.val).toFinset.card :=
              finrank_span_le_card _
          _ ≤ (univ : Finset t).card := by
              rw [Set.toFinset_range]
              exact Finset.card_image_le
          _ = t.card := by rw [Finset.card_univ, Fintype.card_coe]
      simpa only [Module.finrank_fin_fun] using h1
    have htree_le : (doubleStarTree hm b).card ≤ m - 1 := by
      calc (doubleStarTree hm b).card
          ≤ (univ.image (doubleStarLeafEdge hm b)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (univ : Finset (Fin (m - 2))).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
        _ = m - 1 := by simp only [Finset.card_univ, Fintype.card_fin]; omega
    have hlt : t.card < (doubleStarTree hm b).card := Finset.card_lt_card hts
    omega

end Cslib.Circuits.MonotoneSpanProgram
