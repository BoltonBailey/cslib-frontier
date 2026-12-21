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
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.OfFn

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

/-- Critical-spread disjointness matrix rank bound over every field `F` (after [Gal2001]). -/
theorem rank_disjointnessMatrix_le_size {F Party U V : Type*} [Field F]
    [Fintype Party] [DecidableEq Party] [Fintype U] [Finite V]
    (P : MonotoneSpanProgram F Party) (x : U → Finset Party)
    (y φ : V → Finset Party) (hx : ∀ u, P.Accepts (x u)) (hy : ∀ v, ¬ P.Accepts (y v))
    (hspread : ∀ v, familySpread x (φ v) ⊆ y v) :
    (disjointnessMatrix F x φ).rank ≤ P.size := by
  classical
  let Idx := Σ i : Party, Fin (P.rowDim i)
  choose w hw using fun u => (P.accepts_iff_exists_vecMul (x u)).mp (hx u)
  choose z hz0 hz_null using fun v => P.exists_nullVector_of_not_accepts (hy v)
  let leftMat : Matrix U Idx F := Matrix.of fun u p =>
    if hp : p.1 ∈ x u then w u ⟨p.1, hp⟩ p.2 else 0
  let rightMat : Matrix Idx V F := Matrix.of fun p v =>
    if p.1 ∈ φ v then 0 else Matrix.mulVec (P.matrix p.1) (z v) p.2
  have hfac : disjointnessMatrix F x φ = leftMat * rightMat := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    simp only [disjointnessMatrix, leftMat, rightMat, Matrix.of_apply]
    by_cases hdisj : Disjoint (x u) (φ v)
    · simp only [hdisj, ↓reduceIte]
      rw [← (by rw [target, single_one_dotProduct, hz0 v] : dotProduct P.target (z v) = 1),
        ← hw u, sum_dotProduct,
        ← Finset.sum_subset (Finset.subset_univ (x u)) fun i _ hi => by simp [hi],
        ← Finset.sum_coe_sort (x u)]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [i.property, ↓reduceDIte, Finset.disjoint_left.mp hdisj i.property, ↓reduceIte]
        exact (Matrix.dotProduct_mulVec (w u i) (P.matrix i.val) (z v)).symm
    · simp only [hdisj, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases hi : i ∈ x u
      · by_cases hiφ : i ∈ φ v
        · simp [hiφ]
        · simp only [hiφ, ↓reduceIte, hz_null v i <| hspread v <| Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, by simp [hdisj, hi]⟩, hiφ⟩,
            Pi.zero_apply, mul_zero]
      · simp [hi]
  rw [hfac]
  exact (leftMat.rank_mul_le_left rightMat).trans <|
    leftMat.rank_le_card_width.trans_eq (by simp [Idx, size])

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
  let _ : DecidableEq U := Classical.decEq U
  let φ : U × Finset Party → Finset Party := fun v => if v.2 ⊆ core v.1 then v.2 else ∅
  let y : U × Finset Party → Finset Party :=
    fun v => if v.2 ⊆ core v.1 then familySpread x v.2 else ∅
  let invMat : Matrix (U × Finset Party) U F :=
    Matrix.of fun v a => if v.1 = a ∧ v.2 ⊆ core a then (-1 : F) ^ v.2.card else 0
  have hmul : disjointnessMatrix F x φ * invMat = (1 : Matrix U U F) := by
    ext u a
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp only [disjointnessMatrix, invMat, Matrix.of_apply]
    rw [Finset.sum_eq_single a
          (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h])
          (fun h => absurd (Finset.mem_univ _) h),
        show (∑ T : Finset Party,
            (if Disjoint (x u) (φ (a, T)) then (1 : F) else 0) *
              if a = a ∧ T ⊆ core a then (-1 : F) ^ T.card else 0) =
            ∑ T ∈ (core a \ x u).powerset, (-1 : F) ^ T.card by
          rw [show (core a \ x u).powerset =
                univ.filter (fun T => Disjoint (x u) T ∧ T ⊆ core a) from
                Finset.ext fun T => by
                  simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.subset_sdiff, disjoint_comm, and_comm],
              Finset.sum_filter]
          exact Finset.sum_congr rfl fun T _ => by
            by_cases hT : T ⊆ core a <;> by_cases hd : Disjoint (x u) T <;> simp [φ, hT, hd],
        show (∑ T ∈ (core a \ x u).powerset, (-1 : F) ^ T.card) =
            ∏ _ ∈ core a \ x u, ((-1 : F) + 1) by
          simpa using (Finset.prod_add (fun _ => (-1 : F)) (fun _ => (1 : F)) (core a \ x u)).symm,
        neg_add_cancel, Finset.prod_const, zero_pow_eq]
    simp only [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset,
      show core a ⊆ x u ↔ u = a from ⟨hsa.core_unique a u, fun h => h ▸ hsa.core_subset a⟩]
  refine ((Matrix.rank_one (n := U) (R := F)).symm.trans_le <|
    hmul ▸ (disjointnessMatrix F x φ).rank_mul_le_left invMat).trans
    (rank_disjointnessMatrix_le_size P x y φ hacc (fun v => ?_) (fun v => ?_))
  · by_cases h : v.2 ⊆ core v.1
    · simpa [y, h] using hrej v.1 v.2 h
    · simpa [y, h] using P.not_accepts_empty
  · by_cases h : v.2 ⊆ core v.1
    · simp [φ, y, h]
    · simp only [φ, y, h, ↓reduceIte, familySpread, Finset.disjoint_empty_right, sdiff_empty]
      exact Finset.biUnion_subset.mpr fun _ _ => Subset.rfl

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
  have huniv : P.Accepts univ := (hcomp univ).mpr <| decide_eq_true fun u => by
    obtain ⟨p, hp⟩ : (x u).Nonempty := Finset.ne_empty_iff_nonempty.mp fun he =>
      hsa.spread_avoids u ∅ (Finset.empty_subset _) u (by simp [he])
    exact Finset.not_disjoint_iff.mpr ⟨p, Finset.mem_univ p, hp⟩
  obtain ⟨P_dual, _, hsize, hdual⟩ := exists_dual_monotoneSpanProgram P huniv
  rw [← hsize]
  refine card_le_size_of_computes_mintermAccessFn P_dual hsa fun s => ?_
  simp only [hdual, hcomp, hittingAccessFn, mintermAccessFn, decide_eq_true_eq,
    Finset.disjoint_left, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.subset_iff,
    not_forall, not_not, not_exists]
  exact exists_congr fun u => forall_congr' fun _ => not_imp_not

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

private theorem isSelfAvoidingFamily_neighborhoodMinterm {L R : Type*} [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] {G : L → R → Bool} {k : ℕ} (hk : 1 ≤ k)
    (hshat : IsBipartiteShattering G k k) :
    IsSelfAvoidingFamily
      (fun A : {S : Finset L // S.card = k} => neighborhoodMinterm G A.val)
      (fun A : {S : Finset L // S.card = k} => A.val.map Function.Embedding.inl) where
  core_subset _ := Finset.subset_union_left
  core_unique A A' hsub := Subtype.ext <|
    (Finset.eq_of_subset_of_card_le
      (fun a ha => by simpa [neighborhoodMinterm] using hsub (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
      (by rw [A.property, A'.property])).symm
  spread_avoids A T hT B hB := by
    let T₀ : Finset L := univ.filter fun a : L => (Sum.inl a : L ⊕ R) ∈ T
    have hT_eq : T = T₀.map Function.Embedding.inl := Finset.ext fun x => by
      rcases x with a | r
      · simp [T₀]
      · simp [show Sum.inr r ∉ T from fun hr => by simpa using Finset.mem_map.mp (hT hr)]
    by_cases hT₀_emp : T₀ = ∅
    · obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (B.property ▸ hk))
      simpa [hT_eq, hT₀_emp, familySpread] using
        hB (show Sum.inl b ∈ neighborhoodMinterm G B.val by simp [neighborhoodMinterm, hb])
    · have hT₀_sub : T₀ ⊆ A.val := fun a ha => by simpa using hT (Finset.mem_filter.mp ha).2
      have hdisj : Disjoint B.val T₀ := Finset.disjoint_left.mpr fun b hb hbT₀ =>
        (Finset.mem_sdiff.mp
          (hB (show Sum.inl b ∈ neighborhoodMinterm G B.val by simp [neighborhoodMinterm, hb]))).2
          (Finset.mem_filter.mp hbT₀).2
      obtain ⟨r, hrB, hrT₀⟩ := hshat B.val T₀ B.property (Finset.ne_empty_iff_nonempty.mp hT₀_emp)
        ((Finset.card_le_card hT₀_sub).trans A.property.le) hdisj
      rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp <|
        hB (show Sum.inr r ∈ neighborhoodMinterm G B.val by
          simpa [neighborhoodMinterm] using hrB)).1 with ⟨C, _, hC⟩
      have hndC : ¬ Disjoint (neighborhoodMinterm G C.val) T := fun hd => by simp [hd] at hC
      rw [ite_eq_right hndC] at hC
      rcases Finset.not_disjoint_iff.mp hndC with ⟨_, hpC, hpT⟩
      rcases Finset.mem_map.mp (hT_eq ▸ hpT) with ⟨a, haT₀, rfl⟩
      exact Bool.false_ne_true <| (hrT₀ a haT₀).symm.trans <|
        (by simpa [neighborhoodMinterm] using hC : ∀ a ∈ C.val, G a r = true) a
          (by simpa [neighborhoodMinterm] using hpC)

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
  have hshat : IsBipartiteShattering (rsShatteringGraph p k) k k := by
    intro B T hB ⟨a₀, ha₀⟩ hT_le hdisj
    let badPair (q : (Fin (k + 1) → ZMod p) × (Fin (k + 1) → ZMod p)) : Finset (ZMod p) :=
      univ.filter fun x : ZMod p => (Polynomial.ofFn (k + 1) (q.1 - q.2)).eval x = 0
    have hbad_lt : ((B ×ˢ T).biUnion badPair).card < (univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      calc ((B ×ˢ T).biUnion badPair).card
          ≤ ∑ q ∈ B ×ˢ T, (badPair q).card := Finset.card_biUnion_le
        _ ≤ (B ×ˢ T).card * k := Finset.sum_le_card_nsmul (B ×ˢ T) (fun q => (badPair q).card) k
            fun ⟨b, a⟩ hmem => by
              rcases Finset.mem_product.mp hmem with ⟨hb, ha⟩
              have hpoly_ne : Polynomial.ofFn (k + 1) (b - a) ≠ 0 := fun h0 =>
                Finset.disjoint_left.mp hdisj hb <|
                  (sub_eq_zero.mp (Polynomial.injective_ofFn (k + 1)
                    (h0.trans (Polynomial.ofFn_zero (k + 1)).symm))) ▸ ha
              exact (Polynomial.card_filter_eval_eq_zero_le hpoly_ne univ).trans
                (Nat.lt_succ_iff.mp (Polynomial.ofFn_natDegree_lt (Nat.succ_pos k) (b - a)))
        _ ≤ k ^ 3 := by
            rw [Finset.card_product, hB, pow_succ, pow_two]
            gcongr
        _ < p := hp
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    have hx₀_sep : ∀ b ∈ B, ∀ a ∈ T,
        (Polynomial.ofFn (k + 1) b).eval x₀ ≠ (Polynomial.ofFn (k + 1) a).eval x₀ :=
      fun b hb a ha hEq => hx₀ <| Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_product.mpr ⟨hb, ha⟩,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ x₀, by rw [map_sub, Polynomial.eval_sub, hEq, sub_self]⟩⟩
    have heval (g : Fin (k + 1) → ZMod p) :
        (Polynomial.ofFn (k + 1) g).eval x₀ = ∑ d : Fin (k + 1), g d * x₀ ^ d.val := by
      simp only [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
        Polynomial.eval_monomial]
    let eT : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
    let pick (j : Fin k) : Fin (k + 1) → ZMod p :=
      if hj : j.val < T.card then (eT.symm ⟨j.val, hj⟩).val else a₀
    refine ⟨(x₀, fun j => (Polynomial.ofFn (k + 1) (pick j)).eval x₀),
      fun b hb => ?_, fun a ha => ?_⟩
    · simp only [rsShatteringGraph, ← heval, decide_eq_true_eq]
      exact fun j => hx₀_sep b hb (pick j)
        (by by_cases hj : j.val < T.card <;> simp [pick, hj, ha₀])
    · simp only [rsShatteringGraph, ← heval, decide_eq_false_iff_not, not_forall, not_ne_iff]
      exact ⟨⟨(eT ⟨a, ha⟩).val, (eT ⟨a, ha⟩).isLt.trans_le hT_le⟩, by simp [pick]⟩
  refine ⟨by simp [RSParty, pow_succ', two_mul], hshat, fun P hcomp => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.choose_zero_right]
    by_contra hlt
    exact P.not_accepts_of_exists_nullVector P.target P.target_zero
      (fun i _ => funext fun r => Fin.elim0 <| r.cast <|
        (Finset.sum_eq_zero_iff.mp (by omega : P.size = 0)) i (Finset.mem_univ i))
      ((hcomp univ).mpr (decide_eq_true ⟨⟨∅, Finset.card_empty⟩, Finset.subset_univ _⟩))
  · simpa using choose_le_size_of_isBipartiteShattering hk hshat P (Or.inl hcomp)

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
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set M : ℕ := p ^ (k + 1)
  have hM_pos : 0 < M := pow_pos (by omega) _
  have hkM : k ≤ M := (Nat.le_self_pow (by decide : 3 ≠ 0) k).trans <| hp.le.trans <|
    by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ k + 1)
  have hkk_lt : k ^ k * 2 ^ d < M := by
    rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk2
    · simp only [show d = 0 by omega, pow_zero, one_pow, mul_one, M]
      exact one_lt_pow₀ (by omega : 1 < p) (by omega)
    · calc k ^ k * 2 ^ d
          ≤ k ^ k * k ^ k := Nat.mul_le_mul_left _
            ((Nat.pow_le_pow_left hk2 d).trans (Nat.pow_le_pow_right (by omega) (by omega)))
        _ = k ^ (2 * k) := by rw [← pow_add, two_mul]
        _ ≤ (k ^ 3) ^ k := by
            simpa only [← pow_mul] using
              Nat.pow_le_pow_right (by omega : 0 < k) (by omega : 2 * k ≤ 3 * k)
        _ < p ^ k := Nat.pow_lt_pow_left hp (by omega)
        _ ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  refine (Nat.lt_of_mul_lt_mul_left (a := k ^ k) ?_).trans_le (hmsp P hcomp)
  calc k ^ k * (2 * M) ^ d = (k ^ k * 2 ^ d) * M ^ d := by rw [mul_pow, mul_assoc]
    _ < M ^ (k - d) * M ^ d := Nat.mul_lt_mul_of_lt_of_le
        (hkk_lt.trans_le (by
          simpa only [pow_one] using Nat.pow_le_pow_right hM_pos (by omega : 1 ≤ k - d)))
        le_rfl (pow_pos hM_pos d)
    _ = M ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega : d ≤ k)]
    _ ≤ k ^ k * M.choose k := by
        simpa [Nat.choose_self, Nat.mul_comm] using Nat.choose_mul_pow_le hkM k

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
    ⟨r - 1, fun _ => 1, fun i => Matrix.of fun _ j => A (perm k j) i⟩
  let P := andFin hr basisMSP
  refine ⟨P, fun i => by simp [P, andFin_rowDim, basisMSP],
    by simp [size, P, andFin_rowDim, basisMSP, mul_comm], fun s => ?_⟩
  rw [andFin_accepts_iff]
  have hbasis (k : Fin r) : (basisMSP k).Accepts s ↔
      Pi.single k (1 : F) ∈
        Submodule.span F (Set.range fun i : s => fun j : Fin r => A j i.val) := by
    have hperm0 : perm k 0 = k := Equiv.swap_apply_left (e 0) k
    rw [(basisMSP k).accepts_iff_exists_vecMul, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun ⟨w, hw⟩ => ⟨fun i => w i 0, funext fun j => ?_⟩,
      fun ⟨c, hc⟩ => ⟨fun i _ => c i, funext fun j => ?_⟩⟩
    · simpa [basisMSP, target, Matrix.vecMul, dotProduct, Pi.single_apply,
        Equiv.symm_apply_eq, hperm0] using congrFun hw ((perm k).symm j)
    · have hEq : perm k j = k ↔ j = 0 := by
        simpa [hperm0] using (perm k).injective.eq_iff (a := j) (b := 0)
      simpa [basisMSP, target, Matrix.vecMul, dotProduct, Pi.single_apply, hEq] using
        congrFun hc (perm k j)
  simp_rw [hbasis]
  exact ⟨fun hall => eq_top_iff.mpr fun y _ => pi_eq_sum_univ' y ▸
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (y k) (hall k),
    fun htop k => htop ▸ Submodule.mem_top⟩

/-- Global undirected graph connectedness on `Fin m` using edge set `s`. -/
@[expose] def IsConnectedEdgeSet {m : ℕ} (hm : 2 ≤ m)
    (s : Finset (BitString.Graph.Edge m)) : Prop :=
  ∀ u : Fin m, Relation.ReflTransGen
    (fun a b : Fin m => ∃ e ∈ s, e.val = s(a, b))
    ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ u

private def reducedVertexVec (F : Type*) [Ring F] {m : ℕ} (u : Fin m) : Fin (m - 1) → F :=
  fun j => if u.val = j.val + 1 then 1 else 0

private theorem reducedVertexVec_zero (F : Type*) [Ring F] {m : ℕ} (hm : 2 ≤ m) :
    reducedVertexVec F (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ : Fin m) = 0 :=
  funext fun j => by simp [reducedVertexVec]

private theorem reducedVertexVec_succ (F : Type*) [Ring F] {m : ℕ} (j : Fin (m - 1)) :
    reducedVertexVec F (⟨j.val + 1, by omega⟩ : Fin m) = Pi.single j 1 :=
  funext fun j' => by
    by_cases hjj : j' = j
    · simp [reducedVertexVec, hjj]
    · simp [reducedVertexVec, hjj, show j.val ≠ j'.val from fun h => hjj (Fin.ext h).symm]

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
    let cutVec : Fin (m - 1) → F := fun j =>
      if Relation.ReflTransGen adj v0 ⟨j.val + 1, by omega⟩ then 0 else 1
    have hdot_v (w : Fin m) :
        dotProduct (reducedVertexVec F w) cutVec =
          if Relation.ReflTransGen adj v0 w then 0 else 1 := by
      by_cases hw0 : w.val = 0
      · rw [show w = v0 from Fin.ext hw0, reducedVertexVec_zero F hm, zero_dotProduct]
        simp [Relation.ReflTransGen.refl]
      · rw [show w = ⟨(⟨w.val - 1, by omega⟩ : Fin (m - 1)).val + 1, by omega⟩ from
            Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hw0)).symm,
          reducedVertexVec_succ, single_one_dotProduct]
    have hdot := ForMathlib.dotProduct_eq_zero_of_mem_span_left
      (Set.forall_mem_range.2 fun e : s => by
        have hout := Quot.out_eq e.val.val
        have hiff : Relation.ReflTransGen adj v0 e.val.val.out.2 ↔
            Relation.ReflTransGen adj v0 e.val.val.out.1 :=
          ⟨fun h2 => h2.tail ⟨e.val, e.property, hout.symm.trans Sym2.eq_swap⟩,
           fun h1 => h1.tail ⟨e.val, e.property, hout.symm⟩⟩
        exact show dotProduct (reducedVertexVec F e.val.val.out.2 -
            reducedVertexVec F e.val.val.out.1) cutVec = 0 by
          simp [sub_dotProduct, hdot_v, hiff])
      (htop ▸ (Submodule.mem_top : reducedVertexVec F u ∈ ⊤))
    rw [hdot_v u, ite_eq_right hnot] at hdot
    exact one_ne_zero hdot
  · intro hconn
    have hreach : ∀ u : Fin m, Relation.ReflTransGen adj v0 u → reducedVertexVec F u ∈ colSpan := by
      intro u hpath
      induction hpath with
      | refl => exact (reducedVertexVec_zero F hm).symm ▸ Submodule.zero_mem _
      | @tail a b _ hadj ih =>
        rcases hadj with ⟨e, hes, he_eq⟩
        have hgen : reducedVertexVec F e.val.out.2 - reducedVertexVec F e.val.out.1 ∈ colSpan :=
          Submodule.subset_span ⟨⟨e, hes⟩, rfl⟩
        have hout : s(e.val.out.1, e.val.out.2) = s(a, b) := (Quot.out_eq e.val).trans he_eq
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hgen
          simpa only [sub_add_cancel] using Submodule.add_mem colSpan hgen ih
        · rw [h1, h2] at hgen
          simpa only [sub_sub_cancel] using Submodule.sub_mem colSpan ih hgen
    exact eq_top_iff.mpr fun y _ => pi_eq_sum_univ' y ▸ Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (y j) <|
        reducedVertexVec_succ F j ▸ hreach ⟨j.val + 1, by omega⟩ (hconn _)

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
    doubleStarHub hm b ≠ doubleStarLeaf i := fun hEq => by
  have := congrArg Fin.val hEq
  cases b <;> simp only [doubleStarHub, doubleStarLeaf, Bool.false_eq_true, ↓reduceIte] at this <;>
    omega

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
  ext i
  let probe : BitString.Graph.Edge m := BitString.Graph.edge (doubleStarHub_ne_leaf hm true i)
  have hprobe (b : Fin (m - 2) → Bool) : probe ∈ doubleStarTree hm b ↔ b i = true := by
    simp only [doubleStarTree, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hbi => Or.inr ⟨i, Subtype.ext (by simp [doubleStarLeafEdge, probe,
      BitString.Graph.edge, hbi])⟩⟩
    rintro (h01 | ⟨j, hj⟩)
    · have hs := congrArg Subtype.val h01
      simp only [probe, doubleStarRootEdge, BitString.Graph.edge, doubleStarHub, doubleStarLeaf,
        ↓reduceIte, Sym2.eq_iff, Fin.ext_iff] at hs
      omega
    · have hs := congrArg Subtype.val hj
      simp only [doubleStarLeafEdge, probe, BitString.Graph.edge, doubleStarHub, doubleStarLeaf,
        ↓reduceIte, Sym2.eq_iff, Fin.ext_iff] at hs
      cases hb : b j <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      · omega
      · have hji : j = i := Fin.ext (by omega)
        exact hji ▸ hb
  exact Bool.eq_iff_iff.mpr ((hprobe b₁).symm.trans (hEq ▸ hprobe b₂))

private theorem isConnectedEdgeSet_doubleStarTree {m : ℕ} (hm : 2 ≤ m)
    (b : Fin (m - 2) → Bool) : IsConnectedEdgeSet hm (doubleStarTree hm b) := by
  have h01 : Relation.ReflTransGen
      (fun x y : Fin m => ∃ e ∈ doubleStarTree hm b, e.val = s(x, y))
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩ ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm⟩ :=
    .single ⟨doubleStarRootEdge hm, Finset.mem_insert_self _ _, rfl⟩
  intro u
  by_cases hu0 : u.val = 0
  · exact (Fin.ext hu0 : u = ⟨0, _⟩) ▸ .refl
  · by_cases hu1 : u.val = 1
    · exact (Fin.ext hu1 : u = ⟨1, _⟩) ▸ h01
    · let i : Fin (m - 2) := ⟨u.val - 2, by omega⟩
      have hstep : ∃ e ∈ doubleStarTree hm b, e.val = s(doubleStarHub hm (b i), u) :=
        ⟨doubleStarLeafEdge hm b i,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
          congrArg (s(doubleStarHub hm (b i), ·)) (Fin.ext (Nat.sub_add_cancel (by omega)))⟩
      cases hbi : b i
      · exact .single (by simpa [doubleStarHub, hbi] using hstep)
      · exact h01.tail (by simpa [doubleStarHub, hbi] using hstep)

/-- `2 ^ (m - 2)` minimal connected spanning trees of `K_m` (`m ≥ 2`), separating exponential
minterm count from the polynomial `(m - 1) * C(m, 2)` MSP size of global connectedness
(`exists_graphConnected_monotoneSpanProgram`). -/
theorem exists_exp_minimal_connectedEdgeSets {m : ℕ} (hm : 2 ≤ m) :
    ∃ M : Finset (Finset (BitString.Graph.Edge m)),
      M.card = 2 ^ (m - 2) ∧
      ∀ s ∈ M, IsConnectedEdgeSet hm s ∧
        ∀ t : Finset (BitString.Graph.Edge m), t ⊂ s → ¬ IsConnectedEdgeSet hm t := by
  classical
  refine ⟨univ.image (doubleStarTree hm),
    by simp [Finset.card_image_of_injective _ (doubleStarTree_injective hm)], fun s hs => ?_⟩
  rcases Finset.mem_image.mp hs with ⟨b, _, rfl⟩
  refine ⟨isConnectedEdgeSet_doubleStarTree hm b, fun t hts hconn_t => ?_⟩
  have h1 := finrank_span_le_card (R := ZMod 2)
    (Set.range fun e : t => fun j : Fin (m - 1) => graphIncMat (ZMod 2) j e.val)
  rw [(colSpan_graphIncMat_eq_top_iff (ZMod 2) hm t).mpr hconn_t, finrank_top,
    Module.finrank_fin_fun, Set.toFinset_range] at h1
  have hcard_ge : m - 1 ≤ t.card := h1.trans (Finset.card_image_le.trans_eq (by simp))
  have htree_le : (doubleStarTree hm b).card ≤ (univ : Finset (Fin (m - 2))).card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have := Finset.card_lt_card hts
  simp only [Finset.card_univ, Fintype.card_fin] at htree_le
  omega

end Cslib.Circuits.MonotoneSpanProgram
