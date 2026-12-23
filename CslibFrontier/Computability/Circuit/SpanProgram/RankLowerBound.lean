/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SpanProgram.Composition
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Circuit.STConnectivity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Monotone.STConnectivity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.SumRing

/-!
# Monotone Span Program Rank Lower Bounds, Connectivity Separation, and Submodular Rank Ceiling

This module develops linear-algebraic lower-bound tools, formula compilation, an undirected
connectivity separation, and a submodular matrix-rank upper bound for monotone span programs
(`Cslib.Circuits.MonotoneSpanProgram`, [BonehShoup2023]; [Jukna2012]):

1. **Rank-partition characterization and Hadamard-rank criterion** (after Gál [Gal2001];
   [Jukna2012]):
   - A monotone span program `P` of size `P.size = ∑ i, P.rowDim i` induces a decomposition
     `∑ i, R i = J` of the all-ones matrix on accepted × rejected inputs with
     `supp (R i) ⊆ {(u, v) | i ∈ x u ∧ i ∉ y v}` and `(R i).rank ≤ P.rowDim i`
     (`exists_gal_partition`).
   - Conversely, any such partition for a predicate `f` with `¬ f ∅` compiles into a
     `MonotoneSpanProgram` computing `f` of size at most `∑ i, (R i).rank` over every field `F`
     (`exists_monotoneSpanProgram_of_gal_partition`).
   - Taking Hadamard products (`Cslib.ForMathlib.Matrix.rank_hadamard_le`) with an arbitrary matrix
     `A` yields the lower-bound criterion
     `A.rank ≤ ∑ i, P.rowDim i * (posWitnessSlice x y A i).rank`
     (`rank_le_sum_rowDim_mul_rank_posWitnessSlice`,
     `rank_le_size_mul_sup_rank_posWitnessSlice`).
2. **Monotone formula simulation (`mFormula ≤ mSP`)** (after Karchmer–Wigderson
   [KarchmerWigderson1993]; [Jukna2012]): using the `singleton`, `or`, and `and`
   combinators from `CslibFrontier.Computability.Circuit.SpanProgram.Composition`, every monotone
   formula `φ` with `φ(0^n) = false` compiles over every field `F` to a monotone span program of
   size at most `φ.leafSize` (`exists_monotoneSpanProgram_of_formula`).
3. **Undirected `s`–`t` connectivity (`stConnectivity`) upper bound and super-polynomial separation
   from monotone formulas**:
   - Over every field `F` and distinct vertices `s ≠ t` of `Fin n`, undirected `s`–`t`
     connectivity `Cslib.BitString.Graph.stConnectivity s t` admits an incidence monotone span
     program of size `edgeCount n = n.choose 2` (`exists_monotoneSpanProgram_stConnectivity`).
   - Combined with `Cslib.Circuits.Monotone.two_pow_le_leafSize_of_computes_stConnectivity`
     ([KarchmerWigderson1990]), this separates polynomial-size monotone span programs from
     super-polynomial `N ^ (Ω(log N))` monotone formula leaf size on
     `BitString.Graph.stConnectivity` (`exists_stConnectivity_msp_and_formula_lower_bound`).
4. **Submodular complexity measure ceiling and non-monotone `4 N` witness-rank upper bound** (after
   Razborov [Razborov1990], [Razborov1992Submodular]; [Jukna2012]):
   - Every `ℕ`-valued submodular measure `μ : (Finset Party → Bool) → ℕ` vanishing on constants
     satisfies `μ f ≤ 2 * ∑ i, (μ (lit⁺ i) + μ (lit⁻ i))` (`submodular_le_two_mul_sum_literals`,
     an `ℕ`-valued variant without literal normalization), proved via averaging over uniform
     Boolean functions on subsets `S ⊆ Party` and XOR-bijection on the symmetrized measure
     `g ↦ μ g + μ (fun s => !g s)`.
   - For any matrix `A : Matrix U V F`, the witness-matrix rank `g ↦ (witnessMatrix x y A g).rank`
     is submodular (`rank_witnessMatrix_submodular`, via row/column-space submodularity and the
     Frobenius corner rank inequality), vanishing on constants and agreeing with `A.rank` on any
     separator of disjoint `x, y`.
   - Combining the two yields
     `A.rank ≤ 2 * ∑ i, ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank)`
     (`rank_le_two_mul_sum_pos_add_neg_witnessSlice`) and
     `A.rank ≤ 4 * Fintype.card Party * max_{i, b} rank`
     (`rank_le_four_mul_card_mul_sup_witnessSlice`). These theorems prove the upper bound on the
     two-sided rank ratio; the matching lower-bound role for non-monotone span programs and
     De Morgan formulas is outside the scope of this module.

## Scope

This module formalizes the rank-partition characterization and Hadamard-rank criterion, monotone
formula simulation, undirected `stConnectivity` monotone span program and separation from
`two_pow_le_leafSize_of_computes_stConnectivity`, an `ℕ`-valued submodular complexity measure
ceiling, and the `4 N` upper bound on the two-sided witness-matrix rank ratio directly on
`Cslib.Circuits.MonotoneSpanProgram`, `Cslib.Circuits.Formula`, and
`Cslib.BitString.Graph.stConnectivity`. Exponential lower bounds for explicit monotone span
program families and the non-monotone formula/span-program lower-bound half of the two-sided rank
ratio are outside the scope of this module.

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.witnessMatrix`: witness matrix for a Boolean predicate `g`,
  retaining `(u, v)` with `g (x u) = true ∧ g (y v) = false`.
* `Cslib.Circuits.MonotoneSpanProgram.posWitnessSlice`,
  `Cslib.Circuits.MonotoneSpanProgram.negWitnessSlice`: positive (`i ∈ x u ∧ i ∉ y v`) and
  negative (`i ∉ x u ∧ i ∈ y v`) witness slices, defined as `witnessMatrix` at positive and
  negative literal predicates.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.exists_gal_partition`,
  `Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_of_gal_partition`: two-way
  rank-partition characterization of monotone span programs (after Gál [Gal2001]).
* `Cslib.Circuits.MonotoneSpanProgram.rank_le_sum_rowDim_mul_rank_posWitnessSlice`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_le_size_mul_sup_rank_posWitnessSlice`: Hadamard-rank
  lower-bound criterion (after Gál [Gal2001]).
* `Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_of_formula`: every monotone
  formula rejecting the all-false input compiles to a monotone span program of size at most its
  leaf size (after Karchmer–Wigderson [KarchmerWigderson1993]).
* `Cslib.Circuits.MonotoneSpanProgram.exists_monotoneSpanProgram_stConnectivity`,
  `Cslib.Circuits.MonotoneSpanProgram.exists_stConnectivity_msp_and_formula_lower_bound`:
  `edgeCount n`-row monotone span program for `BitString.Graph.stConnectivity s t` over every
  field, paired with `two_pow_le_leafSize_of_computes_stConnectivity` ([KarchmerWigderson1990]).
* `Cslib.Circuits.MonotoneSpanProgram.submodular_le_two_mul_sum_literals`: `ℕ`-valued submodular
  complexity measure ceiling (after Razborov [Razborov1992Submodular]).
* `Cslib.Circuits.MonotoneSpanProgram.rank_witnessMatrix_submodular`: submodularity of the
  witness-matrix rank measure (after Razborov [Razborov1990]).
* `Cslib.Circuits.MonotoneSpanProgram.rank_le_two_mul_sum_pos_add_neg_witnessSlice`,
  `Cslib.Circuits.MonotoneSpanProgram.rank_le_four_mul_card_mul_sup_witnessSlice`: `4 N` upper
  bound on the two-sided witness-matrix rank ratio (after Razborov [Razborov1990],
  [Razborov1992Submodular]).

## References

* [BonehShoup2023] Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, v0.6.
* [Gal2001] Anna Gál, *A Characterization of Span Program Size and Improved Lower Bounds for
  Monotone Span Programs*, Computational Complexity 10(4), 2001.
* [Jukna2012] Stasys Jukna, *Boolean Function Complexity: Advances and Frontiers*.
* [KarchmerWigderson1990] Mauricio Karchmer and Avi Wigderson, *Monotone circuits for connectivity
  require super-logarithmic depth*, SIAM J. Discrete Math. 3(2), 1990.
* [KarchmerWigderson1993] Mauricio Karchmer and Avi Wigderson, *On Span Programs*, Structures 1993.
* [Razborov1990] Alexander A. Razborov, *Applications of Matrix Methods to the Theory of Lower
  Bounds in Computational Complexity*, Combinatorica 10(1), 1990.
* [Razborov1992Submodular] Alexander A. Razborov, *On Submodular Complexity Measures*, LMS Lecture
  Note Series 169, 1992.
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

/-! ### Witness matrices and slices -/

/-- The witness matrix of a Boolean predicate `g : Finset Party → Bool` on `A : Matrix U V F`:
retains `(u, v)` when `g (x u) = true` and `g (y v) = false`, and zeros all other entries. -/
@[expose] def witnessMatrix {F Party U V : Type*} [Zero F]
    (x : U → Finset Party) (y : V → Finset Party) (A : Matrix U V F)
    (g : Finset Party → Bool) : Matrix U V F :=
  Matrix.of fun u v => if g (x u) = true ∧ g (y v) = false then A u v else 0

/-- The `i`-th monotone (positive) witness slice of `A : Matrix U V F`: `witnessMatrix` at the
positive literal `s ↦ decide (i ∈ s)` (retaining entries with `i ∈ x u` and `i ∉ y v`). -/
@[expose] def posWitnessSlice {F Party U V : Type*} [Zero F] [DecidableEq Party]
    (x : U → Finset Party) (y : V → Finset Party) (A : Matrix U V F) (i : Party) :
    Matrix U V F :=
  witnessMatrix x y A fun s => decide (i ∈ s)

/-- The `i`-th negative witness slice of `A : Matrix U V F`: `witnessMatrix` at the negative
literal `s ↦ !decide (i ∈ s)` (retaining entries with `i ∉ x u` and `i ∈ y v`). -/
@[expose] def negWitnessSlice {F Party U V : Type*} [Zero F] [DecidableEq Party]
    (x : U → Finset Party) (y : V → Finset Party) (A : Matrix U V F) (i : Party) :
    Matrix U V F :=
  witnessMatrix x y A fun s => !decide (i ∈ s)

/-! ### Section 1: Rank-partition characterization and Hadamard-rank criterion -/

section GalRank

variable {F Party U V : Type*} [Field F]

/-- **Rank-partition theorem (forward direction)** (after Gál [Gal2001]; [Jukna2012]):
any monotone span program `P` induces a decomposition `∑ i, R i = J` of the all-ones matrix on
accepted × rejected coalitions with `supp (R i) ⊆ {(u, v) | i ∈ x u ∧ i ∉ y v}` and
`(R i).rank ≤ P.rowDim i`. -/
theorem exists_gal_partition [Fintype Party] [Finite V]
    (P : MonotoneSpanProgram F Party)
    (x : U → Finset Party) (y : V → Finset Party)
    (hx : ∀ u, P.Accepts (x u)) (hy : ∀ v, ¬ P.Accepts (y v)) :
    ∃ R : Party → Matrix U V F,
      (∀ i u v, R i u v ≠ 0 → i ∈ x u ∧ i ∉ y v) ∧
      (∀ i, (R i).rank ≤ P.rowDim i) ∧
      (∑ i : Party, R i = Matrix.of fun _ _ => (1 : F)) := by
  classical
  cases nonempty_fintype V
  choose w hw using fun u => (P.accepts_iff_exists_vecMul (x u)).mp (hx u)
  choose kv hkv0 hkv_null using fun v => P.exists_nullVector_of_not_accepts (hy v)
  let W : (i : Party) → Matrix U (Fin (P.rowDim i)) F := fun i =>
    Matrix.of fun u r => if hi : i ∈ x u then w u ⟨i, hi⟩ r else 0
  let Z : (i : Party) → Matrix (Fin (P.rowDim i)) V F := fun i =>
    Matrix.of fun r v => Matrix.mulVec (P.matrix i) (kv v) r
  refine ⟨fun i => W i * Z i, fun i u v hne => by_contra fun hnot => hne ?_,
    fun i => (Matrix.rank_mul_le_right _ _).trans
      ((Z i).rank_le_card_height.trans_eq (Fintype.card_fin _)), ?_⟩
  · simp only [Matrix.mul_apply, Matrix.of_apply, W, Z]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hiu : i ∈ x u
    · simp [hkv_null v i (by tauto)]
    · simp [hiu]
  · ext u v
    rw [Matrix.sum_apply, Matrix.of_apply,
      ← (by rw [target, single_one_dotProduct, hkv0 v] : dotProduct P.target (kv v) = 1),
      ← hw u, sum_dotProduct,
      ← Finset.sum_subset (Finset.subset_univ (x u)) fun i _ hi => by
        simp [Matrix.mul_apply, W, hi],
      ← Finset.sum_coe_sort (x u)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, W, Z, i.property, ↓reduceDIte]
    exact Matrix.dotProduct_mulVec (w u i) (P.matrix i.val) (kv v)

/-- **Rank-partition theorem (converse direction)** (after Gál [Gal2001]; [Jukna2012]):
given a decidable predicate `f` on `Finset Party` with `¬ f ∅` and a rank partition `∑ i, R i = J`
supported on `i ∈ u ∧ i ∉ v`, there exists a `MonotoneSpanProgram` over `F` computing `f` of size
at most `∑ i, (R i).rank`. -/
theorem exists_monotoneSpanProgram_of_gal_partition [Fintype Party]
    (f : Finset Party → Prop) (h0 : ¬ f ∅)
    (R : Party → Matrix {s : Finset Party // f s} {t : Finset Party // ¬ f t} F)
    (hsupp : ∀ i u v, R i u v ≠ 0 → i ∈ u.val ∧ i ∉ v.val)
    (hsum : ∑ i : Party, R i = Matrix.of fun _ _ => (1 : F)) :
    ∃ P : MonotoneSpanProgram F Party,
      P.size ≤ ∑ i : Party, (R i).rank ∧ ∀ s : Finset Party, P.Accepts s ↔ f s := by
  classical
  let U := {s : Finset Party // f s}
  let V := {t : Finset Party // ¬ f t}
  let V' := {v : V // v.val ≠ ∅}
  let v₀ : V := ⟨∅, h0⟩
  let e : Fin (Fintype.card V') ≃ V' := (Fintype.equivFin V').symm
  let Rsub (i : Party) := (R i).submatrix (Subtype.val : {u : U // i ∈ u.val} → U)
    (Subtype.val : {v : V // i ∉ v.val} → V)
  choose W Z hWZ using fun i => (Rsub i).exists_eq_mul_rank
  let Mraw (i : Party) (r : Fin (Rsub i).rank) (v : V) : F :=
    if hv : i ∉ v.val then Z i r ⟨v, hv⟩ else 0
  let P : MonotoneSpanProgram F Party :=
    ⟨Fintype.card V', fun i => (Rsub i).rank, fun i => Matrix.of fun r =>
      Fin.cases (Mraw i r v₀) (fun k => Mraw i r (e k).val - Mraw i r v₀)⟩
  refine ⟨P, Finset.sum_le_sum fun i _ => Matrix.rank_submatrix_le_of_finite_width (R i) _ _,
    fun s => ⟨?_, ?_⟩⟩
  · intro hacc
    by_contra hns
    let k := e.symm ⟨⟨s, hns⟩, fun h => P.not_accepts_empty (h ▸ hacc)⟩
    refine P.not_accepts_of_exists_nullVector (Pi.single 0 1 + Pi.single k.succ 1) (by simp)
      (fun i hi => funext fun r => by simp [P, Matrix.mulVec, dotProduct_add, k, Mraw, hi]) hacc
  · intro hs
    rw [P.accepts_iff_exists_vecMul]
    let u : U := ⟨s, hs⟩
    refine ⟨fun i r => W i.val ⟨u, i.property⟩ r, ?_⟩
    have hraw_sum (v : V) :
        ∑ i : s, ∑ r : Fin (Rsub i.val).rank, W i.val ⟨u, i.property⟩ r * Mraw i.val r v = 1 := by
      rw [Finset.sum_congr rfl fun i _ => show
            (∑ r : Fin (Rsub i.val).rank,
              W i.val ⟨u, i.property⟩ r * Mraw i.val r v) = R i.val u v by
            by_cases hv : i.val ∉ v.val
            · simpa [Rsub, Mraw, hv, Matrix.mul_apply] using
                (congrArg (fun M : Matrix _ _ F => M ⟨u, i.property⟩ ⟨v, hv⟩) (hWZ i.val)).symm
            · simp [Mraw, hv, of_not_not fun hne => hv (hsupp i.val u v hne).2],
          Finset.sum_coe_sort s (fun i => R i u v),
          Finset.sum_subset (Finset.subset_univ s) fun i _ hi =>
            of_not_not fun hne => hi (hsupp i u v hne).1,
          ← Matrix.sum_apply, hsum, Matrix.of_apply]
    ext j
    refine Fin.cases (by simpa [P, Matrix.vecMul, dotProduct, target] using hraw_sum v₀)
      (fun k => ?_) j
    simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, P, Matrix.of_apply, Fin.cases_succ,
      mul_sub, Finset.sum_sub_distrib, target, Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
    rw [hraw_sum (e k).val, hraw_sum v₀, sub_self]

/-- **Hadamard-rank lower-bound criterion (weighted form)** (after Gál [Gal2001]; [Jukna2012],
Chapter 8): for every monotone span program `P` accepting every `x u` and rejecting every `y v`,
and every matrix `A : Matrix U V F`,
`A.rank ≤ ∑ i, P.rowDim i * (posWitnessSlice x y A i).rank`. -/
theorem rank_le_sum_rowDim_mul_rank_posWitnessSlice [Fintype Party] [DecidableEq Party] [Finite V]
    (P : MonotoneSpanProgram F Party)
    (x : U → Finset Party) (y : V → Finset Party)
    (hx : ∀ u, P.Accepts (x u)) (hy : ∀ v, ¬ P.Accepts (y v))
    (A : Matrix U V F) :
    A.rank ≤ ∑ i : Party, P.rowDim i * (posWitnessSlice x y A i).rank := by
  cases nonempty_fintype V
  obtain ⟨R, hsupp, hrank, hsum⟩ := P.exists_gal_partition x y hx hy
  have hdecomp : A = ∑ i : Party, Matrix.of fun u v => posWitnessSlice x y A i u v * R i u v := by
    ext u v
    have h1 : (∑ i : Party, posWitnessSlice x y A i u v * R i u v) =
        ∑ i : Party, A u v * R i u v := Finset.sum_congr rfl fun i _ => by
      by_cases hcond : i ∈ x u ∧ i ∉ y v
      · simp [posWitnessSlice, witnessMatrix, hcond]
      · simp [posWitnessSlice, witnessMatrix, hcond, of_not_not (mt (hsupp i u v) hcond)]
    rw [Matrix.sum_apply]
    simpa [← Finset.mul_sum, ← Matrix.sum_apply, hsum] using h1.symm
  conv_lhs => rw [hdecomp]
  exact (Matrix.rank_finset_sum_le Finset.univ _).trans <| Finset.sum_le_sum fun i _ =>
    (Cslib.ForMathlib.Matrix.rank_hadamard_le (posWitnessSlice x y A i) (R i)).trans <|
      (Nat.mul_le_mul_left _ (hrank i)).trans_eq (Nat.mul_comm _ _)

/-- **Hadamard-rank lower-bound criterion (max form)** (after Gál [Gal2001]; [Jukna2012],
Chapter 8): `A.rank ≤ P.size * max_i (posWitnessSlice x y A i).rank`. -/
theorem rank_le_size_mul_sup_rank_posWitnessSlice [Fintype Party] [DecidableEq Party] [Finite V]
    (P : MonotoneSpanProgram F Party)
    (x : U → Finset Party) (y : V → Finset Party)
    (hx : ∀ u, P.Accepts (x u)) (hy : ∀ v, ¬ P.Accepts (y v))
    (A : Matrix U V F) :
    A.rank ≤ P.size * Finset.univ.sup (fun i : Party => (posWitnessSlice x y A i).rank) := by
  rw [size, Finset.sum_mul]
  exact (P.rank_le_sum_rowDim_mul_rank_posWitnessSlice x y hx hy A).trans <|
    Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_left _ (Finset.le_sup (f := fun j => (posWitnessSlice x y A j).rank)
        (Finset.mem_univ i))

end GalRank

/-! ### Section 2: Monotone formula simulation (`mFormula ≤ mSP`) -/

section FormulaSim

variable {F Party : Type*} [Field F]

/-- The size of `P.or Q` is the sum of the sizes of `P` and `Q`. -/
@[simp]
theorem size_or [Fintype Party] (P Q : MonotoneSpanProgram F Party) :
    (P.or Q).size = P.size + Q.size := by
  simp [size, Finset.sum_add_distrib]

/-- The size of `P.and Q` is the sum of the sizes of `P` and `Q`. -/
@[simp]
theorem size_and [Fintype Party] (P Q : MonotoneSpanProgram F Party) :
    (P.and Q).size = P.size + Q.size := by
  simp [size, Finset.sum_add_distrib]

private theorem eval_eq_true_of_eval_false_eq_true {n : ℕ}
    (φ : Formula Monotone.signature n)
    (h0 : φ.eval Monotone.interpretation (fun _ => false) = true) (x : BitString n) :
    φ.eval Monotone.interpretation x = true :=
  Bool.eq_true_of_true_le (h0 ▸ Monotone.monotone_eval φ fun _ => Bool.false_le _)

/-- **Monotone formula simulation (`mFormula ≤ mSP`)** (after Karchmer–Wigderson
[KarchmerWigderson1993]; [Jukna2012]): over every field `F`, any monotone formula `φ`
rejecting the all-false input compiles to a `MonotoneSpanProgram` of size at most `φ.leafSize`. -/
theorem exists_monotoneSpanProgram_of_formula (F : Type*) [Field F] {n : ℕ}
    (φ : Formula Monotone.signature n)
    (h0 : φ.eval Monotone.interpretation (fun _ => false) = false) :
    ∃ P : MonotoneSpanProgram F (Fin n),
      P.size ≤ φ.leafSize ∧
      ∀ x : BitString n,
        P.Accepts (Finset.univ.filter fun i => x i = true) ↔
          φ.eval Monotone.interpretation x = true := by
  induction φ with
  | input i =>
    exact ⟨singleton F i, by simp [size, singleton], fun _ => by simp [singleton_accepts_iff]⟩
  | gate op args ih =>
    cases op with
    | const b =>
      cases b with
      | true => simp [Monotone.interpretation] at h0
      | false =>
        let P : MonotoneSpanProgram F (Fin n) :=
          ⟨0, fun _ => 0, fun _ => Matrix.of fun r _ => Fin.elim0 r⟩
        refine ⟨P, by simp [size, P], fun x => ?_⟩
        simp only [Formula.eval_gate, Monotone.interpretation_const, Bool.false_eq_true, iff_false]
        exact P.not_accepts_of_exists_nullVector (fun _ => 1) rfl fun _ _ => funext fun r => r.elim0
    | or =>
      simp only [Formula.eval_gate, Monotone.interpretation_or, Bool.or_eq_false_iff] at h0
      obtain ⟨P₁, hsz₁, hacc₁⟩ := ih 0 h0.1
      obtain ⟨P₂, hsz₂, hacc₂⟩ := ih 1 h0.2
      exact ⟨P₁.or P₂,
        by simpa only [size_or, Formula.leafSize_gate, Fin.sum_univ_two] using
          Nat.add_le_add hsz₁ hsz₂,
        fun x => by simp [or_accepts_iff, hacc₁, hacc₂, Monotone.interpretation_or]⟩
    | and =>
      cases h00 : (args 0).eval Monotone.interpretation (fun _ => false) <;>
        cases h01 : (args 1).eval Monotone.interpretation (fun _ => false)
      · obtain ⟨P₁, hsz₁, hacc₁⟩ := ih 0 h00
        obtain ⟨P₂, hsz₂, hacc₂⟩ := ih 1 h01
        exact ⟨P₁.and P₂,
          by simpa only [size_and, Formula.leafSize_gate, Fin.sum_univ_two] using
            Nat.add_le_add hsz₁ hsz₂,
          fun x => by simp [and_accepts_iff, hacc₁, hacc₂, Monotone.interpretation_and]⟩
      · obtain ⟨P₁, hsz₁, hacc₁⟩ := ih 0 h00
        exact ⟨P₁,
          by simpa only [Formula.leafSize_gate, Fin.sum_univ_two] using
            hsz₁.trans (Nat.le_add_right _ _),
          fun x => by simp [hacc₁, eval_eq_true_of_eval_false_eq_true _ h01]⟩
      · obtain ⟨P₂, hsz₂, hacc₂⟩ := ih 1 h01
        exact ⟨P₂,
          by simpa only [Formula.leafSize_gate, Fin.sum_univ_two] using
            hsz₂.trans (Nat.le_add_left _ _),
          fun x => by simp [hacc₂, eval_eq_true_of_eval_false_eq_true _ h00]⟩
      · simp [Monotone.interpretation_and, h00, h01] at h0

end FormulaSim

/-! ### Section 3: Undirected `s`–`t` connectivity (`stConnectivity`) span program and separation -/

section STConnectivity

private def EdgeReachable {V E : Type*} (endpoints : E → V × V) (s : Finset E)
    (src tgt : V) : Prop :=
  Relation.ReflTransGen
    (fun a b => ∃ e ∈ s, endpoints e = (a, b) ∨ endpoints e = (b, a)) src tgt

private theorem exists_stcon_msp (F : Type*) [Field F] {V E : Type*} [Finite V] [Fintype E]
    (src tgt : V) (hne : src ≠ tgt) (endpoints : E → V × V) :
    ∃ P : MonotoneSpanProgram F E,
      P.size = Fintype.card E ∧
      ∀ s : Finset E, P.Accepts s ↔ EdgeReachable endpoints s src tgt := by
  classical
  cases nonempty_fintype V
  let V' := {v : V // v ≠ src ∧ v ≠ tgt}
  let e : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let chi (v : V) : Fin (Fintype.card V' + 1) → F :=
    if hs : v = src then Pi.single 0 1
    else if ht : v = tgt then 0
    else Pi.single (e ⟨v, hs, ht⟩).succ 1
  let P : MonotoneSpanProgram F E :=
    ⟨Fintype.card V', fun _ => 1,
      fun ed => Matrix.of fun _ => chi (endpoints ed).1 - chi (endpoints ed).2⟩
  refine ⟨P, by simp [size, P], fun s => ⟨?_, ?_⟩⟩
  · intro hacc
    by_contra hnot
    let nv : Fin (Fintype.card V' + 1) → F :=
      Fin.cases 1 fun k => if EdgeReachable endpoints s src (e.symm k).val then 1 else 0
    have hdot_chi (v : V) :
        dotProduct (chi v) nv = if EdgeReachable endpoints s src v then 1 else 0 := by
      by_cases hs : v = src
      · simp [chi, hs, nv, EdgeReachable, Relation.ReflTransGen.refl]
      · by_cases ht : v = tgt
        · simp [chi, ht, hne.symm, hnot]
        · simp [chi, hs, ht, nv]
    refine P.not_accepts_of_exists_nullVector nv rfl (fun ed hed => funext fun _ => ?_) hacc
    have hiff : EdgeReachable endpoints s src (endpoints ed).1 ↔
        EdgeReachable endpoints s src (endpoints ed).2 :=
      ⟨fun h => h.tail ⟨ed, hed, Or.inl rfl⟩, fun h => h.tail ⟨ed, hed, Or.inr rfl⟩⟩
    exact show dotProduct (chi (endpoints ed).1 - chi (endpoints ed).2) nv = 0 by
      simp [sub_dotProduct, hdot_chi, hiff]
  · intro hreach
    rw [P.accepts_iff_exists_vecMul]
    suffices ∀ v, EdgeReachable endpoints s src v →
        ∃ w : (ed : s) → Fin (P.rowDim ed.val) → F,
          ∑ ed : s, Matrix.vecMul (w ed) (P.matrix ed.val) = chi src - chi v by
      obtain ⟨w, hw⟩ := this tgt hreach
      exact ⟨w, by simpa [target, chi, hne.symm] using hw⟩
    intro v hv
    induction hv with
    | refl => exact ⟨fun _ => 0, by simp [Matrix.zero_vecMul, sub_self]⟩
    | @tail b c _ hstep ih =>
      rcases hstep, ih with ⟨⟨ed, hed, hdir⟩, ⟨w, hw⟩⟩
      obtain ⟨sgn, hsgn⟩ : ∃ sgn : F,
          sgn • (chi (endpoints ed).1 - chi (endpoints ed).2) = chi b - chi c :=
        hdir.elim (fun h => ⟨1, by simp [h]⟩) (fun h => ⟨-1, by simp [h]⟩)
      refine ⟨fun m => w m + fun _ => if m = ⟨ed, hed⟩ then sgn else 0, ?_⟩
      simp only [Matrix.add_vecMul, Finset.sum_add_distrib, hw,
        show (∑ m : s, Matrix.vecMul (fun _ => if m = ⟨ed, hed⟩ then sgn else 0)
            (P.matrix m.val)) =
          sgn • (chi (endpoints ed).1 - chi (endpoints ed).2) from
          funext fun j => by simp [Matrix.vecMul, dotProduct, P], hsgn, sub_add_sub_cancel]

/-- **Incidence monotone span program for undirected `s`–`t` connectivity**
([KarchmerWigderson1993]; [Jukna2012]): over every field `F` and distinct vertices
`s ≠ t` of `Fin n`, `Cslib.BitString.Graph.stConnectivity s t` admits a `MonotoneSpanProgram` of
size `BitString.Graph.edgeCount n` (`= n.choose 2`). -/
theorem exists_monotoneSpanProgram_stConnectivity (F : Type*) [Field F] {n : ℕ}
    {s t : Fin n} (hst : s ≠ t) :
    ∃ P : MonotoneSpanProgram F (Fin (BitString.Graph.edgeCount n)),
      P.size = BitString.Graph.edgeCount n ∧
      ∀ x : BitString (BitString.Graph.edgeCount n),
        P.Accepts (Finset.univ.filter fun i => x i = true) ↔
          BitString.Graph.stConnectivity s t x = true := by
  let endpoints : Fin (BitString.Graph.edgeCount n) → Fin n × Fin n :=
    fun i => ((BitString.Graph.edgeEquiv n).symm i).val.out
  obtain ⟨P, hsz, hacc⟩ := exists_stcon_msp F s t hst endpoints
  refine ⟨P, by simpa using hsz, fun x => ?_⟩
  rw [hacc, BitString.Graph.stConnectivity_eq_true]
  let S : Finset (Fin (BitString.Graph.edgeCount n)) := Finset.univ.filter fun i => x i = true
  have hstep_eq :
      (fun a b => ∃ e ∈ S, endpoints e = (a, b) ∨ endpoints e = (b, a)) =
        (BitString.Graph.graph x).Adj := by
    ext a b
    refine ⟨fun ⟨e, he, hdir⟩ => ?_, fun hab => ?_⟩
    · have hmem : ((BitString.Graph.edgeEquiv n).symm e).val ∈ (BitString.Graph.graph x).edgeSet :=
        (BitString.Graph.mem_edgeSet_graph x _).mpr (by simpa [S] using he)
      have hout : s((endpoints e).1, (endpoints e).2) =
          ((BitString.Graph.edgeEquiv n).symm e).val :=
        Quot.out_eq _
      rw [← SimpleGraph.mem_edgeSet]
      rcases hdir with hdir | hdir <;> simp_all [Sym2.eq_swap]
    · let i := BitString.Graph.edgeEquiv n (BitString.Graph.edge hab.ne)
      have hout : s((endpoints i).1, (endpoints i).2) = s(a, b) :=
        (Quot.out_eq _).trans (by simp only [i, Equiv.symm_apply_apply, BitString.Graph.edge])
      exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (BitString.Graph.graph_adj hab.ne).mp hab⟩,
        (Sym2.eq_iff.mp hout).imp (fun ⟨h1, h2⟩ => Prod.ext h1 h2) (fun ⟨h1, h2⟩ => Prod.ext h1 h2)⟩
  rw [EdgeReachable, hstep_eq]
  exact ⟨fun h => h.rec (SimpleGraph.Reachable.refl s) fun _ hab ih => ih.trans hab.reachable,
    fun ⟨w⟩ => w.rec .refl fun hab _ ih => .head hab ih⟩

/-- **Super-polynomial separation between monotone span programs and monotone formulas on
`stConnectivity`**: over every field `F`, there exist `c > 0` and `N₀` such that for all
`N ≥ N₀` and all distinct vertices `s ≠ t` of `Fin N`, `BitString.Graph.stConnectivity s t` is
computed by a `MonotoneSpanProgram` of size `edgeCount N` (`= N.choose 2`), whereas every monotone
formula computing `BitString.Graph.stConnectivity s t` has at least `N ^ (c * Real.log N)` leaves
([KarchmerWigderson1990], [KarchmerWigderson1993]). -/
theorem exists_stConnectivity_msp_and_formula_lower_bound (F : Type*) [Field F] :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {s t : Fin N}, s ≠ t →
      (∃ P : MonotoneSpanProgram F (Fin (BitString.Graph.edgeCount N)),
        P.size = BitString.Graph.edgeCount N ∧
        ∀ x : BitString (BitString.Graph.edgeCount N),
          P.Accepts (Finset.univ.filter fun i => x i = true) ↔
            BitString.Graph.stConnectivity s t x = true) ∧
      ∀ φ : Formula Monotone.signature (BitString.Graph.edgeCount N),
        φ.Computes Monotone.interpretation (BitString.Graph.stConnectivity s t) →
        (N : ℝ) ^ (c * Real.log (N : ℝ)) ≤ (φ.leafSize : ℝ) := by
  refine ⟨1 / 4096, by norm_num, 2 ^ 102, fun N hN s t hst =>
    ⟨exists_monotoneSpanProgram_stConnectivity F hst, fun φ hφ => ?_⟩⟩
  have hleaf : 2 ^ (Nat.log 2 N ^ 2 / 2 ^ 9 - 9) ≤ φ.leafSize :=
    Monotone.two_pow_le_leafSize_of_computes_stConnectivity hst hφ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos 102) hN
  set k : ℕ := Nat.log 2 N
  have hk_ge : 102 ≤ k := by
    simpa only [Nat.log_pow one_lt_two] using Nat.log_mono_right (b := 2) hN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have hlogN_nonneg : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast le_trans Nat.one_le_two_pow hN)
  have hlogN_le : Real.log N ≤ 2 * (k : ℝ) * Real.log 2 := by
    have : Real.log N ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 1) ▸
      Real.log_le_log hNpos (by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le)
    nlinarith [show ((k + 1 : ℕ) : ℝ) ≤ 2 * k by exact_mod_cast (show k + 1 ≤ 2 * k by omega)]
  have hsq_real : (k : ℝ) ^ 2 ≤ 1024 * ((k ^ 2 / 2 ^ 9 - 9 : ℕ) : ℝ) := by
    have h1 : 10404 ≤ k ^ 2 := by nlinarith
    exact_mod_cast (show k ^ 2 ≤ 1024 * (k ^ 2 / 2 ^ 9 - 9) by omega)
  have hexp_le : Real.log N * ((1 / 4096 : ℝ) * Real.log N) ≤
      ((k ^ 2 / 2 ^ 9 - 9 : ℕ) : ℝ) * Real.log 2 := by
    have : Real.log 2 * Real.log 2 ≤ Real.log 2 := by nlinarith
    have : Real.log N * Real.log N ≤ 4 * (k : ℝ) ^ 2 * Real.log 2 := by
      nlinarith [sq_nonneg (k : ℝ)]
    nlinarith
  rw [Real.rpow_def_of_pos hNpos]
  exact (Real.exp_le_exp.mpr hexp_le).trans <| by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
    exact_mod_cast hleaf

end STConnectivity

/-! ### Section 4: Submodular complexity measure ceiling and `4 N` witness-rank upper bound -/

section RazborovBarrier

section SubmodularRank

private def maskMat {F U V : Type*} [Zero F] (A : Matrix U V F) (R : U → Prop) (C : V → Prop)
    [DecidablePred R] [DecidablePred C] : Matrix U V F :=
  Matrix.of fun u v => if R u ∧ C v then A u v else 0

private theorem maskMat_transpose {F U V : Type*} [Zero F] (A : Matrix U V F)
    (R : U → Prop) (C : V → Prop) [DecidablePred R] [DecidablePred C] :
    (maskMat A R C)ᵀ = maskMat Aᵀ C R := by
  ext v u
  simp [maskMat, and_comm]

variable {F U V : Type*} [Field F] [Finite V]

omit [Finite V] in
private theorem range_maskMat_mulVecLin [Fintype V] (A : Matrix U V F)
    (R : U → Prop) (C : V → Prop) [DecidablePred R] [DecidablePred C] :
    LinearMap.range (maskMat A R C).mulVecLin =
      Submodule.span F ((fun v u => if R u then A u v else 0) '' {v | C v}) := by
  rw [Matrix.range_mulVecLin]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩
    by_cases hv : C v
    · exact Submodule.subset_span ⟨v, hv, funext fun u => by simp [maskMat, hv]⟩
    · rw [show (maskMat A R C).col v = 0 from funext fun u => by simp [maskMat, hv]]
      exact Submodule.zero_mem _
  · rintro _ ⟨v, hv, rfl⟩
    exact Submodule.subset_span ⟨v, funext fun u => by simp [maskMat, Set.mem_ofPred_eq.mp hv]⟩

private theorem rank_maskMat_col_submod (A : Matrix U V F)
    (R : U → Prop) (C₁ C₂ : V → Prop)
    [DecidablePred R] [DecidablePred C₁] [DecidablePred C₂] :
    (maskMat A R fun v => C₁ v ∨ C₂ v).rank + (maskMat A R fun v => C₁ v ∧ C₂ v).rank ≤
      (maskMat A R C₁).rank + (maskMat A R C₂).rank := by
  cases nonempty_fintype V
  let colR (v : V) (u : U) : F := if R u then A u v else 0
  have hrank (C : V → Prop) [DecidablePred C] :
      (maskMat A R C).rank = Module.finrank F (Submodule.span F (colR '' {v | C v})) := by
    rw [← Matrix.finrank_range_mulVecLin, range_maskMat_mulVecLin]
  rw [hrank (fun v => C₁ v ∨ C₂ v), hrank (fun v => C₁ v ∧ C₂ v), hrank C₁, hrank C₂,
    show colR '' {v | C₁ v ∨ C₂ v} = colR '' {v | C₁ v} ∪ colR '' {v | C₂ v} from
      Set.image_union _ _ _, Submodule.span_union]
  set S₁ := Submodule.span F (colR '' {v | C₁ v})
  set S₂ := Submodule.span F (colR '' {v | C₂ v})
  have : Module.Finite F S₁ := Module.Finite.span_of_finite F ((Set.toFinite _).image colR)
  have : Module.Finite F S₂ := Module.Finite.span_of_finite F ((Set.toFinite _).image colR)
  have := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  have := Submodule.finrank_mono
    (le_inf (Submodule.span_mono (Set.image_mono fun _ h => h.1))
      (Submodule.span_mono (Set.image_mono fun _ h => h.2)) :
      Submodule.span F (colR '' {v | C₁ v ∧ C₂ v}) ≤ S₁ ⊓ S₂)
  omega

private theorem rank_maskMat_row_submod [Finite U] (A : Matrix U V F)
    (R₁ R₂ : U → Prop) (C : V → Prop)
    [DecidablePred R₁] [DecidablePred R₂] [DecidablePred C] :
    (maskMat A (fun u => R₁ u ∨ R₂ u) C).rank + (maskMat A (fun u => R₁ u ∧ R₂ u) C).rank ≤
      (maskMat A R₁ C).rank + (maskMat A R₂ C).rank := by
  cases nonempty_fintype U
  simpa only [← maskMat_transpose, Matrix.rank_transpose] using
    rank_maskMat_col_submod Aᵀ C R₁ R₂

/-- Frobenius corner rank inequality for masked submatrices:
if `R' ⊆ R` and `C' ⊆ C`, then `rk(R, C') + rk(R', C) ≤ rk(R, C) + rk(R', C')`. -/
private theorem rank_maskMat_frobenius (A : Matrix U V F)
    {R R' : U → Prop} {C C' : V → Prop}
    [DecidablePred R] [DecidablePred R'] [DecidablePred C] [DecidablePred C']
    (hR : ∀ u, R' u → R u) (hC : ∀ v, C' v → C v) :
    (maskMat A R C').rank + (maskMat A R' C).rank ≤
      (maskMat A R C).rank + (maskMat A R' C').rank := by
  cases nonempty_fintype V
  let ρ : (U → F) →ₗ[F] (U → F) :=
    { toFun := fun w u => if R' u then w u else 0
      map_add' := fun _ _ => funext fun u => by by_cases h : R' u <;> simp [h]
      map_smul' := fun _ _ => funext fun u => by by_cases h : R' u <;> simp [h] }
  have hρ (C₀ : V → Prop) [DecidablePred C₀] :
      ρ.comp (maskMat A R C₀).mulVecLin = (maskMat A R' C₀).mulVecLin := by
    ext v u
    by_cases hu : R' u
    · simp [ρ, Matrix.mulVec, dotProduct, maskMat, hu, hR u hu]
    · simp [ρ, Matrix.mulVec, dotProduct, maskMat, hu]
  let W := LinearMap.range (maskMat A R C).mulVecLin
  let W' := LinearMap.range (maskMat A R C').mulVecLin
  have hW'W : W' ≤ W := by
    simpa only [W, W', range_maskMat_mulVecLin] using Submodule.span_mono (Set.image_mono hC)
  have hker : Module.finrank F (LinearMap.ker (ρ.domRestrict W')) ≤
      Module.finrank F (LinearMap.ker (ρ.domRestrict W)) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := { toFun := fun w => ⟨⟨w.val.val, hW'W w.val.property⟩, w.property⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl })
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) h))
  have h1 := LinearMap.finrank_range_add_finrank_ker (ρ.domRestrict W)
  have h2 := LinearMap.finrank_range_add_finrank_ker (ρ.domRestrict W')
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, hρ C,
    Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at h1
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, hρ C',
    Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at h2
  omega

/-- **Submodularity of the witness-matrix rank measure** (after Razborov [Razborov1990];
[Jukna2012]): for any matrix `A : Matrix U V F` over a field `F`, the map
`g ↦ (witnessMatrix x y A g).rank` satisfies
`rk(A_{g ∨ h}) + rk(A_{g ∧ h}) ≤ rk(A_g) + rk(A_h)`. -/
theorem rank_witnessMatrix_submodular {Party : Type*} [Finite U]
    (x : U → Finset Party) (y : V → Finset Party) (A : Matrix U V F)
    (g h : Finset Party → Bool) :
    (witnessMatrix x y A fun s => g s || h s).rank +
        (witnessMatrix x y A fun s => g s && h s).rank ≤
      (witnessMatrix x y A g).rank + (witnessMatrix x y A h).rank := by
  let R₁ (u : U) : Prop := g (x u) = true
  let R₂ (u : U) : Prop := h (x u) = true
  let C₁ (v : V) : Prop := g (y v) = false
  let C₂ (v : V) : Prop := h (y v) = false
  change (witnessMatrix x y A _).rank + (witnessMatrix x y A _).rank ≤
    (maskMat A R₁ C₁).rank + (maskMat A R₂ C₂).rank
  rw [show witnessMatrix x y A (fun s => g s || h s) =
        maskMat A (fun u => R₁ u ∨ R₂ u) (fun v => C₁ v ∧ C₂ v) from Matrix.ext fun u v => by
          simp [witnessMatrix, maskMat, R₁, R₂, C₁, C₂, Bool.or_eq_true, Bool.or_eq_false_iff],
      show witnessMatrix x y A (fun s => g s && h s) =
        maskMat A (fun u => R₁ u ∧ R₂ u) (fun v => C₁ v ∨ C₂ v) from Matrix.ext fun u v => by
          simp [witnessMatrix, maskMat, R₁, R₂, C₁, C₂, Bool.and_eq_true, or_iff_not_imp_left]]
  have := rank_maskMat_row_submod A R₁ R₂ (fun v => C₁ v ∧ C₂ v)
  have := rank_maskMat_col_submod A (fun u => R₁ u ∧ R₂ u) C₁ C₂
  have := rank_maskMat_frobenius A (R := R₁) (R' := fun u => R₁ u ∧ R₂ u)
    (C := C₁) (C' := fun v => C₁ v ∧ C₂ v) (fun _ h => h.1) (fun _ h => h.1)
  have := rank_maskMat_frobenius A (R := R₂) (R' := fun u => R₁ u ∧ R₂ u)
    (C := C₂) (C' := fun v => C₁ v ∧ C₂ v) (fun _ h => h.2) (fun _ h => h.2)
  omega

end SubmodularRank

section SubmodularBarrier

variable {Party : Type*} [DecidableEq Party]

private theorem submod_step_pair (μ : (Finset Party → Bool) → ℕ)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ g h, μ (fun s => g s || h s) + μ (fun s => g s && h s) ≤ μ g + μ h)
    (g₀ g₁ : Finset Party → Bool) (i : Party) :
    let litPos : Finset Party → Bool := fun s => decide (i ∈ s)
    let litNeg : Finset Party → Bool := fun s => !decide (i ∈ s)
    let f : Finset Party → Bool := fun s => if i ∈ s then g₁ s else g₀ s
    let f' : Finset Party → Bool := fun s => if i ∈ s then g₀ s else g₁ s
    μ f + μ f' ≤ μ g₀ + μ g₁ + μ litPos + μ litNeg := by
  intro litPos litNeg f f'
  have hA := hsub (fun s => g₀ s || litPos s) (fun s => g₁ s || litNeg s)
  have hB := hsub (fun s => g₀ s && litPos s) (fun s => g₁ s && litNeg s)
  rw [show (fun s => (g₀ s || litPos s) || (g₁ s || litNeg s)) = fun _ => true from
        funext fun s => by by_cases hi : i ∈ s <;> simp [litPos, litNeg, hi],
      show (fun s => (g₀ s || litPos s) && (g₁ s || litNeg s)) = f from
        funext fun s => by by_cases hi : i ∈ s <;> simp [litPos, litNeg, f, hi], h1] at hA
  rw [show (fun s => (g₀ s && litPos s) || (g₁ s && litNeg s)) = f' from
        funext fun s => by by_cases hi : i ∈ s <;> simp [litPos, litNeg, f', hi],
      show (fun s => (g₀ s && litPos s) && (g₁ s && litNeg s)) = fun _ => false from
        funext fun s => by by_cases hi : i ∈ s <;> simp [litPos, litNeg, hi], h0] at hB
  have := hsub g₀ litPos
  have := hsub g₁ litNeg
  omega

/-- Shannon-expansion equivalence splitting a Boolean function on `insert i S` into its `i = false`
and `i = true` cofactors on `S`. -/
private def insertBoolFunEquiv {i : Party} {S : Finset Party} (hi : i ∉ S) :
    ((↥(insert i S) → Bool) → Bool) ≃ ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool) where
  toFun h :=
    (fun x => h fun j => if hji : j.val = i then false else x ⟨j.val, by
      rcases Finset.mem_insert.mp j.property with hjeq | hjS
      · exact absurd hjeq hji
      · exact hjS⟩,
     fun x => h fun j => if hji : j.val = i then true else x ⟨j.val, by
      rcases Finset.mem_insert.mp j.property with hjeq | hjS
      · exact absurd hjeq hji
      · exact hjS⟩)
  invFun p x :=
    if x ⟨i, Finset.mem_insert_self i S⟩ then
      p.2 fun j => x ⟨j.val, Finset.mem_insert_of_mem j.property⟩
    else
      p.1 fun j => x ⟨j.val, Finset.mem_insert_of_mem j.property⟩
  left_inv h := funext fun x => by
    dsimp only
    split_ifs with hxi <;>
    · congr 1
      funext ⟨j, hj⟩
      by_cases hji : j = i <;> simp_all
  right_inv := fun ⟨h₀, h₁⟩ => Prod.ext
    (funext fun x => by
      simp only [↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      congr 1
      ext ⟨j, hj⟩
      simp [show j ≠ i from fun h => hi (h ▸ hj)])
    (funext fun x => by
      simp only [↓reduceDIte, ↓reduceIte]
      congr 1
      ext ⟨j, hj⟩
      simp [show j ≠ i from fun h => hi (h ▸ hj)])

private theorem two_mul_sum_submodular_le (μ : (Finset Party → Bool) → ℕ)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ g h, μ (fun s => g s || h s) + μ (fun s => g s && h s) ≤ μ g + μ h)
    (S : Finset Party) :
    2 * ∑ h : (↥S → Bool) → Bool, μ (fun a => h fun j => decide (j.val ∈ a)) ≤
      Fintype.card ((↥S → Bool) → Bool) *
        ∑ i ∈ S, (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_eq_zero fun h _ => ?_]
    · simp
    · rw [show (fun a => h fun j : ↥(∅ : Finset Party) => decide (j.val ∈ a)) =
          fun _ => h (fun j => (Finset.notMem_empty j.val j.property).elim) from
        funext fun _ => congrArg h (funext fun ⟨_, hj⟩ => (Finset.notMem_empty _ hj).elim)]
      cases h _ <;> assumption
  | @insert i S hi ih =>
    let liftT (T : Finset Party) (h : (↥T → Bool) → Bool) (a : Finset Party) : Bool :=
      h fun j => decide (j.val ∈ a)
    let eqv := insertBoolFunEquiv hi
    let litSum := μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))
    let c := Fintype.card ((↥S → Bool) → Bool)
    have hlft (p : ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool)) :
        liftT (insert i S) (eqv.symm p) =
          fun s => if i ∈ s then liftT S p.2 s else liftT S p.1 s :=
      funext fun s => by by_cases hmem : i ∈ s <;> simp [liftT, eqv, insertBoolFunEquiv, hmem]
    calc 2 * ∑ h : (↥(insert i S) → Bool) → Bool, μ (liftT (insert i S) h)
        = ∑ p : ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool),
            (μ (liftT (insert i S) (eqv.symm p)) +
              μ (liftT (insert i S) (eqv.symm (p.2, p.1)))) := by
          rw [two_mul, Finset.sum_add_distrib,
            Fintype.sum_equiv eqv (fun h => μ (liftT (insert i S) h))
              (fun p => μ (liftT (insert i S) (eqv.symm p))) fun h => by rw [eqv.symm_apply_apply],
            ← Fintype.sum_equiv (Equiv.prodComm _ _) (fun p => μ (liftT (insert i S) (eqv.symm p)))
              (fun p => μ (liftT (insert i S) (eqv.symm (p.2, p.1)))) fun _ => rfl]
      _ ≤ ∑ p : ((↥S → Bool) → Bool) × ((↥S → Bool) → Bool),
            (μ (liftT S p.1) + μ (liftT S p.2) + litSum) :=
          Finset.sum_le_sum fun p _ => by
            simpa [hlft p, hlft (p.2, p.1), litSum, add_assoc] using
              submod_step_pair μ h0 h1 hsub (liftT S p.1) (liftT S p.2) i
      _ = c * (2 * ∑ h : (↥S → Bool) → Bool, μ (liftT S h)) + c * c * litSum := by
          sum_ring [c, Finset.card_univ, Fintype.card_prod, smul_eq_mul, Fintype.sum_prod_type]
      _ ≤ c * (c * ∑ j ∈ S, (μ (fun s => decide (j ∈ s)) + μ (fun s => !decide (j ∈ s)))) +
            c * c * litSum := Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = Fintype.card ((↥(insert i S) → Bool) → Bool) *
            ∑ j ∈ insert i S, (μ (fun s => decide (j ∈ s)) + μ (fun s => !decide (j ∈ s))) := by
          rw [Fintype.card_congr eqv, Fintype.card_prod, Finset.sum_insert hi]
          ring

omit [DecidableEq Party] in
/-- Symmetrizing a submodular measure `ν g = μ g + μ (!g)` preserves submodularity and makes `ν`
subadditive under XOR. -/
private theorem symm_submodular_xor_le (μ : (Finset Party → Bool) → ℕ)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ g h, μ (fun s => g s || h s) + μ (fun s => g s && h s) ≤ μ g + μ h) :
    let ν := fun g : Finset Party → Bool => μ g + μ (fun s => !g s)
    (∀ g h, ν (fun s => g s || h s) + ν (fun s => g s && h s) ≤ ν g + ν h) ∧
      (∀ g h, ν (fun s => xor (g s) (h s)) ≤ ν g + ν h) := by
  intro ν
  have hν_sub (g h : Finset Party → Bool) :
      ν (fun s => g s || h s) + ν (fun s => g s && h s) ≤ ν g + ν h := by
    have := hsub g h
    have := hsub (fun s => !g s) (fun s => !h s)
    simp only [ν, Bool.not_or, Bool.not_and] at *
    omega
  refine ⟨hν_sub, fun g h => ?_⟩
  have hstep := hν_sub (fun s => g s || h s) (fun s => !(g s && h s))
  rw [show (fun s => (g s || h s) || !(g s && h s)) = fun _ => true from
        funext fun s => by cases g s <;> cases h s <;> decide,
      show (fun s => (g s || h s) && !(g s && h s)) = fun s => xor (g s) (h s) from
        funext fun s => by cases g s <;> cases h s <;> decide,
      show ν (fun _ => true) = 0 by simp [ν, h0, h1],
      show ν (fun s => !(g s && h s)) = ν (fun s => g s && h s) by simp [ν, add_comm],
      zero_add] at hstep
  exact hstep.trans (hν_sub g h)

/-- **Submodular complexity measure ceiling** (after Razborov [Razborov1992Submodular];
[Jukna2012]): an `ℕ`-valued variant without literal normalization showing that every
submodular measure `μ : (Finset Party → Bool) → ℕ` vanishing on constants satisfies
`μ f ≤ 2 * ∑ i, (μ (lit⁺ i) + μ (lit⁻ i))` for every Boolean function `f`. -/
theorem submodular_le_two_mul_sum_literals [Fintype Party] (μ : (Finset Party → Bool) → ℕ)
    (h0 : μ (fun _ => false) = 0) (h1 : μ (fun _ => true) = 0)
    (hsub : ∀ g h, μ (fun s => g s || h s) + μ (fun s => g s && h s) ≤ μ g + μ h)
    (f : Finset Party → Bool) :
    μ f ≤ 2 * ∑ i : Party,
      (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))) := by
  let ν (g : Finset Party → Bool) : ℕ := μ g + μ (fun s => !g s)
  obtain ⟨hν_sub, hν_xor⟩ := symm_submodular_xor_le μ h0 h1 hsub
  let toUniv : (Finset Party → Bool) ≃ ((↥(Finset.univ : Finset Party) → Bool) → Bool) :=
    { toFun := fun g x => g (Finset.univ.filter fun i => x ⟨i, Finset.mem_univ i⟩ = true)
      invFun := fun h a => h fun j => decide (j.val ∈ a)
      left_inv := fun g => funext fun a => congrArg g (Finset.ext fun i => by simp)
      right_inv := fun h => funext fun x => congrArg h (funext fun ⟨i, _⟩ => by simp) }
  have havg := two_mul_sum_submodular_le ν (by simp [ν, h0, h1]) (by simp [ν, h0, h1])
    hν_sub Finset.univ
  rw [Fintype.sum_equiv toUniv.symm (fun h => ν (fun a => h fun j => decide (j.val ∈ a))) ν
        fun _ => rfl,
      Fintype.card_congr toUniv.symm,
      show (∑ i : Party, (ν (fun s => decide (i ∈ s)) + ν (fun s => !decide (i ∈ s)))) =
        2 * ∑ i : Party, (μ (fun s => decide (i ∈ s)) + μ (fun s => !decide (i ∈ s))) by
          sum_ring [ν, Bool.not_not]] at havg
  have hsum : ∑ _ : Finset Party → Bool, ν f ≤
      ∑ g : Finset Party → Bool, (ν (fun s => xor (f s) (g s)) + ν g) :=
    Finset.sum_le_sum fun g _ => by
      simpa [show (fun s => xor (xor (f s) (g s)) (g s)) = f from funext fun s => by simp] using
        hν_xor (fun s => xor (f s) (g s)) g
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    Fintype.sum_equiv (Function.Involutive.toPerm (fun g s => xor (f s) (g s))
      fun g => funext fun s => by simp) (fun g => ν (fun s => xor (f s) (g s))) ν fun _ => rfl,
    ← two_mul] at hsum
  exact (Nat.le_add_right (μ f) _).trans <|
    Nat.le_of_mul_le_mul_left (hsum.trans havg) (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩)

/-- **Two-sided witness-matrix rank ceiling (sum form)** (after Razborov [Razborov1990],
[Razborov1992Submodular]; [Jukna2012]): for any disjoint families
`x : U → Finset Party` and `y : V → Finset Party` (`∀ u v, x u ≠ y v`), any field `F`, and any
matrix `A : Matrix U V F`,
`A.rank ≤ 2 * ∑ i, ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank)`.

This proves the upper bound on the two-sided rank ratio; the matching lower-bound role for
non-monotone formulas and span programs is outside the scope of this module. -/
theorem rank_le_two_mul_sum_pos_add_neg_witnessSlice {F U V : Type*}
    [Field F] [Fintype Party] [Finite U] [Finite V]
    (x : U → Finset Party) (y : V → Finset Party)
    (hdisj : ∀ u v, x u ≠ y v) (A : Matrix U V F) :
    A.rank ≤ 2 * ∑ i : Party,
      ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank) := by
  classical
  let f (s : Finset Party) : Bool := decide (∃ u : U, x u = s)
  have hwf : witnessMatrix x y A f = A := Matrix.ext fun u v => by
    simp [witnessMatrix, f, hdisj _ v]
  simpa [hwf, posWitnessSlice, negWitnessSlice] using
    submodular_le_two_mul_sum_literals (fun g => (witnessMatrix x y A g).rank)
      (by rw [show witnessMatrix x y A (fun _ => false) = 0 from
            Matrix.ext fun _ _ => by simp [witnessMatrix], Matrix.rank_zero])
      (by rw [show witnessMatrix x y A (fun _ => true) = 0 from
            Matrix.ext fun _ _ => by simp [witnessMatrix], Matrix.rank_zero])
      (rank_witnessMatrix_submodular x y A) f

/-- **Two-sided witness-matrix rank ceiling (max form)** (after Razborov [Razborov1990],
[Razborov1992Submodular]; [Jukna2012]):
`A.rank ≤ 4 * Fintype.card Party * max_{i, b} rank`.

This proves the upper bound on the two-sided rank ratio; the matching lower-bound role for
non-monotone formulas and span programs is outside the scope of this module. -/
theorem rank_le_four_mul_card_mul_sup_witnessSlice {F U V : Type*}
    [Field F] [Fintype Party] [Finite U] [Finite V]
    (x : U → Finset Party) (y : V → Finset Party)
    (hdisj : ∀ u v, x u ≠ y v) (A : Matrix U V F) :
    A.rank ≤ 4 * Fintype.card Party *
      Finset.univ.sup (fun i : Party =>
        max (posWitnessSlice x y A i).rank (negWitnessSlice x y A i).rank) := by
  have hsum : (∑ i : Party, ((posWitnessSlice x y A i).rank + (negWitnessSlice x y A i).rank)) ≤
      Fintype.card Party * (2 * Finset.univ.sup fun i : Party =>
        max (posWitnessSlice x y A i).rank (negWitnessSlice x y A i).rank) :=
    Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => by
      have := Finset.le_sup (f := fun j : Party =>
        max (posWitnessSlice x y A j).rank (negWitnessSlice x y A j).rank) (Finset.mem_univ i)
      omega
  have := rank_le_two_mul_sum_pos_add_neg_witnessSlice x y hdisj A
  linarith

end SubmodularBarrier

end RazborovBarrier

end Cslib.Circuits.MonotoneSpanProgram
