/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.DagLifting.Defs
public import CslibFrontier.Computability.Communication.Lifting.Partition
import CslibFrontier.Computability.Communication.Lifting.WitnessCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bottom-Up Error Sets for GGKS DAG-like Lifting

Constructs the cumulative error sets `cumErrors` along topological order `u = 0, …, s - 1` of a
binary `TriangleDag` solving `CnfSearch φ m` (`m = 2 ^ (1000 * K)`) [GargGoosKamathSokolov2020]:

* On Alice's side, an outer density-restoring decomposition (`outerDecomp`, producing `Piece n m`
  blocks via `exists_dense_agreeOn`) followed by greedy `a_u`-maximal peeling (`innerPeel`) leaves
  every surviving `x` inside a dense sub-piece (`AlicePieceWitness`) whose fixed-coordinate count
  is at most `d / 46` (`stepNodeX_lookup_below`), while discarding at most
  `2 * m ^ n / 2 ^ (10 * K * d)` inputs per node.
* On Bob's side, suffix-quantile thresholding over bounded conditioning triples encoded as
  `ConditioningAssignment univ (m * 2) (d / 46)` guarantees large upper-tail fibers for every
  surviving `y` (`stepNodeY_below`), while discarding at most `2 ^ (m * n) / 2 ^ (18 * K * d)`
  inputs per node (`cumErrors_card_le`).

## Main definitions

* `Cslib.Communication.Lifting.AlicePieceWitness`: witness of an `a_u`-maximal dense piece
  containing `x` with at most `d / 46` fixed coordinates.
* `Cslib.Communication.Lifting.ErrorPair`: cumulative Alice and Bob error sets at a node index.
* `Cslib.Communication.Lifting.cumErrors`: cumulative Alice and Bob error sets up to node `u`.

## Main results

* `Cslib.Communication.Lifting.cumErrors_mono`: cumulative error sets grow monotonically with `u`.
* `Cslib.Communication.Lifting.cumErrors_card_le`: cardinality bounds on both cumulative error sets.
* `Cslib.Communication.Lifting.stepNodeX_lookup_below`: dense `a_u`-maximal Alice piece witness.
* `Cslib.Communication.Lifting.stepNodeY_below`: Bob upper-tail fiber cardinality lower bound.

## References

* [A. Garg, M. Göös, P. Kamath, and D. Sokolov, *Monotone Circuit Lower Bounds from
  Resolution*][GargGoosKamathSokolov2020]
-/

public section

namespace Cslib.Communication.Lifting

open Cslib Cslib.Communication Cslib.Logic.PL
open Finset

/-! ### Counting small coordinate triples and Alice/Bob error-stripping -/

section ErrorStripping

private theorem card_conditioningAssignment_triple_le {n m r d K : ℕ} (hn : n ≤ 2 ^ K)
    (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K)) (hr : r ≤ d / 46) :
    Fintype.card (ConditioningAssignment (univ : Finset (Fin n)) (m * 2) r) ≤ 2 ^ (22 * K * d) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rw [card_conditioningAssignment]
    simp [Nat.one_le_pow]
  · have hNm : 1 ≤ 2 ^ K * (m * 2) := by
      rw [hm]
      exact Nat.succ_le_of_lt (by positivity)
    have hcard := card_conditioningAssignment_le (univ : Finset (Fin n)) (m * 2) r (2 ^ K)
      (by simpa using hn) hNm
    have hK0 : K ≠ 0 := by omega
    have h2K : 2 ≤ 2 ^ K := Nat.le_self_pow hK0 2
    have hpre : 2 ^ K + 1 ≤ 2 ^ (2 * K) := by
      calc 2 ^ K + 1 ≤ 2 ^ K + 2 ^ K := Nat.add_le_add_left (Nat.one_le_pow K 2 (by decide)) _
        _ = 2 * 2 ^ K := by ring
        _ ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul_right _ h2K
        _ = 2 ^ (2 * K) := by
            rw [← pow_add]
            congr 1
            omega
    have hbase : 2 ^ K * (m * 2) ≤ 2 ^ (1002 * K) := by
      calc 2 ^ K * (m * 2) = 2 ^ K * (2 ^ (1000 * K) * 2) := by rw [hm]
        _ ≤ 2 ^ K * (2 ^ (1000 * K) * 2 ^ K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2K)
        _ = 2 ^ (1002 * K) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
    have hexp : 2 * K + 1002 * K * r ≤ 22 * K * d := by
      have hdiv : 2 + 1002 * r ≤ 22 * d := by
        have h1 : 46 * (d / 46) ≤ d := Nat.mul_div_le d 46
        omega
      calc 2 * K + 1002 * K * r = K * (2 + 1002 * r) := by ring
        _ ≤ K * (22 * d) := Nat.mul_le_mul_left K hdiv
        _ = 22 * K * d := by ring
    refine hcard.trans ?_
    calc (2 ^ K + 1) * (2 ^ K * (m * 2)) ^ r
        ≤ 2 ^ (2 * K) * (2 ^ (1002 * K)) ^ r :=
          Nat.mul_le_mul hpre (Nat.pow_le_pow_left hbase r)
      _ = 2 ^ (2 * K + 1002 * K * r) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (22 * K * d) := Nat.pow_le_pow_right (by decide) hexp

private theorem coord_bound_of_dense {n m K E : ℕ} (hm : m = 2 ^ (1000 * K))
    {I : Finset (Fin n)} {α : Fin n → Fin m} {P : Finset (Fin n → Fin m)}
    (hfix : ∀ x ∈ P, ∀ i ∈ I, x i = α i)
    (hlt : ((m : ℝ) ^ n) < (2 : ℝ) ^ E * (P.card * ((2 : ℝ) ^ (20 * K)) ^ I.card)) :
    980 * K * I.card < E := by
  have hP_le : (P.card : ℝ) ≤ (m : ℝ) ^ (n - I.card) := by
    have hnat : P.card ≤ m ^ #Iᶜ :=
      card_le_pow_of_fixed fun x hx x' hx' i hi => (hfix x hx i hi).trans (hfix x' hx' i hi).symm
    rw [card_compl, Fintype.card_fin] at hnat
    exact_mod_cast hnat
  have hI_le : I.card ≤ n := (card_le_univ I).trans_eq (Fintype.card_fin n)
  have hm_pos : (0 : ℝ) < m := by
    rw [hm]
    positivity
  have hm_eq : (m : ℝ) ^ n = (m : ℝ) ^ (n - I.card) * (m : ℝ) ^ I.card := by
    rw [← pow_add, Nat.sub_add_cancel hI_le]
  have hlt1 : (m : ℝ) ^ (n - I.card) * (m : ℝ) ^ I.card <
      (2 : ℝ) ^ E * ((m : ℝ) ^ (n - I.card) * ((2 : ℝ) ^ (20 * K)) ^ I.card) := by
    rw [← hm_eq]
    have hτnn : (0 : ℝ) ≤ ((2 : ℝ) ^ (20 * K)) ^ I.card := by positivity
    have hmul : (P.card : ℝ) * ((2 : ℝ) ^ (20 * K)) ^ I.card ≤
        (m : ℝ) ^ (n - I.card) * ((2 : ℝ) ^ (20 * K)) ^ I.card :=
      mul_le_mul_of_nonneg_right hP_le hτnn
    exact hlt.trans_le (mul_le_mul_of_nonneg_left hmul (by positivity))
  have hlt2 : (m : ℝ) ^ I.card < (2 : ℝ) ^ E * ((2 : ℝ) ^ (20 * K)) ^ I.card := by
    have hm_sub_pos : (0 : ℝ) < (m : ℝ) ^ (n - I.card) := pow_pos hm_pos _
    nlinarith
  have hpow : (2 : ℝ) ^ (980 * K * I.card) * ((2 : ℝ) ^ (20 * K)) ^ I.card =
      (m : ℝ) ^ I.card := by
    rw [hm]
    push_cast
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [← hpow] at hlt2
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (20 * K)) ^ I.card := by positivity
  have hlt3 : (2 : ℝ) ^ (980 * K * I.card) < (2 : ℝ) ^ E := lt_of_mul_lt_mul_right hlt2 hpos.le
  by_contra hge
  push Not at hge
  exact absurd (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge) (not_le_of_gt hlt3)

/-- Structured witness extracted from `exists_dense_agreeOn`, avoiding tuple projection chains. -/
private structure DenseAgreePiece {n m : ℕ} (τ : ℝ) (F : Finset (Fin n))
    (W : Finset (Fin n → Fin m)) where
  I : Finset (Fin n)
  α : Fin n → Fin m
  subset_free : I ⊆ F
  nonempty : (agreeOn W I α).Nonempty
  subset_dom : agreeOn W I α ⊆ W
  fixed : ∀ x ∈ agreeOn W I α, ∀ i ∈ I, x i = α i
  dense : IsDense τ (F \ I) (agreeOn W I α)
  card_le : (W.card : ℝ) ≤ (agreeOn W I α).card * τ ^ I.card

private theorem nonempty_denseAgreePiece {n m : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (F : Finset (Fin n)) {W : Finset (Fin n → Fin m)} (hWne : W.Nonempty) :
    Nonempty (DenseAgreePiece τ F W) := by
  obtain ⟨I, α, hsub, hne, hdom, hfix, hdn, hcard⟩ := exists_dense_agreeOn hτ F hWne
  exact ⟨⟨I, α, hsub, hne, hdom, hfix, hdn, hcard⟩⟩

private noncomputable def chooseDenseAgreePiece {n m : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (F : Finset (Fin n)) {W : Finset (Fin n → Fin m)} (hWne : W.Nonempty) :
    DenseAgreePiece τ F W :=
  Classical.choice (nonempty_denseAgreePiece hτ F hWne)

/-- Specification of a single outer density-restored piece `q` inside `W`. -/
private structure OuterPieceSpec {n m : ℕ} (K thresh : ℕ) (W : Finset (Fin n → Fin m))
    (q : Piece n m) : Prop where
  subset : q.P ⊆ W
  fixed : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i
  card_bound : ((thresh + 1 : ℕ) : ℝ) ≤ q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card

/-- Output of `outerDecomp`: pieces covering all of `W` outside a small error set. -/
private structure OuterDecompResult {n m : ℕ} (K thresh : ℕ) (W : Finset (Fin n → Fin m)) where
  pieces : List (Piece n m)
  err : Finset (Fin n → Fin m)
  err_card_le : err.card ≤ thresh
  piece_spec : ∀ q ∈ pieces, OuterPieceSpec K thresh W q
  mem_or_exists : ∀ x ∈ W, x ∈ err ∨ ∃ q ∈ pieces, x ∈ q.P
  sum_card_le : (pieces.map fun q => q.P.card).sum ≤ W.card

private theorem outerDecomp_piece_spec_cons {n m K thresh : ℕ} {W : Finset (Fin n → Fin m)}
    (hW : ¬ W.card ≤ thresh) (dp : DenseAgreePiece ((2 : ℝ) ^ (20 * K)) univ W)
    (rest : OuterDecompResult K thresh (W \ agreeOn W dp.I dp.α)) :
    ∀ q ∈ (⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩ : Piece n m) :: rest.pieces,
      OuterPieceSpec K thresh W q := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | hq'
  · refine ⟨dp.subset_dom, dp.fixed, ?_⟩
    have hth : ((thresh + 1 : ℕ) : ℝ) ≤ W.card := by
      exact_mod_cast (by omega : thresh + 1 ≤ W.card)
    exact hth.trans dp.card_le
  · have hs := rest.piece_spec q hq'
    exact ⟨hs.subset.trans sdiff_subset, hs.fixed, hs.card_bound⟩

private theorem outerDecomp_mem_cons {n m K thresh : ℕ} {W : Finset (Fin n → Fin m)}
    (dp : DenseAgreePiece ((2 : ℝ) ^ (20 * K)) univ W)
    (rest : OuterDecompResult K thresh (W \ agreeOn W dp.I dp.α)) :
    ∀ x ∈ W, x ∈ rest.err ∨
      ∃ q ∈ (⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩ : Piece n m) :: rest.pieces, x ∈ q.P := by
  intro x hx
  by_cases hxP : x ∈ agreeOn W dp.I dp.α
  · exact .inr ⟨⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩, List.mem_cons_self, hxP⟩
  · rcases rest.mem_or_exists x (mem_sdiff.2 ⟨hx, hxP⟩) with herr | ⟨q, hq, hxq⟩
    · exact .inl herr
    · exact .inr ⟨q, List.mem_cons_of_mem _ hq, hxq⟩

private theorem outerDecomp_sum_card_cons {n m K thresh : ℕ} {W : Finset (Fin n → Fin m)}
    (dp : DenseAgreePiece ((2 : ℝ) ^ (20 * K)) univ W)
    (rest : OuterDecompResult K thresh (W \ agreeOn W dp.I dp.α)) :
    (((⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩ : Piece n m) :: rest.pieces).map
      fun q => q.P.card).sum ≤ W.card := by
  have hpart := card_sdiff_add_card_eq_card dp.subset_dom
  have hsum := rest.sum_card_le
  simp only [List.map_cons, List.sum_cons]
  omega

private noncomputable def outerDecomp {n m : ℕ} (K thresh : ℕ)
    (W : Finset (Fin n → Fin m)) : OuterDecompResult K thresh W :=
  if hW : W.card ≤ thresh then
    { pieces := []
      err := W
      err_card_le := hW
      piece_spec := by simp
      mem_or_exists := fun x hx => .inl hx
      sum_card_le := by simp }
  else
    let hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    let dp := chooseDenseAgreePiece (τ := (2 : ℝ) ^ (20 * K)) (by positivity) univ hWne
    let rest := outerDecomp K thresh (W \ agreeOn W dp.I dp.α)
    { pieces := ⟨dp.I, dp.α, agreeOn W dp.I dp.α⟩ :: rest.pieces
      err := rest.err
      err_card_le := rest.err_card_le
      piece_spec := outerDecomp_piece_spec_cons hW dp rest
      mem_or_exists := outerDecomp_mem_cons dp rest
      sum_card_le := outerDecomp_sum_card_cons dp rest }
termination_by W.card
decreasing_by exact card_lt_card (sdiff_ssubset dp.subset_dom dp.nonempty)

/-- Witness of a dense Alice piece containing `x` on which `a_u` is maximized at `x`. -/
structure AlicePieceWitness {n m : ℕ} (K d : ℕ) (a_u : (Fin n → Fin m) → ℤ)
    (dom : Finset (Fin n → Fin m)) (x : Fin n → Fin m) (p : Piece n m) : Prop where
  /-- The piece is contained in the surviving Alice domain `dom`. -/
  subset : p.P ⊆ dom
  /-- The witness element `x` belongs to `p.P`. -/
  mem : x ∈ p.P
  /-- The piece is nonempty. -/
  nonempty : p.P.Nonempty
  /-- At most `d / 46` coordinates are fixed. -/
  card_le : p.I.card ≤ d / 46
  /-- Every element of `p.P` agrees with `p.α` on `p.I`. -/
  fixed : ∀ z ∈ p.P, ∀ i ∈ p.I, z i = p.α i
  /-- `p.P` is `2 ^ (20 * K)`-dense on the free coordinates `p.Iᶜ`. -/
  dense : IsDense ((2 : ℝ) ^ (20 * K)) p.Iᶜ p.P
  /-- `a_u` attains its maximum on `p.P` at `x`. -/
  max_weight : ∀ z ∈ p.P, a_u z ≤ a_u x

/-- Output of `innerPeel`: a small error set `err` outside which every element `x ∈ W \ err`
admits an `a_u`-maximal dense subpiece inside `q.P`. -/
private structure InnerPeelResult {n m : ℕ} (K d thresh : ℕ) (a_u : (Fin n → Fin m) → ℤ)
    (q : Piece n m) (W : Finset (Fin n → Fin m)) where
  err : Finset (Fin n → Fin m)
  err_card_le : err.card ≤ thresh
  mem_witness : ∀ x ∈ W \ err, ∃ p : Piece n m, AlicePieceWitness K d a_u q.P x p

private theorem alicePieceWitness_of_denseAgree {n m K d thresh : ℕ}
    (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    {q : Piece n m} (hq_card : m ^ n ≤ 2 ^ (11 * K * d) * q.P.card)
    (hq_fix : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i)
    (hthresh : q.P.card < 2 ^ (10 * K * d) * (thresh + 1))
    {W : Finset (Fin n → Fin m)} (hWsub : W ⊆ q.P) (hW : ¬ W.card ≤ thresh)
    (dp : DenseAgreePiece ((2 : ℝ) ^ (20 * K)) q.Iᶜ W)
    {zStar : Fin n → Fin m} (hzStar_P' : zStar ∈ agreeOn W dp.I dp.α)
    (hzStar_max : ∀ z ∈ agreeOn W dp.I dp.α, a_u z ≤ a_u zStar) :
    ∃ p : Piece n m, AlicePieceWitness K d a_u q.P zStar p := by
  classical
  let P' := agreeOn W dp.I dp.α
  let I' := q.I ∪ dp.I
  let α' := fun i => if i ∈ q.I then q.α i else dp.α i
  have hτ1 : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * K) := one_le_pow₀ (by norm_num)
  have hdisj : Disjoint q.I dp.I := disjoint_compl_right.mono_right dp.subset_free
  have hfix' : ∀ z ∈ P', ∀ i ∈ I', z i = α' i := fun z hz i hi => by
    dsimp only [α']
    split_ifs with hiq
    · exact hq_fix z (dp.subset_dom.trans hWsub hz) i hiq
    · have hi1 : i ∈ dp.I := (mem_union.1 hi).resolve_left hiq
      exact dp.fixed z hz i hi1
  refine ⟨⟨I', α', P'⟩, dp.subset_dom.trans hWsub, hzStar_P', dp.nonempty, ?_, hfix', ?_,
    hzStar_max⟩
  -- Bound `|I'| ≤ d / 46` from the combined cardinality loss across `outerDecomp` and `W`.
  · have hI'_card : I'.card = q.I.card + dp.I.card := card_union_of_disjoint hdisj
    have hW_ge : ((thresh + 1 : ℕ) : ℝ) ≤ W.card := by
      exact_mod_cast (by omega : thresh + 1 ≤ W.card)
    have hmn_lt : (m : ℝ) ^ n <
        (2 : ℝ) ^ (21 * K * d) * (P'.card * ((2 : ℝ) ^ (20 * K)) ^ I'.card) := by
      have h1 : (m : ℝ) ^ n < (2 : ℝ) ^ (21 * K * d) * W.card := by
        have hqR : (m : ℝ) ^ n ≤ (2 : ℝ) ^ (11 * K * d) * q.P.card := by exact_mod_cast hq_card
        have htR : (q.P.card : ℝ) < (2 : ℝ) ^ (10 * K * d) * (thresh + 1 : ℕ) := by
          exact_mod_cast hthresh
        calc (m : ℝ) ^ n ≤ (2 : ℝ) ^ (11 * K * d) * q.P.card := hqR
          _ < (2 : ℝ) ^ (11 * K * d) * ((2 : ℝ) ^ (10 * K * d) * (thresh + 1 : ℕ)) :=
              mul_lt_mul_of_pos_left htR (pow_pos (by norm_num) _)
          _ ≤ (2 : ℝ) ^ (11 * K * d) * ((2 : ℝ) ^ (10 * K * d) * W.card) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hW_ge (pow_nonneg (by norm_num) _))
                (pow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (21 * K * d) * W.card := by
              rw [← mul_assoc, ← pow_add]
              congr 2
              ring
      have hτI : ((2 : ℝ) ^ (20 * K)) ^ dp.I.card ≤ ((2 : ℝ) ^ (20 * K)) ^ I'.card :=
        pow_le_pow_right₀ hτ1 (by
          rw [hI'_card]
          omega)
      calc (m : ℝ) ^ n < (2 : ℝ) ^ (21 * K * d) * W.card := h1
        _ ≤ (2 : ℝ) ^ (21 * K * d) * (P'.card * ((2 : ℝ) ^ (20 * K)) ^ dp.I.card) :=
            mul_le_mul_of_nonneg_left dp.card_le (pow_nonneg (by norm_num) _)
        _ ≤ (2 : ℝ) ^ (21 * K * d) * (P'.card * ((2 : ℝ) ^ (20 * K)) ^ I'.card) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hτI (Nat.cast_nonneg _))
              (pow_nonneg (by norm_num) _)
    have hbound := coord_bound_of_dense hm hfix' hmn_lt
    have hdiv : 980 * I'.card < 21 * d := (Nat.mul_lt_mul_left (by omega : 0 < K)).1 (by nlinarith)
    dsimp only
    omega
  · have hcompl : I'ᶜ = q.Iᶜ \ dp.I := by
      dsimp only [I']
      rw [compl_union, ← sdiff_eq_inter_compl]
    rw [hcompl]
    exact dp.dense

private noncomputable def innerPeel {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (a_u : (Fin n → Fin m) → ℤ)
    (q : Piece n m) (hq_card : m ^ n ≤ 2 ^ (11 * K * d) * q.P.card)
    (hq_fix : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i)
    (thresh : ℕ) (hthresh : q.P.card < 2 ^ (10 * K * d) * (thresh + 1))
    (W : Finset (Fin n → Fin m)) (hWsub : W ⊆ q.P) :
    InnerPeelResult K d thresh a_u q W :=
  if hW : W.card ≤ thresh then
    { err := W
      err_card_le := hW
      mem_witness := fun x hx => absurd (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2 }
  else
    let hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    let dp := chooseDenseAgreePiece (τ := (2 : ℝ) ^ (20 * K)) (by positivity) q.Iᶜ hWne
    let hexMax := Finset.exists_max_image (agreeOn W dp.I dp.α) a_u dp.nonempty
    let zStar := hexMax.choose
    let rest := innerPeel d hK hm a_u q hq_card hq_fix thresh hthresh (W.erase zStar)
      ((erase_subset _ _).trans hWsub)
    { err := rest.err
      err_card_le := rest.err_card_le
      mem_witness := fun x hx =>
        if hxz : x = zStar then
          hxz ▸ alicePieceWitness_of_denseAgree hK hm a_u hq_card hq_fix hthresh hWsub hW dp
            hexMax.choose_spec.1 hexMax.choose_spec.2
        else
          rest.mem_witness x
            (mem_sdiff.2 ⟨mem_erase.2 ⟨hxz, (mem_sdiff.1 hx).1⟩, (mem_sdiff.1 hx).2⟩) }
termination_by W.card
decreasing_by exact card_erase_lt_of_mem (dp.subset_dom hexMax.choose_spec.1)

private theorem outerPiece_card_lower {n m K : ℕ} (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (q : Piece n m) (hq_fix : ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i)
    (hbd : (m : ℝ) ^ n <
      (2 : ℝ) ^ (10 * K * d) * (q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card)) :
    m ^ n ≤ 2 ^ (11 * K * d) * q.P.card := by
  have hI_bound := coord_bound_of_dense hm hq_fix hbd
  have hdiv : 980 * q.I.card < 10 * d := (Nat.mul_lt_mul_left (by omega : 0 < K)).1 (by nlinarith)
  have hτ_le : ((2 : ℝ) ^ (20 * K)) ^ q.I.card ≤ (2 : ℝ) ^ (K * d) := by
    rw [← pow_mul]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : 20 * q.I.card ≤ d := by omega
    calc 20 * K * q.I.card = K * (20 * q.I.card) := by ring
      _ ≤ K * d := Nat.mul_le_mul_left K this
  have hR : (m : ℝ) ^ n ≤ (2 : ℝ) ^ (11 * K * d) * q.P.card := by
    calc (m : ℝ) ^ n
        ≤ (2 : ℝ) ^ (10 * K * d) * (q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card) := hbd.le
      _ ≤ (2 : ℝ) ^ (10 * K * d) * (q.P.card * (2 : ℝ) ^ (K * d)) := by gcongr
      _ = (2 : ℝ) ^ (11 * K * d) * q.P.card := by
          have : (2 : ℝ) ^ (10 * K * d) * (q.P.card * (2 : ℝ) ^ (K * d)) =
              ((2 : ℝ) ^ (10 * K * d) * (2 : ℝ) ^ (K * d)) * q.P.card := by ring
          rw [this, ← pow_add]
          congr 2
          ring
  exact_mod_cast hR

private theorem card_foldr_union_le {α β : Type*} [DecidableEq β]
    (L : List α) (f : α → Finset β) :
    (L.foldr (fun q acc => f q ∪ acc) ∅).card ≤ (L.map fun q => (f q).card).sum := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

private theorem subset_foldr_union {α β : Type*} [DecidableEq β]
    {L : List α} (f : α → Finset β) {q : α} (hq : q ∈ L) :
    f q ⊆ L.foldr (fun r acc => f r ∪ acc) ∅ := by
  induction L with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.1 hq with rfl | hrs
    · exact subset_union_left
    · exact (ih hrs).trans subset_union_right

section NodeErrorSets

variable {n m K s : ℕ}

private theorem outerDecomp_piece_card_lower (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (X' : Finset (Fin n → Fin m)) {q : Piece n m}
    (hq : q ∈ (outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X').pieces) :
    m ^ n ≤ 2 ^ (11 * K * d) * q.P.card := by
  have hthresh_lt : (m : ℝ) ^ n <
      (2 : ℝ) ^ (10 * K * d) * (((m ^ n / 2 ^ (10 * K * d) + 1 : ℕ)) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (m ^ n) (Nat.two_pow_pos (10 * K * d))
  have hspec :=
    (outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X').piece_spec q hq
  have hmul : (2 : ℝ) ^ (10 * K * d) * (((m ^ n / 2 ^ (10 * K * d) + 1 : ℕ)) : ℝ) ≤
      (2 : ℝ) ^ (10 * K * d) * (q.P.card * ((2 : ℝ) ^ (20 * K)) ^ q.I.card) :=
    mul_le_mul_of_nonneg_left hspec.card_bound (by positivity)
  exact outerPiece_card_lower d hK hm q hspec.fixed (hthresh_lt.trans_le hmul)

private noncomputable def stepNodeXPeel (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m))
    (q : {q : Piece n m // q ∈ (outerDecomp K (m ^ n / 2 ^ (10 * K * d))
      ((univ : Finset (Fin n → Fin m)) \ prevX)).pieces}) : Finset (Fin n → Fin m) :=
  let X' := (univ : Finset (Fin n → Fin m)) \ prevX
  let out := outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X'
  (innerPeel d hK hm a_u q.val (outerDecomp_piece_card_lower d hK hm X' q.property)
    (out.piece_spec q.val q.property).fixed (q.val.P.card / 2 ^ (10 * K * d))
    (Nat.lt_mul_div_succ q.val.P.card (Nat.two_pow_pos (10 * K * d))) q.val.P Subset.rfl).err

private noncomputable def stepNodeXSet (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) : Finset (Fin n → Fin m) :=
  let out := outerDecomp K (m ^ n / 2 ^ (10 * K * d))
    ((univ : Finset (Fin n → Fin m)) \ prevX)
  out.err ∪ out.pieces.attach.foldr (fun q acc => stepNodeXPeel d hK hm a_u prevX q ∪ acc) ∅

private theorem stepNodeXSet_card_le (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) :
    (stepNodeXSet d hK hm a_u prevX).card * 2 ^ (10 * K * d) ≤ 2 * m ^ n := by
  let X' := (univ : Finset (Fin n → Fin m)) \ prevX
  let out := outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X'
  let peel := stepNodeXPeel d hK hm a_u prevX
  let errIn := out.pieces.attach.foldr (fun q acc => peel q ∪ acc) ∅
  have houtC : out.err.card * 2 ^ (10 * K * d) ≤ m ^ n :=
    (Nat.mul_le_mul_right _ out.err_card_le).trans (Nat.div_mul_le_self _ _)
  have hpeelC : ∀ q : {q : Piece n m // q ∈ out.pieces},
      (peel q).card * 2 ^ (10 * K * d) ≤ q.val.P.card := fun q =>
    (Nat.mul_le_mul_right _ (innerPeel d hK hm a_u q.val
      (outerDecomp_piece_card_lower d hK hm X' q.property) (out.piece_spec q.val q.property).fixed
      (q.val.P.card / 2 ^ (10 * K * d))
      (Nat.lt_mul_div_succ q.val.P.card (Nat.two_pow_pos (10 * K * d)))
      q.val.P Subset.rfl).err_card_le).trans (Nat.div_mul_le_self _ _)
  have hlistC : ∀ Ls : List {q : Piece n m // q ∈ out.pieces},
      (Ls.map fun q => (peel q).card).sum * 2 ^ (10 * K * d) ≤
        (Ls.map fun q => q.val.P.card).sum := by
    intro Ls
    induction Ls with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact Nat.add_le_add (hpeelC q) ih
  have hinC : errIn.card * 2 ^ (10 * K * d) ≤ m ^ n := by
    calc errIn.card * 2 ^ (10 * K * d)
        ≤ (out.pieces.attach.map fun q => (peel q).card).sum * 2 ^ (10 * K * d) :=
          Nat.mul_le_mul_right _ (card_foldr_union_le out.pieces.attach peel)
      _ ≤ (out.pieces.attach.map fun q => q.val.P.card).sum := hlistC out.pieces.attach
      _ = (out.pieces.map fun q => q.P.card).sum := by simp
      _ ≤ X'.card := out.sum_card_le
      _ ≤ m ^ n := by simpa [Fintype.card_fun] using card_le_univ X'
  calc (stepNodeXSet d hK hm a_u prevX).card * 2 ^ (10 * K * d)
      ≤ (out.err.card + errIn.card) * 2 ^ (10 * K * d) :=
        Nat.mul_le_mul_right _ (card_union_le _ _)
    _ = out.err.card * 2 ^ (10 * K * d) + errIn.card * 2 ^ (10 * K * d) := add_mul _ _ _
    _ ≤ m ^ n + m ^ n := Nat.add_le_add houtC hinC
    _ = 2 * m ^ n := by ring

private theorem stepNodeXSet_lookup (d : ℕ) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (a_u : (Fin n → Fin m) → ℤ)
    (prevX : Finset (Fin n → Fin m)) {x : Fin n → Fin m}
    (hxPrev : x ∉ prevX) (hxErr : x ∉ stepNodeXSet d hK hm a_u prevX) :
    ∃ p : Piece n m, AlicePieceWitness K d a_u (univ \ prevX) x p := by
  let X' := (univ : Finset (Fin n → Fin m)) \ prevX
  let out := outerDecomp K (m ^ n / 2 ^ (10 * K * d)) X'
  let peel := stepNodeXPeel d hK hm a_u prevX
  rcases out.mem_or_exists x (mem_sdiff.2 ⟨mem_univ x, hxPrev⟩) with h | ⟨q, hqL, hxq⟩
  · exact absurd h fun h' => hxErr (mem_union_left _ h')
  · have hnotIn : x ∉ peel ⟨q, hqL⟩ := fun h =>
      hxErr (mem_union_right _ (subset_foldr_union peel (List.mem_attach _ ⟨q, hqL⟩) h))
    let inRes := innerPeel d hK hm a_u q (outerDecomp_piece_card_lower d hK hm X' hqL)
      (out.piece_spec q hqL).fixed (q.P.card / 2 ^ (10 * K * d))
      (Nat.lt_mul_div_succ q.P.card (Nat.two_pow_pos (10 * K * d))) q.P Subset.rfl
    obtain ⟨p, hp⟩ := inRes.mem_witness x (mem_sdiff.2 ⟨hxq, hnotIn⟩)
    exact ⟨p, hp.subset.trans (out.piece_spec q hqL).subset, hp.mem, hp.nonempty, hp.card_le,
      hp.fixed, hp.dense, hp.max_weight⟩

private def stepNodeYAllow (d : ℕ)
    (prevY : Finset (Fin n → Fin m → Bool))
    (t : ConditioningAssignment (univ : Finset (Fin n)) (m * 2) (d / 46)) :
    Finset (Fin n → Fin m → Bool) :=
  ((univ : Finset (Fin n → Fin m → Bool)) \ prevY).filter fun y =>
    ∀ i : t.coordinates,
      let p := finProdFinEquiv.symm (t.values i)
      y i.val p.1 = decide (p.2 = 1)

private def stepNodeYBad (d : ℕ)
    (b_u : (Fin n → Fin m → Bool) → ℤ) (prevY : Finset (Fin n → Fin m → Bool))
    (t : ConditioningAssignment (univ : Finset (Fin n)) (m * 2) (d / 46)) :
    Finset (Fin n → Fin m → Bool) :=
  (stepNodeYAllow d prevY t).filter fun y =>
    ((stepNodeYAllow d prevY t).filter fun y' => b_u y ≤ b_u y').card * 2 ^ (40 * K * d) <
      2 ^ (m * n)

private noncomputable def stepNodeYSet (d : ℕ)
    (b_u : (Fin n → Fin m → Bool) → ℤ) (prevY : Finset (Fin n → Fin m → Bool)) :
    Finset (Fin n → Fin m → Bool) :=
  (univ : Finset (ConditioningAssignment (univ : Finset (Fin n)) (m * 2) (d / 46))).biUnion
    (stepNodeYBad (K := K) d b_u prevY)

private theorem stepNodeYSet_card_le (d : ℕ) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K)
    (hm : m = 2 ^ (1000 * K)) (b_u : (Fin n → Fin m → Bool) → ℤ)
    (prevY : Finset (Fin n → Fin m → Bool)) :
    (stepNodeYSet (K := K) d b_u prevY).card * 2 ^ (18 * K * d) ≤ 2 ^ (m * n) := by
  classical
  have hbad_card : ∀ t : ConditioningAssignment (univ : Finset (Fin n)) (m * 2) (d / 46),
      (stepNodeYBad (K := K) d b_u prevY t).card * 2 ^ (40 * K * d) ≤ 2 ^ (m * n) := by
    intro t
    by_cases hne : (stepNodeYBad (K := K) d b_u prevY t).Nonempty
    · obtain ⟨yMin, hyMin, hmin⟩ :=
        Finset.exists_min_image (stepNodeYBad (K := K) d b_u prevY t) b_u hne
      have hsub : stepNodeYBad (K := K) d b_u prevY t ⊆
          (stepNodeYAllow d prevY t).filter fun y' => b_u yMin ≤ b_u y' :=
        fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).1, hmin y hy⟩
      exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (mem_filter.1 hyMin).2.le
    · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, zero_mul]
      exact Nat.zero_le _
  have hsum_le : (stepNodeYSet (K := K) d b_u prevY).card * 2 ^ (40 * K * d) ≤
      2 ^ (22 * K * d) * 2 ^ (m * n) := by
    calc (stepNodeYSet (K := K) d b_u prevY).card * 2 ^ (40 * K * d)
        ≤ (∑ t : ConditioningAssignment (univ : Finset (Fin n)) (m * 2) (d / 46),
            (stepNodeYBad (K := K) d b_u prevY t).card) * 2 ^ (40 * K * d) :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ t : ConditioningAssignment (univ : Finset (Fin n)) (m * 2) (d / 46),
            (stepNodeYBad (K := K) d b_u prevY t).card * 2 ^ (40 * K * d) := sum_mul _ _ _
      _ ≤ ∑ _t : ConditioningAssignment (univ : Finset (Fin n)) (m * 2) (d / 46),
            2 ^ (m * n) := sum_le_sum fun t _ => hbad_card t
      _ = Fintype.card (ConditioningAssignment (univ : Finset (Fin n)) (m * 2) (d / 46)) *
            2 ^ (m * n) := by simp
      _ ≤ 2 ^ (22 * K * d) * 2 ^ (m * n) :=
          Nat.mul_le_mul_right _ (card_conditioningAssignment_triple_le hn hK hm le_rfl)
  have hsplit : 2 ^ (40 * K * d) = 2 ^ (18 * K * d) * 2 ^ (22 * K * d) := by
    rw [← pow_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc, mul_comm (2 ^ (22 * K * d)) (2 ^ (m * n))] at hsum_le
  exact Nat.le_of_mul_le_mul_right hsum_le (by positivity)

private theorem stepNodeYSet_lower (d : ℕ)
    (b_u : (Fin n → Fin m → Bool) → ℤ) (prevY : Finset (Fin n → Fin m → Bool))
    {I : Finset (Fin n)} {α : Fin n → Fin m} {β : Fin n → Bool} (hI : I.card ≤ d / 46)
    {y : Fin n → Fin m → Bool} (hyPrev : y ∉ prevY)
    (hyErr : y ∉ stepNodeYSet (K := K) d b_u prevY) (hyAllow : ∀ i ∈ I, y i (α i) = β i) :
    2 ^ (m * n) ≤ 2 ^ (40 * K * d) *
      (((univ \ prevY).filter fun y' =>
        (∀ i ∈ I, y' i (α i) = β i) ∧ b_u y ≤ b_u y')).card := by
  classical
  let t : ConditioningAssignment (univ : Finset (Fin n)) (m * 2) (d / 46) :=
    { coordinates := I
      subset := subset_univ I
      card_le := hI
      values := fun i => finProdFinEquiv (α i.val, if β i.val then 1 else 0) }
  have hdec : ∀ (b : Bool), decide ((if b then (1 : Fin 2) else 0) = 1) = b := fun b => by
    cases b <;> rfl
  have hyAllowT : y ∈ stepNodeYAllow d prevY t := by
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ y, hyPrev⟩, fun i => ?_⟩
    simp only [t, Equiv.symm_apply_apply, hdec]
    exact hyAllow i.val i.property
  have hyNotBad : y ∉ stepNodeYBad (K := K) d b_u prevY t :=
    fun h => hyErr (mem_biUnion.2 ⟨t, mem_univ t, h⟩)
  simp only [stepNodeYBad, mem_filter, not_and, not_lt] at hyNotBad
  have hyNotBad' := hyNotBad hyAllowT
  have heq : ((stepNodeYAllow d prevY t).filter fun y' => b_u y ≤ b_u y') =
      (univ \ prevY).filter fun y' => (∀ i ∈ I, y' i (α i) = β i) ∧ b_u y ≤ b_u y' := by
    ext y'
    simp only [stepNodeYAllow, t, Equiv.symm_apply_apply, hdec, mem_filter]
    exact ⟨fun ⟨⟨hy1, hy2⟩, hy3⟩ => ⟨hy1, fun i hi => hy2 ⟨i, hi⟩, hy3⟩,
      fun ⟨hy1, hy2, hy3⟩ => ⟨⟨hy1, fun i => hy2 i.val i.property⟩, hy3⟩⟩
  rw [← heq]
  linarith

/-- Cumulative Alice and Bob error sets accumulated up to node `u`. -/
structure ErrorPair (n m : ℕ) where
  /-- Cumulative Alice error set. -/
  alice : Finset (Fin n → Fin m)
  /-- Cumulative Bob error set. -/
  bob : Finset (Fin n → Fin m → Bool)

variable {φ : CNF (Fin n)}

/-- Cumulative Alice and Bob error sets accumulated across nodes `0, …, u - 1` of a binary
`TriangleDag` solving `CnfSearch φ m`. -/
noncomputable def cumErrors (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch (n := n) φ m) s) : ℕ → ErrorPair n m
  | 0 => ⟨∅, ∅⟩
  | u + 1 =>
    let prev := cumErrors d hK hm D u
    if hu : u < s then
      ⟨prev.alice ∪ stepNodeXSet d hK hm (D.aliceWeight ⟨u, hu⟩) prev.alice,
       prev.bob ∪ stepNodeYSet (K := K) d (D.bobWeight ⟨u, hu⟩) prev.bob⟩
    else prev

/-- Both components of `cumErrors` grow monotonically along the topological node index. -/
theorem cumErrors_mono (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s) {u v : ℕ} (huv : u ≤ v) :
    (cumErrors d hK hm D u).alice ⊆ (cumErrors d hK hm D v).alice ∧
      (cumErrors d hK hm D u).bob ⊆ (cumErrors d hK hm D v).bob := by
  induction huv with
  | refl => exact ⟨Subset.rfl, Subset.rfl⟩
  | @step k _ ih =>
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
    · dsimp only [cumErrors]
      split_ifs <;> [exact subset_union_left; exact Subset.rfl]
    · dsimp only [cumErrors]
      split_ifs <;> [exact subset_union_left; exact Subset.rfl]

/-- Cardinality bounds on the cumulative Alice and Bob error sets after `u` topological steps. -/
theorem cumErrors_card_le (d : ℕ) (hn : n ≤ 2 ^ K) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s) (u : ℕ) :
    (cumErrors d hK hm D u).alice.card * 2 ^ (10 * K * d) ≤ u * (2 * m ^ n) ∧
      (cumErrors d hK hm D u).bob.card * 2 ^ (18 * K * d) ≤ u * 2 ^ (m * n) := by
  induction u with
  | zero => simp [cumErrors]
  | succ u ih =>
    have stepCard : ∀ {α : Type} [DecidableEq α] (prev step : Finset α) (W M : ℕ),
        prev.card * W ≤ u * M → step.card * W ≤ M → (prev ∪ step).card * W ≤ (u + 1) * M :=
      fun prev step W M h1 h2 =>
        calc (prev ∪ step).card * W ≤ (prev.card + step.card) * W :=
              Nat.mul_le_mul_right _ (card_union_le prev step)
          _ = prev.card * W + step.card * W := add_mul _ _ _
          _ ≤ u * M + M := Nat.add_le_add h1 h2
          _ = (u + 1) * M := by ring
    dsimp only [cumErrors]
    split_ifs with hu
    · exact ⟨stepCard _ _ _ _ ih.1 (stepNodeXSet_card_le d hK hm (D.aliceWeight ⟨u, hu⟩) _),
        stepCard _ _ _ _ ih.2 (stepNodeYSet_card_le d hn hK hm (D.bobWeight ⟨u, hu⟩) _)⟩
    · exact ⟨ih.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ u)),
        ih.2.trans (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩

/-- Every Alice input outside the cumulative error set after node `u` admits an `a_u`-maximal dense
piece witness disjoint from the error set before node `u`. -/
theorem stepNodeX_lookup_below (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s)
    {u : Fin s} {x : Fin n → Fin m} (hx : x ∉ (cumErrors d hK hm D (u.val + 1)).alice) :
    ∃ p : Piece n m,
      AlicePieceWitness K d (D.aliceWeight u) (univ \ (cumErrors d hK hm D u.val).alice) x p := by
  have hx' : x ∉ (cumErrors d hK hm D u.val).alice ∪
      stepNodeXSet d hK hm (D.aliceWeight u) (cumErrors d hK hm D u.val).alice := by
    simpa [cumErrors, dite_eq_left, u.isLt] using hx
  exact stepNodeXSet_lookup d hK hm (D.aliceWeight u) (cumErrors d hK hm D u.val).alice
    (fun h => hx' (mem_union_left _ h)) (fun h => hx' (mem_union_right _ h))

/-- Every Bob input outside the cumulative error set after node `u` has a large upper-tail fiber
consistent with any conditioning triple `(I, α, β)` of size at most `d / 46`. -/
theorem stepNodeY_below (d : ℕ) (hK : 1 ≤ K) (hm : m = 2 ^ (1000 * K))
    (D : TriangleDag (CnfSearch φ m) s)
    {u : Fin s} {I : Finset (Fin n)} {α : Fin n → Fin m} {β : Fin n → Bool}
    (hI : I.card ≤ d / 46) {y : Fin n → Fin m → Bool}
    (hy : y ∉ (cumErrors d hK hm D (u.val + 1)).bob)
    (hyAllow : ∀ i ∈ I, y i (α i) = β i) :
    2 ^ (m * n) ≤ 2 ^ (40 * K * d) *
      (((univ \ (cumErrors d hK hm D u.val).bob).filter fun y' =>
        (∀ i ∈ I, y' i (α i) = β i) ∧ D.bobWeight u y ≤ D.bobWeight u y')).card := by
  have hy' : y ∉ (cumErrors d hK hm D u.val).bob ∪
      stepNodeYSet (K := K) d (D.bobWeight u) (cumErrors d hK hm D u.val).bob := by
    simpa [cumErrors, dite_eq_left, u.isLt] using hy
  exact stepNodeYSet_lower (K := K) d (D.bobWeight u) (cumErrors d hK hm D u.val).bob hI
    (fun h => hy' (mem_union_left _ h)) (fun h => hy' (mem_union_right _ h)) hyAllow

end NodeErrorSets

end ErrorStripping

end Cslib.Communication.Lifting
