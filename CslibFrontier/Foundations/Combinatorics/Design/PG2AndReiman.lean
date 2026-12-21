/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Design.BruckRyserChowla
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.Notation

import CslibFrontier.Foundations.Combinatorics.SetFamily.PairwiseIntersection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Desarguesian `PG(2, F)` and Reiman's `K_{2,2}`-Free Bound

This module develops two complementary sides of finite projective plane incidence geometry without
`Real` (enforced by `assert_not_exists Real`):

1. **Desarguesian `PG(2, F)`:** computable, quotient-free canonical coordinates `PG2Coord F`,
   homogeneous representatives `pg2Vec`, and orthogonality incidence `pg2Inc F`, bridged to
   Mathlib's `Configuration.ofField` (`ℙ F (Fin 3 → F)`) to show that `pg2Inc F` realizes a
   projective plane of order `|F|` (`isProjectivePlaneDesign_pg2Inc`) attaining exact Reiman
   equality (`IsProjectivePlaneDesign.card_inc_eq`).
2. **Reiman's (1958) `K_{2,2}`-free bound and balanced equality characterization** [Reiman1958]:
   - `reiman_sq_card_inc_le`: general `m × n` bipartite inequality
     `E ^ 2 ≤ m * (n * (n - 1) + E)` via
     `Cslib.ForMathlib.Finset.sq_sum_card_le_card_mul_sum_sum_card_inter`.
   - `reiman_eq_iff_isProjectivePlaneDesign`: in the balanced (square) regime `|P| = |B| = v`
     with `4 ≤ v`, equality holds iff the incidence relation is a finite projective plane of order
     `q ≥ 2` with `v = q ^ 2 + q + 1`.

## Main definitions

* `Cslib.Combinatorics.Design.PG2Coord`: canonical coordinate type `(F × F) ⊕ F ⊕ Unit`.
* `Cslib.Combinatorics.Design.pg2Vec`: nonzero homogeneous representative in `Fin 3 → F`.
* `Cslib.Combinatorics.Design.pg2Inc`: point–line orthogonality incidence of `PG(2, F)`.

## Main results

* `Cslib.Combinatorics.Design.IsProjectivePlaneDesign.card_inc_eq`: incidence count
  `E = v * (q + 1)` and exact Reiman equality for any projective plane of order `q`.
* `Cslib.Combinatorics.Design.isProjectivePlaneDesign_pg2Inc`: Desarguesian `PG(2, F)` realizes
  a projective plane of order `|F|` and exact Reiman equality.
* `Cslib.Combinatorics.Design.reiman_sq_card_inc_le`: general `m × n` Reiman `K_{2,2}`-free
  incidence bound.
* `Cslib.Combinatorics.Design.reiman_eq_iff_isProjectivePlaneDesign`: projective-plane equality
  characterization in the balanced `|P| = |B| = v`, `4 ≤ v` regime.

## References

* [I. Reiman, *Über ein Problem von K. Zarankiewicz*][Reiman1958].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Design

open Cslib.ForMathlib.Finset (sq_sum_card_le_card_mul_sum_sum_card_inter)
open scoped BigOperators LinearAlgebra.Projectivization

/-- Quotient-free canonical coordinate set `(F × F) ⊕ F ⊕ Unit` of cardinality `q² + q + 1`. -/
abbrev PG2Coord (F : Type*) := (F × F) ⊕ F ⊕ Unit

/-- Representative nonzero homogeneous vector in `Fin 3 → F` (`![1, x, y]`, `![0, 1, y]`,
`![0, 0, 1]`). -/
@[expose] def pg2Vec {F : Type*} [Zero F] [One F] : PG2Coord F → Fin 3 → F
  | Sum.inl p => ![1, p.fst, p.snd]
  | Sum.inr (Sum.inl y) => ![0, 1, y]
  | Sum.inr (Sum.inr _) => ![0, 0, 1]

/-- Point–line orthogonality incidence of Desarguesian `PG(2, F)`. -/
@[expose] def pg2Inc (F : Type*) [Field F] [DecidableEq F] (p l : PG2Coord F) : Bool :=
  decide (∑ i : Fin 3, pg2Vec p i * pg2Vec l i = 0)

/-- Any finite projective plane of order `q` has `E = v * (q + 1)` incidences and attains exact
Reiman equality `E ^ 2 = v * (v * (v - 1) + E)`, where `v = q ^ 2 + q + 1`. -/
theorem IsProjectivePlaneDesign.card_inc_eq {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {q : ℕ} (hD : IsProjectivePlaneDesign inc q) :
    let v := q ^ 2 + q + 1
    let E := (Finset.univ.filter fun pb : P × B => inc pb.fst pb.snd = true).card
    E = v * (q + 1) ∧ E ^ 2 = v * (v * (v - 1) + E) := by
  intro v E
  have hE : E = v * (q + 1) := by
    have hprod : E = ∑ b : B, (Finset.univ.filter fun p : P => inc p b = true).card := by
      simp_rw [E, Finset.card_filter]
      exact Fintype.sum_prod_type_right _
    rw [hprod]
    simp_rw [hD.card_block, Finset.sum_const, Finset.card_univ, hD.card_blocks, smul_eq_mul]
    rfl
  refine ⟨hE, ?_⟩
  have hvm1 : v - 1 = q * (q + 1) := by
    dsimp only [v]
    ring_nf
    omega
  rw [hE, hvm1]
  ring

section PG2Helpers

private theorem pg2Vec_ne_zero {F : Type*} [Field F] (p : PG2Coord F) : pg2Vec p ≠ 0 := by
  intro h
  cases p with
  | inl _ => exact one_ne_zero (congrFun h 0)
  | inr r =>
    cases r with
    | inl _ => exact one_ne_zero (congrFun h 1)
    | inr _ => exact one_ne_zero (congrFun h 2)

private def pg2Normalize {F : Type*} [Field F] [DecidableEq F] (v : Fin 3 → F) : PG2Coord F :=
  if v 0 ≠ 0 then Sum.inl (v 1 / v 0, v 2 / v 0)
  else if v 1 ≠ 0 then Sum.inr (Sum.inl (v 2 / v 1))
  else Sum.inr (Sum.inr ())

private theorem pg2Normalize_smul {F : Type*} [Field F] [DecidableEq F] {v : Fin 3 → F}
    (hv : v ≠ 0) : ∃ c : F, c ≠ 0 ∧ c • pg2Vec (pg2Normalize v) = v := by
  dsimp only [pg2Normalize]
  by_cases h0 : v 0 ≠ 0
  · refine ⟨v 0, h0, funext fun i => ?_⟩
    fin_cases i <;> simp [h0, pg2Vec, mul_div_cancel₀ _ h0]
  · push Not at h0
    by_cases h1 : v 1 ≠ 0
    · refine ⟨v 1, h1, funext fun i => ?_⟩
      fin_cases i <;> simp [h0, h1, pg2Vec, mul_div_cancel₀ _ h1]
    · push Not at h1
      have h2 : v 2 ≠ 0 := fun h2 => hv (funext fun i => by fin_cases i <;> assumption)
      refine ⟨v 2, h2, funext fun i => ?_⟩
      fin_cases i <;> simp [h0, h1, pg2Vec]

private theorem pg2Normalize_smul_pg2Vec {F : Type*} [Field F] [DecidableEq F]
    (p : PG2Coord F) {c : F} (hc : c ≠ 0) : pg2Normalize (c • pg2Vec p) = p := by
  cases p with
  | inl a => simp [pg2Normalize, pg2Vec, hc, mul_div_cancel_left₀ _ hc]
  | inr r =>
    cases r with
    | inl y => simp [pg2Normalize, pg2Vec, hc, mul_div_cancel_left₀ _ hc]
    | inr u =>
      cases u
      simp [pg2Normalize, pg2Vec]

end PG2Helpers

/-- **Desarguesian `PG(2, F)`** over every finite field `F`: quotient-free `(q² + q + 1, q + 1, 1)`
projective plane achieving exact Reiman `K_{2,2}`-free equality. -/
theorem isProjectivePlaneDesign_pg2Inc (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    let q := Fintype.card F
    let v := q ^ 2 + q + 1
    let E := (Finset.univ.filter fun pl : PG2Coord F × PG2Coord F =>
      pg2Inc F pl.fst pl.snd = true).card
    IsProjectivePlaneDesign (pg2Inc F) q ∧
      E = v * (q + 1) ∧
      E ^ 2 = v * (v * (v - 1) + E) := by
  classical
  intro q v E
  let e : PG2Coord F ≃ ℙ F (Fin 3 → F) :=
    { toFun := fun p => Projectivization.mk F (pg2Vec p) (pg2Vec_ne_zero p)
      invFun := fun x => pg2Normalize x.rep
      left_inv := fun p => by
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp
          (Projectivization.mk_rep (Projectivization.mk F (pg2Vec p) (pg2Vec_ne_zero p)))
        dsimp only
        rw [← ha]
        exact pg2Normalize_smul_pg2Vec p a.ne_zero
      right_inv := fun x => by
        obtain ⟨c, hc, hscale⟩ := pg2Normalize_smul x.rep_ne_zero
        calc Projectivization.mk F (pg2Vec (pg2Normalize x.rep)) (pg2Vec_ne_zero _)
            = Projectivization.mk F x.rep x.rep_ne_zero :=
                ((Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨Units.mk0 c hc, hscale⟩).symm
          _ = x := Projectivization.mk_rep x }
  let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofEquiv (PG2Coord F) e
  have he_inc (p l : PG2Coord F) : pg2Inc F p l = true ↔ e p ∈ e l := by
    simp only [pg2Inc, decide_eq_true_eq, e, Equiv.coe_fn_mk, Configuration.ofField.mem_iff,
      Projectivization.orthogonal_mk, dotProduct]
  have hcard : Fintype.card (PG2Coord F) = v := by
    dsimp only [PG2Coord, v, q]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, sq]
    ring
  have hord : Configuration.ProjectivePlane.order (ℙ F (Fin 3 → F)) (ℙ F (Fin 3 → F)) = q := by
    have hp := Configuration.ProjectivePlane.card_points (ℙ F (Fin 3 → F)) (ℙ F (Fin 3 → F))
    rw [Fintype.card_congr e.symm, hcard] at hp
    dsimp only [v] at hp
    nlinarith
  have hD : IsProjectivePlaneDesign (pg2Inc F) q :=
    { card_points := hcard
      card_blocks := hcard
      card_block := fun l => by
        have hsub : (Finset.univ.filter fun p : PG2Coord F => pg2Inc F p l = true).card =
            Fintype.card { x : ℙ F (Fin 3 → F) // x ∈ e l } := by
          rw [← Fintype.card_subtype]
          exact Fintype.card_congr (Equiv.subtypeEquiv e fun p => he_inc p l)
        rw [hsub, ← Nat.card_eq_fintype_card]
        simpa only [hord, Configuration.pointCount] using
          Configuration.ProjectivePlane.pointCount_eq (ℙ F (Fin 3 → F)) (e l)
      card_inter := fun l₁ l₂ hne => by
        obtain ⟨x, ⟨hx₁, hx₂⟩, huniq⟩ := Configuration.HasPoints.existsUnique_point
          (ℙ F (Fin 3 → F)) (ℙ F (Fin 3 → F)) (e l₁) (e l₂) (e.injective.ne hne)
        have hflt : Finset.univ.filter (fun p : PG2Coord F =>
            pg2Inc F p l₁ = true ∧ pg2Inc F p l₂ = true) = {e.symm x} := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, he_inc]
          exact ⟨fun ⟨h₁, h₂⟩ =>
              e.injective (by rw [e.apply_symm_apply]; exact huniq (e p) ⟨h₁, h₂⟩),
            fun h => by
              rw [h, e.apply_symm_apply]
              exact ⟨hx₁, hx₂⟩⟩
        rw [hflt, Finset.card_singleton] }
  exact ⟨hD, hD.card_inc_eq⟩

section ReimanHelpers

private theorem eq_of_sq_sum_eq_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (heq : (∑ i : ι, f i) ^ 2 = Fintype.card ι * ∑ i : ι, f i ^ 2) (i j : ι) :
    f i = f j := by
  have hZ : (∑ k : ι, (f k : ℤ)) ^ 2 = (Fintype.card ι : ℤ) * ∑ k : ι, (f k : ℤ) ^ 2 := by
    exact_mod_cast heq
  have hzero : ∑ a : ι, ∑ b : ι, ((f a : ℤ) - (f b : ℤ)) ^ 2 = 0 := by
    have h1 (a b : ι) : ((f a : ℤ) - (f b : ℤ)) ^ 2 =
        (f a : ℤ) ^ 2 + (f b : ℤ) ^ 2 - 2 * ((f a : ℤ) * (f b : ℤ)) := by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    linarith
  have hi : ∑ b : ι, ((f i : ℤ) - (f b : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hzero i (Finset.mem_univ i)
  have hij : ((f i : ℤ) - (f j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
  exact Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp hij))

private theorem sum_inter_eq_inc_add_offDiag {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    [DecidableEq P] [DecidableEq B] (inc : P → B → Bool) :
    let blk : B → Finset P := fun b => Finset.univ.filter fun p => inc p b = true
    let E := (Finset.univ.filter fun pb : P × B => inc pb.fst pb.snd = true).card
    ∑ b₁ : B, ∑ b₂ : B, (blk b₁ ∩ blk b₂).card =
      E + ∑ b₁ : B, ∑ b₂ ∈ Finset.univ.erase b₁,
        (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card := by
  intro blk E
  have hE : E = ∑ b : B, (blk b).card := by
    simp_rw [E, blk, Finset.card_filter]
    exact Fintype.sum_prod_type_right _
  have hblk_inter (b₁ b₂ : B) :
      blk b₁ ∩ blk b₂ = Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true := by
    ext p
    simp [blk]
  have hsplit (b₁ : B) : ∑ b₂ : B, (blk b₁ ∩ blk b₂).card =
      (blk b₁).card + ∑ b₂ ∈ Finset.univ.erase b₁,
        (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁), Finset.inter_self]
    congr 1
    exact Finset.sum_congr rfl fun b₂ _ => congrArg Finset.card (hblk_inter b₁ b₂)
  simp_rw [hsplit, Finset.sum_add_distrib, ← hE]

end ReimanHelpers

/-- **Reiman's (1958) `K_{2,2}`-Free Bound** [Reiman1958] for arbitrary bipartite dimensions
`|P| = m` and `|B| = n`: if every two distinct blocks in `B` share at most one point in `P`, then
the incidence count `E` satisfies `E ^ 2 ≤ m * (n * (n - 1) + E)`. -/
theorem reiman_sq_card_inc_le {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) {m n : ℕ} (hP : Fintype.card P = m) (hB : Fintype.card B = n)
    (hK22 : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
      (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card ≤ 1) :
    let E := (Finset.univ.filter fun pb : P × B => inc pb.fst pb.snd = true).card
    E ^ 2 ≤ m * (n * (n - 1) + E) := by
  classical
  intro E
  let blk : B → Finset P := fun b => Finset.univ.filter fun p => inc p b = true
  have hE : E = ∑ b : B, (blk b).card := by
    simp_rw [E, blk, Finset.card_filter]
    exact Fintype.sum_prod_type_right _
  have hcs : E ^ 2 ≤ m * ∑ b₁ : B, ∑ b₂ : B, (blk b₁ ∩ blk b₂).card := by
    rw [hE, ← hP, ← Finset.card_univ]
    exact sq_sum_card_le_card_mul_sum_sum_card_inter Finset.univ blk
      fun _ _ => Finset.subset_univ _
  have hoff : ∑ b₁ : B, ∑ b₂ ∈ Finset.univ.erase b₁,
      (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card ≤ n * (n - 1) := by
    calc _ ≤ ∑ b₁ : B, ∑ _b₂ ∈ Finset.univ.erase b₁, 1 := Finset.sum_le_sum fun b₁ _ =>
            Finset.sum_le_sum fun b₂ hb₂ => hK22 b₁ b₂ (Finset.ne_of_mem_erase hb₂).symm
      _ = n * (n - 1) := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, hB, smul_eq_mul, mul_one]
  have hsplit : ∑ b₁ : B, ∑ b₂ : B, (blk b₁ ∩ blk b₂).card =
      E + ∑ b₁ : B, ∑ b₂ ∈ Finset.univ.erase b₁,
        (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card :=
    sum_inter_eq_inc_add_offDiag inc
  exact hcs.trans (Nat.mul_le_mul_left m (by omega))

/-- **Balanced Reiman Equality Characterization** [Reiman1958]: in the balanced (square) regime
`|P| = |B| = v` with `4 ≤ v`, a `K_{2,2}`-free incidence relation attains equality in Reiman's
bound `E ^ 2 ≤ v * (v * (v - 1) + E)` iff it is a finite projective plane of order `q ≥ 2` with
`v = q ^ 2 + q + 1`. -/
theorem reiman_eq_iff_isProjectivePlaneDesign {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) {v : ℕ} (hP : Fintype.card P = v) (hB : Fintype.card B = v)
    (hv4 : 4 ≤ v)
    (hK22 : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
      (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card ≤ 1) :
    let E := (Finset.univ.filter fun pb : P × B => inc pb.fst pb.snd = true).card
    E ^ 2 = v * (v * (v - 1) + E) ↔
      ∃ q : ℕ, 2 ≤ q ∧ v = q ^ 2 + q + 1 ∧ IsProjectivePlaneDesign inc q := by
  classical
  intro E
  refine ⟨fun heq => ?_, fun ⟨q, _, hv_q, hD⟩ => hv_q ▸ hD.card_inc_eq.2⟩
  let blk : B → Finset P := fun b => Finset.univ.filter fun p => inc p b = true
  let r : P → ℕ := fun p => (Finset.univ.filter fun b : B => inc p b = true).card
  let inter (b₁ b₂ : B) : ℕ :=
    (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card
  have hE_sum : E = ∑ p : P, r p := by
    simp_rw [E, r, Finset.card_filter]
    exact Fintype.sum_prod_type _
  have hsum_sq_eq_inter : ∑ p : P, r p ^ 2 = ∑ b₁ : B, ∑ b₂ : B, (blk b₁ ∩ blk b₂).card := by
    have h1 (b₁ : B) : ∑ b₂ : B, (blk b₁ ∩ blk b₂).card = ∑ p ∈ blk b₁, r p := by
      have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Finset.univ) (t := blk b₁) (fun b₂ p => inc p b₂ = true)
      have hL (b₂ : B) : ((blk b₁).bipartiteAbove (fun b₂ p => inc p b₂ = true) b₂).card =
          (blk b₁ ∩ blk b₂).card := congrArg Finset.card <| by
        ext p
        simp [Finset.bipartiteAbove, blk]
      simpa only [hL, Finset.bipartiteBelow, r] using hdc
    simp_rw [h1]
    have h2 := Finset.sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
      (s := Finset.univ) (t := Finset.univ) (fun b₁ p => inc p b₁ = true) (fun _ p => r p)
    simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow, blk, r, Finset.sum_const,
      smul_eq_mul, sq] using h2.symm
  have hoff_sum_le : ∑ b₁ : B, ∑ b₂ ∈ Finset.univ.erase b₁, inter b₁ b₂ ≤
      ∑ b₁ : B, ∑ _b₂ ∈ Finset.univ.erase b₁, 1 := Finset.sum_le_sum fun b₁ _ =>
    Finset.sum_le_sum fun b₂ hb₂ => hK22 b₁ b₂ (Finset.ne_of_mem_erase hb₂).symm
  have hoff_rhs : ∑ b₁ : B, ∑ _b₂ ∈ Finset.univ.erase b₁, (1 : ℕ) = v * (v - 1) := by
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      hB, smul_eq_mul, mul_one]
  have hsum_split : ∑ b₁ : B, ∑ b₂ : B, (blk b₁ ∩ blk b₂).card =
      E + ∑ b₁ : B, ∑ b₂ ∈ Finset.univ.erase b₁, inter b₁ b₂ := sum_inter_eq_inc_add_offDiag inc
  have hcs : E ^ 2 ≤ v * ∑ p : P, r p ^ 2 := by
    rw [hE_sum, ← hP]
    simpa only [Finset.card_univ, Nat.cast_id] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := r))
  have hcs_eq : E ^ 2 = v * ∑ p : P, r p ^ 2 :=
    le_antisymm hcs (heq ▸ Nat.mul_le_mul_left v (by omega))
  have hoff_eq : ∑ b₁ : B, ∑ b₂ ∈ Finset.univ.erase b₁, inter b₁ b₂ = v * (v - 1) := by
    have hsq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < v) (hcs_eq.symm.trans heq)
    omega
  have hr_const : ∀ p₁ p₂ : P, r p₁ = r p₂ :=
    eq_of_sq_sum_eq_card_mul_sum_sq r (hE_sum ▸ hP.symm ▸ hcs_eq)
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp (hP.symm ▸ (by omega : 0 < v))
  set r₀ : ℕ := r p₀
  have hE_vr : E = v * r₀ := by
    rw [hE_sum, Finset.sum_congr rfl fun p _ => hr_const p p₀, Finset.sum_const, Finset.card_univ,
      hP, smul_eq_mul]
  set q : ℕ := r₀ - 1
  have hv_q : v = q ^ 2 + q + 1 := by
    have hquad : r₀ ^ 2 = v - 1 + r₀ :=
      Nat.eq_of_mul_eq_mul_left (by nlinarith : 0 < v ^ 2) (by nlinarith [hE_vr, heq])
    have hv1 : (v - 1) + 1 = v := by omega
    have hr₀_pos : 1 ≤ r₀ := by nlinarith
    have hr₀ : r₀ = q + 1 := by omega
    nlinarith
  have hq2 : 2 ≤ q := by nlinarith
  have hinter : ∀ b₁ b₂ : B, b₁ ≠ b₂ → inter b₁ b₂ = 1 := by
    intro b₁ b₂ hne
    by_contra hne1
    have hlt_inner : ∑ b₂' ∈ Finset.univ.erase b₁, inter b₁ b₂' <
        ∑ _b₂' ∈ Finset.univ.erase b₁, 1 := Finset.sum_lt_sum
      (fun b₂' hb₂' => hK22 b₁ b₂' (Finset.ne_of_mem_erase hb₂').symm)
      ⟨b₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b₂⟩,
        lt_of_le_of_ne (hK22 b₁ b₂ hne) hne1⟩
    have hlt_all : ∑ b₁' : B, ∑ b₂' ∈ Finset.univ.erase b₁', inter b₁' b₂' <
        ∑ b₁' : B, ∑ _b₂' ∈ Finset.univ.erase b₁', 1 :=
      Finset.sum_lt_sum (fun b₁' _ => Finset.sum_le_sum fun b₂' hb₂' =>
        hK22 b₁' b₂' (Finset.ne_of_mem_erase hb₂').symm) ⟨b₁, Finset.mem_univ b₁, hlt_inner⟩
    omega
  have hblk_card (b : B) : (blk b).card = q + 1 := by
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := Finset.univ.erase b) (t := blk b) (fun b' p => inc p b' = true)
    have hL : ∑ b' ∈ Finset.univ.erase b,
        ((blk b).bipartiteAbove (fun b' p => inc p b' = true) b').card = (q + 1) * q := by
      rw [Finset.sum_congr rfl fun b' hb' => by
        simpa only [Finset.bipartiteAbove, blk, Finset.filter_filter] using
          hinter b b' (Finset.ne_of_mem_erase hb').symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, hB,
        smul_eq_mul, mul_one, hv_q]
      ring_nf
      omega
    have hR : ∑ p ∈ blk b,
        ((Finset.univ.erase b).bipartiteBelow (fun b' p => inc p b' = true) p).card =
        (blk b).card * q := by
      rw [Finset.sum_congr rfl fun p hp => ?_, Finset.sum_const, smul_eq_mul]
      have hmem : b ∈ Finset.univ.filter (fun b' : B => inc p b' = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hp).2⟩
      rw [Finset.bipartiteBelow, Finset.filter_erase, Finset.card_erase_of_mem hmem]
      exact congrArg (· - 1) (hr_const p p₀)
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) (hR.symm.trans (hdc.symm.trans hL))
  exact ⟨q, hq2, hv_q, ⟨by rw [hP, hv_q], by rw [hB, hv_q], hblk_card, hinter⟩⟩

/-! ### Non-vacuity and boundary witnesses -/

section Examples

private example :
    IsProjectivePlaneDesign (pg2Inc (ZMod 2)) 2 ∧
      (Finset.univ.filter fun pl : PG2Coord (ZMod 2) × PG2Coord (ZMod 2) =>
        pg2Inc (ZMod 2) pl.fst pl.snd = true).card = 21 := by
  have h := isProjectivePlaneDesign_pg2Inc (ZMod 2)
  simpa only [ZMod.card] using ⟨h.1, h.2.1⟩

private example :
    let inc : Fin 3 → Fin 4 → Bool := fun p b => p.val < 2 && b.val < 2 && p.val == b.val
    let E := (Finset.univ.filter fun pb : Fin 3 × Fin 4 => inc pb.fst pb.snd = true).card
    E ^ 2 ≤ 3 * (4 * (4 - 1) + E) :=
  reiman_sq_card_inc_le (fun (p : Fin 3) (b : Fin 4) => p.val < 2 && b.val < 2 && p.val == b.val)
    (Fintype.card_fin 3) (Fintype.card_fin 4) (by decide)

end Examples

end Cslib.Combinatorics.Design
