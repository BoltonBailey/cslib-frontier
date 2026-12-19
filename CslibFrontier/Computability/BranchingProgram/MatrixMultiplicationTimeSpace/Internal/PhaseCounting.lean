/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Encodings
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.RankProperty
import CslibFrontier.Foundations.Data.Matrix.Card
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Subcube Kernel-Shift Counting and Phase Slicing (Internal)

Provides the common subcube kernel-shift counting engine, decision-tree phase induction over
`MultiOutputBranchingProgram.emitFromState`, query-time/size floor, union-bound extraction, and
linear tradeoff scaling shared by `MatrixMultiplicationTimeSpace.Labeled` and
`MatrixMultiplicationTimeSpace.Ordered`.
-/

public section

namespace Cslib.BranchingPrograms.MatrixMultiplicationTimeSpace.Internal

open Finset _root_.Matrix Cslib.BranchingPrograms
open scoped BigOperators

/-- Subcube of `n × p` matrices matching a partial assignment `ρ : Fin n × Fin p → Option F`. -/
noncomputable def subcube {n p : ℕ} {F : Type*} [Fintype F]
    (ρ : Fin n × Fin p → Option F) : Finset (Matrix (Fin n) (Fin p) F) :=
  open scoped Classical in
  Finset.univ.filter fun B => ∀ u a, ρ u = some a → B u.1 u.2 = a

@[local simp]
private theorem mem_subcube_iff {n p : ℕ} {F : Type*} [Fintype F]
    {ρ : Fin n × Fin p → Option F} {B : Matrix (Fin n) (Fin p) F} :
    B ∈ subcube ρ ↔ ∀ u a, ρ u = some a → B u.1 u.2 = a := by
  classical
  simp [subcube]

/-- Number of coordinates fixed by a partial assignment `ρ`. -/
def domCard {n p : ℕ} {F : Type*} (ρ : Fin n × Fin p → Option F) : ℕ :=
  (Finset.univ.filter fun u : Fin n × Fin p => (ρ u).isSome).card

private noncomputable def subcubeEquiv {n p : ℕ} {F : Type*} [Fintype F]
    (ρ : Fin n × Fin p → Option F) :
    {B : Matrix (Fin n) (Fin p) F // B ∈ subcube ρ} ≃
      ∀ j : Fin p, {k : Fin n // ρ (k, j) = none} → F where
  toFun := fun ⟨B, _⟩ j k => B k.val j
  invFun := fun g =>
    ⟨fun k j => match h : ρ (k, j) with
        | none => g j ⟨k, h⟩
        | some a => a,
      mem_subcube_iff.mpr fun ⟨k, j⟩ a ha => by
        dsimp only
        split <;> simp_all⟩
  left_inv := fun ⟨B, hB⟩ => Subtype.ext <| Matrix.ext fun k j => by
    dsimp only
    split
    · rfl
    · next a ha => exact (mem_subcube_iff.mp hB (k, j) a ha).symm
  right_inv := fun g => funext fun j => funext fun ⟨k, hk⟩ => by
    dsimp only
    split
    · rfl
    · next a ha => exact absurd ha (by simp [hk])

private theorem card_subcube_eq_prod {n p : ℕ} {F : Type*} [Fintype F]
    (ρ : Fin n × Fin p → Option F) :
    (subcube ρ).card =
      ∏ j : Fin p,
        (Fintype.card F) ^ (Finset.univ.filter fun k : Fin n => ρ (k, j) = none).card := by
  classical
  rw [← Fintype.card_coe, Fintype.card_congr (subcubeEquiv ρ), Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => by rw [Fintype.card_fun, Fintype.card_subtype]

private theorem card_subcube_col_free_ge {n p h : ℕ} {F : Type*}
    (ρ : Fin n × Fin p → Option F) (hdom : domCard ρ ≤ h) (j : Fin p) :
    n - h ≤ (Finset.univ.filter fun k : Fin n => ρ (k, j) = none).card := by
  classical
  have hcomp : (Finset.univ.filter fun k : Fin n => ¬ ρ (k, j) = none).card ≤ domCard ρ :=
    Finset.card_le_card_of_injOn (fun k => (k, j))
      (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h => congrArg Prod.fst h)
  have hpart : (Finset.univ.filter fun k : Fin n => ρ (k, j) = none).card +
      (Finset.univ.filter fun k : Fin n => ¬ ρ (k, j) = none).card = n := by
    rw [← Finset.compl_filter, Finset.card_add_card_compl, Fintype.card_fin]
  omega

private theorem sum_card_slice_rows_eq {n p : ℕ} (E : Finset (Fin n × Fin p)) :
    ∑ j : Fin p, (Finset.univ.filter fun i : Fin n => (i, j) ∈ E).card = E.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun j _ => Finset.card_bij (fun i _ => (i, j))
    (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, rfl⟩)
    (fun _ _ _ _ h => congrArg Prod.fst h)
    (fun ⟨i, j'⟩ hu => by
      have ⟨hE', hj'⟩ := Finset.mem_filter.mp hu
      subst hj'
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE'⟩, rfl⟩)

open scoped Classical in
private theorem sub_col_mem_ker_of_sound {n p : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} {ρ : Fin n × Fin p → Option F}
    {L : List ((Fin n × Fin p) × F)} {B B₀ : Matrix (Fin n) (Fin p) F}
    (hBρ : B ∈ subcube ρ) (hB₀ρ : B₀ ∈ subcube ρ)
    (hBL : ∀ i j v, ((i, j), v) ∈ L → v = (A * B) i j)
    (hB₀L : ∀ i j v, ((i, j), v) ∈ L → v = (A * B₀) i j) (j : Fin p) :
    let Ej : Finset (Fin n) := Finset.univ.filter fun i => (i, j) ∈ (L.map Prod.fst).toFinset
    let Uj : Finset (Fin n) := Finset.univ.filter fun k => ρ (k, j) = none
    (fun k : Uj => B k.val j - B₀ k.val j) ∈
      LinearMap.ker (A.submatrix (fun i : Ej => i.val) (fun k : Uj => k.val)).mulVecLin := by
  intro Ej Uj
  rw [LinearMap.mem_ker]
  ext ⟨i, hi⟩
  rcases List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hi).2) with
    ⟨⟨⟨i', j'⟩, v⟩, hvL, heq⟩
  dsimp only at heq
  cases heq
  have hdiff : ∑ k : Fin n, A i k * (B k j - B₀ k j) = 0 := by
    have : (A * B) i j - (A * B₀) i j = 0 := by
      rw [← hBL i j v hvL, ← hB₀L i j v hvL, sub_self]
    simpa [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib] using this
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Pi.zero_apply]
  rw [← hdiff, ← Finset.sum_subset (Finset.subset_univ Uj)]
  · exact Finset.sum_coe_sort Uj fun k => A i k * (B k j - B₀ k j)
  · intro k _ hkU
    cases hρ : ρ (k, j) with
    | none => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hρ⟩ : k ∈ Uj) hkU
    | some a =>
      simp [mem_subcube_iff.mp hBρ (k, j) a hρ, mem_subcube_iff.mp hB₀ρ (k, j) a hρ]

open scoped Classical in
private theorem card_good_le_prod_ker {n p : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (ρ : Fin n × Fin p → Option F)
    (L : List ((Fin n × Fin p) × F)) {B₀ : Matrix (Fin n) (Fin p) F}
    (hB₀ : B₀ ∈ (subcube ρ).filter fun B => ∀ i j v, ((i, j), v) ∈ L → v = (A * B) i j) :
    let Ej (j : Fin p) : Finset (Fin n) :=
      Finset.univ.filter fun i => (i, j) ∈ (L.map Prod.fst).toFinset
    let Uj (j : Fin p) : Finset (Fin n) := Finset.univ.filter fun k => ρ (k, j) = none
    ((subcube ρ).filter fun B => ∀ i j v, ((i, j), v) ∈ L → v = (A * B) i j).card ≤
      ∏ j : Fin p,
        (Fintype.card F) ^
          ((Uj j).card - (A.submatrix (fun i : Ej j => i.val) (fun k : Uj j => k.val)).rank) := by
  classical
  intro Ej Uj
  set good := (subcube ρ).filter fun B => ∀ i j v, ((i, j), v) ∈ L → v = (A * B) i j
  let Mj (j : Fin p) : Matrix (Ej j) (Uj j) F := A.submatrix (fun i => i.val) (fun k => k.val)
  have hB₀_mem := Finset.mem_filter.mp hB₀
  let toKer : {B // B ∈ good} → ∀ j : Fin p, LinearMap.ker (Mj j).mulVecLin := fun ⟨B, hB⟩ j =>
    ⟨fun k => B k.val j - B₀ k.val j,
      sub_col_mem_ker_of_sound (Finset.mem_filter.mp hB).1 hB₀_mem.1
        (Finset.mem_filter.mp hB).2 hB₀_mem.2 j⟩
  have hinj : Function.Injective toKer := fun ⟨B₁, hB₁⟩ ⟨B₂, hB₂⟩ heq => by
    have hsub : subcubeEquiv ρ ⟨B₁, (Finset.mem_filter.mp hB₁).1⟩ =
        subcubeEquiv ρ ⟨B₂, (Finset.mem_filter.mp hB₂).1⟩ := funext fun j => funext fun k =>
      sub_left_inj.mp <| congrFun (congrArg Subtype.val (congrFun heq j))
        ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.property⟩⟩
    exact Subtype.ext (congrArg (Subtype.val : {B // B ∈ subcube ρ} → _)
      ((subcubeEquiv ρ).injective hsub))
  rw [← Fintype.card_coe]
  calc Fintype.card {B // B ∈ good}
      ≤ Fintype.card (∀ j : Fin p, LinearMap.ker (Mj j).mulVecLin) :=
        Fintype.card_le_of_injective toKer hinj
    _ = ∏ j : Fin p, Fintype.card (LinearMap.ker (Mj j).mulVecLin) := Fintype.card_pi
    _ = ∏ j : Fin p, (Fintype.card F) ^ ((Uj j).card - (Mj j).rank) :=
        Finset.prod_congr rfl fun j _ => by
          rw [LinearMap.card_ker_eq_pow_sub_finrank, Matrix.finrank_range_mulVecLin,
            Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

open scoped Classical in
/-- Single-leaf column-by-column kernel-shift bound (pure `ℕ`). -/
theorem card_subcube_sound_mul_pow_le {n p h c K : ℕ} {F : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hA : HasSubmatrixRankProperty A h c) (hc : 1 ≤ c)
    (ρ : Fin n × Fin p → Option F) (hdom : domCard ρ ≤ h)
    (L : List ((Fin n × Fin p) × F)) (hL : c * K ≤ (L.map Prod.fst).toFinset.card) :
    ((subcube ρ).filter fun B => ∀ i j v, ((i, j), v) ∈ L → v = (A * B) i j).card *
        (Fintype.card F) ^ K ≤
      (subcube ρ).card := by
  classical
  set good := (subcube ρ).filter fun B => ∀ i j v, ((i, j), v) ∈ L → v = (A * B) i j
  rcases good.eq_empty_or_nonempty with hemp | ⟨B₀, hB₀⟩
  · simp [hemp]
  let Ej (j : Fin p) : Finset (Fin n) :=
    Finset.univ.filter fun i => (i, j) ∈ (L.map Prod.fst).toFinset
  let Uj (j : Fin p) : Finset (Fin n) := Finset.univ.filter fun k => ρ (k, j) = none
  let Mj (j : Fin p) : Matrix (Ej j) (Uj j) F := A.submatrix (fun i => i.val) (fun k => k.val)
  have hK_le : K ≤ ∑ j : Fin p, (Mj j).rank :=
    Nat.le_of_mul_le_mul_left (by
      calc c * K ≤ (L.map Prod.fst).toFinset.card := hL
        _ = ∑ j : Fin p, (Ej j).card := (sum_card_slice_rows_eq _).symm
        _ ≤ ∑ j : Fin p, c * (Mj j).rank := Finset.sum_le_sum fun j _ =>
            (hasSubmatrixRankProperty_iff A h c).mp hA (Ej j) (Uj j)
              (card_subcube_col_free_ge ρ hdom j)
        _ = c * ∑ j : Fin p, (Mj j).rank := (Finset.mul_sum _ _ _).symm) (by omega)
  calc good.card * (Fintype.card F) ^ K
      ≤ good.card * (Fintype.card F) ^ (∑ j : Fin p, (Mj j).rank) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hK_le)
    _ ≤ (∏ j : Fin p, (Fintype.card F) ^ ((Uj j).card - (Mj j).rank)) *
          (∏ j : Fin p, (Fintype.card F) ^ (Mj j).rank) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Nat.mul_le_mul_right _ (card_good_le_prod_ker ρ L hB₀)
    _ = ∏ j : Fin p, (Fintype.card F) ^ (Uj j).card := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_add, Nat.sub_add_cancel (by
          simpa [Fintype.card_coe] using Matrix.rank_le_card_width (Mj j))]
    _ = (subcube ρ).card := (card_subcube_eq_prod ρ).symm

private theorem domCard_update_some {n p : ℕ} {F : Type*}
    (ρ : Fin n × Fin p → Option F) {u : Fin n × Fin p} (hu : ρ u = none) (a : F) :
    domCard (Function.update ρ u (some a)) = domCard ρ + 1 := by
  classical
  have hset : (Finset.univ.filter fun w => (Function.update ρ u (some a) w).isSome) =
      insert u (Finset.univ.filter fun w => (ρ w).isSome) := by
    ext w
    by_cases hwu : w = u
    · subst hwu
      simp
    · simp [hwu]
  rw [domCard, hset, Finset.card_insert_of_notMem (by simp [hu])]
  rfl

private theorem card_subcube_partition {n p : ℕ} {F : Type*} [Fintype F]
    (ρ : Fin n × Fin p → Option F) (u : Fin n × Fin p) (hu : ρ u = none)
    (P : Matrix (Fin n) (Fin p) F → Prop) [DecidablePred P] :
    ((subcube ρ).filter P).card =
      ∑ a : F, ((subcube (Function.update ρ u (some a))).filter P).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun B => B u.1 u.2) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun a _ => congrArg Finset.card ?_
  ext B
  simp only [Finset.mem_filter, mem_subcube_iff]
  refine ⟨fun ⟨⟨hB, hP⟩, hBu⟩ => ⟨fun w b hb => ?_, hP⟩,
    fun ⟨hB, hP⟩ => ⟨⟨fun w b hb => ?_, hP⟩, hB u a (by simp)⟩⟩
  · by_cases hwu : w = u
    · subst hwu
      simp_all
    · exact hB w b (by rwa [Function.update_of_ne hwu] at hb)
  · by_cases hwu : w = u
    · subst hwu
      simp [hu] at hb
    · exact hB w b (by rwa [Function.update_of_ne hwu])

private theorem card_emitFromState_bad_of_leaf {n p h K : ℕ} {F Out : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F Out)
    (Ok : List Out → Matrix (Fin n) (Fin p) F → Prop) [∀ L, DecidablePred (Ok L)]
    (hleaf : ∀ (ρ : Fin n × Fin p → Option F), domCard ρ ≤ h → ∀ L : List Out,
      ((subcube ρ).filter fun B => Ok L B).card * (Fintype.card F) ^ K ≤ (subcube ρ).card) :
    ∀ (rem : ℕ) (v : Fin P.size) (ρ : Fin n × Fin p → Option F) (acc : List Out),
      domCard ρ + rem ≤ h →
      ((subcube ρ).filter fun B =>
          Ok (acc ++ P.emitFromState (matPairInput A B) (v, false) rem) B).card *
        (Fintype.card F) ^ K ≤
      (subcube ρ).card
  | 0, _, ρ, acc, hdom => by
    simp only [MultiOutputBranchingProgram.emitFromState_zero, List.append_nil]
    exact hleaf ρ (by omega) acc
  | rem + 1, v, ρ, acc, hdom => by
    cases hst : P.nodes.stepOf v with
    | sink out =>
      simp_rw [P.emitFromState_sink _ rem hst]
      exact hleaf ρ (by omega) (acc ++ out)
    | branch idx em next =>
      simp_rw [P.emitFromState_branch _ rem hst]
      cases idx with
      | inl ik =>
        rcases ik with ⟨i, k⟩
        simp only [matPairInput_inl, ← List.append_assoc]
        exact card_emitFromState_bad_of_leaf A P Ok hleaf rem (next (A i k)) ρ
          (acc ++ em (A i k)) (by omega)
      | inr u =>
        have hstep {ρ' : Fin n × Fin p → Option F} {a : F} (hρ' : ρ' u = some a)
            (hd : domCard ρ' + rem ≤ h) :
            ((subcube ρ').filter fun B =>
                Ok (acc ++ (em (matPairInput A B (.inr u)) ++
                  P.emitFromState (matPairInput A B)
                    (next (matPairInput A B (.inr u)), false) rem)) B).card *
              (Fintype.card F) ^ K ≤ (subcube ρ').card := by
          rw [Finset.filter_congr fun B hB => by
            rw [matPairInput_inr, mem_subcube_iff.mp hB u a hρ', ← List.append_assoc]]
          exact card_emitFromState_bad_of_leaf A P Ok hleaf rem (next a) ρ' (acc ++ em a) hd
        cases hρ : ρ u with
        | some a => exact hstep hρ (by omega)
        | none =>
          rw [card_subcube_partition ρ u hρ, Finset.sum_mul]
          calc _ ≤ ∑ a : F, (subcube (Function.update ρ u (some a))).card :=
                Finset.sum_le_sum fun a _ => hstep (Function.update_self u (some a) ρ) (by
                  rw [domCard_update_some ρ hρ a]
                  omega)
            _ = (subcube ρ).card := by
                simpa using (card_subcube_partition ρ u hρ (fun _ => True)).symm

/-- Global phase-counting bound from any subcube-leaf estimate for `emitFromState`. -/
theorem card_emitFromState_bad_univ_of_leaf {n p h K : ℕ} {F Out : Type*} [Fintype F]
    (A : Matrix (Fin n) (Fin n) F)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F Out)
    (Ok : List Out → Matrix (Fin n) (Fin p) F → Prop) [∀ L, DecidablePred (Ok L)]
    (hleaf : ∀ (ρ : Fin n × Fin p → Option F), domCard ρ ≤ h → ∀ L : List Out,
      ((subcube ρ).filter fun B => Ok L B).card * (Fintype.card F) ^ K ≤ (subcube ρ).card)
    (v : Fin P.size) :
    (Finset.univ.filter fun B : Matrix (Fin n) (Fin p) F =>
        Ok (P.emitFromState (matPairInput A B) (v, false) h) B).card *
      (Fintype.card F) ^ K ≤
    (Fintype.card F) ^ (n * p) := by
  have hsub_none : subcube (n := n) (p := p) (F := F) (fun _ => none) = Finset.univ := by
    ext B
    simp
  have hdom_none : domCard (n := n) (p := p) (F := F) (fun _ => none) = 0 := by simp [domCard]
  have hv := card_emitFromState_bad_of_leaf A P Ok hleaf h v (fun _ => none) [] (by
    rw [hdom_none]
    omega)
  simpa only [List.nil_append, hsub_none, Finset.card_univ, Cslib.Matrix.card_eq_pow,
    Fintype.card_fin] using hv

private theorem queriedCoords_eq_of_eq_on_queriedCoords {ι α Out : Type*} [DecidableEq ι]
    {x y : ι → α} :
    ∀ {n : ℕ} (P : MultiOutputBranchingProgram.Nodes ι α Out n) (v : Fin n),
      (∀ i ∈ P.queriedCoords x v, y i = x i) → P.queriedCoords y v = P.queriedCoords x v
  | _, .empty, v, _ => v.elim0
  | _, .node P step, v, h => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink _ => simp [MultiOutputBranchingProgram.Nodes.queriedCoords]
      | branch i _ next =>
        simp only [MultiOutputBranchingProgram.Nodes.queriedCoords, Fin.lastCases_last,
          Finset.mem_insert] at h ⊢
        rw [h i (Or.inl rfl)]
        congr 1
        exact queriedCoords_eq_of_eq_on_queriedCoords P (next (x i)) fun j hj => h j (Or.inr hj)
    | cast u =>
      simp only [MultiOutputBranchingProgram.Nodes.queriedCoords, Fin.lastCases_castSucc] at h ⊢
      exact queriedCoords_eq_of_eq_on_queriedCoords P u h

/-- Strict mass inequality for the full matrix space (`1 > 1 / |F|`). -/
theorem pow_lt_card_mul_univ {n p : ℕ} {F : Type*} [Field F] [Fintype F] :
    Fintype.card F ^ (n * p) <
      Fintype.card F * (Finset.univ : Finset (Matrix (Fin n) (Fin p) F)).card := by
  rw [Finset.card_univ, Cslib.Matrix.card_eq_pow, Fintype.card_fin, Fintype.card_fin]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
    (show 1 < Fintype.card F from Fintype.one_lt_card)
    (show 0 < Fintype.card F ^ (n * p) by positivity)

/-- Unified query-time and DAG-size floor `n * p ≤ T` and `n * p + 1 ≤ P.size` for any
branching program whose output determines `A * B` on strictly more than `1 / |F|` of right
factors `B`. -/
theorem time_and_size_ge_of_success {n p T : ℕ} {F Out : Type*} [Field F] [Fintype F]
    {A : Matrix (Fin n) (Fin n) F} (hcol : ∀ k : Fin n, ∃ i : Fin n, A i k ≠ 0)
    (P : MultiOutputBranchingProgram ((Fin n × Fin n) ⊕ (Fin n × Fin p)) F Out)
    (good : Finset (Matrix (Fin n) (Fin p) F))
    (hmass : Fintype.card F ^ (n * p) < Fintype.card F * good.card)
    (hT : ∀ B ∈ good, P.evalTime (matPairInput A B) ≤ T)
    (hdet : ∀ B₁ ∈ good, ∀ B₂ ∈ good,
      P.eval (matPairInput A B₁) = P.eval (matPairInput A B₂) → A * B₁ = A * B₂) :
    n * p ≤ T ∧ n * p + 1 ≤ P.size := by
  classical
  by_cases hnp : n * p = 0
  · exact ⟨by omega, by simpa [hnp] using Nat.succ_le_of_lt (Fin.pos P.start)⟩
  have hex : ∃ B ∈ good, n * p ≤ P.evalTime (matPairInput A B) := by
    by_contra! hlt
    let Q (B : Matrix (Fin n) (Fin p) F) := P.nodes.queriedCoords (matPairInput A B) P.start
    let pick (S : Finset ((Fin n × Fin n) ⊕ (Fin n × Fin p))) : Fin n × Fin p :=
      if h : ∃ u : Fin n × Fin p, Sum.inr u ∉ S then h.choose
      else (⟨0, Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero hnp)⟩,
            ⟨0, Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hnp)⟩)
    have hpick (B) (hB : B ∈ good) : Sum.inr (pick (Q B)) ∉ Q B := by
      have hcard_lt : (Q B).card < (Finset.univ.image
          (Sum.inr : Fin n × Fin p → (Fin n × Fin n) ⊕ (Fin n × Fin p))).card := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective]
        simpa using (P.nodes.card_queriedCoords_le (matPairInput A B) P.start).trans_lt (hlt B hB)
      obtain ⟨_, hw, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw
      have hexU : ∃ u : Fin n × Fin p, Sum.inr u ∉ Q B := ⟨u, hnot⟩
      simpa only [pick, hexU, ↓reduceDIte] using hexU.choose_spec
    let bump : {B // B ∈ good} × F → Matrix (Fin n) (Fin p) F := fun ⟨⟨B, _⟩, c⟩ k j =>
      if (k, j) = pick (Q B) then B k j + c else B k j
    have hagree (B) (hB : B ∈ good) (c : F) :
        ∀ w ∈ Q B, matPairInput A (bump (⟨B, hB⟩, c)) w = matPairInput A B w
      | .inl (_, _), _ => by simp
      | .inr (k, j), hw => by
        rw [matPairInput_inr, matPairInput_inr]
        simp only [bump, show (k, j) ≠ pick (Q B) from fun h => hpick B hB (h ▸ hw), ↓reduceIte]
    have hinj : Function.Injective bump := by
      rintro ⟨⟨B₁, hB₁⟩, c₁⟩ ⟨⟨B₂, hB₂⟩, c₂⟩ heq
      have hq : Q B₁ = Q B₂ :=
        (queriedCoords_eq_of_eq_on_queriedCoords P.nodes P.start (hagree B₁ hB₁ c₁)).symm.trans
          (heq ▸ queriedCoords_eq_of_eq_on_queriedCoords P.nodes P.start (hagree B₂ hB₂ c₂))
      have hev : P.eval (matPairInput A B₁) = P.eval (matPairInput A B₂) :=
        (P.nodes.eval_eq_of_eq_on_queriedCoords P.start (hagree B₁ hB₁ c₁)).symm.trans
          (heq ▸ P.nodes.eval_eq_of_eq_on_queriedCoords P.start (hagree B₂ hB₂ c₂))
      set u := pick (Q B₁)
      have hu2 : pick (Q B₂) = u := congrArg pick hq.symm
      have hne {k j} (h : (k, j) ≠ u) : B₁ k j = B₂ k j := by
        simpa [bump, hu2, u, h] using congrFun (congrFun heq k) j
      obtain ⟨i₀, hi₀⟩ := hcol u.1
      have hsub : ∑ k : Fin n, A i₀ k * (B₁ k u.2 - B₂ k u.2) = 0 := by
        simpa [Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib] using
          sub_eq_zero.mpr (congrFun (congrFun (hdet B₁ hB₁ B₂ hB₂ hev) i₀) u.2)
      rw [Finset.sum_eq_single u.1
        (fun k _ hk => by rw [hne fun h => hk (congrArg Prod.fst h), sub_self, mul_zero])
        (by simp)] at hsub
      have hBeq : B₁ = B₂ := Matrix.ext fun k j => by
        by_cases h : (k, j) = u
        · rcases Prod.mk.inj (h.trans Prod.mk.eta.symm) with ⟨rfl, rfl⟩
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hi₀)
        · exact hne h
      subst hBeq
      exact Prod.ext rfl (add_left_cancel (a := B₁ u.1 u.2) (by
        simpa [bump, u, Prod.mk.eta] using congrFun (congrFun heq u.1) u.2))
    have hcard : Fintype.card F * good.card ≤ Fintype.card F ^ (n * p) := by
      simpa [Fintype.card_prod, Fintype.card_coe, Cslib.Matrix.card_eq_pow, Fintype.card_fin,
        mul_comm] using Fintype.card_le_of_injective bump hinj
    exact absurd hmass hcard.not_gt
  obtain ⟨B, hB, hge⟩ := hex
  exact ⟨hge.trans (hT B hB), Nat.succ_le_of_lt (lt_of_le_of_lt hge (P.evalTime_lt_size _))⟩

/-- Decompose `P.eval x` (with `P.evalTime x ≤ T`) into `T / h + 1` consecutive `h`-step
`emitFromState` slices. -/
theorem eval_eq_flatten_phaseSlices {ι α Out : Type*}
    (P : MultiOutputBranchingProgram ι α Out) (x : ι → α) {T h : ℕ}
    (hh : 1 ≤ h) (hT : P.evalTime x ≤ T) :
    let slices := (List.range (T / h + 1)).map fun idx =>
      P.emitFromState x (P.iterState x (idx * h) (P.start, false)) h
    slices.flatten = P.eval x ∧
    slices.length = T / h + 1 ∧
    ∀ L ∈ slices, L = [] ∨ ∃ v : Fin P.size, L = P.emitFromState x (v, false) h := by
  intro slices
  refine ⟨?_, by simp [slices], fun L hL => ?_⟩
  · have hlt : P.nodes.evalTime x P.start < (T / h + 1) * h :=
      hT.trans_lt (by
        rw [mul_comm]
        exact Nat.lt_mul_div_succ T (by omega))
    rw [← P.emitFromState_mul_eq_flatMap x h (T / h + 1) (P.start, false)]
    exact P.emitFromState_eq_eval_of_evalTime_lt x _ P.start hlt
  · rcases List.mem_map.mp hL with ⟨idx, _, rfl⟩
    rcases hst : P.iterState x (idx * h) (P.start, false) with ⟨v, done⟩
    cases done
    · exact Or.inr ⟨v, rfl⟩
    · exact Or.inl (P.emitFromState_true x v h)

/-- Union-bound extraction of a good matrix `B` avoiding every bad event `bad idx`. -/
theorem exists_notMem_biUnion_of_card_mul_lt {n p K : ℕ} {F Idx : Type*} [Fintype F]
    [Fintype Idx] (good : Finset (Matrix (Fin n) (Fin p) F))
    (hK : Fintype.card Idx * Fintype.card F ^ (n * p) < good.card * Fintype.card F ^ K)
    (bad : Idx → Finset (Matrix (Fin n) (Fin p) F))
    (hle : ∀ idx : Idx, (bad idx).card * (Fintype.card F) ^ K ≤ (Fintype.card F) ^ (n * p)) :
    ∃ B ∈ good, ∀ idx : Idx, B ∉ bad idx := by
  classical
  set q := Fintype.card F
  let totalBad := (Finset.univ : Finset Idx).biUnion bad
  have htot : totalBad.card * q ^ K < good.card * q ^ K := by
    calc totalBad.card * q ^ K
        ≤ (∑ idx : Idx, (bad idx).card) * q ^ K :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ idx : Idx, (bad idx).card * q ^ K := Finset.sum_mul _ _ _
      _ ≤ ∑ _idx : Idx, q ^ (n * p) := Finset.sum_le_sum fun idx _ => hle idx
      _ = Fintype.card Idx * q ^ (n * p) := by simp
      _ < good.card * q ^ K := hK
  obtain ⟨B, hg, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_right htot)
  exact ⟨B, hg, fun idx hmem =>
    hb (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hmem⟩)⟩

/-- Convert a phase inequality `n * p ≤ (T / h + 1) * W` into `n ^ 2 * p ≤ C * T * S` given
linear comparisons `a * n ≤ b * h`, `d * (T + h) ≤ e * T`, and `b * e * W ≤ a * d * C * S`. -/
theorem scale_phase_tradeoff {n p T S h C W a b d e : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hphase : n * p ≤ (T / h + 1) * W)
    (hn : a * n ≤ b * h) (hTh : d * (T + h) ≤ e * T)
    (hWC : b * e * W ≤ a * d * C * S) :
    n ^ 2 * p ≤ C * T * S := by
  have hmul_h : h * (n * p) ≤ (T + h) * W := by
    calc h * (n * p) ≤ h * ((T / h + 1) * W) := Nat.mul_le_mul_left h hphase
      _ = (h * (T / h) + h) * W := by ring
      _ ≤ (T + h) * W :=
          Nat.mul_le_mul_right W (Nat.add_le_add_right (Nat.mul_div_le T h) h)
  have hscaled : (a * d) * (n ^ 2 * p) ≤ (a * d) * (C * T * S) := by
    calc (a * d) * (n ^ 2 * p) = d * ((a * n) * (n * p)) := by ring
      _ ≤ d * ((b * h) * (n * p)) := by gcongr
      _ = b * (d * (h * (n * p))) := by ring
      _ ≤ b * (d * ((T + h) * W)) := by gcongr
      _ = b * ((d * (T + h)) * W) := by ring
      _ ≤ b * ((e * T) * W) := by gcongr
      _ = (b * e * W) * T := by ring
      _ ≤ (a * d * C * S) * T := by gcongr
      _ = (a * d) * (C * T * S) := by ring
  exact Nat.le_of_mul_le_mul_left hscaled (Nat.mul_pos ha hd)

/-- Reduce `n ^ 2 * p ≤ C * T * Nat.clog q sz` to the large-`n` regime `Ncut ≤ n`, handling
`n = 0`, `p = 0`, and `n < Ncut` from the input-reading floor `n * p ≤ T` and `n * p + 1 ≤ sz`. -/
theorem matMul_rect_reduce {n p T sz q Ncut C : ℕ} (hq1 : 1 < q) (hNC : Ncut ≤ C)
    (hfloor : 0 < n → 0 < p → n * p ≤ T ∧ n * p + 1 ≤ sz)
    (hlarge : Ncut ≤ n → 0 < p → 1 ≤ Nat.clog q sz → n * p ≤ T → n * p + 1 ≤ sz →
      n ^ 2 * p ≤ C * T * Nat.clog q sz) :
    n ^ 2 * p ≤ C * T * Nat.clog q sz := by
  by_cases hnp : n = 0 ∨ p = 0
  · rcases hnp with rfl | rfl <;> simp
  push Not at hnp
  have hn : 0 < n := Nat.pos_of_ne_zero hnp.1
  have hp : 0 < p := Nat.pos_of_ne_zero hnp.2
  have ⟨hT_ge, hsz_ge⟩ := hfloor hn hp
  have hS1 : 1 ≤ Nat.clog q sz := Nat.clog_pos hq1 (by
    have := Nat.mul_pos hn hp
    omega)
  by_cases hnCut : n < Ncut
  · calc n ^ 2 * p = n * (n * p) := by ring
      _ ≤ C * T := Nat.mul_le_mul (by omega) hT_ge
      _ ≤ C * T * Nat.clog q sz := Nat.le_mul_of_pos_right _ (by omega)
  · exact hlarge (by omega) hp hS1 hT_ge hsz_ge

end Cslib.BranchingPrograms.MatrixMultiplicationTimeSpace.Internal
