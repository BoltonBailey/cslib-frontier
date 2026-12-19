/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.TimeSpace.Execution
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BSSV epoch-trace covers and explicit Boolean quadratic-form tradeoffs

Formalizes the BSSV epoch `2`-coloring and random-foot extraction (`epochRect`,
`exists_balancedRectangle_of_runsInTime`) [Beame, Saks, Sun and Vee][BeameSaksSunVee2003],
input-independent covers for oblivious branching programs (`IsOblivious`,
`exists_oblivious_epoch_cover`), oblivious multi-read Boolean quadratic-form lower bounds
(`quadForm_oblivious_of_epoch_cover`, `quadForm_oblivious_timeSpace_lower_bound`,
`expanderWalkQuadForm_oblivious_timeSpace_lower_bound`)
[Babai, Nisan and Szegedy][BabaiNisanSzegedy1992], and sublinear-time impossibility for
unrestricted non-oblivious Boolean branching programs (`quadForm_sublinear_time_impossible`).

## Main definitions

* `Cslib.BranchingPrograms.BranchingProgram.epochRect`: canonical balanced `s`-rectangle fixed by
  a checkpoint trace `c`, epoch subset `U`, and disjoint coordinate feet `A, B`.
* `Cslib.BranchingPrograms.BranchingProgram.IsOblivious`: oblivious query-schedule predicate.

## Main results

* `Cslib.BranchingPrograms.BranchingProgram.epochRect_subset_eval_true`,
  `Cslib.BranchingPrograms.BranchingProgram.exists_balancedRectangle_of_runsInTime`,
  `Cslib.BranchingPrograms.BranchingProgram.exists_oblivious_epoch_cover`: general and oblivious
  epoch balanced-rectangle covers.
* `Cslib.BranchingPrograms.quadForm_oblivious_of_epoch_cover`,
  `Cslib.BranchingPrograms.quadForm_oblivious_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.expanderWalkQuadForm_oblivious_timeSpace_lower_bound`,
  `Cslib.BranchingPrograms.quadForm_sublinear_time_impossible`: explicit Boolean quadratic-form
  time–space lower bounds.

## References

* [L. Babai, N. Nisan, M. Szegedy, *Multiparty Protocols, Pseudorandom Generators for Logspace,
  and Time-Space Trade-offs*][BabaiNisanSzegedy1992]
* [P. Beame, M. E. Saks, X. Sun, E. Vee, *Time-Space Trade-Off Lower Bounds for Randomized
  Computation of Decision Problems*][BeameSaksSunVee2003]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Matrix Cslib.BitString Cslib.RotationMap
open scoped BigOperators

namespace BranchingProgram

variable {ι α : Type*}

/-! ### Epoch `2`-coloring and step-length combinatorics -/

private theorem exists_two_disjoint_subsets_card_eq {γ : Type*} {S : Finset γ} {s : ℕ}
    (hS : 2 * s ≤ S.card) :
    ∃ A B : Finset γ, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A.card = s ∧ B.card = s := by
  classical
  obtain ⟨A, hAS, hA⟩ := exists_subset_card_eq (by omega : s ≤ S.card)
  have hdiff : s ≤ (S \ A).card := by
    rw [card_sdiff_of_subset hAS, hA]
    omega
  obtain ⟨B, hBS, hB⟩ := exists_subset_card_eq hdiff
  exact ⟨A, B, hAS, hBS.trans sdiff_subset, disjoint_sdiff_self_right.mono_right hBS, hA, hB⟩

private theorem exists_le_of_card_mul_le_sum {γ : Type*} [Fintype γ] [Nonempty γ]
    (a b : ℕ) {f : γ → ℕ} (h : Fintype.card γ * a ≤ b * ∑ x : γ, f x) :
    ∃ x : γ, a ≤ b * f x :=
  have ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le univ_nonempty <| by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum] using h
  ⟨x, hx⟩

private theorem div_le_of_sq_le_mul_prod {m c a b : ℕ}
    (h : m ^ 2 ≤ c * (a * b)) (hb : b ≤ m) : m / c ≤ a := by
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hprod : m * m ≤ m * (c * a) := calc
      m * m ≤ c * (a * b) := by rwa [← sq]
      _ ≤ c * (a * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = m * (c * a) := by ring
    exact Nat.div_le_of_le_mul (Nat.le_of_mul_le_mul_left hprod (Nat.pos_of_ne_zero hm0))

private theorem card_separating_subsets_ge {L k : ℕ} {E₁ E₂ : Finset (Fin L)}
    (hdisj : Disjoint E₁ E₂) (h1 : E₁.card ≤ 4 * k) (h2 : E₂.card ≤ 4 * k) :
    2 ^ L ≤ 256 ^ k * (univ.filter fun U : Finset (Fin L) => E₁ ⊆ U ∧ Disjoint E₂ U).card := by
  classical
  let free : Finset (Fin L) := (E₁ ∪ E₂)ᶜ
  have hbij :
      (univ.filter fun U : Finset (Fin L) => E₁ ⊆ U ∧ Disjoint E₂ U).card = free.powerset.card :=
    Finset.card_bij' (fun U _ => U \ E₁) (fun W _ => W ∪ E₁)
      (fun U hU => mem_powerset.mpr <| subset_compl_iff_disjoint_left.mpr <|
        disjoint_union_left.mpr ⟨disjoint_sdiff, (mem_filter.mp hU).2.2.mono_right sdiff_subset⟩)
      (fun W hW =>
        have hdisjW : Disjoint (E₁ ∪ E₂) W := disjoint_compl_right.mono_right (mem_powerset.mp hW)
        mem_filter.mpr ⟨mem_univ _, subset_union_right,
          disjoint_union_right.mpr ⟨hdisjW.mono_left subset_union_right, hdisj.symm⟩⟩)
      (fun U hU => Finset.sdiff_union_of_subset (mem_filter.mp hU).2.1)
      (fun W hW => Finset.union_sdiff_cancel_right <|
        (disjoint_compl_right.mono_right (mem_powerset.mp hW)).mono_left subset_union_left |>.symm)
  have hfree_sum : (E₁ ∪ E₂).card + free.card = L := by
    simpa [free, Fintype.card_fin, add_comm] using card_compl_add_card (E₁ ∪ E₂)
  have hunion_le : (E₁ ∪ E₂).card ≤ 8 * k := by
    rw [card_union_of_disjoint hdisj]
    omega
  have h256 : 256 ^ k = 2 ^ (8 * k) := by
    rw [pow_mul]
    norm_num
  rw [hbij, card_powerset]
  conv_lhs => rw [← hfree_sum]
  rw [pow_add, h256]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hunion_le)

private theorem card_light_disjoint_pairs_ge {m L stepLen k : ℕ} (Q : Fin L → Finset (Fin m))
    (hsum : ∑ j : Fin L, (Q j).card ≤ k * m)
    (hstep : ∀ j : Fin L, (Q j).card ≤ stepLen)
    (hpair : 8 * (L * stepLen ^ 2) ≤ m ^ 2)
    (hZ : ¬ m ≤ 4 * (univ.filter fun i : Fin m => (univ.filter fun j => i ∈ Q j) = ∅).card) :
    let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
    let Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ 4 * k
    m ^ 2 ≤ 8 * ((Light ×ˢ Light).filter fun p => Disjoint (E p.1) (E p.2)).card := by
  classical
  intro E Light
  let Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  let H : Finset (Fin m) := univ.filter fun i => 4 * k < (E i).card
  have hsumE : ∑ i : Fin m, (E i).card = ∑ j : Fin L, (Q j).card := by
    simp only [E, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [← Finset.card_filter, filter_mem_eq_inter, univ_inter]
  have hHcard : 4 * H.card ≤ m := by
    by_cases hk0 : k = 0
    · exfalso
      have hZ_all : Z = univ := Finset.filter_eq_self.mpr fun i _ => by
        have h0 := Finset.single_le_sum (f := fun i' : Fin m => (E i').card)
          (fun _ _ => Nat.zero_le _) (mem_univ i)
        rw [hk0, zero_mul] at hsum
        exact Finset.card_eq_zero.mp (by omega)
      have hZ' : ¬ m ≤ 4 * Z.card := hZ
      refine hZ' ?_
      rw [hZ_all, card_univ, Fintype.card_fin]
      omega
    · have hmarkov : (4 * k) * H.card ≤ ∑ i : Fin m, (E i).card :=
        (by simp [mul_comm] : (4 * k) * H.card = ∑ _i ∈ H, (4 * k)).trans_le <|
          (Finset.sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans
            (Finset.sum_le_sum_of_subset (subset_univ H))
      exact Nat.le_of_mul_le_mul_left
        (by linarith [hmarkov.trans (hsumE.le.trans hsum)] : k * (4 * H.card) ≤ k * m)
        (Nat.pos_of_ne_zero hk0)
  have hLight_card : m ≤ 2 * Light.card := by
    have hcov : (univ : Finset (Fin m)) ⊆ Light ∪ (Z ∪ H) := fun i _ => by
      simp only [Light, Z, H, mem_union, mem_filter, mem_univ, true_and, ← Finset.card_eq_zero]
      omega
    have hZ' : ¬ m ≤ 4 * Z.card := hZ
    finset_card [Light, Z, H, hcov, hHcard, hZ']
  let DisjPairs := (Light ×ˢ Light).filter fun p => Disjoint (E p.1) (E p.2)
  let CollPairs := (Light ×ˢ Light).filter fun p => ¬ Disjoint (E p.1) (E p.2)
  have hColl_le : CollPairs.card ≤ L * stepLen ^ 2 :=
    calc CollPairs.card
        ≤ (univ.biUnion fun j : Fin L => Q j ×ˢ Q j).card := card_le_card fun p hp => by
            obtain ⟨j, hj1, hj2⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hp).2
            exact mem_biUnion.mpr ⟨j, mem_univ j,
              mem_product.mpr ⟨(mem_filter.mp hj1).2, (mem_filter.mp hj2).2⟩⟩
      _ ≤ ∑ j : Fin L, (Q j ×ˢ Q j).card := card_biUnion_le
      _ ≤ ∑ _j : Fin L, stepLen ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [card_product, sq]
            exact Nat.mul_le_mul (hstep j) (hstep j)
      _ = L * stepLen ^ 2 := by simp
  have hpart : DisjPairs.card + CollPairs.card = Light.card * Light.card := by
    rw [← card_product]
    exact Finset.card_filter_add_card_filter_not _
  nlinarith [hLight_card, hpart, hColl_le, hpair]

private theorem sum_card_separated_pairs_ge {m L k : ℕ} (E : Fin m → Finset (Fin L))
    (Light : Finset (Fin m)) (hLight : ∀ i ∈ Light, (E i).card ≤ 4 * k) :
    let DisjPairs := (Light ×ˢ Light).filter fun p => Disjoint (E p.1) (E p.2)
    DisjPairs.card * 2 ^ L ≤
      256 ^ k * ∑ U : Finset (Fin L),
        (Light.filter fun i => E i ⊆ U).card * (Light.filter fun i => Disjoint (E i) U).card := by
  classical
  intro DisjPairs
  let AU (U : Finset (Fin L)) : Finset (Fin m) := Light.filter fun i => E i ⊆ U
  let BU (U : Finset (Fin L)) : Finset (Fin m) := Light.filter fun i => Disjoint (E i) U
  calc DisjPairs.card * 2 ^ L = ∑ _p ∈ DisjPairs, 2 ^ L := by simp
    _ ≤ ∑ p ∈ DisjPairs, 256 ^ k *
          (univ.filter fun U : Finset (Fin L) => p.1 ∈ AU U ∧ p.2 ∈ BU U).card :=
        Finset.sum_le_sum fun p hp => by
          have hp1 : p.1 ∈ Light := (mem_product.mp (mem_filter.mp hp).1).1
          have hp2 : p.2 ∈ Light := (mem_product.mp (mem_filter.mp hp).1).2
          convert card_separating_subsets_ge (mem_filter.mp hp).2
            (hLight _ hp1) (hLight _ hp2) using 2
          congr 1
          ext U
          simp only [AU, BU, mem_filter, mem_univ, true_and, hp1, hp2]
    _ = 256 ^ k * ∑ U : Finset (Fin L),
          (DisjPairs.filter fun p => p.1 ∈ AU U ∧ p.2 ∈ BU U).card := by
        rw [← Finset.mul_sum]
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
    _ ≤ 256 ^ k * ∑ U : Finset (Fin L), (AU U).card * (BU U).card :=
        Nat.mul_le_mul_left _ <| Finset.sum_le_sum fun U _ => by
          rw [← card_product]
          exact card_le_card fun p hp => mem_product.mpr (mem_filter.mp hp).2

private theorem exists_coloring_disjoint_feet_of_epochSets {m L stepLen k : ℕ}
    (Q : Fin L → Finset (Fin m))
    (hsum : ∑ j : Fin L, (Q j).card ≤ k * m)
    (hstep : ∀ j : Fin L, (Q j).card ≤ stepLen)
    (hpair : 8 * (L * stepLen ^ 2) ≤ m ^ 2) :
    ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
      Disjoint A B ∧ m / (8 * 256 ^ k) ≤ A.card ∧ m / (8 * 256 ^ k) ≤ B.card ∧
      (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A) := by
  classical
  let E : Fin m → Finset (Fin L) := fun i => univ.filter fun j => i ∈ Q j
  let Z : Finset (Fin m) := univ.filter fun i => E i = ∅
  by_cases hZ : m ≤ 4 * Z.card
  · have hhalf : 2 * (m / (8 * 256 ^ k)) ≤ Z.card := by
      have h1 : 1 ≤ 256 ^ k := Nat.one_le_pow k 256 (by omega)
      have h2 : m / (8 * 256 ^ k) ≤ m / 8 := Nat.div_le_div_left (by omega) (by omega)
      omega
    obtain ⟨A, B, hAZ, hBZ, hAB, hAcard, hBcard⟩ := exists_two_disjoint_subsets_card_eq hhalf
    have hdisjZ : ∀ {S : Finset (Fin m)}, S ⊆ Z → ∀ j : Fin L, Disjoint (Q j) S :=
      fun hSZ j => disjoint_right.mpr fun i hiS hij => by
        have hmem : j ∈ E i := mem_filter.mpr ⟨mem_univ j, hij⟩
        simp [(mem_filter.mp (hSZ hiS)).2] at hmem
    exact ⟨∅, A, B, hAB, hAcard.ge, hBcard.ge, fun j _ => hdisjZ hBZ j, fun j _ => hdisjZ hAZ j⟩
  · let Light : Finset (Fin m) := univ.filter fun i => 1 ≤ (E i).card ∧ (E i).card ≤ 4 * k
    have hDisj_ge := card_light_disjoint_pairs_ge Q hsum hstep hpair hZ
    have hsum_avg := sum_card_separated_pairs_ge E Light fun i hi => (mem_filter.mp hi).2.2
    let AU (U : Finset (Fin L)) : Finset (Fin m) := Light.filter fun i => E i ⊆ U
    let BU (U : Finset (Fin L)) : Finset (Fin m) := Light.filter fun i => Disjoint (E i) U
    obtain ⟨U, hU⟩ := exists_le_of_card_mul_le_sum (m ^ 2) (8 * 256 ^ k)
      (f := fun U : Finset (Fin L) => (AU U).card * (BU U).card) (by
        rw [Fintype.card_finset, Fintype.card_fin]
        calc 2 ^ L * m ^ 2 ≤ 2 ^ L * (8 * _) := Nat.mul_le_mul_left _ hDisj_ge
          _ = 8 * (_ * 2 ^ L) := by ring
          _ ≤ 8 * (256 ^ k * ∑ U : Finset (Fin L), (AU U).card * (BU U).card) :=
              Nat.mul_le_mul_left _ hsum_avg
          _ = (8 * 256 ^ k) * ∑ U : Finset (Fin L), (AU U).card * (BU U).card := by ring)
    have hAB : Disjoint (AU U) (BU U) := Finset.disjoint_left.mpr fun i hiA hiB => by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (mem_filter.mp (mem_filter.mp hiA).1).2.1
      exact Finset.disjoint_left.mp (mem_filter.mp hiB).2 hj ((mem_filter.mp hiA).2 hj)
    refine ⟨U, AU U, BU U, hAB,
      div_le_of_sq_le_mul_prod hU (by simpa using card_le_univ (BU U)),
      div_le_of_sq_le_mul_prod (by simpa only [mul_comm (AU U).card] using hU)
        (by simpa using card_le_univ (AU U)),
      fun j hj => Finset.disjoint_right.mpr fun i hiB hij =>
        Finset.disjoint_left.mp (mem_filter.mp hiB).2 (mem_filter.mpr ⟨mem_univ j, hij⟩) hj,
      fun j hj => Finset.disjoint_right.mpr fun i hiA hij =>
        hj ((mem_filter.mp hiA).2 (mem_filter.mpr ⟨mem_univ j, hij⟩))⟩

private theorem epoch_stepLen_bounds {m T k : ℕ} (hT : T ≤ k * m) (hk : 1 ≤ k) (hm : 32 * k ≤ m) :
    let L := 32 * k ^ 2
    let stepLen := (T + L - 1) / L
    T ≤ L * stepLen ∧ 8 * (L * stepLen ^ 2) ≤ m ^ 2 := by
  dsimp only
  set L : ℕ := 32 * k ^ 2
  set stepLen : ℕ := (T + L - 1) / L
  have hLpos : 0 < L := by positivity
  have hdivS : L * stepLen + (T + L - 1) % L = T + L - 1 := Nat.div_add_mod (T + L - 1) L
  have hmodS : (T + L - 1) % L < L := Nat.mod_lt _ hLpos
  have h1 : stepLen ≤ T / L + 1 :=
    (Nat.div_le_div_right (by omega : T + L - 1 ≤ T + L)).trans_eq (Nat.add_div_right T hLpos)
  have hLmul : k * (32 * k * (T / L)) = L * (T / L) := by
    simp only [L]
    ring
  have h3 : 32 * k * (T / L) ≤ m :=
    Nat.le_of_mul_le_mul_left (hLmul.trans_le ((Nat.mul_div_le T L).trans hT)) (by omega)
  have hstep_le : 16 * k * stepLen ≤ m := by nlinarith
  have heq : (16 * k * stepLen) ^ 2 = 8 * (L * stepLen ^ 2) := by
    simp only [L]
    ring
  exact ⟨by omega, by nlinarith [Nat.pow_le_pow_left hstep_le 2]⟩

/-! ### Canonical epoch rectangles -/

/-- The balanced `s`-rectangle determined by a fixed checkpoint trace `c`, epoch subset `U`, and
disjoint coordinate feet `A, B`: `predLeft` enforces all `U`-epochs and keeps their queries
disjoint from `B`; `predRight` enforces all `Uᶜ`-epochs, keeps their queries disjoint from `A`,
and verifies that the terminal checkpoint is an accepting sink. -/
@[expose] def epochRect {m : ℕ} (P : BranchingProgram (Fin m) α) (L stepLen : ℕ)
    (c : Fin (L + 1) → Fin P.size) (U : Finset (Fin L))
    (A B : Finset (Fin m)) (hAB : Disjoint A B) {s : ℕ} (hA : s ≤ A.card) (hB : s ≤ B.card) :
    BalancedRectangle m α s :=
  let stepMono {S : Finset (Fin m)} {x y : Fin m → α} (hxy : ∀ i, i ∉ S → x i = y i)
      {p : Fin L → Prop}
      (h : ∀ j, p j → P.iterStep x stepLen (c j.castSucc) = c j.succ ∧
        Disjoint (P.queriesAt (c j.castSucc) stepLen x) S) :
      ∀ j, p j → P.iterStep y stepLen (c j.castSucc) = c j.succ ∧
        Disjoint (P.queriesAt (c j.castSucc) stepLen y) S := fun j hj =>
    have ⟨hsy, hqy⟩ := P.iterStep_eq_of_disjoint_queriesAt (h j hj).2 fun i hi => (hxy i hi).symm
    ⟨hsy.trans (h j hj).1, hqy.symm ▸ (h j hj).2⟩
  { left := A
    right := B
    disjoint := hAB
    card_left := hA
    card_right := hB
    predLeft x :=
      c 0 = P.start ∧
      ∀ j ∈ U,
        P.iterStep x stepLen (c j.castSucc) = c j.succ ∧
        Disjoint (P.queriesAt (c j.castSucc) stepLen x) B
    predRight x :=
      (∀ j : Fin L, j ∉ U →
        P.iterStep x stepLen (c j.castSucc) = c j.succ ∧
        Disjoint (P.queriesAt (c j.castSucc) stepLen x) A) ∧
      P.stepOf (c (Fin.last L)) = .sink true
    indepLeft _ _ hxy :=
      and_congr_right fun _ => ⟨stepMono hxy, stepMono fun i hi => (hxy i hi).symm⟩
    indepRight _ _ hxy :=
      and_congr_left fun _ => ⟨stepMono hxy, stepMono fun i hi => (hxy i hi).symm⟩ }

/-- Every input in `epochRect` is accepted by `P`. -/
theorem epochRect_subset_eval_true {m : ℕ} (P : BranchingProgram (Fin m) α) (L stepLen : ℕ)
    (c : Fin (L + 1) → Fin P.size) (U : Finset (Fin L))
    (A B : Finset (Fin m)) (hAB : Disjoint A B) {s : ℕ} (hA : s ≤ A.card) (hB : s ≤ B.card) :
    (P.epochRect L stepLen c U A B hAB hA hB).toSet ⊆ {x | P.eval x = true} := by
  intro x ⟨⟨hc0, hU⟩, ⟨hV, hsink⟩⟩
  have hreach : ∀ j : ℕ, (hj : j ≤ L) → P.iterStep x (j * stepLen) P.start = c ⟨j, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [hc0]
    | succ j ih =>
      intro hj
      rw [Nat.succ_mul, iterStep_add, ih (by omega)]
      by_cases hmem : (⟨j, by omega⟩ : Fin L) ∈ U
      · exact (hU ⟨j, by omega⟩ hmem).1
      · exact (hV ⟨j, by omega⟩ hmem).1
  exact P.eval_eq_of_stepOf_iterStep_sink x (L * stepLen) P.start (hreach L le_rfl ▸ hsink)

private theorem mem_epochRect_of_trace {m T L stepLen s : ℕ}
    (P : BranchingProgram (Fin m) α) (hrun : P.RunsInTime T) (hLstep : T ≤ L * stepLen)
    (c : Fin (L + 1) → Fin P.size) (U : Finset (Fin L))
    (A B : Finset (Fin m)) (hAB : Disjoint A B) (hA : s ≤ A.card) (hB : s ≤ B.card)
    {x : Fin m → α} (heval : P.eval x = true)
    (htrace : (fun j : Fin (L + 1) => P.iterStep x (j.val * stepLen) P.start) = c)
    (hUB : ∀ j ∈ U, Disjoint (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x) B)
    (hVA : ∀ j : Fin L, j ∉ U →
      Disjoint (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x) A) :
    x ∈ (P.epochRect L stepLen c U A B hAB hA hB).toSet := by
  subst htrace
  have hstep (j : Fin L) :
      P.iterStep x stepLen (P.iterStep x (j.val * stepLen) P.start) =
        P.iterStep x ((j.val + 1) * stepLen) P.start := by
    rw [Nat.succ_mul, iterStep_add]
  have hsink : P.stepOf (P.iterStep x (L * stepLen) P.start) = .sink true := by
    rw [P.stepOf_iterStep_eq_sink_of_evalTime_le x (L * stepLen) P.start ((hrun x).trans hLstep)]
    exact congrArg Step.sink heval
  exact ⟨⟨by simp, fun j hj => ⟨hstep j, hUB j hj⟩⟩,
    ⟨fun j hj => ⟨hstep j, hVA j hj⟩, hsink⟩⟩

/-! ### General non-oblivious BSSV random-foot extraction -/

private theorem card_queriesAt_add_evalTime_iterStep_le [DecidableEq ι]
    (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (len : ℕ) (v : Fin P.size),
      (P.queriesAt v len x).card + P.nodes.evalTime x (P.iterStep x len v) ≤
        P.nodes.evalTime x v
  | 0, _ => by simp [queriesAt]
  | len + 1, v => by
    unfold queriesAt
    rw [iterStep_succ]
    cases h : P.stepOf v with
    | sink _ =>
      simp only [oneStep, h, card_empty, zero_add]
      rw [iterStep_eq_self_of_sink P x h]
    | branch i next =>
      simp only [oneStep, h]
      have hcard := Finset.card_insert_le i (P.queriesAt (next (x i)) len x)
      have ih := card_queriesAt_add_evalTime_iterStep_le P x len (next (x i))
      rw [Nodes.evalTime_eq_of_stepOf_branch P.nodes x h]
      omega

private theorem sum_card_queriesAt_le_evalTime [DecidableEq ι]
    (P : BranchingProgram ι α) (x : ι → α) (L stepLen : ℕ) :
    ∑ j : Fin L, (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x).card ≤
      P.evalTime x := by
  have htel : ∀ r : ℕ,
      (∑ j : Fin r, (P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x).card) +
        P.nodes.evalTime x (P.iterStep x (r * stepLen) P.start) ≤ P.evalTime x := fun r => by
    induction r with
    | zero => simp [evalTime]
    | succ r ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.succ_mul, iterStep_add]
      simp only [Fin.val_castSucc]
      have hstep := card_queriesAt_add_evalTime_iterStep_le P x stepLen
        (P.iterStep x (r * stepLen) P.start)
      omega
  exact (Nat.le_add_right _ _).trans (htel L)

private theorem card_split_embeddings_ge {m s' : ℕ} {A B : Finset (Fin m)}
    (hAB : Disjoint A B) (hA : 2 * s' ≤ A.card) (hB : 2 * s' ≤ B.card) :
    s' ^ (2 * s') ≤
      (univ.filter fun σ : Fin s' ⊕ Fin s' ↪ Fin m =>
        univ.image (σ ∘ Sum.inl) ⊆ A ∧ univ.image (σ ∘ Sum.inr) ⊆ B).card := by
  classical
  let pairEmb : (Fin s' ↪ A) × (Fin s' ↪ B) → (Fin s' ⊕ Fin s' ↪ Fin m) := fun ⟨f, g⟩ =>
    ⟨Sum.elim (fun i => (f i).val) (fun j => (g j).val), by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (f.injective (Subtype.ext h))
      · exact absurd (g j).property
          (Finset.disjoint_left.mp hAB ((show (f i).val = (g j).val from h) ▸ (f i).property))
      · exact absurd (f j).property
          (Finset.disjoint_right.mp hAB ((show (g i).val = (f j).val from h) ▸ (g i).property))
      · exact congrArg Sum.inr (g.injective (Subtype.ext h))⟩
  have hinj : Function.Injective pairEmb := by
    rintro ⟨f₁, g₁⟩ ⟨f₂, g₂⟩ heq
    exact Prod.ext
      (DFunLike.ext _ _ fun i => Subtype.ext (congrFun (congrArg DFunLike.coe heq) (Sum.inl i)))
      (DFunLike.ext _ _ fun i => Subtype.ext (congrFun (congrArg DFunLike.coe heq) (Sum.inr i)))
  have hmem : ∀ fg, pairEmb fg ∈ univ.filter fun σ : Fin s' ⊕ Fin s' ↪ Fin m =>
      univ.image (σ ∘ Sum.inl) ⊆ A ∧ univ.image (σ ∘ Sum.inr) ⊆ B := fun ⟨f, g⟩ =>
    mem_filter.mpr ⟨mem_univ _,
      image_subset_iff.mpr fun i _ => (f i).property,
      image_subset_iff.mpr fun j _ => (g j).property⟩
  calc s' ^ (2 * s')
      ≤ Fintype.card ((Fin s' ↪ A) × (Fin s' ↪ B)) := by
        rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
          Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, two_mul, pow_add]
        exact Nat.mul_le_mul
          ((Nat.pow_le_pow_left (by omega : s' ≤ A.card + 1 - s') s').trans
            (Nat.pow_sub_le_descFactorial A.card s'))
          ((Nat.pow_le_pow_left (by omega : s' ≤ B.card + 1 - s') s').trans
            (Nat.pow_sub_le_descFactorial B.card s'))
    _ = (univ.image pairEmb).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ _ := card_le_card (Finset.image_subset_iff.mpr fun fg _ => hmem fg)

private theorem exists_common_disjoint_subsets {β : Type*} {m s' : ℕ}
    (W' : Finset β) (Aof Bof : β → Finset (Fin m)) (h2m : 2 * s' ≤ m)
    (hAB : ∀ x, Disjoint (Aof x) (Bof x))
    (hA : ∀ x, 2 * s' ≤ (Aof x).card) (hB : ∀ x, 2 * s' ≤ (Bof x).card) :
    ∃ A B : Finset (Fin m),
      Disjoint A B ∧ A.card = s' ∧ B.card = s' ∧
      s' ^ (2 * s') * W'.card ≤
        (W'.filter fun x => A ⊆ Aof x ∧ B ⊆ Bof x).card * m ^ (2 * s') := by
  classical
  have hdouble :
      s' ^ (2 * s') * W'.card ≤
        ∑ σ : Fin s' ⊕ Fin s' ↪ Fin m,
          (W'.filter fun x =>
            univ.image (σ ∘ Sum.inl) ⊆ Aof x ∧ univ.image (σ ∘ Sum.inr) ⊆ Bof x).card := calc
    s' ^ (2 * s') * W'.card = ∑ _x ∈ W', s' ^ (2 * s') := by simp [mul_comm]
    _ ≤ ∑ x ∈ W', (univ.filter fun σ : Fin s' ⊕ Fin s' ↪ Fin m =>
          univ.image (σ ∘ Sum.inl) ⊆ Aof x ∧ univ.image (σ ∘ Sum.inr) ⊆ Bof x).card :=
        Finset.sum_le_sum fun x _ => card_split_embeddings_ge (hAB x) (hA x) (hB x)
    _ = _ := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
  have : Nonempty (Fin s' ⊕ Fin s' ↪ Fin m) :=
    ⟨(finSumFinEquiv (m := s') (n := s')).toEmbedding.trans (Fin.castLEEmb (by omega))⟩
  obtain ⟨σ, hσ⟩ := exists_le_of_card_mul_le_sum (s' ^ (2 * s') * W'.card) (m ^ (2 * s'))
    (f := fun σ : Fin s' ⊕ Fin s' ↪ Fin m =>
      (W'.filter fun x => univ.image (σ ∘ Sum.inl) ⊆ Aof x ∧ univ.image (σ ∘ Sum.inr) ⊆ Bof x).card)
    (calc Fintype.card (Fin s' ⊕ Fin s' ↪ Fin m) * (s' ^ (2 * s') * W'.card)
        ≤ m ^ (2 * s') * (s' ^ (2 * s') * W'.card) := Nat.mul_le_mul_right _ <| by
            rw [Fintype.card_embedding_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
              ← two_mul]
            exact Nat.descFactorial_le_pow m (2 * s')
      _ ≤ _ := Nat.mul_le_mul_left _ hdouble)
  refine ⟨univ.image (σ ∘ Sum.inl), univ.image (σ ∘ Sum.inr),
    Finset.disjoint_left.mpr fun _ hL hR => ?_,
    (Finset.card_image_of_injective _ (σ.injective.comp Sum.inl_injective)).trans (by simp),
    (Finset.card_image_of_injective _ (σ.injective.comp Sum.inr_injective)).trans (by simp),
    by simpa only [mul_comm (m ^ (2 * s'))] using hσ⟩
  obtain ⟨_, _, rfl⟩ := mem_image.mp hL
  obtain ⟨_, _, h⟩ := mem_image.mp hR
  exact Sum.inl_ne_inr (σ.injective h.symm)

/-- **BSSV epoch-trace decomposition into a canonical `BalancedRectangle`**
[Beame, Saks, Sun and Vee][BeameSaksSunVee2003]: for any general (unrestricted, non-oblivious,
multi-read) deterministic branching program `P : BranchingProgram (Fin m) α` running in time
`T ≤ k * m` (`1 ≤ k`, `32 * k ≤ m`) and any finite set `W` of accepting inputs, setting
`s' = m / (16 * 256 ^ k)` yields a canonical `R : BalancedRectangle m α s'` contained in
`{x | P.eval x = true}` satisfying
`s' ^ (2 * s') * W.card ≤`
`R.toSet.ncard * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2))`. -/
theorem exists_balancedRectangle_of_runsInTime [Finite α] {m T k : ℕ}
    (P : BranchingProgram (Fin m) α) (hrun : P.RunsInTime T)
    (hT : T ≤ k * m) (hk : 1 ≤ k) (hm : 32 * k ≤ m)
    (W : Finset (Fin m → α)) (hW : ∀ x ∈ W, P.eval x = true) :
    let s' := m / (16 * 256 ^ k)
    ∃ R : BalancedRectangle m α s',
      R.toSet ⊆ {x | P.eval x = true} ∧
      s' ^ (2 * s') * W.card ≤
        R.toSet.ncard * m ^ (2 * s') * (P.size ^ (32 * k ^ 2 + 1) * 2 ^ (32 * k ^ 2)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  dsimp only
  set L : ℕ := 32 * k ^ 2
  set stepLen : ℕ := (T + L - 1) / L
  set s : ℕ := m / (8 * 256 ^ k)
  set s' : ℕ := m / (16 * 256 ^ k)
  obtain ⟨hLstep, hpair⟩ := epoch_stepLen_bounds hT hk hm
  let traceOf (x : Fin m → α) (j : Fin (L + 1)) : Fin P.size :=
    P.iterStep x (j.val * stepLen) P.start
  choose Uof Aof Bof hABof hAof hBof hUBof hVAof using fun x =>
    exists_coloring_disjoint_feet_of_epochSets
      (fun j : Fin L => P.queriesAt (traceOf x j.castSucc) stepLen x)
      ((sum_card_queriesAt_le_evalTime P x L stepLen).trans ((hrun x).trans hT))
      (fun j => P.card_queriesAt_le _ stepLen x) hpair
  let pairOf (x : Fin m → α) : (Fin (L + 1) → Fin P.size) × Finset (Fin L) := (traceOf x, Uof x)
  have : Nonempty ((Fin (L + 1) → Fin P.size) × Finset (Fin L)) := ⟨(fun _ => P.start, ∅)⟩
  obtain ⟨⟨c, U⟩, hW_cU⟩ := exists_le_of_card_mul_le_sum W.card (P.size ^ (L + 1) * 2 ^ L)
    (f := fun p : (Fin (L + 1) → Fin P.size) × Finset (Fin L) =>
      (W.filter fun x => pairOf x = p).card)
    (by
      rw [← Finset.card_eq_sum_card_fiberwise (f := pairOf) fun _ _ => mem_univ _,
        Fintype.card_prod, Fintype.card_pi, Fintype.card_finset]
      simp)
  set W' : Finset (Fin m → α) := W.filter fun x => pairOf x = (c, U)
  have h2s'_le_s : 2 * s' ≤ s := by
    have : s' = s / 2 := by
      simp only [s', s, show 16 * 256 ^ k = 2 * (8 * 256 ^ k) by ring, Nat.div_div_eq_div_mul,
        mul_comm]
    omega
  obtain ⟨A, B, hdisjAB, hcardA, hcardB, hAB_count⟩ := exists_common_disjoint_subsets W' Aof Bof
    (h2s'_le_s.trans (Nat.div_le_self _ _)) hABof
    (fun x => h2s'_le_s.trans (hAof x)) (fun x => h2s'_le_s.trans (hBof x))
  let R : BalancedRectangle m α s' := P.epochRect L stepLen c U A B hdisjAB hcardA.ge hcardB.ge
  have hsubR : (W'.filter fun x => A ⊆ Aof x ∧ B ⊆ Bof x).card ≤ R.toSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine card_le_card fun x hx => Set.mem_toFinset.mpr ?_
    obtain ⟨hxW', hAsub, hBsub⟩ := mem_filter.mp hx
    obtain ⟨hxW, hpairEq⟩ := mem_filter.mp hxW'
    obtain ⟨htrace, hUeq⟩ := Prod.mk.inj hpairEq
    exact mem_epochRect_of_trace P hrun hLstep c U A B hdisjAB hcardA.ge hcardB.ge
      (hW x hxW) htrace
      (fun j hj => (hUBof x j (hUeq.symm ▸ hj)).mono_right hBsub)
      (fun j hj => (hVAof x j (hUeq.symm ▸ hj)).mono_right hAsub)
  refine ⟨R, P.epochRect_subset_eval_true L stepLen c U _ _ _ _ _, ?_⟩
  calc s' ^ (2 * s') * W.card
      ≤ (s' ^ (2 * s') * W'.card) * (P.size ^ (L + 1) * 2 ^ L) :=
          (Nat.mul_le_mul_left _ hW_cU).trans_eq (by ring)
    _ ≤ (R.toSet.ncard * m ^ (2 * s')) * (P.size ^ (L + 1) * 2 ^ L) :=
        Nat.mul_le_mul_right _ (hAB_count.trans (Nat.mul_le_mul_right _ hsubR))

/-! ### Oblivious branching programs and input-independent epoch covers -/

/-- A deterministic branching program `P` is *oblivious* over horizon `T` when there is an
input-independent query schedule `sched : Fin T → ι` such that on every input `x` and every step
`t < T`, if `iterStep x t P.start` is a query node then it queries `sched t`. No read-once,
read-`k`, or layered-DAG restriction is imposed. -/
@[expose]
def IsOblivious (P : BranchingProgram ι α) (T : ℕ) : Prop :=
  ∃ sched : Fin T → ι, ∀ (x : ι → α) (t : ℕ) (ht : t < T) (i : ι) (next : α → Fin P.size),
    P.stepOf (P.iterStep x t P.start) = .branch i next → i = sched ⟨t, ht⟩

private theorem mem_queriesAt_exists_branch_step {m T : ℕ}
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T) (x : Fin m → Bool) :
    ∀ (len t0 : ℕ) (i : Fin m), i ∈ P.queriesAt (P.iterStep x t0 P.start) len x →
      ∃ t, t0 ≤ t ∧ t < min T (t0 + len) ∧
        ∃ next, P.stepOf (P.iterStep x t P.start) = .branch i next
  | 0, _, _, hi => by simp [queriesAt] at hi
  | len + 1, t0, i, hi => by
    unfold queriesAt at hi
    cases hst : P.stepOf (P.iterStep x t0 P.start) with
    | sink _ => simp [hst] at hi
    | branch i0 next =>
      rw [hst] at hi
      rcases mem_insert.mp hi with rfl | hrest
      · have ht0_lt : t0 < T := by
          by_contra hge
          have hs := P.stepOf_iterStep_eq_sink_of_evalTime_le x t0 P.start
            ((hrun x).trans (by omega))
          rw [hst] at hs
          cases hs
        exact ⟨t0, le_rfl, lt_min ht0_lt (by omega), next, hst⟩
      · have hnext : next (x i0) = P.iterStep x (t0 + 1) P.start := by
          rw [iterStep_add, iterStep_succ, iterStep_zero]
          simp [oneStep, hst]
        obtain ⟨t, ht1, ht2, next', hst'⟩ :=
          mem_queriesAt_exists_branch_step P hrun x len (t0 + 1) i (hnext ▸ hrest)
        exact ⟨t, by omega, lt_of_lt_of_le ht2 (min_le_min_left T (by omega)), next', hst'⟩

private theorem oblivious_epochSched_bounds {m T L stepLen : ℕ} (sched : Fin T → Fin m) :
    let epochSched : Fin L → Finset (Fin m) := fun j =>
      (Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen))).attach.image fun t =>
        sched ⟨t.val, (Finset.mem_Ico.mp t.property).2.trans_le (min_le_left _ _)⟩
    (∀ j : Fin L, (epochSched j).card ≤ stepLen) ∧ ∑ j : Fin L, (epochSched j).card ≤ T := by
  classical
  intro epochSched
  let win (j : Fin L) : Finset ℕ := Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen))
  refine ⟨fun j => ?_, ?_⟩
  · calc (epochSched j).card ≤ (win j).attach.card := card_image_le
      _ = min T ((j.val + 1) * stepLen) - j.val * stepLen := by rw [card_attach, Nat.card_Ico]
      _ ≤ (j.val + 1) * stepLen - j.val * stepLen := Nat.sub_le_sub_right (min_le_right _ _) _
      _ = stepLen := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  · have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin L)) : Set (Fin L)) win :=
      fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun t ht1 ht2 => by
        have h1 := Finset.mem_Ico.mp ht1
        have h2 := Finset.mem_Ico.mp ht2
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have : (j₁.val + 1) * stepLen ≤ j₂.val * stepLen := Nat.mul_le_mul_right stepLen hlt
          omega
        · have : (j₂.val + 1) * stepLen ≤ j₁.val * stepLen := Nat.mul_le_mul_right stepLen hlt
          omega
    calc ∑ j : Fin L, (epochSched j).card
        ≤ ∑ j : Fin L, (win j).card :=
          Finset.sum_le_sum fun j _ => card_image_le.trans (by rw [card_attach])
      _ = (univ.biUnion win).card := (card_biUnion hdisj).symm
      _ ≤ (Finset.range T).card := card_le_card fun t ht => by
            rcases mem_biUnion.mp ht with ⟨j, _, htj⟩
            exact Finset.mem_range.mpr ((Finset.mem_Ico.mp htj).2.trans_le (min_le_left _ _))
      _ = T := card_range T

/-- Input-independent epoch-rectangle cover for an oblivious Boolean branching program: given a
two-coloring of its fixed `L`-epoch query schedule into disjoint untouched coordinate feet
`A, B` of size `≥ s'`, every accepting set `W` is covered by the `P.size ^ (L + 1)` balanced
rectangles `P.epochRect L stepLen c U A B`. -/
theorem exists_oblivious_epoch_cover {m T L stepLen s' : ℕ}
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hLstep : T ≤ L * stepLen)
    (hcolor : ∀ Q : Fin L → Finset (Fin m),
      (∑ j : Fin L, (Q j).card ≤ T) → (∀ j : Fin L, (Q j).card ≤ stepLen) →
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (Q j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (Q j) A)) :
    ∃ (U : Finset (Fin L)) (A B : Finset (Fin m))
      (hAB : Disjoint A B) (hA : s' ≤ A.card) (hB : s' ≤ B.card),
      (∀ c : Fin (L + 1) → Fin P.size,
        (P.epochRect L stepLen c U A B hAB hA hB).toSet ⊆ {x | P.eval x = true}) ∧
      ∀ W : Finset (Fin m → Bool), (∀ x ∈ W, P.eval x = true) →
        W.card ≤ ∑ c : Fin (L + 1) → Fin P.size,
          (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard := by
  classical
  obtain ⟨sched, hsched⟩ := hobl
  let epochSched : Fin L → Finset (Fin m) := fun j =>
    (Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen))).attach.image fun t =>
      sched ⟨t.val, (Finset.mem_Ico.mp t.property).2.trans_le (min_le_left _ _)⟩
  obtain ⟨hsched_card, hsched_sum⟩ :=
    oblivious_epochSched_bounds (L := L) (stepLen := stepLen) sched
  obtain ⟨U, A, B, hAB, hA, hB, hUB, hVA⟩ := hcolor epochSched hsched_sum hsched_card
  have hsub_epoch (x : Fin m → Bool) (j : Fin L) :
      P.queriesAt (P.iterStep x (j.val * stepLen) P.start) stepLen x ⊆ epochSched j := by
    intro i hi
    obtain ⟨t, ht1, ht2, next, hst⟩ :=
      mem_queriesAt_exists_branch_step P hrun x stepLen (j.val * stepLen) i hi
    have ht_mem : t ∈ Finset.Ico (j.val * stepLen) (min T ((j.val + 1) * stepLen)) :=
      Finset.mem_Ico.mpr ⟨ht1, by simpa [Nat.succ_mul] using ht2⟩
    exact mem_image.mpr ⟨⟨t, ht_mem⟩, mem_attach _ _,
      (hsched x t ((Finset.mem_Ico.mp ht_mem).2.trans_le (min_le_left _ _)) i next hst).symm⟩
  refine ⟨U, A, B, hAB, hA, hB,
    fun c => P.epochRect_subset_eval_true L stepLen c U A B hAB hA hB, fun W hW => ?_⟩
  let traceOf (x : Fin m → Bool) (j : Fin (L + 1)) : Fin P.size :=
    P.iterStep x (j.val * stepLen) P.start
  calc W.card
      = ∑ c : Fin (L + 1) → Fin P.size, (W.filter fun x => traceOf x = c).card :=
          Finset.card_eq_sum_card_fiberwise (f := traceOf) fun _ _ => mem_univ _
    _ ≤ ∑ c : Fin (L + 1) → Fin P.size,
          (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard :=
        Finset.sum_le_sum fun c _ => by
          rw [Set.ncard_eq_toFinset_card']
          refine card_le_card fun x hx => Set.mem_toFinset.mpr ?_
          obtain ⟨hxW, htr⟩ := mem_filter.mp hx
          exact mem_epochRect_of_trace P hrun hLstep c U A B hAB hA hB (hW x hxW) htr
            (fun j hj => (hUB j hj).mono_left (hsub_epoch x j))
            (fun j hj => (hVA j hj).mono_left (hsub_epoch x j))

end BranchingProgram

/-! ### Explicit Boolean (`Bool`) quadratic-form time–space tradeoffs -/

private theorem exists_ne_zero_of_blockRank_pos {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) {A B : Finset (Fin m)}
    (hr : 1 ≤ M.blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m))) :
    ∃ a ∈ A, ∃ b ∈ B, M a b ≠ 0 := by
  by_contra hall
  push Not at hall
  rw [Matrix.blockRank_eq_rank, show M.submatrix (Subtype.val : ↥(↑A : Set (Fin m)) → Fin m)
    (Subtype.val : ↥(↑B : Set (Fin m)) → Fin m) = 0 from
      Matrix.ext fun a b => hall a.val a.property b.val b.property, Matrix.rank_zero] at hr
  omega

private theorem ne_zero_of_blockRank_pos {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) {A B : Finset (Fin m)}
    (hr : 1 ≤ M.blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m))) : M ≠ 0 := fun h0 => by
  obtain ⟨a, _, b, _, hnz⟩ := exists_ne_zero_of_blockRank_pos M hr
  exact hnz (congrFun (congrFun h0 a) b)

/-- Shared quadratic-form lower bound derived from an oblivious epoch-schedule coloring. -/
theorem quadForm_oblivious_of_epoch_cover {m T L stepLen s' r : ℕ}
    (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (hr_pos : 1 ≤ r)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B → s' ≤ A.card → s' ≤ B.card →
      r ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hLstep : T ≤ L * stepLen)
    (hP : ∀ x, P.eval x = BitString.quadForm Q x)
    (hcolor : ∀ S : Fin L → Finset (Fin m),
      (∑ j : Fin L, (S j).card ≤ T) → (∀ j : Fin L, (S j).card ≤ stepLen) →
      ∃ (U : Finset (Fin L)) (A B : Finset (Fin m)),
        Disjoint A B ∧ s' ≤ A.card ∧ s' ≤ B.card ∧
        (∀ j ∈ U, Disjoint (S j) B) ∧ (∀ j : Fin L, j ∉ U → Disjoint (S j) A)) :
    2 ^ r ≤ 4 * P.size ^ (L + 1) := by
  classical
  obtain ⟨U, A, B, hAB, hA, hB, hsub_all, hcov⟩ :=
    P.exists_oblivious_epoch_cover hrun hobl hLstep hcolor
  have hQ_ne : Q + Qᵀ ≠ 0 :=
    ne_zero_of_blockRank_pos (Q + Qᵀ) (hr_pos.trans (hrank A B hAB hA hB))
  let W : Finset (Fin m → Bool) := univ.filter fun x => BitString.quadForm Q x = true
  have hcovW := hcov W fun x hx => (hP x).trans (mem_filter.mp hx).2
  have hrect_le (c : Fin (L + 1) → Fin P.size) :
      (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard * 2 ^ r ≤ 2 ^ m :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (hrank A B hAB hA hB))).trans <|
      (P.epochRect L stepLen c U A B hAB hA hB).card_mul_two_pow_blockRank_le_of_subset_quadForm Q
        fun x hx => (hP x).symm.trans (hsub_all c hx)
  have hmul : 2 ^ m * 2 ^ r ≤ 2 ^ m * (4 * P.size ^ (L + 1)) := calc
    2 ^ m * 2 ^ r ≤ 4 * (∑ c : Fin (L + 1) → Fin P.size,
        (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard) * 2 ^ r :=
        (Nat.mul_le_mul_right _ (card_quadForm_true_ge Q hQ_ne)).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hcovW))
    _ = 4 * ∑ c : Fin (L + 1) → Fin P.size,
        (P.epochRect L stepLen c U A B hAB hA hB).toSet.ncard * 2 ^ r := by
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ 4 * ∑ _c : Fin (L + 1) → Fin P.size, 2 ^ m :=
        Nat.mul_le_mul_left 4 (Finset.sum_le_sum fun c _ => hrect_le c)
    _ = 2 ^ m * (4 * P.size ^ (L + 1)) := by
        simp [Fintype.card_pi, Fintype.card_fin]
        ring
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega : 0 < 2) m)

/-- **Oblivious multi-read Boolean branching program time–space lower bound for quadratic forms**
[Babai, Nisan and Szegedy][BabaiNisanSzegedy1992]: if `P : BranchingProgram (Fin m) Bool` is
oblivious over time `T ≤ k * m` (`1 ≤ k`, `32 * k ≤ m`) and computes `BitString.quadForm Q` where
`Q + Qᵀ` has `blockRank ≥ r ≥ 1` on every disjoint pair of size `≥ m / (8 * 256 ^ k)`, then
`2 ^ r ≤ 4 * P.size ^ (32 * k ^ 2 + 1)`. -/
theorem quadForm_oblivious_timeSpace_lower_bound {m T k r : ℕ}
    (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (hk : 1 ≤ k) (hm : 32 * k ≤ m)
    (hr_pos : 1 ≤ r)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B →
      m / (8 * 256 ^ k) ≤ A.card → m / (8 * 256 ^ k) ≤ B.card →
      r ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = BitString.quadForm Q x) :
    2 ^ r ≤ 4 * P.size ^ (32 * k ^ 2 + 1) := by
  obtain ⟨hLstep, hpair⟩ := BranchingProgram.epoch_stepLen_bounds hT hk hm
  exact quadForm_oblivious_of_epoch_cover Q hr_pos hrank P hrun hobl hLstep hP fun S hsum hstep =>
    BranchingProgram.exists_coloring_disjoint_feet_of_epochSets S (hsum.trans hT) hstep hpair

private theorem arithmeticExpander_spectralDecay {m k : ℕ} (h8 : 8 * 256 ^ k ≤ m) :
    let t := expanderWalkPower (4 * k)
    let s := m / (8 * 256 ^ k)
    (RotationMap.arithmeticExpander m).spectralExpansion ^ (2 * t) * (m : ℝ) ^ 2 ≤
      (s : ℝ) ^ 2 / 2 := by
  intro t s
  set lam := (RotationMap.arithmeticExpander m).spectralExpansion
  have hlam_nn : 0 ≤ lam := (RotationMap.arithmeticExpander m).spectralExpansion_nonneg
  set ε : ℝ := 9 / (400 * (257 : ℝ) ^ 16)
  have hbase : lam * (1 + ε) ≤ 1 := by
    have h1 : lam ≤ 1 - ε := (RotationMap.spectralExpansion_arithmeticExpander_le m).trans
      (by norm_num [ε])
    nlinarith [show (0 : ℝ) < ε by positivity, show ε < 1 by norm_num [ε]]
  have h64 : 64 * (256 : ℝ) ^ k ≤ (1 + ε) ^ t := by
    have hcalc : (t : ℝ) * ε = 9 * (64 * (256 : ℝ) ^ k) := by
      have h4pow : (4 : ℝ) ^ (4 * k) = (256 : ℝ) ^ k := by
        rw [pow_mul]
        norm_num
      simp only [t, expanderWalkPower, ε, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h4pow]
      field_simp
    exact (by linarith [show (0 : ℝ) ≤ 64 * (256 : ℝ) ^ k by positivity] :
      64 * (256 : ℝ) ^ k ≤ 1 + (t : ℝ) * ε).trans
        (one_add_mul_le_pow (by linarith [show (0 : ℝ) < ε by positivity]) t)
  have hlin : lam ^ t * (64 * (256 : ℝ) ^ k) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h64 (pow_nonneg hlam_nn _)).trans <| (mul_pow ..).symm.trans_le <|
      (pow_le_pow_left₀ (mul_nonneg hlam_nn (by positivity)) hbase t).trans_eq (one_pow t)
  have hdecay : lam ^ (2 * t) * (64 * (256 : ℝ) ^ k) ^ 2 ≤ 1 := by
    rw [mul_comm 2 t, pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hlam_nn _) (by positivity)) hlin 2).trans_eq
      (one_pow 2)
  have hm_sq : (m : ℝ) ^ 2 ≤ (16 * (256 : ℝ) ^ k) ^ 2 * (s : ℝ) ^ 2 := by
    have hlt : m < 8 * 256 ^ k * (s + 1) := Nat.lt_mul_div_succ m (by positivity)
    have hpos : 1 ≤ s := Nat.div_pos h8 (by positivity)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg m)
      (by exact_mod_cast (by nlinarith : m ≤ 16 * 256 ^ k * s)) 2
  calc lam ^ (2 * t) * (m : ℝ) ^ 2
      ≤ (lam ^ (2 * t) * (64 * (256 : ℝ) ^ k) ^ 2) * ((s : ℝ) ^ 2 / 16) :=
        (mul_le_mul_of_nonneg_left hm_sq (pow_nonneg hlam_nn _)).trans_eq (by ring)
    _ ≤ (s : ℝ) ^ 2 / 2 := by nlinarith [sq_nonneg (s : ℝ)]

/-- **Per-`k` explicit computable Boolean quadratic-form time–space lower bound for oblivious
multi-read branching programs**: instantiates `quadForm_oblivious_timeSpace_lower_bound` on the
**`k`-indexed** family `expanderWalkQuadForm m (expanderWalkPower (4 * k))` (`ReadK.lean`),
yielding `2 ^ (m / (8 * 256 ^ k) / D_k) ≤ 4 * P.size ^ (32 * k ^ 2 + 1)` where
`D_k = 2 * (2 * 257 ^ 12) ^ expanderWalkPower (4 * k)`.

Because the target function `expanderWalkQuadForm m (expanderWalkPower (4 * k))` itself depends on
`k` through the walk length `expanderWalkPower (4 * k) = 64 * 256 ^ k * 400 * 257 ^ 16`, this is a
per-`k` bound rather than a tradeoff curve for one fixed function. Moreover,
`D_k` grows doubly-exponentially in `k`, so the threshold hypothesis `hm_D` applies only in the
astronomical regime `m ≥ 2 ^ (2.3 * 10 ^ 47)` even at `k = 1`. -/
theorem expanderWalkQuadForm_oblivious_timeSpace_lower_bound {m T k : ℕ}
    (hk : 1 ≤ k)
    (hm_k : 32 * k ≤ m)
    (hm_D : 16 * 256 ^ k * (2 * (2 * 257 ^ 12) ^ expanderWalkPower (4 * k)) ≤ m)
    (P : BranchingProgram (Fin m) Bool) (hrun : P.RunsInTime T)
    (hobl : P.IsOblivious T) (hT : T ≤ k * m)
    (hP : ∀ x, P.eval x = expanderWalkQuadForm m (expanderWalkPower (4 * k)) x) :
    2 ^ (m / (8 * 256 ^ k) / (2 * (2 * 257 ^ 12) ^ expanderWalkPower (4 * k))) ≤
      4 * P.size ^ (32 * k ^ 2 + 1) := by
  set t := expanderWalkPower (4 * k)
  set D_k := 2 * (2 * 257 ^ 12) ^ t
  set s := m / (8 * 256 ^ k)
  have hD_pos : 1 ≤ D_k := Nat.mul_pos (by omega) (pow_pos (by omega) t)
  have hs_ge_D : D_k ≤ s := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hspec := arithmeticExpander_spectralDecay (m := m) (k := k) (by nlinarith [hD_pos])
  refine quadForm_oblivious_timeSpace_lower_bound (expanderWalkQuadMatrix m t) hk hm_k
    (Nat.div_pos hs_ge_D hD_pos) (fun A B hAB hA hB => ?_) P hrun hobl hT hP
  rw [expanderWalkQuadMatrix, upperHalfAdjMatrix_add_transpose]
  simpa [D_k, Fintype.card_prod, Fintype.card_fin] using
    blockRank_toSimpleGraph_pow_ge (RotationMap.arithmeticExpander m) A B hAB hA hB hspec

private theorem quadForm_two_flip_sum_eq {m : ℕ} (Q : Matrix (Fin m) (Fin m) (ZMod 2))
    (x₀ : Fin m → Bool) {a b : Fin m} (hab : a ≠ b) :
    let toV (x : Fin m → Bool) : Fin m → ZMod 2 := fun i => if x i then 1 else 0
    let x10 := Function.update x₀ a (!x₀ a)
    let x01 := Function.update x₀ b (!x₀ b)
    let x11 := Function.update x10 b (!x₀ b)
    toV x₀ ⬝ᵥ Q *ᵥ toV x₀ + toV x10 ⬝ᵥ Q *ᵥ toV x10 +
      toV x01 ⬝ᵥ Q *ᵥ toV x01 + toV x11 ⬝ᵥ Q *ᵥ toV x11 = (Q + Qᵀ) a b := by
  classical
  intro toV x10 x01 x11
  have hflip (c : Bool) :
      (if (!c) = true then (1 : ZMod 2) else 0) = (if c = true then 1 else 0) + 1 := by
    cases c <;> decide
  have hupd (x : Fin m → Bool) (k : Fin m) :
      toV (Function.update x k (!x k)) = toV x + Pi.single k 1 := funext fun i => by
    by_cases h : i = k
    · subst h
      simpa only [toV, Function.update_self, Pi.add_apply, Pi.single_eq_same] using hflip (x i)
    · simp [toV, h]
  have hv11 : toV x11 = toV x₀ + Pi.single a 1 + Pi.single b 1 := by
    have hxb : x10 b = x₀ b := Function.update_of_ne hab.symm _ _
    rw [show x11 = Function.update x10 b (!x10 b) by simp only [x11, hxb], hupd, hupd]
  rw [hupd x₀ a, hupd x₀ b, hv11]
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp only [mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct, mulVec_single,
    MulOpposite.op_one, one_smul, col_apply, Matrix.add_apply, transpose_apply, one_mul]
  linear_combination (2 * (toV x₀ ⬝ᵥ Q *ᵥ toV x₀) + Q a a + Q b b +
    toV x₀ ⬝ᵥ Q.col a + (Q *ᵥ toV x₀) a + toV x₀ ⬝ᵥ Q.col b + (Q *ᵥ toV x₀) b) * h2

/-- **Sublinear-time impossibility for unrestricted non-oblivious Boolean branching programs**:
any general (non-oblivious, arbitrary-size) deterministic Boolean branching program computing
`BitString.quadForm Q`, where `Q + Qᵀ` has `blockRank ≥ 1` on every disjoint pair of size `≥ s`
(`2 * s ≤ m`), cannot run in time `m - 2 * s`. -/
theorem quadForm_sublinear_time_impossible {m s : ℕ}
    (Q : Matrix (Fin m) (Fin m) (ZMod 2)) (h2s : 2 * s ≤ m)
    (hrank : ∀ A B : Finset (Fin m), Disjoint A B → s ≤ A.card → s ≤ B.card →
      1 ≤ (Q + Qᵀ).blockRank (↑A : Set (Fin m)) (↑B : Set (Fin m)))
    (P : BranchingProgram (Fin m) Bool)
    (hP : ∀ x, P.eval x = BitString.quadForm Q x) :
    ¬ P.RunsInTime (m - 2 * s) := by
  classical
  intro hrun
  have hQ_ne : Q + Qᵀ ≠ 0 := by
    obtain ⟨A, B, -, -, hAB, hA, hB⟩ := BranchingProgram.exists_two_disjoint_subsets_card_eq
      (S := (univ : Finset (Fin m))) (by simpa using h2s)
    exact ne_zero_of_blockRank_pos (Q + Qᵀ) (hrank A B hAB hA.ge hB.ge)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
    (show 0 < #{x : Fin m → Bool | BitString.quadForm Q x = true} by
      have := card_quadForm_true_ge Q hQ_ne
      have : 0 < 2 ^ m := pow_pos (by omega) m
      omega)
  set Q₀ : Finset (Fin m) := P.queriesAt P.start (m - 2 * s) x₀
  have hQ₀_le : Q₀.card ≤ m - 2 * s := P.card_queriesAt_le P.start (m - 2 * s) x₀
  have hcompl_ge : 2 * s ≤ Q₀ᶜ.card := by finset_card [Q₀, hQ₀_le]
  obtain ⟨A, B, hAsub, hBsub, hAB, hAcard, hBcard⟩ :=
    BranchingProgram.exists_two_disjoint_subsets_card_eq hcompl_ge
  have hdisj : Disjoint Q₀ (A ∪ B) := Finset.disjoint_union_right.mpr
    ⟨disjoint_compl_right.mono_right hAsub, disjoint_compl_right.mono_right hBsub⟩
  have hval_true (x : Fin m → Bool) (hx : ∀ i, i ∉ A ∪ B → x i = x₀ i) :
      (fun i => if x i then (1 : ZMod 2) else 0) ⬝ᵥ
        Q *ᵥ (fun i => if x i then (1 : ZMod 2) else 0) = 1 := by
    have hstep := (P.iterStep_eq_of_disjoint_queriesAt hdisj hx).1
    have hsink : P.stepOf (P.iterStep x₀ (m - 2 * s) P.start) = .sink true := by
      rw [P.stepOf_iterStep_eq_sink_of_evalTime_le x₀ (m - 2 * s) P.start (hrun x₀)]
      exact congrArg BranchingProgram.Step.sink ((hP x₀).trans (mem_filter.mp hx₀).2)
    have heval : BitString.quadForm Q x = true :=
      (hP x).symm.trans
        (P.eval_eq_of_stepOf_iterStep_sink x (m - 2 * s) P.start (hstep.symm ▸ hsink))
    simp only [BitString.quadForm, BitString.bitVal] at heval
    exact of_decide_eq_true heval
  obtain ⟨a, haA, b, hbB, hab_nz⟩ :=
    exists_ne_zero_of_blockRank_pos (Q + Qᵀ) (hrank A B hAB hAcard.ge hBcard.ge)
  have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hAB haA (h ▸ hbB)
  have hsum4 := quadForm_two_flip_sum_eq Q x₀ hab_ne
  dsimp only at hsum4
  rw [hval_true x₀ (fun _ _ => rfl),
    hval_true _ (fun i hi => by simp [show i ≠ a from fun h => hi (h ▸ mem_union_left B haA)]),
    hval_true _ (fun i hi => by simp [show i ≠ b from fun h => hi (h ▸ mem_union_right A hbB)]),
    hval_true _ (fun i hi => by
      simp [show i ≠ b from fun h => hi (h ▸ mem_union_right A hbB),
        show i ≠ a from fun h => hi (h ▸ mem_union_left B haA)])] at hsum4
  exact hab_nz ((show (1 : ZMod 2) + 1 + 1 + 1 = 0 by decide) ▸ hsum4).symm

end Cslib.BranchingPrograms
