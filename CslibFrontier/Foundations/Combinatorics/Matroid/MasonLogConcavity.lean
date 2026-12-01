/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2

import all CslibFrontier.Foundations.Combinatorics.Matroid.MatroidAtlas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mason's Second Conjecture and Spanning-Forest Log-Concavity

Proves **Mason's second conjecture** (ultra-log-concavity of independent-set counts) for all finite
matroids `M : Matroid α` (`[M.Finite]`) via the elementary rational combinatorial-atlas method of
[ChanPak2022] (Section 4), derives independent-set log-concavity ([AdiprasitoHuhKatz2018],
Theorem 9.9(3)), constructs the graphic (cycle) matroid `SimpleGraph.cycleMatroid` on Mathlib's
`Matroid`, and deduces ultra-log-concavity and log-concavity for spanning-forest counts of all
finite simple graphs.

The matroid headline `Matroid.mason_ultra_log_concave` establishes **Mason's second conjecture**
`(k + 1) * I_{k+1}(M) * I_{k-1}(M) ≤ k * I_k(M)^2` ([HuhSchroterWang2022], Corollary 9;
[ChanPak2022], Theorem 4.1), not Mason's third/strongest conjecture with the additional
`(n - k + 1) / (n - k)` factor. For a simple graph `G`, `SimpleGraph.spanningForestCount G k`
counts all acyclic `k`-edge spanning subgraphs `H ≤ G` (distinguishing it from maximal spanning
forests in `CslibFrontier.Algorithms.Lean.Kruskal.Basic`).

## Main definitions

* `Matroid.indepCount`: number `I_k(M)` of `k`-element independent subsets of a matroid `M`.
* `SimpleGraph.cycleMatroid`: the graphic (cycle) matroid of a finite simple graph `G`.
* `SimpleGraph.spanningForestCount`: number `τ_k(G)` of `k`-edge acyclic spanning subgraphs of `G`.

## Main results

* `Matroid.mason_ultra_log_concave`: for every finite matroid `M` and `1 ≤ k`,
  `(k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2`.
* `Matroid.indepCount_log_concave`: for every finite matroid `M` and `1 ≤ k`,
  `M.indepCount (k + 1) * M.indepCount (k - 1) ≤ (M.indepCount k) ^ 2`.
* `SimpleGraph.spanningForestCount_ultra_log_concave`: for every finite simple graph `G` and
  `1 ≤ k`, `(k + 1) * G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
  k * (G.spanningForestCount k) ^ 2`.
* `SimpleGraph.spanningForestCount_log_concave`: for every finite simple graph `G` and `1 ≤ k`,
  `G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤ (G.spanningForestCount k) ^ 2`.

## References

* [K. Adiprasito, J. Huh, and E. Katz, *Hodge theory for combinatorial geometries*, Ann. of Math.
  188 (2018), no. 2, 381–452][AdiprasitoHuhKatz2018] (arXiv:1511.02888, Section 9, Theorem 9.9(3)).
* [S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, Expo. Math. 40 (2022),
  no. 4, 1014–1048][ChanPak2022] (arXiv:2203.01533, Section 4.1, Theorem 4.1 and Sections 3–4.4).
* [J. Huh, B. Schröter, and B. Wang, *Correlation bounds for fields and matroids*, J. Eur. Math.
  Soc. 24 (2022), no. 4, 1335–1351][HuhSchroterWang2022] (arXiv:1806.02675, Section 1,
  Conjecture 8(2) and Corollary 9).
* [J. H. Mason, *Matroids: unimodal conjectures and Motzkin's theorem*, Combinatorics (Oxford,
  1972), Inst. Math. Appl., 1972, pp. 207–220][Mason1972] (source of the three conjectures recorded
  as Conjecture 8(1)–(3) in [HuhSchroterWang2022]).
-/

public section

open Matrix

/-! ### 1. Inductive Combinatorial-Atlas Proof on the Private Finite-Set Kernel -/

section AtlasInduction

open Cslib.Combinatorics.Matroid

/-- Master induction: `MHypH M k` holds for every private finite matroid `M` and `1 ≤ k`. -/
private theorem mHypH_all : ∀ (k : ℕ), 1 ≤ k →
    ∀ {E : Type*} [Fintype E] [DecidableEq E] (M : FinMatroid E), MHypH M k := by
  classical
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk E _ _ M
    by_cases hm : m = 0
    · subst hm; exact mHypH_one M
    have hk2 : 2 ≤ m + 1 := by omega
    have hm1 : 1 ≤ m := by omega
    by_cases hI0 : M.indepCount (m + 2) = 0
    · intro v
      rw [dotProduct_matroidMat_mh_mh, hI0, Nat.cast_zero, mul_zero, mul_zero]
      exact sq_nonneg _
    have hIpos : 0 < M.indepCount (m + 2) := Nat.pos_of_ne_zero hI0
    rw [FinMatroid.indepCount, ncard_setOf_eq_card_filter] at hIpos
    obtain ⟨S₀, hS₀_mem⟩ := Finset.card_pos.mp hIpos
    have ⟨hS₀_ind, hS₀_card⟩ := (Finset.mem_filter.mp hS₀_mem).2
    have hhh_pos : 0 < mhVec E ⬝ᵥ (matroidMat M (m + 1) *ᵥ mhVec E) := by
      rw [dotProduct_matroidMat_mh_mh]
      have hpos : 0 < M.indepCount (m + 2) := Nat.pos_of_ne_zero hI0
      positivity
    refine hyp_of_orth_nonpos (matroidMat_symm M (m + 1)) (mhVec E) hhh_pos fun v hvh => ?_
    let d : E → ℚ := fun u => ∑ f : E, matroidMat M (m + 1) (Sum.inl u) (Sum.inl f)
    let R : (E ⊕ Unit → ℚ) → E → ℚ := fun w u => (matroidMat M (m + 1) *ᵥ w) (Sum.inl u)
    have hd_eq : ∀ u : E, d u = ((m + 1 : ℕ) : ℚ) *
        ((Finset.univ.filter fun S : Finset E => S ∈ M.Indep ∧ S.card = m + 2 ∧ u ∈ S).card : ℚ) :=
      fun u => by
        rw [← ncard_setOf_eq_card_filter]
        exact sum_matroidMat_inl_inl M (m + 1) u
    have hd_nn : ∀ u : E, 0 ≤ d u := fun u => by rw [hd_eq]; positivity
    have hd_pos_iff : ∀ u : E, 0 < d u ↔
        ∃ S : Finset E, S ∈ M.Indep ∧ S.card = m + 2 ∧ u ∈ S := by
      intro u
      rw [hd_eq]
      have hm_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
      rw [mul_pos_iff_of_pos_left hm_pos, Nat.cast_pos, Finset.card_pos]
      constructor
      · rintro ⟨S, hS⟩; exact ⟨S, (Finset.mem_filter.mp hS).2⟩
      · rintro ⟨S, hS⟩; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
    have hinact_zero : ∀ u : E, d u = 0 → ∀ j : E ⊕ Unit,
        matroidMat M (m + 1) (Sum.inl u) j = 0 := by
      intro u hdu j
      rcases j with f | ⟨⟩
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun f' _ =>
          matroidMat_nonneg M (m + 1) (Sum.inl u) (Sum.inl f')).mp hdu f (Finset.mem_univ f)
      · simp only [matroidMat, ncard_setOf_eq_card_filter]; norm_cast
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S _ ⟨hSI, hScard, huS⟩
        obtain ⟨T, hST, _, hTI, hTcard⟩ := M.indep_extend 1 hSI hS₀_ind (by omega)
        have hpos : 0 < d u := (hd_pos_iff u).mpr ⟨T, hTI, by omega, hST huS⟩
        linarith
    let U := { u : E // 0 < d u }
    have hU_nonempty : Nonempty U := by
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
      exact ⟨⟨e₀, (hd_pos_iff e₀).mpr ⟨S₀, hS₀_ind, hS₀_card, he₀⟩⟩⟩
    have hquad_bound : ∀ w : E ⊕ Unit → ℚ,
        w ⬝ᵥ (matroidMat M (m + 1) *ᵥ w) ≤ ∑ u : U, (R w u.val) ^ 2 / d u.val := by
      intro w
      have hpb := matroid_pullback_quad M hk2 w
      have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
      have hterm_le : ∀ u : { u : E // {u} ∈ M.Indep },
          restrictVec u.val w ⬝ᵥ
            (matroidMat (M.contract u.val u.property) m *ᵥ restrictVec u.val w) ≤
          if 0 < d u.val then (m : ℚ) * ((R w u.val) ^ 2 / d u.val) else 0 := by
        intro u
        have hdu_eq : mhVec { e : E // e ≠ u.val } ⬝ᵥ
            (matroidMat (M.contract u.val u.property) m *ᵥ mhVec { e : E // e ≠ u.val }) =
            (m : ℚ) * d u.val := by
          have hrow := matroid_pullback_row M hk2 u.val u.property (mhVec E)
          have hres : restrictVec u.val (mhVec E) = mhVec { e : E // e ≠ u.val } := by
            funext idx; rcases idx with a | ⟨⟩ <;> rfl
          rw [hres] at hrow
          have halign : mhVec { e : E // e ≠ u.val } ⬝ᵥ
              (matroidMat (M.contract u.val u.property) m *ᵥ mhVec { e : E // e ≠ u.val }) =
              ((m + 1 - 1 : ℕ) : ℚ) * (matroidMat M (m + 1) *ᵥ mhVec E) (Sum.inl u.val) := by
            simpa [Nat.add_sub_cancel] using hrow
          rw [halign]
          simp only [Nat.add_sub_cancel, mulVec, dotProduct, Fintype.sum_sum_type, mhVec,
            mul_one, mul_zero, Finset.sum_const_zero, add_zero, d]
        by_cases hpos : 0 < d u.val
        · simp only [hpos, ↓reduceIte]
          have hih := ih hm1 (M.contract u.val u.property) (restrictVec u.val w)
          have hrow := matroid_pullback_row M hk2 u.val u.property w
          simp only [Nat.add_sub_cancel] at hrow
          rw [hdu_eq, hrow] at hih
          have hden : 0 < (m : ℚ) * d u.val := mul_pos hm_pos hpos
          have hdiv := (le_div_iff₀ hden).mpr hih
          have hsimp : ((m : ℚ) * R w u.val) ^ 2 / ((m : ℚ) * d u.val) =
              (m : ℚ) * ((R w u.val) ^ 2 / d u.val) := by
            have hne_m : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
            have hne_d : d u.val ≠ 0 := ne_of_gt hpos
            field_simp [hne_m, hne_d]
          exact hdiv.trans_eq hsimp
        · simp only [hpos, ↓reduceIte]
          have hno : ∀ r ≤ m + 2, ∀ S : Finset E, S ∈ M.Indep → S.card = r → u.val ∉ S := by
            intro r hr S hSI hScard huS
            obtain ⟨T, hST, _, hTI, hTcard⟩ := M.indep_extend (m + 2 - r) hSI hS₀_ind (by omega)
            exact hpos ((hd_pos_iff u.val).mpr ⟨T, hTI, by omega, hST huS⟩)
          have hu_not_map : ∀ T : Finset { e : E // e ≠ u.val },
              u.val ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := fun T => by
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
            rintro ⟨x, _, hx⟩; exact x.property hx
          have hMu0 : ∀ i j, matroidMat (M.contract u.val u.property) m i j = 0 := by
            intro i j
            have hzero : ∀ (P : Finset { e : E // e ≠ u.val } → Prop),
                (∀ T, ¬ P T) → ({T | P T}.ncard : ℚ) = 0 := fun P h => by
              rw [ncard_setOf_eq_card_filter]
              simp [Finset.filter_eq_empty_iff.mpr fun T _ => h T]
            rcases i with a | ⟨⟩ <;> rcases j with b | ⟨⟩ <;> dsimp only [matroidMat]
            · split_ifs
              · rfl
              · exact hzero _ fun T ⟨hTI, hTcard, _, _⟩ =>
                  hno (m + 2) le_rfl _ hTI
                    (by rw [Finset.card_insert_of_notMem (hu_not_map T), Finset.card_map, hTcard])
                    (Finset.mem_insert_self u.val _)
            · exact hzero _ fun T ⟨hTI, hTcard, _⟩ =>
                hno (m + 1) (by omega) _ hTI
                  (by rw [Finset.card_insert_of_notMem (hu_not_map T), Finset.card_map, hTcard])
                  (Finset.mem_insert_self u.val _)
            · exact hzero _ fun T ⟨hTI, hTcard, _⟩ =>
                hno (m + 1) (by omega) _ hTI
                  (by rw [Finset.card_insert_of_notMem (hu_not_map T), Finset.card_map, hTcard])
                  (Finset.mem_insert_self u.val _)
            · exact hzero _ fun T ⟨hTI, hTcard⟩ =>
                hno m (by omega) _ hTI
                  (by
                    rw [Finset.card_insert_of_notMem (hu_not_map T), Finset.card_map, hTcard]
                    omega)
                  (Finset.mem_insert_self u.val _)
          simp [dotProduct, mulVec, hMu0]
      have hsum_le : (m : ℚ) * (w ⬝ᵥ (matroidMat M (m + 1) *ᵥ w)) ≤
          (m : ℚ) * ∑ u : U, (R w u.val) ^ 2 / d u.val := by
        simp only [Nat.add_sub_cancel] at hpb
        rw [← hpb]
        refine (Finset.sum_le_sum fun u _ => hterm_le u).trans (le_of_eq ?_)
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : U → E) h))
          (fun u _ => by
            obtain ⟨S, hSI, _, huS⟩ := (hd_pos_iff u.val).mp u.property
            exact ⟨⟨u.val, M.indep_subset (Finset.singleton_subset_iff.mpr huS) hSI⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩, rfl⟩)
          (fun _ _ => rfl)
      exact le_of_mul_le_mul_left hsum_le hm_pos
    let A_U : U → U → ℚ := fun u w => matroidMat M (m + 1) (Sum.inl u.val) (Sum.inl w.val)
    have hA_sym : ∀ u w : U, A_U u w = A_U w u := fun u w =>
      (matroidMat_symm M (m + 1)).apply (Sum.inl w.val) (Sum.inl u.val)
    have hA_nn : ∀ u w : U, 0 ≤ A_U u w := fun u w => matroidMat_nonneg M (m + 1) _ _
    have hA_conn : ∀ u₁ u₂ : U, u₁ ≠ u₂ → 0 < A_U u₁ u₂ ∨ ∃ t : U, 0 < A_U u₁ t ∧ 0 < A_U t u₂ := by
      intro u₁ u₂ hne
      obtain ⟨S₁, hS₁I, hS₁card, hu₁S₁⟩ := (hd_pos_iff u₁.val).mp u₁.property
      obtain ⟨S₂, hS₂I, _, hu₂S₂⟩ := (hd_pos_iff u₂.val).mp u₂.property
      have hu₂_ind : {u₂.val} ∈ M.Indep :=
        M.indep_subset (Finset.singleton_subset_iff.mpr hu₂S₂) hS₂I
      obtain ⟨T, hu₂T, hTsub, hTI, hTcard⟩ :=
        M.indep_extend (m + 1) hu₂_ind hS₁I (by rw [Finset.card_singleton]; omega)
      have hu₂_in_T : u₂.val ∈ T := hu₂T (Finset.mem_singleton_self u₂.val)
      have hpos_of : ∀ {a b : U} {S : Finset E}, a ≠ b → S ∈ M.Indep → S.card = m + 2 →
          a.val ∈ S → b.val ∈ S → 0 < A_U a b := by
        intro a b S hab hSI hSc haS hbS
        have hab' : a.val ≠ b.val := fun h => hab (Subtype.ext h)
        simp only [A_U, matroidMat, hab', ↓reduceIte, ncard_setOf_eq_card_filter, Nat.cast_pos]
        exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSI, hSc, haS, hbS⟩⟩
      by_cases hu₁_in_T : u₁.val ∈ T
      · exact Or.inl (hpos_of hne hTI (by omega) hu₁_in_T hu₂_in_T)
      · have hT_erase_pos : 0 < (T.erase u₂.val).card := by
          rw [Finset.card_erase_of_mem hu₂_in_T]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hT_erase_pos
        have hxu₂ : x ≠ u₂.val := (Finset.mem_erase.mp hx).1
        have hxT : x ∈ T := (Finset.mem_erase.mp hx).2
        have hxS₁ : x ∈ S₁ := by
          rcases Finset.mem_union.mp (hTsub hxT) with h | h
          · exact absurd (Finset.mem_singleton.mp h) hxu₂
          · exact h
        have hxu₁ : x ≠ u₁.val := fun h => hu₁_in_T (h ▸ hxT)
        let t : U := ⟨x, (hd_pos_iff x).mpr ⟨T, hTI, by omega, hxT⟩⟩
        have hne1t : u₁ ≠ t := fun h => hxu₁ (congrArg Subtype.val h).symm
        have hnet2 : t ≠ u₂ := fun h => hxu₂ (congrArg Subtype.val h)
        exact Or.inr ⟨t, hpos_of hne1t hS₁I hS₁card hu₁S₁ hxS₁,
          hpos_of hnet2 hTI (by omega) hxT hu₂_in_T⟩
    have hd_U_eq : ∀ u : U, (∑ u' : U, A_U u u') = d u.val := fun u =>
      (sum_subtype_of_zero (fun w : E => 0 < d w)
        (fun w => matroidMat M (m + 1) (Sum.inl u.val) (Sum.inl w))
        fun w hw => by
          have hdw0 : d w = 0 := le_antisymm (not_lt.mp hw) (hd_nn w)
          rw [(matroidMat_symm M (m + 1)).apply (Sum.inl w) (Sum.inl u.val),
            hinact_zero w hdw0]).symm
    have hsum_Rv : ∑ u : U, R v u.val = 0 := by
      have htot : ∑ u : E, R v u = 0 := by
        have : v ⬝ᵥ (matroidMat M (m + 1) *ᵥ mhVec E) = ∑ u : E, R v u := by
          rw [dotProduct_mulVec_comm (matroidMat_symm M (m + 1))]
          simp only [dotProduct, Fintype.sum_sum_type, mhVec, one_mul, zero_mul,
            Finset.sum_const_zero, add_zero, R]
        linarith
      refine (sum_subtype_of_zero (fun u : E => 0 < d u) (R v) fun u hu => by
        have hdu0 : d u = 0 := le_antisymm (not_lt.mp hu) (hd_nn u)
        exact Finset.sum_eq_zero fun j _ => by
          dsimp only; rw [hinact_zero u hdu0 j, zero_mul]).symm.trans htot
    obtain ⟨hL_psd, hL_surj⟩ := laplacian_surj A_U hA_sym hA_nn hA_conn
    obtain ⟨wU, hwU⟩ := hL_surj (fun u : U => R v u.val) hsum_Rv
    let δ : E ⊕ Unit → ℚ
      | Sum.inl u => if h : 0 < d u then wU ⟨u, h⟩ else 0
      | Sum.inr () => 0
    let v' : E ⊕ Unit → ℚ := v + δ
    have hRv' : ∀ u : U, R v' u.val = d u.val * wU u := by
      intro u
      have hLw := congrFun hwU u; dsimp only at hLw; rw [hd_U_eq u] at hLw
      have hRδ : R δ u.val = ∑ u' : U, A_U u u' * wU u' := by
        simp only [R, mulVec, dotProduct, Fintype.sum_sum_type, δ, mul_zero,
          Finset.sum_const_zero, add_zero]
        rw [sum_subtype_of_zero (fun w : E => 0 < d w)]
        · refine Finset.sum_congr rfl fun u' _ => by simp [A_U, u'.property]
        · intro w hw; simp [hw]
      have hRadd : R v' u.val = R v u.val + R δ u.val := by
        simp only [R, v', Matrix.mulVec_add, Pi.add_apply]
      linarith
    have hδv : δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) = ∑ u : U, wU u * R v u.val := by
      simp only [dotProduct, Fintype.sum_sum_type, δ, zero_mul, Finset.sum_const_zero, add_zero]
      rw [sum_subtype_of_zero (fun u : E => 0 < d u)]
      · refine Finset.sum_congr rfl fun u _ => by simp [R, u.property]
      · intro u hu; simp [hu]
    have hδδ : δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ δ) =
        ∑ u : U, wU u * (∑ u' : U, A_U u u' * wU u') := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, δ, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [sum_subtype_of_zero (fun u : E => 0 < d u)]
      · refine Finset.sum_congr rfl fun u _ => ?_
        simp only [u.property, ↓reduceDIte]
        congr 1
        rw [sum_subtype_of_zero (fun j : E => 0 < d j)]
        · refine Finset.sum_congr rfl fun u' _ => by simp [A_U, u'.property]
        · intro j hj; simp [hj]
      · intro u hu; simp [hu]
    have hbd := hquad_bound v'
    have hRHS : ∑ u : U, (R v' u.val) ^ 2 / d u.val = ∑ u : U, d u.val * (wU u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hRv' u]; have hne : d u.val ≠ 0 := ne_of_gt u.property; field_simp [hne]
    have hLHS : v' ⬝ᵥ (matroidMat M (m + 1) *ᵥ v') =
        v ⬝ᵥ (matroidMat M (m + 1) *ᵥ v) + 2 * (δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ v)) +
          δ ⬝ᵥ (matroidMat M (m + 1) *ᵥ δ) := by
      simp only [v', add_dotProduct, Matrix.mulVec_add, dotProduct_add,
        dotProduct_mulVec_comm (matroidMat_symm M (m + 1)) v δ]
      ring
    have hLw_form : ∑ u : U, wU u * R v u.val =
        (∑ u : U, d u.val * (wU u) ^ 2) - ∑ u : U, wU u * (∑ u' : U, A_U u u' * wU u') := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hLw := congrFun hwU u; dsimp only at hLw; rw [hd_U_eq u] at hLw; rw [← hLw]; ring
    have hpsd_w : 0 ≤ (∑ u : U, d u.val * (wU u) ^ 2) -
        ∑ u : U, wU u * (∑ u' : U, A_U u u' * wU u') := by
      have h0 := hL_psd wU
      rw [← Finset.sum_sub_distrib]
      convert h0 using 1
      refine Finset.sum_congr rfl fun u _ => by dsimp only; rw [hd_U_eq u]; ring
    linarith

private theorem finMatroid_mason_ultra_log_concave {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2 := by
  have h := mHypH_all k hk M (me0Vec E)
  rw [dotProduct_matroidMat_me0_me0, dotProduct_matroidMat_mh_mh,
    dotProduct_mulVec_comm (matroidMat_symm M k), dotProduct_matroidMat_mh_me0] at h
  have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
  have hq : (((k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) : ℕ) : ℚ) ≤
      ((k * (M.indepCount k) ^ 2 : ℕ) : ℚ) := by
    have h1 : (k : ℚ) * (((k + 1 : ℕ) : ℚ) * (M.indepCount (k + 1) : ℚ) *
        (M.indepCount (k - 1) : ℚ)) ≤ (k : ℚ) * ((k : ℚ) * (M.indepCount k : ℚ) ^ 2) := by
      linarith
    have h2 := le_of_mul_le_mul_left h1 hk_pos
    push_cast at h2 ⊢; linarith
  exact_mod_cast hq

end AtlasInduction

/-! ### 2. Independent-Set Counts and Mason's Second Conjecture on `Matroid` -/

namespace Matroid

/-- The number `I_k(M)` of `k`-element independent subsets of a matroid `M`. -/
@[expose] noncomputable def indepCount {α : Type*} (M : Matroid α) (k : ℕ) : ℕ :=
  {I : Set α | M.Indep I ∧ I.encard = k}.ncard

/-- Every matroid has exactly one `0`-element independent set (the empty set). -/
@[simp] theorem indepCount_zero {α : Type*} (M : Matroid α) : M.indepCount 0 = 1 := by
  have hset : {I : Set α | M.Indep I ∧ I.encard = (0 : ℕ)} = {∅} := by
    ext I
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, Set.encard_eq_zero]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ M.empty_indep, h⟩⟩
  rw [indepCount, hset, Set.ncard_singleton]

/-- On a finite ground type, `M.indepCount k` equals the number of `k`-element `Finset`s
independent in `M`. -/
theorem indepCount_eq_card_finset {α : Type*} [Fintype α] (M : Matroid α)
    (k : ℕ) [DecidablePred fun S : Finset α => M.Indep (S : Set α) ∧ S.card = k] :
    M.indepCount k =
      (Finset.univ.filter fun S : Finset α => M.Indep (S : Set α) ∧ S.card = k).card := by
  classical
  rw [indepCount, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun (S : Finset α) _ => (S : Set α))
    (fun S hS => by
      have ⟨hSI, hScard⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
      exact ⟨hSI, by rw [Set.encard_coe_eq_coe_finsetCard, hScard]⟩)
    (fun _ _ _ _ h => Finset.coe_injective h)
    (fun I hI => by
      have hfin : I.Finite := Set.toFinite I
      refine ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa only [Set.Finite.coe_toFinset] using hI.1
      · have hcard := hI.2
        rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hcard
        exact Nat.cast_injective hcard)

/-- **Mason's second conjecture** (ultra-log-concavity of independent-set counts;
[HuhSchroterWang2022], Corollary 9; [ChanPak2022], Theorem 4.1; conjectured by [Mason1972]):
for every finite matroid `M` and `1 ≤ k`,
`(k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2`.

This establishes Mason's second conjecture (`I_k^2 ≥ ((k + 1) / k) I_{k-1} I_{k+1}`), not Mason's
third/strongest conjecture with the additional `(n - k + 1) / (n - k)` factor. -/
theorem mason_ultra_log_concave {α : Type*} (M : Matroid α) [M.Finite]
    {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) ≤ k * (M.indepCount k) ^ 2 := by
  classical
  let : Fintype M.E := M.ground_finite.fintype
  let M' : Cslib.Combinatorics.Matroid.FinMatroid M.E :=
    { Indep := { S : Finset M.E | M.Indep (Subtype.val '' (S : Set M.E)) }
      indep_empty := by simp
      indep_subset := fun _ _ hsub hJ => hJ.subset (Set.image_mono (Finset.coe_subset.mpr hsub))
      indep_aug := fun I J hI hJ hlt => by
        have hcard : (Subtype.val '' (I : Set M.E)).encard <
            (Subtype.val '' (J : Set M.E)).encard := by
          rw [Subtype.val_injective.encard_image, Subtype.val_injective.encard_image,
            Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard]
          exact Nat.cast_lt.mpr hlt
        obtain ⟨e, ⟨heJ, heI⟩, hIe⟩ := hI.exists_insert_of_encard_lt hJ hcard
        obtain ⟨x, hxJ, rfl⟩ := heJ
        have hxI : x ∉ I := fun h => heI ⟨x, h, rfl⟩
        refine ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩, ?_⟩
        change M.Indep (Subtype.val '' ((insert x I : Finset M.E) : Set M.E))
        rw [Finset.coe_insert, Set.image_insert_eq]
        exact hIe }
  have hcount : ∀ r : ℕ, M.indepCount r = M'.indepCount r := fun r => by
    symm
    refine Set.ncard_congr (fun (S : Finset M.E) _ => Subtype.val '' (S : Set M.E))
      (fun S hS => by
        refine ⟨hS.1, ?_⟩
        rw [Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hS.2])
      (fun S₁ _ S₂ _ h =>
        Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective h))
      (fun I hI => by
        let S : Finset M.E := Finset.univ.filter fun x : M.E => x.val ∈ I
        have himg : Subtype.val '' (S : Set M.E) = I := by
          ext a
          simp only [S, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨fun ⟨x, hx, hxa⟩ => hxa ▸ hx, fun ha => ⟨⟨a, hI.1.subset_ground ha⟩, ha, rfl⟩⟩
        refine ⟨S, ⟨?_, ?_⟩, himg⟩
        · change M.Indep (Subtype.val '' (S : Set M.E))
          rw [himg]; exact hI.1
        · have henc := hI.2
          rw [← himg, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard] at henc
          exact Nat.cast_injective henc)
  rw [hcount (k + 1), hcount (k - 1), hcount k]
  exact finMatroid_mason_ultra_log_concave M' hk

/-- **Log-concavity of matroid independent-set counts** ([AdiprasitoHuhKatz2018], Theorem 9.9(3);
conjectured by [Mason1972]): for every finite matroid `M` and `1 ≤ k`,
`M.indepCount (k + 1) * M.indepCount (k - 1) ≤ (M.indepCount k) ^ 2`. -/
theorem indepCount_log_concave {α : Type*} (M : Matroid α) [M.Finite]
    {k : ℕ} (hk : 1 ≤ k) :
    M.indepCount (k + 1) * M.indepCount (k - 1) ≤ (M.indepCount k) ^ 2 := by
  have h := M.mason_ultra_log_concave hk
  have hle : k * (M.indepCount (k + 1) * M.indepCount (k - 1)) ≤ k * (M.indepCount k) ^ 2 :=
    calc k * (M.indepCount (k + 1) * M.indepCount (k - 1))
        ≤ (k + 1) * (M.indepCount (k + 1) * M.indepCount (k - 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_succ k)
      _ = (k + 1) * M.indepCount (k + 1) * M.indepCount (k - 1) := by ring
      _ ≤ k * (M.indepCount k) ^ 2 := h
  exact Nat.le_of_mul_le_mul_left hle (by omega)

end Matroid

/-! ### 3. Graphic (Cycle) Matroid and Spanning-Forest Log-Concavity -/

namespace SimpleGraph

/-- The cycle (graphic) matroid of a finite simple graph `G` on ground set `G.edgeSet`:
an edge set `I : Set (Sym2 V)` is independent iff `I ⊆ G.edgeSet` and
`SimpleGraph.fromEdgeSet I` is acyclic. -/
noncomputable def cycleMatroid {V : Type*} [Finite V] (G : SimpleGraph V) : Matroid (Sym2 V) :=
  letI := Classical.decEq V
  (IndepMatroid.ofFinset G.edgeSet
    (fun I : Finset (Sym2 V) =>
      (I : Set (Sym2 V)) ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic)
    ⟨by simp, by simp⟩
    (fun _ _ hJ hsub =>
      ⟨(Finset.coe_subset.mpr hsub).trans hJ.1,
        hJ.2.anti (SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr hsub))⟩)
    (fun I J hI hJ hlt => by
      let GI := SimpleGraph.fromEdgeSet (I : Set (Sym2 V))
      let GJ := SimpleGraph.fromEdgeSet (J : Set (Sym2 V))
      have hEdge_eq : ∀ {K : Finset (Sym2 V)}, (K : Set (Sym2 V)) ⊆ G.edgeSet →
          (SimpleGraph.fromEdgeSet (K : Set (Sym2 V))).edgeSet = (K : Set (Sym2 V)) := by
        intro K hK
        rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
        rw [Set.disjoint_left]
        intro e heK heD
        exact G.not_isDiag_of_mem_edgeSet (hK heK) heD
      have hcI : I.card + Nat.card GI.ConnectedComponent = Nat.card V := by
        have h := hI.2.ncard_edgeSet_add_card_connectedComponent
        rwa [hEdge_eq hI.1, Set.ncard_coe_finset] at h
      have hcJ : J.card + Nat.card GJ.ConnectedComponent = Nat.card V := by
        have h := hJ.2.ncard_edgeSet_add_card_connectedComponent
        rwa [hEdge_eq hJ.1, Set.ncard_coe_finset] at h
      have hcc_lt : Nat.card GJ.ConnectedComponent < Nat.card GI.ConnectedComponent := by omega
      have hex : ∃ e ∈ J, ∃ u v : V, e = s(u, v) ∧ ¬ GI.Reachable u v := by
        by_contra hnone
        push Not at hnone
        have hreach_imp : ∀ x y : V, GJ.Reachable x y → GI.Reachable x y := by
          intro x y ⟨p⟩
          induction p with
          | nil => exact SimpleGraph.Reachable.rfl
          | @cons a b c hadj _ ih =>
            rw [SimpleGraph.fromEdgeSet_adj] at hadj
            exact (hnone s(a, b) hadj.1 a b rfl).trans ih
        let φ : GJ.ConnectedComponent → GI.ConnectedComponent :=
          Quot.lift (fun x => GI.connectedComponentMk x) fun x y hxy =>
            SimpleGraph.ConnectedComponent.eq.mpr (hreach_imp x y hxy)
        have hsurj : Function.Surjective φ := fun c => by
          obtain ⟨x, rfl⟩ := c.exists_rep
          exact ⟨GJ.connectedComponentMk x, rfl⟩
        have : Finite GJ.ConnectedComponent :=
          Finite.of_surjective GJ.connectedComponentMk fun c => c.exists_rep
        have hle := Nat.card_le_card_of_surjective φ hsurj
        omega
      obtain ⟨e, heJ, u, v, rfl, hnotreach⟩ := hex
      have huv : u ≠ v := fun h => hnotreach (h ▸ SimpleGraph.Reachable.rfl)
      have heI : s(u, v) ∉ I := fun hmem => by
        have hadj : GI.Adj u v := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, huv⟩
        exact hnotreach hadj.reachable
      refine ⟨s(u, v), heJ, heI, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset (hJ.1 heJ) hI.1
      · have hsup : SimpleGraph.fromEdgeSet ((insert s(u, v) I : Finset (Sym2 V)) : Set (Sym2 V)) =
            GI ⊔ SimpleGraph.edge u v := by
          rw [Finset.coe_insert, Set.insert_eq, SimpleGraph.fromEdgeSet_union, sup_comm]
          rfl
        rw [hsup]
        exact hI.2.sup_edge_of_not_reachable hnotreach)
    (fun _ hI => hI.1)).matroid

/-- The ground set of `G.cycleMatroid` is `G.edgeSet`. -/
@[simp] theorem cycleMatroid_ground {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cycleMatroid.E = G.edgeSet := by
  classical
  dsimp only [cycleMatroid]
  rw [IndepMatroid.matroid_E, IndepMatroid.ofFinset_E]

/-- An edge set `I` is independent in `G.cycleMatroid` iff `I ⊆ G.edgeSet` and
`SimpleGraph.fromEdgeSet I` is acyclic. -/
@[simp] theorem cycleMatroid_indep_iff {V : Type*} [Finite V] (G : SimpleGraph V)
    {I : Set (Sym2 V)} :
    G.cycleMatroid.Indep I ↔ I ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet I).IsAcyclic := by
  classical
  dsimp only [cycleMatroid]
  rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep']
  constructor
  · intro h
    have hfin : I.Finite := Set.toFinite I
    simpa only [Set.Finite.coe_toFinset] using h hfin.toFinset (by simp)
  · intro ⟨hsub, hacyc⟩ J hJI
    exact ⟨hJI.trans hsub, hacyc.anti (SimpleGraph.fromEdgeSet_mono hJI)⟩

/-- The number `τ_k(G)` of `k`-edge acyclic spanning subgraphs (spanning forests with `k` edges)
of a simple graph `G`. Unlike maximal spanning forests (`Maximal (fun H => H ≤ G ∧ H.IsAcyclic)`
as in Kruskal's algorithm), this counts all acyclic spanning subgraphs `H ≤ G` with `k` edges. -/
@[expose] noncomputable def spanningForestCount {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  {H : SimpleGraph V | H ≤ G ∧ H.IsAcyclic ∧ H.edgeSet.encard = k}.ncard

/-- The number of `k`-edge acyclic spanning subgraphs of `G` equals the number of `k`-element
independent sets of `G.cycleMatroid`. -/
theorem spanningForestCount_eq_indepCount_cycleMatroid {V : Type*} [Finite V]
    (G : SimpleGraph V) (k : ℕ) :
    G.spanningForestCount k = G.cycleMatroid.indepCount k := by
  rw [spanningForestCount, Matroid.indepCount]
  refine Set.ncard_congr (fun (H : SimpleGraph V) _ => H.edgeSet)
    (fun H ⟨hHG, hHacyc, hHcard⟩ =>
      ⟨(G.cycleMatroid_indep_iff).mpr
        ⟨SimpleGraph.edgeSet_mono hHG, by rwa [SimpleGraph.fromEdgeSet_edgeSet]⟩, hHcard⟩)
    (fun _ _ _ _ h => SimpleGraph.edgeSet_inj.mp h)
    (fun I ⟨hIind, hIcard⟩ => by
      have ⟨hIsub, hIacyc⟩ := (G.cycleMatroid_indep_iff).mp hIind
      have hedge : (SimpleGraph.fromEdgeSet I).edgeSet = I := by
        rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
        intro e heI heD
        exact G.not_isDiag_of_mem_edgeSet (hIsub heI) heD
      refine ⟨SimpleGraph.fromEdgeSet I, ⟨?_, hIacyc, by rwa [hedge]⟩, hedge⟩
      rw [← G.fromEdgeSet_edgeSet]
      exact SimpleGraph.fromEdgeSet_mono hIsub)

/-- On a finite vertex type, `G.spanningForestCount k` equals the number of `k`-element acyclic
subsets of `G.edgeSet`. -/
theorem spanningForestCount_eq_card_finset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ)
    [DecidablePred fun I : Finset (Sym2 V) =>
      (I : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic ∧ I.card = k] :
    G.spanningForestCount k =
      (Finset.univ.filter fun I : Finset (Sym2 V) =>
        (I : Set (Sym2 V)) ⊆ G.edgeSet ∧
          (SimpleGraph.fromEdgeSet (I : Set (Sym2 V))).IsAcyclic ∧ I.card = k).card := by
  classical
  rw [G.spanningForestCount_eq_indepCount_cycleMatroid, G.cycleMatroid.indepCount_eq_card_finset]
  congr 1; ext I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycleMatroid_indep_iff]
  tauto

/-- **Ultra-log-concavity of spanning-forest counts** (Mason's second conjecture for graphic
matroids; [HuhSchroterWang2022], Corollary 9; [ChanPak2022], Theorem 4.1): for every finite simple
graph `G` and `1 ≤ k`,
`(k + 1) * G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
  k * (G.spanningForestCount k) ^ 2`. -/
theorem spanningForestCount_ultra_log_concave {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) * G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
      k * (G.spanningForestCount k) ^ 2 := by
  simp_rw [G.spanningForestCount_eq_indepCount_cycleMatroid]
  exact G.cycleMatroid.mason_ultra_log_concave hk

/-- **Log-concavity of spanning-forest counts** ([AdiprasitoHuhKatz2018], Theorem 9.9(3)):
for every finite simple graph `G` and `1 ≤ k`,
`G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
  (G.spanningForestCount k) ^ 2`. -/
theorem spanningForestCount_log_concave {V : Type*} [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.spanningForestCount (k + 1) * G.spanningForestCount (k - 1) ≤
      (G.spanningForestCount k) ^ 2 := by
  simp_rw [G.spanningForestCount_eq_indepCount_cycleMatroid]
  exact G.cycleMatroid.indepCount_log_concave hk

end SimpleGraph
