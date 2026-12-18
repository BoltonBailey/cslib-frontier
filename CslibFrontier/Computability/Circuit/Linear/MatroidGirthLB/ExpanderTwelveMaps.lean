/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.SpielmanConstants
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# 12-Map Bipartite Expander Matrix over `ZMod 2`

Constructs via the probabilistic method over 12 independent random 2-to-1 maps
`Fin (2 * h) → Fin h` a sparse binary adjacency matrix `A : Matrix (Fin h) (Fin (2 * h)) (ZMod 2)`
satisfying:

* Every row of `A` has Hamming weight at most `24` and every column has Hamming weight at most `12`.
* `matrixNNZ A ≤ 12 * (2 * h)`, and `wt(A x) ≤ 12 * wt(x)` for all `x`.
* Unique-neighbor expansion: for every nonzero `x` with `wt(x) ≤ spielmanAlpha * (2 * h)`,
  `6 * wt(x) < wt(A x)`.

This expander building block drives the recursive linear-size log-depth Spielman code construction.

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.exists_expander_matrix`: existence of a sparse
  unique-neighbor expanding matrix `A ∈ (ZMod 2)^{h × (2h)}` for every `h ≥ 1`.

## References

* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996]
* [A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, E. Viola, *Tight Bounds on Computing
  Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*]
  [GalHansenKouckyPudlakViola2013]
* [S. Jukna, *Boolean Function Complexity*][Jukna2012]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Geometric-Series and Random 2-to-1 Map Helpers -/

private lemma geom_sum_quarter_lt_one (M : ℕ) :
    ∑ s ∈ Finset.Icc 1 M, ((1 / 4 : ℝ) ^ s) < 1 := by
  have hle : ∀ n : ℕ,
      ∑ s ∈ Finset.Icc 1 n, ((1 / 4 : ℝ) ^ s) ≤ (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), pow_succ]
      linarith
  have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ M := by positivity
  linarith [hle M]

private lemma card_perm_image_subset_div {α : Type*} [Fintype α] [DecidableEq α]
    (S P : Finset α) :
    ((Finset.univ.filter (fun τ : Equiv.Perm α => S.image τ ⊆ P)).card : ℝ) /
        (Fintype.card (Equiv.Perm α) : ℝ) =
      (Nat.choose P.card S.card : ℝ) / (Nat.choose (Fintype.card α) S.card : ℝ) := by
  classical
  have havg := sum_perm_image_eq_avg S (fun A => if A ⊆ P then (1 : ℝ) else 0)
  have hfilt : (Finset.powersetCard S.card (Finset.univ : Finset α)).filter (fun A => A ⊆ P) =
      Finset.powersetCard S.card P := by
    ext A
    simp [Finset.mem_powersetCard, and_comm]
  simpa [Finset.sum_boole, hfilt] using havg

private def twoToOne {h : ℕ} (τ : Equiv.Perm (Fin (2 * h))) (v : Fin (2 * h)) : Fin h :=
  ⟨(τ v).val / 2, by have := (τ v).isLt; omega⟩

private def twoToOnePreimage {h : ℕ} (T : Finset (Fin h)) : Finset (Fin (2 * h)) :=
  Finset.univ.filter (fun u : Fin (2 * h) => ⟨u.val / 2, by have := u.isLt; omega⟩ ∈ T)

private lemma card_twoToOnePreimage {h : ℕ} (T : Finset (Fin h)) :
    (twoToOnePreimage T).card = 2 * T.card := by
  let e : Fin h × Fin 2 ≃ Fin (2 * h) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun u => (⟨u.val / 2, by omega⟩, ⟨u.val % 2, by omega⟩)
      left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.ext (by
        dsimp
        omega)) (Fin.ext (by
        dsimp
        omega))
      right_inv := fun u => Fin.ext (by
        dsimp
        omega) }
  have hbij : (T ×ˢ (Finset.univ : Finset (Fin 2))).card = (twoToOnePreimage T).card := by
    refine Finset.card_equiv e fun ⟨a, b⟩ => ?_
    simp only [Finset.mem_product, Finset.mem_univ, and_true, twoToOnePreimage, Finset.mem_filter,
      e, Equiv.coe_fn_mk]
    have hdiv : (⟨(2 * a.val + b.val) / 2, by omega⟩ : Fin h) = a := Fin.ext (by
      dsimp
      omega)
    simp [hdiv]
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

private lemma image_twoToOne_subset_iff {h : ℕ} (τ : Equiv.Perm (Fin (2 * h)))
    (S : Finset (Fin (2 * h))) (T : Finset (Fin h)) :
    S.image (twoToOne τ) ⊆ T ↔ S.image τ ⊆ twoToOnePreimage T := by
  constructor
  · intro hsub u hu
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    simp only [twoToOnePreimage, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hsub (Finset.mem_image_of_mem (twoToOne τ) hv)
  · intro hsub r hr
    rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
    simpa [twoToOnePreimage, twoToOne] using hsub (Finset.mem_image_of_mem τ hv)

private lemma exists_good_12_maps (h : ℕ) (hh : 1 ≤ h) :
    ∃ σ : Fin 12 → Equiv.Perm (Fin (2 * h)),
      ∀ S : Finset (Fin (2 * h)),
        1 ≤ S.card → (S.card : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) →
        9 * S.card < (Finset.univ.biUnion (fun j : Fin 12 => S.image (twoToOne (σ j)))).card := by
  classical
  let m := 2 * h
  let Ω := Fin 12 → Equiv.Perm (Fin m)
  let M := Nat.floor (spielmanAlpha * (m : ℝ))
  let bad : Finset Ω := Finset.univ.filter fun σ =>
    ∃ S : Finset (Fin m), 1 ≤ S.card ∧ (S.card : ℝ) ≤ spielmanAlpha * (m : ℝ) ∧
      (Finset.univ.biUnion (fun j : Fin 12 => S.image (twoToOne (σ j)))).card ≤ 9 * S.card
  let badST : Finset (Fin m) → Finset (Fin h) → Finset Ω := fun S T =>
    Finset.univ.filter (fun σ : Ω => ∀ j : Fin 12, S.image (twoToOne (σ j)) ⊆ T)
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hα_lt := spielmanAlpha_lt
  have hbad_sub : bad ⊆ (Finset.Icc 1 M).biUnion fun s =>
      (Finset.powersetCard s (Finset.univ : Finset (Fin m))).biUnion fun S =>
        (Finset.powersetCard (9 * s) (Finset.univ : Finset (Fin h))).biUnion fun T =>
          badST S T := by
    intro σ hσ
    rcases (Finset.mem_filter.mp hσ).2 with ⟨S, hS1, hSα, hNle⟩
    have h9s_le : 9 * S.card ≤ h := by
      have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm2 : (m : ℝ) = 2 * (h : ℝ) := by
        dsimp [m]
        push_cast
        ring
      have hreal : (9 * S.card : ℝ) ≤ (h : ℝ) := by nlinarith
      exact_mod_cast hreal
    obtain ⟨T, hNST, hTcard⟩ :=
      Finset.exists_superset_card_eq hNle (by simpa using h9s_le)
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, badST, Finset.mem_filter]
    exact ⟨S.card, ⟨hS1, Nat.le_floor hSα⟩, S, rfl, T, hTcard, Finset.mem_univ _, fun j =>
      Finset.Subset.trans
        (Finset.subset_biUnion_of_mem (fun j : Fin 12 => S.image (twoToOne (σ j)))
          (Finset.mem_univ j))
        hNST⟩
  have hsα_of_mem : ∀ s ∈ Finset.Icc 1 M, (s : ℝ) ≤ spielmanAlpha * (m : ℝ) := fun s hs =>
    le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2)
      (Nat.floor_le (mul_nonneg (le_of_lt spielmanAlpha_pos) (Nat.cast_nonneg _)))
  have hbadST_frac : ∀ s ∈ Finset.Icc 1 M,
      ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
      ∀ T ∈ Finset.powersetCard (9 * s) (Finset.univ : Finset (Fin h)),
      ((badST S T).card : ℝ) / (Fintype.card Ω : ℝ) ≤
        (((18 * s : ℕ) : ℝ) / (m : ℝ)) ^ (12 * s) := by
    intro s hs S hS T hT
    have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
    have hT_card : T.card = 9 * s := (Finset.mem_powersetCard.mp hT).2
    have hsα := hsα_of_mem s hs
    have h18s_le : 18 * s ≤ m := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      exact_mod_cast (by nlinarith : (18 * s : ℝ) ≤ (m : ℝ))
    let single : Finset (Equiv.Perm (Fin m)) :=
      Finset.univ.filter (fun τ : Equiv.Perm (Fin m) => S.image τ ⊆ twoToOnePreimage T)
    have hpi : badST S T = Fintype.piFinset (fun _ : Fin 12 => single) := by
      ext σ
      rw [Fintype.mem_piFinset]
      simp only [badST, single, Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun j => image_twoToOne_subset_iff (σ j) S T
    have hcard_eq : (badST S T).card = single.card ^ 12 := by
      rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hΩ_eq : Fintype.card Ω = (Fintype.card (Equiv.Perm (Fin m))) ^ 12 := by simp [Ω]
    rw [hcard_eq, hΩ_eq, Nat.cast_pow, Nat.cast_pow, ← div_pow]
    have hsingle := card_perm_image_subset_div S (twoToOnePreimage T)
    have hpre : (twoToOnePreimage T).card = 18 * s := by
      rw [card_twoToOnePreimage, hT_card]
      omega
    rw [hpre, hS_card, Fintype.card_fin] at hsingle
    change ((single.card : ℝ) / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) ^ 12 ≤ _
    rw [hsingle]
    have hstep := Nat.choose_div_choose_le_pow h18s_le (by omega : 0 < m) s (by omega)
    calc ((Nat.choose (18 * s) s : ℝ) / (Nat.choose m s : ℝ)) ^ 12
        ≤ ((((18 * s : ℕ) : ℝ) / (m : ℝ)) ^ s) ^ 12 :=
          pow_le_pow_left₀ (by positivity) hstep 12
      _ = (((18 * s : ℕ) : ℝ) / (m : ℝ)) ^ (12 * s) := by rw [← pow_mul, mul_comm s 12]
  have hbad_lt : (bad.card : ℝ) / (Fintype.card Ω : ℝ) < 1 := by
    have hcard_ub : (bad.card : ℝ) ≤
        ∑ s ∈ Finset.Icc 1 M,
          ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
            ∑ T ∈ Finset.powersetCard (9 * s) (Finset.univ : Finset (Fin h)),
              ((badST S T).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans <|
        Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ =>
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    have hterm : ∀ s ∈ Finset.Icc 1 M,
        (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
          ∑ T ∈ Finset.powersetCard (9 * s) (Finset.univ : Finset (Fin h)),
            ((badST S T).card : ℝ)) / (Fintype.card Ω : ℝ) ≤ (1 / 4 : ℝ) ^ s := by
      intro s hs
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      have hsα := hsα_of_mem s hs
      have hbound1 :
          (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
            ∑ T ∈ Finset.powersetCard (9 * s) (Finset.univ : Finset (Fin h)),
              ((badST S T).card : ℝ)) / (Fintype.card Ω : ℝ) ≤
          (Nat.choose m s : ℝ) * (Nat.choose h (9 * s) : ℝ) *
            (((18 * s : ℕ) : ℝ) / (m : ℝ)) ^ (12 * s) := by
        rw [Finset.sum_div]
        simp_rw [Finset.sum_div]
        calc _ ≤ ∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
                  ∑ _T ∈ Finset.powersetCard (9 * s) (Finset.univ : Finset (Fin h)),
                    (((18 * s : ℕ) : ℝ) / (m : ℝ)) ^ (12 * s) :=
                Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT =>
                  hbadST_frac s hs S hS T hT
          _ = (Nat.choose m s : ℝ) * (Nat.choose h (9 * s) : ℝ) *
                (((18 * s : ℕ) : ℝ) / (m : ℝ)) ^ (12 * s) := by
                simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
                ring
      have hch1 := Nat.choose_le_exp_mul_div_pow m s
      have hch2 := Nat.choose_le_exp_mul_div_pow h (9 * s)
      have hm_eq : (m : ℝ) = 2 * (h : ℝ) := by
        dsimp [m]
        push_cast
        ring
      have halg : (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
            (Real.exp 1 * (h : ℝ) / ((9 * s : ℕ) : ℝ)) ^ (9 * s) *
            (((18 * s : ℕ) : ℝ) / (m : ℝ)) ^ (12 * s) =
          (spielmanK * ((s : ℝ) / (m : ℝ)) ^ 2) ^ s := by
        unfold spielmanK
        have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
        have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
        push_cast
        real_log [hm_eq]
      have hK_le : spielmanK * ((s : ℝ) / (m : ℝ)) ^ 2 ≤ 1 / 4 := by
        have hsq : ((s : ℝ) / (m : ℝ)) ^ 2 ≤ spielmanAlpha ^ 2 :=
          pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr hsα) 2
        have hKα : spielmanK * spielmanAlpha ^ 2 = 1 / 4 := by
          unfold spielmanAlpha
          have hKpos := spielmanK_pos
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hKpos)]
          field_simp [ne_of_gt hKpos]
          ring
        exact le_trans (mul_le_mul_of_nonneg_left hsq (le_of_lt spielmanK_pos)) (le_of_eq hKα)
      calc _ ≤ (Nat.choose m s : ℝ) * (Nat.choose h (9 * s) : ℝ) *
                (((18 * s : ℕ) : ℝ) / (m : ℝ)) ^ (12 * s) := hbound1
        _ ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
              (Real.exp 1 * (h : ℝ) / ((9 * s : ℕ) : ℝ)) ^ (9 * s) *
              (((18 * s : ℕ) : ℝ) / (m : ℝ)) ^ (12 * s) := by gcongr
        _ = (spielmanK * ((s : ℝ) / (m : ℝ)) ^ 2) ^ s := halg
        _ ≤ (1 / 4 : ℝ) ^ s :=
            pow_le_pow_left₀ (mul_nonneg (le_of_lt spielmanK_pos) (sq_nonneg _)) hK_le s
    calc (bad.card : ℝ) / (Fintype.card Ω : ℝ)
        ≤ (∑ s ∈ Finset.Icc 1 M,
            ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
              ∑ T ∈ Finset.powersetCard (9 * s) (Finset.univ : Finset (Fin h)),
                ((badST S T).card : ℝ)) / (Fintype.card Ω : ℝ) := by gcongr
      _ = ∑ s ∈ Finset.Icc 1 M,
            (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
              ∑ T ∈ Finset.powersetCard (9 * s) (Finset.univ : Finset (Fin h)),
                ((badST S T).card : ℝ)) / (Fintype.card Ω : ℝ) := by rw [Finset.sum_div]
      _ ≤ ∑ s ∈ Finset.Icc 1 M, (1 / 4 : ℝ) ^ s := Finset.sum_le_sum hterm
      _ < 1 := geom_sum_quarter_lt_one M
  have hcard_lt : bad.card < Fintype.card Ω := by
    exact_mod_cast (div_lt_one hΩ_pos).mp hbad_lt
  have hcompl_pos : 0 < badᶜ.card := by
    rw [Finset.card_compl]
    omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hcompl_pos
  refine ⟨σ, fun S hS1 hSα => ?_⟩
  by_contra hle
  push Not at hle
  exact Finset.mem_compl.mp hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, S, hS1, hSα, hle⟩)

/-! ## Existence of the Sparse Expander Matrix -/

/-- For every `h ≥ 1`, there exists a sparse binary matrix `A ∈ (ZMod 2)^{h × (2h)}` with row
weights `≤ 24`, column weights `≤ 12`, total nonzeros `≤ 12 * (2h)`, Lipschitz weight bound
`wt(A x) ≤ 12 * wt(x)`, and unique-neighbor expansion `6 * wt(x) < wt(A x)` for all nonzero
vectors `x` of weight at most `spielmanAlpha * (2h)`. -/
theorem exists_expander_matrix (h : ℕ) (hh : 1 ≤ h) :
    ∃ A : Matrix (Fin h) (Fin (2 * h)) (ZMod 2),
      (∀ r : Fin h, hammingWeight (A r) ≤ 24) ∧
      (∀ v : Fin (2 * h), hammingWeight (A.transpose v) ≤ 12) ∧
      matrixNNZ A ≤ 12 * (2 * h) ∧
      (∀ x : Fin (2 * h) → ZMod 2, hammingWeight (A.mulVec x) ≤ 12 * hammingWeight x) ∧
      (∀ x : Fin (2 * h) → ZMod 2,
        1 ≤ hammingWeight x → (hammingWeight x : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) →
        6 * hammingWeight x < hammingWeight (A.mulVec x)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_good_12_maps h hh
  let A : Matrix (Fin h) (Fin (2 * h)) (ZMod 2) :=
    Matrix.of fun r v => ∑ j : Fin 12, if twoToOne (σ j) v = r then (1 : ZMod 2) else 0
  have hhit : ∀ r v, A r v ≠ 0 → ∃ j : Fin 12, twoToOne (σ j) v = r := by
    intro r v hne
    by_contra hno
    push Not at hno
    apply hne
    change (∑ j : Fin 12, if twoToOne (σ j) v = r then (1 : ZMod 2) else 0) = 0
    exact Finset.sum_eq_zero fun j _ => by simp [hno j]
  have hrow_wt : ∀ r : Fin h, hammingWeight (A r) ≤ 24 := by
    intro r
    let cover : Finset (Fin (2 * h)) := Finset.univ.biUnion fun j : Fin 12 =>
      {(σ j)⁻¹ ⟨2 * r.val, by omega⟩, (σ j)⁻¹ ⟨2 * r.val + 1, by omega⟩}
    have hsub : Finset.univ.filter (fun v : Fin (2 * h) => A r v ≠ 0) ⊆ cover := by
      intro v hv
      obtain ⟨j, hj⟩ := hhit r v (Finset.mem_filter.mp hv).2
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      have hdiv : (σ j v).val / 2 = r.val := congrArg Fin.val hj
      simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.Perm.inv_def, Equiv.eq_symm_apply,
        Fin.ext_iff]
      omega
    calc hammingWeight (A r) ≤ cover.card := by
          unfold hammingWeight
          convert Finset.card_le_card hsub
      _ ≤ ∑ j : Fin 12,
            ({(σ j)⁻¹ ⟨2 * r.val, by omega⟩, (σ j)⁻¹ ⟨2 * r.val + 1, by omega⟩} :
              Finset (Fin (2 * h))).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin 12, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
      _ = 24 := by simp
  have hcol_wt : ∀ v : Fin (2 * h), hammingWeight (A.transpose v) ≤ 12 := by
    intro v
    let cover : Finset (Fin h) := Finset.univ.image (fun j : Fin 12 => twoToOne (σ j) v)
    have hsub : Finset.univ.filter (fun r : Fin h => A.transpose v r ≠ 0) ⊆ cover := by
      intro r hr
      obtain ⟨j, hj⟩ := hhit r v (Finset.mem_filter.mp hr).2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    calc hammingWeight (A.transpose v) ≤ cover.card := by
          unfold hammingWeight
          convert Finset.card_le_card hsub
      _ ≤ 12 := le_trans Finset.card_image_le (by simp)
  have hnnz : matrixNNZ A ≤ 12 * (2 * h) := by
    have hsum_nnz : matrixNNZ A = ∑ v : Fin (2 * h), hammingWeight (A.transpose v) := by
      unfold matrixNNZ hammingWeight
      simp only [Finset.card_filter, Fintype.sum_prod_type_right]
      rfl
    rw [hsum_nnz]
    calc ∑ v : Fin (2 * h), hammingWeight (A.transpose v)
        ≤ ∑ _v : Fin (2 * h), 12 := Finset.sum_le_sum fun v _ => hcol_wt v
      _ = 12 * (2 * h) := by simp [mul_comm]
  have hwt_ub : ∀ x : Fin (2 * h) → ZMod 2,
      hammingWeight (A.mulVec x) ≤ 12 * hammingWeight x := by
    intro x
    let S : Finset (Fin (2 * h)) := Finset.univ.filter (fun v => x v ≠ 0)
    have hsub : Finset.univ.filter (fun r : Fin h => A.mulVec x r ≠ 0) ⊆
        S.biUnion (fun v => Finset.univ.filter (fun r : Fin h => A.transpose v r ≠ 0)) := by
      intro r hr
      have hex : ∃ v : Fin (2 * h), A r v * x v ≠ 0 := by
        by_contra hno
        push Not at hno
        apply (Finset.mem_filter.mp hr).2
        change ∑ v : Fin (2 * h), A r v * x v = 0
        exact Finset.sum_eq_zero fun v _ => hno v
      rcases hex with ⟨v, hv⟩
      exact Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, right_ne_zero_of_mul hv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, left_ne_zero_of_mul hv⟩⟩
    have hcard : (Finset.univ.filter (fun r : Fin h => A.mulVec x r ≠ 0)).card ≤ 12 * S.card := by
      calc _ ≤ ∑ v ∈ S, (Finset.univ.filter (fun r : Fin h => A.transpose v r ≠ 0)).card :=
              le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ S, 12 := Finset.sum_le_sum fun v _ => by
              have hcol := hcol_wt v
              unfold hammingWeight at hcol
              convert hcol
        _ = 12 * S.card := by simp [mul_comm]
    unfold hammingWeight
    convert hcard
  have hexp : ∀ x : Fin (2 * h) → ZMod 2,
      1 ≤ hammingWeight x → (hammingWeight x : ℝ) ≤ spielmanAlpha * ((2 * h : ℕ) : ℝ) →
      6 * hammingWeight x < hammingWeight (A.mulVec x) := by
    intro x hx1 hxα
    let S : Finset (Fin (2 * h)) := Finset.univ.filter (fun v => x v ≠ 0)
    have hScard : S.card = hammingWeight x := by
      unfold hammingWeight
      convert rfl
    let NS : Finset (Fin h) := Finset.univ.biUnion (fun j : Fin 12 => S.image (twoToOne (σ j)))
    have hNS_gt : 9 * S.card < NS.card := hσ S (by omega) (by rwa [hScard])
    let E : Finset (Fin (2 * h) × Fin 12) := S ×ˢ (Finset.univ : Finset (Fin 12))
    let deg : Fin h → ℕ := fun r => (E.filter (fun p => twoToOne (σ p.2) p.1 = r)).card
    let U : Finset (Fin h) := NS.filter (fun r => deg r = 1)
    have hsum_deg : ∑ r ∈ NS, deg r = 12 * S.card := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter E NS (fun p => twoToOne (σ p.2) p.1)
      have hall : E.filter (fun p => twoToOne (σ p.2) p.1 ∈ NS) = E := by
        ext ⟨v, j⟩
        simp only [Finset.mem_filter, and_iff_left_iff_imp, E, Finset.mem_product,
          Finset.mem_univ, and_true]
        intro hv
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hv⟩
      rw [hall] at hfib
      rw [hfib]
      simp [E, mul_comm]
    have hge2 : ∀ r ∈ NS \ U, 2 ≤ deg r := by
      intro r hr
      have hrNS : r ∈ NS := (Finset.mem_sdiff.mp hr).1
      have hne1 : deg r ≠ 1 := fun h1 =>
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨hrNS, h1⟩)
      have hpos : 1 ≤ deg r := by
        rcases Finset.mem_biUnion.mp hrNS with ⟨j, _, hj⟩
        rcases Finset.mem_image.mp hj with ⟨v, hv, hrv⟩
        exact Finset.card_pos.mpr ⟨(v, j), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ j⟩, hrv⟩⟩
      omega
    have hU_sub : U ⊆ NS := Finset.filter_subset _ _
    have hsplit : ∑ r ∈ NS, deg r = ∑ r ∈ U, deg r + ∑ r ∈ NS \ U, deg r :=
      (Finset.sum_sdiff hU_sub).symm.trans (add_comm _ _)
    have hU_sum : ∑ r ∈ U, deg r = U.card := by
      simpa using Finset.sum_congr (s₁ := U) (g := fun _ => 1) rfl fun r hr =>
        (Finset.mem_filter.mp hr).2
    have hrest_sum : 2 * (NS.card - U.card) ≤ ∑ r ∈ NS \ U, deg r := by
      simpa [Finset.card_sdiff_of_subset hU_sub, mul_comm] using Finset.sum_le_sum hge2
    have hU_gt : 6 * S.card < U.card := by
      have hUle : U.card ≤ NS.card := Finset.card_le_card hU_sub
      omega
    have hU_supp : U ⊆ Finset.univ.filter (fun r : Fin h => A.mulVec x r ≠ 0) := by
      intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      have hval : A.mulVec x r = ((deg r : ℕ) : ZMod 2) := by
        calc A.mulVec x r
            = ∑ v : Fin (2 * h), A r v * x v := rfl
          _ = ∑ v ∈ S, A r v := ForMathlib.dotProduct_zmodTwo_eq_sum_filter (A r) x
          _ = ∑ v ∈ S, ∑ j : Fin 12, if twoToOne (σ j) v = r then (1 : ZMod 2) else 0 := rfl
          _ = ∑ p ∈ E, if twoToOne (σ p.2) p.1 = r then (1 : ZMod 2) else 0 := by
              rw [Finset.sum_product]
          _ = ((deg r : ℕ) : ZMod 2) := by simp [deg, Finset.sum_boole]
      rw [hval, (Finset.mem_filter.mp hr).2]
      decide
    have hcard_le : U.card ≤ hammingWeight (A.mulVec x) := by
      unfold hammingWeight
      convert Finset.card_le_card hU_supp
    omega
  exact ⟨A, hrow_wt, hcol_wt, hnnz, hwt_ub, hexp⟩

end Cslib.Circuits.Linear.MatroidGirthLB

end
