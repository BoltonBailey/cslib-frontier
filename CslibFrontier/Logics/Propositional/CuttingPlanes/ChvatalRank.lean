/-
Copyright (c) 2026 Colin Wilkinson, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Wilkinson, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CuttingPlanes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Chvátal–Gomory Rank `n` on the Half-Cube Corner System

Formalizes Chvátal–Gomory closure rounds (`InCGRound`) directly over canonical integer linear
inequalities (`Cslib.Logic.PL.Ineq`) and proves exact Chvátal–Gomory rank `n` for the half-cube
corner system: [Chvátal, Cook, and Hartmann][ChvatalCookHartmann1989] (Section 7, Lemma 7.2,
pp. 482–483; building on [Chvátal][Chvatal1973]) prove the `≥ n` lower bound
(`(1/2, ..., 1/2) ∈ S^{(n - 1)}` for `n ≥ 1`), and this module pairs it with the `≤ n` upper
derivation to obtain exact rank `n` (with `n = 0` hitting `0 ≥ 1` at round `0`):

1. **Chvátal–Gomory round hierarchy (`InCGRound Γ r I`):** round `0` contains `Γ`, the `0-1` box
   axioms `Ineq.nonneg v` (`xᵥ ≥ 0`) and `Ineq.leOne v` (`-xᵥ ≥ -1`), and `0`; every round is
   closed under nonnegative integer scaling (`c • I`), addition (`I + J`), and bound weakening
   (`b ≤ I.bound`); and rounded division `I.div c` (`c > 0`, `∀ v, (c : ℤ) ∣ I.coeff v`) advances
   from round `r` to round `r + 1`. Every `s`-line canonical `CuttingPlanes.IsProof Γ ls` embeds
   into round `s` (`IsProof.inCGRound`).
2. **Scaled half-cube corner system (`halfCubeCornerSys n`):** the `2 ^ n` inequalities
   `cornerIneq a` (`∑ᵢ (if aᵢ then -2 else 2) xᵢ ≥ 1 - 2 |{i | aᵢ}|`) cutting off every Boolean
   corner `a : Fin n → Bool` while preserving every half-integral point with at least one `1/2`
   coordinate.
3. **Exact Chvátal–Gomory rank `n` (`cch_cg_rank_exact_n`):** for every `n : ℕ`,
   `halfCubeCornerSys n` has no `0-1` solution, derives `Ineq.contra` in round `n`, and cannot
   derive `Ineq.contra` in any round `r < n`.

## Main definitions

* `Cslib.Logic.PL.CuttingPlanes.InCGRound`: Chvátal–Gomory round hierarchy over `Set (Ineq V)`.
* `Cslib.Logic.PL.CuttingPlanes.cornerIneq`,
  `Cslib.Logic.PL.CuttingPlanes.halfCubeCornerSys`: the `2 ^ n` scaled half-cube corner
  inequalities over `Fin n`.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.InCGRound.holds`,
  `Cslib.Logic.PL.CuttingPlanes.IsProof.inCGRound`: `0-1` soundness of `InCGRound` and embedding of
  canonical `CuttingPlanes.IsProof`.
* `Cslib.Logic.PL.CuttingPlanes.card_halfCubeCornerSys`: `(halfCubeCornerSys n).card = 2 ^ n`.
* `Cslib.Logic.PL.CuttingPlanes.cch_cg_rank_exact_n`: exact Chvátal–Gomory rank `n` of
  `halfCubeCornerSys n` (combining the `≥ n` lower bound of
  [Chvátal, Cook, and Hartmann][ChvatalCookHartmann1989], Section 7, Lemma 7.2, pp. 482–483, with
  the `≤ n` upper derivation).
* `Cslib.Logic.PL.CuttingPlanes.exists_ineq_semantic_not_inCGRound_zero`: exponential-coefficient
  single-inequality separation between `{0, 1}` semantic consequence (round `1`) and round `0`.

## References

* [V. Chvátal, *Edmonds polytopes and a hierarchy of combinatorial problems*][Chvatal1973]
* [V. Chvátal, W. Cook, and M. Hartmann, *On cutting-plane proofs in combinatorial
  optimization*][ChvatalCookHartmann1989]
-/

namespace Cslib.Logic.PL.CuttingPlanes

open Finset

/-! ### Chvátal–Gomory Round Hierarchy (`InCGRound`) on Canonical `Ineq` -/

/-- Inductive membership `InCGRound Γ r I` in the `r`-th Chvátal–Gomory closure of
`Γ : Set (Ineq V)`:
- Round `0` contains hypotheses `I ∈ Γ`, Boolean box axioms `Ineq.nonneg v` and `Ineq.leOne v`, and
  `0`.
- Every round `r` is closed under bound weakening (`b ≤ I.bound`), nonnegative scaling (`c • I`),
  and addition (`I + J`).
- Round `r → r + 1` adds cumulative lifting (`lift`) and Chvátal–Gomory rounded division `I.div c`
  (`0 < c`, `∀ v, (c : ℤ) ∣ I.coeff v`). -/
public inductive InCGRound {V : Type*} (Γ : Set (Ineq V)) : ℕ → Ineq V → Prop where
  | hyp {I : Ineq V} (hI : I ∈ Γ) : InCGRound Γ 0 I
  | nonneg (v : V) : InCGRound Γ 0 (Ineq.nonneg v)
  | leOne (v : V) : InCGRound Γ 0 (Ineq.leOne v)
  | zero : InCGRound Γ 0 0
  | lift {r : ℕ} {I : Ineq V} (h : InCGRound Γ r I) : InCGRound Γ (r + 1) I
  | weaken {r : ℕ} {I : Ineq V} (b : ℤ) (hb : b ≤ I.bound) (h : InCGRound Γ r I) :
      InCGRound Γ r ⟨I.coeff, b⟩
  | smul {r : ℕ} {I : Ineq V} (c : ℕ) (h : InCGRound Γ r I) : InCGRound Γ r (c • I)
  | add {r : ℕ} {I J : Ineq V} (hI : InCGRound Γ r I) (hJ : InCGRound Γ r J) :
      InCGRound Γ r (I + J)
  | div {r : ℕ} {I : Ineq V} (c : ℕ) (hc : 0 < c) (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v)
      (h : InCGRound Γ r I) : InCGRound Γ (r + 1) (I.div c)

/-- Monotonicity of `InCGRound` in the round index `r₁ ≤ r₂`. -/
public theorem InCGRound.mono_round {V : Type*} {Γ : Set (Ineq V)} {r₁ r₂ : ℕ} {I : Ineq V}
    (hle : r₁ ≤ r₂) (h : InCGRound Γ r₁ I) : InCGRound Γ r₂ I := by
  induction hle with
  | refl => exact h
  | step _ ih => exact .lift ih

/-- `0-1` soundness of `InCGRound`: every inequality derived in any round holds on all Boolean
solutions of `Γ`. -/
public theorem InCGRound.holds {V : Type*} {Γ : Set (Ineq V)} {r : ℕ} {I : Ineq V}
    (h : InCGRound Γ r I) {σ : V → Bool} (hσ : ∀ E ∈ Γ, E.Holds σ) : I.Holds σ := by
  induction h with
  | hyp hI => exact hσ _ hI
  | nonneg v => exact Ineq.holds_nonneg σ v
  | leOne v => exact Ineq.holds_leOne σ v
  | zero => simp [Ineq.Holds]
  | lift _ ih => exact ih
  | @weaken _ I₀ b hb _ ih =>
    have hlhs : (⟨I₀.coeff, b⟩ : Ineq V).lhs σ = I₀.lhs σ := by
      rw [Ineq.lhs_eq_finsuppSum, Ineq.lhs_eq_finsuppSum]
    unfold Ineq.Holds at ih ⊢
    rw [hlhs]
    exact hb.trans ih
  | smul c _ ih => exact ih.nsmul c
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | div _ _ hdvd _ ih => exact ih.div hdvd

/-- Every line of a canonical `CuttingPlanes.IsProof Γ ls` lies in Chvátal–Gomory round
`ls.length`. -/
public theorem IsProof.inCGRound {V : Type*} {Γ : Set (Ineq V)} {ls : List (Ineq V)}
    (h : IsProof Γ ls) : ∀ I ∈ ls, InCGRound Γ ls.length I := by
  induction h with
  | nil =>
    intro _ hm
    cases hm
  | hyp _ hI ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hm
    · exact (InCGRound.hyp hI).mono_round (Nat.zero_le _)
    · exact (ih J hm).lift
  | nonneg _ v ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hm
    · exact (InCGRound.nonneg v).mono_round (Nat.zero_le _)
    · exact (ih J hm).lift
  | leOne _ v ih =>
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hm
    · exact (InCGRound.leOne v).mono_round (Nat.zero_le _)
    · exact (ih J hm).lift
  | add _ hI hJ ih =>
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hm
    · exact ((ih _ hI).add (ih _ hJ)).lift
    · exact (ih K hm).lift
  | smul _ c _ hI ih =>
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hm
    · exact ((ih _ hI).smul c).lift
    · exact (ih K hm).lift
  | div _ c hc hdvd hI ih =>
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hm
    · exact (ih _ hI).div c hc hdvd
    · exact (ih K hm).lift

/-! ### Scaled Half-Cube Corner System (`halfCubeCornerSys`) -/

/-- Scaled corner inequality `∑ᵢ (if aᵢ then -2 else 2) xᵢ ≥ 1 - 2 |{i | aᵢ}|` cutting off the
unique Boolean point `a : Fin n → Bool` while preserving every half-integral point with at least one
`1/2` coordinate. -/
public noncomputable def cornerIneq {n : ℕ} (a : Fin n → Bool) : Ineq (Fin n) where
  coeff := Finsupp.equivFunOnFinite.symm fun i => if a i then -2 else 2
  bound := 1 - 2 * ∑ i : Fin n, (a i).toInt

/-- Coefficient of `cornerIneq a` at coordinate `i`. -/
@[simp] public theorem coeff_cornerIneq {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    (cornerIneq a).coeff i = if a i then -2 else 2 := by
  simp [cornerIneq]

/-- Right-hand bound of `cornerIneq a`. -/
@[simp] public theorem bound_cornerIneq {n : ℕ} (a : Fin n → Bool) :
    (cornerIneq a).bound = 1 - 2 * ∑ i : Fin n, (a i).toInt := by
  simp [cornerIneq]

private theorem cornerIneq_injective (n : ℕ) :
    Function.Injective (cornerIneq (n := n)) := by
  intro a b hab
  funext i
  have hi : (cornerIneq a).coeff i = (cornerIneq b).coeff i := congrArg (fun I => I.coeff i) hab
  simp only [coeff_cornerIneq] at hi
  cases ha : a i <;> cases hb : b i <;> rw [ha, hb] at hi <;> simp at hi ⊢

open Classical in
/-- The Chvátal–Cook–Hartmann half-cube corner system on `n` variables (`2 ^ n` inequalities). -/
public noncomputable def halfCubeCornerSys (n : ℕ) : Finset (Ineq (Fin n)) :=
  univ.image cornerIneq

/-- `halfCubeCornerSys n` consists of exactly `2 ^ n` distinct inequalities. -/
public theorem card_halfCubeCornerSys (n : ℕ) : (halfCubeCornerSys n).card = 2 ^ n := by
  classical
  rw [halfCubeCornerSys, card_image_of_injective _ (cornerIneq_injective n), card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- Membership characterization for `halfCubeCornerSys n`. -/
public theorem mem_halfCubeCornerSys_iff {n : ℕ} {I : Ineq (Fin n)} :
    I ∈ halfCubeCornerSys n ↔ ∃ a : Fin n → Bool, cornerIneq a = I := by
  classical
  simp [halfCubeCornerSys]

private theorem not_holds_cornerIneq_self {n : ℕ} (a : Fin n → Bool) :
    ¬ (cornerIneq a).Holds a := by
  rw [Ineq.Holds, Ineq.lhs_eq_sum, bound_cornerIneq]
  have hsum : ∑ i : Fin n, (cornerIneq a).coeff i * (a i).toInt =
      -2 * ∑ i : Fin n, (a i).toInt := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_cornerIneq]
    cases a i <;> simp
  rw [hsum]
  omega

private theorem halfCubeCornerSys_unsat (n : ℕ) :
    ¬ ∃ σ : Fin n → Bool, ∀ I ∈ halfCubeCornerSys n, I.Holds σ := by
  rintro ⟨σ, hσ⟩
  exact not_holds_cornerIneq_self σ (hσ (cornerIneq σ) (mem_halfCubeCornerSys_iff.2 ⟨σ, rfl⟩))

/-! ### Upper Bound: `InCGRound (halfCubeCornerSys n) n Ineq.contra` -/

/-- Unscaled prefix corner inequality (`±1` weights on `i < k`, `0` on `i ≥ k`). -/
private noncomputable def unitCornerIneq (n k : ℕ) (a : Fin n → Bool) : Ineq (Fin n) where
  coeff := Finsupp.equivFunOnFinite.symm fun i =>
    if i.val < k then (if a i then -1 else 1) else 0
  bound := 1 - ∑ i : Fin n, if i.val < k then (a i).toInt else 0

@[simp] private theorem coeff_unitCornerIneq (n k : ℕ) (a : Fin n → Bool) (i : Fin n) :
    (unitCornerIneq n k a).coeff i = if i.val < k then (if a i then -1 else 1) else 0 := by
  simp [unitCornerIneq]

@[simp] private theorem bound_unitCornerIneq (n k : ℕ) (a : Fin n → Bool) :
    (unitCornerIneq n k a).bound = 1 - ∑ i : Fin n, if i.val < k then (a i).toInt else 0 :=
  rfl

private theorem prefixSum_succ_update {n k : ℕ} (hk : k < n) (a : Fin n → Bool) (b : Bool) :
    (∑ i : Fin n, if i.val < k + 1 then (Function.update a ⟨k, hk⟩ b i).toInt else 0) =
      (∑ i : Fin n, if i.val < k then (a i).toInt else 0) + b.toInt := by
  have hcongr : ∀ i : Fin n,
      (if i.val < k + 1 then (Function.update a ⟨k, hk⟩ b i).toInt else 0) =
        (if i.val < k then (a i).toInt else 0) + if i = ⟨k, hk⟩ then b.toInt else 0 := by
    intro i
    by_cases hlt : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := ne_of_apply_ne Fin.val (by dsimp only; omega)
      simp only [Nat.lt_succ_of_lt hlt, hlt, hne, ↓reduceIte, Function.update_of_ne hne, add_zero]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq
        simp
      · have hne_val : i.val ≠ k := fun hv => heq (Fin.ext hv)
        have hgt : ¬ i.val < k + 1 := by omega
        simp only [hgt, hlt, heq, ↓reduceIte, add_zero]
  simp only [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

private theorem unitCornerIneq_in_round_one (n : ℕ) (a : Fin n → Bool) :
    InCGRound (halfCubeCornerSys n : Set (Ineq (Fin n))) 1 (unitCornerIneq n n a) := by
  have hax : InCGRound (halfCubeCornerSys n : Set (Ineq (Fin n))) 0 (cornerIneq a) :=
    .hyp (mem_coe.2 (mem_halfCubeCornerSys_iff.2 ⟨a, rfl⟩))
  have hdvd : ∀ i : Fin n, (2 : ℤ) ∣ (cornerIneq a).coeff i := by
    intro i
    rw [coeff_cornerIneq]
    cases a i <;> decide
  have hdiv_eq : (cornerIneq a).div 2 = unitCornerIneq n n a := by
    refine Ineq.div_eq_of ?_ ?_ ?_
    · ext i
      simp only [coeff_cornerIneq, smul_apply, coeff_unitCornerIneq, i.isLt, ↓reduceIte,
        smul_eq_mul]
      cases a i <;> decide
    · simp only [bound_unitCornerIneq, bound_cornerIneq, Fin.is_lt, ↓reduceIte]
      omega
    · simp only [bound_unitCornerIneq, bound_cornerIneq, Fin.is_lt, ↓reduceIte]
      omega
  exact hdiv_eq ▸ hax.div 2 (by decide) hdvd

private theorem unitCornerIneq_elim_round {n k r : ℕ} {Γ : Set (Ineq (Fin n))} (hk : k < n)
    (hPrev : ∀ a : Fin n → Bool, InCGRound Γ r (unitCornerIneq n (k + 1) a))
    (a : Fin n → Bool) :
    InCGRound Γ (r + 1) (unitCornerIneq n k a) := by
  let a₀ := Function.update a ⟨k, hk⟩ false
  let a₁ := Function.update a ⟨k, hk⟩ true
  have hsum : InCGRound Γ r (unitCornerIneq n (k + 1) a₀ + unitCornerIneq n (k + 1) a₁) :=
    (hPrev a₀).add (hPrev a₁)
  have hcoeff_sum : (unitCornerIneq n (k + 1) a₀ + unitCornerIneq n (k + 1) a₁).coeff =
      (2 : ℤ) • (unitCornerIneq n k a).coeff := by
    ext i
    simp only [Ineq.coeff_add, add_apply, smul_apply, smul_eq_mul,
      coeff_unitCornerIneq, a₀, a₁]
    by_cases hlt : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := ne_of_apply_ne Fin.val (by dsimp only; omega)
      simp only [Nat.lt_succ_of_lt hlt, hlt, ↓reduceIte, Function.update_of_ne hne]
      cases a i <;> decide
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq
        simp
      · have hne_val : i.val ≠ k := fun hv => heq (Fin.ext hv)
        have hgt : ¬ i.val < k + 1 := by omega
        simp [hgt, hlt]
  have hdvd : ∀ i : Fin n,
      (2 : ℤ) ∣ (unitCornerIneq n (k + 1) a₀ + unitCornerIneq n (k + 1) a₁).coeff i := by
    intro i
    rw [hcoeff_sum, smul_apply, smul_eq_mul]
    exact dvd_mul_right 2 _
  have hbound_sum : (unitCornerIneq n (k + 1) a₀ + unitCornerIneq n (k + 1) a₁).bound =
      1 - 2 * ∑ i : Fin n, if i.val < k then (a i).toInt else 0 := by
    simp only [Ineq.bound_add, bound_unitCornerIneq, a₀, a₁,
      prefixSum_succ_update hk a false, prefixSum_succ_update hk a true,
      Bool.toInt_false, Bool.toInt_true]
    omega
  have hdiv_eq :
      (unitCornerIneq n (k + 1) a₀ + unitCornerIneq n (k + 1) a₁).div 2 = unitCornerIneq n k a := by
    refine Ineq.div_eq_of hcoeff_sum ?_ ?_
    · rw [hbound_sum, bound_unitCornerIneq]
      omega
    · rw [hbound_sum, bound_unitCornerIneq]
      omega
  exact hdiv_eq ▸ hsum.div 2 (by decide) hdvd

private theorem halfCubeCornerSys_cg_rank_le_n (n : ℕ) :
    InCGRound (halfCubeCornerSys n : Set (Ineq (Fin n))) n Ineq.contra := by
  cases n with
  | zero =>
    have hax : InCGRound (halfCubeCornerSys 0 : Set (Ineq (Fin 0))) 0 (cornerIneq Fin.elim0) :=
      .hyp (mem_coe.2 (mem_halfCubeCornerSys_iff.2 ⟨Fin.elim0, rfl⟩))
    have heq : cornerIneq (n := 0) Fin.elim0 = Ineq.contra := by
      ext i
      · exact i.elim0
      · simp [cornerIneq]
    exact heq ▸ hax
  | succ m =>
    have hrec : ∀ d ≤ m, ∀ a : Fin (m + 1) → Bool,
        InCGRound (halfCubeCornerSys (m + 1) : Set (Ineq (Fin (m + 1)))) (1 + d)
          (unitCornerIneq (m + 1) (m + 1 - d) a) := by
      intro d
      induction d with
      | zero => exact fun _ a => unitCornerIneq_in_round_one (m + 1) a
      | succ d' ih =>
        intro hd a
        have hk : m - d' < m + 1 := by omega
        have heq1 : m + 1 - d' = m - d' + 1 := by omega
        have heq2 : m + 1 - (d' + 1) = m - d' := by omega
        rw [heq2]
        exact unitCornerIneq_elim_round hk (fun b => heq1 ▸ ih (by omega) b) a
    have h1 : ∀ a : Fin (m + 1) → Bool,
        InCGRound (halfCubeCornerSys (m + 1) : Set (Ineq (Fin (m + 1)))) (m + 1)
          (unitCornerIneq (m + 1) 1 a) := fun a => by
      have hr := hrec m le_rfl a
      rwa [Nat.add_comm 1 m, show m + 1 - m = 1 by omega] at hr
    have hadd := (h1 fun _ => false).add (h1 fun _ => true)
    have heq : unitCornerIneq (m + 1) 1 (fun _ => false) +
        unitCornerIneq (m + 1) 1 (fun _ => true) = Ineq.contra := by
      ext i
      · simp only [Ineq.coeff_add, add_apply, coeff_unitCornerIneq, Ineq.coeff_contra,
          FunLike.coe_zero, Pi.zero_apply]
        by_cases hi : i.val < 1 <;> simp [hi]
      · simp only [Ineq.bound_add, bound_unitCornerIneq, Bool.toInt_false, Bool.toInt_true,
          ite_self, Finset.sum_const_zero, sub_zero, Ineq.bound_contra]
        have hsum1 : (∑ j : Fin (m + 1), if j.val < 1 then (1 : ℤ) else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ m⟩]
          · simp
          · intro j _ hj
            have : ¬ j.val < 1 := fun hj1 => hj (Fin.ext (by dsimp only; omega))
            simp [this]
          · exact fun hm' => absurd (mem_univ _) hm'
        rw [hsum1]
        omega
    exact heq ▸ hadd

/-! ### Lower Bound: Half-Integral Survival Across Rounds `r < n` -/

private def evalTwo {n : ℕ} (I : Ineq (Fin n)) (h : Fin n → Fin 3) : ℤ :=
  ∑ i : Fin n, I.coeff i * ((h i : ℕ) : ℤ)

private def satHalf {n : ℕ} (I : Ineq (Fin n)) (h : Fin n → Fin 3) : Prop :=
  2 * I.bound ≤ evalTwo I h

private def halfCount {n : ℕ} (h : Fin n → Fin 3) : ℕ :=
  (univ.filter fun i : Fin n => (h i : ℕ) = 1).card

private theorem satHalf_cornerIneq_of_half_at {n : ℕ} (a : Fin n → Bool) {h : Fin n → Fin 3}
    {i₀ : Fin n} (hi₀ : (h i₀ : ℕ) = 1) :
    satHalf (cornerIneq a) h := by
  unfold satHalf evalTwo
  have hterm_nonneg : ∀ i : Fin n,
      0 ≤ (cornerIneq a).coeff i * ((h i : ℕ) : ℤ) + 4 * (a i).toInt := by
    intro i
    rw [coeff_cornerIneq]
    have hlt := (h i).isLt
    cases a i <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toInt_false, Bool.toInt_true] <;>
      omega
  have hterm_i₀ :
      (cornerIneq a).coeff i₀ * ((h i₀ : ℕ) : ℤ) + 4 * (a i₀).toInt = 2 := by
    rw [coeff_cornerIneq, hi₀]
    cases a i₀ <;> decide
  have hsum_ge :
      2 ≤ ∑ i : Fin n, ((cornerIneq a).coeff i * ((h i : ℕ) : ℤ) + 4 * (a i).toInt) := by
    rw [← add_sum_erase univ _ (mem_univ i₀), hterm_i₀]
    have hrest : 0 ≤ ∑ i ∈ univ.erase i₀,
        ((cornerIneq a).coeff i * ((h i : ℕ) : ℤ) + 4 * (a i).toInt) :=
      Finset.sum_nonneg fun i _ => hterm_nonneg i
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_ge
  rw [bound_cornerIneq]
  omega

private theorem evalTwo_update {n : ℕ} (I : Ineq (Fin n)) (h : Fin n → Fin 3)
    (i₀ : Fin n) (v : Fin 3) :
    evalTwo I (Function.update h i₀ v) =
      evalTwo I h + I.coeff i₀ * ((v : ℕ) - (h i₀ : ℕ) : ℤ) := by
  rw [evalTwo, evalTwo,
    Finset.sum_apply_update_eq_add_sub_of_mem (mem_univ i₀)
      (fun i (x : Fin 3) => I.coeff i * ((x : ℕ) : ℤ))]
  ring

private theorem halfCount_update_from_one {n : ℕ} (h : Fin n → Fin 3) (i₀ : Fin n) (v : Fin 3)
    (hi₀ : (h i₀ : ℕ) = 1) (hv : (v : ℕ) ≠ 1) :
    halfCount (Function.update h i₀ v) + 1 = halfCount h :=
  Finset.card_filter_apply_update_of_neg_of_pos (mem_univ i₀) (fun _ (x : Fin 3) => (x : ℕ) = 1)
    h v hv hi₀

private theorem satHalf_nonneg {n : ℕ} (v : Fin n) (h : Fin n → Fin 3) :
    satHalf (Ineq.nonneg v) h := by
  unfold satHalf evalTwo
  rw [Finset.sum_eq_single v]
  · simp
  · intro i _ hiv
    simp [Ineq.coeff_nonneg, hiv]
  · exact fun hm => absurd (mem_univ v) hm

private theorem satHalf_leOne {n : ℕ} (v : Fin n) (h : Fin n → Fin 3) :
    satHalf (Ineq.leOne v) h := by
  unfold satHalf evalTwo
  rw [Finset.sum_eq_single v]
  · simp only [Ineq.bound_leOne, Ineq.coeff_leOne, Finsupp.single_eq_same]
    have := (h v).isLt
    omega
  · intro i _ hiv
    simp [Ineq.coeff_leOne, hiv]
  · exact fun hm => absurd (mem_univ v) hm

private theorem satHalf_weaken {n : ℕ} {I : Ineq (Fin n)} {b : ℤ} (hb : b ≤ I.bound)
    {h : Fin n → Fin 3} (h1 : satHalf I h) :
    satHalf ⟨I.coeff, b⟩ h := by
  unfold satHalf evalTwo at h1 ⊢
  dsimp only
  omega

private theorem satHalf_nsmul {n : ℕ} (c : ℕ) {I : Ineq (Fin n)} {h : Fin n → Fin 3}
    (h1 : satHalf I h) :
    satHalf (c • I) h := by
  unfold satHalf evalTwo at h1 ⊢
  have hsum : (∑ i : Fin n, (c • I).coeff i * ((h i : ℕ) : ℤ)) =
      (c : ℤ) * ∑ i : Fin n, I.coeff i * ((h i : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Ineq.coeff_nsmul, smul_apply, nsmul_eq_mul, mul_assoc]
  rw [hsum, Ineq.bound_nsmul, nsmul_eq_mul]
  nlinarith

private theorem satHalf_add {n : ℕ} {I J : Ineq (Fin n)} {h : Fin n → Fin 3}
    (h1 : satHalf I h) (h2 : satHalf J h) :
    satHalf (I + J) h := by
  unfold satHalf evalTwo at h1 h2 ⊢
  simp only [Ineq.bound_add, Ineq.coeff_add, add_apply, add_mul, Finset.sum_add_distrib]
  omega

/-- Single-step half-integral survival across Chvátal–Gomory rounded division `I₀.div c`. -/
private theorem satHalf_div_of_flip {n : ℕ} {I₀ : Ineq (Fin n)} {c : ℕ} (hc : 0 < c)
    (hdvd : ∀ i : Fin n, (c : ℤ) ∣ I₀.coeff i) {h : Fin n → Fin 3}
    (hSame : satHalf I₀ h)
    (hFlip : ∀ (i₀ : Fin n) (v : Fin 3),
      (h i₀ : ℕ) = 1 → (v : ℕ) ≠ 1 → satHalf I₀ (Function.update h i₀ v)) :
    satHalf (I₀.div c) h := by
  have hev_mul : ∀ h' : Fin n → Fin 3, evalTwo I₀ h' = (c : ℤ) * evalTwo (I₀.div c) h' := by
    intro h'
    unfold evalTwo
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Ineq.coeff_div, Int.mul_ediv_cancel' (hdvd i)]
  by_cases hc1 : c = 1
  · subst hc1
    unfold satHalf at hSame ⊢
    rw [hev_mul h, Nat.cast_one, one_mul] at hSame
    simpa [Ineq.bound_div] using hSame
  · have hc2 : 2 ≤ c := by omega
    by_cases hex : ∃ i₀ : Fin n, (h i₀ : ℕ) = 1 ∧ (I₀.div c).coeff i₀ ≠ 0
    · obtain ⟨i₀, hi1, hune⟩ := hex
      let v : Fin 3 := if 0 < (I₀.div c).coeff i₀ then ⟨0, by decide⟩ else ⟨2, by decide⟩
      have hv_ne1 : (v : ℕ) ≠ 1 := by
        dsimp only [v]
        split_ifs <;> decide
      have hprev := hFlip i₀ v hi1 hv_ne1
      unfold satHalf at hprev
      rw [hev_mul _] at hprev
      have hdrop : evalTwo (I₀.div c) (Function.update h i₀ v) ≤ evalTwo (I₀.div c) h - 1 := by
        rw [evalTwo_update, hi1]
        dsimp only [v]
        split_ifs with hpos
        · simp only [Nat.cast_zero, zero_sub, mul_neg]
          omega
        · have hneg : (I₀.div c).coeff i₀ < 0 := by omega
          simp only [Nat.cast_ofNat]
          omega
      have hle_c : 2 * I₀.bound ≤ (c : ℤ) * (evalTwo (I₀.div c) h - 1) :=
        hprev.trans (Int.mul_le_mul_of_nonneg_left hdrop (Int.natCast_nonneg c))
      have hnot_le : ¬ ((I₀.div c).bound ≤ (I₀.div c).bound - 1) := by omega
      rw [Ineq.bound_div_le_iff hc] at hnot_le
      unfold satHalf
      nlinarith
    · push Not at hex
      let m : ℤ := ∑ i : Fin n, if (h i : ℕ) = 2 then (I₀.div c).coeff i else 0
      have heven : evalTwo (I₀.div c) h = 2 * m := by
        unfold evalTwo
        dsimp only [m]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlt := (h i).isLt
        have hcases : (h i : ℕ) = 0 ∨ (h i : ℕ) = 1 ∨ (h i : ℕ) = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · simp [h0]
        · simp [h1, hex i h1]
        · simp [h2, mul_comm]
      unfold satHalf at hSame ⊢
      rw [hev_mul h, heven] at hSame
      have hle_m : I₀.bound ≤ (c : ℤ) * m := by nlinarith
      have hb_le : (I₀.div c).bound ≤ m := (Ineq.bound_div_le_iff hc).2 hle_m
      rw [heven]
      omega

/-- **Half-integral survival theorem:** every `h : Fin n → Fin 3` with at least `r + 1` coordinates
equal to `1/2` (`1`) satisfies every inequality in round `r` of `halfCubeCornerSys n`. -/
private theorem inCGRound_halfCube_satHalf {n r : ℕ} {I : Ineq (Fin n)}
    (hDer : InCGRound (halfCubeCornerSys n : Set (Ineq (Fin n))) r I) :
    ∀ h : Fin n → Fin 3, r + 1 ≤ halfCount h → satHalf I h := by
  induction hDer with
  | hyp hMem =>
    intro h hh
    obtain ⟨a, rfl⟩ := mem_halfCubeCornerSys_iff.1 (mem_coe.1 hMem)
    obtain ⟨i₀, hi₀⟩ := card_pos.1 (by omega : 0 < halfCount h)
    exact satHalf_cornerIneq_of_half_at a (mem_filter.1 hi₀).2
  | nonneg v => exact fun h _ => satHalf_nonneg v h
  | leOne v => exact fun h _ => satHalf_leOne v h
  | zero => exact fun _ _ => by simp [satHalf, evalTwo]
  | lift _ ih => exact fun h hh => ih h (by omega)
  | weaken _ hb _ ih => exact fun h hh => satHalf_weaken hb (ih h hh)
  | smul c _ ih => exact fun h hh => satHalf_nsmul c (ih h hh)
  | add _ _ ih1 ih2 => exact fun h hh => satHalf_add (ih1 h hh) (ih2 h hh)
  | div c hc hdvd _ ih =>
    intro h hh
    refine satHalf_div_of_flip hc hdvd (ih h (by omega)) fun i₀ v hi1 hv => ?_
    have hcnt := halfCount_update_from_one h i₀ v hi1 hv
    exact ih _ (by omega)

private theorem halfCubeCornerSys_cg_rank_ge_n {n r : ℕ} (hr : r < n) :
    ¬ InCGRound (halfCubeCornerSys n : Set (Ineq (Fin n))) r Ineq.contra := by
  intro hDer
  let allHalf : Fin n → Fin 3 := fun _ => ⟨1, by decide⟩
  have hcnt : halfCount allHalf = n := by
    simp [halfCount, allHalf]
  have hsat := inCGRound_halfCube_satHalf hDer allHalf (by omega)
  unfold satHalf evalTwo at hsat
  simp [Ineq.bound_contra, Ineq.coeff_contra] at hsat

/-- **Exact Chvátal–Gomory rank `n` on the half-cube corner system**:
[Chvátal, Cook, and Hartmann][ChvatalCookHartmann1989] (Section 7, Lemma 7.2, pp. 482–483;
building on [Chvátal][Chvatal1973]) prove the `≥ n` lower bound (`½ e ∈ S^{(n - 1)}` for `n ≥ 1`);
this theorem pairs that lower bound with the `≤ n` upper derivation on the `2×`-scaled integer
system `halfCubeCornerSys n` (`2 ^ n` inequalities) to establish exact Chvátal–Gomory rank `n`
for every `n : ℕ` (with `n = 0` hitting `Ineq.contra` `0 ≥ 1` in round `0`):
1. `¬ ∃ σ, ∀ I ∈ halfCubeCornerSys n, I.Holds σ`,
2. `InCGRound (halfCubeCornerSys n) n Ineq.contra`,
3. `∀ r < n, ¬ InCGRound (halfCubeCornerSys n) r Ineq.contra`. -/
public theorem cch_cg_rank_exact_n (n : ℕ) :
    (¬ ∃ σ : Fin n → Bool, ∀ I ∈ halfCubeCornerSys n, I.Holds σ) ∧
    InCGRound (halfCubeCornerSys n : Set (Ineq (Fin n))) n Ineq.contra ∧
    (∀ r < n, ¬ InCGRound (halfCubeCornerSys n : Set (Ineq (Fin n))) r Ineq.contra) :=
  ⟨halfCubeCornerSys_unsat n, halfCubeCornerSys_cg_rank_le_n n,
    fun _ hr => halfCubeCornerSys_cg_rank_ge_n hr⟩

/-! ### Exponential-Weight Round-1 vs Round-0 Separation -/

private theorem inCGRound_zero_satHalf_of_hyp {n : ℕ} {Γ : Set (Ineq (Fin n))} (h : Fin n → Fin 3)
    (hAx : ∀ E ∈ Γ, satHalf E h) {I : Ineq (Fin n)} (hDer : InCGRound Γ 0 I) :
    satHalf I h := by
  have haux : ∀ {r : ℕ} {I : Ineq (Fin n)}, InCGRound Γ r I → r = 0 → satHalf I h := by
    intro r I hd
    induction hd with
    | hyp hm => exact fun _ => hAx _ hm
    | nonneg v => exact fun _ => satHalf_nonneg v h
    | leOne v => exact fun _ => satHalf_leOne v h
    | zero => exact fun _ => by simp [satHalf, evalTwo]
    | lift _ => exact fun hr => nomatch hr
    | weaken _ hb _ ih => exact fun hr => satHalf_weaken hb (ih hr)
    | smul c _ ih => exact fun hr => satHalf_nsmul c (ih hr)
    | add _ _ ih1 ih2 => exact fun hr => satHalf_add (ih1 hr) (ih2 hr)
    | div _ _ _ _ _ => exact fun hr => nomatch hr
  exact haux hDer rfl

/-- For every `k : ℕ`, the exponential-weight two-variable inequality
`I₀ : (2 ^ k + 1) x₀ + 2 ^ k x₁ ≥ 2 ^ k + 1` semantically implies `I₁ : x₀ ≥ 1` on `{0, 1}²` and
derives `I₁` in `InCGRound {I₀} 1` (using `-x₁ ≥ -1` and division by `2 ^ k + 1`), yet `I₁` does
not belong to `InCGRound {I₀} 0`. -/
public theorem exists_ineq_semantic_not_inCGRound_zero (k : ℕ) :
    ∃ I₀ I₁ : Ineq (Fin 2),
      I₀.coeff 0 = (2 ^ k + 1 : ℤ) ∧
      (∀ σ : Fin 2 → Bool, I₀.Holds σ → I₁.Holds σ) ∧
      InCGRound {I₀} 1 I₁ ∧
      ¬ InCGRound {I₀} 0 I₁ := by
  let M : ℕ := 2 ^ k
  let I₀ : Ineq (Fin 2) :=
    ⟨Finsupp.equivFunOnFinite.symm fun i => if i = 0 then (M + 1 : ℤ) else (M : ℤ), (M + 1 : ℤ)⟩
  let I₁ : Ineq (Fin 2) := ⟨Finsupp.single 0 1, 1⟩
  have hI₀0 : I₀.coeff 0 = (M + 1 : ℤ) := by simp [I₀]
  have hI₀1 : I₀.coeff 1 = (M : ℤ) := by simp [I₀]
  refine ⟨I₀, I₁, by simp [I₀, M], ?_, ?_, ?_⟩
  · intro σ h0
    have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
    rw [Ineq.Holds, Ineq.lhs_eq_sum, Fin.sum_univ_two] at h0 ⊢
    cases h0' : σ 0
    · cases h1' : σ 1
      · simp [I₀, h0', h1'] at h0
        linarith
      · simp [I₀, h0', h1'] at h0
    · simp [I₁]
  · have hcomb : InCGRound {I₀} 0 (I₀ + M • Ineq.leOne 1) :=
      (InCGRound.hyp rfl).add ((InCGRound.leOne 1).smul M)
    have hcoeff : (I₀ + M • Ineq.leOne 1).coeff = ((M + 1 : ℕ) : ℤ) • I₁.coeff := by
      ext i
      fin_cases i <;> simp [I₀, I₁, Ineq.coeff_leOne]
    have hdvd : ∀ v : Fin 2, ((M + 1 : ℕ) : ℤ) ∣ (I₀ + M • Ineq.leOne 1).coeff v := by
      intro v
      rw [hcoeff, smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    have hdiv_eq : (I₀ + M • Ineq.leOne 1).div (M + 1) = I₁ := by
      refine Ineq.div_eq_of hcoeff ?_ ?_ <;>
        simp only [I₀, I₁, Ineq.bound_add, Ineq.bound_nsmul, Ineq.bound_leOne, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one] <;>
        linarith
    exact hdiv_eq ▸ hcomb.div (M + 1) (Nat.succ_pos M) hdvd
  · intro h0
    let hpt : Fin 2 → Fin 3 := fun i => if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
    have hax : ∀ E ∈ ({I₀} : Set (Ineq (Fin 2))), satHalf E hpt := by
      rintro _ rfl
      unfold satHalf evalTwo
      rw [Fin.sum_univ_two, hI₀0, hI₀1]
      have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast Nat.one_le_two_pow (n := k)
      change 2 * (M + 1 : ℤ) ≤ (M + 1 : ℤ) * 1 + (M : ℤ) * 2
      linarith
    have hsat1 := inCGRound_zero_satHalf_of_hyp hpt hax h0
    unfold satHalf evalTwo at hsat1
    rw [Fin.sum_univ_two] at hsat1
    simp [I₁, hpt] at hsat1

end Cslib.Logic.PL.CuttingPlanes
