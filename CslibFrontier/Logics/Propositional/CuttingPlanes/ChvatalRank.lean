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
import Mathlib.Tactic.Linarith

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
    rw [Ineq.Holds, Ineq.lhs_eq_finsuppSum] at ih ⊢
    exact hb.trans ih
  | smul c _ ih => exact ih.nsmul c
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | div _ _ hdvd _ ih => exact ih.div hdvd

/-- Every line of a canonical `CuttingPlanes.IsProof Γ ls` lies in Chvátal–Gomory round
`ls.length`. -/
public theorem IsProof.inCGRound {V : Type*} {Γ : Set (Ineq V)} {ls : List (Ineq V)}
    (h : IsProof Γ ls) : ∀ I ∈ ls, InCGRound Γ ls.length I := by
  induction h with
  | nil => simp
  | hyp _ hI ih =>
    exact List.forall_mem_cons.2 ⟨.mono_round (Nat.zero_le _) (.hyp hI), fun _ => .lift ∘ ih _⟩
  | nonneg _ v ih =>
    exact List.forall_mem_cons.2 ⟨.mono_round (Nat.zero_le _) (.nonneg v), fun _ => .lift ∘ ih _⟩
  | leOne _ v ih =>
    exact List.forall_mem_cons.2 ⟨.mono_round (Nat.zero_le _) (.leOne v), fun _ => .lift ∘ ih _⟩
  | add _ hI hJ ih =>
    exact List.forall_mem_cons.2 ⟨.lift (.add (ih _ hI) (ih _ hJ)), fun _ => .lift ∘ ih _⟩
  | smul _ c _ hI ih =>
    exact List.forall_mem_cons.2 ⟨.lift (.smul c (ih _ hI)), fun _ => .lift ∘ ih _⟩
  | div _ c hc hdvd hI ih =>
    exact List.forall_mem_cons.2 ⟨.div c hc hdvd (ih _ hI), fun _ => .lift ∘ ih _⟩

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
  have hi : (if a i then (-2 : ℤ) else 2) = if b i then -2 else 2 := by
    simpa using congrArg (fun I => I.coeff i) hab
  cases ha : a i <;> cases hb : b i <;> simp_all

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
  rw [Ineq.Holds, Ineq.lhs_eq_sum, bound_cornerIneq, Finset.mul_sum]
  have hsum : ∀ i : Fin n, (cornerIneq a).coeff i * (a i).toInt = -(2 * (a i).toInt) := fun i => by
    cases h : a i <;> simp [h]
  simp only [hsum, Finset.sum_neg_distrib]
  omega

private theorem halfCubeCornerSys_unsat (n : ℕ) :
    ¬ ∃ σ : Fin n → Bool, ∀ I ∈ halfCubeCornerSys n, I.Holds σ := by
  rintro ⟨σ, hσ⟩
  exact not_holds_cornerIneq_self σ (hσ (cornerIneq σ) (mem_halfCubeCornerSys_iff.2 ⟨σ, rfl⟩))

/-! ### Upper Bound: `InCGRound (halfCubeCornerSys n) n Ineq.contra` -/

/-- Unscaled subset corner inequality `Ineq.contra + ∑ i ∈ S, (x_i ≥ 0 or 1 - x_i ≥ 0)`. -/
private noncomputable def boxCutIneq {n : ℕ} (S : Finset (Fin n)) (a : Fin n → Bool) :
    Ineq (Fin n) :=
  Ineq.contra + ∑ i ∈ S, if a i then Ineq.leOne i else Ineq.nonneg i

private theorem inCGRound_of_two_smul_sub_contra {V : Type*} {Γ : Set (Ineq V)} {r : ℕ}
    {I : Ineq V} (h : InCGRound Γ r (2 • I - Ineq.contra)) : InCGRound Γ (r + 1) I := by
  have hcoeff : (2 • I - Ineq.contra).coeff = ((2 : ℕ) : ℤ) • I.coeff := by
    simp [two_smul]
  have hdiv : (2 • I - Ineq.contra).div 2 = I := by
    refine Ineq.div_eq_of hcoeff ?_ ?_ <;>
    · simp only [Ineq.bound_sub, Ineq.bound_nsmul, Ineq.bound_contra, nsmul_eq_mul]
      omega
  exact hdiv ▸ h.div 2 (by decide) fun v => by
    rw [hcoeff, smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _

private theorem boxCutIneq_elim {n : ℕ} {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S)
    (a : Fin n → Bool) :
    boxCutIneq (insert u S) (Function.update a u false) +
      boxCutIneq (insert u S) (Function.update a u true) = 2 • boxCutIneq S a - Ineq.contra := by
  have hI (b : Bool) : boxCutIneq (insert u S) (Function.update a u b) =
      (if b then Ineq.leOne u else Ineq.nonneg u) + boxCutIneq S a := by
    rw [boxCutIneq, boxCutIneq, sum_insert hu, Function.update_self, add_left_comm]
    congr 2
    exact Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hu)]
  rw [hI false, hI true]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [add_add_add_comm, Ineq.nonneg_add_leOne u, ← two_nsmul, sub_eq_neg_add]

private theorem halfCubeCornerSys_cg_rank_le_n (n : ℕ) :
    InCGRound (halfCubeCornerSys n : Set (Ineq (Fin n))) n Ineq.contra := by
  cases n with
  | zero =>
    exact (Ineq.ext (Finsupp.ext fun i => i.elim0) (by simp [cornerIneq]) :
        cornerIneq (n := 0) Fin.elim0 = Ineq.contra) ▸
      .hyp (mem_coe.2 (mem_halfCubeCornerSys_iff.2 ⟨Fin.elim0, rfl⟩))
  | succ m =>
    have hrec : ∀ (k : ℕ) (S : Finset (Fin (m + 1))), S.card + k = m + 1 →
        ∀ a : Fin (m + 1) → Bool,
          InCGRound (halfCubeCornerSys (m + 1) : Set (Ineq (Fin (m + 1)))) (k + 1)
            (boxCutIneq S a) := by
      intro k
      induction k with
      | zero =>
        intro S hS a
        obtain rfl : S = univ := eq_univ_of_card S (by simpa using hS)
        have heq : 2 • boxCutIneq univ a - Ineq.contra = cornerIneq a := by
          refine Ineq.ext (Finsupp.ext fun i => ?_) ?_
          · simp only [boxCutIneq, Ineq.coeff_sub, Ineq.coeff_nsmul, Ineq.coeff_add,
              Ineq.coeff_contra, Ineq.coeff_sum, zero_add, sub_zero, smul_apply, sum_apply,
              nsmul_eq_mul, coeff_cornerIneq]
            rw [Finset.sum_eq_single i]
            · cases a i <;> simp
            · exact fun j _ hji => by cases a j <;> simp [hji]
            · simp
          · have hterm (i : Fin (m + 1)) :
                (if a i then Ineq.leOne i else Ineq.nonneg i).bound = -(a i).toInt := by
              cases a i <;> simp
            simp only [boxCutIneq, Ineq.bound_sub, Ineq.bound_nsmul, Ineq.bound_add,
              Ineq.bound_contra, Ineq.bound_sum, bound_cornerIneq, hterm, Finset.sum_neg_distrib,
              nsmul_eq_mul]
            omega
        exact inCGRound_of_two_smul_sub_contra <|
          heq.symm ▸ .hyp (mem_coe.2 (mem_halfCubeCornerSys_iff.2 ⟨a, rfl⟩))
      | succ k ih =>
        intro S hS a
        obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := univ) (by
          rw [card_univ, Fintype.card_fin]
          omega)
        have hcard : (insert u S).card + k = m + 1 := by
          rw [card_insert_of_notMem hu]
          omega
        exact inCGRound_of_two_smul_sub_contra <|
          boxCutIneq_elim hu a ▸ (ih (insert u S) hcard _).add (ih (insert u S) hcard _)
    have h0 := boxCutIneq_elim (notMem_empty (0 : Fin (m + 1))) (fun _ => false)
    rw [insert_empty_eq, show 2 • boxCutIneq ∅ (fun _ => false) - Ineq.contra = Ineq.contra by
      simp [boxCutIneq, two_nsmul]] at h0
    exact h0 ▸ (hrec m {0} (by simp [Nat.add_comm]) _).add (hrec m {0} (by simp [Nat.add_comm]) _)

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
  have hnn : ∀ i : Fin n, 0 ≤ (cornerIneq a).coeff i * ((h i : ℕ) : ℤ) + 4 * (a i).toInt := by
    intro i
    have := (h i).isLt
    cases h' : a i <;> simp only [coeff_cornerIneq, h', Bool.false_eq_true, ↓reduceIte,
      Bool.toInt_false, Bool.toInt_true] <;> omega
  have hle := Finset.single_le_sum (fun i _ => hnn i) (mem_univ i₀)
  have hi₀' : (cornerIneq a).coeff i₀ * ((h i₀ : ℕ) : ℤ) + 4 * (a i₀).toInt = 2 := by
    cases h' : a i₀ <;> simp [h', hi₀]
  rw [hi₀', Finset.sum_add_distrib, ← Finset.mul_sum] at hle
  unfold satHalf evalTwo
  rw [bound_cornerIneq]
  omega

private theorem evalTwo_update {n : ℕ} (I : Ineq (Fin n)) (h : Fin n → Fin 3)
    (i₀ : Fin n) (v : Fin 3) :
    evalTwo I (Function.update h i₀ v) =
      evalTwo I h + I.coeff i₀ * ((v : ℕ) - (h i₀ : ℕ) : ℤ) := by
  rw [evalTwo, evalTwo,
    Finset.sum_apply_update_eq_add_sub_of_mem (mem_univ i₀)
      (fun i (x : Fin 3) => I.coeff i * ((x : ℕ) : ℤ)), ← mul_sub]

private theorem halfCount_update_from_one {n : ℕ} (h : Fin n → Fin 3) (i₀ : Fin n) (v : Fin 3)
    (hi₀ : (h i₀ : ℕ) = 1) (hv : (v : ℕ) ≠ 1) :
    halfCount (Function.update h i₀ v) + 1 = halfCount h :=
  Finset.card_filter_apply_update_of_neg_of_pos (mem_univ i₀) (fun _ (x : Fin 3) => (x : ℕ) = 1)
    h v hv hi₀

private theorem satHalf_nonneg {n : ℕ} (v : Fin n) (h : Fin n → Fin 3) :
    satHalf (Ineq.nonneg v) h := by
  simp [satHalf, evalTwo, Finsupp.single_apply]

private theorem satHalf_leOne {n : ℕ} (v : Fin n) (h : Fin n → Fin 3) :
    satHalf (Ineq.leOne v) h := by
  simp only [satHalf, evalTwo, Ineq.bound_leOne, Ineq.coeff_leOne, Finsupp.single_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  have := (h v).isLt
  omega

private theorem satHalf_weaken {n : ℕ} {I : Ineq (Fin n)} {b : ℤ} (hb : b ≤ I.bound)
    {h : Fin n → Fin 3} (h1 : satHalf I h) :
    satHalf ⟨I.coeff, b⟩ h :=
  (mul_le_mul_of_nonneg_left hb (by decide)).trans h1

private theorem satHalf_nsmul {n : ℕ} (c : ℕ) {I : Ineq (Fin n)} {h : Fin n → Fin 3}
    (h1 : satHalf I h) :
    satHalf (c • I) h := by
  simp only [satHalf, evalTwo, Ineq.bound_nsmul, Ineq.coeff_nsmul, smul_apply, nsmul_eq_mul,
    mul_assoc, ← Finset.mul_sum] at h1 ⊢
  nlinarith

private theorem satHalf_add {n : ℕ} {I J : Ineq (Fin n)} {h : Fin n → Fin 3}
    (h1 : satHalf I h) (h2 : satHalf J h) :
    satHalf (I + J) h := by
  simp only [satHalf, evalTwo, Ineq.bound_add, Ineq.coeff_add, add_apply, add_mul,
    Finset.sum_add_distrib] at h1 h2 ⊢
  omega

/-- Single-step half-integral survival across Chvátal–Gomory rounded division `I₀.div c`. -/
private theorem satHalf_div_of_flip {n : ℕ} {I₀ : Ineq (Fin n)} {c : ℕ} (hc : 0 < c)
    (hdvd : ∀ i : Fin n, (c : ℤ) ∣ I₀.coeff i) {h : Fin n → Fin 3}
    (hSame : satHalf I₀ h)
    (hFlip : ∀ (i₀ : Fin n) (v : Fin 3),
      (h i₀ : ℕ) = 1 → (v : ℕ) ≠ 1 → satHalf I₀ (Function.update h i₀ v)) :
    satHalf (I₀.div c) h := by
  have hev (h' : Fin n → Fin 3) : evalTwo I₀ h' = (c : ℤ) * evalTwo (I₀.div c) h' := by
    rw [evalTwo, evalTwo, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Ineq.coeff_div, Int.mul_ediv_cancel' (hdvd i)]
  by_cases hex : ∃ i₀ : Fin n, (h i₀ : ℕ) = 1 ∧ (I₀.div c).coeff i₀ ≠ 0
  · obtain ⟨i₀, hi1, hune⟩ := hex
    let v : Fin 3 := if 0 < (I₀.div c).coeff i₀ then 0 else 2
    have hprev := hFlip i₀ v hi1 (by
      dsimp only [v]
      split_ifs <;> decide)
    have hdrop : evalTwo (I₀.div c) (Function.update h i₀ v) ≤ evalTwo (I₀.div c) h - 1 := by
      rw [evalTwo_update, hi1]
      dsimp only [v]
      split_ifs <;> simp only [Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_ofNat] <;> omega
    have hstrict : (c : ℤ) * ((I₀.div c).bound - 1) < I₀.bound := by
      have hnot : ¬ (I₀.div c).bound ≤ (I₀.div c).bound - 1 := by omega
      rwa [Ineq.bound_div_le_iff hc, not_le] at hnot
    unfold satHalf at hprev ⊢
    rw [hev] at hprev
    nlinarith [Int.mul_le_mul_of_nonneg_left hdrop (Int.natCast_nonneg c)]
  · push Not at hex
    have heven : 2 ∣ evalTwo (I₀.div c) h :=
      Finset.dvd_sum fun i _ => by
        have hlt := (h i).isLt
        by_cases h1 : (h i : ℕ) = 1
        · simp [h1, hex i h1]
        · exact dvd_mul_of_dvd_right (by omega) _
    obtain ⟨m, hm⟩ := heven
    unfold satHalf at hSame ⊢
    rw [hev, hm] at hSame
    have hb := (Ineq.bound_div_le_iff hc).2 (by nlinarith : I₀.bound ≤ (c : ℤ) * m)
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
  generalize hr : 0 = r at hDer
  induction hDer with
  | hyp hm => exact hAx _ hm
  | nonneg v => exact satHalf_nonneg v h
  | leOne v => exact satHalf_leOne v h
  | zero => simp [satHalf, evalTwo]
  | weaken _ hb _ ih => exact satHalf_weaken hb (ih hr)
  | smul c _ ih => exact satHalf_nsmul c (ih hr)
  | add _ _ ih1 ih2 => exact satHalf_add (ih1 hr) (ih2 hr)
  | lift _ | div _ _ _ _ _ => cases hr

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
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  let I₀ : Ineq (Fin 2) := (M + 1) • Ineq.nonneg 0 + M • Ineq.nonneg 1 + (M + 1) • Ineq.contra
  let I₁ : Ineq (Fin 2) := Ineq.nonneg 0 + Ineq.contra
  refine ⟨I₀, I₁, by simp [I₀, M], ?_, ?_, ?_⟩
  · intro σ h0
    simp only [Ineq.Holds, I₀, I₁, Ineq.bound_add, Ineq.bound_nsmul, Ineq.bound_nonneg,
      Ineq.bound_contra, Ineq.lhs_add, Ineq.lhs_nsmul, Ineq.lhs_nonneg, Ineq.lhs_contra,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h0 ⊢
    cases h0' : σ 0 <;> cases h1' : σ 1 <;>
      simp only [h0', h1', Bool.toInt_false, Bool.toInt_true, mul_zero, mul_one, zero_add,
        add_zero] at h0 ⊢ <;> omega
  · have hcoeff : (I₀ + M • Ineq.leOne 1).coeff = ((M + 1 : ℕ) : ℤ) • I₁.coeff := by
      simp [I₀, I₁, add_assoc]
    have hdiv : (I₀ + M • Ineq.leOne 1).div (M + 1) = I₁ := by
      refine Ineq.div_eq_of hcoeff ?_ ?_ <;>
      · simp only [I₀, I₁, Ineq.bound_add, Ineq.bound_nsmul, Ineq.bound_nonneg, Ineq.bound_contra,
          Ineq.bound_leOne, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        omega
    exact hdiv ▸ ((InCGRound.hyp rfl).add ((InCGRound.leOne 1).smul M)).div (M + 1)
      (Nat.succ_pos M) fun v => by
        rw [hcoeff, smul_apply, smul_eq_mul]
        exact dvd_mul_right _ _
  · intro h0
    let hpt : Fin 2 → Fin 3 := fun i => if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
    have hsat := inCGRound_zero_satHalf_of_hyp hpt (by
      rintro _ rfl
      have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast Nat.one_le_two_pow (n := k)
      have hev : evalTwo I₀ hpt = (M : ℤ) + 1 + (M : ℤ) * 2 := by
        simp [evalTwo, Fin.sum_univ_two, I₀, hpt]
      have hb : I₀.bound = M + 1 := by simp [I₀]
      rw [satHalf, hev, hb]
      omega) h0
    simp [satHalf, evalTwo, Fin.sum_univ_two, I₁, hpt] at hsat

end Cslib.Logic.PL.CuttingPlanes
